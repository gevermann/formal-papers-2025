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
# Classification of Valid Subpartitions of Cardinality 1 and 2

Validity proofs, acyclic middle-link proofs, pairwise non-isomorphism invariants, shared-corner
completeness theorems, and unconstrained counterexample `disjointTwoCellPair` for valid product
substructures of cardinality `1` and `2`, following Section 4.1 of Manisha Garg and Igor
Mineyev, *"On zero-divisors and units
in group rings of torsion-free CAT(0) groups"*, `arXiv:2501.07646v2` under standard Lean axioms.

## Main declarations

- **Card-1 classification (`lemma:card1subpartitions`)**: `orientationP1`,
  `halfGirth_middleLink_subpartitionP1`, `isValid_subpartitionP1`,
  `exists_subpartitionIso_P1_of_card_one`.
- **Card-2 classification (`lemma:card2subpartitions`)**: `orientationP11`, `orientationP12`,
  `orientationP13`, `halfGirth_middleLink_subpartitionP11`..`halfGirth_middleLink_subpartitionP13`,
  `ugirth_horizAB_subpartitionP11`..`ugirth_horizAB_subpartitionP13`,
  `isValid_subpartitionP11`..`isValid_subpartitionP13`, `not_subpartitionIso_P11_P12`,
  `not_subpartitionIso_P11_P13`, `not_subpartitionIso_P12_P13`,
  `three_le_left_or_right_of_card_two_shared_corner`,
  `exists_subpartitionIso_card_two_of_shared_corner`, `orientationDisjointTwoCellPair`,
  `halfGirth_middleLink_disjointTwoCellPair`, `isValid_disjointTwoCellPair`,
  `not_subpartitionIso_disjointTwoCellPair_P11`..`not_subpartitionIso_disjointTwoCellPair_P13`.
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646

section Card1Classification

/-- Adjacency characterization for `undirHorizGraphA` of `subpartitionP1`. -/
lemma undirHorizGraphA_P1 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (a a' : Fin m) :
    (subpartitionP1 hm hn).undirHorizGraphA.Adj a a' ↔
      (a = ⟨0, by omega⟩ ∧ a' = ⟨1, by omega⟩) ∨
      (a = ⟨1, by omega⟩ ∧ a' = ⟨0, by omega⟩) :=
  undirHorizGraphA_oneCell_adj (cells_subpartitionP1 hm hn)
    (fun h ↦ fin_zero_ne_one hm (congrArg Prod.fst h)) a a'

/-- Adjacency characterization for `undirHorizGraphB` of `subpartitionP1`. -/
lemma undirHorizGraphB_P1 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (b b' : Fin n) :
    (subpartitionP1 hm hn).undirHorizGraphB.Adj b b' ↔
      (b = ⟨0, by omega⟩ ∧ b' = ⟨1, by omega⟩) ∨
      (b = ⟨1, by omega⟩ ∧ b' = ⟨0, by omega⟩) :=
  undirHorizGraphB_oneCell_adj (cells_subpartitionP1 hm hn)
    (fun h ↦ fin_zero_ne_one hn (congrArg Prod.snd h)) b b'

/-- Explicit compatible orientation on `subpartitionP1 hm hn`. -/
def orientationP1 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : (subpartitionP1 hm hn).Orientation where
  horizA := ⟨fun a a' ↦ a = ⟨0, by omega⟩ ∧ a' = ⟨1, by omega⟩⟩
  horizB := ⟨fun b b' ↦ b = ⟨0, by omega⟩ ∧ b' = ⟨1, by omega⟩⟩
  isOrientationA := isOrientationOf_of_pairs
    (fun _ _ ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ ↦ fin_zero_ne_one hm (h1.symm.trans h2))
    (fun a a' ↦ by dsimp; rw [undirHorizGraphA_P1]; tauto)
  isOrientationB := isOrientationOf_of_pairs
    (fun _ _ ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ ↦ fin_zero_ne_one hn (h1.symm.trans h2))
    (fun b b' ↦ by dsimp; rw [undirHorizGraphB_P1]; tauto)
  compat C hC _ a a' b b' h1 h2 hne := by
    rw [cells_subpartitionP1, Finset.mem_singleton] at hC; subst hC
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(hne rfl).elim, .inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, .inr ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
      (hne rfl).elim]

/-- Every orientation of `subpartitionP1` has acyclic middle link (`halfGirth = ⊤`). -/
theorem halfGirth_middleLink_subpartitionP1 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (O : (subpartitionP1 hm hn).Orientation) : halfGirth O.middleLink = ⊤ := by
  refine halfGirth_eq_top_of_egirth_eq_top
    (egirth_middleLink_eq_top_of_matching O (fun a a₁ a₂ h1 h2 ↦ ?_) (fun b b₁ b₂ h1 h2 ↦ ?_))
  · rw [undirHorizGraphA_P1] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩
    exacts [rfl, (fin_zero_ne_one hm h).elim, (fin_zero_ne_one hm h.symm).elim, rfl]
  · rw [undirHorizGraphB_P1] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩
    exacts [rfl, (fin_zero_ne_one hn h).elim, (fin_zero_ne_one hn h.symm).elim, rfl]

/-- Card-1 validity (`lemma:card1subpartitions`): `subpartitionP1 hm hn` is valid. -/
theorem isValid_subpartitionP1 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (subpartitionP1 hm hn).IsValid := by
  rw [ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
  refine ⟨orientationP1 hm hn, ?_, .inl ?_⟩
  · refine ⟨fun a a₁ a₂ _ _ h₁ h₂ _ ↦ by
        dsimp [orientationP1] at h₁ h₂; exact h₁.2.trans h₂.2.symm,
      fun a a₁ a₂ _ _ h₁ h₂ _ ↦ by
        dsimp [orientationP1] at h₁ h₂; exact h₁.1.trans h₂.1.symm,
      fun b b₁ b₂ _ _ h₁ h₂ _ ↦ by
        dsimp [orientationP1] at h₁ h₂; exact h₁.2.trans h₂.2.symm,
      fun b b₁ b₂ _ _ h₁ h₂ _ ↦ by
        dsimp [orientationP1] at h₁ h₂; exact h₁.1.trans h₂.1.symm⟩
  · have hA : (subpartitionP1 hm hn).undirHorizGraphA.egirth = ⊤ :=
      egirth_eq_top_of_one_edge (undirHorizGraphA_P1 hm hn)
    have hB : (subpartitionP1 hm hn).undirHorizGraphB.egirth = ⊤ :=
      egirth_eq_top_of_one_edge (undirHorizGraphB_P1 hm hn)
    rw [ProductSubstructure.Orientation.hasGirthPair_def,
      (orientationP1 hm hn).ugirth_horizAB, hA, hB, halfGirth_middleLink_subpartitionP1]
    simp

/-- Card-1 uniqueness (`lemma:card1subpartitions`): every `1`-cell subpartition consisting of a
`2`-cell on `Fin m × Fin n` forces `2 ≤ m`, `2 ≤ n`, and is isomorphic to `subpartitionP1`. -/
theorem exists_subpartitionIso_P1_of_card_one {m n : ℕ} (P : ProductSubstructure (Fin m) (Fin n))
    (hcard : P.cells.card = 1) (h2 : ∀ C ∈ P.cells, C.card = 2) :
    ∃ (hm : 2 ≤ m) (hn : 2 ≤ n), P.SubpartitionIso (subpartitionP1 hm hn) := by
  obtain ⟨C, hC⟩ := Finset.card_eq_one.mp hcard
  have hc : IsKCell 2 C := ⟨P.disjointVertex (by simp [hC]), h2 C (by simp [hC])⟩
  have hm : 2 ≤ m := two_le_left_of_isKCell_two hc
  have hn : 2 ≤ n := two_le_right_of_isKCell_two hc
  refine ⟨hm, hn, ?_⟩
  have hP : P = (⊥ : ProductSubstructure (Fin m) (Fin n)).addTwoCell C (by simp) hc := by
    ext X; simp [hC]
  have hiso := (⊥ : ProductSubstructure (Fin m) (Fin n)).subpartitionIso_addTwoCell_leftAlignCell
    C (by simp) hc
  have hla : ((⊥ : ProductSubstructure (Fin m) (Fin n)).addTwoCell
      ((⊥ : ProductSubstructure (Fin m) (Fin n)).leftAlignCell C hc)
      ((⊥ : ProductSubstructure (Fin m) (Fin n)).disjoint_leftAlignCell (by simp) hc)
      ((⊥ : ProductSubstructure (Fin m) (Fin n)).isKCell_leftAlignCell hc)) =
      subpartitionP1 hm hn := by
    ext X
    simp only [ProductSubstructure.cells_addTwoCell, ProductSubstructure.cells_bot,
      ProductSubstructure.leftAlignCell_bot, cells_subpartitionP1, Finset.mem_insert,
      Finset.notMem_empty, or_false, Finset.mem_singleton]
  rwa [← hP, hla] at hiso

end Card1Classification

section Card2Classification

/-- Adjacency characterization for `undirHorizGraphA` of `subpartitionP11`. -/
lemma undirHorizGraphA_P11 {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) (a a' : Fin m) :
    (subpartitionP11 hm hn).undirHorizGraphA.Adj a a' ↔
      (a = ⟨0, by omega⟩ ∧ a' = ⟨1, by omega⟩) ∨
      (a = ⟨1, by omega⟩ ∧ a' = ⟨0, by omega⟩) := by
  have h := undirHorizGraphA_twoCells_adj (cells_subpartitionP11 hm hn)
    (fun h ↦ fin_zero_ne_one hm (congrArg Prod.fst h))
    (fun h ↦ fin_zero_ne_one hm (congrArg Prod.fst h)) a a'
  tauto

/-- Adjacency characterization for `undirHorizGraphB` of `subpartitionP11`. -/
lemma undirHorizGraphB_P11 {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) (b b' : Fin n) :
    (subpartitionP11 hm hn).undirHorizGraphB.Adj b b' ↔
      (b = ⟨0, by omega⟩ ∧ b' = ⟨1, by omega⟩) ∨
      (b = ⟨1, by omega⟩ ∧ b' = ⟨0, by omega⟩) ∨
      (b = ⟨1, by omega⟩ ∧ b' = ⟨2, by omega⟩) ∨
      (b = ⟨2, by omega⟩ ∧ b' = ⟨1, by omega⟩) :=
  undirHorizGraphB_twoCells_adj (cells_subpartitionP11 hm hn)
    (fun h ↦ fin_zero_ne_one (by omega) (congrArg Prod.snd h))
    (fun h ↦ fin_one_ne_two hn (congrArg Prod.snd h)) b b'

/-- Adjacency characterization for `undirHorizGraphA` of `subpartitionP12`. -/
lemma undirHorizGraphA_P12 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (a a' : Fin m) :
    (subpartitionP12 hm hn).undirHorizGraphA.Adj a a' ↔
      (a = ⟨0, by omega⟩ ∧ a' = ⟨1, by omega⟩) ∨
      (a = ⟨1, by omega⟩ ∧ a' = ⟨0, by omega⟩) ∨
      (a = ⟨0, by omega⟩ ∧ a' = ⟨2, by omega⟩) ∨
      (a = ⟨2, by omega⟩ ∧ a' = ⟨0, by omega⟩) :=
  undirHorizGraphA_twoCells_adj (cells_subpartitionP12 hm hn)
    (fun h ↦ fin_zero_ne_one (by omega) (congrArg Prod.fst h))
    (fun h ↦ fin_zero_ne_two hm (congrArg Prod.fst h)) a a'

/-- Adjacency characterization for `undirHorizGraphB` of `subpartitionP12`. -/
lemma undirHorizGraphB_P12 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (b b' : Fin n) :
    (subpartitionP12 hm hn).undirHorizGraphB.Adj b b' ↔
      (b = ⟨0, by omega⟩ ∧ b' = ⟨1, by omega⟩) ∨
      (b = ⟨1, by omega⟩ ∧ b' = ⟨0, by omega⟩) ∨
      (b = ⟨1, by omega⟩ ∧ b' = ⟨2, by omega⟩) ∨
      (b = ⟨2, by omega⟩ ∧ b' = ⟨1, by omega⟩) :=
  undirHorizGraphB_twoCells_adj (cells_subpartitionP12 hm hn)
    (fun h ↦ fin_zero_ne_one (by omega) (congrArg Prod.snd h))
    (fun h ↦ fin_one_ne_two hn (congrArg Prod.snd h)) b b'

/-- Adjacency characterization for `undirHorizGraphA` of `subpartitionP13`. -/
lemma undirHorizGraphA_P13 {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) (a a' : Fin m) :
    (subpartitionP13 hm hn).undirHorizGraphA.Adj a a' ↔
      (a = ⟨0, by omega⟩ ∧ a' = ⟨1, by omega⟩) ∨
      (a = ⟨1, by omega⟩ ∧ a' = ⟨0, by omega⟩) ∨
      (a = ⟨0, by omega⟩ ∧ a' = ⟨2, by omega⟩) ∨
      (a = ⟨2, by omega⟩ ∧ a' = ⟨0, by omega⟩) :=
  undirHorizGraphA_twoCells_adj (cells_subpartitionP13 hm hn)
    (fun h ↦ fin_zero_ne_one (by omega) (congrArg Prod.fst h))
    (fun h ↦ fin_zero_ne_two hm (congrArg Prod.fst h)) a a'

/-- Adjacency characterization for `undirHorizGraphB` of `subpartitionP13`. -/
lemma undirHorizGraphB_P13 {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) (b b' : Fin n) :
    (subpartitionP13 hm hn).undirHorizGraphB.Adj b b' ↔
      (b = ⟨0, by omega⟩ ∧ b' = ⟨1, by omega⟩) ∨
      (b = ⟨1, by omega⟩ ∧ b' = ⟨0, by omega⟩) := by
  have h := undirHorizGraphB_twoCells_adj (cells_subpartitionP13 hm hn)
    (fun h ↦ fin_zero_ne_one hn (congrArg Prod.snd h))
    (fun h ↦ fin_zero_ne_one hn (congrArg Prod.snd h).symm) b b'
  tauto

/-- Explicit compatible orientation on `subpartitionP11 hm hn`. -/
def orientationP11 {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (subpartitionP11 hm hn).Orientation where
  horizA := ⟨fun a a' ↦ a = ⟨0, by omega⟩ ∧ a' = ⟨1, by omega⟩⟩
  horizB := ⟨fun b b' ↦
    (b = ⟨0, by omega⟩ ∧ b' = ⟨1, by omega⟩) ∨ (b = ⟨1, by omega⟩ ∧ b' = ⟨2, by omega⟩)⟩
  isOrientationA := isOrientationOf_of_pairs
    (fun _ _ ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ ↦ fin_zero_ne_one hm (h1.symm.trans h2))
    (fun a a' ↦ by dsimp; rw [undirHorizGraphA_P11]; tauto)
  isOrientationB := isOrientationOf_of_pairs
    (fun x y ⟨h1, h2⟩ ↦ by
      dsimp at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩
      exacts [fin_zero_ne_one (by omega) h.symm, fin_zero_ne_two hn h',
        fin_zero_ne_two hn h.symm, fin_one_ne_two hn h.symm])
    (fun b b' ↦ by dsimp; rw [undirHorizGraphB_P11]; tauto)
  compat C hC _ a a' b b' h1 h2 hne := by
    rw [cells_subpartitionP11, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hne rfl).elim, .inl ⟨⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩,
        .inr ⟨⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩, (hne rfl).elim]
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hne rfl).elim, .inl ⟨⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩,
        .inr ⟨⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩, (hne rfl).elim]

/-- Explicit compatible orientation on `subpartitionP12 hm hn`. -/
def orientationP12 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (subpartitionP12 hm hn).Orientation where
  horizA := ⟨fun a a' ↦
    (a = ⟨0, by omega⟩ ∧ a' = ⟨1, by omega⟩) ∨ (a = ⟨0, by omega⟩ ∧ a' = ⟨2, by omega⟩)⟩
  horizB := ⟨fun b b' ↦
    (b = ⟨0, by omega⟩ ∧ b' = ⟨1, by omega⟩) ∨ (b = ⟨1, by omega⟩ ∧ b' = ⟨2, by omega⟩)⟩
  isOrientationA := isOrientationOf_of_pairs
    (fun x y ⟨h1, h2⟩ ↦ by
      dsimp at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩
      exacts [fin_zero_ne_one (by omega) h.symm, fin_zero_ne_one (by omega) h.symm,
        fin_zero_ne_two hm h.symm, fin_zero_ne_two hm h.symm])
    (fun a a' ↦ by dsimp; rw [undirHorizGraphA_P12]; tauto)
  isOrientationB := isOrientationOf_of_pairs
    (fun x y ⟨h1, h2⟩ ↦ by
      dsimp at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩
      exacts [fin_zero_ne_one (by omega) h.symm, fin_zero_ne_two hn h',
        fin_zero_ne_two hn h.symm, fin_one_ne_two hn h.symm])
    (fun b b' ↦ by dsimp; rw [undirHorizGraphB_P12]; tauto)
  compat C hC _ a a' b b' h1 h2 hne := by
    rw [cells_subpartitionP12, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hne rfl).elim, .inl ⟨.inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩,
        .inr ⟨.inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩, (hne rfl).elim]
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hne rfl).elim, .inl ⟨.inr ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩,
        .inr ⟨.inr ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩, (hne rfl).elim]

/-- Explicit compatible orientation on `subpartitionP13 hm hn`. -/
def orientationP13 {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    (subpartitionP13 hm hn).Orientation where
  horizA := ⟨fun a a' ↦
    (a = ⟨0, by omega⟩ ∧ a' = ⟨1, by omega⟩) ∨ (a = ⟨2, by omega⟩ ∧ a' = ⟨0, by omega⟩)⟩
  horizB := ⟨fun b b' ↦ b = ⟨0, by omega⟩ ∧ b' = ⟨1, by omega⟩⟩
  isOrientationA := isOrientationOf_of_pairs
    (fun x y ⟨h1, h2⟩ ↦ by
      dsimp at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩
      exacts [fin_zero_ne_one (by omega) h.symm, fin_one_ne_two hm h,
        fin_one_ne_two hm h'.symm, fin_zero_ne_two hm h])
    (fun a a' ↦ by dsimp; rw [undirHorizGraphA_P13]; tauto)
  isOrientationB := isOrientationOf_of_pairs
    (fun _ _ ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ ↦ fin_zero_ne_one hn (h1.symm.trans h2))
    (fun b b' ↦ by dsimp; rw [undirHorizGraphB_P13]; tauto)
  compat C hC _ a a' b b' h1 h2 hne := by
    rw [cells_subpartitionP13, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hne rfl).elim, .inl ⟨.inl ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
        .inr ⟨.inl ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, (hne rfl).elim]
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hne rfl).elim, .inr ⟨.inr ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
        .inl ⟨.inr ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, (hne rfl).elim]

private lemma colorMap_P12_ne {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (h1 : (subpartitionP12 hm hn).undirHorizGraphA.Adj ⟨0, by omega⟩ ⟨1, by omega⟩)
    (h2 : (subpartitionP12 hm hn).undirHorizGraphA.Adj ⟨0, by omega⟩ ⟨2, by omega⟩) :
    (subpartitionP12 hm hn).colorMap (Sum.inl ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), h1⟩) ≠
      (subpartitionP12 hm hn).colorMap (Sum.inl ⟨s(⟨0, by omega⟩, ⟨2, by omega⟩), h2⟩) := by
  classical
  let fA : Sym2 (Fin m) → Bool := fun e ↦ decide (e = s(⟨0, by omega⟩, ⟨1, by omega⟩))
  let fB : Sym2 (Fin n) → Bool := fun e ↦ decide (e = s(⟨0, by omega⟩, ⟨1, by omega⟩))
  intro heq
  have hinv := colorMap_invariant fA fB (fun C hC _ a a' b b' ha hb hne ↦ by
    rw [cells_subpartitionP12, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    · rcases pair_adj_A_mp ha hb hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases pair_adj_B_mp ha hb hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [fA, fB, Sym2.eq_swap]
    · have h01a : s((⟨0, by omega⟩ : Fin m), ⟨2, by omega⟩) ≠ s(⟨0, by omega⟩, ⟨1, by omega⟩) :=
        fun hs ↦ by
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨_, h⟩ | ⟨h, _⟩
          exacts [fin_one_ne_two hm h.symm, fin_zero_ne_one (by omega) h]
      have h01b : s((⟨1, by omega⟩ : Fin n), ⟨2, by omega⟩) ≠ s(⟨0, by omega⟩, ⟨1, by omega⟩) :=
        fun hs ↦ by
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h, _⟩ | ⟨_, h⟩
          exacts [fin_zero_ne_one (by omega) h.symm, fin_zero_ne_two hn h.symm]
      rcases pair_adj_A_mp ha hb hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases pair_adj_B_mp ha hb hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [fA, fB, h01a, h01b, Sym2.eq_swap]) heq
  have h012 : s((⟨0, by omega⟩ : Fin m), ⟨2, by omega⟩) = s(⟨0, by omega⟩, ⟨1, by omega⟩) := by
    simp [fA] at hinv
  rw [Sym2.eq_iff] at h012
  rcases h012 with ⟨_, h⟩ | ⟨h, _⟩
  exacts [fin_one_ne_two hm h.symm, fin_zero_ne_one (by omega) h]

/-- Acyclic middle link for `subpartitionP11`: `halfGirth O.middleLink = ⊤`. -/
theorem halfGirth_middleLink_subpartitionP11 {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    (O : (subpartitionP11 hm hn).Orientation) : halfGirth O.middleLink = ⊤ := by
  rw [O.halfGirth_middleLink_eq (orientationP11 hm hn)]
  let P := subpartitionP11 hm hn
  let c₀ : P.Color := P.colorMap (Sum.inl ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩),
    (undirHorizGraphA_P11 hm hn _ _).mpr (.inl ⟨rfl, rfl⟩)⟩)
  have hc01A (w : (subpartitionP11 hm hn).undirHorizGraphA.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) :
      (subpartitionP11 hm hn).colorMap (Sum.inl ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), w⟩) = c₀ := rfl
  have hcB01 (w : (subpartitionP11 hm hn).undirHorizGraphB.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) :
      (subpartitionP11 hm hn).colorMap (Sum.inr ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), w⟩) = c₀ :=
    (ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := P)
      (C := {(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨1, by omega⟩)})
      (by simp [P]) (Finset.card_pair (fun h ↦ fin_zero_ne_one hm (congrArg Prod.fst h)))
      (by simp) (by simp) (fun h ↦ fin_zero_ne_one hm (congrArg Prod.fst h))).symm
  have hcB12 (w : (subpartitionP11 hm hn).undirHorizGraphB.Adj ⟨1, by omega⟩ ⟨2, by omega⟩) :
      (subpartitionP11 hm hn).colorMap (Sum.inr ⟨s(⟨1, by omega⟩, ⟨2, by omega⟩), w⟩) = c₀ :=
    (ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := P)
      (C := {(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩)})
      (by simp [P]) (Finset.card_pair (fun h ↦ fin_zero_ne_one hm (congrArg Prod.fst h)))
      (by simp) (by simp) (fun h ↦ fin_zero_ne_one hm (congrArg Prod.fst h))).symm
  let layer : (Fin m ⊕ Fin n) ⊕ P.MiddleVert → ℕ
    | Sum.inl (Sum.inl a) => if a.val = 0 then 9 else 7
    | Sum.inl (Sum.inr b) => if b.val = 0 ∨ b.val = 1 then 9 else 7
    | Sum.inr (_, .outDir) => 10
    | Sum.inr (_, .inDir) => 8
  let parent : (Fin m ⊕ Fin n) ⊕ P.MiddleVert → (Fin m ⊕ Fin n) ⊕ P.MiddleVert
    | Sum.inl (Sum.inl a) => if a.val = 0 then .inr (c₀, .outDir) else .inr (c₀, .inDir)
    | Sum.inl (Sum.inr b) => if b.val = 0 ∨ b.val = 1 then .inr (c₀, .outDir) else .inr (c₀, .inDir)
    | Sum.inr (c, .outDir) => .inr (c, .outDir)
    | Sum.inr (_, .inDir) => .inl (.inr ⟨1, by omega⟩)
  refine halfGirth_middleLink_eq_top_of_parent (orientationP11 hm hn) layer parent ?_
  rintro (a | b) ⟨c, _ | _⟩ hm'
  · rw [ProductSubstructure.Orientation.middleAdj_inl_inDir] at hm'
    obtain ⟨_, _, h, rfl⟩ := hm'
    dsimp [orientationP11] at h; rcases h with ⟨rfl, rfl⟩
    exact .inl ⟨by simp [layer], by simp [parent, hc01A]⟩
  · rw [ProductSubstructure.Orientation.middleAdj_inl_outDir] at hm'
    obtain ⟨_, _, h, rfl⟩ := hm'
    dsimp [orientationP11] at h; rcases h with ⟨rfl, rfl⟩
    exact .inl ⟨by simp [layer], by simp [parent, hc01A]⟩
  · rw [ProductSubstructure.Orientation.middleAdj_inr_inDir] at hm'
    obtain ⟨_, _, h, rfl⟩ := hm'
    dsimp [orientationP11] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr ⟨by simp [layer], by simp [parent]⟩
    · exact .inl ⟨by simp [layer], by simp [parent, hcB12]⟩
  · rw [ProductSubstructure.Orientation.middleAdj_inr_outDir] at hm'
    obtain ⟨_, _, h, rfl⟩ := hm'
    dsimp [orientationP11] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨by simp [layer], by simp [parent, hcB01]⟩
    · exact .inl ⟨by simp [layer], by simp [parent, hcB12]⟩

/-- Acyclic middle link for `subpartitionP12`: `halfGirth O.middleLink = ⊤`. -/
theorem halfGirth_middleLink_subpartitionP12 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (O : (subpartitionP12 hm hn).Orientation) : halfGirth O.middleLink = ⊤ := by
  classical
  rw [O.halfGirth_middleLink_eq (orientationP12 hm hn)]
  let P := subpartitionP12 hm hn
  have ha01 : P.undirHorizGraphA.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    (undirHorizGraphA_P12 hm hn _ _).mpr (.inl ⟨rfl, rfl⟩)
  have ha02 : P.undirHorizGraphA.Adj ⟨0, by omega⟩ ⟨2, by omega⟩ :=
    (undirHorizGraphA_P12 hm hn _ _).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  let c₁ := P.colorMap (Sum.inl ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ha01⟩)
  let c₂ := P.colorMap (Sum.inl ⟨s(⟨0, by omega⟩, ⟨2, by omega⟩), ha02⟩)
  have hc01A (w : (subpartitionP12 hm hn).undirHorizGraphA.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) :
      (subpartitionP12 hm hn).colorMap (Sum.inl ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), w⟩) = c₁ := rfl
  have hc02A (w : (subpartitionP12 hm hn).undirHorizGraphA.Adj ⟨0, by omega⟩ ⟨2, by omega⟩) :
      (subpartitionP12 hm hn).colorMap (Sum.inl ⟨s(⟨0, by omega⟩, ⟨2, by omega⟩), w⟩) = c₂ := rfl
  have hcne : c₂ ≠ c₁ := (colorMap_P12_ne hm hn ha01 ha02).symm
  have hcB01 (w : (subpartitionP12 hm hn).undirHorizGraphB.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) :
      (subpartitionP12 hm hn).colorMap (Sum.inr ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), w⟩) = c₁ :=
    (ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := P)
      (C := {(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨1, by omega⟩)}) (by simp [P])
      (Finset.card_pair (fun h ↦ fin_zero_ne_one (by omega : 2 ≤ m) (congrArg Prod.fst h)))
      (by simp) (by simp) (fun h ↦ fin_zero_ne_one (by omega : 2 ≤ m) (congrArg Prod.fst h))).symm
  have hcB12 (w : (subpartitionP12 hm hn).undirHorizGraphB.Adj ⟨1, by omega⟩ ⟨2, by omega⟩) :
      (subpartitionP12 hm hn).colorMap (Sum.inr ⟨s(⟨1, by omega⟩, ⟨2, by omega⟩), w⟩) = c₂ :=
    (ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := P)
      (C := {(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩)})
      (by simp [P]) (Finset.card_pair (fun h ↦ fin_zero_ne_two hm (congrArg Prod.fst h)))
      (by simp) (by simp) (fun h ↦ fin_zero_ne_two hm (congrArg Prod.fst h))).symm
  let layer : (Fin m ⊕ Fin n) ⊕ P.MiddleVert → ℕ
    | Sum.inl (Sum.inl a) => if a.val = 0 then 9 else if a.val = 1 then 5 else 9
    | Sum.inl (Sum.inr b) => if b.val = 0 then 9 else if b.val = 1 then 7 else 9
    | Sum.inr (c, .outDir) => if c = c₁ then 10 else 8
    | Sum.inr (c, .inDir) => if c = c₁ then 6 else 10
  let parent : (Fin m ⊕ Fin n) ⊕ P.MiddleVert → (Fin m ⊕ Fin n) ⊕ P.MiddleVert
    | Sum.inl (Sum.inl a) =>
      if a.val = 0 then .inr (c₁, .outDir) else if a.val = 1 then .inr (c₁, .inDir)
      else .inr (c₂, .inDir)
    | Sum.inl (Sum.inr b) =>
      if b.val = 0 then .inr (c₁, .outDir) else if b.val = 1 then .inr (c₂, .outDir)
      else .inr (c₂, .inDir)
    | Sum.inr (c, .outDir) => if c = c₁ then .inr (c₁, .outDir) else .inl (.inl ⟨0, by omega⟩)
    | Sum.inr (c, .inDir) => if c = c₁ then .inl (.inr ⟨1, by omega⟩) else .inr (c, .inDir)
  refine halfGirth_middleLink_eq_top_of_parent (orientationP12 hm hn) layer parent ?_
  rintro (a | b) ⟨c, _ | _⟩ hm'
  · rw [ProductSubstructure.Orientation.middleAdj_inl_inDir] at hm'
    obtain ⟨_, _, h, rfl⟩ := hm'
    dsimp [orientationP12] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨by simp [layer, hc01A], by simp [parent, hc01A]⟩
    · exact .inl ⟨by simp [layer, hc02A, hcne], by simp [parent, hc02A]⟩
  · rw [ProductSubstructure.Orientation.middleAdj_inl_outDir] at hm'
    obtain ⟨_, _, h, rfl⟩ := hm'
    dsimp [orientationP12] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨by simp [layer, hc01A], by simp [parent, hc01A]⟩
    · exact .inr ⟨by simp [layer, hc02A, hcne], by simp [parent, hc02A, hcne]⟩
  · rw [ProductSubstructure.Orientation.middleAdj_inr_inDir] at hm'
    obtain ⟨_, _, h, rfl⟩ := hm'
    dsimp [orientationP12] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr ⟨by simp [layer, hcB01], by simp [parent, hcB01]⟩
    · exact .inl ⟨by simp [layer, hcB12, hcne], by simp [parent, hcB12]⟩
  · rw [ProductSubstructure.Orientation.middleAdj_inr_outDir] at hm'
    obtain ⟨_, _, h, rfl⟩ := hm'
    dsimp [orientationP12] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨by simp [layer, hcB01], by simp [parent, hcB01]⟩
    · exact .inl ⟨by simp [layer, hcB12, hcne], by simp [parent, hcB12]⟩

/-- Acyclic middle link for `subpartitionP13`: `halfGirth O.middleLink = ⊤`. -/
theorem halfGirth_middleLink_subpartitionP13 {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n)
    (O : (subpartitionP13 hm hn).Orientation) : halfGirth O.middleLink = ⊤ := by
  rw [O.halfGirth_middleLink_eq (orientationP13 hm hn)]
  let P := subpartitionP13 hm hn
  let c₀ : P.Color := P.colorMap (Sum.inl ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩),
    (undirHorizGraphA_P13 hm hn _ _).mpr (.inl ⟨rfl, rfl⟩)⟩)
  have hc01A (w : (subpartitionP13 hm hn).undirHorizGraphA.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) :
      (subpartitionP13 hm hn).colorMap (Sum.inl ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), w⟩) = c₀ := rfl
  have hcB01 (w : (subpartitionP13 hm hn).undirHorizGraphB.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) :
      (subpartitionP13 hm hn).colorMap (Sum.inr ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), w⟩) = c₀ :=
    (ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := P)
      (C := {(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨1, by omega⟩)}) (by simp [P])
      (Finset.card_pair (fun h ↦ fin_zero_ne_one (by omega : 2 ≤ m) (congrArg Prod.fst h)))
      (by simp) (by simp) (fun h ↦ fin_zero_ne_one (by omega : 2 ≤ m) (congrArg Prod.fst h))).symm
  have hcA20 (w : (subpartitionP13 hm hn).undirHorizGraphA.Adj ⟨2, by omega⟩ ⟨0, by omega⟩) :
      (subpartitionP13 hm hn).colorMap (Sum.inl ⟨s(⟨2, by omega⟩, ⟨0, by omega⟩), w⟩) = c₀ := by
    have h := ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := P)
      (C := {(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩)}) (by simp [P])
      (Finset.card_pair (fun h ↦ fin_zero_ne_two hm (congrArg Prod.fst h)))
      (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (a' := ⟨2, by omega⟩) (b' := ⟨0, by omega⟩)
      (by simp) (by simp) (fun h ↦ fin_zero_ne_two hm (congrArg Prod.fst h))
    have hb01 : (subpartitionP13 hm hn).undirHorizGraphB.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      (undirHorizGraphB_P13 hm hn _ _).mpr (.inl ⟨rfl, rfl⟩)
    exact (colorMap_inl_eq_of_sym2 P _ _ Sym2.eq_swap).trans
      (h.trans ((colorMap_inr_eq_of_sym2 P _ _ Sym2.eq_swap).trans (hcB01 hb01)))
  let layer : (Fin m ⊕ Fin n) ⊕ P.MiddleVert → ℕ
    | Sum.inl (Sum.inl a) => if a.val = 0 ∨ a.val = 2 then 9 else 7
    | Sum.inl (Sum.inr b) => if b.val = 0 then 9 else 7
    | Sum.inr (_, .outDir) => 10
    | Sum.inr (_, .inDir) => 8
  let parent : (Fin m ⊕ Fin n) ⊕ P.MiddleVert → (Fin m ⊕ Fin n) ⊕ P.MiddleVert
    | Sum.inl (Sum.inl a) => if a.val = 0 ∨ a.val = 2 then .inr (c₀, .outDir) else .inr (c₀, .inDir)
    | Sum.inl (Sum.inr b) => if b.val = 0 then .inr (c₀, .outDir) else .inr (c₀, .inDir)
    | Sum.inr (c, .outDir) => .inr (c, .outDir)
    | Sum.inr (_, .inDir) => .inl (.inl ⟨0, by omega⟩)
  refine halfGirth_middleLink_eq_top_of_parent (orientationP13 hm hn) layer parent ?_
  rintro (a | b) ⟨c, _ | _⟩ hm'
  · rw [ProductSubstructure.Orientation.middleAdj_inl_inDir] at hm'
    obtain ⟨_, _, h, rfl⟩ := hm'
    dsimp [orientationP13] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨by simp [layer], by simp [parent, hc01A]⟩
    · exact .inr ⟨by simp [layer], by simp [parent]⟩
  · rw [ProductSubstructure.Orientation.middleAdj_inl_outDir] at hm'
    obtain ⟨_, _, h, rfl⟩ := hm'
    dsimp [orientationP13] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨by simp [layer], by simp [parent, hc01A]⟩
    · exact .inl ⟨by simp [layer], by simp [parent, hcA20]⟩
  · rw [ProductSubstructure.Orientation.middleAdj_inr_inDir] at hm'
    obtain ⟨_, _, h, rfl⟩ := hm'
    dsimp [orientationP13] at h; rcases h with ⟨rfl, rfl⟩
    exact .inl ⟨by simp [layer], by simp [parent, hcB01]⟩
  · rw [ProductSubstructure.Orientation.middleAdj_inr_outDir] at hm'
    obtain ⟨_, _, h, rfl⟩ := hm'
    dsimp [orientationP13] at h; rcases h with ⟨rfl, rfl⟩
    exact .inl ⟨by simp [layer], by simp [parent, hcB01]⟩

/-- Horizontal extended girth of `subpartitionP11`: `ugirth O.horizAB = ⊤`. -/
theorem ugirth_horizAB_subpartitionP11 {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    (O : (subpartitionP11 hm hn).Orientation) : ugirth O.horizAB = ⊤ := by
  rw [O.ugirth_horizAB, egirth_eq_top_of_one_edge (undirHorizGraphA_P11 hm hn),
    egirth_eq_top_of_two_edges (undirHorizGraphB_P11 hm hn), min_self]

/-- Horizontal extended girth of `subpartitionP12`: `ugirth O.horizAB = ⊤`. -/
theorem ugirth_horizAB_subpartitionP12 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (O : (subpartitionP12 hm hn).Orientation) : ugirth O.horizAB = ⊤ := by
  rw [O.ugirth_horizAB, egirth_eq_top_of_two_edges (undirHorizGraphA_P12 hm hn),
    egirth_eq_top_of_two_edges (undirHorizGraphB_P12 hm hn), min_self]

/-- Horizontal extended girth of `subpartitionP13`: `ugirth O.horizAB = ⊤`. -/
theorem ugirth_horizAB_subpartitionP13 {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n)
    (O : (subpartitionP13 hm hn).Orientation) : ugirth O.horizAB = ⊤ := by
  rw [O.ugirth_horizAB, egirth_eq_top_of_two_edges (undirHorizGraphA_P13 hm hn),
    egirth_eq_top_of_one_edge (undirHorizGraphB_P13 hm hn), min_self]

/-- Card-2 validity (`lemma:card2subpartitions`): `subpartitionP11 hm hn` is valid. -/
theorem isValid_subpartitionP11 {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (subpartitionP11 hm hn).IsValid := by
  rw [ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
  refine ⟨orientationP11 hm hn, ?_, .inl ?_⟩
  · refine ⟨fun a a₁ a₂ _ _ h₁ h₂ _ ↦ by
        dsimp [orientationP11] at h₁ h₂; exact h₁.2.trans h₂.2.symm,
      fun a a₁ a₂ _ _ h₁ h₂ _ ↦ by
        dsimp [orientationP11] at h₁ h₂; exact h₁.1.trans h₂.1.symm,
      fun b b₁ b₂ _ _ h₁ h₂ _ ↦ by
        dsimp [orientationP11] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩
        exacts [rfl, (fin_zero_ne_one (by omega) h).elim,
          (fin_zero_ne_one (by omega) h.symm).elim, rfl],
      fun b b₁ b₂ _ _ h₁ h₂ _ ↦ by
        dsimp [orientationP11] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, h⟩ | ⟨rfl, h⟩
        exacts [rfl, (fin_one_ne_two hn h).elim, (fin_one_ne_two hn h.symm).elim, rfl]⟩
  · rw [ProductSubstructure.Orientation.hasGirthPair_def,
      ugirth_horizAB_subpartitionP11, halfGirth_middleLink_subpartitionP11]
    simp

/-- Card-2 validity (`lemma:card2subpartitions`): `subpartitionP12 hm hn` is valid. -/
theorem isValid_subpartitionP12 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (subpartitionP12 hm hn).IsValid := by
  rw [ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
  refine ⟨orientationP12 hm hn, ?_, .inl ?_⟩
  · refine ⟨fun a a₁ a₂ hA₁ hA₂ h₁ h₂ hc ↦ ?_,
      fun a a₁ a₂ _ _ h₁ h₂ _ ↦ by
        dsimp [orientationP12] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, h⟩ | ⟨rfl, h⟩
        exacts [rfl, (fin_one_ne_two hm h).elim, (fin_one_ne_two hm h.symm).elim, rfl],
      fun b b₁ b₂ _ _ h₁ h₂ _ ↦ by
        dsimp [orientationP12] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩
        exacts [rfl, (fin_zero_ne_one (by omega) h).elim,
          (fin_zero_ne_one (by omega) h.symm).elim, rfl],
      fun b b₁ b₂ _ _ h₁ h₂ _ ↦ by
        dsimp [orientationP12] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, h⟩ | ⟨rfl, h⟩
        exacts [rfl, (fin_one_ne_two hn h).elim, (fin_one_ne_two hn h.symm).elim, rfl]⟩
    dsimp [orientationP12] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rfl
    · exact (colorMap_P12_ne hm hn hA₁ hA₂ hc).elim
    · exact (colorMap_P12_ne hm hn hA₂ hA₁ hc.symm).elim
    · rfl
  · rw [ProductSubstructure.Orientation.hasGirthPair_def,
      ugirth_horizAB_subpartitionP12, halfGirth_middleLink_subpartitionP12]
    simp

/-- Card-2 validity (`lemma:card2subpartitions`): `subpartitionP13 hm hn` is valid. -/
theorem isValid_subpartitionP13 {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    (subpartitionP13 hm hn).IsValid := by
  rw [ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
  refine ⟨orientationP13 hm hn, ?_, .inl ?_⟩
  · refine ⟨fun a a₁ a₂ _ _ h₁ h₂ _ ↦ by
        dsimp [orientationP13] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩
        exacts [rfl, (fin_zero_ne_two hm h).elim, (fin_zero_ne_two hm h.symm).elim, rfl],
      fun a a₁ a₂ _ _ h₁ h₂ _ ↦ by
        dsimp [orientationP13] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, h⟩ | ⟨rfl, h⟩
        exacts [rfl, (fin_zero_ne_one (by omega) h.symm).elim,
          (fin_zero_ne_one (by omega) h).elim, rfl],
      fun b b₁ b₂ _ _ h₁ h₂ _ ↦ by
        dsimp [orientationP13] at h₁ h₂; exact h₁.2.trans h₂.2.symm,
      fun b b₁ b₂ _ _ h₁ h₂ _ ↦ by
        dsimp [orientationP13] at h₁ h₂; exact h₁.1.trans h₂.1.symm⟩
  · rw [ProductSubstructure.Orientation.hasGirthPair_def,
      ugirth_horizAB_subpartitionP13, halfGirth_middleLink_subpartitionP13]
    simp

private lemma P11_edgeSetA_ncard {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (subpartitionP11 hm hn).undirHorizGraphA.edgeSet.ncard = 1 :=
  edgeSet_ncard_eq_one_of_pair (undirHorizGraphA_P11 hm hn)

private lemma P12_edgeSetA_ncard {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (subpartitionP12 hm hn).undirHorizGraphA.edgeSet.ncard = 2 :=
  edgeSet_ncard_eq_two_of_two_pairs (sym2_pair_zero_one_ne_zero_two hm) (undirHorizGraphA_P12 hm hn)

private lemma P12_edgeSetB_ncard {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (subpartitionP12 hm hn).undirHorizGraphB.edgeSet.ncard = 2 :=
  edgeSet_ncard_eq_two_of_two_pairs (sym2_pair_zero_one_ne_one_two hn) (undirHorizGraphB_P12 hm hn)

private lemma P13_edgeSetA_ncard {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    (subpartitionP13 hm hn).undirHorizGraphA.edgeSet.ncard = 2 :=
  edgeSet_ncard_eq_two_of_two_pairs (sym2_pair_zero_one_ne_zero_two hm) (undirHorizGraphA_P13 hm hn)

private lemma P13_edgeSetB_ncard {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    (subpartitionP13 hm hn).undirHorizGraphB.edgeSet.ncard = 1 :=
  edgeSet_ncard_eq_one_of_pair (undirHorizGraphB_P13 hm hn)

/-- `subpartitionP11` and `subpartitionP12` are not isomorphic (`|E_A| = 1` vs `2`). -/
theorem not_subpartitionIso_P11_P12 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ¬ (subpartitionP11 (by omega : 2 ≤ m) hn).SubpartitionIso (subpartitionP12 hm hn) := by
  intro h; have eq := h.undirHorizGraphA_edgeSet_ncard_eq
  rw [P11_edgeSetA_ncard, P12_edgeSetA_ncard] at eq; omega

/-- `subpartitionP11` and `subpartitionP13` are not isomorphic (`|E_A| = 1` vs `2`). -/
theorem not_subpartitionIso_P11_P13 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ¬ (subpartitionP11 (by omega : 2 ≤ m) hn).SubpartitionIso
      (subpartitionP13 hm (by omega : 2 ≤ n)) := by
  intro h; have eq := h.undirHorizGraphA_edgeSet_ncard_eq
  rw [P11_edgeSetA_ncard, P13_edgeSetA_ncard] at eq; omega

/-- `subpartitionP12` and `subpartitionP13` are not isomorphic (`|E_B| = 2` vs `1`). -/
theorem not_subpartitionIso_P12_P13 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ¬ (subpartitionP12 hm hn).SubpartitionIso (subpartitionP13 hm (by omega : 2 ≤ n)) := by
  intro h; have eq := h.undirHorizGraphB_edgeSet_ncard_eq
  rw [P12_edgeSetB_ncard, P13_edgeSetB_ncard] at eq; omega

private lemma card_two_shared_corner_coords {m n : ℕ} {P : ProductSubstructure (Fin m) (Fin n)}
    (hcard : P.cells.card = 2) (h2 : ∀ C ∈ P.cells, C.card = 2) (hvalid : P.IsValid)
    {C₁ C₂ : Finset (Fin m × Fin n)} (hC₁ : C₁ ∈ P.cells) (hC₂ : C₂ ∈ P.cells) (hneC : C₁ ≠ C₂)
    {a₁ a₂ : Fin m} {b₁ b₂ : Fin n} (h₁₁ : (a₁, b₁) ∈ C₁) (h₂₂ : (a₂, b₂) ∈ C₁)
    (hne₁ : (a₁, b₁) ≠ (a₂, b₂)) (h₁₂ : (a₁, b₂) ∈ C₂) :
    ∃ (a₃ : Fin m) (b₃ : Fin n),
      P.cells = {{(a₁, b₁), (a₂, b₂)}, {(a₁, b₂), (a₃, b₃)}} ∧
      a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₁ ≠ a₃ ∧ b₂ ≠ b₃ ∧ (a₃ ≠ a₂ ∨ b₃ ≠ b₁) := by
  classical
  obtain ⟨ha₁₂, hb₁₂⟩ := isDisjointVertexCell_iff.mp (P.disjointVertex hC₁) h₁₁ h₂₂ hne₁
  have hC₁eq : C₁ = {(a₁, b₁), (a₂, b₂)} := (Finset.eq_of_subset_of_card_le
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    (by rw [h2 C₁ hC₁, Finset.card_pair hne₁])).symm
  obtain ⟨x, y, hxy, hC₂eq⟩ := Finset.card_eq_two.mp (h2 C₂ hC₂)
  have hx12 : (a₁, b₂) = x ∨ (a₁, b₂) = y := by
    rw [hC₂eq, Finset.mem_insert, Finset.mem_singleton] at h₁₂; exact h₁₂
  obtain ⟨⟨a₃, b₃⟩, hne₂, hC₂eq'⟩ : ∃ p : Fin m × Fin n, (a₁, b₂) ≠ p ∧ C₂ = {(a₁, b₂), p} := by
    rcases hx12 with rfl | rfl
    · exact ⟨y, hxy, hC₂eq⟩
    · exact ⟨x, hxy.symm, by rw [hC₂eq, Finset.pair_comm]⟩
  have hdv₂ := isDisjointVertexCell_iff.mp (P.disjointVertex hC₂) h₁₂ (by simp [hC₂eq']) hne₂
  have hPeq : P.cells = {C₁, C₂} := (Finset.eq_of_subset_of_card_le
    (fun C hC ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl <;> assumption)
    (by rw [Finset.card_pair hneC, hcard])).symm
  have hne_cross : (a₃, b₃) ≠ (a₂, b₁) := by
    rintro hcross
    obtain ⟨O, _, _, _⟩ := hvalid
    have h21 : (a₂, b₁) ∈ C₂ := hcross ▸ (by simp [hC₂eq'])
    have hne' : (a₁, b₂) ≠ (a₂, b₁) := fun h ↦ ha₁₂ (Prod.mk.inj h).1
    rcases O.compat hC₁ (h2 C₁ hC₁) h₁₁ h₂₂ hne₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases O.compat hC₂ (h2 C₂ hC₂) h₁₂ h21 hne' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    exacts [O.isOrientationB.isOriented.not_adj_symm hb hb',
      O.isOrientationA.isOriented.not_adj_symm ha ha',
      O.isOrientationA.isOriented.not_adj_symm ha ha',
      O.isOrientationB.isOriented.not_adj_symm hb hb']
  have hor : a₃ ≠ a₂ ∨ b₃ ≠ b₁ := by
    by_contra hnot; push Not at hnot
    exact hne_cross (Prod.ext hnot.1 hnot.2)
  exact ⟨a₃, b₃, by rw [hPeq, hC₁eq, hC₂eq'], ha₁₂, hb₁₂, hdv₂.1, hdv₂.2, hor⟩

/-- Any valid card-`2` `2`-cell subpartition whose second cell covers the complementary corner
`(a₁, b₂)` of `C₁ = {(a₁, b₁), (a₂, b₂)}` requires `3 ≤ m ∨ 3 ≤ n`. -/
theorem three_le_left_or_right_of_card_two_shared_corner {m n : ℕ}
    {P : ProductSubstructure (Fin m) (Fin n)} (hcard : P.cells.card = 2)
    (h2 : ∀ C ∈ P.cells, C.card = 2) (hvalid : P.IsValid)
    {C₁ C₂ : Finset (Fin m × Fin n)} (hC₁ : C₁ ∈ P.cells) (hC₂ : C₂ ∈ P.cells) (hneC : C₁ ≠ C₂)
    {a₁ a₂ : Fin m} {b₁ b₂ : Fin n} (h₁₁ : (a₁, b₁) ∈ C₁) (h₂₂ : (a₂, b₂) ∈ C₁)
    (hne₁ : (a₁, b₁) ≠ (a₂, b₂)) (h₁₂ : (a₁, b₂) ∈ C₂) :
    3 ≤ m ∨ 3 ≤ n := by
  obtain ⟨a₃, b₃, _, ha₁₂, hb₁₂, ha₁₃, hb₂₃, ha₃₂ | hb₃₁⟩ :=
    card_two_shared_corner_coords hcard h2 hvalid hC₁ hC₂ hneC h₁₁ h₂₂ hne₁ h₁₂
  · left
    have hc : ({a₁, a₂, a₃} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair ha₃₂.symm]
      simp [ha₁₂, ha₁₃]
    simpa [← hc] using Finset.card_le_univ ({a₁, a₂, a₃} : Finset (Fin m))
  · right
    have hc : ({b₁, b₂, b₃} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hb₂₃]
      simp [hb₁₂, hb₃₁.symm]
    simpa [← hc] using Finset.card_le_univ ({b₁, b₂, b₃} : Finset (Fin n))

/-- Card-2 classification (`lemma:card2subpartitions`): every valid card-`2` `2`-cell subpartition
on `Fin m × Fin n` (`3 ≤ m, 3 ≤ n`) whose second cell covers `(a₁, b₂)` is isomorphic to
`subpartitionP11`, `subpartitionP12`, or `subpartitionP13`. -/
theorem exists_subpartitionIso_card_two_of_shared_corner {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {P : ProductSubstructure (Fin m) (Fin n)} (hcard : P.cells.card = 2)
    (h2 : ∀ C ∈ P.cells, C.card = 2) (hvalid : P.IsValid)
    {C₁ C₂ : Finset (Fin m × Fin n)} (hC₁ : C₁ ∈ P.cells) (hC₂ : C₂ ∈ P.cells) (hneC : C₁ ≠ C₂)
    {a₁ a₂ : Fin m} {b₁ b₂ : Fin n} (h₁₁ : (a₁, b₁) ∈ C₁) (h₂₂ : (a₂, b₂) ∈ C₁)
    (hne₁ : (a₁, b₁) ≠ (a₂, b₂)) (h₁₂ : (a₁, b₂) ∈ C₂) :
    P.SubpartitionIso (subpartitionP11 (by omega : 2 ≤ m) hn) ∨
      P.SubpartitionIso (subpartitionP12 hm hn) ∨
      P.SubpartitionIso (subpartitionP13 hm (by omega : 2 ≤ n)) := by
  obtain ⟨a₃, b₃, hP, ha₁₂, hb₁₂, ha₁₃, hb₂₃, hor⟩ :=
    card_two_shared_corner_coords hcard h2 hvalid hC₁ hC₂ hneC h₁₁ h₂₂ hne₁ h₁₂
  by_cases ha : a₃ = a₂
  · subst ha
    have hb₃₁ : b₃ ≠ b₁ := hor.resolve_left (not_not.mpr rfl)
    obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_of_two ha₁₂ (fin_zero_ne_one (by omega : 2 ≤ m))
    obtain ⟨τ, hτ1, hτ2, hτ3⟩ := exists_perm_of_three hb₁₂ hb₃₁.symm hb₂₃
      (fin_zero_ne_one (by omega)) (fin_zero_ne_two hn) (fin_one_ne_two hn)
    left; rw [ProductSubstructure.subpartitionIso_iff]
    exact ⟨σ, τ, (mapEquiv_twoCells σ τ hP (cells_subpartitionP11 (by omega) hn)
      (Prod.ext hσ1 hτ1) (Prod.ext hσ2 hτ2) (Prod.ext hσ1 hτ2) (Prod.ext hσ2 hτ3)).symm⟩
  · by_cases hb : b₃ = b₁
    · subst hb
      obtain ⟨σ, hσ1, hσ2, hσ3⟩ := exists_perm_of_three ha₁₂ ha₁₃ (Ne.symm ha)
        (fin_zero_ne_one (by omega)) (fin_zero_ne_two hm) (fin_one_ne_two hm)
      obtain ⟨τ, hτ1, hτ2⟩ := exists_perm_of_two hb₁₂ (fin_zero_ne_one (by omega : 2 ≤ n))
      right; right; rw [ProductSubstructure.subpartitionIso_iff]
      exact ⟨σ, τ, (mapEquiv_twoCells σ τ hP (cells_subpartitionP13 hm (by omega))
        (Prod.ext hσ1 hτ1) (Prod.ext hσ2 hτ2) (Prod.ext hσ1 hτ2) (Prod.ext hσ3 hτ1)).symm⟩
    · obtain ⟨σ, hσ1, hσ2, hσ3⟩ := exists_perm_of_three ha₁₂ ha₁₃ (Ne.symm ha)
        (fin_zero_ne_one (by omega)) (fin_zero_ne_two hm) (fin_one_ne_two hm)
      obtain ⟨τ, hτ1, hτ2, hτ3⟩ := exists_perm_of_three hb₁₂ (Ne.symm hb) hb₂₃
        (fin_zero_ne_one (by omega)) (fin_zero_ne_two hn) (fin_one_ne_two hn)
      right; left; rw [ProductSubstructure.subpartitionIso_iff]
      exact ⟨σ, τ, (mapEquiv_twoCells σ τ hP (cells_subpartitionP12 hm hn)
        (Prod.ext hσ1 hτ1) (Prod.ext hσ2 hτ2) (Prod.ext hσ1 hτ2) (Prod.ext hσ3 hτ3)).symm⟩

private lemma undirHorizGraphA_disjointTwoCellPair (a a' : Fin 4) :
    disjointTwoCellPair.undirHorizGraphA.Adj a a' ↔
      (a = 0 ∧ a' = 1) ∨ (a = 1 ∧ a' = 0) ∨ (a = 2 ∧ a' = 3) ∨ (a = 3 ∧ a' = 2) :=
  undirHorizGraphA_twoCells_adj cells_disjointTwoCellPair (by decide) (by decide) a a'

private lemma undirHorizGraphB_disjointTwoCellPair (b b' : Fin 4) :
    disjointTwoCellPair.undirHorizGraphB.Adj b b' ↔
      (b = 0 ∧ b' = 1) ∨ (b = 1 ∧ b' = 0) ∨ (b = 2 ∧ b' = 3) ∨ (b = 3 ∧ b' = 2) :=
  undirHorizGraphB_twoCells_adj cells_disjointTwoCellPair (by decide) (by decide) b b'

/-- Compatible orientation on `disjointTwoCellPair` (`0 → 1`, `2 → 3` on both factors). -/
def orientationDisjointTwoCellPair : disjointTwoCellPair.Orientation where
  horizA := ⟨fun a a' ↦ (a = 0 ∧ a' = 1) ∨ (a = 2 ∧ a' = 3)⟩
  horizB := ⟨fun b b' ↦ (b = 0 ∧ b' = 1) ∨ (b = 2 ∧ b' = 3)⟩
  isOrientationA := isOrientationOf_of_pairs (fun x y ↦ by dsimp; revert x y; decide)
    (fun a a' ↦ by dsimp; rw [undirHorizGraphA_disjointTwoCellPair]; tauto)
  isOrientationB := isOrientationOf_of_pairs (fun x y ↦ by dsimp; revert x y; decide)
    (fun b b' ↦ by dsimp; rw [undirHorizGraphB_disjointTwoCellPair]; tauto)
  compat C hC _ a a' b b' h1 h2 hne := by
    rw [cells_disjointTwoCellPair, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hne rfl).elim, .inl ⟨.inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩,
        .inr ⟨.inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩, (hne rfl).elim]
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hne rfl).elim, .inl ⟨.inr ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩,
        .inr ⟨.inr ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩, (hne rfl).elim]

/-- `disjointTwoCellPair` has acyclic middle link (`halfGirth = ⊤`). -/
theorem halfGirth_middleLink_disjointTwoCellPair (O : disjointTwoCellPair.Orientation) :
    halfGirth O.middleLink = ⊤ := by
  refine halfGirth_eq_top_of_egirth_eq_top
    (egirth_middleLink_eq_top_of_matching O (fun a a₁ a₂ h1 h2 ↦ ?_) (fun b b₁ b₂ h1 h2 ↦ ?_))
  · rw [undirHorizGraphA_disjointTwoCellPair] at h1 h2; revert a a₁ a₂ h1 h2; decide
  · rw [undirHorizGraphB_disjointTwoCellPair] at h1 h2; revert b b₁ b₂ h1 h2; decide

/-- `disjointTwoCellPair` is valid, showing that unconstrained card-`2` uniqueness requires a
shared-corner hypothesis. -/
theorem isValid_disjointTwoCellPair : disjointTwoCellPair.IsValid := by
  rw [ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
  refine ⟨orientationDisjointTwoCellPair, ?_, .inl ?_⟩
  · refine ⟨fun a a₁ a₂ _ _ h1 h2 _ ↦ ?_, fun a a₁ a₂ _ _ h1 h2 _ ↦ ?_,
        fun b b₁ b₂ _ _ h1 h2 _ ↦ ?_, fun b b₁ b₂ _ _ h1 h2 _ ↦ ?_⟩ <;>
      · dsimp [orientationDisjointTwoCellPair] at h1 h2
        clear * - h1 h2
        decide +revert
  · have hA : disjointTwoCellPair.undirHorizGraphA.egirth = ⊤ :=
      egirth_eq_top_of_two_edges undirHorizGraphA_disjointTwoCellPair
    have hB : disjointTwoCellPair.undirHorizGraphB.egirth = ⊤ :=
      egirth_eq_top_of_two_edges undirHorizGraphB_disjointTwoCellPair
    rw [ProductSubstructure.Orientation.hasGirthPair_def,
      orientationDisjointTwoCellPair.ugirth_horizAB, hA, hB,
      halfGirth_middleLink_disjointTwoCellPair]
    simp

private lemma disjointTwoCellPair_edgeSetA_ncard :
    disjointTwoCellPair.undirHorizGraphA.edgeSet.ncard = 2 :=
  edgeSet_ncard_eq_two_of_two_pairs (by decide) undirHorizGraphA_disjointTwoCellPair

private lemma disjointTwoCellPair_edgeSetB_ncard :
    disjointTwoCellPair.undirHorizGraphB.edgeSet.ncard = 2 :=
  edgeSet_ncard_eq_two_of_two_pairs (by decide) undirHorizGraphB_disjointTwoCellPair

/-- `disjointTwoCellPair` is not isomorphic to `subpartitionP11` on `Fin 4 × Fin 4`. -/
theorem not_subpartitionIso_disjointTwoCellPair_P11 :
    ¬ disjointTwoCellPair.SubpartitionIso
      (subpartitionP11 (by decide : 2 ≤ 4) (by decide : 3 ≤ 4)) := by
  intro h; have eq := h.undirHorizGraphA_edgeSet_ncard_eq
  rw [disjointTwoCellPair_edgeSetA_ncard, P11_edgeSetA_ncard] at eq; omega

/-- `disjointTwoCellPair` is not isomorphic to `subpartitionP12` on `Fin 4 × Fin 4` (its
`A`-graph is a matching of max degree `1`, whereas `subpartitionP12` has degree `2` at `0`). -/
theorem not_subpartitionIso_disjointTwoCellPair_P12 :
    ¬ disjointTwoCellPair.SubpartitionIso
      (subpartitionP12 (by decide : 3 ≤ 4) (by decide : 3 ≤ 4)) := by
  intro h
  rw [ProductSubstructure.subpartitionIso_iff] at h
  rcases h with ⟨σ, τ, hmap⟩
  have hadj1 : (subpartitionP12 (by decide : 3 ≤ 4) (by decide : 3 ≤ 4)).undirHorizGraphA.Adj 0 1 :=
    (undirHorizGraphA_P12 _ _ _ _).mpr (.inl ⟨rfl, rfl⟩)
  have hadj2 : (subpartitionP12 (by decide : 3 ≤ 4) (by decide : 3 ≤ 4)).undirHorizGraphA.Adj 0 2 :=
    (undirHorizGraphA_P12 _ _ _ _).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  rw [hmap, ProductSubstructure.undirHorizGraphA_mapEquiv_adj,
    undirHorizGraphA_disjointTwoCellPair] at hadj1 hadj2
  have h12 : σ.symm (1 : Fin 4) ≠ σ.symm 2 := fun h ↦
    (by decide : (1 : Fin 4) ≠ 2) (σ.symm.injective h)
  rcases hadj1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
    rcases hadj2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
    first | exact h12 (h1b.trans h2b.symm) | exact absurd (h1a.symm.trans h2a) (by decide)

/-- `disjointTwoCellPair` is not isomorphic to `subpartitionP13` on `Fin 4 × Fin 4`. -/
theorem not_subpartitionIso_disjointTwoCellPair_P13 :
    ¬ disjointTwoCellPair.SubpartitionIso
      (subpartitionP13 (by decide : 3 ≤ 4) (by decide : 2 ≤ 4)) := by
  intro h; have eq := h.undirHorizGraphB_edgeSet_ncard_eq
  rw [disjointTwoCellPair_edgeSetB_ncard, P13_edgeSetB_ncard] at eq; omega

end Card2Classification

end Papers.arxiv_2501_07646
