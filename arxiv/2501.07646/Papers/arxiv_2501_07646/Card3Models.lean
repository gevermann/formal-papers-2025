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

public import Papers.arxiv_2501_07646.Card3Invalidity

/-!
# Valid Card-3 Subpartition Models, Girths, Isomorphisms, and Non-Isomorphisms

Explicit compatible orientations, exact middle-link half-girths (`3` for `P115`, `P123`, `P125`,
`P135`, `P137`; `4` for `P127`), validity proofs (`P.IsValid`), isomorphism equivalences collapsing
the valid candidates to three isomorphism classes (`P115 ≅ P123`, `P125 ≅ P135 ≅ P137`), and
pairwise non-isomorphisms among `P115`, `P125`, and `P127`, following Section 4.1 of Manisha
Garg and Igor Mineyev, *"On zero-divisors and
units in group rings of torsion-free CAT(0) groups"*, `arXiv:2501.07646v2` under standard Lean
axioms.

## Main declarations

- **Valid models and middle-link half-girths**: `orientationP115`,
  `halfGirth_middleLink_subpartitionP115`, `isValid_subpartitionP115`, `orientationP125`,
  `halfGirth_middleLink_subpartitionP125`, `isValid_subpartitionP125`, `orientationP127`,
  `halfGirth_middleLink_subpartitionP127`, `isValid_subpartitionP127`.
- **Isomorphisms collapsing to `3` classes**: `subpartitionIso_P115_P123`,
  `isValid_subpartitionP123`, `halfGirth_middleLink_subpartitionP123`, `subpartitionIso_P125_P135`,
  `isValid_subpartitionP135`, `halfGirth_middleLink_subpartitionP135`, `subpartitionIso_P135_P137`,
  `isValid_subpartitionP137`, `halfGirth_middleLink_subpartitionP137`.
- **Mutual non-isomorphisms**: `not_subpartitionIso_P115_P125`, `not_subpartitionIso_P115_P127`,
  `not_subpartitionIso_P125_P127`.

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`, Section 4.1, lines 1464--1541,
  `girth5p12.pdf`, `girth5c13children.tex`, `tree.tex`).
- Discrepancy noted: `main.tex` line 1536 lists five classes `P_{115}, P_{123}, P_{125}, P_{127},
  P_{135}` (omitting `P_{137}` from `tree.tex`), whereas `P_{115} ≅ P_{123}` and
  `P_{125} ≅ P_{135} ≅ P_{137}` reduce them to three isomorphism classes.
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646

open SimpleGraph

section Helpers

private lemma card_filter_le_one_no_bipartite_four_cycle {L R : Type*} [Fintype L]
    {G : SimpleGraph (L ⊕ R)} (hbip : ∀ ⦃u v : L ⊕ R⦄, G.Adj u v → u.isLeft ≠ v.isLeft)
    {k : ℕ} (mv : Fin k → R) (hinj : Function.Injective mv) (inc : Fin k → L → Bool)
    (hsurj : ∀ (u : L) (m : R), G.Adj (.inl u) (.inr m) → ∃ i : Fin k, m = mv i ∧ inc i u = true)
    (huniq : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ →
      (Finset.univ.filter fun u : L ↦ inc i₁ u && inc i₂ u).card ≤ 1) :
    (6 : ℕ∞) ≤ G.egirth := by
  refine six_le_egirth_of_no_bipartite_four_cycle hbip fun u₁ u₂ m₁ m₂ hu hm h11 h21 h12 h22 ↦ ?_
  obtain ⟨i₁, hm₁, hi11⟩ := hsurj u₁ m₁ h11
  obtain ⟨j₁, hj1, hi21⟩ := hsurj u₂ m₁ h21
  obtain ⟨i₂, hm₂, hi12⟩ := hsurj u₁ m₂ h12
  obtain ⟨j₂, hj2, hi22⟩ := hsurj u₂ m₂ h22
  obtain rfl : i₁ = j₁ := hinj (hm₁.symm.trans hj1)
  obtain rfl : i₂ = j₂ := hinj (hm₂.symm.trans hj2)
  have h12i : i₁ ≠ i₂ := fun h ↦ by subst h; exact hm (hm₁.trans hm₂.symm)
  have hm1 : u₁ ∈ Finset.univ.filter fun u : L ↦ inc i₁ u && inc i₂ u :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi11, hi12]⟩
  have hm2 : u₂ ∈ Finset.univ.filter fun u : L ↦ inc i₁ u && inc i₂ u :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi21, hi22]⟩
  have h2 := Finset.one_lt_card.mpr ⟨u₁, hm1, u₂, hm2, hu⟩
  exact absurd (h2.trans_le (huniq i₁ i₂ h12i)) (Nat.lt_irrefl 1)

private lemma middleLink_adj_bip {A B : Type*} [Fintype A] [Fintype B]
    {P : ProductSubstructure A B} (O : P.Orientation) :
    ∀ ⦃u v : (A ⊕ B) ⊕ P.MiddleVert⦄, O.middleLink.Adj u v → u.isLeft ≠ v.isLeft := by
  rintro (v₁ | m₁) (v₂ | m₂) h <;> simp at h ⊢

private lemma egirth_three_fin4_star_B {G : SimpleGraph (Fin 4)}
    (hadj : ∀ x y : Fin 4, G.Adj x y ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
      (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0)) :
    G.egirth = ⊤ := by
  let layer : Fin 4 → ℕ
    | 0 => 2
    | 1 => 1
    | 2 => 0
    | 3 => 3
  refine egirth_eq_top_of_layer layer fun v u₁ u₂ h1 h2 l1 l2 ↦ ?_
  rw [hadj] at h1 h2
  clear hadj
  revert v u₁ u₂ h1 h2 l1 l2
  decide

private lemma egirth_three_fin4_star_A {G : SimpleGraph (Fin 4)}
    (hadj : ∀ x y : Fin 4, G.Adj x y ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
      (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1)) :
    G.egirth = ⊤ := by
  let layer : Fin 4 → ℕ
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 0
  refine egirth_eq_top_of_layer layer fun v u₁ u₂ h1 h2 l1 l2 ↦ ?_
  rw [hadj] at h1 h2
  clear hadj
  revert v u₁ u₂ h1 h2 l1 l2
  decide

end Helpers

section P115Model

/-- Compatible orientation on `subpartitionP115` (`A`: `0 → 1, 1 → 2`; `B`: `0 → 1, 1 → 2, 0 → 3`).
-/
def orientationP115 : subpartitionP115.Orientation :=
  mkThreeCellOrientationFin4 cells_subpartitionP115
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)))
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 3)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma colorMap_P115_ne (h1 : subpartitionP115.undirHorizGraphA.Adj 0 1)
    (h2 : subpartitionP115.undirHorizGraphA.Adj 1 2) :
    subpartitionP115.colorMap (Sum.inl ⟨s(0, 1), h1⟩) ≠
      subpartitionP115.colorMap (Sum.inl ⟨s(1, 2), h2⟩) := by
  let fA : Sym2 (Fin 4) → Bool := fun e ↦ decide (e = s(1, 2))
  let fB : Sym2 (Fin 4) → Bool := fun e ↦ decide (e = s(0, 3))
  intro heq
  have hinv := colorMap_invariant fA fB (fun C hC _ a a' b b' ha hb hne ↦ by
    rw [cells_subpartitionP115, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb <;>
      rcases pair_adj_A_mp ha hb hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases pair_adj_B_mp ha hb hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide) heq
  simp [fA] at hinv

/-- Every orientation of `subpartitionP115` has middle-link half-girth equal to `3`. -/
theorem halfGirth_middleLink_subpartitionP115 (O : subpartitionP115.Orientation) :
    halfGirth O.middleLink = 3 := by
  rw [O.halfGirth_middleLink_eq orientationP115]
  have ha01 : orientationP115.horizA.Adj 0 1 := by simp [orientationP115]
  have ha12 : orientationP115.horizA.Adj 1 2 := by simp [orientationP115]
  have hb01 : orientationP115.horizB.Adj 0 1 := by simp [orientationP115]
  have hb12 : orientationP115.horizB.Adj 1 2 := by simp [orientationP115]
  have hb03 : orientationP115.horizB.Adj 0 3 := by simp [orientationP115]
  let haA01 := orientationP115.isOrientationA.adj_of_adj ha01
  let haA12 := orientationP115.isOrientationA.adj_of_adj ha12
  let hbB01 := orientationP115.isOrientationB.adj_of_adj hb01
  let hbB12 := orientationP115.isOrientationB.adj_of_adj hb12
  let hbB03 := orientationP115.isOrientationB.adj_of_adj hb03
  let c₀ := subpartitionP115.colorMap (Sum.inl ⟨s(0, 1), haA01⟩)
  let c₁ := subpartitionP115.colorMap (Sum.inl ⟨s(1, 2), haA12⟩)
  have hcne : c₀ ≠ c₁ := colorMap_P115_ne haA01 haA12
  have hcB01 : subpartitionP115.colorMap (Sum.inr ⟨s(0, 1), hbB01⟩) = c₀ :=
    (ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := subpartitionP115)
      (C := {(0, 0), (1, 1)}) (by simp) (by decide) (by simp) (by simp) (by decide)).symm
  have hcB12 : subpartitionP115.colorMap (Sum.inr ⟨s(1, 2), hbB12⟩) = c₀ :=
    (ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := subpartitionP115)
      (C := {(0, 1), (1, 2)}) (by simp) (by decide) (by simp) (by simp) (by decide)).symm
  have hcB03 : subpartitionP115.colorMap (Sum.inr ⟨s(0, 3), hbB03⟩) = c₁ :=
    (ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := subpartitionP115)
      (C := {(1, 0), (2, 3)}) (by simp) (by decide) (by simp) (by simp) (by decide)).symm
  have hle : halfGirth orientationP115.middleLink ≤ 3 := by
    obtain ⟨_, hb0o, ha1i, hb1i⟩ := orientationP115.middleAdj_of_mem_twoCell_of_horizA_adj
      (C := {(0, 0), (1, 1)}) (b := 0) (b' := 1)
      (by simp) (by decide) (by simp) (by simp) (by decide) ha01
    obtain ⟨_, hb1o, _, _⟩ := orientationP115.middleAdj_of_mem_twoCell_of_horizA_adj
      (C := {(0, 1), (1, 2)}) (b := 1) (b' := 2)
      (by simp) (by decide) (by simp) (by simp) (by decide) ha01
    obtain ⟨ha1o', hb0o', _, _⟩ := orientationP115.middleAdj_of_mem_twoCell_of_horizA_adj
      (C := {(1, 0), (2, 3)}) (b := 0) (b' := 3)
      (by simp) (by decide) (by simp) (by simp) (by decide) ha12
    refine halfGirth_le_three_of_bipartite_six_cycle
      (u₁ := Sum.inr 0) (u₂ := Sum.inr 1) (u₃ := Sum.inl 1)
      (by decide) (by decide) (by decide) (fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2)
      ((orientationP115.middleLink_adj_inl_inr _ _).mpr hb0o)
      ((orientationP115.middleLink_adj_inl_inr _ _).mpr hb1o)
      ((orientationP115.middleLink_adj_inl_inr _ _).mpr hb1i)
      ((orientationP115.middleLink_adj_inl_inr _ _).mpr ha1i)
      ((orientationP115.middleLink_adj_inl_inr _ _).mpr ha1o')
      ((orientationP115.middleLink_adj_inl_inr _ _).mpr hb0o')
  have hge : ((3 : ℕ) : ℝ≥0∞) ≤ halfGirth orientationP115.middleLink := by
    rw [natCast_le_halfGirth_iff]
    let mv : Fin 4 → subpartitionP115.MiddleVert
      | 0 => (c₀, .outDir)
      | 1 => (c₀, .inDir)
      | 2 => (c₁, .outDir)
      | 3 => (c₁, .inDir)
    have hinj : Function.Injective mv := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [mv] at hij
      all_goals first
        | rfl
        | exact absurd hij (fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2)
        | exact absurd (Prod.mk.inj hij).1 hcne
        | exact absurd (Prod.mk.inj hij).1 hcne.symm
    let inc : Fin 4 → (Fin 4 ⊕ Fin 4) → Bool
      | 0, u => decide (u = .inl 0 ∨ u = .inr 0 ∨ u = .inr 1)
      | 1, u => decide (u = .inl 1 ∨ u = .inr 1 ∨ u = .inr 2)
      | 2, u => decide (u = .inl 1 ∨ u = .inr 0)
      | 3, u => decide (u = .inl 2 ∨ u = .inr 3)
    have hsurj : ∀ (u : Fin 4 ⊕ Fin 4) (m : subpartitionP115.MiddleVert),
        orientationP115.middleLink.Adj (.inl u) (.inr m) →
          ∃ i : Fin 4, m = mv i ∧ inc i u = true := by
      intro u m hm
      rw [orientationP115.middleLink_adj_inl_inr] at hm
      rcases u with a | b <;> rcases m with ⟨c, _ | _⟩
      · rw [orientationP115.middleAdj_inl_inDir] at hm; obtain ⟨x, _, hx, rfl⟩ := hm
        simp only [orientationP115, horizA_adj_mkThreeCellOrientationFin4] at hx
        have hxs : (x = 0 ∧ a = 1) ∨ (x = 1 ∧ a = 2) := by clear * - hx; revert x a hx; decide
        rcases hxs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨3, rfl, rfl⟩
      · rw [orientationP115.middleAdj_inl_outDir] at hm; obtain ⟨y, _, hy, rfl⟩ := hm
        simp only [orientationP115, horizA_adj_mkThreeCellOrientationFin4] at hy
        have hys : (a = 0 ∧ y = 1) ∨ (a = 1 ∧ y = 2) := by clear * - hy; revert a y hy; decide
        rcases hys with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
      · rw [orientationP115.middleAdj_inr_inDir] at hm; obtain ⟨x, _, hx, rfl⟩ := hm
        simp only [orientationP115, horizB_adj_mkThreeCellOrientationFin4] at hx
        have hxs : (x = 0 ∧ b = 1) ∨ (x = 1 ∧ b = 2) ∨ (x = 0 ∧ b = 3) := by
          clear * - hx; revert x b hx; decide
        rcases hxs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨1, congrArg (·, MiddleDir.inDir) hcB01, rfl⟩
        · exact ⟨1, congrArg (·, MiddleDir.inDir) hcB12, rfl⟩
        · exact ⟨3, congrArg (·, MiddleDir.inDir) hcB03, rfl⟩
      · rw [orientationP115.middleAdj_inr_outDir] at hm; obtain ⟨y, _, hy, rfl⟩ := hm
        simp only [orientationP115, horizB_adj_mkThreeCellOrientationFin4] at hy
        have hys : (b = 0 ∧ y = 1) ∨ (b = 1 ∧ y = 2) ∨ (b = 0 ∧ y = 3) := by
          clear * - hy; revert b y hy; decide
        rcases hys with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, congrArg (·, MiddleDir.outDir) hcB01, rfl⟩
        · exact ⟨0, congrArg (·, MiddleDir.outDir) hcB12, rfl⟩
        · exact ⟨2, congrArg (·, MiddleDir.outDir) hcB03, rfl⟩
    simpa using card_filter_le_one_no_bipartite_four_cycle (middleLink_adj_bip orientationP115)
      mv hinj inc hsurj (by decide)
  exact le_antisymm hle (by simpa using hge)

private lemma undirHorizGraphA_P115 (a a' : Fin 4) :
    subpartitionP115.undirHorizGraphA.Adj a a' ↔
      (a = 0 ∧ a' = 1) ∨ (a = 1 ∧ a' = 0) ∨ (a = 1 ∧ a' = 2) ∨ (a = 2 ∧ a' = 1) := by
  have h := undirHorizGraphA_threeCells_adj cells_subpartitionP115
    (by decide) (by decide) (by decide) a a'
  tauto

private lemma undirHorizGraphB_P115 (b b' : Fin 4) :
    subpartitionP115.undirHorizGraphB.Adj b b' ↔
      (b = 0 ∧ b' = 1) ∨ (b = 1 ∧ b' = 0) ∨ (b = 1 ∧ b' = 2) ∨ (b = 2 ∧ b' = 1) ∨
      (b = 0 ∧ b' = 3) ∨ (b = 3 ∧ b' = 0) :=
  undirHorizGraphB_threeCells_adj cells_subpartitionP115 (by decide) (by decide) (by decide) b b'

/-- Card-3 validity (`lemma:card3subpartitions`): `subpartitionP115` is valid (`(6, 3)` pair). -/
theorem isValid_subpartitionP115 : subpartitionP115.IsValid := by
  rw [ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
  refine ⟨orientationP115, ?_, .inl ?_⟩
  · have ha01 : subpartitionP115.undirHorizGraphA.Adj 0 1 :=
      (undirHorizGraphA_P115 0 1).mpr (by decide)
    have ha12 : subpartitionP115.undirHorizGraphA.Adj 1 2 :=
      (undirHorizGraphA_P115 1 2).mpr (by decide)
    have hcA := colorMap_P115_ne ha01 ha12
    have hcB : ∀ (h1 : subpartitionP115.undirHorizGraphB.Adj 0 1)
        (h2 : subpartitionP115.undirHorizGraphB.Adj 0 3),
        subpartitionP115.colorMap (Sum.inr ⟨s(0, 1), h1⟩) ≠
          subpartitionP115.colorMap (Sum.inr ⟨s(0, 3), h2⟩) := by
      intro h1 h2
      have c1 := (ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := subpartitionP115)
        (C := {(0, 0), (1, 1)}) (by simp) (by decide) (a := 0) (b := 0) (a' := 1) (b' := 1)
        (by simp) (by simp) (by decide)).symm
      have c2 := (ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := subpartitionP115)
        (C := {(1, 0), (2, 3)}) (by simp) (by decide) (a := 1) (b := 0) (a' := 2) (b' := 3)
        (by simp) (by simp) (by decide)).symm
      exact fun heq ↦ hcA (c1.symm.trans (heq.trans c2))
    refine ⟨fun x x₁ x₂ _ _ h₁ h₂ _ ↦ by
        simp only [orientationP115, horizA_adj_mkThreeCellOrientationFin4] at h₁ h₂
        clear * - h₁ h₂; decide +revert,
      fun x x₁ x₂ _ _ h₁ h₂ _ ↦ by
        simp only [orientationP115, horizA_adj_mkThreeCellOrientationFin4] at h₁ h₂
        clear * - h₁ h₂; decide +revert,
      fun x x₁ x₂ hx₁ hx₂ h₁ h₂ hc ↦ by
        simp only [orientationP115, horizB_adj_mkThreeCellOrientationFin4] at h₁ h₂
        have s₁ : (x = 0 ∧ x₁ = 1) ∨ (x = 1 ∧ x₁ = 2) ∨ (x = 0 ∧ x₁ = 3) := by
          clear * - h₁; revert x x₁ h₁; decide
        have s₂ : (x = 0 ∧ x₂ = 1) ∨ (x = 1 ∧ x₂ = 2) ∨ (x = 0 ∧ x₂ = 3) := by
          clear * - h₂; revert x x₂ h₂; decide
        rcases s₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases s₂ with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩
        · rfl
        · exact absurd h' (by decide)
        · exact (hcB hx₁ hx₂ hc).elim
        · exact absurd h' (by decide)
        · rfl
        · exact absurd h' (by decide)
        · exact (hcB hx₂ hx₁ hc.symm).elim
        · exact absurd h' (by decide)
        · rfl,
      fun x x₁ x₂ _ _ h₁ h₂ _ ↦ by
        simp only [orientationP115, horizB_adj_mkThreeCellOrientationFin4] at h₁ h₂
        clear * - h₁ h₂; decide +revert⟩
  · have hA : subpartitionP115.undirHorizGraphA.egirth = ⊤ :=
      egirth_eq_top_of_two_edges undirHorizGraphA_P115
    have hB : subpartitionP115.undirHorizGraphB.egirth = ⊤ :=
      egirth_three_fin4_star_B undirHorizGraphB_P115
    rw [ProductSubstructure.Orientation.hasGirthPair_def, orientationP115.ugirth_horizAB,
      hA, hB, halfGirth_middleLink_subpartitionP115]
    simp

private lemma P115_edgeSetA_ncard : subpartitionP115.undirHorizGraphA.edgeSet.ncard = 2 :=
  edgeSet_ncard_eq_two_of_two_pairs (sym2_pair_zero_one_ne_one_two (by decide))
    undirHorizGraphA_P115

end P115Model

section P125Model

/-- Compatible orientation on `subpartitionP125` (`A`: `0 → 1, 0 → 2, 1 → 3`; `B`: `0 → 1, 1 → 2`).
-/
def orientationP125 : subpartitionP125.Orientation :=
  mkThreeCellOrientationFin4 cells_subpartitionP125
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3)))
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma colorMap_P125_ne (h1 : subpartitionP125.undirHorizGraphA.Adj 0 1)
    (h2 : subpartitionP125.undirHorizGraphA.Adj 0 2) :
    subpartitionP125.colorMap (Sum.inl ⟨s(0, 1), h1⟩) ≠
      subpartitionP125.colorMap (Sum.inl ⟨s(0, 2), h2⟩) := by
  let fA : Sym2 (Fin 4) → Bool := fun e ↦ decide (e = s(0, 2))
  let fB : Sym2 (Fin 4) → Bool := fun e ↦ decide (e = s(1, 2))
  intro heq
  have hinv := colorMap_invariant fA fB (fun C hC _ a a' b b' ha hb hne ↦ by
    rw [cells_subpartitionP125, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb <;>
      rcases pair_adj_A_mp ha hb hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases pair_adj_B_mp ha hb hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide) heq
  simp [fA] at hinv

/-- Every orientation of `subpartitionP125` has middle-link half-girth equal to `3`. -/
theorem halfGirth_middleLink_subpartitionP125 (O : subpartitionP125.Orientation) :
    halfGirth O.middleLink = 3 := by
  rw [O.halfGirth_middleLink_eq orientationP125]
  have ha01 : orientationP125.horizA.Adj 0 1 := by simp [orientationP125]
  have ha02 : orientationP125.horizA.Adj 0 2 := by simp [orientationP125]
  have ha13 : orientationP125.horizA.Adj 1 3 := by simp [orientationP125]
  have hb01 : orientationP125.horizB.Adj 0 1 := by simp [orientationP125]
  have hb12 : orientationP125.horizB.Adj 1 2 := by simp [orientationP125]
  let haA01 := orientationP125.isOrientationA.adj_of_adj ha01
  let haA02 := orientationP125.isOrientationA.adj_of_adj ha02
  let haA13 := orientationP125.isOrientationA.adj_of_adj ha13
  let hbB01 := orientationP125.isOrientationB.adj_of_adj hb01
  let hbB12 := orientationP125.isOrientationB.adj_of_adj hb12
  let c₀ := subpartitionP125.colorMap (Sum.inl ⟨s(0, 1), haA01⟩)
  let c₁ := subpartitionP125.colorMap (Sum.inl ⟨s(0, 2), haA02⟩)
  have hcne : c₀ ≠ c₁ := colorMap_P125_ne haA01 haA02
  have hcB01 : subpartitionP125.colorMap (Sum.inr ⟨s(0, 1), hbB01⟩) = c₀ :=
    (ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := subpartitionP125)
      (C := {(0, 0), (1, 1)}) (by simp) (by decide) (by simp) (by simp) (by decide)).symm
  have hcB12 : subpartitionP125.colorMap (Sum.inr ⟨s(1, 2), hbB12⟩) = c₁ :=
    (ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := subpartitionP125)
      (C := {(0, 1), (2, 2)}) (by simp) (by decide) (by simp) (by simp) (by decide)).symm
  have hcA13 : subpartitionP125.colorMap (Sum.inl ⟨s(1, 3), haA13⟩) = c₀ :=
    (ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := subpartitionP125)
      (C := {(1, 0), (3, 1)}) (by simp) (by decide) (by simp) (by simp) (by decide)).trans hcB01
  have hle : halfGirth orientationP125.middleLink ≤ 3 := by
    obtain ⟨ha0o, _, ha1i, hb1i⟩ := orientationP125.middleAdj_of_mem_twoCell_of_horizA_adj
      (C := {(0, 0), (1, 1)}) (b := 0) (b' := 1)
      (by simp) (by decide) (by simp) (by simp) (by decide) ha01
    obtain ⟨ha0o', hb1o', _, _⟩ := orientationP125.middleAdj_of_mem_twoCell_of_horizA_adj
      (C := {(0, 1), (2, 2)}) (b := 1) (b' := 2)
      (by simp) (by decide) (by simp) (by simp) (by decide) ha02
    obtain ⟨ha1o, _, _, _⟩ := orientationP125.middleAdj_of_mem_twoCell_of_horizA_adj
      (C := {(1, 0), (3, 1)}) (b := 0) (b' := 1)
      (by simp) (by decide) (by simp) (by simp) (by decide) ha13
    rw [hcA13] at ha1o
    refine halfGirth_le_three_of_bipartite_six_cycle
      (u₁ := Sum.inl 0) (u₂ := Sum.inl 1) (u₃ := Sum.inr 1)
      (by decide) (by decide) (by decide) (fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2)
      ((orientationP125.middleLink_adj_inl_inr _ _).mpr ha0o)
      ((orientationP125.middleLink_adj_inl_inr _ _).mpr ha1o)
      ((orientationP125.middleLink_adj_inl_inr _ _).mpr ha1i)
      ((orientationP125.middleLink_adj_inl_inr _ _).mpr hb1i)
      ((orientationP125.middleLink_adj_inl_inr _ _).mpr hb1o')
      ((orientationP125.middleLink_adj_inl_inr _ _).mpr ha0o')
  have hge : ((3 : ℕ) : ℝ≥0∞) ≤ halfGirth orientationP125.middleLink := by
    rw [natCast_le_halfGirth_iff]
    let mv : Fin 4 → subpartitionP125.MiddleVert
      | 0 => (c₀, .outDir)
      | 1 => (c₀, .inDir)
      | 2 => (c₁, .outDir)
      | 3 => (c₁, .inDir)
    have hinj : Function.Injective mv := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [mv] at hij
      all_goals first
        | rfl
        | exact absurd hij (fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2)
        | exact absurd (Prod.mk.inj hij).1 hcne
        | exact absurd (Prod.mk.inj hij).1 hcne.symm
    let inc : Fin 4 → (Fin 4 ⊕ Fin 4) → Bool
      | 0, u => decide (u = .inl 0 ∨ u = .inl 1 ∨ u = .inr 0)
      | 1, u => decide (u = .inl 1 ∨ u = .inl 3 ∨ u = .inr 1)
      | 2, u => decide (u = .inl 0 ∨ u = .inr 1)
      | 3, u => decide (u = .inl 2 ∨ u = .inr 2)
    have hsurj : ∀ (u : Fin 4 ⊕ Fin 4) (m : subpartitionP125.MiddleVert),
        orientationP125.middleLink.Adj (.inl u) (.inr m) →
          ∃ i : Fin 4, m = mv i ∧ inc i u = true := by
      intro u m hm
      rw [orientationP125.middleLink_adj_inl_inr] at hm
      rcases u with a | b <;> rcases m with ⟨c, _ | _⟩
      · rw [orientationP125.middleAdj_inl_inDir] at hm; obtain ⟨x, _, hx, rfl⟩ := hm
        simp only [orientationP125, horizA_adj_mkThreeCellOrientationFin4] at hx
        have hxs : (x = 0 ∧ a = 1) ∨ (x = 0 ∧ a = 2) ∨ (x = 1 ∧ a = 3) := by
          clear * - hx; revert x a hx; decide
        rcases hxs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨3, rfl, rfl⟩
        · exact ⟨1, congrArg (·, MiddleDir.inDir) hcA13, rfl⟩
      · rw [orientationP125.middleAdj_inl_outDir] at hm; obtain ⟨y, _, hy, rfl⟩ := hm
        simp only [orientationP125, horizA_adj_mkThreeCellOrientationFin4] at hy
        have hys : (a = 0 ∧ y = 1) ∨ (a = 0 ∧ y = 2) ∨ (a = 1 ∧ y = 3) := by
          clear * - hy; revert a y hy; decide
        rcases hys with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
        · exact ⟨0, congrArg (·, MiddleDir.outDir) hcA13, rfl⟩
      · rw [orientationP125.middleAdj_inr_inDir] at hm; obtain ⟨x, _, hx, rfl⟩ := hm
        simp only [orientationP125, horizB_adj_mkThreeCellOrientationFin4] at hx
        have hxs : (x = 0 ∧ b = 1) ∨ (x = 1 ∧ b = 2) := by clear * - hx; revert x b hx; decide
        rcases hxs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨1, congrArg (·, MiddleDir.inDir) hcB01, rfl⟩
        · exact ⟨3, congrArg (·, MiddleDir.inDir) hcB12, rfl⟩
      · rw [orientationP125.middleAdj_inr_outDir] at hm; obtain ⟨y, _, hy, rfl⟩ := hm
        simp only [orientationP125, horizB_adj_mkThreeCellOrientationFin4] at hy
        have hys : (b = 0 ∧ y = 1) ∨ (b = 1 ∧ y = 2) := by clear * - hy; revert b y hy; decide
        rcases hys with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, congrArg (·, MiddleDir.outDir) hcB01, rfl⟩
        · exact ⟨2, congrArg (·, MiddleDir.outDir) hcB12, rfl⟩
    simpa using card_filter_le_one_no_bipartite_four_cycle (middleLink_adj_bip orientationP125)
      mv hinj inc hsurj (by decide)
  exact le_antisymm hle (by simpa using hge)

private lemma undirHorizGraphA_P125 (a a' : Fin 4) :
    subpartitionP125.undirHorizGraphA.Adj a a' ↔
      (a = 0 ∧ a' = 1) ∨ (a = 1 ∧ a' = 0) ∨ (a = 0 ∧ a' = 2) ∨ (a = 2 ∧ a' = 0) ∨
      (a = 1 ∧ a' = 3) ∨ (a = 3 ∧ a' = 1) :=
  undirHorizGraphA_threeCells_adj cells_subpartitionP125 (by decide) (by decide) (by decide) a a'

private lemma undirHorizGraphB_P125 (b b' : Fin 4) :
    subpartitionP125.undirHorizGraphB.Adj b b' ↔
      (b = 0 ∧ b' = 1) ∨ (b = 1 ∧ b' = 0) ∨ (b = 1 ∧ b' = 2) ∨ (b = 2 ∧ b' = 1) := by
  have h := undirHorizGraphB_threeCells_adj cells_subpartitionP125
    (by decide) (by decide) (by decide) b b'
  tauto

/-- Card-3 validity (`lemma:card3subpartitions`): `subpartitionP125` is valid (`(6, 3)` pair). -/
theorem isValid_subpartitionP125 : subpartitionP125.IsValid := by
  rw [ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
  refine ⟨orientationP125, ?_, .inl ?_⟩
  · have ha01 : subpartitionP125.undirHorizGraphA.Adj 0 1 :=
      (undirHorizGraphA_P125 0 1).mpr (by decide)
    have ha02 : subpartitionP125.undirHorizGraphA.Adj 0 2 :=
      (undirHorizGraphA_P125 0 2).mpr (by decide)
    have hcA := colorMap_P125_ne ha01 ha02
    refine ⟨fun x x₁ x₂ hx₁ hx₂ h₁ h₂ hc ↦ by
        simp only [orientationP125, horizA_adj_mkThreeCellOrientationFin4] at h₁ h₂
        have s₁ : (x = 0 ∧ x₁ = 1) ∨ (x = 0 ∧ x₁ = 2) ∨ (x = 1 ∧ x₁ = 3) := by
          clear * - h₁; revert x x₁ h₁; decide
        have s₂ : (x = 0 ∧ x₂ = 1) ∨ (x = 0 ∧ x₂ = 2) ∨ (x = 1 ∧ x₂ = 3) := by
          clear * - h₂; revert x x₂ h₂; decide
        rcases s₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases s₂ with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩
        · rfl
        · exact (hcA hc).elim
        · exact absurd h' (by decide)
        · exact (hcA hc.symm).elim
        · rfl
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · rfl,
      fun x x₁ x₂ _ _ h₁ h₂ _ ↦ by
        simp only [orientationP125, horizA_adj_mkThreeCellOrientationFin4] at h₁ h₂
        clear * - h₁ h₂; decide +revert,
      fun x x₁ x₂ _ _ h₁ h₂ _ ↦ by
        simp only [orientationP125, horizB_adj_mkThreeCellOrientationFin4] at h₁ h₂
        clear * - h₁ h₂; decide +revert,
      fun x x₁ x₂ _ _ h₁ h₂ _ ↦ by
        simp only [orientationP125, horizB_adj_mkThreeCellOrientationFin4] at h₁ h₂
        clear * - h₁ h₂; decide +revert⟩
  · have hA : subpartitionP125.undirHorizGraphA.egirth = ⊤ :=
      egirth_three_fin4_star_A undirHorizGraphA_P125
    have hB : subpartitionP125.undirHorizGraphB.egirth = ⊤ :=
      egirth_eq_top_of_two_edges undirHorizGraphB_P125
    rw [ProductSubstructure.Orientation.hasGirthPair_def, orientationP125.ugirth_horizAB,
      hA, hB, halfGirth_middleLink_subpartitionP125]
    simp

private lemma P125_edgeSetA_ncard : subpartitionP125.undirHorizGraphA.edgeSet.ncard = 3 := by
  classical
  have hs : subpartitionP125.undirHorizGraphA.edgeSet =
      (({s((0 : Fin 4), 1), s(0, 2), s(1, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) := by
    ext e; induction e using Sym2.ind with | h a a' =>
    simp only [SimpleGraph.mem_edgeSet, undirHorizGraphA_P125, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    tauto
  rw [hs, Set.ncard_coe_finset]; decide

end P125Model

section P127Model

/-- Compatible orientation on `subpartitionP127` (`A`: `0 → 1, 0 → 2, 1 → 3`;
`B`: `0 → 1, 1 → 2, 0 → 3`). -/
def orientationP127 : subpartitionP127.Orientation :=
  mkThreeCellOrientationFin4 cells_subpartitionP127
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3)))
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 3)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma colorMap_P127_tag (e₁ e₂ : subpartitionP127.HorizEdge)
    (heq : subpartitionP127.colorMap e₁ = subpartitionP127.colorMap e₂) :
    let fA : Sym2 (Fin 4) → Fin 3 := fun e ↦
      if e = s(0, 1) then 0 else if e = s(0, 2) then 1 else 2
    let fB : Sym2 (Fin 4) → Fin 3 := fun e ↦
      if e = s(0, 1) then 0 else if e = s(1, 2) then 1 else 2
    Sum.elim (fun e ↦ fA e.1) (fun e ↦ fB e.1) e₁ =
      Sum.elim (fun e ↦ fA e.1) (fun e ↦ fB e.1) e₂ := by
  let fA : Sym2 (Fin 4) → Fin 3 := fun e ↦ if e = s(0, 1) then 0 else if e = s(0, 2) then 1 else 2
  let fB : Sym2 (Fin 4) → Fin 3 := fun e ↦ if e = s(0, 1) then 0 else if e = s(1, 2) then 1 else 2
  exact colorMap_invariant fA fB (fun C hC _ a a' b b' ha hb hne ↦ by
    rw [cells_subpartitionP127, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb <;>
      rcases pair_adj_A_mp ha hb hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases pair_adj_B_mp ha hb hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide) heq

/-- Every orientation of `subpartitionP127` has middle-link half-girth equal to `4`. -/
theorem halfGirth_middleLink_subpartitionP127 (O : subpartitionP127.Orientation) :
    halfGirth O.middleLink = 4 := by
  rw [O.halfGirth_middleLink_eq orientationP127]
  have ha01 : orientationP127.horizA.Adj 0 1 := by simp [orientationP127]
  have ha02 : orientationP127.horizA.Adj 0 2 := by simp [orientationP127]
  have ha13 : orientationP127.horizA.Adj 1 3 := by simp [orientationP127]
  have hb01 : orientationP127.horizB.Adj 0 1 := by simp [orientationP127]
  have hb12 : orientationP127.horizB.Adj 1 2 := by simp [orientationP127]
  have hb03 : orientationP127.horizB.Adj 0 3 := by simp [orientationP127]
  let haA01 := orientationP127.isOrientationA.adj_of_adj ha01
  let haA02 := orientationP127.isOrientationA.adj_of_adj ha02
  let haA13 := orientationP127.isOrientationA.adj_of_adj ha13
  let hbB01 := orientationP127.isOrientationB.adj_of_adj hb01
  let hbB12 := orientationP127.isOrientationB.adj_of_adj hb12
  let hbB03 := orientationP127.isOrientationB.adj_of_adj hb03
  let c₀ := subpartitionP127.colorMap (Sum.inl ⟨s(0, 1), haA01⟩)
  let c₁ := subpartitionP127.colorMap (Sum.inl ⟨s(0, 2), haA02⟩)
  let c₂ := subpartitionP127.colorMap (Sum.inl ⟨s(1, 3), haA13⟩)
  have hc01 : c₀ ≠ c₁ := fun h ↦ by
    have h1 := colorMap_P127_tag _ _ h; simp at h1
  have hc02 : c₀ ≠ c₂ := fun h ↦ by
    have h1 := colorMap_P127_tag _ _ h; simp at h1
  have hc12 : c₁ ≠ c₂ := fun h ↦ by
    have h1 := colorMap_P127_tag _ _ h; simp at h1
  have hcB01 : subpartitionP127.colorMap (Sum.inr ⟨s(0, 1), hbB01⟩) = c₀ :=
    (ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := subpartitionP127)
      (C := {(0, 0), (1, 1)}) (by simp) (by decide) (by simp) (by simp) (by decide)).symm
  have hcB12 : subpartitionP127.colorMap (Sum.inr ⟨s(1, 2), hbB12⟩) = c₁ :=
    (ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := subpartitionP127)
      (C := {(0, 1), (2, 2)}) (by simp) (by decide) (by simp) (by simp) (by decide)).symm
  have hcB03 : subpartitionP127.colorMap (Sum.inr ⟨s(0, 3), hbB03⟩) = c₂ :=
    (ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := subpartitionP127)
      (C := {(1, 0), (3, 3)}) (by simp) (by decide) (by simp) (by simp) (by decide)).symm
  have hle : halfGirth orientationP127.middleLink ≤ 4 :=
    (halfGirth_le_natCast_iff (n := 4)).mpr
      (orientationP127.egirth_middleLink_le_eight_of_mem_twoCells
        (C₁ := {(0, 0), (1, 1)}) (C₃ := {(0, 1), (2, 2)}) (C₄ := {(1, 0), (3, 3)})
        (by simp) (by decide) (by simp) (by decide) (by simp) (by decide)
        (a₁ := 0) (a₂ := 1) (b₁ := 0) (b₂ := 1)
        (by simp) (by simp) (by decide) (by simp) (by simp))
  have hge : ((4 : ℕ) : ℝ≥0∞) ≤ halfGirth orientationP127.middleLink := by
    rw [natCast_le_halfGirth_iff]
    let mv : Fin 6 → subpartitionP127.MiddleVert
      | 0 => (c₀, .outDir)
      | 1 => (c₀, .inDir)
      | 2 => (c₁, .outDir)
      | 3 => (c₁, .inDir)
      | 4 => (c₂, .outDir)
      | 5 => (c₂, .inDir)
    have hinj : Function.Injective mv := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [mv] at hij
      all_goals first
        | rfl
        | exact absurd hij (fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2)
        | exact absurd (Prod.mk.inj hij).1 hc01
        | exact absurd (Prod.mk.inj hij).1 hc02
        | exact absurd (Prod.mk.inj hij).1 hc12
        | exact absurd (Prod.mk.inj hij).1 hc01.symm
        | exact absurd (Prod.mk.inj hij).1 hc02.symm
        | exact absurd (Prod.mk.inj hij).1 hc12.symm
    let inc : Fin 6 → (Fin 4 ⊕ Fin 4) → Bool
      | 0, u => decide (u = .inl 0 ∨ u = .inr 0)
      | 1, u => decide (u = .inl 1 ∨ u = .inr 1)
      | 2, u => decide (u = .inl 0 ∨ u = .inr 1)
      | 3, u => decide (u = .inl 2 ∨ u = .inr 2)
      | 4, u => decide (u = .inl 1 ∨ u = .inr 0)
      | 5, u => decide (u = .inl 3 ∨ u = .inr 3)
    have hsurj : ∀ (u : Fin 4 ⊕ Fin 4) (m : subpartitionP127.MiddleVert),
        orientationP127.middleLink.Adj (.inl u) (.inr m) →
          ∃ i : Fin 6, m = mv i ∧ inc i u = true := by
      intro u m hm
      rw [orientationP127.middleLink_adj_inl_inr] at hm
      rcases u with a | b <;> rcases m with ⟨c, _ | _⟩
      · rw [orientationP127.middleAdj_inl_inDir] at hm; obtain ⟨x, _, hx, rfl⟩ := hm
        simp only [orientationP127, horizA_adj_mkThreeCellOrientationFin4] at hx
        have hxs : (x = 0 ∧ a = 1) ∨ (x = 0 ∧ a = 2) ∨ (x = 1 ∧ a = 3) := by
          clear * - hx; revert x a hx; decide
        rcases hxs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨3, rfl, rfl⟩
        · exact ⟨5, rfl, rfl⟩
      · rw [orientationP127.middleAdj_inl_outDir] at hm; obtain ⟨y, _, hy, rfl⟩ := hm
        simp only [orientationP127, horizA_adj_mkThreeCellOrientationFin4] at hy
        have hys : (a = 0 ∧ y = 1) ∨ (a = 0 ∧ y = 2) ∨ (a = 1 ∧ y = 3) := by
          clear * - hy; revert a y hy; decide
        rcases hys with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
        · exact ⟨4, rfl, rfl⟩
      · rw [orientationP127.middleAdj_inr_inDir] at hm; obtain ⟨x, _, hx, rfl⟩ := hm
        simp only [orientationP127, horizB_adj_mkThreeCellOrientationFin4] at hx
        have hxs : (x = 0 ∧ b = 1) ∨ (x = 1 ∧ b = 2) ∨ (x = 0 ∧ b = 3) := by
          clear * - hx; revert x b hx; decide
        rcases hxs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨1, congrArg (·, MiddleDir.inDir) hcB01, rfl⟩
        · exact ⟨3, congrArg (·, MiddleDir.inDir) hcB12, rfl⟩
        · exact ⟨5, congrArg (·, MiddleDir.inDir) hcB03, rfl⟩
      · rw [orientationP127.middleAdj_inr_outDir] at hm; obtain ⟨y, _, hy, rfl⟩ := hm
        simp only [orientationP127, horizB_adj_mkThreeCellOrientationFin4] at hy
        have hys : (b = 0 ∧ y = 1) ∨ (b = 1 ∧ y = 2) ∨ (b = 0 ∧ y = 3) := by
          clear * - hy; revert b y hy; decide
        rcases hys with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, congrArg (·, MiddleDir.outDir) hcB01, rfl⟩
        · exact ⟨2, congrArg (·, MiddleDir.outDir) hcB12, rfl⟩
        · exact ⟨4, congrArg (·, MiddleDir.outDir) hcB03, rfl⟩
    have h6 : (6 : ℕ∞) ≤ orientationP127.middleLink.egirth :=
      card_filter_le_one_no_bipartite_four_cycle (middleLink_adj_bip orientationP127)
        mv hinj inc hsurj (by decide)
    have hpair : ∀ (i : Fin 6) (u v : Fin 4 ⊕ Fin 4),
        u ≠ v → inc i u = true → inc i v = true → u.isLeft ≠ v.isLeft := by decide
    refine eight_le_egirth_of_no_bipartite_four_or_six_cycle (middleLink_adj_bip orientationP127)
      h6 fun u₁ u₂ u₃ m₁ m₂ m₃ h12 h13 h23 _ _ _ a₁ a₂ a₃ a₄ a₅ a₆ ↦ ?_
    obtain ⟨i₁, hm₁, hi11⟩ := hsurj u₁ m₁ a₁
    obtain ⟨j₁, hj1, hi21⟩ := hsurj u₂ m₁ a₂
    obtain ⟨i₂, hm₂, hi22⟩ := hsurj u₂ m₂ a₃
    obtain ⟨j₂, hj2, hi32⟩ := hsurj u₃ m₂ a₄
    obtain ⟨i₃, hm₃, hi33⟩ := hsurj u₃ m₃ a₅
    obtain ⟨j₃, hj3, hi13⟩ := hsurj u₁ m₃ a₆
    obtain rfl : i₁ = j₁ := hinj (hm₁.symm.trans hj1)
    obtain rfl : i₂ = j₂ := hinj (hm₂.symm.trans hj2)
    obtain rfl : i₃ = j₃ := hinj (hm₃.symm.trans hj3)
    have hb12 := hpair i₁ u₁ u₂ h12 hi11 hi21
    have hb23 := hpair i₂ u₂ u₃ h23 hi22 hi32
    have hb31 := hpair i₃ u₃ u₁ h13.symm hi33 hi13
    cases h1 : u₁.isLeft <;> cases h2 : u₂.isLeft <;> cases h3 : u₃.isLeft <;> simp_all
  exact le_antisymm hle (by simpa using hge)

private lemma undirHorizGraphA_P127 (a a' : Fin 4) :
    subpartitionP127.undirHorizGraphA.Adj a a' ↔
      (a = 0 ∧ a' = 1) ∨ (a = 1 ∧ a' = 0) ∨ (a = 0 ∧ a' = 2) ∨ (a = 2 ∧ a' = 0) ∨
      (a = 1 ∧ a' = 3) ∨ (a = 3 ∧ a' = 1) :=
  undirHorizGraphA_threeCells_adj cells_subpartitionP127 (by decide) (by decide) (by decide) a a'

private lemma undirHorizGraphB_P127 (b b' : Fin 4) :
    subpartitionP127.undirHorizGraphB.Adj b b' ↔
      (b = 0 ∧ b' = 1) ∨ (b = 1 ∧ b' = 0) ∨ (b = 1 ∧ b' = 2) ∨ (b = 2 ∧ b' = 1) ∨
      (b = 0 ∧ b' = 3) ∨ (b = 3 ∧ b' = 0) :=
  undirHorizGraphB_threeCells_adj cells_subpartitionP127 (by decide) (by decide) (by decide) b b'

/-- Card-3 validity (`lemma:card3subpartitions`): `subpartitionP127` is valid (`(4, 4)` pair). -/
theorem isValid_subpartitionP127 : subpartitionP127.IsValid := by
  rw [ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
  refine ⟨orientationP127, ?_, .inr (.inl ?_)⟩
  · have ha01 : subpartitionP127.undirHorizGraphA.Adj 0 1 :=
      (undirHorizGraphA_P127 0 1).mpr (by decide)
    have ha02 : subpartitionP127.undirHorizGraphA.Adj 0 2 :=
      (undirHorizGraphA_P127 0 2).mpr (by decide)
    have hc012 : subpartitionP127.colorMap (Sum.inl ⟨s(0, 1), ha01⟩) ≠
        subpartitionP127.colorMap (Sum.inl ⟨s(0, 2), ha02⟩) := fun h ↦ by
      have h1 := colorMap_P127_tag _ _ h; simp at h1
    have hb01 : subpartitionP127.undirHorizGraphB.Adj 0 1 :=
      (undirHorizGraphB_P127 0 1).mpr (by decide)
    have hb03 : subpartitionP127.undirHorizGraphB.Adj 0 3 :=
      (undirHorizGraphB_P127 0 3).mpr (by decide)
    have hcb013 : subpartitionP127.colorMap (Sum.inr ⟨s(0, 1), hb01⟩) ≠
        subpartitionP127.colorMap (Sum.inr ⟨s(0, 3), hb03⟩) := fun h ↦ by
      have h1 := colorMap_P127_tag _ _ h; simp at h1
    refine ⟨fun x x₁ x₂ hx₁ hx₂ h₁ h₂ hc ↦ by
        simp only [orientationP127, horizA_adj_mkThreeCellOrientationFin4] at h₁ h₂
        have s₁ : (x = 0 ∧ x₁ = 1) ∨ (x = 0 ∧ x₁ = 2) ∨ (x = 1 ∧ x₁ = 3) := by
          clear * - h₁; revert x x₁ h₁; decide
        have s₂ : (x = 0 ∧ x₂ = 1) ∨ (x = 0 ∧ x₂ = 2) ∨ (x = 1 ∧ x₂ = 3) := by
          clear * - h₂; revert x x₂ h₂; decide
        rcases s₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases s₂ with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩
        · rfl
        · exact (hc012 hc).elim
        · exact absurd h' (by decide)
        · exact (hc012 hc.symm).elim
        · rfl
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · rfl,
      fun x x₁ x₂ _ _ h₁ h₂ _ ↦ by
        simp only [orientationP127, horizA_adj_mkThreeCellOrientationFin4] at h₁ h₂
        clear * - h₁ h₂; decide +revert,
      fun x x₁ x₂ hx₁ hx₂ h₁ h₂ hc ↦ by
        simp only [orientationP127, horizB_adj_mkThreeCellOrientationFin4] at h₁ h₂
        have s₁ : (x = 0 ∧ x₁ = 1) ∨ (x = 1 ∧ x₁ = 2) ∨ (x = 0 ∧ x₁ = 3) := by
          clear * - h₁; revert x x₁ h₁; decide
        have s₂ : (x = 0 ∧ x₂ = 1) ∨ (x = 1 ∧ x₂ = 2) ∨ (x = 0 ∧ x₂ = 3) := by
          clear * - h₂; revert x x₂ h₂; decide
        rcases s₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases s₂ with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩
        · rfl
        · exact absurd h' (by decide)
        · exact (hcb013 hc).elim
        · exact absurd h' (by decide)
        · rfl
        · exact absurd h' (by decide)
        · exact (hcb013 hc.symm).elim
        · exact absurd h' (by decide)
        · rfl,
      fun x x₁ x₂ _ _ h₁ h₂ _ ↦ by
        simp only [orientationP127, horizB_adj_mkThreeCellOrientationFin4] at h₁ h₂
        clear * - h₁ h₂; decide +revert⟩
  · have hA : subpartitionP127.undirHorizGraphA.egirth = ⊤ :=
      egirth_three_fin4_star_A undirHorizGraphA_P127
    have hB : subpartitionP127.undirHorizGraphB.egirth = ⊤ :=
      egirth_three_fin4_star_B undirHorizGraphB_P127
    rw [ProductSubstructure.Orientation.hasGirthPair_def, orientationP127.ugirth_horizAB,
      hA, hB, halfGirth_middleLink_subpartitionP127]
    simp

end P127Model

section Card3IsomorphismsAndNonIsos

/-- Subpartition isomorphism `subpartitionP115 ≅ subpartitionP123`. -/
theorem subpartitionIso_P115_P123 : subpartitionP115.SubpartitionIso subpartitionP123 := by
  rw [ProductSubstructure.subpartitionIso_iff]
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
  have hc : subpartitionP123.cells =
      {{(1, 1), (0, 0)}, {(1, 0), (0, 3)}, {(0, 1), (2, 2)}} := by
    rw [cells_subpartitionP123]; decide
  exact ⟨σ, τ, (mapEquiv_threeCells σ τ cells_subpartitionP115 hc
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm⟩

/-- Card-3 validity (`lemma:card3subpartitions`): `subpartitionP123` is valid. -/
theorem isValid_subpartitionP123 : subpartitionP123.IsValid :=
  subpartitionIso_P115_P123.isValid_iff.mp isValid_subpartitionP115

/-- Every orientation of `subpartitionP123` has middle-link half-girth equal to `3`. -/
theorem halfGirth_middleLink_subpartitionP123 (O : subpartitionP123.Orientation) :
    halfGirth O.middleLink = 3 :=
  (subpartitionIso_P115_P123.halfGirth_middleLink_eq orientationP115 O).symm.trans
    (halfGirth_middleLink_subpartitionP115 orientationP115)

/-- Subpartition isomorphism `subpartitionP125 ≅ subpartitionP135`. -/
theorem subpartitionIso_P125_P135 : subpartitionP125.SubpartitionIso subpartitionP135 := by
  rw [ProductSubstructure.subpartitionIso_iff]
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hc : subpartitionP135.cells =
      {{(1, 1), (0, 0)}, {(1, 0), (3, 2)}, {(0, 1), (2, 0)}} := by
    rw [cells_subpartitionP135]; decide
  exact ⟨σ, τ, (mapEquiv_threeCells σ τ cells_subpartitionP125 hc
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm⟩

/-- Card-3 validity (`lemma:card3subpartitions`): `subpartitionP135` is valid. -/
theorem isValid_subpartitionP135 : subpartitionP135.IsValid :=
  subpartitionIso_P125_P135.isValid_iff.mp isValid_subpartitionP125

/-- Every orientation of `subpartitionP135` has middle-link half-girth equal to `3`. -/
theorem halfGirth_middleLink_subpartitionP135 (O : subpartitionP135.Orientation) :
    halfGirth O.middleLink = 3 :=
  (subpartitionIso_P125_P135.halfGirth_middleLink_eq orientationP125 O).symm.trans
    (halfGirth_middleLink_subpartitionP125 orientationP125)

/-- Subpartition isomorphism `subpartitionP135 ≅ subpartitionP137` (from `tree.tex`). -/
theorem subpartitionIso_P135_P137 : subpartitionP135.SubpartitionIso subpartitionP137 := by
  rw [ProductSubstructure.subpartitionIso_iff]
  let σ : Equiv.Perm (Fin 4) := Equiv.refl _
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  exact ⟨σ, τ, (mapEquiv_threeCells σ τ cells_subpartitionP135 cells_subpartitionP137
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm⟩

/-- `subpartitionP137` (`tree.tex`) is valid (`P137 ≅ P135 ≅ P125`). -/
theorem isValid_subpartitionP137 : subpartitionP137.IsValid :=
  subpartitionIso_P135_P137.isValid_iff.mp isValid_subpartitionP135

/-- Every orientation of `subpartitionP137` has middle-link half-girth equal to `3`. -/
theorem halfGirth_middleLink_subpartitionP137 (O : subpartitionP137.Orientation) :
    halfGirth O.middleLink = 3 :=
  ((subpartitionIso_P125_P135.trans subpartitionIso_P135_P137).halfGirth_middleLink_eq
    orientationP125 O).symm.trans (halfGirth_middleLink_subpartitionP125 orientationP125)

/-- `subpartitionP115` and `subpartitionP125` are not isomorphic (`|E_A| = 2` vs `3`). -/
theorem not_subpartitionIso_P115_P125 : ¬ subpartitionP115.SubpartitionIso subpartitionP125 := by
  intro h; have eq := h.undirHorizGraphA_edgeSet_ncard_eq
  rw [P115_edgeSetA_ncard, P125_edgeSetA_ncard] at eq; omega

/-- `subpartitionP115` and `subpartitionP127` are not isomorphic (half-girth `3` vs `4`). -/
theorem not_subpartitionIso_P115_P127 : ¬ subpartitionP115.SubpartitionIso subpartitionP127 := by
  intro h; have eq := h.halfGirth_middleLink_eq orientationP115 orientationP127
  rw [halfGirth_middleLink_subpartitionP115, halfGirth_middleLink_subpartitionP127] at eq
  norm_num at eq

/-- `subpartitionP125` and `subpartitionP127` are not isomorphic (half-girth `3` vs `4`). -/
theorem not_subpartitionIso_P125_P127 : ¬ subpartitionP125.SubpartitionIso subpartitionP127 := by
  intro h; have eq := h.halfGirth_middleLink_eq orientationP125 orientationP127
  rw [halfGirth_middleLink_subpartitionP125, halfGirth_middleLink_subpartitionP127] at eq
  norm_num at eq

end Card3IsomorphismsAndNonIsos

end Papers.arxiv_2501_07646
