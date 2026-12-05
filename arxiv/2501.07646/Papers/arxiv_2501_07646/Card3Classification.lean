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

public import Papers.arxiv_2501_07646.Card1And2Classification
public import Papers.arxiv_2501_07646.Card3Models
public import Papers.arxiv_2501_07646.EmbeddingInvariance
public import Papers.arxiv_2501_07646.NoExampleCriteria

/-!
# Classification of Valid Card-3 Subpartitions and Section 4.2 Middle-Link Bound

Square-covering completeness of valid card-`3` subpartitions (`\label{lemma:card3subpartitions}`,
collapsing the paper's five candidates to the three isomorphism classes `[P115]`, `[P125]`, `[P127]`
proved in `Card3Models`), the Section 4.2 card-`3` reduction proof of `\label{thm:main}`, and the
unconstrained valid card-`3` counterexample `disjointThreeTwoCells` on `Fin 6 × Fin 6`, following
Sections 4.1--4.2 of Manisha Garg and Igor Mineyev, *"On zero-divisors and units in group rings of
torsion-free CAT(0) groups"*, `arXiv:2501.07646v2` under standard Lean axioms.

## Main declarations

- **Card-`3` completeness (`lemma:card3subpartitions`)**:
  `exists_subpartitionIso_card_three_castLE`, `exists_subpartitionIso_card_three_fin4`,
  `exists_subpartitionIso_five_card_three_fin4`, `exists_subpartitionIso_card_three_of_square`,
  `exists_subpartitionIso_five_card_three_of_square`,
  `halfGirth_middleLink_le_four_of_card_three_square`.
- **Section 4.2 proof of `\label{thm:main}`**: `exists_card_three_square_substructure_le`,
  `halfGirth_middleLink_le_four_of_hasNoFold_via_card3`, `halfGirth_middleLink_le_four_via_card3`,
  `multiMiddleLinkHalfGirth_le_four_via_card3`.
- **Unconstrained card-`3` counterexample**: `orientationDisjointThreeTwoCells`,
  `halfGirth_middleLink_disjointThreeTwoCells`, `isValid_disjointThreeTwoCells`,
  `not_subpartitionIso_disjointThreeTwoCells_P115`,
  `not_subpartitionIso_disjointThreeTwoCells_P125`,
  `not_subpartitionIso_disjointThreeTwoCells_P127`.

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`):
  - Section 4.1 (`\label{lemma:card3subpartitions}`, lines 1464--1541):
    `exists_subpartitionIso_card_three_castLE`, `exists_subpartitionIso_card_three_fin4`,
    `exists_subpartitionIso_five_card_three_fin4`, `exists_subpartitionIso_card_three_of_square`,
    `exists_subpartitionIso_five_card_three_of_square`,
    `halfGirth_middleLink_le_four_of_card_three_square`.
  - Section 4.2 (`\label{thm:main}`, lines 1546--1557):
    `exists_card_three_square_substructure_le`,
    `halfGirth_middleLink_le_four_of_hasNoFold_via_card3`, `halfGirth_middleLink_le_four_via_card3`,
    `multiMiddleLinkHalfGirth_le_four_via_card3`.

## Source discrepancies

- Unconstrained card-`3` validity does not force a shared `2 × 2` square: `disjointThreeTwoCells`
  on `Fin 6 × Fin 6` is valid with `halfGirth = ⊤` and is not isomorphic to any lifted canonical
  model `P115`, `P125`, or `P127`.
- Section 4.2 invokes Corollary `\label{cor:decreasing_girth}` on a `3`-cell restriction `Q ≤ P`,
  which requires `P.IsValid` (to classify `Q`) and `O.HasNoFold` for simple-graph `L_1` (or
  multigraph `multiMiddleLinkHalfGirth`); `MiddleLinkBound.lean` establishes `halfGirth ≤ 4`
  unconditionally for all orientations without `P.IsValid` or `O.HasNoFold`.
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646

open SimpleGraph

section Card3Classification

private lemma exists_perm_of_four {α : Type*} {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : α}
    (hx01 : x₀ ≠ x₁) (hx02 : x₀ ≠ x₂) (hx03 : x₀ ≠ x₃)
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hy01 : y₀ ≠ y₁) (hy02 : y₀ ≠ y₂) (hy03 : y₀ ≠ y₃)
    (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃) :
    ∃ σ : Equiv.Perm α, σ x₀ = y₀ ∧ σ x₁ = y₁ ∧ σ x₂ = y₂ ∧ σ x₃ = y₃ := by
  obtain ⟨σ, hσ⟩ := exists_perm_map_list [x₀, x₁, x₂, x₃] [y₀, y₁, y₂, y₃]
    (by simp [hx01, hx02, hx03, hx12, hx13, hx23])
    (by simp [hy01, hy02, hy03, hy12, hy13, hy23]) rfl
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hσ
  exact ⟨σ, hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2⟩

private lemma square_cells_pairwise_ne {A B : Type*} [Fintype A] [Fintype B]
    {P : ProductSubstructure A B} (hvalid : P.IsValid)
    {C₁ C₂ C₃ : Finset (A × B)} (hC₁ : C₁ ∈ P.cells) (hc₁ : C₁.card = 2)
    (hC₂ : C₂ ∈ P.cells) (hc₂ : C₂.card = 2) (hC₃ : C₃ ∈ P.cells)
    {a₁ a₂ : A} {b₁ b₂ : B} (h₁₁ : (a₁, b₁) ∈ C₁) (h₂₂ : (a₂, b₂) ∈ C₁)
    (hne₁ : (a₁, b₁) ≠ (a₂, b₂)) (h₁₂ : (a₁, b₂) ∈ C₂) (h₂₁ : (a₂, b₁) ∈ C₃) :
    C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃ := by
  obtain ⟨ha₁₂, hb₁₂⟩ := isDisjointVertexCell_iff.mp (P.disjointVertex hC₁) h₁₁ h₂₂ hne₁
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact (P.disjointVertex hC₁ h₁₁ h₁₂ (fun h ↦ hb₁₂ (Prod.mk.inj h).2)).1 rfl
  · rintro rfl
    exact (P.disjointVertex hC₁ h₁₁ h₂₁ (fun h ↦ ha₁₂ (Prod.mk.inj h).1)).2 rfl
  · rintro rfl
    obtain ⟨O, _, _, _⟩ := hvalid
    have hne' : (a₁, b₂) ≠ (a₂, b₁) := fun h ↦ ha₁₂ (Prod.mk.inj h).1
    rcases O.compat hC₁ hc₁ h₁₁ h₂₂ hne₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases O.compat hC₂ hc₂ h₁₂ h₂₁ hne' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    exacts [O.isOrientationB.isOriented.not_adj_symm hb hb',
      O.isOrientationA.isOriented.not_adj_symm ha ha',
      O.isOrientationA.isOriented.not_adj_symm ha ha',
      O.isOrientationB.isOriented.not_adj_symm hb hb']

private lemma exists_pair_of_mem_card_two {α : Type*} [DecidableEq α] {C : Finset α}
    (hc : C.card = 2) {x : α} (hx : x ∈ C) : ∃ y : α, x ≠ y ∧ C = {x, y} := by
  obtain ⟨u, v, huv, hC⟩ := Finset.card_eq_two.mp hc
  have hmem : x = u ∨ x = v := by rw [hC, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx
  rcases hmem with rfl | rfl
  · exact ⟨v, huv, hC⟩
  · exact ⟨u, huv.symm, by rw [hC, Finset.pair_comm]⟩

private lemma card_three_square_coords {m n : ℕ} {P : ProductSubstructure (Fin m) (Fin n)}
    (hcard : P.cells.card = 3) (h2 : ∀ C ∈ P.cells, C.card = 2) (hvalid : P.IsValid)
    {C₁ C₂ C₃ : Finset (Fin m × Fin n)}
    (hC₁ : C₁ ∈ P.cells) (hC₂ : C₂ ∈ P.cells) (hC₃ : C₃ ∈ P.cells)
    {a₁ a₂ : Fin m} {b₁ b₂ : Fin n} (h₁₁ : (a₁, b₁) ∈ C₁) (h₂₂ : (a₂, b₂) ∈ C₁)
    (hne₁ : (a₁, b₁) ≠ (a₂, b₂)) (h₁₂ : (a₁, b₂) ∈ C₂) (h₂₁ : (a₂, b₁) ∈ C₃) :
    ∃ (a₃ a₄ : Fin m) (b₃ b₄ : Fin n),
      P.cells = {{(a₁, b₁), (a₂, b₂)}, {(a₁, b₂), (a₃, b₃)}, {(a₂, b₁), (a₄, b₄)}} ∧
      a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₁ ≠ a₃ ∧ b₂ ≠ b₃ ∧ (a₃ ≠ a₂ ∨ b₃ ≠ b₁) ∧
      a₂ ≠ a₄ ∧ b₁ ≠ b₄ ∧
      (a₄, b₄) ≠ (a₁, b₂) ∧ (a₄, b₄) ≠ (a₃, b₃) := by
  obtain ⟨hne12, hne13, hne23⟩ := square_cells_pairwise_ne hvalid hC₁ (h2 C₁ hC₁)
    hC₂ (h2 C₂ hC₂) hC₃ h₁₁ h₂₂ hne₁ h₁₂ h₂₁
  obtain ⟨ha₁₂, hb₁₂⟩ := isDisjointVertexCell_iff.mp (P.disjointVertex hC₁) h₁₁ h₂₂ hne₁
  have hC₁eq : C₁ = {(a₁, b₁), (a₂, b₂)} := (Finset.eq_of_subset_of_card_le
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    (by rw [h2 C₁ hC₁, Finset.card_pair hne₁])).symm
  obtain ⟨⟨a₃, b₃⟩, hne₂, hC₂eq⟩ := exists_pair_of_mem_card_two (h2 C₂ hC₂) h₁₂
  obtain ⟨ha₁₃, hb₂₃⟩ := isDisjointVertexCell_iff.mp (P.disjointVertex hC₂) h₁₂
    (by simp [hC₂eq]) hne₂
  obtain ⟨⟨a₄, b₄⟩, hne₃, hC₃eq⟩ := exists_pair_of_mem_card_two (h2 C₃ hC₃) h₂₁
  obtain ⟨ha₂₄, hb₁₄⟩ := isDisjointVertexCell_iff.mp (P.disjointVertex hC₃) h₂₁
    (by simp [hC₃eq]) hne₃
  have hPeq : P.cells = {C₁, C₂, C₃} := (Finset.eq_of_subset_of_card_le
    (fun C hC ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl <;> assumption)
    (by rw [Finset.card_insert_of_notMem, Finset.card_pair hne23, hcard]
        simp [hne12, hne13])).symm
  have h3_notin : (a₃, b₃) ∉ C₃ :=
    Finset.disjoint_left.mp (P.pairwiseDisjoint hC₂ hC₃ hne23) (by simp [hC₂eq])
  have hor3 : a₃ ≠ a₂ ∨ b₃ ≠ b₁ := by
    by_contra hnot; push Not at hnot
    exact h3_notin (by simp [hC₃eq, hnot.1, hnot.2])
  have h4_notin : (a₄, b₄) ∉ C₂ :=
    Finset.disjoint_right.mp (P.pairwiseDisjoint hC₂ hC₃ hne23) (by simp [hC₃eq])
  have h4_12 : (a₄, b₄) ≠ (a₁, b₂) := fun h ↦ h4_notin (by simp [hC₂eq, h])
  have h4_33 : (a₄, b₄) ≠ (a₃, b₃) := fun h ↦ h4_notin (by simp [hC₂eq, h])
  exact ⟨a₃, a₄, b₃, b₄, by rw [hPeq, hC₁eq, hC₂eq, hC₃eq],
    ha₁₂, hb₁₂, ha₁₃, hb₂₃, hor3, ha₂₄, hb₁₄, h4_12, h4_33⟩

private lemma cells_castLE_threeCells {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {Q : ProductSubstructure (Fin m) (Fin n)} {p₁ q₁ p₂ q₂ p₃ q₃ : Fin m × Fin n}
    (hQ : Q.cells = {{p₁, q₁}, {p₂, q₂}, {p₃, q₃}}) :
    (Q.castLE hm hn).cells =
      {{(Fin.castLE hm p₁.1, Fin.castLE hn p₁.2), (Fin.castLE hm q₁.1, Fin.castLE hn q₁.2)},
       {(Fin.castLE hm p₂.1, Fin.castLE hn p₂.2), (Fin.castLE hm q₂.1, Fin.castLE hn q₂.2)},
       {(Fin.castLE hm p₃.1, Fin.castLE hn p₃.2), (Fin.castLE hm q₃.1, Fin.castLE hn q₃.2)}} := by
  let f : Fin m × Fin n ↪ Fin m' × Fin n' :=
    ⟨fun p ↦ (Fin.castLE hm p.1, Fin.castLE hn p.2), fun _ _ h ↦
      Prod.ext (Fin.castLE_injective hm (congrArg Prod.fst h))
        (Fin.castLE_injective hn (congrArg Prod.snd h))⟩
  have hpair (p q : Fin m × Fin n) :
      ({p, q} : Finset (Fin m × Fin n)).map f = {f p, f q} := by
    ext x; simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨y, rfl | rfl, rfl⟩; exacts [.inl rfl, .inr rfl],
      by rintro (rfl | rfl); exacts [⟨p, .inl rfl, rfl⟩, ⟨q, .inr rfl, rfl⟩]⟩
  rw [cells_castLE, hQ]
  ext C; simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro ⟨D, rfl | rfl | rfl, hD⟩
            · exact .inl (hD.symm.trans (hpair p₁ q₁))
            · exact .inr (.inl (hD.symm.trans (hpair p₂ q₂)))
            · exact .inr (.inr (hD.symm.trans (hpair p₃ q₃))),
    by rintro (rfl | rfl | rfl)
       · exact ⟨{p₁, q₁}, .inl rfl, hpair p₁ q₁⟩
       · exact ⟨{p₂, q₂}, .inr (.inl rfl), hpair p₂ q₂⟩
       · exact ⟨{p₃, q₃}, .inr (.inr rfl), hpair p₃ q₃⟩⟩

private lemma subpartitionIso_castLE_of_threeCells {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {P : ProductSubstructure (Fin m) (Fin n)} {Q : ProductSubstructure (Fin 4) (Fin 4)}
    {p₁ q₁ p₂ q₂ p₃ q₃ : Fin m × Fin n} {p₁' q₁' p₂' q₂' p₃' q₃' : Fin 4 × Fin 4}
    (hP : P.cells = {{p₁, q₁}, {p₂, q₂}, {p₃, q₃}})
    (hQ : Q.cells = {{p₁', q₁'}, {p₂', q₂'}, {p₃', q₃'}})
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (hp₁ : σ p₁.1 = Fin.castLE hm p₁'.1 ∧ τ p₁.2 = Fin.castLE hn p₁'.2)
    (hq₁ : σ q₁.1 = Fin.castLE hm q₁'.1 ∧ τ q₁.2 = Fin.castLE hn q₁'.2)
    (hp₂ : σ p₂.1 = Fin.castLE hm p₂'.1 ∧ τ p₂.2 = Fin.castLE hn p₂'.2)
    (hq₂ : σ q₂.1 = Fin.castLE hm q₂'.1 ∧ τ q₂.2 = Fin.castLE hn q₂'.2)
    (hp₃ : σ p₃.1 = Fin.castLE hm p₃'.1 ∧ τ p₃.2 = Fin.castLE hn p₃'.2)
    (hq₃ : σ q₃.1 = Fin.castLE hm q₃'.1 ∧ τ q₃.2 = Fin.castLE hn q₃'.2) :
    P.SubpartitionIso (Q.castLE hm hn) := by
  rw [ProductSubstructure.subpartitionIso_iff]
  exact ⟨σ, τ, (mapEquiv_threeCells σ τ hP (cells_castLE_threeCells hm hn hQ)
    (Prod.ext hp₁.1 hp₁.2) (Prod.ext hq₁.1 hq₁.2) (Prod.ext hp₂.1 hp₂.2)
    (Prod.ext hq₂.1 hq₂.2) (Prod.ext hp₃.1 hp₃.2) (Prod.ext hq₃.1 hq₃.2)).symm⟩

private lemma absurd_of_iso_castLE {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {P : ProductSubstructure (Fin m) (Fin n)} {Q : ProductSubstructure (Fin 4) (Fin 4)}
    (hvalid : P.IsValid) (hnv : ¬ Q.IsValid) (hiso : P.SubpartitionIso (Q.castLE hm hn)) :
    False :=
  hnv ((isValid_castLE_iff hm hn).mp (hiso.isValid_iff.mp hvalid))

private lemma fin4_ne_cast {d : ℕ} (hd : 4 ≤ d) {i j : Fin 4} (h : i ≠ j) :
    Fin.castLE hd i ≠ Fin.castLE hd j :=
  fun heq ↦ h (Fin.castLE_injective hd heq)

private lemma card_three_case_P11 {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {P : ProductSubstructure (Fin m) (Fin n)} (hvalid : P.IsValid)
    {a₁ a₂ a₄ : Fin m} {b₁ b₂ b₃ b₄ : Fin n}
    (hP : P.cells = {{(a₁, b₁), (a₂, b₂)}, {(a₁, b₂), (a₂, b₃)}, {(a₂, b₁), (a₄, b₄)}})
    (ha₁₂ : a₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂) (hb₂₃ : b₂ ≠ b₃) (hb₁₃ : b₁ ≠ b₃)
    (ha₂₄ : a₂ ≠ a₄) (hb₁₄ : b₁ ≠ b₄) (h4_12 : (a₄, b₄) ≠ (a₁, b₂)) :
    P.SubpartitionIso (subpartitionP115.castLE hm hn) := by
  have hσ_cases : (a₄ = a₁ ∧ ∃ σ : Equiv.Perm (Fin m),
      σ a₁ = Fin.castLE hm 0 ∧ σ a₂ = Fin.castLE hm 1) ∨
      (a₄ ≠ a₁ ∧ ∃ σ : Equiv.Perm (Fin m),
        σ a₁ = Fin.castLE hm 0 ∧ σ a₂ = Fin.castLE hm 1 ∧ σ a₄ = Fin.castLE hm 2) := by
    by_cases ha41 : a₄ = a₁
    · exact .inl ⟨ha41, exists_perm_of_two ha₁₂ (fin4_ne_cast hm (by decide))⟩
    · exact .inr ⟨ha41, exists_perm_of_three ha₁₂ (Ne.symm ha41) ha₂₄
        (fin4_ne_cast hm (by decide)) (fin4_ne_cast hm (by decide)) (fin4_ne_cast hm (by decide))⟩
  have hτ_cases : (b₄ = b₂ ∧ ∃ τ : Equiv.Perm (Fin n),
      τ b₁ = Fin.castLE hn 0 ∧ τ b₂ = Fin.castLE hn 1 ∧ τ b₃ = Fin.castLE hn 2) ∨
      (b₄ = b₃ ∧ ∃ τ : Equiv.Perm (Fin n),
        τ b₁ = Fin.castLE hn 0 ∧ τ b₂ = Fin.castLE hn 1 ∧ τ b₃ = Fin.castLE hn 2) ∨
      (b₄ ≠ b₂ ∧ b₄ ≠ b₃ ∧ ∃ τ : Equiv.Perm (Fin n),
        τ b₁ = Fin.castLE hn 0 ∧ τ b₂ = Fin.castLE hn 1 ∧
        τ b₃ = Fin.castLE hn 2 ∧ τ b₄ = Fin.castLE hn 3) := by
    by_cases hb42 : b₄ = b₂
    · exact .inl ⟨hb42, exists_perm_of_three hb₁₂ hb₁₃ hb₂₃
        (fin4_ne_cast hn (by decide)) (fin4_ne_cast hn (by decide)) (fin4_ne_cast hn (by decide))⟩
    · by_cases hb43 : b₄ = b₃
      · exact .inr (.inl ⟨hb43, exists_perm_of_three hb₁₂ hb₁₃ hb₂₃
          (fin4_ne_cast hn (by decide)) (fin4_ne_cast hn (by decide))
          (fin4_ne_cast hn (by decide))⟩)
      · exact .inr (.inr ⟨hb42, hb43, exists_perm_of_four hb₁₂ hb₁₃ hb₁₄ hb₂₃ (Ne.symm hb42)
          (Ne.symm hb43) (fin4_ne_cast hn (by decide)) (fin4_ne_cast hn (by decide))
          (fin4_ne_cast hn (by decide)) (fin4_ne_cast hn (by decide))
          (fin4_ne_cast hn (by decide)) (fin4_ne_cast hn (by decide))⟩)
  rcases hσ_cases with ⟨rfl, σ, hs1, hs2⟩ | ⟨_, σ, hs1, hs2, hs4⟩ <;>
    rcases hτ_cases with ⟨rfl, τ, ht1, ht2, ht3⟩ | ⟨rfl, τ, ht1, ht2, ht3⟩ |
      ⟨_, _, τ, ht1, ht2, ht3, ht4⟩
  · exact (h4_12 rfl).elim
  · exact absurd (subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP111 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs2, ht3⟩ ⟨hs2, ht1⟩ ⟨hs1, ht3⟩)
      (absurd_of_iso_castLE hm hn hvalid not_isValid_subpartitionP111)
  · exact absurd (subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP114 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs2, ht3⟩ ⟨hs2, ht1⟩ ⟨hs1, ht4⟩)
      (absurd_of_iso_castLE hm hn hvalid not_isValid_subpartitionP114)
  · exact absurd (subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP112 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs2, ht3⟩ ⟨hs2, ht1⟩ ⟨hs4, ht2⟩)
      (absurd_of_iso_castLE hm hn hvalid not_isValid_subpartitionP112)
  · exact absurd (subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP113 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs2, ht3⟩ ⟨hs2, ht1⟩ ⟨hs4, ht3⟩)
      (absurd_of_iso_castLE hm hn hvalid not_isValid_subpartitionP113)
  · exact subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP115 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs2, ht3⟩ ⟨hs2, ht1⟩ ⟨hs4, ht4⟩

private lemma card_three_case_P12 {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {P : ProductSubstructure (Fin m) (Fin n)} (hvalid : P.IsValid)
    {a₁ a₂ a₃ a₄ : Fin m} {b₁ b₂ b₃ b₄ : Fin n}
    (hP : P.cells = {{(a₁, b₁), (a₂, b₂)}, {(a₁, b₂), (a₃, b₃)}, {(a₂, b₁), (a₄, b₄)}})
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃)
    (ha₂₄ : a₂ ≠ a₄) (hb₁₄ : b₁ ≠ b₄)
    (h4_12 : (a₄, b₄) ≠ (a₁, b₂)) (h4_33 : (a₄, b₄) ≠ (a₃, b₃)) :
    P.SubpartitionIso (subpartitionP123.castLE hm hn) ∨
      P.SubpartitionIso (subpartitionP125.castLE hm hn) ∨
      P.SubpartitionIso (subpartitionP127.castLE hm hn) := by
  have hσ_cases : (a₄ = a₁ ∧ ∃ σ : Equiv.Perm (Fin m),
      σ a₁ = Fin.castLE hm 0 ∧ σ a₂ = Fin.castLE hm 1 ∧ σ a₃ = Fin.castLE hm 2) ∨
      (a₄ = a₃ ∧ ∃ σ : Equiv.Perm (Fin m),
        σ a₁ = Fin.castLE hm 0 ∧ σ a₂ = Fin.castLE hm 1 ∧ σ a₃ = Fin.castLE hm 2) ∨
      (a₄ ≠ a₁ ∧ a₄ ≠ a₃ ∧ ∃ σ : Equiv.Perm (Fin m),
        σ a₁ = Fin.castLE hm 0 ∧ σ a₂ = Fin.castLE hm 1 ∧
        σ a₃ = Fin.castLE hm 2 ∧ σ a₄ = Fin.castLE hm 3) := by
    by_cases ha41 : a₄ = a₁
    · exact .inl ⟨ha41, exists_perm_of_three ha₁₂ ha₁₃ ha₂₃
        (fin4_ne_cast hm (by decide)) (fin4_ne_cast hm (by decide)) (fin4_ne_cast hm (by decide))⟩
    · by_cases ha43 : a₄ = a₃
      · exact .inr (.inl ⟨ha43, exists_perm_of_three ha₁₂ ha₁₃ ha₂₃
          (fin4_ne_cast hm (by decide)) (fin4_ne_cast hm (by decide))
          (fin4_ne_cast hm (by decide))⟩)
      · exact .inr (.inr ⟨ha41, ha43, exists_perm_of_four ha₁₂ ha₁₃ (Ne.symm ha41) ha₂₃ ha₂₄
          (Ne.symm ha43) (fin4_ne_cast hm (by decide)) (fin4_ne_cast hm (by decide))
          (fin4_ne_cast hm (by decide)) (fin4_ne_cast hm (by decide))
          (fin4_ne_cast hm (by decide)) (fin4_ne_cast hm (by decide))⟩)
  have hτ_cases : (b₄ = b₂ ∧ ∃ τ : Equiv.Perm (Fin n),
      τ b₁ = Fin.castLE hn 0 ∧ τ b₂ = Fin.castLE hn 1 ∧ τ b₃ = Fin.castLE hn 2) ∨
      (b₄ = b₃ ∧ ∃ τ : Equiv.Perm (Fin n),
        τ b₁ = Fin.castLE hn 0 ∧ τ b₂ = Fin.castLE hn 1 ∧ τ b₃ = Fin.castLE hn 2) ∨
      (b₄ ≠ b₂ ∧ b₄ ≠ b₃ ∧ ∃ τ : Equiv.Perm (Fin n),
        τ b₁ = Fin.castLE hn 0 ∧ τ b₂ = Fin.castLE hn 1 ∧
        τ b₃ = Fin.castLE hn 2 ∧ τ b₄ = Fin.castLE hn 3) := by
    by_cases hb42 : b₄ = b₂
    · exact .inl ⟨hb42, exists_perm_of_three hb₁₂ hb₁₃ hb₂₃
        (fin4_ne_cast hn (by decide)) (fin4_ne_cast hn (by decide)) (fin4_ne_cast hn (by decide))⟩
    · by_cases hb43 : b₄ = b₃
      · exact .inr (.inl ⟨hb43, exists_perm_of_three hb₁₂ hb₁₃ hb₂₃
          (fin4_ne_cast hn (by decide)) (fin4_ne_cast hn (by decide))
          (fin4_ne_cast hn (by decide))⟩)
      · exact .inr (.inr ⟨hb42, hb43, exists_perm_of_four hb₁₂ hb₁₃ hb₁₄ hb₂₃ (Ne.symm hb42)
          (Ne.symm hb43) (fin4_ne_cast hn (by decide)) (fin4_ne_cast hn (by decide))
          (fin4_ne_cast hn (by decide)) (fin4_ne_cast hn (by decide))
          (fin4_ne_cast hn (by decide)) (fin4_ne_cast hn (by decide))⟩)
  rcases hσ_cases with ⟨rfl, σ, hs1, hs2, hs3⟩ | ⟨rfl, σ, hs1, hs2, hs3⟩ |
      ⟨_, _, σ, hs1, hs2, hs3, hs4⟩ <;>
    rcases hτ_cases with ⟨rfl, τ, ht1, ht2, ht3⟩ | ⟨rfl, τ, ht1, ht2, ht3⟩ |
      ⟨_, _, τ, ht1, ht2, ht3, ht4⟩
  · exact (h4_12 rfl).elim
  · exact absurd (subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP121 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs3, ht3⟩ ⟨hs2, ht1⟩ ⟨hs1, ht3⟩)
      (absurd_of_iso_castLE hm hn hvalid not_isValid_subpartitionP121)
  · exact .inl (subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP123 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs3, ht3⟩ ⟨hs2, ht1⟩ ⟨hs1, ht4⟩)
  · exact absurd (subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP122 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs3, ht3⟩ ⟨hs2, ht1⟩ ⟨hs3, ht2⟩)
      (absurd_of_iso_castLE hm hn hvalid not_isValid_subpartitionP122)
  · exact (h4_33 rfl).elim
  · exact absurd (subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP124 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs3, ht3⟩ ⟨hs2, ht1⟩ ⟨hs3, ht4⟩)
      (absurd_of_iso_castLE hm hn hvalid not_isValid_subpartitionP124)
  · exact .inr (.inl (subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP125 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs3, ht3⟩ ⟨hs2, ht1⟩ ⟨hs4, ht2⟩))
  · exact absurd (subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP126 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs3, ht3⟩ ⟨hs2, ht1⟩ ⟨hs4, ht3⟩)
      (absurd_of_iso_castLE hm hn hvalid not_isValid_subpartitionP126)
  · exact .inr (.inr (subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP127 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs3, ht3⟩ ⟨hs2, ht1⟩ ⟨hs4, ht4⟩))

private lemma card_three_case_P13 {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {P : ProductSubstructure (Fin m) (Fin n)} (hvalid : P.IsValid)
    {a₁ a₂ a₃ a₄ : Fin m} {b₁ b₂ b₄ : Fin n}
    (hP : P.cells = {{(a₁, b₁), (a₂, b₂)}, {(a₁, b₂), (a₃, b₁)}, {(a₂, b₁), (a₄, b₄)}})
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃) (hb₁₂ : b₁ ≠ b₂)
    (ha₂₄ : a₂ ≠ a₄) (hb₁₄ : b₁ ≠ b₄) (h4_12 : (a₄, b₄) ≠ (a₁, b₂)) :
    P.SubpartitionIso (subpartitionP135.castLE hm hn) := by
  have hσ_cases : (a₄ = a₁ ∧ ∃ σ : Equiv.Perm (Fin m),
      σ a₁ = Fin.castLE hm 0 ∧ σ a₂ = Fin.castLE hm 1 ∧ σ a₃ = Fin.castLE hm 2) ∨
      (a₄ = a₃ ∧ ∃ σ : Equiv.Perm (Fin m),
        σ a₁ = Fin.castLE hm 0 ∧ σ a₂ = Fin.castLE hm 1 ∧ σ a₃ = Fin.castLE hm 2) ∨
      (a₄ ≠ a₁ ∧ a₄ ≠ a₃ ∧ ∃ σ : Equiv.Perm (Fin m),
        σ a₁ = Fin.castLE hm 0 ∧ σ a₂ = Fin.castLE hm 1 ∧
        σ a₃ = Fin.castLE hm 2 ∧ σ a₄ = Fin.castLE hm 3) := by
    by_cases ha41 : a₄ = a₁
    · exact .inl ⟨ha41, exists_perm_of_three ha₁₂ ha₁₃ ha₂₃
        (fin4_ne_cast hm (by decide)) (fin4_ne_cast hm (by decide)) (fin4_ne_cast hm (by decide))⟩
    · by_cases ha43 : a₄ = a₃
      · exact .inr (.inl ⟨ha43, exists_perm_of_three ha₁₂ ha₁₃ ha₂₃
          (fin4_ne_cast hm (by decide)) (fin4_ne_cast hm (by decide))
          (fin4_ne_cast hm (by decide))⟩)
      · exact .inr (.inr ⟨ha41, ha43, exists_perm_of_four ha₁₂ ha₁₃ (Ne.symm ha41) ha₂₃ ha₂₄
          (Ne.symm ha43) (fin4_ne_cast hm (by decide)) (fin4_ne_cast hm (by decide))
          (fin4_ne_cast hm (by decide)) (fin4_ne_cast hm (by decide))
          (fin4_ne_cast hm (by decide)) (fin4_ne_cast hm (by decide))⟩)
  have hτ_cases : (b₄ = b₂ ∧ ∃ τ : Equiv.Perm (Fin n),
      τ b₁ = Fin.castLE hn 0 ∧ τ b₂ = Fin.castLE hn 1) ∨
      (b₄ ≠ b₂ ∧ ∃ τ : Equiv.Perm (Fin n),
        τ b₁ = Fin.castLE hn 0 ∧ τ b₂ = Fin.castLE hn 1 ∧ τ b₄ = Fin.castLE hn 2) := by
    by_cases hb42 : b₄ = b₂
    · exact .inl ⟨hb42, exists_perm_of_two hb₁₂ (fin4_ne_cast hn (by decide))⟩
    · exact .inr ⟨hb42, exists_perm_of_three hb₁₂ hb₁₄ (Ne.symm hb42)
        (fin4_ne_cast hn (by decide)) (fin4_ne_cast hn (by decide)) (fin4_ne_cast hn (by decide))⟩
  rcases hσ_cases with ⟨rfl, σ, hs1, hs2, hs3⟩ | ⟨rfl, σ, hs1, hs2, hs3⟩ |
      ⟨_, _, σ, hs1, hs2, hs3, hs4⟩ <;>
    rcases hτ_cases with ⟨rfl, τ, ht1, ht2⟩ | ⟨_, τ, ht1, ht2, ht4⟩
  · exact (h4_12 rfl).elim
  · exact absurd (subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP131 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs3, ht1⟩ ⟨hs2, ht1⟩ ⟨hs1, ht4⟩)
      (absurd_of_iso_castLE hm hn hvalid not_isValid_subpartitionP131)
  · exact absurd (subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP132 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs3, ht1⟩ ⟨hs2, ht1⟩ ⟨hs3, ht2⟩)
      (absurd_of_iso_castLE hm hn hvalid not_isValid_subpartitionP132)
  · exact absurd (subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP133 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs3, ht1⟩ ⟨hs2, ht1⟩ ⟨hs3, ht4⟩)
      (absurd_of_iso_castLE hm hn hvalid not_isValid_subpartitionP133)
  · exact absurd (subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP134 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs3, ht1⟩ ⟨hs2, ht1⟩ ⟨hs4, ht2⟩)
      (absurd_of_iso_castLE hm hn hvalid not_isValid_subpartitionP134)
  · exact subpartitionIso_castLE_of_threeCells hm hn hP cells_subpartitionP135 σ τ
      ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ⟨hs1, ht2⟩ ⟨hs3, ht1⟩ ⟨hs2, ht1⟩ ⟨hs4, ht4⟩

/-- Paper five-model card-`3` classification (`lemma:card3subpartitions`, lifted to
`Fin m × Fin n` for `4 ≤ m, 4 ≤ n`): any valid `3`-cell `2`-cell subpartition covering a `2 × 2`
square is isomorphic to the cast of `subpartitionP115`, `subpartitionP123`, `subpartitionP125`,
`subpartitionP127`, or `subpartitionP135`. -/
theorem exists_subpartitionIso_five_card_three_castLE {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {P : ProductSubstructure (Fin m) (Fin n)} (hcard : P.cells.card = 3)
    (h2 : ∀ C ∈ P.cells, C.card = 2) (hvalid : P.IsValid)
    {C₁ C₂ C₃ : Finset (Fin m × Fin n)}
    (hC₁ : C₁ ∈ P.cells) (hC₂ : C₂ ∈ P.cells) (hC₃ : C₃ ∈ P.cells)
    {a₁ a₂ : Fin m} {b₁ b₂ : Fin n} (h₁₁ : (a₁, b₁) ∈ C₁) (h₂₂ : (a₂, b₂) ∈ C₁)
    (hne₁ : (a₁, b₁) ≠ (a₂, b₂)) (h₁₂ : (a₁, b₂) ∈ C₂) (h₂₁ : (a₂, b₁) ∈ C₃) :
    P.SubpartitionIso (subpartitionP115.castLE hm hn) ∨
      P.SubpartitionIso (subpartitionP123.castLE hm hn) ∨
      P.SubpartitionIso (subpartitionP125.castLE hm hn) ∨
      P.SubpartitionIso (subpartitionP127.castLE hm hn) ∨
      P.SubpartitionIso (subpartitionP135.castLE hm hn) := by
  obtain ⟨a₃, a₄, b₃, b₄, hP, ha₁₂, hb₁₂, ha₁₃, hb₂₃, hor3, ha₂₄, hb₁₄, h4_12, h4_33⟩ :=
    card_three_square_coords hcard h2 hvalid hC₁ hC₂ hC₃ h₁₁ h₂₂ hne₁ h₁₂ h₂₁
  by_cases ha : a₃ = a₂
  · subst ha
    have hb₁₃ : b₁ ≠ b₃ := (hor3.resolve_left (not_not.mpr rfl)).symm
    exact .inl (card_three_case_P11 hm hn hvalid hP ha₁₂ hb₁₂ hb₂₃ hb₁₃ ha₂₄ hb₁₄ h4_12)
  · by_cases hb : b₃ = b₁
    · subst hb
      exact .inr (.inr (.inr (.inr (card_three_case_P13 hm hn hvalid hP ha₁₂ ha₁₃ (Ne.symm ha)
        hb₁₂ ha₂₄ hb₁₄ h4_12))))
    · exact .inr (by
        rcases card_three_case_P12 hm hn hvalid hP ha₁₂ ha₁₃ (Ne.symm ha) hb₁₂ (Ne.symm hb) hb₂₃
            ha₂₄ hb₁₄ h4_12 h4_33 with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h)))

/-- Sharp three-class card-`3` classification (`lemma:card3subpartitions`, lifted to
`Fin m × Fin n` for `4 ≤ m, 4 ≤ n`): collapsing `P123 ≅ P115` and `P135 ≅ P125`. -/
theorem exists_subpartitionIso_card_three_castLE {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {P : ProductSubstructure (Fin m) (Fin n)} (hcard : P.cells.card = 3)
    (h2 : ∀ C ∈ P.cells, C.card = 2) (hvalid : P.IsValid)
    {C₁ C₂ C₃ : Finset (Fin m × Fin n)}
    (hC₁ : C₁ ∈ P.cells) (hC₂ : C₂ ∈ P.cells) (hC₃ : C₃ ∈ P.cells)
    {a₁ a₂ : Fin m} {b₁ b₂ : Fin n} (h₁₁ : (a₁, b₁) ∈ C₁) (h₂₂ : (a₂, b₂) ∈ C₁)
    (hne₁ : (a₁, b₁) ≠ (a₂, b₂)) (h₁₂ : (a₁, b₂) ∈ C₂) (h₂₁ : (a₂, b₁) ∈ C₃) :
    P.SubpartitionIso (subpartitionP115.castLE hm hn) ∨
      P.SubpartitionIso (subpartitionP125.castLE hm hn) ∨
      P.SubpartitionIso (subpartitionP127.castLE hm hn) := by
  rcases exists_subpartitionIso_five_card_three_castLE hm hn hcard h2 hvalid hC₁ hC₂ hC₃
      h₁₁ h₂₂ hne₁ h₁₂ h₂₁ with h | h | h | h | h
  · exact .inl h
  · exact .inl (h.trans (subpartitionIso_castLE hm hn subpartitionIso_P115_P123).symm)
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact .inr (.inl (h.trans (subpartitionIso_castLE hm hn subpartitionIso_P125_P135).symm))

/-- Card-`3` classification on `Fin 4 × Fin 4` into the three canonical isomorphism classes
`subpartitionP115`, `subpartitionP125`, and `subpartitionP127`. -/
theorem exists_subpartitionIso_card_three_fin4
    {P : ProductSubstructure (Fin 4) (Fin 4)} (hcard : P.cells.card = 3)
    (h2 : ∀ C ∈ P.cells, C.card = 2) (hvalid : P.IsValid)
    {C₁ C₂ C₃ : Finset (Fin 4 × Fin 4)}
    (hC₁ : C₁ ∈ P.cells) (hC₂ : C₂ ∈ P.cells) (hC₃ : C₃ ∈ P.cells)
    {a₁ a₂ : Fin 4} {b₁ b₂ : Fin 4} (h₁₁ : (a₁, b₁) ∈ C₁) (h₂₂ : (a₂, b₂) ∈ C₁)
    (hne₁ : (a₁, b₁) ≠ (a₂, b₂)) (h₁₂ : (a₁, b₂) ∈ C₂) (h₂₁ : (a₂, b₁) ∈ C₃) :
    P.SubpartitionIso subpartitionP115 ∨ P.SubpartitionIso subpartitionP125 ∨
      P.SubpartitionIso subpartitionP127 := by
  have h := exists_subpartitionIso_card_three_castLE le_rfl le_rfl hcard h2 hvalid
    hC₁ hC₂ hC₃ h₁₁ h₂₂ hne₁ h₁₂ h₂₁
  rwa [castLE_self, castLE_self, castLE_self] at h

/-- Paper five-model card-`3` classification (`lemma:card3subpartitions`) on `Fin 4 × Fin 4`. -/
theorem exists_subpartitionIso_five_card_three_fin4
    {P : ProductSubstructure (Fin 4) (Fin 4)} (hcard : P.cells.card = 3)
    (h2 : ∀ C ∈ P.cells, C.card = 2) (hvalid : P.IsValid)
    {C₁ C₂ C₃ : Finset (Fin 4 × Fin 4)}
    (hC₁ : C₁ ∈ P.cells) (hC₂ : C₂ ∈ P.cells) (hC₃ : C₃ ∈ P.cells)
    {a₁ a₂ : Fin 4} {b₁ b₂ : Fin 4} (h₁₁ : (a₁, b₁) ∈ C₁) (h₂₂ : (a₂, b₂) ∈ C₁)
    (hne₁ : (a₁, b₁) ≠ (a₂, b₂)) (h₁₂ : (a₁, b₂) ∈ C₂) (h₂₁ : (a₂, b₁) ∈ C₃) :
    P.SubpartitionIso subpartitionP115 ∨ P.SubpartitionIso subpartitionP123 ∨
      P.SubpartitionIso subpartitionP125 ∨ P.SubpartitionIso subpartitionP127 ∨
      P.SubpartitionIso subpartitionP135 := by
  have h := exists_subpartitionIso_five_card_three_castLE le_rfl le_rfl hcard h2 hvalid
    hC₁ hC₂ hC₃ h₁₁ h₂₂ hne₁ h₁₂ h₂₁
  rwa [castLE_self, castLE_self, castLE_self, castLE_self, castLE_self] at h

private lemma castLE_square_props {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {P : ProductSubstructure (Fin m) (Fin n)} (hcard : P.cells.card = 3)
    (h2 : ∀ C ∈ P.cells, C.card = 2) (hvalid : P.IsValid)
    {C₁ C₂ C₃ : Finset (Fin m × Fin n)}
    (hC₁ : C₁ ∈ P.cells) (hC₂ : C₂ ∈ P.cells) (hC₃ : C₃ ∈ P.cells)
    {a₁ a₂ : Fin m} {b₁ b₂ : Fin n} (h₁₁ : (a₁, b₁) ∈ C₁) (h₂₂ : (a₂, b₂) ∈ C₁)
    (hne₁ : (a₁, b₁) ≠ (a₂, b₂)) (h₁₂ : (a₁, b₂) ∈ C₂) (h₂₁ : (a₂, b₁) ∈ C₃) :
    (P.castLE hm hn).cells.card = 3 ∧
      (∀ C ∈ (P.castLE hm hn).cells, C.card = 2) ∧
      (P.castLE hm hn).IsValid ∧
      ∃ C₁' ∈ (P.castLE hm hn).cells, ∃ C₂' ∈ (P.castLE hm hn).cells,
        ∃ C₃' ∈ (P.castLE hm hn).cells,
          (Fin.castLE hm a₁, Fin.castLE hn b₁) ∈ C₁' ∧
          (Fin.castLE hm a₂, Fin.castLE hn b₂) ∈ C₁' ∧
          (Fin.castLE hm a₁, Fin.castLE hn b₁) ≠ (Fin.castLE hm a₂, Fin.castLE hn b₂) ∧
          (Fin.castLE hm a₁, Fin.castLE hn b₂) ∈ C₂' ∧
          (Fin.castLE hm a₂, Fin.castLE hn b₁) ∈ C₃' := by
  refine ⟨?_, ?_, (isValid_castLE_iff hm hn).mpr hvalid, C₁.map _,
      (cells_castLE hm hn P) ▸ Finset.mem_map.mpr ⟨C₁, hC₁, rfl⟩,
      C₂.map _, (cells_castLE hm hn P) ▸ Finset.mem_map.mpr ⟨C₂, hC₂, rfl⟩,
      C₃.map _, (cells_castLE hm hn P) ▸ Finset.mem_map.mpr ⟨C₃, hC₃, rfl⟩,
      Finset.mem_map.mpr ⟨(a₁, b₁), h₁₁, rfl⟩,
      Finset.mem_map.mpr ⟨(a₂, b₂), h₂₂, rfl⟩,
      fun h ↦ hne₁ (Prod.ext (Fin.castLE_injective hm (Prod.mk.inj h).1)
        (Fin.castLE_injective hn (Prod.mk.inj h).2)),
      Finset.mem_map.mpr ⟨(a₁, b₂), h₁₂, rfl⟩,
      Finset.mem_map.mpr ⟨(a₂, b₁), h₂₁, rfl⟩⟩
  · rw [cells_castLE, Finset.card_map, hcard]
  · intro C' hC'
    rw [cells_castLE, Finset.mem_map] at hC'
    rcases hC' with ⟨C, hC, rfl⟩
    simpa [Finset.card_map] using h2 C hC

/-- General card-`3` classification for arbitrary dimensions `m, n`: casting `P` into
`Fin (max m 4) × Fin (max n 4)` lands in the isomorphism class of `subpartitionP115`,
`subpartitionP125`, or `subpartitionP127`. -/
theorem exists_subpartitionIso_card_three_of_square {m n : ℕ}
    {P : ProductSubstructure (Fin m) (Fin n)} (hcard : P.cells.card = 3)
    (h2 : ∀ C ∈ P.cells, C.card = 2) (hvalid : P.IsValid)
    {C₁ C₂ C₃ : Finset (Fin m × Fin n)}
    (hC₁ : C₁ ∈ P.cells) (hC₂ : C₂ ∈ P.cells) (hC₃ : C₃ ∈ P.cells)
    {a₁ a₂ : Fin m} {b₁ b₂ : Fin n} (h₁₁ : (a₁, b₁) ∈ C₁) (h₂₂ : (a₂, b₂) ∈ C₁)
    (hne₁ : (a₁, b₁) ≠ (a₂, b₂)) (h₁₂ : (a₁, b₂) ∈ C₂) (h₂₁ : (a₂, b₁) ∈ C₃) :
    (P.castLE (le_max_left m 4) (le_max_left n 4)).SubpartitionIso
        (subpartitionP115.castLE (le_max_right m 4) (le_max_right n 4)) ∨
      (P.castLE (le_max_left m 4) (le_max_left n 4)).SubpartitionIso
        (subpartitionP125.castLE (le_max_right m 4) (le_max_right n 4)) ∨
      (P.castLE (le_max_left m 4) (le_max_left n 4)).SubpartitionIso
        (subpartitionP127.castLE (le_max_right m 4) (le_max_right n 4)) := by
  obtain ⟨hc', h2', hv', C₁', hC₁', C₂', hC₂', C₃', hC₃', h1', h2'', hne', h12', h21'⟩ :=
    castLE_square_props (le_max_left m 4) (le_max_left n 4) hcard h2 hvalid
      hC₁ hC₂ hC₃ h₁₁ h₂₂ hne₁ h₁₂ h₂₁
  exact exists_subpartitionIso_card_three_castLE (le_max_right m 4) (le_max_right n 4)
    hc' h2' hv' hC₁' hC₂' hC₃' h1' h2'' hne' h12' h21'

/-- Paper five-model card-`3` classification (`lemma:card3subpartitions`) for arbitrary dimensions
`m, n`. -/
theorem exists_subpartitionIso_five_card_three_of_square {m n : ℕ}
    {P : ProductSubstructure (Fin m) (Fin n)} (hcard : P.cells.card = 3)
    (h2 : ∀ C ∈ P.cells, C.card = 2) (hvalid : P.IsValid)
    {C₁ C₂ C₃ : Finset (Fin m × Fin n)}
    (hC₁ : C₁ ∈ P.cells) (hC₂ : C₂ ∈ P.cells) (hC₃ : C₃ ∈ P.cells)
    {a₁ a₂ : Fin m} {b₁ b₂ : Fin n} (h₁₁ : (a₁, b₁) ∈ C₁) (h₂₂ : (a₂, b₂) ∈ C₁)
    (hne₁ : (a₁, b₁) ≠ (a₂, b₂)) (h₁₂ : (a₁, b₂) ∈ C₂) (h₂₁ : (a₂, b₁) ∈ C₃) :
    (P.castLE (le_max_left m 4) (le_max_left n 4)).SubpartitionIso
        (subpartitionP115.castLE (le_max_right m 4) (le_max_right n 4)) ∨
      (P.castLE (le_max_left m 4) (le_max_left n 4)).SubpartitionIso
        (subpartitionP123.castLE (le_max_right m 4) (le_max_right n 4)) ∨
      (P.castLE (le_max_left m 4) (le_max_left n 4)).SubpartitionIso
        (subpartitionP125.castLE (le_max_right m 4) (le_max_right n 4)) ∨
      (P.castLE (le_max_left m 4) (le_max_left n 4)).SubpartitionIso
        (subpartitionP127.castLE (le_max_right m 4) (le_max_right n 4)) ∨
      (P.castLE (le_max_left m 4) (le_max_left n 4)).SubpartitionIso
        (subpartitionP135.castLE (le_max_right m 4) (le_max_right n 4)) := by
  obtain ⟨hc', h2', hv', C₁', hC₁', C₂', hC₂', C₃', hC₃', h1', h2'', hne', h12', h21'⟩ :=
    castLE_square_props (le_max_left m 4) (le_max_left n 4) hcard h2 hvalid
      hC₁ hC₂ hC₃ h₁₁ h₂₂ hne₁ h₁₂ h₂₁
  exact exists_subpartitionIso_five_card_three_castLE (le_max_right m 4) (le_max_right n 4)
    hc' h2' hv' hC₁' hC₂' hC₃' h1' h2'' hne' h12' h21'

/-- Every valid card-`3` `2`-cell subpartition covering a `2 × 2` square has middle-link
half-girth at most `4` for every orientation. -/
theorem halfGirth_middleLink_le_four_of_card_three_square {A B : Type*} [Fintype A] [Fintype B]
    {P : ProductSubstructure A B} (hcard : P.cells.card = 3)
    (h2 : ∀ C ∈ P.cells, C.card = 2) (hvalid : P.IsValid)
    {C₁ C₂ C₃ : Finset (A × B)}
    (hC₁ : C₁ ∈ P.cells) (hC₂ : C₂ ∈ P.cells) (hC₃ : C₃ ∈ P.cells)
    {a₁ a₂ : A} {b₁ b₂ : B} (h₁₁ : (a₁, b₁) ∈ C₁) (h₂₂ : (a₂, b₂) ∈ C₁)
    (hne₁ : (a₁, b₁) ≠ (a₂, b₂)) (h₁₂ : (a₁, b₂) ∈ C₂) (h₂₁ : (a₂, b₁) ∈ C₃)
    (O : P.Orientation) :
    halfGirth O.middleLink ≤ 4 := by
  classical
  let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let eB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let P₀ : ProductSubstructure (Fin (Fintype.card A)) (Fin (Fintype.card B)) :=
    P.mapEquiv eA eB
  let O₀ : P₀.Orientation := O.mapEquiv eA eB
  have hO₀ : halfGirth O.middleLink = halfGirth O₀.middleLink :=
    (O.halfGirth_middleLink_mapEquiv eA eB).symm
  let ec := (eA.prodCongr eB).finsetCongr
  have hcard₀ : P₀.cells.card = 3 := by
    simpa [P₀, ProductSubstructure.cells_mapEquiv, Finset.card_map] using hcard
  have h2₀ : ∀ C' ∈ P₀.cells, C'.card = 2 := fun C' hC' ↦ by
    rw [ProductSubstructure.cells_mapEquiv, Equiv.finsetCongr_apply, Finset.mem_map] at hC'
    obtain ⟨C, hC, rfl⟩ := hC'
    simpa [ec, Equiv.finsetCongr_apply, Finset.card_map] using h2 C hC
  have hv₀ : P₀.IsValid := (ProductSubstructure.isValid_mapEquiv_iff eA eB P).mpr hvalid
  have hmem (C : Finset (A × B)) (hC : C ∈ P.cells) : ec C ∈ P₀.cells := by
    rw [ProductSubstructure.cells_mapEquiv, Equiv.finsetCongr_apply]
    exact Finset.mem_map.mpr ⟨C, hC, rfl⟩
  have hpt (C : Finset (A × B)) (a : A) (b : B) (hab : (a, b) ∈ C) : (eA a, eB b) ∈ ec C := by
    rw [Equiv.finsetCongr_apply]
    exact Finset.mem_map.mpr ⟨(a, b), hab, rfl⟩
  have hcls := exists_subpartitionIso_card_three_of_square hcard₀ h2₀ hv₀
    (hmem C₁ hC₁) (hmem C₂ hC₂) (hmem C₃ hC₃)
    (hpt C₁ a₁ b₁ h₁₁) (hpt C₁ a₂ b₂ h₂₂)
    (fun h ↦ hne₁ ((eA.prodCongr eB).injective h))
    (hpt C₂ a₁ b₂ h₁₂) (hpt C₃ a₂ b₁ h₂₁)
  let hm := le_max_left (Fintype.card A) 4
  let hn := le_max_left (Fintype.card B) 4
  let hm4 := le_max_right (Fintype.card A) 4
  let hn4 := le_max_right (Fintype.card B) 4
  let O' : (P₀.castLE hm hn).Orientation := orientationCastLE hm hn O₀
  rw [hO₀, halfGirth_middleLink_castLE_eq hm hn O₀ O']
  rcases hcls with hiso | hiso | hiso
  · rw [hiso.halfGirth_middleLink_eq O' (orientationCastLE hm4 hn4 orientationP115),
      ← halfGirth_middleLink_castLE_eq hm4 hn4 orientationP115
        (orientationCastLE hm4 hn4 orientationP115),
      halfGirth_middleLink_subpartitionP115]
    norm_num
  · rw [hiso.halfGirth_middleLink_eq O' (orientationCastLE hm4 hn4 orientationP125),
      ← halfGirth_middleLink_castLE_eq hm4 hn4 orientationP125
        (orientationCastLE hm4 hn4 orientationP125),
      halfGirth_middleLink_subpartitionP125]
    norm_num
  · rw [hiso.halfGirth_middleLink_eq O' (orientationCastLE hm4 hn4 orientationP127),
      ← halfGirth_middleLink_castLE_eq hm4 hn4 orientationP127
        (orientationCastLE hm4 hn4 orientationP127),
      halfGirth_middleLink_subpartitionP127]

end Card3Classification

section Section42MainProof

private lemma exists_other_mem_card_eq_two {α : Type*} {C : Finset α} (hc : C.card = 2)
    {x : α} (hx : x ∈ C) : ∃ y ∈ C, x ≠ y := by
  classical
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc
  rcases eq_or_ne x u with rfl | hne
  exacts [⟨v, by simp, huv⟩, ⟨u, by simp, hne⟩]

/-- Any valid full even-or-odd product substructure with `2 ≤ |A| * |B|` contains a valid `3`-cell
`2`-cell subpartition `Q ≤ P` covering a `2 × 2` square. -/
theorem exists_card_three_square_substructure_le {A B : Type*} [Fintype A] [Fintype B]
    {P : ProductSubstructure A B} (hcard : 2 ≤ Fintype.card A * Fintype.card B)
    (hfull : P.IsFullPartition) (heo : P.IsEvenOrOdd) (hvalid : P.IsValid) :
    ∃ (Q : ProductSubstructure A B), Q ≤ P ∧ ∃ (C₁ C₂ C₃ : Finset (A × B))
      (a₁ a₂ : A) (b₁ b₂ : B),
      Q.cells.card = 3 ∧ (∀ C ∈ Q.cells, C.card = 2) ∧ Q.IsValid ∧
      C₁ ∈ Q.cells ∧ C₂ ∈ Q.cells ∧ C₃ ∈ Q.cells ∧
      (a₁, b₁) ∈ C₁ ∧ (a₂, b₂) ∈ C₁ ∧ (a₁, b₁) ≠ (a₂, b₂) ∧
      (a₁, b₂) ∈ C₂ ∧ (a₂, b₁) ∈ C₃ := by
  classical
  obtain ⟨hA, hB⟩ := P.two_le_card_of_isFullPartition hcard hfull heo
  obtain ⟨C₁, hC₁, hc₁, C₂, hC₂, hc₂, C₃, hC₃, hc₃, a₁, a₂, b₁, b₂, h₁₁, h₂₂, hne₁, h₁₂, h₂₁⟩ :
      ∃ (C₁ : Finset (A × B)), C₁ ∈ P.cells ∧ C₁.card = 2 ∧
      ∃ (C₂ : Finset (A × B)), C₂ ∈ P.cells ∧ C₂.card = 2 ∧
      ∃ (C₃ : Finset (A × B)), C₃ ∈ P.cells ∧ C₃.card = 2 ∧
      ∃ (a₁ a₂ : A) (b₁ b₂ : B), (a₁, b₁) ∈ C₁ ∧ (a₂, b₂) ∈ C₁ ∧ (a₁, b₁) ≠ (a₂, b₂) ∧
        (a₁, b₂) ∈ C₂ ∧ (a₂, b₁) ∈ C₃ := by
    rcases P.isEvenOrOdd_iff.mp heo with heven | hodd
    · have hmul := P.card_mul_eq_two_mul_card_cells hfull heven
      have hpos : 0 < P.cells.card := by
        have h4 : 4 ≤ Fintype.card A * Fintype.card B := Nat.mul_le_mul hA hB
        omega
      obtain ⟨C₁, hC₁⟩ := Finset.card_pos.mp hpos
      have hc₁ := P.isEven_iff.mp heven C₁ hC₁
      obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, hne₁, hC₁eq⟩ := Finset.card_eq_two.mp hc₁
      obtain ⟨C₂, hC₂, h₁₂⟩ := P.isFullPartition_iff.mp hfull (a₁, b₂)
      obtain ⟨C₃, hC₃, h₂₁⟩ := P.isFullPartition_iff.mp hfull (a₂, b₁)
      exact ⟨C₁, hC₁, hc₁, C₂, hC₂, P.isEven_iff.mp heven C₂ hC₂,
        C₃, hC₃, P.isEven_iff.mp heven C₃ hC₃, a₁, a₂, b₁, b₂,
        by simp [hC₁eq], by simp [hC₁eq], hne₁, h₁₂, h₂₁⟩
    · obtain ⟨⟨C₀, ⟨hC₀, hc₀⟩, huniq⟩, hcards⟩ := P.isOdd_iff.mp hodd
      obtain ⟨⟨a₀, b₀⟩, hC₀eq⟩ := Finset.card_eq_one.mp hc₀
      have htwo {e : A × B} (hne₀ : e ≠ (a₀, b₀)) : ∃ C ∈ P.cells, C.card = 2 ∧ e ∈ C := by
        obtain ⟨C, hC, heC⟩ := P.isFullPartition_iff.mp hfull e
        refine ⟨C, hC, (hcards C hC).resolve_left fun h1 ↦ ?_, heC⟩
        rw [huniq C ⟨hC, h1⟩, hC₀eq, Finset.mem_singleton] at heC
        exact hne₀ heC
      have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a₁, ha₁⟩ := exists_ne a₀
      obtain ⟨b₁, hb₁⟩ := exists_ne b₀
      obtain ⟨C₁, hC₁, hc₁, h₁₁⟩ := htwo (e := (a₁, b₁)) (fun h ↦ ha₁ (congrArg Prod.fst h))
      obtain ⟨⟨a₂, b₂⟩, h₂₂, hne₁⟩ := exists_other_mem_card_eq_two hc₁ h₁₁
      obtain ⟨C₂, hC₂, hc₂, h₁₂⟩ := htwo (e := (a₁, b₂)) (fun h ↦ ha₁ (congrArg Prod.fst h))
      obtain ⟨C₃, hC₃, hc₃, h₂₁⟩ := htwo (e := (a₂, b₁)) (fun h ↦ hb₁ (congrArg Prod.snd h))
      exact ⟨C₁, hC₁, hc₁, C₂, hC₂, hc₂, C₃, hC₃, hc₃, a₁, a₂, b₁, b₂, h₁₁, h₂₂, hne₁, h₁₂, h₂₁⟩
  obtain ⟨hne12, hne13, hne23⟩ := square_cells_pairwise_ne hvalid hC₁ hc₁ hC₂ hc₂ hC₃
    h₁₁ h₂₂ hne₁ h₁₂ h₂₁
  have hsub : {C₁, C₂, C₃} ⊆ P.cells := by
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;> assumption
  let Q : ProductSubstructure A B :=
    { cells := {C₁, C₂, C₃}
      pairwiseDisjoint := P.pairwiseDisjoint.subset (Finset.coe_subset.mpr hsub)
      nonempty_of_mem := fun _ hC ↦ P.nonempty_of_mem (hsub hC)
      disjointVertex := fun _ hC ↦ P.disjointVertex (hsub hC) }
  have hQP : Q ≤ P := hsub
  have hQcard : Q.cells.card = 3 := by
    change ({C₁, C₂, C₃} : Finset (Finset (A × B))).card = 3
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne23]
    simp [hne12, hne13]
  have hQ2 : ∀ C ∈ Q.cells, C.card = 2 := fun C hC ↦ by
    change C ∈ ({C₁, C₂, C₃} : Finset (Finset (A × B))) at hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;> assumption
  exact ⟨Q, hQP, C₁, C₂, C₃, a₁, a₂, b₁, b₂, hQcard, hQ2, hvalid.mono hQP,
    by simp [Q], by simp [Q], by simp [Q], h₁₁, h₂₂, hne₁, h₁₂, h₂₁⟩

/-- Section 4.2 proof of `thm:main` along the card-`3` reduction and `cor:decreasing_girth` for a
fold-free orientation (`O.HasNoFold`). -/
theorem halfGirth_middleLink_le_four_of_hasNoFold_via_card3 {A B : Type*} [Fintype A] [Fintype B]
    {P : ProductSubstructure A B} (hcard : 2 ≤ Fintype.card A * Fintype.card B)
    (hfull : P.IsFullPartition) (heo : P.IsEvenOrOdd) (hvalid : P.IsValid)
    {O : P.Orientation} (hf : O.HasNoFold) :
    halfGirth O.middleLink ≤ 4 := by
  obtain ⟨Q, hQP, _, _, _, _, _, _, _, hQcard, hQ2, hQval, hC₁, hC₂, hC₃,
      h₁₁, h₂₂, hne₁, h₁₂, h₂₁⟩ :=
    exists_card_three_square_substructure_le hcard hfull heo hvalid
  exact (O.halfGirth_middleLink_restrict_ge_of_hasNoFold hQP hf).trans
    (halfGirth_middleLink_le_four_of_card_three_square hQcard hQ2 hQval hC₁ hC₂ hC₃
      h₁₁ h₂₂ hne₁ h₁₂ h₂₁ (O.restrict hQP))

/-- Section 4.2 proof of `thm:main` via card-`3` classification for any orientation of a valid
full even-or-odd product substructure with `2 ≤ |A| * |B|`. -/
theorem halfGirth_middleLink_le_four_via_card3 {A B : Type*} [Fintype A] [Fintype B]
    {P : ProductSubstructure A B} (hcard : 2 ≤ Fintype.card A * Fintype.card B)
    (hfull : P.IsFullPartition) (heo : P.IsEvenOrOdd) (hvalid : P.IsValid)
    (O : P.Orientation) :
    halfGirth O.middleLink ≤ 4 := by
  obtain ⟨O₀, hf₀, _⟩ :=
    ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth.mp hvalid
  rw [O.halfGirth_middleLink_eq O₀]
  exact halfGirth_middleLink_le_four_of_hasNoFold_via_card3 hcard hfull heo hvalid hf₀

/-- Multigraph Section 4.2 proof of `thm:main` via card-`3` classification and unconditional
decreasing girth (`multiMiddleLinkHalfGirth_restrict_ge`). -/
theorem multiMiddleLinkHalfGirth_le_four_via_card3 {A B : Type*} [Fintype A] [Fintype B]
    {P : ProductSubstructure A B} (hcard : 2 ≤ Fintype.card A * Fintype.card B)
    (hfull : P.IsFullPartition) (heo : P.IsEvenOrOdd) (hvalid : P.IsValid)
    (O : P.Orientation) :
    O.multiMiddleLinkHalfGirth ≤ 4 := by
  classical
  obtain ⟨Q, hQP, _, _, _, _, _, _, _, hQcard, hQ2, hQval, hC₁, hC₂, hC₃,
      h₁₁, h₂₂, hne₁, h₁₂, h₂₁⟩ :=
    exists_card_three_square_substructure_le hcard hfull heo hvalid
  refine (O.multiMiddleLinkHalfGirth_restrict_ge hQP).trans ?_
  rw [(O.restrict hQP).multiMiddleLinkHalfGirth_def]
  split_ifs
  · exact halfGirth_middleLink_le_four_of_card_three_square hQcard hQ2 hQval hC₁ hC₂ hC₃
      h₁₁ h₂₂ hne₁ h₁₂ h₂₁ (O.restrict hQP)
  · norm_num

end Section42MainProof

section DisjointThreeTwoCellsCounterexample

private lemma undirHorizGraphA_disjointThreeTwoCells (a a' : Fin 6) :
    disjointThreeTwoCells.undirHorizGraphA.Adj a a' ↔
      (a = 0 ∧ a' = 1) ∨ (a = 1 ∧ a' = 0) ∨ (a = 2 ∧ a' = 3) ∨ (a = 3 ∧ a' = 2) ∨
      (a = 4 ∧ a' = 5) ∨ (a = 5 ∧ a' = 4) :=
  undirHorizGraphA_threeCells_adj cells_disjointThreeTwoCells
    (by decide) (by decide) (by decide) a a'

private lemma undirHorizGraphB_disjointThreeTwoCells (b b' : Fin 6) :
    disjointThreeTwoCells.undirHorizGraphB.Adj b b' ↔
      (b = 0 ∧ b' = 1) ∨ (b = 1 ∧ b' = 0) ∨ (b = 2 ∧ b' = 3) ∨ (b = 3 ∧ b' = 2) ∨
      (b = 4 ∧ b' = 5) ∨ (b = 5 ∧ b' = 4) :=
  undirHorizGraphB_threeCells_adj cells_disjointThreeTwoCells
    (by decide) (by decide) (by decide) b b'

/-- Compatible orientation on `disjointThreeTwoCells` (`0 → 1`, `2 → 3`, `4 → 5` on both
factors). -/
def orientationDisjointThreeTwoCells : disjointThreeTwoCells.Orientation where
  horizA := ⟨fun a a' ↦ (a = 0 ∧ a' = 1) ∨ (a = 2 ∧ a' = 3) ∨ (a = 4 ∧ a' = 5)⟩
  horizB := ⟨fun b b' ↦ (b = 0 ∧ b' = 1) ∨ (b = 2 ∧ b' = 3) ∨ (b = 4 ∧ b' = 5)⟩
  isOrientationA := isOrientationOf_of_pairs (fun x y ↦ by dsimp; revert x y; decide)
    (fun a a' ↦ by dsimp; rw [undirHorizGraphA_disjointThreeTwoCells]; tauto)
  isOrientationB := isOrientationOf_of_pairs (fun x y ↦ by dsimp; revert x y; decide)
    (fun b b' ↦ by dsimp; rw [undirHorizGraphB_disjointThreeTwoCells]; tauto)
  compat C hC _ a a' b b' h1 h2 hne := by
    rw [cells_disjointThreeTwoCells, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hne rfl).elim, .inl ⟨.inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩,
        .inr ⟨.inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩, (hne rfl).elim]
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hne rfl).elim, .inl ⟨.inr (.inl ⟨rfl, rfl⟩), .inr (.inl ⟨rfl, rfl⟩)⟩,
        .inr ⟨.inr (.inl ⟨rfl, rfl⟩), .inr (.inl ⟨rfl, rfl⟩)⟩, (hne rfl).elim]
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hne rfl).elim, .inl ⟨.inr (.inr ⟨rfl, rfl⟩), .inr (.inr ⟨rfl, rfl⟩)⟩,
        .inr ⟨.inr (.inr ⟨rfl, rfl⟩), .inr (.inr ⟨rfl, rfl⟩)⟩, (hne rfl).elim]

/-- `disjointThreeTwoCells` has acyclic middle link (`halfGirth = ⊤`), showing that
unconstrained `3`-cell subpartitions need not satisfy `halfGirth ≤ 4`. -/
theorem halfGirth_middleLink_disjointThreeTwoCells (O : disjointThreeTwoCells.Orientation) :
    halfGirth O.middleLink = ⊤ := by
  refine halfGirth_eq_top_of_egirth_eq_top
    (egirth_middleLink_eq_top_of_matching O (fun a a₁ a₂ h1 h2 ↦ ?_) (fun b b₁ b₂ h1 h2 ↦ ?_))
  · rw [undirHorizGraphA_disjointThreeTwoCells] at h1 h2; revert a a₁ a₂ h1 h2; decide
  · rw [undirHorizGraphB_disjointThreeTwoCells] at h1 h2; revert b b₁ b₂ h1 h2; decide

/-- `disjointThreeTwoCells` is valid on `Fin 6 × Fin 6`, refuting unconstrained card-`3`
classification (`lemma:card3subpartitions`) and unconstrained `3`-cell restriction bounds. -/
theorem isValid_disjointThreeTwoCells : disjointThreeTwoCells.IsValid := by
  refine isValid_of_matching (fun C hC ↦ ?_) fun X hX Y hY hne ↦ ?_
  · rw [cells_disjointThreeTwoCells, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;> decide
  · rw [cells_disjointThreeTwoCells, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide

/-- `disjointThreeTwoCells` is not isomorphic to the lifted model `subpartitionP115` on
`Fin 6 × Fin 6` (`halfGirth = ⊤` vs `3`). -/
theorem not_subpartitionIso_disjointThreeTwoCells_P115 :
    ¬ disjointThreeTwoCells.SubpartitionIso
      (subpartitionP115.castLE (by decide : 4 ≤ 6) (by decide : 4 ≤ 6)) := by
  intro h
  have eq := h.halfGirth_middleLink_eq orientationDisjointThreeTwoCells
    (orientationCastLE (by decide : 4 ≤ 6) (by decide : 4 ≤ 6) orientationP115)
  rw [halfGirth_middleLink_disjointThreeTwoCells,
    ← halfGirth_middleLink_castLE_eq (by decide : 4 ≤ 6) (by decide : 4 ≤ 6) orientationP115 _,
    halfGirth_middleLink_subpartitionP115] at eq
  norm_num at eq

/-- `disjointThreeTwoCells` is not isomorphic to the lifted model `subpartitionP125` on
`Fin 6 × Fin 6` (`halfGirth = ⊤` vs `3`). -/
theorem not_subpartitionIso_disjointThreeTwoCells_P125 :
    ¬ disjointThreeTwoCells.SubpartitionIso
      (subpartitionP125.castLE (by decide : 4 ≤ 6) (by decide : 4 ≤ 6)) := by
  intro h
  have eq := h.halfGirth_middleLink_eq orientationDisjointThreeTwoCells
    (orientationCastLE (by decide : 4 ≤ 6) (by decide : 4 ≤ 6) orientationP125)
  rw [halfGirth_middleLink_disjointThreeTwoCells,
    ← halfGirth_middleLink_castLE_eq (by decide : 4 ≤ 6) (by decide : 4 ≤ 6) orientationP125 _,
    halfGirth_middleLink_subpartitionP125] at eq
  norm_num at eq

/-- `disjointThreeTwoCells` is not isomorphic to the lifted model `subpartitionP127` on
`Fin 6 × Fin 6` (`halfGirth = ⊤` vs `4`). -/
theorem not_subpartitionIso_disjointThreeTwoCells_P127 :
    ¬ disjointThreeTwoCells.SubpartitionIso
      (subpartitionP127.castLE (by decide : 4 ≤ 6) (by decide : 4 ≤ 6)) := by
  intro h
  have eq := h.halfGirth_middleLink_eq orientationDisjointThreeTwoCells
    (orientationCastLE (by decide : 4 ≤ 6) (by decide : 4 ≤ 6) orientationP127)
  rw [halfGirth_middleLink_disjointThreeTwoCells,
    ← halfGirth_middleLink_castLE_eq (by decide : 4 ≤ 6) (by decide : 4 ≤ 6) orientationP127 _,
    halfGirth_middleLink_subpartitionP127] at eq
  norm_num at eq

end DisjointThreeTwoCellsCounterexample

end Papers.arxiv_2501_07646
