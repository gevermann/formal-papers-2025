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

public import Papers.arxiv_2501_07646.CounterexampleType

/-!
# Nonexistence of Small Counterexamples of Type $(m, n)$

Minimum-degree bounds on the horizontal graph $\bar{\mathsf{L}}_A$ from absence of $4$-cycles in
the middle-link graph $\mathsf{L}_1$, a six-vertex lower bound under the $(4, 4)$ girth-pair
condition, and nonexistence of even or odd counterexamples of type $(m, n)$ or $(n, m)$ for
$m \le 5$ under non-degeneracy $2 \le m n$, following Section 1
and Section 4.3 of Manisha Garg and Igor Mineyev,
*"On zero-divisors and units in group rings of torsion-free CAT(0) groups"*, `arXiv:2501.07646v2`
under standard Lean axioms.

## Main declarations

- **Minimum-degree bounds on $\bar{\mathsf{L}}_A$ from middle-link half-girth**:
  `ProductSubstructure.exists_ne_undirHorizGraphA_adj_of_twoCells`,
  `ProductSubstructure.two_le_ncard_neighborSet_undirHorizGraphA`,
  `ProductSubstructure.two_le_degree_undirHorizGraphA`,
  `ProductSubstructure.two_le_degree_undirHorizGraphA_of_isEven`,
  `ProductSubstructure.two_le_degree_undirHorizGraphA_of_four_le_card_right`,
  `ProductSubstructure.two_le_degree_undirHorizGraphA_of_isOdd_of_ne` (in
  `Papers.arxiv_2501_07646`).
- **Six-vertex bound under `(4, 4)` and nonexistence for `m ≤ 5`**:
  `ProductSubstructure.Orientation.six_le_card_of_hasGirthPair_four_four`,
  `ProductSubstructure.not_isCounterexampleStructure_of_card_left_eq_two`,
  `ProductSubstructure.not_isCounterexampleStructure_of_card_right_eq_two`,
  `ProductSubstructure.not_isCounterexampleStructure_of_card_left_eq_three`,
  `ProductSubstructure.not_isCounterexampleStructure_of_card_right_eq_three`,
  `ProductSubstructure.not_isCounterexampleStructure_of_card_left_eq_four`,
  `ProductSubstructure.not_isCounterexampleStructure_of_card_right_eq_four`,
  `ProductSubstructure.not_isCounterexampleStructure_of_card_left_eq_five`,
  `ProductSubstructure.not_isCounterexampleStructure_of_card_right_eq_five`,
  `ProductSubstructure.not_isCounterexampleStructure_of_card_left_le_five`,
  `ProductSubstructure.not_isCounterexampleStructure_of_card_right_le_five`,
  `not_hasCounterexampleOfType_two`, `not_hasCounterexampleOfType_three`,
  `not_hasCounterexampleOfType_four`, `not_hasCounterexampleOfType_five`,
  `not_hasCounterexampleOfType_of_two_le_le_five`, `not_hasCounterexampleOfType_of_le_five`.

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`):
  - Section 1 (`\label{thm:noexampletypemn}`, lines 165--168):
    `not_hasCounterexampleOfType_of_two_le_le_five`, `not_hasCounterexampleOfType_of_le_five`.
  - Section 4.3 (`\label{thm:noexampletype2n}`, lines 1568--1575):
    `not_hasCounterexampleOfType_two`,
    `ProductSubstructure.not_isCounterexampleStructure_of_card_left_eq_two`,
    `ProductSubstructure.not_isCounterexampleStructure_of_card_right_eq_two`.
  - Section 4.3 (`\label{thm:noexampletype3n}`, lines 1577--1589):
    `not_hasCounterexampleOfType_three`,
    `ProductSubstructure.not_isCounterexampleStructure_of_card_left_eq_three`,
    `ProductSubstructure.not_isCounterexampleStructure_of_card_right_eq_three`.
  - Section 4.3 (`\label{thm:4nnotpossible}`, lines 1592--1636):
    `not_hasCounterexampleOfType_four`,
    `ProductSubstructure.not_isCounterexampleStructure_of_card_left_eq_four`,
    `ProductSubstructure.not_isCounterexampleStructure_of_card_right_eq_four`.
  - Section 4.3 (`\label{thm5nnotpossible}`, lines 1638--1662):
    `not_hasCounterexampleOfType_five`,
    `ProductSubstructure.not_isCounterexampleStructure_of_card_left_eq_five`,
    `ProductSubstructure.not_isCounterexampleStructure_of_card_right_eq_five`.

## Source discrepancies

- See `CounterexampleType.lean` for the degenerate $(1, 1)$ positive-integer boundary case (along
  with Lean's `Fin 0` empty-type guard) excluded by `2 ≤ m * n` in
  `not_hasCounterexampleOfType_of_le_five`.
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646
namespace ProductSubstructure
section MinDegreeAndSmallTypes
variable {A B : Type*} [Fintype A] [Fintype B]

private lemma exists_other_of_twoCell {α : Type*} {C : Finset α} (hc : C.card = 2)
    {x : α} (hx : x ∈ C) : ∃ y ∈ C, x ≠ y := by
  classical
  obtain ⟨e₁, e₂, he_ne, rfl⟩ := Finset.card_eq_two.mp hc
  rcases eq_or_ne x e₁ with rfl | hne
  exacts [⟨e₂, by simp, he_ne⟩, ⟨e₁, by simp, hne⟩]

/-- Minimum-degree lemma: if `(3 : ℝ≥0∞) ≤ halfGirth O.middleLink` and `a : A` belongs to `2`-cells
at every `(a, b)` for `b ∈ S` with `Fintype.card B + 2 ≤ 2 * S.card`, then `a` has at least two
distinct neighbors in `P.undirHorizGraphA`. -/
theorem exists_ne_undirHorizGraphA_adj_of_twoCells {P : ProductSubstructure A B}
    {O : P.Orientation} (hg : (3 : ℝ≥0∞) ≤ halfGirth O.middleLink) {a : A} {S : Finset B}
    (hS : ∀ b ∈ S, ∃ C ∈ P.cells, C.card = 2 ∧ (a, b) ∈ C)
    (hcard : Fintype.card B + 2 ≤ 2 * S.card) :
    ∃ a₁ a₂ : A, a₁ ≠ a₂ ∧ P.undirHorizGraphA.Adj a a₁ ∧ P.undirHorizGraphA.Adj a a₂ := by
  classical
  by_contra hnot
  have huniq : ∀ a₁ a₂ : A,
      P.undirHorizGraphA.Adj a a₁ → P.undirHorizGraphA.Adj a a₂ → a₁ = a₂ := fun a₁ a₂ h₁ h₂ ↦
    by_contra fun hne ↦ hnot ⟨a₁, a₂, hne, h₁, h₂⟩
  have hS_le : S.card ≤ Fintype.card B := Finset.card_le_univ S
  obtain ⟨b₀, hb₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨C₀, hC₀, hc₀, hab₀⟩ := hS b₀ hb₀
  obtain ⟨⟨a', b₀'⟩, hab₀', hne₀⟩ := exists_other_of_twoCell hc₀ hab₀
  have hadj : P.undirHorizGraphA.Adj a a' :=
    (P.undirHorizGraphA_adj a a').mpr ⟨b₀, b₀', C₀, hC₀, hc₀, hab₀, hab₀', hne₀⟩
  have hpair : ∀ b ∈ S, ∃ b' : B, ∃ C ∈ P.cells,
      C.card = 2 ∧ (a, b) ∈ C ∧ (a', b') ∈ C ∧ (a, b) ≠ (a', b') := fun b hb ↦ by
    obtain ⟨C, hC, hc, hab⟩ := hS b hb
    obtain ⟨⟨a_b, b'⟩, hab', hne⟩ := exists_other_of_twoCell hc hab
    obtain rfl : a_b = a' := huniq a_b a' ⟨b, b', C, hC, hc, hab, hab', hne⟩ hadj
    exact ⟨b', C, hC, hc, hab, hab', hne⟩
  let f : B → B := fun b ↦ if hb : b ∈ S then (hpair b hb).choose else b
  have hf_spec {b : B} (hb : b ∈ S) : ∃ C ∈ P.cells,
      C.card = 2 ∧ (a, b) ∈ C ∧ (a', f b) ∈ C ∧ (a, b) ≠ (a', f b) := by
    simp only [f, hb, ↓reduceDIte]; exact (hpair b hb).choose_spec
  have hinj : Set.InjOn f (S : Set B) := fun b₁ hb₁ b₂ hb₂ hfb ↦ by
    obtain ⟨C₁, hC₁, _, h11, h12, _⟩ := hf_spec hb₁
    obtain ⟨C₂, hC₂, _, h21, h22, _⟩ := hf_spec hb₂
    have hCeq : C₁ = C₂ := P.eq_of_mem_cells_of_mem hC₁ hC₂ h12 (hfb ▸ h22)
    subst hCeq
    by_contra hne
    exact (isDisjointVertexCell_iff.mp (P.disjointVertex hC₁) h11 h21
      (fun h ↦ hne (congrArg Prod.snd h))).1 rfl
  let T : Finset B := S.image f
  have hT_card : T.card = S.card := Finset.card_image_of_injOn hinj
  have hu_le : (S ∪ T).card ≤ Fintype.card B := Finset.card_le_univ _
  have hui := Finset.card_union_add_card_inter S T
  have hlt1 : 1 < (S ∩ T).card := by omega
  obtain ⟨b₁, b₂, hb₁, hb₂, hb₁₂⟩ := Finset.one_lt_card_iff.mp hlt1
  rcases Finset.mem_inter.mp hb₁ with ⟨hb₁S, hb₁T⟩
  rcases Finset.mem_inter.mp hb₂ with ⟨hb₂S, hb₂T⟩
  rcases Finset.mem_image.mp hb₁T with ⟨x₁, hx₁S, hfx₁⟩
  rcases Finset.mem_image.mp hb₂T with ⟨x₂, hx₂S, hfx₂⟩
  obtain ⟨C₁o, hC₁o, hc₁o, h1oA, h1oB, hne₁o⟩ := hf_spec hb₁S
  obtain ⟨C₂o, hC₂o, hc₂o, h2oA, h2oB, hne₂o⟩ := hf_spec hb₂S
  obtain ⟨C₁i, hC₁i, hc₁i, h1iA, h1iB, hne₁i⟩ := hf_spec hx₁S
  obtain ⟨C₂i, hC₂i, hc₂i, h2iA, h2iB, hne₂i⟩ := hf_spec hx₂S
  rw [hfx₁] at h1iB hne₁i; rw [hfx₂] at h2iB hne₂i
  let c : P.Color := P.colorMap (Sum.inl ⟨s(a, a'), hadj⟩)
  have hm_ne : ((c, .outDir) : P.MiddleVert) ≠ (c, .inDir) :=
    fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2
  have hle2 : halfGirth O.middleLink ≤ 2 := by
    rcases O.isOrientationA.adj_or_adj_of_adj hadj with ha | ha'
    · exact halfGirth_le_two_of_bipartite_four_cycle
        (u₁ := Sum.inr b₁) (u₂ := Sum.inr b₂) (m₁ := (c, .outDir)) (m₂ := (c, .inDir))
        (by simpa using hb₁₂) hm_ne
        (O.middleAdj_of_mem_twoCell_of_horizA_adj hC₁o hc₁o h1oA h1oB hne₁o ha).2.1
        (O.middleAdj_of_mem_twoCell_of_horizA_adj hC₂o hc₂o h2oA h2oB hne₂o ha).2.1
        (O.middleAdj_of_mem_twoCell_of_horizA_adj hC₁i hc₁i h1iA h1iB hne₁i ha).2.2.2
        (O.middleAdj_of_mem_twoCell_of_horizA_adj hC₂i hc₂i h2iA h2iB hne₂i ha).2.2.2
    · have hcol : P.colorMap (Sum.inl ⟨s(a', a), O.isOrientationA.adj_of_adj ha'⟩) = c := by
        congr 1; congr 1; exact Subtype.ext Sym2.eq_swap
      have h1o :=
        (O.middleAdj_of_mem_twoCell_of_horizA_adj hC₁o hc₁o h1oB h1oA hne₁o.symm ha').2.2.2
      have h2o :=
        (O.middleAdj_of_mem_twoCell_of_horizA_adj hC₂o hc₂o h2oB h2oA hne₂o.symm ha').2.2.2
      have h1i := (O.middleAdj_of_mem_twoCell_of_horizA_adj hC₁i hc₁i h1iB h1iA hne₁i.symm ha').2.1
      have h2i := (O.middleAdj_of_mem_twoCell_of_horizA_adj hC₂i hc₂i h2iB h2iA hne₂i.symm ha').2.1
      rw [hcol] at h1o h2o h1i h2i
      exact halfGirth_le_two_of_bipartite_four_cycle
        (u₁ := Sum.inr b₁) (u₂ := Sum.inr b₂) (m₁ := (c, .outDir)) (m₂ := (c, .inDir))
        (by simpa using hb₁₂) hm_ne h1i h2i h1o h2o
  exact absurd (Nat.cast_le.mp (hg.trans hle2 : ((3 : ℕ) : ℝ≥0∞) ≤ ((2 : ℕ) : ℝ≥0∞))) (by decide)

/-- Neighborhood-cardinality form of `exists_ne_undirHorizGraphA_adj_of_twoCells`. -/
theorem two_le_ncard_neighborSet_undirHorizGraphA {P : ProductSubstructure A B}
    {O : P.Orientation} (hg : (3 : ℝ≥0∞) ≤ halfGirth O.middleLink) {a : A} {S : Finset B}
    (hS : ∀ b ∈ S, ∃ C ∈ P.cells, C.card = 2 ∧ (a, b) ∈ C)
    (hcard : Fintype.card B + 2 ≤ 2 * S.card) :
    2 ≤ (P.undirHorizGraphA.neighborSet a).ncard := by
  obtain ⟨a₁, a₂, hne, h₁, h₂⟩ := P.exists_ne_undirHorizGraphA_adj_of_twoCells hg hS hcard
  exact Set.one_lt_ncard_iff_nontrivial.mpr ⟨a₁, h₁, a₂, h₂, hne⟩

/-- Minimum-degree bound `2 ≤ P.undirHorizGraphA.degree a` whenever `a` participates in `S.card`
`2`-cells with `Fintype.card B + 2 ≤ 2 * S.card` and `(3 : ℝ≥0∞) ≤ halfGirth O.middleLink`. -/
theorem two_le_degree_undirHorizGraphA (P : ProductSubstructure A B)
    [DecidableRel P.undirHorizGraphA.Adj] {O : P.Orientation}
    (hg : (3 : ℝ≥0∞) ≤ halfGirth O.middleLink) {a : A} {S : Finset B}
    (hS : ∀ b ∈ S, ∃ C ∈ P.cells, C.card = 2 ∧ (a, b) ∈ C)
    (hcard : Fintype.card B + 2 ≤ 2 * S.card) :
    2 ≤ P.undirHorizGraphA.degree a := by
  rw [← P.undirHorizGraphA.ncard_neighborSet a]
  exact P.two_le_ncard_neighborSet_undirHorizGraphA hg hS hcard

/-- For an even full partition with `2 ≤ Fintype.card B` and `(3 : ℝ≥0∞) ≤ halfGirth O.middleLink`,
every vertex `a : A` has degree at least `2` in `P.undirHorizGraphA`. -/
theorem two_le_degree_undirHorizGraphA_of_isEven (P : ProductSubstructure A B)
    [DecidableRel P.undirHorizGraphA.Adj] (hfull : P.IsFullPartition) (heven : P.IsEven)
    (hB : 2 ≤ Fintype.card B) {O : P.Orientation} (hg : (3 : ℝ≥0∞) ≤ halfGirth O.middleLink)
    (a : A) :
    2 ≤ P.undirHorizGraphA.degree a :=
  P.two_le_degree_undirHorizGraphA hg (S := Finset.univ)
    (fun b _ ↦ let ⟨C, hC, hab⟩ := P.isFullPartition_iff.mp hfull (a, b)
      ⟨C, hC, P.isEven_iff.mp heven C hC, hab⟩) (by simp; omega)

/-- For any even-or-odd full partition with `4 ≤ Fintype.card B` and
`(3 : ℝ≥0∞) ≤ halfGirth O.middleLink`, every vertex `a : A` has degree at least `2` in
`P.undirHorizGraphA`. -/
theorem two_le_degree_undirHorizGraphA_of_four_le_card_right (P : ProductSubstructure A B)
    [DecidableRel P.undirHorizGraphA.Adj] (hfull : P.IsFullPartition) (heo : P.IsEvenOrOdd)
    (hB : 4 ≤ Fintype.card B) {O : P.Orientation} (hg : (3 : ℝ≥0∞) ≤ halfGirth O.middleLink)
    (a : A) :
    2 ≤ P.undirHorizGraphA.degree a := by
  classical
  rcases P.isEvenOrOdd_iff.mp heo with heven | hodd
  · exact P.two_le_degree_undirHorizGraphA_of_isEven hfull heven (by omega) hg a
  · obtain ⟨⟨C₀, ⟨_, hc₀⟩, huniq⟩, hcards⟩ := P.isOdd_iff.mp hodd
    obtain ⟨⟨_, b₀⟩, hC₀_eq⟩ := Finset.card_eq_one.mp hc₀
    refine P.two_le_degree_undirHorizGraphA hg (S := Finset.univ.erase b₀) (fun b hb ↦ ?_) ?_
    · obtain ⟨C, hC, hab⟩ := P.isFullPartition_iff.mp hfull (a, b)
      refine ⟨C, hC, (hcards C hC).resolve_left fun h1 ↦ ?_, hab⟩
      rw [huniq C ⟨hC, h1⟩, hC₀_eq, Finset.mem_singleton] at hab
      exact (Finset.mem_erase.mp hb).1 (congrArg Prod.snd hab)
    · have hce := Finset.card_erase_of_mem (Finset.mem_univ b₀)
      rw [Finset.card_univ] at hce; omega

/-- For an odd full partition with unique `1`-cell `{(a₀, b₀)}`, `3 ≤ Fintype.card B`, and
`(3 : ℝ≥0∞) ≤ halfGirth O.middleLink`, every `a ≠ a₀` has degree at least `2` in
`P.undirHorizGraphA`. -/
theorem two_le_degree_undirHorizGraphA_of_isOdd_of_ne (P : ProductSubstructure A B)
    [DecidableRel P.undirHorizGraphA.Adj] (hfull : P.IsFullPartition) (hodd : P.IsOdd)
    (hB : 3 ≤ Fintype.card B) {O : P.Orientation} (hg : (3 : ℝ≥0∞) ≤ halfGirth O.middleLink)
    {a₀ : A} {b₀ : B} (hC₀ : ({(a₀, b₀)} : Finset (A × B)) ∈ P.cells) {a : A} (hne : a ≠ a₀) :
    2 ≤ P.undirHorizGraphA.degree a := by
  obtain ⟨⟨C₁, _, huniq⟩, hcards⟩ := P.isOdd_iff.mp hodd
  have hC₁_eq : C₁ = {(a₀, b₀)} := (huniq {(a₀, b₀)} ⟨hC₀, Finset.card_singleton _⟩).symm
  refine P.two_le_degree_undirHorizGraphA hg (S := Finset.univ) (fun b _ ↦ ?_) (by simp; omega)
  obtain ⟨C, hC, hab⟩ := P.isFullPartition_iff.mp hfull (a, b)
  refine ⟨C, hC, (hcards C hC).resolve_left fun h1 ↦ ?_, hab⟩
  rw [huniq C ⟨hC, h1⟩, hC₁_eq, Finset.mem_singleton] at hab
  exact hne (congrArg Prod.fst hab)

private lemma egirth_le_three_of_triangle {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    G.egirth ≤ 3 := by
  let w : G.Walk x x := .cons hxy (.cons hyz (.cons hzx .nil))
  have hw : w.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simp [w, SimpleGraph.Walk.isPath_def, hxy.ne.symm, hyz.ne, hzx.ne], by simp [w]⟩
  exact hw.egirth_le_length

private lemma egirth_le_card_of_forall_two_le_degree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    G.egirth ≤ Fintype.card V := by
  have hsum : 2 * Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  have hncard : Nat.card V ≤ G.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, ← G.coe_edgeFinset, Set.ncard_coe_finset]; omega
  obtain ⟨_, c, hc⟩ := G.exists_isCycle_of_card_le hncard
  exact hc.egirth_le_length.trans (Nat.cast_le.mpr (by simpa using hc.support_nodup.length_le_card))

private lemma four_le_egirth_and_three_le_halfGirth {P : ProductSubstructure A B}
    {O : P.Orientation} (hg : O.HasGirthPair 6 3 ∨ O.HasGirthPair 4 4) :
    (4 : ℕ∞) ≤ P.undirHorizGraphA.egirth ∧ (4 : ℕ∞) ≤ P.undirHorizGraphB.egirth ∧
      (3 : ℝ≥0∞) ≤ halfGirth O.middleLink := by
  rw [O.hasGirthPair_def, O.hasGirthPair_def, O.ugirth_horizAB] at hg
  rcases hg with ⟨h6, h3⟩ | ⟨h4, h4'⟩
  · have h4 : (4 : ℕ∞) ≤ min P.undirHorizGraphA.egirth P.undirHorizGraphB.egirth :=
      le_trans (by decide) h6
    exact ⟨(le_min_iff.mp h4).1, (le_min_iff.mp h4).2, h3⟩
  · exact ⟨(le_min_iff.mp h4).1, (le_min_iff.mp h4).2, le_trans (by norm_num) h4'⟩

/-- No counterexample product structure exists when `Fintype.card A = 2` and
`1 ≤ Fintype.card B`. -/
theorem not_isCounterexampleStructure_of_card_left_eq_two (hA : Fintype.card A = 2)
    (hB : 1 ≤ Fintype.card B) (P : ProductSubstructure A B) :
    ¬ P.IsCounterexampleStructure := by
  classical
  rintro hP
  rcases P.isCounterexampleStructure_iff.mp hP with ⟨hfull, heo, hval⟩
  rcases eq_or_lt_of_le hB with hB1 | hB2
  · exact P.not_isFullPartition_and_isEvenOrOdd_of_card_right_eq_one (by omega) hB1.symm
      ⟨hfull, heo⟩
  have hcard : 2 ≤ Fintype.card A * Fintype.card B := by rw [hA]; omega
  have heven : P.IsEven := (P.isEvenOrOdd_iff.mp heo).resolve_right fun hodd ↦ by
    have hm := P.card_mul_add_one_eq_two_mul_card_cells hfull hodd; rw [hA] at hm; omega
  obtain ⟨O, _, hg⟩ := (P.isValid_iff_exists_six_three_or_four_four hcard hfull heo).mp hval
  obtain ⟨_, _, hml⟩ := four_le_egirth_and_three_le_halfGirth hg
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  let a : A := Classical.arbitrary A
  have hdeg := P.two_le_degree_undirHorizGraphA_of_isEven hfull heven hB2 hml a
  have hlt := P.undirHorizGraphA.degree_lt_card_verts a
  omega

/-- No counterexample product structure exists when `1 ≤ Fintype.card A` and
`Fintype.card B = 2`. -/
theorem not_isCounterexampleStructure_of_card_right_eq_two (hA : 1 ≤ Fintype.card A)
    (hB : Fintype.card B = 2) (P : ProductSubstructure A B) :
    ¬ P.IsCounterexampleStructure :=
  mt P.isCounterexampleStructure_transpose_iff.mpr
    (not_isCounterexampleStructure_of_card_left_eq_two hB hA P.transpose)

/-- No counterexample product structure exists when `Fintype.card A = 3` and
`1 ≤ Fintype.card B`. -/
theorem not_isCounterexampleStructure_of_card_left_eq_three (hA : Fintype.card A = 3)
    (hB : 1 ≤ Fintype.card B) (P : ProductSubstructure A B) :
    ¬ P.IsCounterexampleStructure := by
  classical
  rintro hP
  rcases P.isCounterexampleStructure_iff.mp hP with ⟨hfull, heo, hval⟩
  by_cases hB4 : 4 ≤ Fintype.card B
  · have hcard : 2 ≤ Fintype.card A * Fintype.card B := by rw [hA]; omega
    obtain ⟨O, _, hg⟩ := (P.isValid_iff_exists_six_three_or_four_four hcard hfull heo).mp hval
    obtain ⟨hgA, _, hml⟩ := four_le_egirth_and_three_le_halfGirth hg
    have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    have hle3 : P.undirHorizGraphA.egirth ≤ 3 := by
      simpa [hA] using egirth_le_card_of_forall_two_le_degree
        (P.two_le_degree_undirHorizGraphA_of_four_le_card_right hfull heo hB4 hml)
    exact absurd (Nat.cast_le.mp (hgA.trans hle3 : ((4 : ℕ) : ℕ∞) ≤ (3 : ℕ))) (by decide)
  interval_cases hBc : Fintype.card B
  · exact P.not_isFullPartition_and_isEvenOrOdd_of_card_right_eq_one (by omega) hBc ⟨hfull, heo⟩
  · exact P.not_isCounterexampleStructure_of_card_right_eq_two (by omega) hBc hP
  · have hcard : 2 ≤ Fintype.card A * Fintype.card B := by rw [hA, hBc]; decide
    have hodd : P.IsOdd := (P.isEvenOrOdd_iff.mp heo).resolve_left fun heven ↦ by
      have hm := P.card_mul_eq_two_mul_card_cells hfull heven; rw [hA, hBc] at hm; omega
    obtain ⟨O, _, hg⟩ := (P.isValid_iff_exists_six_three_or_four_four hcard hfull heo).mp hval
    obtain ⟨hgA, _, hml⟩ := four_le_egirth_and_three_le_halfGirth hg
    obtain ⟨⟨C₀, ⟨hC₀, hc₀⟩, _⟩, _⟩ := P.isOdd_iff.mp hodd
    obtain ⟨⟨a₀, b₀⟩, rfl⟩ := Finset.card_eq_one.mp hc₀
    have herase : (Finset.univ.erase a₀).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, hA]
    obtain ⟨a₁, a₂, h₁₂, heq⟩ := Finset.card_eq_two.mp herase
    have ha₁0 : a₁ ≠ a₀ := (Finset.mem_erase.mp (heq ▸ Finset.mem_insert_self a₁ {a₂})).1
    have ha₂_mem : a₂ ∈ Finset.univ.erase a₀ :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
    have ha₂0 : a₂ ≠ a₀ := (Finset.mem_erase.mp ha₂_mem).1
    have hmemA (x : A) : x = a₀ ∨ x = a₁ ∨ x = a₂ := by
      rcases eq_or_ne x a₀ with rfl | hx
      · exact .inl rfl
      · have hx' : x ∈ ({a₁, a₂} : Finset A) := heq ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
        exact .inr (by simpa using hx')
    obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂⟩ := Finset.one_lt_card_iff.mp
      (P.two_le_degree_undirHorizGraphA_of_isOdd_of_ne hfull hodd (by omega) hml hC₀ ha₁0)
    rw [P.undirHorizGraphA.mem_neighborFinset] at hu₁ hu₂
    have hadj₁₀ : P.undirHorizGraphA.Adj a₁ a₀ := by
      rcases hmemA u₁ with rfl | rfl | rfl
      · exact hu₁
      · exact (hu₁.ne rfl).elim
      · rcases hmemA u₂ with rfl | rfl | rfl
        exacts [hu₂, (hu₂.ne rfl).elim, (hu₁₂ rfl).elim]
    have hadj₁₂ : P.undirHorizGraphA.Adj a₁ a₂ := by
      rcases hmemA u₁ with rfl | rfl | rfl
      · rcases hmemA u₂ with rfl | rfl | rfl
        exacts [(hu₁₂ rfl).elim, (hu₂.ne rfl).elim, hu₂]
      · exact (hu₁.ne rfl).elim
      · exact hu₁
    obtain ⟨v₁, v₂, hv₁, hv₂, hv₁₂⟩ := Finset.one_lt_card_iff.mp
      (P.two_le_degree_undirHorizGraphA_of_isOdd_of_ne hfull hodd (by omega) hml hC₀ ha₂0)
    rw [P.undirHorizGraphA.mem_neighborFinset] at hv₁ hv₂
    have hadj₂₀ : P.undirHorizGraphA.Adj a₂ a₀ := by
      rcases hmemA v₁ with rfl | rfl | rfl
      · exact hv₁
      · rcases hmemA v₂ with rfl | rfl | rfl
        exacts [hv₂, (hv₁₂ rfl).elim, (hv₂.ne rfl).elim]
      · exact (hv₁.ne rfl).elim
    have hle3 := egirth_le_three_of_triangle hadj₁₀.symm hadj₁₂ hadj₂₀
    exact absurd (Nat.cast_le.mp (hgA.trans hle3 : ((4 : ℕ) : ℕ∞) ≤ (3 : ℕ))) (by decide)

/-- No counterexample product structure exists when `1 ≤ Fintype.card A` and
`Fintype.card B = 3`. -/
theorem not_isCounterexampleStructure_of_card_right_eq_three (hA : 1 ≤ Fintype.card A)
    (hB : Fintype.card B = 3) (P : ProductSubstructure A B) :
    ¬ P.IsCounterexampleStructure :=
  mt P.isCounterexampleStructure_transpose_iff.mpr
    (not_isCounterexampleStructure_of_card_left_eq_three hB hA P.transpose)

private lemma exists_middleAdj_inr_and_inr_of_shared_left {P : ProductSubstructure A B}
    (O : P.Orientation) {C C' : Finset (A × B)}
    (hC : C ∈ P.cells) (hc : C.card = 2) (hC' : C' ∈ P.cells) (hc' : C'.card = 2)
    {a a' : A} {b b' b₂ b₂' : B}
    (h₁ : (a, b) ∈ C) (h₂ : (a', b') ∈ C) (hne : (a, b) ≠ (a', b'))
    (h₁' : (a, b₂) ∈ C') (h₂' : (a', b₂') ∈ C') (hne' : (a, b₂) ≠ (a', b₂')) :
    ∃ m : P.MiddleVert,
      m.1 = P.colorMap (Sum.inl ⟨s(a, a'),
        (P.undirHorizGraphA_adj a a').mpr ⟨b, b', C, hC, hc, h₁, h₂, hne⟩⟩) ∧
      O.MiddleAdj (Sum.inr b) m ∧ O.MiddleAdj (Sum.inr b₂) m := by
  let hadj : P.undirHorizGraphA.Adj a a' := ⟨b, b', C, hC, hc, h₁, h₂, hne⟩
  rcases O.isOrientationA.adj_or_adj_of_adj hadj with ha | ha'
  · exact ⟨(P.colorMap (Sum.inl ⟨s(a, a'), hadj⟩), .outDir), rfl,
      (O.middleAdj_of_mem_twoCell_of_horizA_adj hC hc h₁ h₂ hne ha).2.1,
      (O.middleAdj_of_mem_twoCell_of_horizA_adj hC' hc' h₁' h₂' hne' ha).2.1⟩
  · have hcol : P.colorMap (Sum.inl ⟨s(a', a), O.isOrientationA.adj_of_adj ha'⟩) =
        P.colorMap (Sum.inl ⟨s(a, a'), hadj⟩) := by
      congr 1; congr 1; exact Subtype.ext Sym2.eq_swap
    have hm₁ := (O.middleAdj_of_mem_twoCell_of_horizA_adj hC hc h₂ h₁ hne.symm ha').2.2.2
    have hm₂ := (O.middleAdj_of_mem_twoCell_of_horizA_adj hC' hc' h₂' h₁' hne'.symm ha').2.2.2
    rw [hcol] at hm₁ hm₂
    exact ⟨(P.colorMap (Sum.inl ⟨s(a, a'), hadj⟩), .inDir), rfl, hm₁, hm₂⟩

private lemma six_le_card_left_of_five_twoCells {P : ProductSubstructure A B}
    (O : P.Orientation) (hgA : (4 : ℕ∞) ≤ P.undirHorizGraphA.egirth)
    (hgml : (4 : ℝ≥0∞) ≤ halfGirth O.middleLink)
    {a₁ a₂ a₃ a₄ x₄ x₅ : A} {b₁ b₂ b₃ b₄ y₄ y₅ : B}
    {C₁ C₂ C₃ C₄ C₅ : Finset (A × B)}
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₁₄ : a₁ ≠ a₄)
    (ha₂₃ : a₂ ≠ a₃) (ha₂₄ : a₂ ≠ a₄) (ha₃₄ : a₃ ≠ a₄)
    (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃)
    (hC₁ : C₁ ∈ P.cells) (hc₁ : C₁.card = 2) (h11 : (a₁, b₁) ∈ C₁) (h22 : (a₂, b₂) ∈ C₁)
    (hne₁ : (a₁, b₁) ≠ (a₂, b₂))
    (hC₂ : C₂ ∈ P.cells) (hc₂ : C₂.card = 2) (h12 : (a₁, b₂) ∈ C₂) (h33 : (a₃, b₃) ∈ C₂)
    (hne₂ : (a₁, b₂) ≠ (a₃, b₃))
    (hC₃ : C₃ ∈ P.cells) (hc₃ : C₃.card = 2) (h21 : (a₂, b₁) ∈ C₃) (h44 : (a₄, b₄) ∈ C₃)
    (hne₃ : (a₂, b₁) ≠ (a₄, b₄))
    (hC₄ : C₄ ∈ P.cells) (hc₄ : C₄.card = 2) (h13 : (a₁, b₃) ∈ C₄) (hxy₄ : (x₄, y₄) ∈ C₄)
    (hne₄ : (a₁, b₃) ≠ (x₄, y₄))
    (hC₅ : C₅ ∈ P.cells) (hc₅ : C₅.card = 2) (h23 : (a₂, b₃) ∈ C₅) (hxy₅ : (x₅, y₅) ∈ C₅)
    (hne₅ : (a₂, b₃) ≠ (x₅, y₅)) :
    6 ≤ Fintype.card A := by
  classical
  have hnot_tri {u v w : A} (huv : P.undirHorizGraphA.Adj u v)
      (hvw : P.undirHorizGraphA.Adj v w) (hwu : P.undirHorizGraphA.Adj w u) : False :=
    absurd (Nat.cast_le.mp (hgA.trans (egirth_le_three_of_triangle huv hvw hwu) :
      ((4 : ℕ) : ℕ∞) ≤ (3 : ℕ))) (by decide)
  have hnot_six {u₁ u₂ u₃ : A ⊕ B} {m₁ m₂ m₃ : P.MiddleVert}
      (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃) (hu₂₃ : u₂ ≠ u₃) (hm₁₂ : m₁ ≠ m₂)
      (h₁₁ : O.MiddleAdj u₁ m₁) (h₂₁ : O.MiddleAdj u₂ m₁)
      (h₂₂ : O.MiddleAdj u₂ m₂) (h₃₂ : O.MiddleAdj u₃ m₂)
      (h₃₃ : O.MiddleAdj u₃ m₃) (h₁₃ : O.MiddleAdj u₁ m₃) : False :=
    absurd (Nat.cast_le.mp (hgml.trans (halfGirth_le_three_of_bipartite_six_cycle
      (G := O.middleLink) hu₁₂ hu₁₃ hu₂₃ hm₁₂ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃) :
      ((4 : ℕ) : ℝ≥0∞) ≤ ((3 : ℕ) : ℝ≥0∞))) (by decide)
  obtain ⟨m₁a, m₁b, _, hm₁a_c, hm₁b_c, ha₁m₁a, hb₁m₁a, ha₂m₁b, hb₂m₁b⟩ :=
    O.exists_ne_middleAdj_of_mem_twoCell hC₁ hc₁ h11 h22 hne₁
  obtain ⟨m₂a, _, _, hm₂a_c, _, ha₁m₂a, hb₂m₂a, _, _⟩ :=
    O.exists_ne_middleAdj_of_mem_twoCell hC₂ hc₂ h12 h33 hne₂
  obtain ⟨m₃a, _, _, hm₃a_c, _, ha₂m₃a, hb₁m₃a, _, _⟩ :=
    O.exists_ne_middleAdj_of_mem_twoCell hC₃ hc₃ h21 h44 hne₃
  obtain ⟨m₄a, ha₁m₄a, hb₃m₄a⟩ := O.exists_middleAdj_inl_and_inr_of_mem_twoCell hC₄ hc₄ h13
  obtain ⟨m₅a, ha₂m₅a, hb₃m₅a⟩ := O.exists_middleAdj_inl_and_inr_of_mem_twoCell hC₅ hc₅ h23
  obtain ⟨hm₂_ne_c₁, hm₃_ne_c₁, _⟩ :=
    O.middleLink_rectangle_rigidity hgml hC₁ hc₁ h11 h22 hne₁ ha₁m₂a hb₂m₂a ha₂m₃a hb₁m₃a
  have hadj₁₂ : P.undirHorizGraphA.Adj a₁ a₂ := ⟨b₁, b₂, C₁, hC₁, hc₁, h11, h22, hne₁⟩
  have hadj₁₃ : P.undirHorizGraphA.Adj a₁ a₃ := ⟨b₂, b₃, C₂, hC₂, hc₂, h12, h33, hne₂⟩
  have hadj₂₄ : P.undirHorizGraphA.Adj a₂ a₄ := ⟨b₁, b₄, C₃, hC₃, hc₃, h21, h44, hne₃⟩
  have hadj₁x₄ : P.undirHorizGraphA.Adj a₁ x₄ := ⟨b₃, y₄, C₄, hC₄, hc₄, h13, hxy₄, hne₄⟩
  have hadj₂x₅ : P.undirHorizGraphA.Adj a₂ x₅ := ⟨b₃, y₅, C₅, hC₅, hc₅, h23, hxy₅, hne₅⟩
  have hx₄_ne_a₁ : x₄ ≠ a₁ :=
    (isDisjointVertexCell_iff.mp (P.disjointVertex hC₄) h13 hxy₄ hne₄).1.symm
  have hx₅_ne_a₂ : x₅ ≠ a₂ :=
    (isDisjointVertexCell_iff.mp (P.disjointVertex hC₅) h23 hxy₅ hne₅).1.symm
  have hx₄_ne_a₄ : x₄ ≠ a₄ := fun h ↦ hnot_tri hadj₁₂ hadj₂₄ (h ▸ hadj₁x₄).symm
  have hx₅_ne_a₃ : x₅ ≠ a₃ := fun h ↦ hnot_tri hadj₁₂ (h ▸ hadj₂x₅) hadj₁₃.symm
  have hx₄_ne_x₅ : x₄ ≠ x₅ := fun h ↦ hnot_tri hadj₁₂ (h ▸ hadj₂x₅) hadj₁x₄.symm
  have hx₄_ne_a₂ : x₄ ≠ a₂ := fun hx ↦ by
    obtain ⟨m, hm_c, hb₁m, hb₃m⟩ := exists_middleAdj_inr_and_inr_of_shared_left O
      hC₁ hc₁ hC₄ hc₄ h11 h22 hne₁ h13 (hx ▸ hxy₄) (hx ▸ hne₄)
    exact hnot_six (u₁ := Sum.inl a₂) (u₂ := Sum.inr b₁) (u₃ := Sum.inr b₃)
      (by simp) (by simp) (by simpa using hb₁₃)
      (fun h ↦ hm₃_ne_c₁ ((congrArg Prod.fst h).trans hm_c))
      ha₂m₃a hb₁m₃a hb₁m hb₃m hb₃m₅a ha₂m₅a
  have hx₄_ne_a₃ : x₄ ≠ a₃ := fun hx ↦ by
    obtain ⟨m, hm_c, hb₂m, hb₃m⟩ := exists_middleAdj_inr_and_inr_of_shared_left O
      hC₂ hc₂ hC₄ hc₄ h12 h33 hne₂ h13 (hx ▸ hxy₄) (hx ▸ hne₄)
    exact hnot_six (u₁ := Sum.inl a₂) (u₂ := Sum.inr b₂) (u₃ := Sum.inr b₃)
      (by simp) (by simp) (by simpa using hb₂₃)
      (fun h ↦ hm₂_ne_c₁ (hm₂a_c.trans ((hm_c.symm.trans (congrArg Prod.fst h.symm)).trans hm₁b_c)))
      ha₂m₁b hb₂m₁b hb₂m hb₃m hb₃m₅a ha₂m₅a
  have hx₅_ne_a₁ : x₅ ≠ a₁ := fun hx ↦ by
    obtain ⟨m, hm_c, hb₂m, hb₃m⟩ := exists_middleAdj_inr_and_inr_of_shared_left O
      hC₁ hc₁ hC₅ hc₅ h22 h11 hne₁.symm h23 (hx ▸ hxy₅) (hx ▸ hne₅)
    have hm_c' : m.1 = m₁a.1 := by
      rw [hm_c, hm₁a_c]; congr 1; congr 1; exact Subtype.ext Sym2.eq_swap
    exact hnot_six (u₁ := Sum.inl a₁) (u₂ := Sum.inr b₂) (u₃ := Sum.inr b₃)
      (by simp) (by simp) (by simpa using hb₂₃)
      (fun h ↦ hm₂_ne_c₁ (hm₁a_c ▸ ((congrArg Prod.fst h).trans hm_c')))
      ha₁m₂a hb₂m₂a hb₂m hb₃m hb₃m₄a ha₁m₄a
  have hx₅_ne_a₄ : x₅ ≠ a₄ := fun hx ↦ by
    obtain ⟨m, hm_c, hb₁m, hb₃m⟩ := exists_middleAdj_inr_and_inr_of_shared_left O
      hC₃ hc₃ hC₅ hc₅ h21 h44 hne₃ h23 (hx ▸ hxy₅) (hx ▸ hne₅)
    exact hnot_six (u₁ := Sum.inl a₁) (u₂ := Sum.inr b₁) (u₃ := Sum.inr b₃)
      (by simp) (by simp) (by simpa using hb₁₃)
      (fun h ↦ hm₃_ne_c₁ (hm₃a_c.trans ((hm_c.symm.trans (congrArg Prod.fst h.symm)).trans hm₁a_c)))
      ha₁m₁a hb₁m₁a hb₁m hb₃m hb₃m₄a ha₁m₄a
  let S : Finset A := {a₁, a₂, a₃, a₄, x₄, x₅}
  have hScard : S.card = 6 := by
    simp [S, ha₁₂, ha₁₃, ha₁₄, ha₂₃, ha₂₄, ha₃₄,
      hx₄_ne_a₁.symm, hx₄_ne_a₂.symm, hx₄_ne_a₃.symm, hx₄_ne_a₄.symm,
      hx₅_ne_a₁.symm, hx₅_ne_a₂.symm, hx₅_ne_a₃.symm, hx₅_ne_a₄.symm, hx₄_ne_x₅]
  exact hScard ▸ Finset.card_le_univ S

private lemma six_le_card_left_of_hasGirthPair_four_four {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) {O : P.Orientation} (hg : O.HasGirthPair 4 4) :
    6 ≤ Fintype.card A := by
  classical
  obtain ⟨hA, hB⟩ := P.two_le_card_of_isFullPartition hcard hfull heo
  rw [O.hasGirthPair_def, O.ugirth_horizAB] at hg
  rcases hg with ⟨h4, hgml⟩
  rcases le_min_iff.mp h4 with ⟨hgA, hgB⟩
  have hnot_triA {u v w : A} (huv : P.undirHorizGraphA.Adj u v)
      (hvw : P.undirHorizGraphA.Adj v w) (hwu : P.undirHorizGraphA.Adj w u) : False :=
    absurd (Nat.cast_le.mp (hgA.trans (egirth_le_three_of_triangle huv hvw hwu) :
      ((4 : ℕ) : ℕ∞) ≤ (3 : ℕ))) (by decide)
  have hnot_triB {u v w : B} (huv : P.undirHorizGraphB.Adj u v)
      (hvw : P.undirHorizGraphB.Adj v w) (hwu : P.undirHorizGraphB.Adj w u) : False :=
    absurd (Nat.cast_le.mp (hgB.trans (egirth_le_three_of_triangle huv hvw hwu) :
      ((4 : ℕ) : ℕ∞) ≤ (3 : ℕ))) (by decide)
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hex_e₀ : ∃ e₀ : A × B, ∀ e : A × B, e ≠ e₀ → ∃ C ∈ P.cells, C.card = 2 ∧ e ∈ C := by
    rcases P.isEvenOrOdd_iff.mp heo with heven | hodd
    · exact ⟨(Classical.arbitrary A, Classical.arbitrary B), fun e _ ↦
        let ⟨C, hC, he⟩ := P.isFullPartition_iff.mp hfull e
        ⟨C, hC, P.isEven_iff.mp heven C hC, he⟩⟩
    · obtain ⟨⟨C₀, ⟨_, hc₀⟩, huniq⟩, hcards⟩ := P.isOdd_iff.mp hodd
      obtain ⟨e₀, rfl⟩ := Finset.card_eq_one.mp hc₀
      refine ⟨e₀, fun e hne ↦ ?_⟩
      obtain ⟨C, hC, he⟩ := P.isFullPartition_iff.mp hfull e
      refine ⟨C, hC, (hcards C hC).resolve_left fun h1 ↦ ?_, he⟩
      rw [huniq C ⟨hC, h1⟩, Finset.mem_singleton] at he; exact hne he
  obtain ⟨⟨a₀, b₀⟩, htwo⟩ := hex_e₀
  obtain ⟨a₁, ha₁₀⟩ := exists_ne a₀
  obtain ⟨b₁, hb₁₀⟩ := exists_ne b₀
  obtain ⟨C₁, hC₁, hc₁, h11⟩ := htwo (a₁, b₁) (fun h ↦ ha₁₀ (congrArg Prod.fst h))
  obtain ⟨⟨a₂, b₂⟩, h22, hne₁⟩ := exists_other_of_twoCell hc₁ h11
  obtain ⟨C₂, hC₂, hc₂, h12⟩ := htwo (a₁, b₂) (fun h ↦ ha₁₀ (congrArg Prod.fst h))
  obtain ⟨⟨a₃, b₃⟩, h33, hne₂⟩ := exists_other_of_twoCell hc₂ h12
  obtain ⟨C₃, hC₃, hc₃, h21⟩ := htwo (a₂, b₁) (fun h ↦ hb₁₀ (congrArg Prod.snd h))
  obtain ⟨⟨a₄, b₄⟩, h44, hne₃⟩ := exists_other_of_twoCell hc₃ h21
  obtain ⟨ha₁₂, _⟩ := isDisjointVertexCell_iff.mp (P.disjointVertex hC₁) h11 h22 hne₁
  obtain ⟨ha₁₃, hb₂₃⟩ := isDisjointVertexCell_iff.mp (P.disjointVertex hC₂) h12 h33 hne₂
  obtain ⟨ha₂₄, hb₁₄⟩ := isDisjointVertexCell_iff.mp (P.disjointVertex hC₃) h21 h44 hne₃
  obtain ⟨m₂, _, _, hm₂_c, _, ha₁m₂, hb₂m₂, _, _⟩ :=
    O.exists_ne_middleAdj_of_mem_twoCell hC₂ hc₂ h12 h33 hne₂
  obtain ⟨m₃, _, _, hm₃_c, _, ha₂m₃, hb₁m₃, _, _⟩ :=
    O.exists_ne_middleAdj_of_mem_twoCell hC₃ hc₃ h21 h44 hne₃
  obtain ⟨hm₂_ne, hm₃_ne, _⟩ :=
    O.middleLink_rectangle_rigidity hgml hC₁ hc₁ h11 h22 hne₁ ha₁m₂ hb₂m₂ ha₂m₃ hb₁m₃
  have ha₂₃ : a₂ ≠ a₃ := by rintro rfl; exact hm₂_ne (hm₂_c.trans (by congr 1))
  have hb₁₃ : b₁ ≠ b₃ := by
    rintro rfl
    have hcb := P.colorMap_inl_eq_inr_of_mem_cell hC₂ hc₂ h12 h33 hne₂
    have hcb₁ := P.colorMap_inl_eq_inr_of_mem_cell hC₁ hc₁ h11 h22 hne₁
    refine hm₂_ne (hm₂_c.trans (hcb.trans (Eq.trans ?_ hcb₁.symm)))
    congr 1; congr 1; exact Subtype.ext Sym2.eq_swap
  have ha₁₄ : a₁ ≠ a₄ := by
    rintro rfl; refine hm₃_ne (hm₃_c.trans ?_); congr 1; congr 1; exact Subtype.ext Sym2.eq_swap
  have hb₂₄ : b₂ ≠ b₄ := by
    rintro rfl
    exact hm₃_ne (hm₃_c.trans ((P.colorMap_inl_eq_inr_of_mem_cell hC₃ hc₃ h21 h44 hne₃).trans
      (P.colorMap_inl_eq_inr_of_mem_cell hC₁ hc₁ h11 h22 hne₁).symm))
  have ha₃₄ : a₃ ≠ a₄ := by
    rintro rfl
    exact hnot_triA ⟨b₁, b₂, C₁, hC₁, hc₁, h11, h22, hne₁⟩
      ⟨b₁, b₄, C₃, hC₃, hc₃, h21, h44, hne₃⟩ ⟨b₃, b₂, C₂, hC₂, hc₂, h33, h12, hne₂.symm⟩
  have hb₃₄ : b₃ ≠ b₄ := by
    rintro rfl
    exact hnot_triB ⟨a₁, a₂, C₁, hC₁, hc₁, h11, h22, hne₁⟩
      ⟨a₁, a₃, C₂, hC₂, hc₂, h12, h33, hne₂⟩ ⟨a₄, a₂, C₃, hC₃, hc₃, h44, h21, hne₃.symm⟩
  rcases eq_or_ne b₃ b₀ with rfl | hb₃₀
  · obtain ⟨C₄, hC₄, hc₄, h24⟩ := htwo (a₂, b₄) (fun h ↦ hb₃₄.symm (congrArg Prod.snd h))
    obtain ⟨⟨x₄, y₄⟩, hxy₄, hne₄⟩ := exists_other_of_twoCell hc₄ h24
    obtain ⟨C₅, hC₅, hc₅, h14⟩ := htwo (a₁, b₄) (fun h ↦ hb₃₄.symm (congrArg Prod.snd h))
    obtain ⟨⟨x₅, y₅⟩, hxy₅, hne₅⟩ := exists_other_of_twoCell hc₅ h14
    exact six_le_card_left_of_five_twoCells O hgA hgml
      ha₁₂.symm ha₂₄ ha₂₃ ha₁₄ ha₁₃ ha₃₄.symm hb₂₄ hb₁₄
      hC₁ hc₁ h22 h11 hne₁.symm hC₃ hc₃ h21 h44 hne₃ hC₂ hc₂ h12 h33 hne₂
      hC₄ hc₄ h24 hxy₄ hne₄ hC₅ hc₅ h14 hxy₅ hne₅
  · obtain ⟨C₄, hC₄, hc₄, h13⟩ := htwo (a₁, b₃) (fun h ↦ hb₃₀ (congrArg Prod.snd h))
    obtain ⟨⟨x₄, y₄⟩, hxy₄, hne₄⟩ := exists_other_of_twoCell hc₄ h13
    obtain ⟨C₅, hC₅, hc₅, h23⟩ := htwo (a₂, b₃) (fun h ↦ hb₃₀ (congrArg Prod.snd h))
    obtain ⟨⟨x₅, y₅⟩, hxy₅, hne₅⟩ := exists_other_of_twoCell hc₅ h23
    exact six_le_card_left_of_five_twoCells O hgA hgml
      ha₁₂ ha₁₃ ha₁₄ ha₂₃ ha₂₄ ha₃₄ hb₁₃ hb₂₃
      hC₁ hc₁ h11 h22 hne₁ hC₂ hc₂ h12 h33 hne₂ hC₃ hc₃ h21 h44 hne₃
      hC₄ hc₄ h13 hxy₄ hne₄ hC₅ hc₅ h23 hxy₅ hne₅

/-- Six-vertex lower bound under `HasGirthPair 4 4`: every full even-or-odd product structure with
`2 ≤ Fintype.card A * Fintype.card B` admitting an orientation with `O.HasGirthPair 4 4` satisfies
`6 ≤ Fintype.card A` and `6 ≤ Fintype.card B`. -/
theorem Orientation.six_le_card_of_hasGirthPair_four_four {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) (O : P.Orientation) (hg : O.HasGirthPair 4 4) :
    6 ≤ Fintype.card A ∧ 6 ≤ Fintype.card B := by
  refine ⟨six_le_card_left_of_hasGirthPair_four_four hcard hfull heo hg, ?_⟩
  exact six_le_card_left_of_hasGirthPair_four_four (by rwa [mul_comm])
    (P.isFullPartition_transpose_iff.mpr hfull) (P.isEvenOrOdd_transpose_iff.mpr heo)
    ((O.hasGirthPair_transpose_iff 4 4).mpr hg)

/-- No counterexample product structure exists when `2 ≤ Fintype.card A ≤ 5` and
`1 ≤ Fintype.card B`. -/
theorem not_isCounterexampleStructure_of_card_left_le_five (hA2 : 2 ≤ Fintype.card A)
    (hA5 : Fintype.card A ≤ 5) (hB : 1 ≤ Fintype.card B) (P : ProductSubstructure A B) :
    ¬ P.IsCounterexampleStructure := by
  classical
  by_cases hA4 : 4 ≤ Fintype.card A
  · rintro hP
    rcases P.isCounterexampleStructure_iff.mp hP with ⟨hfull, heo, hval⟩
    by_cases hB4 : 4 ≤ Fintype.card B
    · have hcard : 2 ≤ Fintype.card A * Fintype.card B :=
        le_trans (by decide : 2 ≤ 4 * 4) (Nat.mul_le_mul hA4 hB4)
      obtain ⟨O, _, hg63 | hg44⟩ :=
        (P.isValid_iff_exists_six_three_or_four_four hcard hfull heo).mp hval
      · obtain ⟨_, _, hml⟩ := four_le_egirth_and_three_le_halfGirth (.inl hg63)
        rw [O.hasGirthPair_def, O.ugirth_horizAB] at hg63
        have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
        have hle5 : P.undirHorizGraphA.egirth ≤ 5 :=
          (egirth_le_card_of_forall_two_le_degree
            (P.two_le_degree_undirHorizGraphA_of_four_le_card_right hfull heo hB4 hml)).trans
            (Nat.cast_le.mpr hA5)
        have h65 : ((6 : ℕ) : ℕ∞) ≤ (5 : ℕ) := (le_min_iff.mp hg63.1).1.trans hle5
        exact absurd (Nat.cast_le.mp h65) (by decide)
      · have h6 := (O.six_le_card_of_hasGirthPair_four_four hcard hfull heo hg44).1
        omega
    · interval_cases hBc : Fintype.card B
      · exact P.not_isFullPartition_and_isEvenOrOdd_of_card_right_eq_one (by omega) hBc ⟨hfull, heo⟩
      · exact P.not_isCounterexampleStructure_of_card_right_eq_two (by omega) hBc hP
      · exact P.not_isCounterexampleStructure_of_card_right_eq_three (by omega) hBc hP
  · interval_cases hAc : Fintype.card A
    · exact P.not_isCounterexampleStructure_of_card_left_eq_two hAc hB
    · exact P.not_isCounterexampleStructure_of_card_left_eq_three hAc hB

/-- No counterexample product structure exists when `1 ≤ Fintype.card A` and
`2 ≤ Fintype.card B ≤ 5`. -/
theorem not_isCounterexampleStructure_of_card_right_le_five (hA : 1 ≤ Fintype.card A)
    (hB2 : 2 ≤ Fintype.card B) (hB5 : Fintype.card B ≤ 5) (P : ProductSubstructure A B) :
    ¬ P.IsCounterexampleStructure :=
  mt P.isCounterexampleStructure_transpose_iff.mpr
    (not_isCounterexampleStructure_of_card_left_le_five hB2 hB5 hA P.transpose)

/-- No counterexample product structure exists when `Fintype.card A = 4` and
`1 ≤ Fintype.card B`. -/
theorem not_isCounterexampleStructure_of_card_left_eq_four (hA : Fintype.card A = 4)
    (hB : 1 ≤ Fintype.card B) (P : ProductSubstructure A B) :
    ¬ P.IsCounterexampleStructure :=
  P.not_isCounterexampleStructure_of_card_left_le_five (by omega) (by omega) hB

/-- No counterexample product structure exists when `1 ≤ Fintype.card A` and
`Fintype.card B = 4`. -/
theorem not_isCounterexampleStructure_of_card_right_eq_four (hA : 1 ≤ Fintype.card A)
    (hB : Fintype.card B = 4) (P : ProductSubstructure A B) :
    ¬ P.IsCounterexampleStructure :=
  P.not_isCounterexampleStructure_of_card_right_le_five hA (by omega) (by omega)

/-- No counterexample product structure exists when `Fintype.card A = 5` and
`1 ≤ Fintype.card B`. -/
theorem not_isCounterexampleStructure_of_card_left_eq_five (hA : Fintype.card A = 5)
    (hB : 1 ≤ Fintype.card B) (P : ProductSubstructure A B) :
    ¬ P.IsCounterexampleStructure :=
  P.not_isCounterexampleStructure_of_card_left_le_five (by omega) (by omega) hB

/-- No counterexample product structure exists when `1 ≤ Fintype.card A` and
`Fintype.card B = 5`. -/
theorem not_isCounterexampleStructure_of_card_right_eq_five (hA : 1 ≤ Fintype.card A)
    (hB : Fintype.card B = 5) (P : ProductSubstructure A B) :
    ¬ P.IsCounterexampleStructure :=
  P.not_isCounterexampleStructure_of_card_right_le_five hA (by omega) (by omega)

end MinDegreeAndSmallTypes
end ProductSubstructure

section MainNoCounterexampleTheorems

/-- No counterexamples of type `(2, n)` or `(n, 2)` exist for any positive integer `n`. -/
theorem not_hasCounterexampleOfType_two {n : ℕ} (hn : 1 ≤ n) :
    ¬ HasCounterexampleOfType 2 n ∧ ¬ HasCounterexampleOfType n 2 := by
  have h2 : ¬ HasCounterexampleOfType 2 n := fun h ↦ by
    obtain ⟨P, hP⟩ := hasCounterexampleOfType_iff.mp h
    exact P.not_isCounterexampleStructure_of_card_left_eq_two (Fintype.card_fin 2)
      (by simpa using hn) hP
  exact ⟨h2, mt (hasCounterexampleOfType_comm n 2).mp h2⟩

/-- No counterexamples of type `(3, n)` or `(n, 3)` exist for any positive integer `n`. -/
theorem not_hasCounterexampleOfType_three {n : ℕ} (hn : 1 ≤ n) :
    ¬ HasCounterexampleOfType 3 n ∧ ¬ HasCounterexampleOfType n 3 := by
  have h3 : ¬ HasCounterexampleOfType 3 n := fun h ↦ by
    obtain ⟨P, hP⟩ := hasCounterexampleOfType_iff.mp h
    exact P.not_isCounterexampleStructure_of_card_left_eq_three (Fintype.card_fin 3)
      (by simpa using hn) hP
  exact ⟨h3, mt (hasCounterexampleOfType_comm n 3).mp h3⟩

/-- No counterexamples of type `(4, n)` or `(n, 4)` exist for any positive integer `n`. -/
theorem not_hasCounterexampleOfType_four {n : ℕ} (hn : 1 ≤ n) :
    ¬ HasCounterexampleOfType 4 n ∧ ¬ HasCounterexampleOfType n 4 := by
  have h4 : ¬ HasCounterexampleOfType 4 n := fun h ↦ by
    obtain ⟨P, hP⟩ := hasCounterexampleOfType_iff.mp h
    exact P.not_isCounterexampleStructure_of_card_left_eq_four (Fintype.card_fin 4)
      (by simpa using hn) hP
  exact ⟨h4, mt (hasCounterexampleOfType_comm n 4).mp h4⟩

/-- No counterexamples of type `(5, n)` or `(n, 5)` exist for any positive integer `n`. -/
theorem not_hasCounterexampleOfType_five {n : ℕ} (hn : 1 ≤ n) :
    ¬ HasCounterexampleOfType 5 n ∧ ¬ HasCounterexampleOfType n 5 := by
  have h5 : ¬ HasCounterexampleOfType 5 n := fun h ↦ by
    obtain ⟨P, hP⟩ := hasCounterexampleOfType_iff.mp h
    exact P.not_isCounterexampleStructure_of_card_left_eq_five (Fintype.card_fin 5)
      (by simpa using hn) hP
  exact ⟨h5, mt (hasCounterexampleOfType_comm n 5).mp h5⟩

/-- No counterexamples of type `(m, n)` or `(n, m)` exist when `2 ≤ m ≤ 5` and `1 ≤ n`. -/
theorem not_hasCounterexampleOfType_of_two_le_le_five {m n : ℕ} (hm2 : 2 ≤ m) (hm5 : m ≤ 5)
    (hn : 1 ≤ n) :
    ¬ HasCounterexampleOfType m n ∧ ¬ HasCounterexampleOfType n m := by
  have hm : ¬ HasCounterexampleOfType m n := fun h ↦ by
    obtain ⟨P, hP⟩ := hasCounterexampleOfType_iff.mp h
    exact P.not_isCounterexampleStructure_of_card_left_le_five (by simpa using hm2)
      (by simpa using hm5) (by simpa using hn) hP
  exact ⟨hm, mt (hasCounterexampleOfType_comm n m).mp hm⟩

/-- Nonexistence of small counterexamples: for all `m ≤ 5` and `n : ℕ` satisfying the
non-degeneracy bound `2 ≤ m * n`, there are no counterexamples of type `(m, n)` or `(n, m)`. -/
theorem not_hasCounterexampleOfType_of_le_five {m n : ℕ} (hm : m ≤ 5) (hmn : 2 ≤ m * n) :
    ¬ HasCounterexampleOfType m n ∧ ¬ HasCounterexampleOfType n m := by
  have hm1 : 1 ≤ m := by
    by_contra h0; have : m = 0 := by omega
    subst this; simp at hmn
  have hn1 : 1 ≤ n := by
    by_contra h0; have : n = 0 := by omega
    subst this; simp at hmn
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · rw [one_mul] at hmn
    exact ⟨not_hasCounterexampleOfType_one_left hmn, not_hasCounterexampleOfType_one_right hmn⟩
  · exact not_hasCounterexampleOfType_of_two_le_le_five hm2 hm hn1

end MainNoCounterexampleTheorems
end Papers.arxiv_2501_07646
