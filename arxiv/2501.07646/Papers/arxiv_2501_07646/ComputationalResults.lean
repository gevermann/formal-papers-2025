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

public import Papers.arxiv_2501_07646.NoCounterexamples

import Papers.arxiv_2501_07646.GroupRingBridge
import Papers.arxiv_2501_07646.MiddleLinkBound
import Papers.arxiv_2501_07646.Table1Witnesses

/-!
# Impossibility of Girth Pair `(4, 4)` and Computational Results (`m ≤ 13`)

Universal impossibility of `(4, 4)` for fold-free orientable full even-or-odd product structures
with `2 ≤ |A| * |B|`, reduction of `IsValid` to `HasGirthPair 6 3` and Table 2 (`table:4-4`),
degree-`2` bounds on `|B|` under `(3 : ℝ≥0∞) ≤ halfGirth O.middleLink`, extremal bounds for
girth-`≥ 6` finite graphs with minimum degree `≥ 2` (`6 ≤ |V| ≤ 13`), nonexistence of type
`(m, n)` / `(n, m)` counterexamples for `m ≤ 13, 2 ≤ m * n`
(subsuming Theorem 3, `thm:computer_assisted`), and explicit witnesses for all 17 green `(3, 3)`
pairs in Table 1 (`table:3-3`), following Sections 1 and 5 of Garg–Mineyev (`arXiv:2501.07646v2`).

## Main declarations

- `(4, 4)` impossibility & Table 2:
  `ProductSubstructure.two_le_degree_undirHorizGraphB_of_four_le_card_left`,
  `ProductSubstructure.Orientation.hasNoFold_transpose_iff`,
  `ProductSubstructure.card_right_lt_card_left_of_hasGirthPair_four_four`,
  `ProductSubstructure.card_left_lt_card_right_of_hasGirthPair_four_four`,
  `ProductSubstructure.Orientation.not_hasGirthPair_four_four`,
  `ProductSubstructure.Orientation.not_hasMultiGirthPair_four_four`,
  `ProductSubstructure.Orientation.hasTripleGirth_iff_six_three`,
  `ProductSubstructure.Orientation.hasMultiTripleGirth_iff_six_three`,
  `ProductSubstructure.isValid_iff_exists_hasGirthPair_six_three`,
  `table44_not_exists_of_satisfiesT2`.
- Degree-`2` & girth-`6` bounds:
  `ProductSubstructure.card_right_le_of_degree_eq_two_of_three_le_halfGirth`,
  `three_mul_degree_add_le_two_mul_card`,
  `two_le_card_degree_eq_two_of_six_le_egirth_of_card_le_thirteen`.
- Theorem 3 (`thm:computer_assisted`) & Table 1 witnesses:
  `ProductSubstructure.not_isCounterexampleStructure_of_card_left_le_thirteen`,
  `ProductSubstructure.not_isCounterexampleStructure_of_card_right_le_thirteen`,
  `not_hasCounterexampleOfType_of_six_or_seven`,
  `not_hasCounterexampleOfType_of_eight_le_le_thirteen`,
  `not_hasCounterexampleOfType_of_le_thirteen`, `not_hasCounterexampleOfType_computer_assisted`,
  `table33_witness_4x4`, `table1GreenPairs`, `table33_witness_all`.

## Source correspondence & discrepancies

- `main.tex` (`arXiv:2501.07646v2`): Section 1
  (Theorem 3, `thm:computer_assisted`, lines 170--177) and Section 5 (lines 1763--1856,
  `table_4.tex`).
- See `CounterexampleType.lean` for the `(1, 1)` singleton boundary case excluded by `2 ≤ m * n`.
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646

section GirthSixGraphs
open SimpleGraph

private lemma not_triangle_of_four_le_egirth {V : Type*} {G : SimpleGraph V}
    (hg : (4 : ℕ∞) ≤ G.egirth) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : False :=
  have hw : (Walk.cons hxy (.cons hyz (.cons hzx .nil)) : G.Walk x x).IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp [Walk.isPath_def, hxy.ne.symm, hyz.ne, hzx.ne], by simp⟩
  absurd (Nat.cast_le.mp (hg.trans hw.egirth_le_length : ((4 : ℕ) : ℕ∞) ≤ (3 : ℕ))) (by decide)

private lemma not_four_cycle_of_five_le_egirth {V : Type*} {G : SimpleGraph V}
    (hg : (5 : ℕ∞) ≤ G.egirth) {v₀ v₁ v₂ v₃ : V}
    (h₀₁ : G.Adj v₀ v₁) (h₁₂ : G.Adj v₁ v₂) (h₂₃ : G.Adj v₂ v₃) (h₃₀ : G.Adj v₃ v₀)
    (h₀₂ : v₀ ≠ v₂) (h₁₃ : v₁ ≠ v₃) : False :=
  have hw : (Walk.cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₀ .nil))) : G.Walk v₀ v₀).IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp [Walk.isPath_def, h₀₁.ne.symm, h₁₂.ne, h₂₃.ne, h₃₀.ne, h₀₂.symm, h₁₃], by simp⟩
  absurd (Nat.cast_le.mp (hg.trans hw.egirth_le_length : ((5 : ℕ) : ℕ∞) ≤ (4 : ℕ))) (by decide)

private lemma not_five_cycle_of_six_le_egirth {V : Type*} {G : SimpleGraph V}
    (hg : (6 : ℕ∞) ≤ G.egirth) {v₀ v₁ v₂ v₃ v₄ : V} (h₀₁ : G.Adj v₀ v₁) (h₁₂ : G.Adj v₁ v₂)
    (h₂₃ : G.Adj v₂ v₃) (h₃₄ : G.Adj v₃ v₄) (h₄₀ : G.Adj v₄ v₀) (h₀₂ : v₀ ≠ v₂) (h₀₃ : v₀ ≠ v₃)
    (h₁₃ : v₁ ≠ v₃) (h₁₄ : v₁ ≠ v₄) (h₂₄ : v₂ ≠ v₄) : False :=
  have hw :
      (Walk.cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₀ .nil)))) :
        G.Walk v₀ v₀).IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp [Walk.isPath_def, h₀₁.ne.symm, h₁₂.ne, h₂₃.ne, h₃₄.ne, h₄₀.ne,
        h₀₂.symm, h₀₃.symm, h₁₃, h₁₄, h₂₄], by simp⟩
  absurd (Nat.cast_le.mp (hg.trans hw.egirth_le_length : ((6 : ℕ) : ℕ∞) ≤ (5 : ℕ))) (by decide)

private lemma two_mul_add_le_card_of_degree_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hg : (6 : ℕ∞) ≤ G.egirth)
    (hmin : ∀ v : V, 2 ≤ G.degree v) {a₀ a₁ a₂ : V} (ha₁₂ : a₁ ≠ a₂)
    (h₁ : G.Adj a₀ a₁) (h₂ : G.Adj a₀ a₂) :
    2 * G.degree a₁ + G.degree a₂ ≤ Fintype.card V := by
  classical
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg5 : (5 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hnot12 : ¬ G.Adj a₁ a₂ := fun hadj ↦ not_triangle_of_four_le_egirth hg4 h₁ hadj h₂.symm
  let S₁ : Finset V := (G.neighborFinset a₁).erase a₀
  let S₂ : Finset V := (G.neighborFinset a₂).erase a₀
  let T : Finset V := {a₀, a₁, a₂}
  have hS_card (a : V) (h : G.Adj a₀ a) :
      ((G.neighborFinset a).erase a₀).card = G.degree a - 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a a₀).mpr h.symm),
      G.card_neighborFinset_eq_degree]
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    rcases Finset.mem_erase.mp hv₁ with ⟨hva₀, hvN₁⟩; rw [G.mem_neighborFinset] at hvN₁
    exact not_four_cycle_of_five_le_egirth hg5 h₁ hvN₁
      ((G.mem_neighborFinset a₂ v).mp (Finset.mem_erase.mp hv₂).2).symm h₂.symm hva₀.symm ha₁₂
  let B₂ : Finset V := T ∪ (S₁ ∪ S₂)
  have hB₂_card : B₂.card = 1 + G.degree a₁ + G.degree a₂ := by
    have hdisjT1 : Disjoint T S₁ := Finset.disjoint_left.mpr fun v hv hv₁ ↦ by
      rcases Finset.mem_erase.mp hv₁ with ⟨hva₀, hvN⟩; rw [G.mem_neighborFinset] at hvN
      rcases (by simpa [T] using hv : v = a₀ ∨ v = a₁ ∨ v = a₂) with rfl | rfl | rfl
      exacts [hva₀ rfl, hvN.ne rfl, hnot12 hvN]
    have hdisjT2 : Disjoint T S₂ := Finset.disjoint_left.mpr fun v hv hv₂ ↦ by
      rcases Finset.mem_erase.mp hv₂ with ⟨hva₀, hvN⟩; rw [G.mem_neighborFinset] at hvN
      rcases (by simpa [T] using hv : v = a₀ ∨ v = a₁ ∨ v = a₂) with rfl | rfl | rfl
      exacts [hva₀ rfl, hnot12 hvN.symm, hvN.ne rfl]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisjT1, hdisjT2⟩),
      Finset.card_union_of_disjoint hdisj12,
      (by simp [T, h₁.ne, h₂.ne, ha₁₂] : T.card = 3), hS_card a₁ h₁, hS_card a₂ h₂]
    have hd₁ := hmin a₁; have hd₂ := hmin a₂; omega
  have hstep (v : V) (_ : v ∈ S₁) : ∃ u : V, G.Adj v u ∧ u ≠ a₁ := by
    have h2 : 2 ≤ (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree]; exact hmin v
    rcases Finset.one_lt_card_iff.mp h2 with ⟨u₁, u₂, hu₁, hu₂, hu₁₂⟩
    rw [G.mem_neighborFinset] at hu₁ hu₂
    rcases eq_or_ne u₁ a₁ with rfl | hne₁
    exacts [⟨u₂, hu₂, fun h ↦ hu₁₂ h.symm⟩, ⟨u₁, hu₁, hne₁⟩]
  let f : V → V := fun v ↦ if hv : v ∈ S₁ then (hstep v hv).choose else v
  have hf_spec {v : V} (hv : v ∈ S₁) : G.Adj v (f v) ∧ f v ≠ a₁ := by
    simp only [f, hv, ↓reduceDIte]; exact (hstep v hv).choose_spec
  have hf_notMem {v : V} (hv : v ∈ S₁) : f v ∉ B₂ := fun hmem ↦ by
    obtain ⟨hv_adj, hva₁⟩ := hf_spec hv
    rcases Finset.mem_erase.mp hv with ⟨hva₀, hvN₁⟩; rw [G.mem_neighborFinset] at hvN₁
    simp only [B₂, T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with (h | h | h) | hmem₁ | hmem₂
    · exact not_triangle_of_four_le_egirth hg4 h₁ hvN₁ (h ▸ hv_adj)
    · exact hva₁ h
    · exact not_four_cycle_of_five_le_egirth hg5 h₁ hvN₁ (h ▸ hv_adj) h₂.symm hva₀.symm ha₁₂
    · exact not_triangle_of_four_le_egirth hg4 hvN₁ hv_adj
        ((G.mem_neighborFinset a₁ _).mp (Finset.mem_erase.mp hmem₁).2).symm
    · rcases Finset.mem_erase.mp hmem₂ with ⟨hfa₀, hfu⟩; rw [G.mem_neighborFinset] at hfu
      exact not_five_cycle_of_six_le_egirth hg h₁ hvN₁ hv_adj hfu.symm h₂.symm
        hva₀.symm hfa₀.symm hva₁.symm ha₁₂ (fun h ↦ hnot12 (h ▸ hvN₁))
  have hf_inj : Set.InjOn f (S₁ : Set V) := fun v₁ hv₁ v₂ hv₂ hfeq ↦ by_contra fun hvne ↦
    not_four_cycle_of_five_le_egirth hg5
      ((G.mem_neighborFinset a₁ _).mp (Finset.mem_erase.mp hv₁).2) (hf_spec hv₁).1
      (hfeq ▸ (hf_spec hv₂).1).symm
      ((G.mem_neighborFinset a₁ _).mp (Finset.mem_erase.mp hv₂).2).symm
      (hf_spec hv₁).2.symm hvne
  have hleV : (B₂ ∪ S₁.image f).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint (Finset.disjoint_right.mpr fun _ hu ↦
      let ⟨_, hv, he⟩ := Finset.mem_image.mp hu; he ▸ hf_notMem hv),
    Finset.card_image_of_injOn hf_inj, hB₂_card, hS_card a₁ h₁] at hleV
  have hd₁ := hmin a₁; omega

/-- For a finite simple graph `G` with `6 ≤ G.egirth` and minimum degree at least `2`, any vertex
`a₀` adjacent to distinct neighbors `a₁, a₂` satisfies
`3 * (G.degree a₁ + G.degree a₂) ≤ 2 * Fintype.card V`. -/
theorem three_mul_degree_add_le_two_mul_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hg : (6 : ℕ∞) ≤ G.egirth)
    (hmin : ∀ v : V, 2 ≤ G.degree v) {a₀ a₁ a₂ : V} (ha₁₂ : a₁ ≠ a₂)
    (h₁ : G.Adj a₀ a₁) (h₂ : G.Adj a₀ a₂) :
    3 * (G.degree a₁ + G.degree a₂) ≤ 2 * Fintype.card V := by
  have hA := two_mul_add_le_card_of_degree_eq_two hg hmin ha₁₂ h₁ h₂
  have hB := two_mul_add_le_card_of_degree_eq_two hg hmin ha₁₂.symm h₂ h₁
  omega

/-- Every finite simple graph `G` on `6 ≤ |V| ≤ 13` vertices with `6 ≤ G.egirth` and minimum
degree at least `2` possesses at least two vertices of degree `2`. -/
theorem two_le_card_degree_eq_two_of_six_le_egirth_of_card_le_thirteen {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hV6 : 6 ≤ Fintype.card V)
    (hV13 : Fintype.card V ≤ 13) (hg : (6 : ℕ∞) ≤ G.egirth)
    (hmin : ∀ v : V, 2 ≤ G.degree v) :
    2 ≤ (Finset.univ.filter fun v ↦ G.degree v = 2).card := by
  by_contra hlt
  classical
  let D₂ : Finset V := Finset.univ.filter fun v ↦ G.degree v = 2
  have hD₂_le : D₂.card ≤ 1 := by change (Finset.univ.filter _).card ≤ 1; omega
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg5 : (5 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnotD₂ {v : V} (hv : v ∉ D₂) : 3 ≤ G.degree v := by
    have : G.degree v ≠ 2 := fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    have := hmin v; omega
  obtain ⟨z, hz⟩ : ∃ z : V, ∀ v : V, v ≠ z → 3 ≤ G.degree v := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hD₂_le with h0 | h1
    · exact ⟨Classical.arbitrary V, fun v _ ↦
        hnotD₂ (Finset.card_eq_zero.mp h0 ▸ Finset.notMem_empty v)⟩
    · obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp h1
      exact ⟨z, fun v hvz ↦ hnotD₂ (hz_eq ▸ Finset.mem_singleton.not.mpr hvz)⟩
  obtain ⟨vz, hvz_mem⟩ := Finset.card_pos.mp
    (by have := hmin z; rw [G.card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset z).card)
  have hvz_adj : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvz_mem
  have hvz_deg : 3 ≤ G.degree vz := hz vz hvz_adj.ne.symm
  obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset vz z).mpr hvz_adj.symm),
      G.card_neighborFinset_eq_degree]; omega)
  rcases Finset.mem_erase.mp hu_mem with ⟨huz, hu_N⟩; rw [G.mem_neighborFinset] at hu_N
  let N₁ : Finset V := G.neighborFinset u
  have hz_not_N₁ : z ∉ N₁ := fun hm ↦
    not_triangle_of_four_le_egirth hg4 hvz_adj hu_N ((G.mem_neighborFinset u z).mp hm)
  have hu_deg : 3 ≤ N₁.card := by rw [G.card_neighborFinset_eq_degree]; exact hz u huz
  let S : V → Finset V := fun v ↦ (G.neighborFinset v).erase u
  have hS_card (v : V) (hv : v ∈ N₁) : 2 ≤ (S v).card := by
    have hdv : 3 ≤ G.degree v := hz v fun h ↦ hz_not_N₁ (h ▸ hv)
    rw [Finset.card_erase_of_mem
      ((G.mem_neighborFinset v u).mpr ((G.mem_neighborFinset u v).mp hv).symm),
      G.card_neighborFinset_eq_degree]; omega
  have hdisj_S : (N₁ : Set V).PairwiseDisjoint S := fun v₁ hv₁ v₂ hv₂ hvne ↦
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      rcases Finset.mem_erase.mp hw₁ with ⟨hwu, hwN₁⟩
      exact not_four_cycle_of_five_le_egirth hg5 ((G.mem_neighborFinset u v₁).mp hv₁)
        ((G.mem_neighborFinset v₁ w).mp hwN₁)
        ((G.mem_neighborFinset v₂ w).mp (Finset.mem_erase.mp hw₂).2).symm
        ((G.mem_neighborFinset u v₂).mp hv₂).symm hwu.symm hvne
  let Ball₂ : Finset V := insert u (N₁ ∪ N₁.biUnion S)
  have hdisj_N₁_shell : Disjoint N₁ (N₁.biUnion S) := Finset.disjoint_left.mpr fun w hwN₁ hwsh ↦ by
    rcases Finset.mem_biUnion.mp hwsh with ⟨v, hvN₁, hwSv⟩
    exact not_triangle_of_four_le_egirth hg4 ((G.mem_neighborFinset u v).mp hvN₁)
      ((G.mem_neighborFinset v w).mp (Finset.mem_erase.mp hwSv).2)
      ((G.mem_neighborFinset u w).mp hwN₁).symm
  have hBall₂_card : 10 ≤ Ball₂.card := by
    have hu_not : u ∉ N₁ ∪ N₁.biUnion S := fun h ↦ by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact ((G.mem_neighborFinset u u).mp h1).ne rfl
      · rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hw⟩; exact (Finset.mem_erase.mp hw).1 rfl
    have hsum : 6 ≤ ∑ v ∈ N₁, (S v).card := by
      have hconst := Finset.sum_le_sum hS_card; rw [Finset.sum_const, smul_eq_mul] at hconst; omega
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hdisj_N₁_shell,
      Finset.card_biUnion hdisj_S]; omega
  obtain ⟨v₀, hv₀_N₁, hz_not_Sv₀⟩ : ∃ v₀ ∈ N₁, z ∉ S v₀ := by_contra fun hnone ↦ by
    push Not at hnone
    obtain ⟨v₁, v₂, hv₁, hv₂, hv₁₂⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < N₁.card)
    exact Finset.disjoint_left.mp (hdisj_S hv₁ hv₂ hv₁₂) (hnone v₁ hv₁) (hnone v₂ hv₂)
  obtain ⟨w₁, w₂, hw₁, hw₂, hw₁₂⟩ := Finset.one_lt_card_iff.mp
    (by have := hS_card v₀ hv₀_N₁; omega : 1 < (S v₀).card)
  have huv₀ : G.Adj u v₀ := (G.mem_neighborFinset u v₀).mp hv₀_N₁
  have hv₀w₁ : G.Adj v₀ w₁ := (G.mem_neighborFinset v₀ w₁).mp (Finset.mem_erase.mp hw₁).2
  have hv₀w₂ : G.Adj v₀ w₂ := (G.mem_neighborFinset v₀ w₂).mp (Finset.mem_erase.mp hw₂).2
  let Y₁ : Finset V := (G.neighborFinset w₁).erase v₀
  let Y₂ : Finset V := (G.neighborFinset w₂).erase v₀
  have hY_card {w : V} (hwS : w ∈ S v₀) (hv₀w : G.Adj v₀ w) :
      2 ≤ ((G.neighborFinset w).erase v₀).card := by
    have hw_deg : 3 ≤ G.degree w := hz w fun h ↦ hz_not_Sv₀ (h ▸ hwS)
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w v₀).mpr hv₀w.symm),
      G.card_neighborFinset_eq_degree]; omega
  have hY_not {w : V} (hwS : w ∈ S v₀) (hv₀w : G.Adj v₀ w)
      (y : V) (hy : y ∈ (G.neighborFinset w).erase v₀) (hyB : y ∈ Ball₂) : False := by
    rcases Finset.mem_erase.mp hwS with ⟨hwu, _⟩
    rcases Finset.mem_erase.mp hy with ⟨hyv₀, hyNw⟩; rw [G.mem_neighborFinset] at hyNw
    simp only [Ball₂, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion] at hyB
    rcases hyB with rfl | hyN₁ | ⟨v', hv'N₁, hySv'⟩
    · exact not_triangle_of_four_le_egirth hg4 huv₀ hv₀w hyNw
    · exact not_four_cycle_of_five_le_egirth hg5 huv₀ hv₀w hyNw
        ((G.mem_neighborFinset u y).mp hyN₁).symm hwu.symm hyv₀.symm
    · rcases Finset.mem_erase.mp hySv' with ⟨hyu, hyNv'⟩; rw [G.mem_neighborFinset] at hyNv'
      rcases eq_or_ne v' v₀ with rfl | hv'₀
      · exact not_triangle_of_four_le_egirth hg4 hv₀w hyNw hyNv'.symm
      · have hwN₁ : w ∉ N₁ := fun h ↦ Finset.disjoint_left.mp hdisj_N₁_shell h
          (Finset.mem_biUnion.mpr ⟨v₀, hv₀_N₁, hwS⟩)
        exact not_five_cycle_of_six_le_egirth hg huv₀ hv₀w hyNw hyNv'.symm
          ((G.mem_neighborFinset u v').mp hv'N₁).symm hwu.symm hyu.symm hyv₀.symm hv'₀.symm
          fun h ↦ hwN₁ (h ▸ hv'N₁)
  have hY₁₂_disj : Disjoint Y₁ Y₂ := Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
    rcases Finset.mem_erase.mp hy₁ with ⟨hyv₀, hyN₁⟩
    exact not_four_cycle_of_five_le_egirth hg5 hv₀w₁ ((G.mem_neighborFinset w₁ y).mp hyN₁)
      ((G.mem_neighborFinset w₂ y).mp (Finset.mem_erase.mp hy₂).2).symm hv₀w₂.symm hyv₀.symm hw₁₂
  have hleV : (Ball₂ ∪ (Y₁ ∪ Y₂)).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_right.mpr (hY_not hw₁ hv₀w₁),
       Finset.disjoint_right.mpr (hY_not hw₂ hv₀w₂)⟩),
    Finset.card_union_of_disjoint hY₁₂_disj] at hleV
  have hY₁_card := hY_card hw₁ hv₀w₁; have hY₂_card := hY_card hw₂ hv₀w₂
  change 2 ≤ Y₁.card at hY₁_card; change 2 ≤ Y₂.card at hY₂_card; omega

end GirthSixGraphs

namespace ProductSubstructure
section FourFourImpossibility
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Dual minimum-degree bound on `P.undirHorizGraphB`: for any full even-or-odd product structure
with `4 ≤ Fintype.card A` and `(3 : ℝ≥0∞) ≤ halfGirth O.middleLink`, every vertex `b : B` has
degree at least `2` in `P.undirHorizGraphB`. -/
theorem two_le_degree_undirHorizGraphB_of_four_le_card_left (P : ProductSubstructure A B)
    [DecidableRel P.undirHorizGraphB.Adj] (hfull : P.IsFullPartition) (heo : P.IsEvenOrOdd)
    (hA : 4 ≤ Fintype.card A) {O : P.Orientation} (hg : (3 : ℝ≥0∞) ≤ halfGirth O.middleLink)
    (b : B) :
    2 ≤ P.undirHorizGraphB.degree b := by
  have hg' : (3 : ℝ≥0∞) ≤ halfGirth O.transpose.middleLink :=
    ((O.hasGirthPair_transpose_iff 0 3).mpr ⟨bot_le, hg⟩).2
  classical
  rw [← P.undirHorizGraphB.ncard_neighborSet b, ← P.undirHorizGraphA_transpose,
    P.transpose.undirHorizGraphA.ncard_neighborSet b]
  exact P.transpose.two_le_degree_undirHorizGraphA_of_four_le_card_right
    (P.isFullPartition_transpose_iff.mpr hfull) (P.isEvenOrOdd_transpose_iff.mpr heo) hA hg' b

private def horizEdgeTransposeEquiv (P : ProductSubstructure A B) :
    P.HorizEdge ≃ P.transpose.HorizEdge where
  toFun
    | .inl ⟨e, he⟩ => .inr ⟨e, by rwa [undirHorizGraphB_transpose]⟩
    | .inr ⟨e, he⟩ => .inl ⟨e, by rwa [undirHorizGraphA_transpose]⟩
  invFun
    | .inl ⟨e, he⟩ => .inr ⟨e, by rwa [undirHorizGraphA_transpose] at he⟩
    | .inr ⟨e, he⟩ => .inl ⟨e, by rwa [undirHorizGraphB_transpose] at he⟩
  left_inv := by rintro (⟨e, he⟩ | ⟨e, he⟩) <;> rfl
  right_inv := by rintro (⟨e, he⟩ | ⟨e, he⟩) <;> rfl

private lemma cellLinked_horizEdgeTranspose {P : ProductSubstructure A B}
    {e₁ e₂ : P.HorizEdge} (h : P.CellLinked e₁ e₂) :
    P.transpose.CellLinked (horizEdgeTransposeEquiv P e₁) (horizEdgeTransposeEquiv P e₂) := by
  have hstep {a a' : A} {b b' : B} {C : Finset (A × B)} (hC : C ∈ P.cells) (hc : C.card = 2)
      (h1 : (a, b) ∈ C) (h2 : (a', b') ∈ C) (hne : (a, b) ≠ (a', b')) :
      P.transpose.CellLinked
        (horizEdgeTransposeEquiv P (.inl ⟨s(a, a'), ⟨b, b', C, hC, hc, h1, h2, hne⟩⟩))
        (horizEdgeTransposeEquiv P (.inr ⟨s(b, b'), ⟨a, a', C, hC, hc, h1, h2, hne⟩⟩)) :=
    .inr ⟨b, b', a, a', C.map (Equiv.prodComm A B).toEmbedding,
      by rw [mem_cells_transpose_iff]; convert hC using 1; ext ⟨x, y⟩; simp,
      by simpa using hc, Finset.mem_map.mpr ⟨(a, b), h1, rfl⟩,
      Finset.mem_map.mpr ⟨(a', b'), h2, rfl⟩,
      fun h ↦ hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)), rfl, rfl⟩
  rw [cellLinked_def] at h
  rcases h with ⟨_, _, _, _, _, hC, hc, h1, h2, hne, rfl, rfl⟩ |
      ⟨_, _, _, _, _, hC, hc, h1, h2, hne, rfl, rfl⟩
  exacts [hstep hC hc h1 h2 hne, (hstep hC hc h1 h2 hne).symm]

private lemma cellLinked_horizEdgeTranspose_symm {P : ProductSubstructure A B}
    {e₁ e₂ : P.transpose.HorizEdge} (h : P.transpose.CellLinked e₁ e₂) :
    P.CellLinked ((horizEdgeTransposeEquiv P).symm e₁) ((horizEdgeTransposeEquiv P).symm e₂) := by
  have hstep {b b' : B} {a a' : A} {C : Finset (B × A)} (hC : C ∈ P.transpose.cells)
      (hc : C.card = 2) (h1 : (b, a) ∈ C) (h2 : (b', a') ∈ C) (hne : (b, a) ≠ (b', a')) :
      P.CellLinked
        ((horizEdgeTransposeEquiv P).symm (.inl ⟨s(b, b'), ⟨a, a', C, hC, hc, h1, h2, hne⟩⟩))
        ((horizEdgeTransposeEquiv P).symm (.inr ⟨s(a, a'), ⟨b, b', C, hC, hc, h1, h2, hne⟩⟩)) :=
    .inr ⟨a, a', b, b', C.map (Equiv.prodComm B A).toEmbedding, mem_cells_transpose_iff.mp hC,
      by simpa using hc, Finset.mem_map.mpr ⟨(b, a), h1, rfl⟩,
      Finset.mem_map.mpr ⟨(b', a'), h2, rfl⟩,
      fun h ↦ hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)), rfl, rfl⟩
  rw [cellLinked_def] at h
  rcases h with ⟨_, _, _, _, _, hC, hc, h1, h2, hne, rfl, rfl⟩ |
      ⟨_, _, _, _, _, hC, hc, h1, h2, hne, rfl, rfl⟩
  exacts [hstep hC hc h1 h2 hne, (hstep hC hc h1 h2 hne).symm]

private lemma colorMap_lift_of_cellLinked {X₁ Y₁ X₂ Y₂ : Type*} [Fintype X₁] [Fintype Y₁]
    [Fintype X₂] [Fintype Y₂] {P₁ : ProductSubstructure X₁ Y₁} {P₂ : ProductSubstructure X₂ Y₂}
    (f : P₁.HorizEdge → P₂.HorizEdge)
    (hf : ∀ {e₁ e₂}, P₁.CellLinked e₁ e₂ → P₂.CellLinked (f e₁) (f e₂))
    {e₁ e₂ : P₁.HorizEdge} (h : Relation.EqvGen P₁.CellLinked e₁ e₂) :
    P₂.colorMap (f e₁) = P₂.colorMap (f e₂) := by
  induction h with
  | rel _ _ hxy => rw [colorMap_def]; exact Quotient.sound (.rel _ _ (hf hxy))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def colorTransposeEquiv (P : ProductSubstructure A B) : P.Color ≃ P.transpose.Color where
  toFun := Quotient.lift (fun e ↦ P.transpose.colorMap (horizEdgeTransposeEquiv P e))
    fun _ _ h ↦ colorMap_lift_of_cellLinked _ cellLinked_horizEdgeTranspose h
  invFun := Quotient.lift (fun e ↦ P.colorMap ((horizEdgeTransposeEquiv P).symm e))
    fun _ _ h ↦ colorMap_lift_of_cellLinked _ cellLinked_horizEdgeTranspose_symm h
  left_inv c := by induction c using Quotient.ind with
    | _ e => exact congrArg P.colorMap (Equiv.symm_apply_apply _ e)
  right_inv c := by induction c using Quotient.ind with
    | _ e => exact congrArg P.transpose.colorMap (Equiv.apply_symm_apply _ e)

private lemma hasIncidentArcTag_transpose_iff {P : ProductSubstructure A B} (O : P.Orientation)
    (v w : A ⊕ B) (c : P.Color) (d : MiddleDir) :
    O.transpose.HasIncidentArcTag v.swap w.swap (colorTransposeEquiv P c, d) ↔
      O.HasIncidentArcTag v w (c, d) := by
  have hiff {p₁ p₂ q : Prop} {c₁' : p₁ → P.transpose.Color} {c₂ : p₂ → P.Color} (hp : p₁ ↔ p₂)
      (hc : ∀ h₁ h₂, c₁' h₁ = colorTransposeEquiv P (c₂ h₂)) :
      (∃ h₁ : p₁, q ∧ c₁' h₁ = colorTransposeEquiv P c) ↔ (∃ h₂ : p₂, q ∧ c₂ h₂ = c) :=
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨hp.mp h1, h2, (colorTransposeEquiv P).injective
        ((hc h1 (hp.mp h1)).symm.trans h3)⟩,
     fun ⟨h1, h2, h3⟩ ↦ ⟨hp.mpr h1, h2, (hc (hp.mpr h1) h1).trans (congrArg _ h3)⟩⟩
  rcases v with a | b <;> rcases w with a' | b' <;> cases d <;>
    simp only [Sum.swap_inl, Sum.swap_inr, Orientation.hasIncidentArcTag_inl_inl_inDir,
      Orientation.hasIncidentArcTag_inl_inl_outDir, Orientation.hasIncidentArcTag_inr_inr_inDir,
      Orientation.hasIncidentArcTag_inr_inr_outDir, Orientation.not_hasIncidentArcTag_inl_inr,
      Orientation.not_hasIncidentArcTag_inr_inl, Orientation.transpose_horizA,
      Orientation.transpose_horizB]
  all_goals exact hiff (by simp) fun _ _ ↦ rfl

/-- Transpose invariance of the no-fold condition `O.HasNoFold`. -/
@[grind =] theorem Orientation.hasNoFold_transpose_iff {P : ProductSubstructure A B}
    (O : P.Orientation) :
    O.transpose.HasNoFold ↔ O.HasNoFold := by
  rw [O.transpose.hasNoFold_iff_arcTag_inj, O.hasNoFold_iff_arcTag_inj]
  refine ⟨fun ht v w₁ w₂ ⟨c, d⟩ h₁ h₂ ↦ (Equiv.sumComm A B).injective
      (ht ((hasIncidentArcTag_transpose_iff O v w₁ c d).mpr h₁)
        ((hasIncidentArcTag_transpose_iff O v w₂ c d).mpr h₂)),
    fun ho v w₁ w₂ ⟨c, d⟩ h₁ h₂ ↦ by
      obtain ⟨c', rfl⟩ := (colorTransposeEquiv P).surjective c
      have hsw : w₁.swap = w₂.swap := ho
        ((hasIncidentArcTag_transpose_iff O v.swap w₁.swap c' d).mp
          (by rw [Sum.swap_swap, Sum.swap_swap]; exact h₁))
        ((hasIncidentArcTag_transpose_iff O v.swap w₂.swap c' d).mp
          (by rw [Sum.swap_swap, Sum.swap_swap]; exact h₂))
      exact (Sum.swap_swap w₁).symm.trans ((congrArg Sum.swap hsw).trans (Sum.swap_swap w₂))⟩

private lemma exists_other_mem_twoCell {α : Type*} {C : Finset α} (hc : C.card = 2)
    {x : α} (hx : x ∈ C) : ∃ y ∈ C, x ≠ y := by
  classical
  obtain ⟨e₁, e₂, he_ne, rfl⟩ := Finset.card_eq_two.mp hc
  rcases eq_or_ne x e₁ with rfl | hne
  exacts [⟨e₂, by simp, he_ne⟩, ⟨e₁, by simp, hne⟩]

private lemma exists_unique_exc_twoCell {P : ProductSubstructure A B} [Nonempty (A × B)]
    (hfull : P.IsFullPartition) (heo : P.IsEvenOrOdd) :
    ∃ e₀ : A × B, ∀ e : A × B, e ≠ e₀ → ∃ C ∈ P.cells, C.card = 2 ∧ e ∈ C := by
  classical
  rcases P.isEvenOrOdd_iff.mp heo with heven | hodd
  · exact ⟨Classical.arbitrary (A × B), fun e _ ↦
      let ⟨C, hC, he⟩ := P.isFullPartition_iff.mp hfull e
      ⟨C, hC, P.isEven_iff.mp heven C hC, he⟩⟩
  · obtain ⟨⟨C₀, ⟨_, hc₀⟩, huniq⟩, hcards⟩ := P.isOdd_iff.mp hodd
    obtain ⟨e₀, rfl⟩ := Finset.card_eq_one.mp hc₀
    exact ⟨e₀, fun e hne ↦ let ⟨C, hC, he⟩ := P.isFullPartition_iff.mp hfull e
      ⟨C, hC, (hcards C hC).resolve_left fun h1 ↦
        hne (Finset.mem_singleton.mp (huniq C ⟨hC, h1⟩ ▸ he)), he⟩⟩

private lemma not_bipartite_four_cycle_of_three_le_halfGirth {P : ProductSubstructure A B}
    {O : P.Orientation} (hg : (3 : ℝ≥0∞) ≤ halfGirth O.middleLink)
    {u₁ u₂ : A ⊕ B} {m₁ m₂ : P.MiddleVert} (hu : u₁ ≠ u₂) (hm : m₁ ≠ m₂)
    (h₁₁ : O.MiddleAdj u₁ m₁) (h₂₁ : O.MiddleAdj u₂ m₁)
    (h₁₂ : O.MiddleAdj u₁ m₂) (h₂₂ : O.MiddleAdj u₂ m₂) : False :=
  absurd (Nat.cast_le.mp (hg.trans (halfGirth_le_two_of_bipartite_four_cycle (G := O.middleLink)
    hu hm h₁₁ h₂₁ h₁₂ h₂₂) : ((3 : ℕ) : ℝ≥0∞) ≤ ((2 : ℕ) : ℝ≥0∞))) (by decide)

private lemma exists_middleAdj_inl_of_middleAdj_inr {P : ProductSubstructure A B}
    (O : P.Orientation) {b : B} {m : P.MiddleVert} (hm : O.MiddleAdj (Sum.inr b) m) :
    ∃ a : A, O.MiddleAdj (Sum.inl a) m := by
  rcases m with ⟨c, _ | _⟩
  · rcases (O.middleAdj_inr_inDir b c).mp hm with ⟨b', h, hb, rfl⟩
    obtain ⟨a', a, C, hC, hc, h1, h2, hne⟩ := (P.undirHorizGraphB_adj b' b).mp h
    have hmA := (O.middleAdj_of_mem_twoCell_of_horizA_adj hC hc h1 h2 hne
      ((O.horizA_adj_iff_horizB_adj_of_mem_twoCell hC hc h1 h2 hne).mpr hb)).2.2.1
    rw [P.colorMap_inl_eq_inr_of_mem_cell hC hc h1 h2 hne] at hmA; exact ⟨a, hmA⟩
  · rcases (O.middleAdj_inr_outDir b c).mp hm with ⟨b', h, hb, rfl⟩
    obtain ⟨a, a', C, hC, hc, h1, h2, hne⟩ := (P.undirHorizGraphB_adj b b').mp h
    have hmA := (O.middleAdj_of_mem_twoCell_of_horizA_adj hC hc h1 h2 hne
      ((O.horizA_adj_iff_horizB_adj_of_mem_twoCell hC hc h1 h2 hne).mpr hb)).1
    rw [P.colorMap_inl_eq_inr_of_mem_cell hC hc h1 h2 hne] at hmA; exact ⟨a, hmA⟩

private lemma exists_ne_middleAdj_inr_of_four_le_card_left {P : ProductSubstructure A B}
    (hfull : P.IsFullPartition) (heo : P.IsEvenOrOdd) (hA : 4 ≤ Fintype.card A)
    {O : P.Orientation} (hnf : O.HasNoFold) (hg : (3 : ℝ≥0∞) ≤ halfGirth O.middleLink)
    (b : B) (m : P.MiddleVert) :
    ∃ m' : P.MiddleVert, m' ≠ m ∧ O.MiddleAdj (Sum.inr b) m' := by
  classical
  have hdeg := P.two_le_degree_undirHorizGraphB_of_four_le_card_left hfull heo hA hg b
  rw [← P.undirHorizGraphB.card_neighborFinset_eq_degree] at hdeg
  obtain ⟨b₁, b₂, hb₁, hb₂, hb₁₂⟩ := Finset.one_lt_card_iff.mp hdeg
  rw [P.undirHorizGraphB.mem_neighborFinset] at hb₁ hb₂
  have ex_tag (b' : B) (hb' : P.undirHorizGraphB.Adj b b') :
      ∃ m' : P.MiddleVert, O.HasIncidentArcTag (Sum.inr b) (Sum.inr b') m' := by
    rcases O.isOrientationB.adj_or_adj_of_adj hb' with h | h
    exacts [⟨(_, .outDir), ⟨hb', h, rfl⟩⟩, ⟨(_, .inDir), ⟨hb'.symm, h, rfl⟩⟩]
  obtain ⟨m₁, ht₁⟩ := ex_tag b₁ hb₁; obtain ⟨m₂, ht₂⟩ := ex_tag b₂ hb₂
  have hm₁₂ : m₁ ≠ m₂ := fun heq ↦ hb₁₂ (Sum.inr.inj
    (O.hasNoFold_iff_arcTag_inj.mp hnf ht₁ (heq ▸ ht₂)))
  rcases eq_or_ne m₁ m with rfl | hne₁
  exacts [⟨m₂, hm₁₂.symm, (O.middleAdj_iff_exists_arcTag _ m₂).mpr ⟨_, ht₂⟩⟩,
    ⟨m₁, hne₁, (O.middleAdj_iff_exists_arcTag _ m₁).mpr ⟨_, ht₁⟩⟩]

private lemma eq_of_middleAdj_inr_of_hasGirthPair_four_four {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) {O : P.Orientation} (hnf : O.HasNoFold) (hg : O.HasGirthPair 4 4)
    {b₁ b₂ : B} {m : P.MiddleVert} (hb₁m : O.MiddleAdj (Sum.inr b₁) m)
    (hb₂m : O.MiddleAdj (Sum.inr b₂) m) :
    b₁ = b₂ := by
  by_contra hb₁₂
  obtain ⟨hA6, hB6⟩ := O.six_le_card_of_hasGirthPair_four_four hcard hfull heo hg
  have hgml : (4 : ℝ≥0∞) ≤ halfGirth O.middleLink := (O.hasGirthPair_def 4 4).mp hg |>.2
  have hgml3 : (3 : ℝ≥0∞) ≤ halfGirth O.middleLink := le_trans (by norm_num) hgml
  obtain ⟨m₁, hm₁_ne, hb₁m₁⟩ :=
    exists_ne_middleAdj_inr_of_four_le_card_left hfull heo (by omega) hnf hgml3 b₁ m
  obtain ⟨m₂, hm₂_ne, hb₂m₂⟩ :=
    exists_ne_middleAdj_inr_of_four_le_card_left hfull heo (by omega) hnf hgml3 b₂ m
  obtain ⟨a₁, ha₁m₁⟩ := exists_middleAdj_inl_of_middleAdj_inr O hb₁m₁
  obtain ⟨a₂, ha₂m₂⟩ := exists_middleAdj_inl_of_middleAdj_inr O hb₂m₂
  have hnot_two {u v : B} {a : A} {mu : P.MiddleVert} (huv : u ≠ v) (hmu : mu ≠ m)
      (hum : O.MiddleAdj (Sum.inr u) m) (hvm : O.MiddleAdj (Sum.inr v) m)
      (humu : O.MiddleAdj (Sum.inr u) mu) (hamu : O.MiddleAdj (Sum.inl a) mu) :
      ¬ ∃ C ∈ P.cells, C.card = 2 ∧ (a, v) ∈ C := by
    rintro ⟨C, hC, hc, hmem⟩
    obtain ⟨m', ham', hvm'⟩ := O.exists_middleAdj_inl_and_inr_of_mem_twoCell hC hc hmem
    have hle3 := halfGirth_le_three_of_bipartite_six_cycle (G := O.middleLink)
      (u₁ := Sum.inr v) (u₂ := Sum.inr u) (u₃ := Sum.inl a) (m₁ := m) (m₂ := mu) (m₃ := m')
      (by simpa using huv.symm) (by simp) (by simp) hmu.symm hvm hum humu hamu ham' hvm'
    exact absurd (Nat.cast_le.mp (hgml.trans hle3 : ((4 : ℕ) : ℝ≥0∞) ≤ (3 : ℕ))) (by decide)
  have : Nonempty (A × B) := Fintype.card_pos_iff.mp (by rw [Fintype.card_prod]; omega)
  obtain ⟨e₀, htwo⟩ := exists_unique_exc_twoCell hfull heo
  have he₁ : (a₁, b₂) = e₀ := by_contra fun hne ↦
    hnot_two hb₁₂ hm₁_ne hb₁m hb₂m hb₁m₁ ha₁m₁ (htwo (a₁, b₂) hne)
  have he₂ : (a₂, b₁) = e₀ := by_contra fun hne ↦
    hnot_two (Ne.symm hb₁₂) hm₂_ne hb₂m hb₁m hb₂m₂ ha₂m₂ (htwo (a₂, b₁) hne)
  exact hb₁₂ (congrArg Prod.snd (he₁.trans he₂.symm)).symm

/-- Strict size asymmetry under `HasGirthPair 4 4`: `Fintype.card B < Fintype.card A`. -/
theorem card_right_lt_card_left_of_hasGirthPair_four_four {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) {O : P.Orientation} (hnf : O.HasNoFold) (hg : O.HasGirthPair 4 4) :
    Fintype.card B < Fintype.card A := by
  classical
  obtain ⟨hA6, hB6⟩ := O.six_le_card_of_hasGirthPair_four_four hcard hfull heo hg
  have : Nonempty (A × B) := Fintype.card_pos_iff.mp (by rw [Fintype.card_prod]; omega)
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨e₀, htwo⟩ := exists_unique_exc_twoCell hfull heo
  obtain ⟨a, ha⟩ := exists_ne e₀.1
  have hex (b : B) : ∃ (a' : A) (m : P.MiddleVert),
      a' ≠ a ∧ O.HasIncidentArcTag (Sum.inl a) (Sum.inl a') m ∧ O.MiddleAdj (Sum.inr b) m := by
    obtain ⟨C, hC, hc, hab⟩ := htwo (a, b) (fun h ↦ ha (congrArg Prod.fst h))
    obtain ⟨⟨a', b'⟩, hab', hne⟩ := exists_other_mem_twoCell hc hab
    have ha'a : a' ≠ a := (isDisjointVertexCell_iff.mp (P.disjointVertex hC) hab hab' hne).1.symm
    rcases O.compat hC hc hab hab' hne with ⟨haA, _⟩ | ⟨haA', _⟩
    · have hm := O.middleAdj_of_mem_twoCell_of_horizA_adj hC hc hab hab' hne haA
      exact ⟨a', (_, .outDir), ha'a, ⟨O.isOrientationA.adj_of_adj haA, haA, rfl⟩, hm.2.1⟩
    · have hm := O.middleAdj_of_mem_twoCell_of_horizA_adj hC hc hab' hab hne.symm haA'
      exact ⟨a', (_, .inDir), ha'a, ⟨O.isOrientationA.adj_of_adj haA', haA', rfl⟩, hm.2.2.2⟩
  let φ : B → A := fun b ↦ (hex b).choose
  have hφ_mem : ∀ b ∈ (Finset.univ : Finset B), φ b ∈ Finset.univ.erase a := fun b _ ↦
    Finset.mem_erase.mpr ⟨(hex b).choose_spec.choose_spec.1, Finset.mem_univ _⟩
  have hφ_inj : Set.InjOn φ (Finset.univ : Finset B) := fun b₁ _ b₂ _ hfeq ↦ by_contra fun hb₁₂ ↦ by
    obtain ⟨m₁, _, ht₁, hb₁m₁⟩ := (hex b₁).choose_spec
    obtain ⟨m₂, _, ht₂, hb₂m₂⟩ := (hex b₂).choose_spec
    exact O.ne_of_hasIncidentArcTag_ne (fun (hm : m₁ = m₂) ↦ hb₁₂
      (eq_of_middleAdj_inr_of_hasGirthPair_four_four hcard hfull heo hnf hg hb₁m₁ (hm ▸ hb₂m₂)))
      ht₁ ht₂ (congrArg Sum.inl hfeq)
  have hle := Finset.card_le_card (Finset.image_subset_iff.mpr hφ_mem)
  rw [Finset.card_image_of_injOn hφ_inj, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Finset.card_univ] at hle
  omega

/-- Dual strict size asymmetry under `HasGirthPair 4 4`: `Fintype.card A < Fintype.card B`. -/
theorem card_left_lt_card_right_of_hasGirthPair_four_four {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) {O : P.Orientation} (hnf : O.HasNoFold) (hg : O.HasGirthPair 4 4) :
    Fintype.card A < Fintype.card B :=
  card_right_lt_card_left_of_hasGirthPair_four_four (by rwa [mul_comm])
    (P.isFullPartition_transpose_iff.mpr hfull) (P.isEvenOrOdd_transpose_iff.mpr heo)
    (O.hasNoFold_transpose_iff.mpr hnf) ((O.hasGirthPair_transpose_iff 4 4).mpr hg)

/-- Universal impossibility of the `(4, 4)` girth-pair branch: no fold-free orientation of a full
even-or-odd product structure with `2 ≤ Fintype.card A * Fintype.card B` satisfies
`O.HasGirthPair 4 4`. -/
theorem Orientation.not_hasGirthPair_four_four {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) (O : P.Orientation) (hnf : O.HasNoFold) :
    ¬ O.HasGirthPair 4 4 := fun hg ↦ by
  have hBA := card_right_lt_card_left_of_hasGirthPair_four_four hcard hfull heo hnf hg
  have hAB := card_left_lt_card_right_of_hasGirthPair_four_four hcard hfull heo hnf hg
  omega

/-- Multigraph companion to `Orientation.not_hasGirthPair_four_four`: unconditionally, no
orientation of a full even-or-odd product structure with `2 ≤ Fintype.card A * Fintype.card B`
satisfies `O.HasMultiGirthPair 4 4`. -/
theorem Orientation.not_hasMultiGirthPair_four_four {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) (O : P.Orientation) :
    ¬ O.HasMultiGirthPair 4 4 := by
  classical
  rintro ⟨h4, hml⟩
  rw [O.multiMiddleLinkHalfGirth_def] at hml
  split_ifs at hml with hnf
  · exact O.not_hasGirthPair_four_four hcard hfull heo hnf ⟨h4, hml⟩
  · simp at hml

/-- Under `O.HasNoFold`, `2 ≤ Fintype.card A * Fintype.card B`, `P.IsFullPartition`, and
`P.IsEvenOrOdd`, `O.HasTripleGirth` reduces strictly to `O.HasGirthPair 6 3`. -/
theorem Orientation.hasTripleGirth_iff_six_three {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) (O : P.Orientation) (hnf : O.HasNoFold) :
    O.HasTripleGirth ↔ O.HasGirthPair 6 3 := by
  rw [O.hasTripleGirth_iff_six_three_or_four_four hcard hfull heo]
  have h44 := O.not_hasGirthPair_four_four hcard hfull heo hnf; tauto

/-- Multigraph companion to `Orientation.hasTripleGirth_iff_six_three`: under
`2 ≤ Fintype.card A * Fintype.card B`, `P.IsFullPartition`, and `P.IsEvenOrOdd`,
`O.HasMultiTripleGirth` reduces strictly to `O.HasMultiGirthPair 6 3`. -/
theorem Orientation.hasMultiTripleGirth_iff_six_three {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) (O : P.Orientation) :
    O.HasMultiTripleGirth ↔ O.HasMultiGirthPair 6 3 := by
  rw [O.hasMultiTripleGirth_iff_six_three_or_four_four hcard hfull heo]
  have h44 := O.not_hasMultiGirthPair_four_four hcard hfull heo; tauto

/-- Exact validity reduction to `(6, 3)`: for any full even-or-odd product structure with
`2 ≤ Fintype.card A * Fintype.card B`, `P.IsValid` holds iff `P` admits a fold-free orientation
satisfying `O.HasGirthPair 6 3`. -/
theorem isValid_iff_exists_hasGirthPair_six_three {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) :
    P.IsValid ↔ ∃ O : P.Orientation, O.HasNoFold ∧ O.HasGirthPair 6 3 := by
  rw [P.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
  exact exists_congr fun O ↦
    ⟨fun ⟨hnf, htg⟩ ↦ ⟨hnf, (O.hasTripleGirth_iff_six_three hcard hfull heo hnf).mp htg⟩,
      fun ⟨hnf, h63⟩ ↦ ⟨hnf, h63.hasTripleGirth⟩⟩

end FourFourImpossibility

section DegTwoBound
variable {A B : Type*} [Fintype A] [Fintype B]

private lemma exists_arcTag_pair_of_undirHorizGraphA_adj {P : ProductSubstructure A B}
    (O : P.Orientation) {u v : A} (h : P.undirHorizGraphA.Adj u v) :
    ∃ (c : P.Color) (d : MiddleDir),
      O.HasIncidentArcTag (Sum.inl u) (Sum.inl v) (c, d) ∧
        O.HasIncidentArcTag (Sum.inl v) (Sum.inl u) (c, d.swap) ∧
        ∀ ⦃C : Finset (A × B)⦄, C ∈ P.cells → C.card = 2 →
          ∀ ⦃b b' : B⦄, (u, b) ∈ C → (v, b') ∈ C → (u, b) ≠ (v, b') →
            O.MiddleAdj (Sum.inr b) (c, d) ∧ O.MiddleAdj (Sum.inr b') (c, d.swap) := by
  rcases O.isOrientationA.adj_or_adj_of_adj h with ha | ha'
  · exact ⟨_, .outDir, ⟨h, ha, rfl⟩, ⟨h, ha, rfl⟩, fun C hC hc b b' h1 h2 hne ↦
      let hm := O.middleAdj_of_mem_twoCell_of_horizA_adj hC hc h1 h2 hne ha
      ⟨hm.2.1, hm.2.2.2⟩⟩
  · exact ⟨_, .inDir, ⟨h.symm, ha', rfl⟩, ⟨h.symm, ha', rfl⟩, fun C hC hc b b' h1 h2 hne ↦
      let hm := O.middleAdj_of_mem_twoCell_of_horizA_adj hC hc h2 h1 hne.symm ha'
      ⟨hm.2.2.2, hm.2.1⟩⟩

private lemma inter_card_le_one_of_middleAdj_inr_ne [DecidableEq B]
    {P : ProductSubstructure A B} {O : P.Orientation}
    (hml : (3 : ℝ≥0∞) ≤ halfGirth O.middleLink) {S T : Finset B} {m₁ m₂ : P.MiddleVert}
    (hne : m₁ ≠ m₂) (hS : ∀ b ∈ S, O.MiddleAdj (Sum.inr b) m₁)
    (hT : ∀ b ∈ T, O.MiddleAdj (Sum.inr b) m₂) :
    (S ∩ T).card ≤ 1 := Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦ by_contra fun hb₁₂ ↦
  not_bipartite_four_cycle_of_three_le_halfGirth hml (by simpa using hb₁₂) hne
    (hS b₁ (Finset.mem_inter.mp hb₁).1) (hS b₂ (Finset.mem_inter.mp hb₂).1)
    (hT b₁ (Finset.mem_inter.mp hb₁).2) (hT b₂ (Finset.mem_inter.mp hb₂).2)

private lemma deg_two_side_bound {P : ProductSubstructure A B} [DecidableRel P.undirHorizGraphA.Adj]
    [DecidableEq B] (hfull : P.IsFullPartition) (heo : P.IsEvenOrOdd) {O : P.Orientation}
    (hml : (3 : ℝ≥0∞) ≤ halfGirth O.middleLink) {a₀ a : A} {xOf : B → A} {yOf : B → B}
    (hxOf_spec : ∀ b : B, ∃ C ∈ P.cells, C.card = 2 ∧ (a₀, b) ∈ C ∧
      (xOf b, yOf b) ∈ C ∧ (a₀, b) ≠ (xOf b, yOf b))
    {S T : Finset B} {m : P.MiddleVert} (hadj : P.undirHorizGraphA.Adj a₀ a)
    (hnot_am : ¬ O.MiddleAdj (Sum.inl a) m) (hSm : ∀ b ∈ S, O.MiddleAdj (Sum.inr b) m)
    (hT_of : ∀ y : B, xOf y = a → yOf y ∈ T) :
    ∃ S_one S_two : Finset B, S \ T = S_one ∪ S_two ∧ Disjoint S_one S_two ∧
      (∀ b ∈ S_one, ∃ C ∈ P.cells, C.card = 1 ∧ (a, b) ∈ C) ∧
      S_two.card ≤ P.undirHorizGraphA.degree a - 1 := by
  classical
  have hcell (b : B) : ∃ C ∈ P.cells, (C.card = 1 ∨ C.card = 2) ∧ (a, b) ∈ C := by
    obtain ⟨C, hC, hmem⟩ := P.isFullPartition_iff.mp hfull (a, b)
    rcases P.isEvenOrOdd_iff.mp heo with heven | hodd
    exacts [⟨C, hC, .inr (P.isEven_iff.mp heven C hC), hmem⟩,
      ⟨C, hC, (P.isOdd_iff.mp hodd).2 C hC, hmem⟩]
  let S_one : Finset B := (S \ T).filter fun b ↦ (hcell b).choose.card = 1
  let S_two : Finset B := (S \ T).filter fun b ↦ (hcell b).choose.card = 2
  refine ⟨S_one, S_two, ?_, Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ by
      have h1 := (Finset.mem_filter.mp hb₁).2; have h2 := (Finset.mem_filter.mp hb₂).2; omega,
    fun b hb ↦ ⟨_, (hcell b).choose_spec.1, (Finset.mem_filter.mp hb).2,
      (hcell b).choose_spec.2.2⟩, ?_⟩
  · ext b; simp only [S_one, S_two, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hb ↦ (hcell b).choose_spec.2.1.imp (fun h1 ↦ ⟨hb, h1⟩) fun h2 ↦ ⟨hb, h2⟩,
      fun h ↦ h.elim And.left And.left⟩
  · have htwo_pair : ∀ b ∈ S_two, ∃ x' : A, ∃ y' : B, ∃ C ∈ P.cells, C.card = 2 ∧
        (a, b) ∈ C ∧ (x', y') ∈ C ∧ (a, b) ≠ (x', y') ∧ x' ≠ a₀ := fun b hb ↦ by
      have hbT := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2
      obtain ⟨hC, _, hmem⟩ := (hcell b).choose_spec
      have hc2 : (hcell b).choose.card = 2 := (Finset.mem_filter.mp hb).2
      obtain ⟨⟨x', y'⟩, hxy', hne_e⟩ := exists_other_mem_twoCell hc2 hmem
      have hx'₀ : x' ≠ a₀ := fun hx ↦ by
        rw [hx] at hxy' hne_e
        obtain ⟨C₀, hC₀, _, ha₀y', hxy₀, hne₀⟩ := hxOf_spec y'
        obtain rfl : C₀ = (hcell b).choose := P.eq_of_mem_cells_of_mem hC₀ hC ha₀y' hxy'
        have he_eq := Finset.card_le_one.mp
          (by rw [Finset.card_erase_of_mem ha₀y', hc2] : ((hcell b).choose.erase (a₀, y')).card ≤ 1)
          _ (Finset.mem_erase.mpr ⟨hne₀.symm, hxy₀⟩) _ (Finset.mem_erase.mpr ⟨hne_e, hmem⟩)
        exact hbT ((Prod.mk.inj he_eq).2 ▸ hT_of y' (Prod.mk.inj he_eq).1)
      exact ⟨x', y', _, hC, hc2, hmem, hxy', hne_e, hx'₀⟩
    let g : B → A := fun b ↦ if hb : b ∈ S_two then (htwo_pair b hb).choose else a
    have hg_spec {b : B} (hb : b ∈ S_two) : ∃ y' : B, ∃ C ∈ P.cells, C.card = 2 ∧
        (a, b) ∈ C ∧ (g b, y') ∈ C ∧ (a, b) ≠ (g b, y') ∧ g b ≠ a₀ := by
      simp only [g, hb, ↓reduceDIte]; exact (htwo_pair b hb).choose_spec
    have hg_mem : ∀ b ∈ S_two, g b ∈ (P.undirHorizGraphA.neighborFinset a).erase a₀ := fun b hb ↦ by
      obtain ⟨y', C, hC, hc, hab, hxy, hne_e, hne0⟩ := hg_spec hb
      exact Finset.mem_erase.mpr ⟨hne0,
        (P.undirHorizGraphA.mem_neighborFinset a (g b)).mpr ⟨b, y', C, hC, hc, hab, hxy, hne_e⟩⟩
    have hg_inj : Set.InjOn g (S_two : Set B) := fun b₁ hb₁ b₂ hb₂ hgeq ↦ by_contra fun hb₁₂ ↦ by
      obtain ⟨y₁, C₁, hC₁, hc₁, hab₁, hxy₁, hne₁, _⟩ := hg_spec hb₁
      obtain ⟨y₂, C₂, hC₂, hc₂, hab₂, hxy₂, hne₂, _⟩ := hg_spec hb₂
      obtain ⟨cx, dx, htx, _, hmx_cell⟩ := exists_arcTag_pair_of_undirHorizGraphA_adj O
        (⟨b₁, y₁, C₁, hC₁, hc₁, hab₁, hxy₁, hne₁⟩ : P.undirHorizGraphA.Adj a (g b₁))
      exact not_bipartite_four_cycle_of_three_le_halfGirth hml (by simpa using hb₁₂)
        (fun (heq : (cx, dx) = m) ↦ hnot_am
          (heq ▸ (O.middleAdj_iff_exists_arcTag _ _).mpr ⟨Sum.inl (g b₁), htx⟩))
        (hmx_cell hC₁ hc₁ hab₁ hxy₁ hne₁).1
        (hmx_cell hC₂ hc₂ hab₂ (hgeq ▸ hxy₂) (hgeq ▸ hne₂)).1
        (hSm b₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb₁).1).1)
        (hSm b₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb₂).1).1)
    have hle := Finset.card_le_card (Finset.image_subset_iff.mpr hg_mem)
    rw [Finset.card_image_of_injOn hg_inj,
      Finset.card_erase_of_mem ((P.undirHorizGraphA.mem_neighborFinset a a₀).mpr hadj.symm),
      P.undirHorizGraphA.card_neighborFinset_eq_degree] at hle
    exact hle

/-- Degree-`2` neighborhood bound under `(3 : ℝ≥0∞) ≤ halfGirth O.middleLink`: if `a₀ : A` has
degree `2` in `P.undirHorizGraphA` with distinct neighbors `a₁, a₂` and participates only in
`2`-cells, then `Fintype.card B ≤ max 4 (deg a₁ + deg a₂ + 1)`. -/
theorem card_right_le_of_degree_eq_two_of_three_le_halfGirth (P : ProductSubstructure A B)
    [DecidableRel P.undirHorizGraphA.Adj] (hfull : P.IsFullPartition) (heo : P.IsEvenOrOdd)
    {O : P.Orientation} (hnf : O.HasNoFold) (hml : (3 : ℝ≥0∞) ≤ halfGirth O.middleLink)
    {a₀ a₁ a₂ : A} (ha₀_two : ∀ b : B, ∃ C ∈ P.cells, C.card = 2 ∧ (a₀, b) ∈ C)
    (hne : a₁ ≠ a₂) (h₁ : P.undirHorizGraphA.Adj a₀ a₁) (h₂ : P.undirHorizGraphA.Adj a₀ a₂)
    (hdeg : P.undirHorizGraphA.degree a₀ = 2) :
    Fintype.card B ≤ max 4 (P.undirHorizGraphA.degree a₁ + P.undirHorizGraphA.degree a₂ + 1) := by
  classical
  have hN₀_eq : P.undirHorizGraphA.neighborFinset a₀ = {a₁, a₂} := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [P.undirHorizGraphA.mem_neighborFinset]; rcases hx with rfl | rfl; exacts [h₁, h₂]
    · rw [P.undirHorizGraphA.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hne]
  have hpair₀ (b : B) : ∃ x : A, ∃ y : B, ∃ C ∈ P.cells, C.card = 2 ∧
      (a₀, b) ∈ C ∧ (x, y) ∈ C ∧ (a₀, b) ≠ (x, y) ∧ (x = a₁ ∨ x = a₂) := by
    obtain ⟨C, hC, hc, hab⟩ := ha₀_two b
    obtain ⟨⟨x, y⟩, hxy, hne_e⟩ := exists_other_mem_twoCell hc hab
    have hx_mem : x ∈ ({a₁, a₂} : Finset A) := hN₀_eq ▸
      (P.undirHorizGraphA.mem_neighborFinset a₀ x).mpr ⟨b, y, C, hC, hc, hab, hxy, hne_e⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
    exact ⟨x, y, C, hC, hc, hab, hxy, hne_e, hx_mem⟩
  let xOf : B → A := fun b ↦ (hpair₀ b).choose
  let yOf : B → B := fun b ↦ (hpair₀ b).choose_spec.choose
  have hxOf_spec (b : B) : ∃ C ∈ P.cells, C.card = 2 ∧ (a₀, b) ∈ C ∧
      (xOf b, yOf b) ∈ C ∧ (a₀, b) ≠ (xOf b, yOf b) ∧ (xOf b = a₁ ∨ xOf b = a₂) :=
    (hpair₀ b).choose_spec.choose_spec
  let S₁ : Finset B := Finset.univ.filter fun b ↦ xOf b = a₁
  let S₂ : Finset B := Finset.univ.filter fun b ↦ xOf b = a₂
  let T₁ : Finset B := S₁.image yOf
  let T₂ : Finset B := S₂.image yOf
  have hS_disj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦
    hne ((Finset.mem_filter.mp hb₁).2.symm.trans (Finset.mem_filter.mp hb₂).2)
  have hS_univ : S₁ ∪ S₂ = Finset.univ := by
    ext b; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; exact (hxOf_spec b).choose_spec.2.2.2.2.2
  have hcardB : Fintype.card B = S₁.card + S₂.card := by
    rw [← Finset.card_univ, ← hS_univ, Finset.card_union_of_disjoint hS_disj]
  have hT_card {x : A} {S : Finset B} (hS : ∀ b ∈ S, xOf b = x) : (S.image yOf).card = S.card :=
    Finset.card_image_of_injOn fun b hb b' hb' hy ↦ by
      obtain ⟨C, hC, _, hab, hxy, _⟩ := hxOf_spec b
      obtain ⟨C', hC', _, hab', hxy', _⟩ := hxOf_spec b'
      obtain rfl : C = C' := P.eq_of_mem_cells_of_mem hC hC' (hS b hb ▸ hxy)
        (hS b' hb' ▸ hy ▸ hxy')
      exact by_contra fun hne_b ↦ (isDisjointVertexCell_iff.mp (P.disjointVertex hC) hab hab'
        (fun h ↦ hne_b (congrArg Prod.snd h))).1 rfl
  have hT₁_card : T₁.card = S₁.card := hT_card fun _ hb ↦ (Finset.mem_filter.mp hb).2
  have hT₂_card : T₂.card = S₂.card := hT_card fun _ hb ↦ (Finset.mem_filter.mp hb).2
  obtain ⟨c₁, d₁, ht₁, ht₁', hm₁_cell⟩ := exists_arcTag_pair_of_undirHorizGraphA_adj O h₁
  obtain ⟨c₂, d₂, ht₂, ht₂', hm₂_cell⟩ := exists_arcTag_pair_of_undirHorizGraphA_adj O h₂
  let m₁ : P.MiddleVert := (c₁, d₁); let m₁' : P.MiddleVert := (c₁, d₁.swap)
  let m₂ : P.MiddleVert := (c₂, d₂); let m₂' : P.MiddleVert := (c₂, d₂.swap)
  have hm₁_ne : m₁ ≠ m₁' := by cases d₁ <;> simp [m₁, m₁']
  have hm₂_ne : m₂ ≠ m₂' := by cases d₂ <;> simp [m₂, m₂']
  have hm₁₂_ne : m₁ ≠ m₂ := fun hm ↦ hne (Sum.inl.inj (O.hasNoFold_iff_arcTag_inj.mp hnf ht₁ (by
    change O.HasIncidentArcTag (Sum.inl a₀) (Sum.inl a₂) m₂ at ht₂
    change O.HasIncidentArcTag (Sum.inl a₀) (Sum.inl a₂) m₁; rw [hm]; exact ht₂)))
  have hm_swap_iff : m₁' = m₂ ↔ m₂' = m₁ := by
    cases d₁ <;> cases d₂ <;> simp [m₁, m₁', m₂, m₂', Prod.ext_iff, eq_comm]
  have hST_adj {x : A} {mx mx' : P.MiddleVert}
      (hcell : ∀ ⦃C : Finset (A × B)⦄, C ∈ P.cells → C.card = 2 →
        ∀ ⦃b b' : B⦄, (a₀, b) ∈ C → (x, b') ∈ C → (a₀, b) ≠ (x, b') →
          O.MiddleAdj (Sum.inr b) mx ∧ O.MiddleAdj (Sum.inr b') mx')
      (S : Finset B) (hS : ∀ b ∈ S, xOf b = x) :
      (∀ b ∈ S, O.MiddleAdj (Sum.inr b) mx) ∧
        (∀ y ∈ S.image yOf, O.MiddleAdj (Sum.inr y) mx') :=
    ⟨fun b hb ↦ let ⟨_, hC, hc, hab, hxy, hne_e, _⟩ := hxOf_spec b
      (hcell hC hc hab (hS b hb ▸ hxy) (hS b hb ▸ hne_e)).1,
     fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      obtain ⟨_, hC, hc, hab, hxy, hne_e, _⟩ := hxOf_spec b
      exact (hcell hC hc hab (hS b hb ▸ hxy) (hS b hb ▸ hne_e)).2⟩
  obtain ⟨hS₁_adj, hT₁_adj⟩ := hST_adj hm₁_cell S₁ fun _ hb ↦ (Finset.mem_filter.mp hb).2
  obtain ⟨hS₂_adj, hT₂_adj⟩ := hST_adj hm₂_cell S₂ fun _ hb ↦ (Finset.mem_filter.mp hb).2
  change ∀ y ∈ T₁, O.MiddleAdj (Sum.inr y) m₁' at hT₁_adj
  change ∀ y ∈ T₂, O.MiddleAdj (Sum.inr y) m₂' at hT₂_adj
  by_cases hcross : m₁' = m₂
  · have hcross' : m₂' = m₁ := hm_swap_iff.mp hcross
    have hnot_am {x y : A} {mx mx' my : P.MiddleVert} (hadj : P.undirHorizGraphA.Adj a₀ x)
        (hm_ne : mx ≠ mx') (htx : O.HasIncidentArcTag (Sum.inl a₀) (Sum.inl x) mx)
        (htx' : O.HasIncidentArcTag (Sum.inl x) (Sum.inl a₀) mx')
        (hty : O.HasIncidentArcTag (Sum.inl a₀) (Sum.inl y) my) (hcr : mx' = my) :
        ¬ O.MiddleAdj (Sum.inl x) mx := fun h ↦
      not_bipartite_four_cycle_of_three_le_halfGirth hml (by simpa using hadj.ne) hm_ne
        ((O.middleAdj_iff_exists_arcTag _ _).mpr ⟨Sum.inl x, htx⟩) h
        (hcr ▸ (O.middleAdj_iff_exists_arcTag _ _).mpr ⟨Sum.inl y, hty⟩)
        ((O.middleAdj_iff_exists_arcTag _ _).mpr ⟨Sum.inl a₀, htx'⟩)
    have hxOf_core (b : B) : ∃ C ∈ P.cells, C.card = 2 ∧ (a₀, b) ∈ C ∧
        (xOf b, yOf b) ∈ C ∧ (a₀, b) ≠ (xOf b, yOf b) :=
      let ⟨C, hC, hc, h1, h2, hne_e, _⟩ := hxOf_spec b; ⟨C, hC, hc, h1, h2, hne_e⟩
    obtain ⟨S₁_one, S₁_two, hS₁_eq, hS₁_disj, hS₁_one, hS₁_two⟩ :=
      deg_two_side_bound hfull heo hml hxOf_core h₁ (hnot_am h₁ hm₁_ne ht₁ ht₁' ht₂ hcross)
        hS₁_adj fun y hy ↦ Finset.mem_image_of_mem yOf
          (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
    obtain ⟨S₂_one, S₂_two, hS₂_eq, hS₂_disj, hS₂_one, hS₂_two⟩ :=
      deg_two_side_bound hfull heo hml hxOf_core h₂ (hnot_am h₂ hm₂_ne ht₂ ht₂' ht₁ hcross')
        hS₂_adj fun y hy ↦ Finset.mem_image_of_mem yOf
          (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
    have h_one_eq {x₁ x₂ : A} {b₁ b₂ : B}
        (h1 : ∃ C ∈ P.cells, C.card = 1 ∧ (x₁, b₁) ∈ C)
        (h2 : ∃ C ∈ P.cells, C.card = 1 ∧ (x₂, b₂) ∈ C) : x₁ = x₂ ∧ b₁ = b₂ := by
      rcases h1 with ⟨C₁, hC₁, hc₁, hm₁⟩; rcases h2 with ⟨C₂, hC₂, hc₂, hm₂⟩
      rcases P.isEvenOrOdd_iff.mp heo with heven | hodd
      · have := P.isEven_iff.mp heven C₁ hC₁; omega
      · obtain ⟨⟨C₀, _, huniq⟩, _⟩ := P.isOdd_iff.mp hodd
        rw [huniq C₁ ⟨hC₁, hc₁⟩] at hm₁; rw [huniq C₂ ⟨hC₂, hc₂⟩] at hm₂
        obtain ⟨e, heq⟩ := Finset.card_eq_one.mp (huniq C₁ ⟨hC₁, hc₁⟩ ▸ hc₁)
        rw [heq, Finset.mem_singleton] at hm₁ hm₂; exact Prod.mk.inj (hm₁.trans hm₂.symm)
    have h_one_le : S₁_one.card + S₂_one.card ≤ 1 := by
      rcases S₁_one.eq_empty_or_nonempty with h1e | ⟨b₁, hb₁⟩
      · have h2 : S₂_one.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦
          (h_one_eq (hS₂_one x hx) (hS₂_one y hy)).2
        rw [h1e, Finset.card_empty]; omega
      · have h1 : S₁_one.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦
          (h_one_eq (hS₁_one x hx) (hS₁_one y hy)).2
        have h2e : S₂_one = ∅ := Finset.eq_empty_of_forall_notMem fun b₂ hb₂ ↦
          hne (h_one_eq (hS₁_one b₁ hb₁) (hS₂_one b₂ hb₂)).1
        rw [h2e, Finset.card_empty]; omega
    have hS₁_inter := inter_card_le_one_of_middleAdj_inr_ne hml hm₁_ne hS₁_adj hT₁_adj
    have hS₂_inter := inter_card_le_one_of_middleAdj_inr_ne hml hm₂_ne hS₂_adj hT₂_adj
    have hS₁_de := (Finset.card_sdiff_add_card_inter S₁ T₁).symm
    have hS₂_de := (Finset.card_sdiff_add_card_inter S₂ T₂).symm
    rw [hS₁_eq, Finset.card_union_of_disjoint hS₁_disj] at hS₁_de
    rw [hS₂_eq, Finset.card_union_of_disjoint hS₂_disj] at hS₂_de
    have hdeg_pos {x : A} (hx : P.undirHorizGraphA.Adj a₀ x) : 1 ≤ P.undirHorizGraphA.degree x := by
      rw [← P.undirHorizGraphA.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨a₀, (P.undirHorizGraphA.mem_neighborFinset x a₀).mpr hx.symm⟩
    have hd₁ := hdeg_pos h₁; have hd₂ := hdeg_pos h₂
    exact le_trans (by omega : Fintype.card B ≤
      P.undirHorizGraphA.degree a₁ + P.undirHorizGraphA.degree a₂ + 1) (le_max_right 4 _)
  · have hS_le (S : Finset B) (hTc : (S.image yOf).card = S.card)
        (hi₁ : (S.image yOf ∩ S₁).card ≤ 1) (hi₂ : (S.image yOf ∩ S₂).card ≤ 1) : S.card ≤ 2 := by
      have hsub : S.image yOf ⊆ (S.image yOf ∩ S₁) ∪ (S.image yOf ∩ S₂) := fun y hy ↦ by
        rcases Finset.mem_union.mp (hS_univ.symm ▸ Finset.mem_univ y) with hy₁ | hy₂
        exacts [Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hy₁⟩),
          Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hy₂⟩)]
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
    have hS₁_le := hS_le S₁ hT₁_card
      (inter_card_le_one_of_middleAdj_inr_ne hml hm₁_ne.symm hT₁_adj hS₁_adj)
      (inter_card_le_one_of_middleAdj_inr_ne hml hcross hT₁_adj hS₂_adj)
    have hS₂_le := hS_le S₂ hT₂_card
      (inter_card_le_one_of_middleAdj_inr_ne hml (mt hm_swap_iff.mpr hcross) hT₂_adj hS₁_adj)
      (inter_card_le_one_of_middleAdj_inr_ne hml hm₂_ne.symm hT₂_adj hS₂_adj)
    exact le_trans (by omega : Fintype.card B ≤ 4) (le_max_left 4 _)

end DegTwoBound

section CounterexampleThirteen
variable {A B : Type*} [Fintype A] [Fintype B]

private lemma six_three_deg_two_bounds {P : ProductSubstructure A B}
    [DecidableRel P.undirHorizGraphA.Adj] (hA6 : 6 ≤ Fintype.card A)
    (hA13 : Fintype.card A ≤ 13) (hB4 : 4 ≤ Fintype.card B)
    (hfull : P.IsFullPartition) (heo : P.IsEvenOrOdd) {O : P.Orientation}
    (hnf : O.HasNoFold) (hg63 : O.HasGirthPair 6 3) :
    ∃ a₁ a₂ : A,
      3 * (P.undirHorizGraphA.degree a₁ + P.undirHorizGraphA.degree a₂) ≤ 2 * Fintype.card A ∧
      Fintype.card B ≤ max 4 (P.undirHorizGraphA.degree a₁ + P.undirHorizGraphA.degree a₂ + 1) := by
  classical
  have h6 : (6 : ℕ∞) ≤ P.undirHorizGraphA.egirth := by
    have := (O.hasGirthPair_def 6 3).mp hg63 |>.1
    rw [O.ugirth_horizAB] at this; exact (le_min_iff.mp this).1
  have hml : (3 : ℝ≥0∞) ≤ halfGirth O.middleLink := (O.hasGirthPair_def 6 3).mp hg63 |>.2
  have hmin : ∀ a : A, 2 ≤ P.undirHorizGraphA.degree a :=
    P.two_le_degree_undirHorizGraphA_of_four_le_card_right hfull heo hB4 hml
  have hdeg2 := two_le_card_degree_eq_two_of_six_le_egirth_of_card_le_thirteen hA6 hA13 h6 hmin
  let F₂ : Finset A := Finset.univ.filter fun a ↦ P.undirHorizGraphA.degree a = 2
  have hF₂ : 2 ≤ F₂.card := by convert hdeg2
  obtain ⟨a₀, hdeg_a₀, htwo_a₀⟩ : ∃ a₀ : A, P.undirHorizGraphA.degree a₀ = 2 ∧
      ∀ b : B, ∃ C ∈ P.cells, C.card = 2 ∧ (a₀, b) ∈ C := by
    rcases P.isEvenOrOdd_iff.mp heo with heven | hodd
    · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < F₂.card)
      exact ⟨a₀, (Finset.mem_filter.mp ha₀).2, fun b ↦
        let ⟨C, hC, hmem⟩ := P.isFullPartition_iff.mp hfull (a₀, b)
        ⟨C, hC, P.isEven_iff.mp heven C hC, hmem⟩⟩
    · obtain ⟨⟨C₀, ⟨_, hc₀⟩, huniq⟩, hcards⟩ := P.isOdd_iff.mp hodd
      obtain ⟨⟨a', _⟩, hC₀_eq⟩ := Finset.card_eq_one.mp hc₀
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by
        have := Finset.pred_card_le_card_erase (s := F₂) (a := a'); omega : 0 < (F₂.erase a').card)
      rcases Finset.mem_erase.mp ha₀ with ⟨ha₀_ne, ha₀_fil⟩
      exact ⟨a₀, (Finset.mem_filter.mp ha₀_fil).2, fun b ↦
        let ⟨C, hC, hmem⟩ := P.isFullPartition_iff.mp hfull (a₀, b)
        ⟨C, hC, (hcards C hC).resolve_left fun h1 ↦ ha₀_ne (congrArg Prod.fst
          (Finset.mem_singleton.mp (hC₀_eq ▸ huniq C ⟨hC, h1⟩ ▸ hmem))), hmem⟩⟩
  have hcardN : (P.undirHorizGraphA.neighborFinset a₀).card = 2 := by
    rw [P.undirHorizGraphA.card_neighborFinset_eq_degree, hdeg_a₀]
  obtain ⟨a₁, a₂, ha₁₂, hN_eq⟩ := Finset.card_eq_two.mp hcardN
  have hadj₁ :=
    (P.undirHorizGraphA.mem_neighborFinset a₀ a₁).mp (hN_eq ▸ Finset.mem_insert_self a₁ _)
  have hadj₂ := (P.undirHorizGraphA.mem_neighborFinset a₀ a₂).mp
    (hN_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
  exact ⟨a₁, a₂, three_mul_degree_add_le_two_mul_card h6 hmin ha₁₂ hadj₁ hadj₂,
    P.card_right_le_of_degree_eq_two_of_three_le_halfGirth hfull heo hnf hml htwo_a₀
      ha₁₂ hadj₁ hadj₂ hdeg_a₀⟩

private lemma not_isCounterexample_of_six_to_thirteen {P : ProductSubstructure A B}
    (hA6 : 6 ≤ Fintype.card A) (hA13 : Fintype.card A ≤ 13) (hB4 : 4 ≤ Fintype.card B)
    (habs : ∀ dsum : ℕ, 3 * dsum ≤ 2 * Fintype.card A →
      Fintype.card B ≤ max 4 (dsum + 1) → False) :
    ¬ P.IsCounterexampleStructure := by
  classical
  rintro hP
  rcases P.isCounterexampleStructure_iff.mp hP with ⟨hfull, heo, hval⟩
  have hcard : 2 ≤ Fintype.card A * Fintype.card B :=
    le_trans (by decide : 2 ≤ 6 * 4) (Nat.mul_le_mul hA6 hB4)
  obtain ⟨O, hnf, hg63⟩ := (P.isValid_iff_exists_hasGirthPair_six_three hcard hfull heo).mp hval
  obtain ⟨_, _, hsum, hB_le⟩ := six_three_deg_two_bounds hA6 hA13 hB4 hfull heo hnf hg63
  exact habs _ hsum hB_le

/-- No counterexample product structure exists when `Fintype.card A ∈ {6, 7}` and
`6 ≤ Fintype.card B`. -/
theorem not_isCounterexampleStructure_of_card_left_eq_six_or_seven
    (hA : Fintype.card A = 6 ∨ Fintype.card A = 7) (hB : 6 ≤ Fintype.card B)
    (P : ProductSubstructure A B) :
    ¬ P.IsCounterexampleStructure :=
  not_isCounterexample_of_six_to_thirteen (P := P) (by omega) (by omega) (by omega)
    fun _ _ _ ↦ by omega

/-- No counterexample product structure exists when `6 ≤ Fintype.card A` and
`Fintype.card B ∈ {6, 7}`. -/
theorem not_isCounterexampleStructure_of_card_right_eq_six_or_seven
    (hA : 6 ≤ Fintype.card A) (hB : Fintype.card B = 6 ∨ Fintype.card B = 7)
    (P : ProductSubstructure A B) :
    ¬ P.IsCounterexampleStructure :=
  mt P.isCounterexampleStructure_transpose_iff.mpr
    (not_isCounterexampleStructure_of_card_left_eq_six_or_seven hB hA P.transpose)

/-- No counterexample product structure exists when `8 ≤ Fintype.card A ≤ 13` and
`Fintype.card A ≤ Fintype.card B`. -/
theorem not_isCounterexampleStructure_of_card_left_of_eight_le_le_thirteen
    (hA8 : 8 ≤ Fintype.card A) (hA13 : Fintype.card A ≤ 13)
    (hAB : Fintype.card A ≤ Fintype.card B) (P : ProductSubstructure A B) :
    ¬ P.IsCounterexampleStructure :=
  not_isCounterexample_of_six_to_thirteen (P := P) (by omega) hA13 (by omega)
    fun _ _ _ ↦ by omega

/-- No counterexample product structure exists when `8 ≤ Fintype.card B ≤ 13` and
`Fintype.card B ≤ Fintype.card A`. -/
theorem not_isCounterexampleStructure_of_card_right_of_eight_le_le_thirteen
    (hB8 : 8 ≤ Fintype.card B) (hB13 : Fintype.card B ≤ 13)
    (hBA : Fintype.card B ≤ Fintype.card A) (P : ProductSubstructure A B) :
    ¬ P.IsCounterexampleStructure :=
  mt P.isCounterexampleStructure_transpose_iff.mpr
    (not_isCounterexampleStructure_of_card_left_of_eight_le_le_thirteen hB8 hB13 hBA P.transpose)

/-- No counterexample product structure exists when `Fintype.card A ≤ 13` and
`2 ≤ Fintype.card A * Fintype.card B`. -/
theorem not_isCounterexampleStructure_of_card_left_le_thirteen
    (hA : Fintype.card A ≤ 13) (hcard : 2 ≤ Fintype.card A * Fintype.card B)
    (P : ProductSubstructure A B) :
    ¬ P.IsCounterexampleStructure := by
  have hA1 : 1 ≤ Fintype.card A := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hcard
  have hB1 : 1 ≤ Fintype.card B := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hcard
  by_cases hA5 : Fintype.card A ≤ 5
  · rcases eq_or_lt_of_le hA1 with hAeq1 | hA2
    · exact fun hP ↦ P.not_isFullPartition_and_isEvenOrOdd_of_card_left_eq_one hAeq1.symm
        (by rw [← hAeq1, one_mul] at hcard; exact hcard)
        ⟨(P.isCounterexampleStructure_iff.mp hP).1, (P.isCounterexampleStructure_iff.mp hP).2.1⟩
    · exact P.not_isCounterexampleStructure_of_card_left_le_five hA2 hA5 hB1
  · by_cases hB5 : Fintype.card B ≤ 5
    · rcases eq_or_lt_of_le hB1 with hBeq1 | hB2
      · exact fun hP ↦ P.not_isFullPartition_and_isEvenOrOdd_of_card_right_eq_one
          (by rw [← hBeq1, mul_one] at hcard; exact hcard) hBeq1.symm
          ⟨(P.isCounterexampleStructure_iff.mp hP).1, (P.isCounterexampleStructure_iff.mp hP).2.1⟩
      · exact P.not_isCounterexampleStructure_of_card_right_le_five hA1 hB2 hB5
    · by_cases hA7 : Fintype.card A = 6 ∨ Fintype.card A = 7
      · exact P.not_isCounterexampleStructure_of_card_left_eq_six_or_seven hA7 (by omega)
      · by_cases hB7 : Fintype.card B = 6 ∨ Fintype.card B = 7
        · exact P.not_isCounterexampleStructure_of_card_right_eq_six_or_seven (by omega) hB7
        · by_cases hAB : Fintype.card A ≤ Fintype.card B
          · exact P.not_isCounterexampleStructure_of_card_left_of_eight_le_le_thirteen
              (by omega) hA hAB
          · exact P.not_isCounterexampleStructure_of_card_right_of_eight_le_le_thirteen
              (by omega) (by omega) (by omega)

/-- No counterexample product structure exists when `Fintype.card B ≤ 13` and
`2 ≤ Fintype.card A * Fintype.card B`. -/
theorem not_isCounterexampleStructure_of_card_right_le_thirteen
    (hB : Fintype.card B ≤ 13) (hcard : 2 ≤ Fintype.card A * Fintype.card B)
    (P : ProductSubstructure A B) :
    ¬ P.IsCounterexampleStructure :=
  mt P.isCounterexampleStructure_transpose_iff.mpr
    (not_isCounterexampleStructure_of_card_left_le_thirteen hB (by rwa [mul_comm]) P.transpose)

end CounterexampleThirteen
end ProductSubstructure

section MainComputerAssisted

/-- Every cell `(m, n)` with `2 ≤ m * n` in Table 2 (`table:4-4`) admits no full even-or-odd
product structure with a fold-free orientation achieving girth pair `(4, 4)`. -/
theorem table44_not_exists_of_satisfiesT2 {m n : ℕ} (hmn : 2 ≤ m * n) :
    ¬ ∃ P : ProductSubstructure (Fin m) (Fin n),
      P.IsFullPartition ∧ P.IsEvenOrOdd ∧
        ∃ O : P.Orientation, O.HasNoFold ∧ O.HasGirthPair 4 4 :=
  fun ⟨_, hfull, heo, O, hnf, hg⟩ ↦
    O.not_hasGirthPair_four_four (by simpa using hmn) hfull heo hnf hg

/-- No counterexample of type `(m, n)` exists when `m ∈ {6, 7}` and `6 ≤ n`. -/
theorem not_hasCounterexampleOfType_of_six_or_seven {m n : ℕ} (hm : m = 6 ∨ m = 7) (hn : 6 ≤ n) :
    ¬ HasCounterexampleOfType m n := fun h ↦
  let ⟨P, hP⟩ := hasCounterexampleOfType_iff.mp h
  P.not_isCounterexampleStructure_of_card_left_eq_six_or_seven
    (by simpa using hm) (by simpa using hn) hP

/-- No counterexample of type `(m, n)` exists when `8 ≤ m ≤ 13` and `m ≤ n`. -/
theorem not_hasCounterexampleOfType_of_eight_le_le_thirteen {m n : ℕ} (hm8 : 8 ≤ m)
    (hm13 : m ≤ 13) (hmn : m ≤ n) :
    ¬ HasCounterexampleOfType m n := fun h ↦
  let ⟨P, hP⟩ := hasCounterexampleOfType_iff.mp h
  P.not_isCounterexampleStructure_of_card_left_of_eight_le_le_thirteen
    (by simpa using hm8) (by simpa using hm13) (by simpa using hmn) hP

/-- General nonexistence up to `13`: for every `m ≤ 13` and every `n : ℕ` satisfying `2 ≤ m * n`,
there are no counterexamples of type `(m, n)` or `(n, m)`. -/
theorem not_hasCounterexampleOfType_of_le_thirteen {m n : ℕ} (hm : m ≤ 13) (hmn : 2 ≤ m * n) :
    ¬ HasCounterexampleOfType m n ∧ ¬ HasCounterexampleOfType n m :=
  have h1 : ¬ HasCounterexampleOfType m n := fun h ↦
    let ⟨P, hP⟩ := hasCounterexampleOfType_iff.mp h
    P.not_isCounterexampleStructure_of_card_left_le_thirteen
      (by simpa using hm) (by simpa using hmn) hP
  ⟨h1, mt (hasCounterexampleOfType_comm n m).mp h1⟩

/-- Theorem `thm:computer_assisted`: for all positive integers `m, n` with `2 ≤ m * n` satisfying
either `m ≤ 13 ∧ n ≤ 13` or `(m = 6 ∨ m = 7) ∧ n ≤ 200`, there are no counterexamples of type
`(m, n)` or `(n, m)`. -/
theorem not_hasCounterexampleOfType_computer_assisted {m n : ℕ} (hmn : 2 ≤ m * n)
    (hcase : (m ≤ 13 ∧ n ≤ 13) ∨ ((m = 6 ∨ m = 7) ∧ n ≤ 200)) :
    ¬ HasCounterexampleOfType m n ∧ ¬ HasCounterexampleOfType n m := by
  rcases hcase with ⟨hm13, _⟩ | ⟨hm67, _⟩
  exacts [not_hasCounterexampleOfType_of_le_thirteen hm13 hmn,
    not_hasCounterexampleOfType_of_le_thirteen (by omega) hmn]

/-- Table 1 (`table:3-3`) `(4, 4)` witness: `exampleTaiko4x4` is a full even product structure on
`Fin 4 × Fin 4` satisfying `SatisfiesT2`, `HasNoPattern`, and girth pair `(3, 3)`, while failing
`IsValid`. -/
theorem table33_witness_4x4 :
    ∃ P : ProductSubstructure (Fin 4) (Fin 4),
      P.IsFullPartition ∧ P.IsEven ∧ P.SatisfiesT2 ∧ ¬ P.IsValid ∧
        ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasGirthPair 3 3 :=
  ⟨exampleTaiko4x4, isFullPartition_exampleTaiko4x4, isEven_exampleTaiko4x4,
    satisfiesT2_exampleTaiko4x4, not_isValid_exampleTaiko4x4, exampleTaiko4x4Orientation,
    hasNoFold_exampleTaiko4x4Orientation, hasNoPattern_exampleTaiko4x4Orientation,
    hasGirthPair_exampleTaiko4x4Orientation⟩

private lemma table33_not_isValid_of_le_thirteen {m n : ℕ} (hm : m ≤ 13) (hmn : 2 ≤ m * n)
    {P : ProductSubstructure (Fin m) (Fin n)} (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) : ¬ P.IsValid := fun hval ↦
  P.not_isCounterexampleStructure_of_card_left_le_thirteen (by simpa using hm)
    (by simpa using hmn) (P.isCounterexampleStructure_iff.mpr ⟨hfull, heo, hval⟩)

private lemma table33_with_invalid {m n : ℕ} (hm : m ≤ 13) (hmn : 2 ≤ m * n)
    (h : ∃ P : ProductSubstructure (Fin m) (Fin n),
      P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.SatisfiesT2 ∧
        ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasGirthPair 3 3) :
    ∃ P : ProductSubstructure (Fin m) (Fin n),
      P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.SatisfiesT2 ∧ ¬ P.IsValid ∧
        ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasGirthPair 3 3 := by
  rcases h with ⟨P, hfull, heo, ht2, O, hnf, hnp, hgp⟩
  exact ⟨P, hfull, heo, ht2, table33_not_isValid_of_le_thirteen hm hmn hfull heo, O, hnf, hnp, hgp⟩

private lemma table33_transpose_of_base {m n : ℕ} (hn : n ≤ 13) (hmn : 2 ≤ m * n)
    (h : ∃ P : ProductSubstructure (Fin m) (Fin n),
      P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.SatisfiesT2 ∧
        ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasGirthPair 3 3) :
    ∃ P : ProductSubstructure (Fin n) (Fin m),
      P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.SatisfiesT2 ∧ ¬ P.IsValid ∧
        ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasGirthPair 3 3 := by
  rcases h with ⟨P, hfull, heo, _, O, hnf, _, hgp⟩
  have hfull' : P.transpose.IsFullPartition :=
    ProductSubstructure.isFullPartition_transpose_iff.mpr hfull
  have heo' : P.transpose.IsEvenOrOdd :=
    ProductSubstructure.isEvenOrOdd_transpose_iff.mpr heo
  have hnf' : O.transpose.HasNoFold := O.hasNoFold_transpose_iff.mpr hnf
  have hgp' : O.transpose.HasGirthPair 3 3 := (O.hasGirthPair_transpose_iff 3 3).mpr hgp
  have hnp' : O.transpose.HasNoPattern :=
    hnf'.hasNoPattern_iff_three_le_halfGirth.mpr hgp'.2
  have hinvalid : ¬ P.transpose.IsValid :=
    table33_not_isValid_of_le_thirteen hn (by rwa [mul_comm]) hfull' heo'
  exact ⟨P.transpose, hfull', heo', ⟨O.transpose, hnf'⟩, hinvalid, O.transpose, hnf', hnp', hgp'⟩

/-- All 17 green `(m, n)` pairs in Table 1 (`table:3-3`, `main.tex:1775--1849`) admitting
full even-or-odd product structures satisfying `T₁`--`T₃` with girth pair `(3, 3)`. -/
def table1GreenPairs : List (ℕ × ℕ) :=
  [(4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9),
   (5, 4), (5, 5), (5, 6), (5, 7),
   (6, 4), (6, 5), (6, 6),
   (7, 4), (7, 5),
   (8, 4), (9, 4)]

lemma table1GreenPairs_def :
    table1GreenPairs =
      [(4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9),
       (5, 4), (5, 5), (5, 6), (5, 7),
       (6, 4), (6, 5), (6, 6),
       (7, 4), (7, 5),
       (8, 4), (9, 4)] := by rfl

/-- Complete witness theorem for Table 1 (`table:3-3`): every one of the 17 green pairs `(m, n)`
in `table1GreenPairs` admits a full even-or-odd product structure on `Fin m × Fin n` satisfying
`SatisfiesT2`, `HasNoPattern`, and girth pair `(3, 3)` while failing `IsValid`. -/
theorem table33_witness_all :
    ∀ p ∈ table1GreenPairs,
      ∃ P : ProductSubstructure (Fin p.1) (Fin p.2),
        P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.SatisfiesT2 ∧ ¬ P.IsValid ∧
          ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasGirthPair 3 3 := by
  intro p hp
  simp only [table1GreenPairs_def, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  · rcases table33_witness_4x4 with ⟨P, hfull, heven, ht2, hinvalid, O, hnf, hnp, hgp⟩
    exact ⟨P, hfull, P.isEvenOrOdd_iff.mpr (.inl heven), ht2, hinvalid, O, hnf, hnp, hgp⟩
  · exact table33_with_invalid (by decide) (by decide) table33_witness_4x5
  · exact table33_with_invalid (by decide) (by decide) table33_witness_4x6
  · exact table33_with_invalid (by decide) (by decide) table33_witness_4x7
  · exact table33_with_invalid (by decide) (by decide) table33_witness_4x8
  · exact table33_with_invalid (by decide) (by decide) table33_witness_4x9
  · exact table33_transpose_of_base (by decide) (by decide) table33_witness_4x5
  · exact table33_with_invalid (by decide) (by decide) table33_witness_5x5
  · exact table33_with_invalid (by decide) (by decide) table33_witness_5x6
  · exact table33_with_invalid (by decide) (by decide) table33_witness_5x7
  · exact table33_transpose_of_base (by decide) (by decide) table33_witness_4x6
  · exact table33_transpose_of_base (by decide) (by decide) table33_witness_5x6
  · exact table33_with_invalid (by decide) (by decide) table33_witness_6x6
  · exact table33_transpose_of_base (by decide) (by decide) table33_witness_4x7
  · exact table33_transpose_of_base (by decide) (by decide) table33_witness_5x7
  · exact table33_transpose_of_base (by decide) (by decide) table33_witness_4x8
  · exact table33_transpose_of_base (by decide) (by decide) table33_witness_4x9

end MainComputerAssisted

end Papers.arxiv_2501_07646
