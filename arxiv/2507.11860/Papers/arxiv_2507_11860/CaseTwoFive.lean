module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqing Liu, Tian Xie, Qin Zhao, "Planar
   Turán number of quasi-double stars", arXiv:2507.11860, https://arxiv.org/abs/2507.11860v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11860.Defs

import Papers.arxiv_2507_11860.Preliminaries

/-!
# Subsection 3.3: Planar Turán Upper Bound for $W_{2,5}$

Formalizes Subsection 3.3 (`h = 2, k = 5`) of `arxiv:2507.11860v1`, establishing the inductive
step `e(G) ≤ (17 / 6) * n` for topologically planar $W_{2,5}$-free graphs with `3 ≤ δ(G)` and
`Δ(G) ≤ 7`:
1. Elimination of vertices of degree `7` via `N[x] ∪ N₂(x)` (`d=6`).
2. Cauchy–Schwarz elimination when `d(x) + d(y) ≤ 11` for all `xy ∈ E(G)` (`xy=12`).
3. Claim 3 (`fact-2`) bounding private-neighborhood cross-edges around a `6`-`6` edge `xy`, and
   Equation `(10)` eliminating `|S_{xy}| ≤ 1`.
4. Definitions of the second shell $S' = (N_2(x) \cup N_2(y)) \setminus S[xy]$ and degree-$4$
   subset $S'_4$, together with Claim 4 (`fact-n`, parts `(i)`–`(v)`).
5. Claim 5 (`fact-s251`) proving `d(v) ≤ 4` on $S'$ and `|S'_4| ≤ |S_y|`, and Claim 6
   (`fact-s252`) proving `|S'| ≤ 12 - (3 / 2) * |S_y|`.
6. Final assembly `ncard_edgeSet_le_of_two_five` proving `e(G) ≤ (17 / 6) * n`.

## Main declarations

* `ncard_edgeSet_le_of_deg_eq_seven` (Subsection 3.3 degree-`7` reduction to Assumption `d=6`).
* `ncard_edgeSet_le_of_adj_deg_sum_le_eleven` (Cauchy–Schwarz reduction to Assumption `xy=12`).
* `privateNeigh_inter_card_le_one`, `card_betweenEdgeFinset_privateNeigh_le` (Claim 3 `fact-2`).
* `ncard_edgeSet_le_of_commonNeigh_card_le_one` (Equation `(10)`, `|S_{xy}| ≤ 1`).
* `secondShellFinset`, `secondShellFinset_def`, `mem_secondShellFinset`,
  `mem_secondShellFinset_iff`, `secondShellDegFour`, `secondShellDegFour_def`,
  `mem_secondShellDegFour`.
* `secondShell_commonNeigh_card_le_two`, `secondShell_compl_card_le_one`,
  `secondShell_privateNeigh_card_ge_two_of_commonNeigh_empty`,
  `secondShell_privateNeigh_card_eq_one_of_commonNeigh_card_eq_one`,
  `secondShell_privateNeigh_card_le_one`, `secondShell_neighbor_bounds` (Claim 4 `fact-n`).
* `secondShell_degree_le_four_and_card_degFour_le` (Claim 5 `fact-s251`).
* `two_mul_card_secondShell_add_three_mul_le`, `card_secondShellFinset_le` (Claim 6 `fact-s252`).
* `ncard_edgeSet_le_of_two_five` (Subsection 3.3 main upper bound `e(G) ≤ (17 / 6) * n`).

## Source correspondence

* `quasi-DS-submit.tex` Subsection 3.3, lines 491–744:
  Assumptions `d=6` (L495–500) and `xy=12` (L502–506), Claim 3 `fact-2` (L511–519),
  Equation `(10)` (L521–529), Claim 4 `fact-n` (L531–560), Claim 5 `fact-s251` (L563–585),
  Claim 6 `fact-s252` (L710–728), and final calculation (L731–744).

## Formalization Notes

* Unconditional small-`n` handling (L495, L526, L735): the source assumes `|C| ≤ n` via `n ≥ 36`;
  here `S ⊆ Finset.univ` gives `|S| ≤ n` automatically and `S.Nonempty` makes `|V \ S| < n` even
  when `S = Finset.univ`.
* Claim 5 (`fact-s251`, L584): cases `(11)` and `(12)` can coexist in $S'_4$; proved uniformly by
  showing `2 ≤ |N(v) ∩ S_x| + |N(v) ∩ S_y|` for every `v ∈ S'_4` and double-counting via Claim 3.
* Claim 6 (`fact-s252`, L723, L727): L723 misquotes Claim 4(iii) with `"and"` instead of `"or"`,
  and L727 writes `5 - |S_{xy}|` for `|S_{xy}| = 5 - |S_y|`; proved uniformly by double-counting
  `S'_0 ∪ S'_1` against `S_x` and `S_y` (`|S'_0| + |S'_1| ≤ |S_y|`) together with
  `|S'_1| + 2|S'_2| ≤ 4|S_{xy}|`.
* Final edge decomposition (L735): internal edges of $G[S']$ are included by bounding
  `betweenEdgeFinset G S' Finset.univ` via `∑_{v ∈ S'} d(v) ≤ 3|S'| + |S'_4|`.
-/

public section

namespace Papers.arxiv_2507_11860

open SimpleGraph Finset

universe u

section Helpers

private lemma induce_compl_edgeSet_le_of_nonempty {V : Type u} [Fintype V]
    {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar 2 5).Free G)
    (hIH : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
      (quasiDoubleStar 2 5).Free H →
      (H.edgeSet.ncard : ℝ) ≤ (17 / 6 : ℝ) * (Fintype.card W : ℝ))
    {S : Finset V} (hS : S.Nonempty) :
    ((G.induce ((S : Set V)ᶜ)).edgeSet.ncard : ℝ) ≤
      (17 / 6 : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) := by
  classical
  obtain ⟨x, hxS⟩ := hS
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨x, hxS⟩
  have hcard : Fintype.card ↥((S : Set V)ᶜ) = Fintype.card V - S.card := by
    rw [← Nat.card_eq_fintype_card, natCard_compl_finset]
  have hlt : Fintype.card ↥((S : Set V)ᶜ) < Fintype.card V := by
    rw [hcard]
    exact Nat.sub_lt hn_pos hS_pos
  have hbd := hIH (G.induce ((S : Set V)ᶜ)) hlt
    (hpl.induce ((S : Set V)ᶜ)) (free_induce G hfree ((S : Set V)ᶜ))
  rwa [hcard] at hbd

private lemma sum_card_neighborFinset_inter_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ u ∈ A, (G.neighborFinset u ∩ B).card = ∑ v ∈ B, (G.neighborFinset v ∩ A).card := by
  have hrew : ∀ (X Y : Finset V),
      ∑ u ∈ X, (G.neighborFinset u ∩ Y).card =
        ∑ u ∈ X, ∑ v ∈ Y, if G.Adj u v then 1 else 0 := by
    intro X Y
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hflt : G.neighborFinset u ∩ Y = Y.filter fun v ↦ G.Adj u v := by
      ext v
      simp [mem_neighborFinset, and_comm]
    rw [hflt, Finset.card_filter]
  rw [hrew A B, hrew B A, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  simp [G.adj_comm]

private lemma edgeNeighUnion_comm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) :
    edgeNeighUnion G x y = edgeNeighUnion G y x := by
  ext v
  simp only [mem_edgeNeighUnion]
  constructor
  · rintro (rfl | hxv | hyv)
    · exact Or.inr (Or.inl hxy.symm)
    · by_cases hvy : v = y
      · exact Or.inl hvy
      · exact Or.inr (Or.inr hxv)
    · exact Or.inr (Or.inl hyv)
  · rintro (rfl | hyv | hxv)
    · exact Or.inr (Or.inl hxy)
    · by_cases hvx : v = x
      · exact Or.inl hvx
      · exact Or.inr (Or.inr hyv)
    · exact Or.inr (Or.inl hxv)

private lemma card_neighborFinset_sdiff_closedNeigh_le_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (quasiDoubleStar 2 5).Free G) {z v : V}
    (hz : 6 ≤ G.degree z) (hv : v ∉ closedNeighFinset G z)
    (hcomm : (G.neighborFinset v ∩ G.neighborFinset z).Nonempty) :
    (G.neighborFinset v \ closedNeighFinset G z).card ≤ 1 := by
  by_contra hlt
  have hL_card : 2 ≤ (G.neighborFinset v \ closedNeighFinset G z).card := by omega
  obtain ⟨u, hu⟩ := hcomm
  have huv : G.Adj v u := (mem_neighborFinset G v u).mp (Finset.mem_inter.mp hu).1
  have hzu : G.Adj z u := (mem_neighborFinset G z u).mp (Finset.mem_inter.mp hu).2
  have hvz : v ≠ z := fun hEq ↦ hv ((mem_closedNeighFinset G).mpr (Or.inl hEq))
  have hnzv : ¬ G.Adj z v := fun hadj ↦ hv ((mem_closedNeighFinset G).mpr (Or.inr hadj))
  let L : Finset V := G.neighborFinset v \ closedNeighFinset G z
  let R : Finset V := (G.neighborFinset z).erase u
  have hu_mem_z : u ∈ G.neighborFinset z := (Finset.mem_inter.mp hu).2
  have hR_card : 5 ≤ R.card := by
    rw [Finset.card_erase_of_mem hu_mem_z, card_neighborFinset_eq_degree]
    omega
  have hL_sub : L ⊆ G.neighborFinset v := Finset.sdiff_subset
  have hR_sub : R ⊆ G.neighborFinset z := Finset.erase_subset u _
  have huL : u ∉ L := fun hm ↦
    (Finset.mem_sdiff.mp hm).2 ((mem_closedNeighFinset G).mpr (Or.inr hzu))
  have hzL : z ∉ L := fun hm ↦
    (Finset.mem_sdiff.mp hm).2 ((mem_closedNeighFinset G).mpr (Or.inl rfl))
  have hvR : v ∉ R := fun hm ↦ hnzv ((mem_neighborFinset G z v).mp (hR_sub hm))
  have huR : u ∉ R := Finset.notMem_erase u _
  have hLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro w hwL hwR
    exact (Finset.mem_sdiff.mp hwL).2
      ((mem_closedNeighFinset G).mpr (Or.inr ((mem_neighborFinset G z w).mp (hR_sub hwR))))
  exact (quasiDoubleStar_not_free_of_parts huv hzu.symm hvz hL_sub hR_sub
    hL_card hR_card huL hzL hvR huR hLR) hfree

end Helpers

section Reductions

/-- **Subsection 3.3 degree-`7` elimination (`d=6`)**: if `G` is planar $W_{2,5}$-free with
`3 ≤ δ(G)`, `Δ(G) ≤ 7`, and a vertex `x` of degree `7`, then `e(G) ≤ (17 / 6) * n`. -/
theorem ncard_edgeSet_le_of_deg_eq_seven {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar 2 5).Free G)
    (hmin3 : ∀ v, 3 ≤ G.degree v) (hmax7 : ∀ v, G.degree v ≤ 7)
    (hIH : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
      (quasiDoubleStar 2 5).Free H →
      (H.edgeSet.ncard : ℝ) ≤ (17 / 6 : ℝ) * (Fintype.card W : ℝ))
    (hdeg7 : ∃ x, G.degree x = 7) :
    (G.edgeSet.ncard : ℝ) ≤ (17 / 6 : ℝ) * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨x, hx7⟩ := hdeg7
  let C : Finset V := closedNeighFinset G x ∪ secondNeighFinset G x
  have hh1 : 1 ≤ 2 := by omega
  have hx_ge : 2 + 5 ≤ G.degree x := by omega
  have hclosed : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C :=
    closed_closedNeigh_union_secondNeigh hh1 hfree hmin3 hx_ge
  have hlow : 3 * (secondNeighFinset G x).card ≤
      ∑ u ∈ secondNeighFinset G x, (G.neighborFinset u ∩ G.neighborFinset x).card := by
    calc 3 * (secondNeighFinset G x).card
        = ∑ _u ∈ secondNeighFinset G x, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ u ∈ secondNeighFinset G x, (G.neighborFinset u ∩ G.neighborFinset x).card := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hsub := neighborFinset_subset_of_mem_secondNeigh hh1 hfree hmin3 hx_ge hu
          rw [Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree]
          exact hmin3 u
  have hhigh : ∑ w ∈ G.neighborFinset x,
      (G.neighborFinset w ∩ secondNeighFinset G x).card ≤ 42 := by
    have heach : ∀ w ∈ G.neighborFinset x,
        (G.neighborFinset w ∩ secondNeighFinset G x).card ≤ 6 := by
      intro w hw
      have hwx : x ∈ G.neighborFinset w :=
        (mem_neighborFinset G w x).mpr ((mem_neighborFinset G x w).mp hw).symm
      have hsub : G.neighborFinset w ∩ secondNeighFinset G x ⊆
          (G.neighborFinset w).erase x := by
        intro u hu
        obtain ⟨huw, hu2⟩ := Finset.mem_inter.mp hu
        exact Finset.mem_erase.mpr ⟨((mem_secondNeighFinset_iff G).mp hu2).1, huw⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hwx, card_neighborFinset_eq_degree] at hle
      have := hmax7 w
      omega
    calc ∑ w ∈ G.neighborFinset x, (G.neighborFinset w ∩ secondNeighFinset G x).card
        ≤ ∑ _w ∈ G.neighborFinset x, 6 := Finset.sum_le_sum heach
      _ = G.degree x * 6 := by simp [card_neighborFinset_eq_degree]
      _ = 42 := by omega
  have hN2_le : (secondNeighFinset G x).card ≤ 14 := by
    rw [sum_card_neighborFinset_inter_comm] at hlow
    omega
  have hC_card : C.card = 8 + (secondNeighFinset G x).card := by
    dsimp [C]
    rw [Finset.card_union_of_disjoint (disjoint_closedNeighFinset_secondNeighFinset G x),
      card_closedNeighFinset, hx7]
  have hC_nonempty : C.Nonempty :=
    ⟨x, Finset.mem_union_left _ ((mem_closedNeighFinset G).mpr (Or.inl rfl))⟩
  have hrest := induce_compl_edgeSet_le_of_nonempty hpl hfree hIH hC_nonempty
  have hC_bd : (C.card : ℝ) ≤ 6 / (3 - (17 / 6 : ℝ)) := by
    have h22 : (C.card : ℝ) ≤ 22 := by exact_mod_cast (by omega : C.card ≤ 22)
    linarith
  exact ncard_edgeSet_le_of_closed_component hpl hclosed (by omega) (by norm_num) hrest hC_bd

/-- **Subsection 3.3 Cauchy–Schwarz reduction (`xy=12`)**: if `d(x) + d(y) ≤ 11` for every edge
`xy` of `G`, then `e(G) ≤ (11 / 4) * n`. -/
theorem ncard_edgeSet_le_of_adj_deg_sum_le_eleven {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hsum : ∀ x y, G.Adj x y → G.degree x + G.degree y ≤ 11) :
    (G.edgeSet.ncard : ℝ) ≤ (11 / 4 : ℝ) * (Fintype.card V : ℝ) := by
  classical
  have hsq1 : ∑ x : V, ∑ _y ∈ G.neighborFinset x, G.degree x = ∑ x : V, G.degree x ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul, sq]
  have hsq2 : ∑ x : V, ∑ y ∈ G.neighborFinset x, G.degree y = ∑ y : V, G.degree y ^ 2 := by
    have hflt : ∀ x : V,
        ∑ y ∈ G.neighborFinset x, G.degree y =
          ∑ y : V, if G.Adj x y then G.degree y else 0 := by
      intro x
      rw [← Finset.sum_filter]
      congr 1
      ext y
      simp [mem_neighborFinset]
    simp_rw [hflt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcomm : (∑ x : V, if G.Adj x y then G.degree y else 0) =
        ∑ x : V, if G.Adj y x then G.degree y else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by simp [G.adj_comm]
    rw [hcomm, ← Finset.sum_filter]
    have hflt2 : (Finset.univ.filter fun x ↦ G.Adj y x) = G.neighborFinset y := by
      ext x
      simp [mem_neighborFinset]
    rw [hflt2, Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul, sq]
  have hdeg_sq_le : 2 * ∑ x : V, G.degree x ^ 2 ≤ 22 * G.edgeFinset.card := by
    calc 2 * ∑ x : V, G.degree x ^ 2
        = (∑ x : V, G.degree x ^ 2) + (∑ y : V, G.degree y ^ 2) := Nat.two_mul _
      _ = (∑ x : V, ∑ _y ∈ G.neighborFinset x, G.degree x) +
            (∑ x : V, ∑ y ∈ G.neighborFinset x, G.degree y) := by rw [hsq1, hsq2]
      _ = ∑ x : V, ∑ y ∈ G.neighborFinset x, (G.degree x + G.degree y) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_add_distrib).symm
      _ ≤ ∑ x : V, ∑ _y ∈ G.neighborFinset x, 11 :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y hy ↦
              hsum x y ((mem_neighborFinset G x y).mp hy)
      _ = (∑ x : V, G.degree x) * 11 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul]
      _ = 22 * G.edgeFinset.card := by
            rw [G.sum_degrees_eq_twice_card_edges]
            ring
  let d : V → ℝ := fun x ↦ (G.degree x : ℝ)
  let n : ℝ := (Fintype.card V : ℝ)
  let S1 : ℝ := ∑ x : V, d x
  let S2 : ℝ := ∑ x : V, d x ^ 2
  have hcs : S1 ^ 2 ≤ n * S2 := by
    have hnn : 0 ≤ ∑ x : V, ∑ y : V, (d x - d y) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hinner : ∀ x : V,
        ∑ y : V, (d x - d y) ^ 2 = n * d x ^ 2 - 2 * d x * S1 + S2 := by
      intro x
      have hexp : ∀ y : V, (d x - d y) ^ 2 = (d x ^ 2 - 2 * d x * d y) + d y ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rfl
    have houter : ∑ x : V, (n * d x ^ 2 - 2 * d x * S1 + S2) = 2 * n * S2 - 2 * S1 ^ 2 := by
      have hexp2 : ∀ x : V,
          n * d x ^ 2 - 2 * d x * S1 + S2 = (n * d x ^ 2 - d x * (2 * S1)) + S2 :=
        fun _ ↦ by ring
      simp_rw [hexp2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [S1, S2, n]
      ring
    simp_rw [hinner] at hnn
    rw [houter] at hnn
    linarith
  have hS1 : S1 = 2 * (G.edgeFinset.card : ℝ) := by
    dsimp [S1, d]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hS2 : S2 ≤ 11 * (G.edgeFinset.card : ℝ) := by
    have h2 : 2 * S2 ≤ 22 * (G.edgeFinset.card : ℝ) := by
      dsimp [S2, d]
      exact_mod_cast hdeg_sq_le
    linarith
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  rw [ncard_edgeSet_eq_card_edgeFinset]
  by_cases he : G.edgeFinset.card = 0
  · rw [he, Nat.cast_zero]
    positivity
  · have he_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
    have h4 : 4 * (G.edgeFinset.card : ℝ) ^ 2 ≤ 11 * n * (G.edgeFinset.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hS2 hn_nn
      rw [hS1] at hcs
      nlinarith
    nlinarith

end Reductions

section ClaimThreeAndEqTen

private lemma leftPrivateNeigh_inter_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (quasiDoubleStar 2 5).Free G) {x y : V}
    (hxy : G.Adj x y) (hy : 6 ≤ G.degree y) :
    ∀ u ∈ leftPrivateNeigh G x y,
      (G.neighborFinset u ∩ (leftPrivateNeigh G x y ∪ (edgeNeighUnion G x y)ᶜ)).card ≤ 1 := by
  intro u hu
  obtain ⟨hxu, huy, hnyu⟩ := (mem_leftPrivateNeigh G).mp hu
  have hu_not_y : u ∉ closedNeighFinset G y := by
    rw [mem_closedNeighFinset]
    rintro (rfl | hadj)
    · exact huy rfl
    · exact hnyu hadj
  have hcomm : (G.neighborFinset u ∩ G.neighborFinset y).Nonempty :=
    ⟨x, Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G u x).mpr hxu.symm, (mem_neighborFinset G y x).mpr hxy.symm⟩⟩
  have hsub : G.neighborFinset u ∩ (leftPrivateNeigh G x y ∪ (edgeNeighUnion G x y)ᶜ) ⊆
      G.neighborFinset u \ closedNeighFinset G y := by
    intro w hw
    obtain ⟨hwu, hw_or⟩ := Finset.mem_inter.mp hw
    refine Finset.mem_sdiff.mpr ⟨hwu, fun hwy ↦ ?_⟩
    rw [mem_closedNeighFinset] at hwy
    rcases Finset.mem_union.mp hw_or with hw_sx | hw_c
    · obtain ⟨_, hwy_ne, hnwy⟩ := (mem_leftPrivateNeigh G).mp hw_sx
      rcases hwy with rfl | hadj
      · exact hwy_ne rfl
      · exact hnwy hadj
    · have hw_not := Finset.mem_compl.mp hw_c
      rw [mem_edgeNeighUnion] at hw_not
      rcases hwy with rfl | hadj
      · exact hw_not (Or.inr (Or.inl hxy))
      · exact hw_not (Or.inr (Or.inr hadj))
  exact (Finset.card_le_card hsub).trans
    (card_neighborFinset_sdiff_closedNeigh_le_one hfree hy hu_not_y hcomm)

/-- **Claim 3 (`fact-2`, degree-intersection form)**: for a `6`-`6` edge `xy` in a $W_{2,5}$-free
graph `G`, every `u ∈ S_x` has `|N(u) ∩ (S_x ∪ S[xy]ᶜ)| ≤ 1` and every `v ∈ S_y` has
`|N(v) ∩ (S_y ∪ S[xy]ᶜ)| ≤ 1`. -/
theorem privateNeigh_inter_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (quasiDoubleStar 2 5).Free G) {x y : V}
    (hxy : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 6) :
    (∀ u ∈ leftPrivateNeigh G x y,
      (G.neighborFinset u ∩ (leftPrivateNeigh G x y ∪ (edgeNeighUnion G x y)ᶜ)).card ≤ 1) ∧
    (∀ v ∈ rightPrivateNeigh G x y,
      (G.neighborFinset v ∩ (rightPrivateNeigh G x y ∪ (edgeNeighUnion G x y)ᶜ)).card ≤ 1) := by
  refine ⟨leftPrivateNeigh_inter_card_le_one hfree hxy (by omega), ?_⟩
  rw [rightPrivateNeigh_eq_leftPrivateNeigh, edgeNeighUnion_comm hxy]
  exact leftPrivateNeigh_inter_card_le_one hfree hxy.symm (by omega)

/-- **Claim 3 (`fact-2`, edge-count form)**: for a `6`-`6` edge `xy` in a $W_{2,5}$-free graph
`G`, `e[S_x, S_x ∪ S[xy]ᶜ] ≤ |S_x|` and `e[S_y, S_y ∪ S[xy]ᶜ] ≤ |S_y|`. -/
theorem card_betweenEdgeFinset_privateNeigh_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (quasiDoubleStar 2 5).Free G) {x y : V}
    (hxy : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 6) :
    (betweenEdgeFinset G (leftPrivateNeigh G x y)
      (leftPrivateNeigh G x y ∪ (edgeNeighUnion G x y)ᶜ)).card ≤
        (leftPrivateNeigh G x y).card ∧
    (betweenEdgeFinset G (rightPrivateNeigh G x y)
      (rightPrivateNeigh G x y ∪ (edgeNeighUnion G x y)ᶜ)).card ≤
        (rightPrivateNeigh G x y).card := by
  obtain ⟨hL, hR⟩ := privateNeigh_inter_card_le_one hfree hxy hx hy
  refine ⟨?_, ?_⟩
  · refine (card_betweenEdgeFinset_le_sum_card_inter G _ _).trans ?_
    calc ∑ u ∈ leftPrivateNeigh G x y,
          (G.neighborFinset u ∩ (leftPrivateNeigh G x y ∪ (edgeNeighUnion G x y)ᶜ)).card
        ≤ ∑ _u ∈ leftPrivateNeigh G x y, 1 := Finset.sum_le_sum hL
      _ = (leftPrivateNeigh G x y).card := by simp
  · refine (card_betweenEdgeFinset_le_sum_card_inter G _ _).trans ?_
    calc ∑ v ∈ rightPrivateNeigh G x y,
          (G.neighborFinset v ∩ (rightPrivateNeigh G x y ∪ (edgeNeighUnion G x y)ᶜ)).card
        ≤ ∑ _v ∈ rightPrivateNeigh G x y, 1 := Finset.sum_le_sum hR
      _ = (rightPrivateNeigh G x y).card := by simp

/-- **Subsection 3.3 Equation `(10)` (`|S_{xy}| ≤ 1` elimination)**: if `G` is planar
$W_{2,5}$-free with `Δ(G) ≤ 6` and `xy` is a `6`-`6` edge with `|S_{xy}| ≤ 1`, then
`e(G) ≤ (17 / 6) * n`. -/
theorem ncard_edgeSet_le_of_commonNeigh_card_le_one {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar 2 5).Free G)
    (hmax6 : ∀ v, G.degree v ≤ 6)
    (hIH : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
      (quasiDoubleStar 2 5).Free H →
      (H.edgeSet.ncard : ℝ) ≤ (17 / 6 : ℝ) * (Fintype.card W : ℝ))
    {x y : V} (hxy : IsPQEdge G x y 6 6) (hcomm : (commonNeigh G x y).card ≤ 1) :
    (G.edgeSet.ncard : ℝ) ≤ (17 / 6 : ℝ) * (Fintype.card V : ℝ) := by
  rw [isPQEdge_iff] at hxy
  obtain ⟨hadj, ⟨hx6, hy6⟩ | ⟨hx6, hy6⟩⟩ := hxy <;>
  · let S := edgeNeighUnion G x y
    let Sxy := commonNeigh G x y
    let Sx := leftPrivateNeigh G x y
    let Sy := rightPrivateNeigh G x y
    let Ax := insert y Sx
    let By := insert x Sy
    let E1 := betweenEdgeFinset G Sᶜ Sᶜ
    let E2 := betweenEdgeFinset G Ax By
    let E3 := betweenEdgeFinset G Sxy Finset.univ
    let E4 := betweenEdgeFinset G Sx (Sx ∪ Sᶜ)
    let E5 := betweenEdgeFinset G Sy (Sy ∪ Sᶜ)
    have hcover : G.edgeFinset ⊆ E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := (G.mem_edgeFinset).mp he
      by_cases hu_xy : u ∈ Sxy
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          ((mem_betweenEdgeFinset G).mpr ⟨he, u, hu_xy, v, Finset.mem_univ v, rfl⟩)))
      · by_cases hv_xy : v ∈ Sxy
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            ((mem_betweenEdgeFinset G).mpr ⟨he, v, hv_xy, u, Finset.mem_univ u, Sym2.eq_swap⟩)))
        · have hx_to_Ax : ∀ z, G.Adj x z → z ∉ Sxy → z ∈ Ax := by
            intro z hxz hz_not
            by_cases hzy : z = y
            · exact hzy ▸ Finset.mem_insert_self y Sx
            · refine Finset.mem_insert_of_mem
                ((mem_leftPrivateNeigh G).mpr ⟨hxz, hzy, fun hyz ↦ ?_⟩)
              exact hz_not ((mem_commonNeigh G).mpr ⟨hxz, hyz⟩)
          have hy_to_By : ∀ z, G.Adj y z → z ∉ Sxy → z ∈ By := by
            intro z hyz hz_not
            by_cases hzx : z = x
            · exact hzx ▸ Finset.mem_insert_self x Sy
            · refine Finset.mem_insert_of_mem
                ((mem_rightPrivateNeigh G).mpr ⟨hyz, hzx, fun hxz ↦ ?_⟩)
              exact hz_not ((mem_commonNeigh G).mpr ⟨hxz, hyz⟩)
          by_cases hux : u = x
          · subst hux
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ ((mem_betweenEdgeFinset G).mpr
                ⟨he, v, hx_to_Ax v huv hv_xy, u, Finset.mem_insert_self u Sy, Sym2.eq_swap⟩))))
          · by_cases hvx : v = x
            · subst hvx
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ ((mem_betweenEdgeFinset G).mpr
                  ⟨he, u, hx_to_Ax u huv.symm hu_xy, v, Finset.mem_insert_self v Sy, rfl⟩))))
            · by_cases huy : u = y
              · subst huy
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ ((mem_betweenEdgeFinset G).mpr
                    ⟨he, u, Finset.mem_insert_self u Sx, v, hy_to_By v huv hv_xy, rfl⟩))))
              · by_cases hvy : v = y
                · subst hvy
                  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ ((mem_betweenEdgeFinset G).mpr
                      ⟨he, v, Finset.mem_insert_self v Sx, u, hy_to_By u huv.symm hu_xy,
                        Sym2.eq_swap⟩))))
                · have hpart : ∀ z, z ∉ Sxy → z ≠ x → z ≠ y →
                      z ∈ Sx ∨ z ∈ Sy ∨ z ∈ Sᶜ := by
                    intro z hz_xy hzx hzy
                    by_cases hxz : G.Adj x z
                    · exact Or.inl ((mem_leftPrivateNeigh G).mpr
                        ⟨hxz, hzy, fun hyz ↦ hz_xy ((mem_commonNeigh G).mpr ⟨hxz, hyz⟩)⟩)
                    · by_cases hyz : G.Adj y z
                      · exact Or.inr (Or.inl ((mem_rightPrivateNeigh G).mpr ⟨hyz, hzx, hxz⟩))
                      · refine Or.inr (Or.inr (Finset.mem_compl.mpr fun hm ↦ ?_))
                        rcases (mem_edgeNeighUnion G).mp hm with rfl | h1 | h2
                        · exact hzx rfl
                        · exact hxz h1
                        · exact hyz h2
                  rcases hpart u hu_xy hux huy with hu_sx | hu_sy | hu_c <;>
                    rcases hpart v hv_xy hvx hvy with hv_sx | hv_sy | hv_c
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _
                      ((mem_betweenEdgeFinset G).mpr
                        ⟨he, u, hu_sx, v, Finset.mem_union_left _ hv_sx, rfl⟩))
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_union_left _ (Finset.mem_union_right _
                        ((mem_betweenEdgeFinset G).mpr
                          ⟨he, u, Finset.mem_insert_of_mem hu_sx,
                            v, Finset.mem_insert_of_mem hv_sy, rfl⟩))))
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _
                      ((mem_betweenEdgeFinset G).mpr
                        ⟨he, u, hu_sx, v, Finset.mem_union_right _ hv_c, rfl⟩))
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_union_left _ (Finset.mem_union_right _
                        ((mem_betweenEdgeFinset G).mpr
                          ⟨he, v, Finset.mem_insert_of_mem hv_sx,
                            u, Finset.mem_insert_of_mem hu_sy, Sym2.eq_swap⟩))))
                  · exact Finset.mem_union_right _ ((mem_betweenEdgeFinset G).mpr
                      ⟨he, u, hu_sy, v, Finset.mem_union_left _ hv_sy, rfl⟩)
                  · exact Finset.mem_union_right _ ((mem_betweenEdgeFinset G).mpr
                      ⟨he, u, hu_sy, v, Finset.mem_union_right _ hv_c, rfl⟩)
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _
                      ((mem_betweenEdgeFinset G).mpr
                        ⟨he, v, hv_sx, u, Finset.mem_union_right _ hu_c, Sym2.eq_swap⟩))
                  · exact Finset.mem_union_right _ ((mem_betweenEdgeFinset G).mpr
                      ⟨he, v, hv_sy, u, Finset.mem_union_right _ hu_c, Sym2.eq_swap⟩)
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_union_left _ (Finset.mem_union_left _
                        ((mem_betweenEdgeFinset G).mpr ⟨he, u, hu_c, v, hv_c, rfl⟩))))
    have hcard_union : G.edgeFinset.card ≤
        E1.card + E2.card + E3.card + E4.card + E5.card := by
      have h0 := Finset.card_le_card hcover
      have h1 := Finset.card_union_le (E1 ∪ E2 ∪ E3 ∪ E4) E5
      have h2 := Finset.card_union_le (E1 ∪ E2 ∪ E3) E4
      have h3 := Finset.card_union_le (E1 ∪ E2) E3
      have h4 := Finset.card_union_le E1 E2
      omega
    have hcomm' : Sxy.card ≤ 1 := hcomm
    have hS_card : S.card + Sxy.card = 12 := by
      have h := card_edgeNeighUnion_eq G hadj
      dsimp only [S, Sxy]
      omega
    have hSx_card : Sx.card + Sxy.card + 1 = 6 := by
      have h := leftPrivateNeigh_card_eq G hadj
      dsimp only [Sx, Sxy]
      omega
    have hSy_card : Sy.card + Sxy.card + 1 = 6 := by
      have h := rightPrivateNeigh_card_eq G hadj
      dsimp only [Sy, Sxy]
      omega
    have hy_not_Sx : y ∉ Sx := fun hm ↦ ((mem_leftPrivateNeigh G).mp hm).2.1 rfl
    have hx_not_Sy : x ∉ Sy := fun hm ↦ ((mem_rightPrivateNeigh G).mp hm).2.1 rfl
    have hAx_card : Ax.card = Sx.card + 1 := Finset.card_insert_of_notMem hy_not_Sx
    have hBy_card : By.card = Sy.card + 1 := Finset.card_insert_of_notMem hx_not_Sy
    have hdisj_AxBy : Disjoint Ax By := by
      rw [Finset.disjoint_left]
      intro z hzA hzB
      rcases Finset.mem_insert.mp hzA with rfl | hzSx <;>
        rcases Finset.mem_insert.mp hzB with hzx | hzSy
      · exact hadj.ne hzx.symm
      · exact G.loopless.irrefl z ((mem_rightPrivateNeigh G).mp hzSy).1
      · rw [hzx] at hzSx
        exact G.loopless.irrefl x ((mem_leftPrivateNeigh G).mp hzSx).1
      · exact ((mem_leftPrivateNeigh G).mp hzSx).2.2 ((mem_rightPrivateNeigh G).mp hzSy).1
    have hE2_le : E2.card + 4 ≤ 2 * (Ax.card + By.card) :=
      card_betweenEdgeFinset_le_two_mul_sub_four hpl hdisj_AxBy (by omega)
    have hE3_le : E3.card ≤ 6 * Sxy.card := by
      refine (card_betweenEdgeFinset_univ_right_le_sum_degree G Sxy).trans ?_
      calc ∑ u ∈ Sxy, G.degree u ≤ ∑ _u ∈ Sxy, 6 := Finset.sum_le_sum fun u _ ↦ hmax6 u
        _ = 6 * Sxy.card := by simp [Nat.mul_comm]
    obtain ⟨hE4_le, hE5_le⟩ := card_betweenEdgeFinset_privateNeigh_le hfree hadj hx6 hy6
    have hE4_le' : E4.card ≤ Sx.card := hE4_le
    have hE5_le' : E5.card ≤ Sy.card := hE5_le
    have hS_ne : S.Nonempty := ⟨x, (mem_edgeNeighUnion G).mpr (Or.inl rfl)⟩
    have hE1_r : (E1.card : ℝ) ≤ (17 / 6 : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ)) := by
      have hIH_S := induce_compl_edgeSet_le_of_nonempty hpl hfree hIH hS_ne
      rw [ncard_induce_compl_edgeSet_eq, Nat.cast_sub (Finset.card_le_univ S)] at hIH_S
      exact hIH_S
    have hsum_2345 : E2.card + E3.card + E4.card + E5.card ≤ 30 := by omega
    have hS_cast : (S.card : ℝ) = 12 - (Sxy.card : ℝ) := by
      have : (S.card : ℝ) + (Sxy.card : ℝ) = 12 := by exact_mod_cast hS_card
      linarith
    have h_s_le : (Sxy.card : ℝ) ≤ 1 := by exact_mod_cast hcomm
    have h_2345_r : (E2.card : ℝ) + (E3.card : ℝ) + (E4.card : ℝ) + (E5.card : ℝ) ≤
        30 := by exact_mod_cast hsum_2345
    have h_e_le : (G.edgeSet.ncard : ℝ) ≤
        (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) + (E4.card : ℝ) + (E5.card : ℝ) := by
      rw [ncard_edgeSet_eq_card_edgeFinset]
      exact_mod_cast hcard_union
    linarith

end ClaimThreeAndEqTen

section SecondShellAndClaimFour

/-- The second-shell vertex set $S' = (N_2(x) \cup N_2(y)) \setminus S[xy]$ around `x` and `y`. -/
noncomputable def secondShellFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  (secondNeighFinset G x ∪ secondNeighFinset G y) ∩ (edgeNeighUnion G x y)ᶜ

lemma secondShellFinset_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    secondShellFinset G x y =
      (secondNeighFinset G x ∪ secondNeighFinset G y) ∩ (edgeNeighUnion G x y)ᶜ := (rfl)

@[simp]
lemma mem_secondShellFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y v : V} :
    v ∈ secondShellFinset G x y ↔
      (v ∈ secondNeighFinset G x ∨ v ∈ secondNeighFinset G y) ∧ v ∉ edgeNeighUnion G x y := by
  rw [secondShellFinset_def, Finset.mem_inter, Finset.mem_union, Finset.mem_compl]

/-- Characterization of $S'$ for an edge `xy`: `v ∈ S'` iff `v ∉ S[xy]` and `v` has at least one
neighbor in `S[xy]`. -/
lemma mem_secondShellFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y v : V} (hxy : G.Adj x y) :
    v ∈ secondShellFinset G x y ↔
      v ∉ edgeNeighUnion G x y ∧ (G.neighborFinset v ∩ edgeNeighUnion G x y).Nonempty := by
  rw [mem_secondShellFinset]
  constructor
  · rintro ⟨h2 | h2, hv_not⟩
    · obtain ⟨_, _, w, hxw, hwv⟩ := (mem_secondNeighFinset_iff G).mp h2
      exact ⟨hv_not, w, Finset.mem_inter.mpr ⟨(mem_neighborFinset G v w).mpr hwv.symm,
        (mem_edgeNeighUnion G).mpr (Or.inr (Or.inl hxw))⟩⟩
    · obtain ⟨_, _, w, hyw, hwv⟩ := (mem_secondNeighFinset_iff G).mp h2
      exact ⟨hv_not, w, Finset.mem_inter.mpr ⟨(mem_neighborFinset G v w).mpr hwv.symm,
        (mem_edgeNeighUnion G).mpr (Or.inr (Or.inr hyw))⟩⟩
  · rintro ⟨hv_not, w, hw⟩
    refine ⟨?_, hv_not⟩
    obtain ⟨hvw_mem, hwS⟩ := Finset.mem_inter.mp hw
    have hvw : G.Adj v w := (mem_neighborFinset G v w).mp hvw_mem
    have hvx : v ≠ x := fun hEq ↦ hv_not ((mem_edgeNeighUnion G).mpr (Or.inl hEq))
    have hnxv : ¬ G.Adj x v :=
      fun hadj ↦ hv_not ((mem_edgeNeighUnion G).mpr (Or.inr (Or.inl hadj)))
    have hnyv : ¬ G.Adj y v :=
      fun hadj ↦ hv_not ((mem_edgeNeighUnion G).mpr (Or.inr (Or.inr hadj)))
    have hvy : v ≠ y := fun hEq ↦ hnxv (hEq ▸ hxy)
    rcases (mem_edgeNeighUnion G).mp hwS with rfl | hxw | hyw
    · exact False.elim (hnxv hvw.symm)
    · exact Or.inl ((mem_secondNeighFinset_iff G).mpr ⟨hvx, hnxv, w, hxw, hvw.symm⟩)
    · exact Or.inr ((mem_secondNeighFinset_iff G).mpr ⟨hvy, hnyv, w, hyw, hvw.symm⟩)

/-- The subset $S'_4 = \{v \in S' \mid d(v) = 4\}$ of degree-$4$ vertices in $S'$. -/
noncomputable def secondShellDegFour {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  (secondShellFinset G x y).filter fun v ↦ G.degree v = 4

lemma secondShellDegFour_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    secondShellDegFour G x y =
      (secondShellFinset G x y).filter fun v ↦ G.degree v = 4 := (rfl)

@[simp]
lemma mem_secondShellDegFour {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y v : V} :
    v ∈ secondShellDegFour G x y ↔ v ∈ secondShellFinset G x y ∧ G.degree v = 4 := by
  rw [secondShellDegFour_def, Finset.mem_filter]

private lemma degree_eq_sum_inter_of_notMem_edgeNeighUnion {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y v : V}
    (hv : v ∉ edgeNeighUnion G x y) :
    G.degree v =
      (G.neighborFinset v ∩ commonNeigh G x y).card +
      (G.neighborFinset v ∩ leftPrivateNeigh G x y).card +
      (G.neighborFinset v ∩ rightPrivateNeigh G x y).card +
      (G.neighborFinset v ∩ (edgeNeighUnion G x y)ᶜ).card := by
  let A1 := G.neighborFinset v ∩ commonNeigh G x y
  let A2 := G.neighborFinset v ∩ leftPrivateNeigh G x y
  let A3 := G.neighborFinset v ∩ rightPrivateNeigh G x y
  let A4 := G.neighborFinset v ∩ (edgeNeighUnion G x y)ᶜ
  have hnxv : ¬ G.Adj x v := fun h ↦ hv ((mem_edgeNeighUnion G).mpr (Or.inr (Or.inl h)))
  have hnyv : ¬ G.Adj y v := fun h ↦ hv ((mem_edgeNeighUnion G).mpr (Or.inr (Or.inr h)))
  have hunion : G.neighborFinset v = ((A1 ∪ A2) ∪ A3) ∪ A4 := by
    ext w
    simp only [A1, A2, A3, A4, Finset.mem_union, Finset.mem_inter, mem_neighborFinset,
      mem_commonNeigh, mem_leftPrivateNeigh, mem_rightPrivateNeigh, Finset.mem_compl,
      mem_edgeNeighUnion]
    constructor
    · intro hvw
      have hwx : w ≠ x := fun hEq ↦ hnxv (hEq ▸ hvw.symm)
      have hwy : w ≠ y := fun hEq ↦ hnyv (hEq ▸ hvw.symm)
      by_cases hxw : G.Adj x w <;> by_cases hyw : G.Adj y w
      · exact Or.inl (Or.inl (Or.inl ⟨hvw, hxw, hyw⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hvw, hxw, hwy, hyw⟩))
      · exact Or.inl (Or.inr ⟨hvw, hyw, hwx, hxw⟩)
      · refine Or.inr ⟨hvw, ?_⟩
        rintro (rfl | h1 | h2)
        · exact hwx rfl
        · exact hxw h1
        · exact hyw h2
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
    ((mem_leftPrivateNeigh G).mp (Finset.mem_inter.mp hw2).2).2.2
      ((mem_commonNeigh G).mp (Finset.mem_inter.mp hw1).2).2
  have hd123 : Disjoint (A1 ∪ A2) A3 := by
    rw [Finset.disjoint_left]
    intro w hw12 hw3
    have hnxw := ((mem_rightPrivateNeigh G).mp (Finset.mem_inter.mp hw3).2).2.2
    rcases Finset.mem_union.mp hw12 with hw1 | hw2
    · exact hnxw ((mem_commonNeigh G).mp (Finset.mem_inter.mp hw1).2).1
    · exact hnxw ((mem_leftPrivateNeigh G).mp (Finset.mem_inter.mp hw2).2).1
  have hd1234 : Disjoint ((A1 ∪ A2) ∪ A3) A4 := by
    rw [Finset.disjoint_left]
    intro w hw123 hw4
    have hnot := Finset.mem_compl.mp (Finset.mem_inter.mp hw4).2
    rcases Finset.mem_union.mp hw123 with hw12 | hw3
    · rcases Finset.mem_union.mp hw12 with hw1 | hw2
      · exact hnot ((mem_edgeNeighUnion G).mpr
          (Or.inr (Or.inl ((mem_commonNeigh G).mp (Finset.mem_inter.mp hw1).2).1)))
      · exact hnot ((mem_edgeNeighUnion G).mpr
          (Or.inr (Or.inl ((mem_leftPrivateNeigh G).mp (Finset.mem_inter.mp hw2).2).1)))
    · exact hnot ((mem_edgeNeighUnion G).mpr
        (Or.inr (Or.inr ((mem_rightPrivateNeigh G).mp (Finset.mem_inter.mp hw3).2).1)))
  calc G.degree v = (G.neighborFinset v).card := (card_neighborFinset_eq_degree G v).symm
    _ = (((A1 ∪ A2) ∪ A3) ∪ A4).card := by rw [hunion]
    _ = A1.card + A2.card + A3.card + A4.card := by
          rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
            Finset.card_union_of_disjoint hd12]

private lemma card_rightPrivate_add_compl_le_one_of_mem_secondNeigh_left {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (quasiDoubleStar 2 5).Free G) {x y v : V}
    (hx : 6 ≤ G.degree x) (hv : v ∈ secondNeighFinset G x) :
    (G.neighborFinset v ∩ rightPrivateNeigh G x y).card +
      (G.neighborFinset v ∩ (edgeNeighUnion G x y)ᶜ).card ≤ 1 := by
  obtain ⟨hvx, hnxv, w, hxw, hwv⟩ := (mem_secondNeighFinset_iff G).mp hv
  have hv_not : v ∉ closedNeighFinset G x := by
    rw [mem_closedNeighFinset]
    rintro (rfl | hadj)
    · exact hvx rfl
    · exact hnxv hadj
  have hcomm : (G.neighborFinset v ∩ G.neighborFinset x).Nonempty :=
    ⟨w, Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G v w).mpr hwv.symm, (mem_neighborFinset G x w).mpr hxw⟩⟩
  have hdisj : Disjoint (G.neighborFinset v ∩ rightPrivateNeigh G x y)
      (G.neighborFinset v ∩ (edgeNeighUnion G x y)ᶜ) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hu2).2)
      ((mem_edgeNeighUnion G).mpr
        (Or.inr (Or.inr ((mem_rightPrivateNeigh G).mp (Finset.mem_inter.mp hu1).2).1)))
  have hsub : (G.neighborFinset v ∩ rightPrivateNeigh G x y) ∪
      (G.neighborFinset v ∩ (edgeNeighUnion G x y)ᶜ) ⊆
        G.neighborFinset v \ closedNeighFinset G x := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu1 | hu2
    · obtain ⟨huv, hu_sy⟩ := Finset.mem_inter.mp hu1
      obtain ⟨_, hux, hnxu⟩ := (mem_rightPrivateNeigh G).mp hu_sy
      refine Finset.mem_sdiff.mpr ⟨huv, fun hm ↦ ?_⟩
      rcases (mem_closedNeighFinset G).mp hm with rfl | hadj
      · exact hux rfl
      · exact hnxu hadj
    · obtain ⟨huv, hu_c⟩ := Finset.mem_inter.mp hu2
      have hnot := Finset.mem_compl.mp hu_c
      refine Finset.mem_sdiff.mpr ⟨huv, fun hm ↦ ?_⟩
      rcases (mem_closedNeighFinset G).mp hm with rfl | hadj
      · exact hnot ((mem_edgeNeighUnion G).mpr (Or.inl rfl))
      · exact hnot ((mem_edgeNeighUnion G).mpr (Or.inr (Or.inl hadj)))
  rw [← Finset.card_union_of_disjoint hdisj]
  exact (Finset.card_le_card hsub).trans
    (card_neighborFinset_sdiff_closedNeigh_le_one hfree hx hv_not hcomm)

private lemma card_leftPrivate_add_compl_le_one_of_mem_secondNeigh_right {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (quasiDoubleStar 2 5).Free G) {x y v : V}
    (hxy : G.Adj x y) (hy : 6 ≤ G.degree y) (hv : v ∈ secondNeighFinset G y) :
    (G.neighborFinset v ∩ leftPrivateNeigh G x y).card +
      (G.neighborFinset v ∩ (edgeNeighUnion G x y)ᶜ).card ≤ 1 := by
  have h := card_rightPrivate_add_compl_le_one_of_mem_secondNeigh_left (y := x) hfree hy hv
  rwa [rightPrivateNeigh_eq_leftPrivateNeigh, edgeNeighUnion_comm hxy.symm] at h

/-- **Claim 4(i) (`fact-n`)**: for an edge `xy` in a planar graph `G` and `v ∈ S'`,
`|N(v) ∩ S_{xy}| ≤ 2`. -/
theorem secondShell_commonNeigh_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) {x y v : V}
    (hxy : G.Adj x y) (hv : v ∈ secondShellFinset G x y) :
    (G.neighborFinset v ∩ commonNeigh G x y).card ≤ 2 := by
  by_contra hlt
  have hv_not := ((mem_secondShellFinset G).mp hv).2
  have hvx : v ≠ x := fun hEq ↦ hv_not ((mem_edgeNeighUnion G).mpr (Or.inl hEq))
  have hvy : v ≠ y := fun hEq ↦
    hv_not ((mem_edgeNeighUnion G).mpr (Or.inr (Or.inl (hEq ▸ hxy))))
  let A : Finset V := {x, y, v}
  let B : Finset V := G.neighborFinset v ∩ commonNeigh G x y
  have hA_card : 3 ≤ A.card := by
    have hx_not : x ∉ ({y, v} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxy.ne, hvx.symm⟩
    have hy_not : y ∉ ({v} : Finset V) := Finset.notMem_singleton.mpr hvy.symm
    dsimp [A]
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not,
      Finset.card_singleton]
  have hB_card : 3 ≤ B.card := by dsimp only [B]; omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a haA haB
    obtain ⟨hva, hxy_a⟩ := Finset.mem_inter.mp haB
    obtain ⟨hxa, hya⟩ := (mem_commonNeigh G).mp hxy_a
    have hva' : G.Adj v a := (mem_neighborFinset G v a).mp hva
    rcases Finset.mem_insert.mp haA with rfl | ha1
    · exact G.loopless.irrefl a hxa
    · rcases Finset.mem_insert.mp ha1 with rfl | ha2
      · exact G.loopless.irrefl a hya
      · rw [Finset.mem_singleton.mp ha2] at hva'
        exact G.loopless.irrefl v hva'
  have hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
    intro a ha b hb
    obtain ⟨hvb, hxy_b⟩ := Finset.mem_inter.mp hb
    obtain ⟨hxb, hyb⟩ := (mem_commonNeigh G).mp hxy_b
    rcases Finset.mem_insert.mp ha with rfl | ha1
    · exact hxb
    · rcases Finset.mem_insert.mp ha1 with rfl | ha2
      · exact hyb
      · rw [Finset.mem_singleton.mp ha2]
        exact (mem_neighborFinset G v b).mp hvb
  exact completeBipartiteGraph_fin3_free_of_disjoint G hpl hdisj hA_card hB_card hadj

/-- **Claim 4(ii) (`fact-n`)**: for a `6`-`6` edge `xy` in a $W_{2,5}$-free graph `G` and
`v ∈ S'`, `|N(v) ∩ S[xy]ᶜ| ≤ 1`. -/
theorem secondShell_compl_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (quasiDoubleStar 2 5).Free G) {x y v : V}
    (hxy : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 6)
    (hv : v ∈ secondShellFinset G x y) :
    (G.neighborFinset v ∩ (edgeNeighUnion G x y)ᶜ).card ≤ 1 := by
  rcases ((mem_secondShellFinset G).mp hv).1 with hvx | hvy
  · have h := card_rightPrivate_add_compl_le_one_of_mem_secondNeigh_left (y := y)
      hfree (by omega) hvx
    omega
  · have h := card_leftPrivate_add_compl_le_one_of_mem_secondNeigh_right hfree hxy (by omega) hvy
    omega

/-- **Claim 4(iii) (`fact-n`)**: for a `6`-`6` edge `xy` in a $W_{2,5}$-free graph `G` with
`3 ≤ δ(G)` and `v ∈ S'`, if `N(v) ∩ S_{xy} = ∅`, then `2 ≤ |N(v) ∩ S_x|` or `2 ≤ |N(v) ∩ S_y|`. -/
theorem secondShell_privateNeigh_card_ge_two_of_commonNeigh_empty {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (quasiDoubleStar 2 5).Free G) (hmin3 : ∀ u, 3 ≤ G.degree u) {x y v : V}
    (hxy : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 6)
    (hv : v ∈ secondShellFinset G x y) (hempty : G.neighborFinset v ∩ commonNeigh G x y = ∅) :
    2 ≤ (G.neighborFinset v ∩ leftPrivateNeigh G x y).card ∨
      2 ≤ (G.neighborFinset v ∩ rightPrivateNeigh G x y).card := by
  by_contra hnot
  push Not at hnot
  have hv_not := ((mem_secondShellFinset G).mp hv).2
  have hdeg := degree_eq_sum_inter_of_notMem_edgeNeighUnion hv_not
  rw [hempty, Finset.card_empty, zero_add] at hdeg
  have hc := secondShell_compl_card_le_one hfree hxy hx hy hv
  have hmin_v := hmin3 v
  have ha1 : (G.neighborFinset v ∩ leftPrivateNeigh G x y).card = 1 := by omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v ∩
    leftPrivateNeigh G x y).card)
  have hvw : G.Adj v w := (mem_neighborFinset G v w).mp (Finset.mem_inter.mp hw).1
  have hxw : G.Adj x w := ((mem_leftPrivateNeigh G).mp (Finset.mem_inter.mp hw).2).1
  have hvx2 : v ∈ secondNeighFinset G x := by
    refine (mem_secondNeighFinset_iff G).mpr ⟨?_, ?_, w, hxw, hvw.symm⟩
    · exact fun hEq ↦ hv_not ((mem_edgeNeighUnion G).mpr (Or.inl hEq))
    · exact fun hadj ↦ hv_not ((mem_edgeNeighUnion G).mpr (Or.inr (Or.inl hadj)))
  have hbc := card_rightPrivate_add_compl_le_one_of_mem_secondNeigh_left (y := y)
    hfree (by omega) hvx2
  omega

/-- **Claim 4(iv) (`fact-n`)**: for a `6`-`6` edge `xy` in a $W_{2,5}$-free graph `G` with
`3 ≤ δ(G)` and `v ∈ S'`, if `|N(v) ∩ S_{xy}| = 1`, then
`|N(v) ∩ S_x| = 1` and `|N(v) ∩ S_y| = 1`. -/
theorem secondShell_privateNeigh_card_eq_one_of_commonNeigh_card_eq_one {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (quasiDoubleStar 2 5).Free G) (hmin3 : ∀ u, 3 ≤ G.degree u) {x y v : V}
    (hxy : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 6)
    (hv : v ∈ secondShellFinset G x y)
    (hone : (G.neighborFinset v ∩ commonNeigh G x y).card = 1) :
    (G.neighborFinset v ∩ leftPrivateNeigh G x y).card = 1 ∧
      (G.neighborFinset v ∩ rightPrivateNeigh G x y).card = 1 := by
  have hv_not := ((mem_secondShellFinset G).mp hv).2
  obtain ⟨w, hw⟩ := Finset.card_pos.mp
    (by omega : 0 < (G.neighborFinset v ∩ commonNeigh G x y).card)
  have hvw : G.Adj v w := (mem_neighborFinset G v w).mp (Finset.mem_inter.mp hw).1
  obtain ⟨hxw, hyw⟩ := (mem_commonNeigh G).mp (Finset.mem_inter.mp hw).2
  have hvx : v ≠ x := fun hEq ↦ hv_not ((mem_edgeNeighUnion G).mpr (Or.inl hEq))
  have hnxv : ¬ G.Adj x v := fun hadj ↦ hv_not ((mem_edgeNeighUnion G).mpr (Or.inr (Or.inl hadj)))
  have hnyv : ¬ G.Adj y v := fun hadj ↦ hv_not ((mem_edgeNeighUnion G).mpr (Or.inr (Or.inr hadj)))
  have hvy : v ≠ y := fun hEq ↦ hnxv (hEq ▸ hxy)
  have hvx2 : v ∈ secondNeighFinset G x :=
    (mem_secondNeighFinset_iff G).mpr ⟨hvx, hnxv, w, hxw, hvw.symm⟩
  have hvy2 : v ∈ secondNeighFinset G y :=
    (mem_secondNeighFinset_iff G).mpr ⟨hvy, hnyv, w, hyw, hvw.symm⟩
  have hbc := card_rightPrivate_add_compl_le_one_of_mem_secondNeigh_left (y := y)
    hfree (by omega) hvx2
  have hac := card_leftPrivate_add_compl_le_one_of_mem_secondNeigh_right hfree hxy (by omega) hvy2
  have hdeg := degree_eq_sum_inter_of_notMem_edgeNeighUnion hv_not
  have hmin_v := hmin3 v
  omega

/-- **Claim 4(v) (`fact-n`)**: for a `6`-`6` edge `xy` in a $W_{2,5}$-free graph `G`, if
`v ∈ N₂(x)` then `|N(v) ∩ S_y| ≤ 1`, and if `v ∈ N₂(y)` then `|N(v) ∩ S_x| ≤ 1`. -/
theorem secondShell_privateNeigh_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (quasiDoubleStar 2 5).Free G) {x y v : V}
    (hxy : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 6) :
    (v ∈ secondNeighFinset G x → (G.neighborFinset v ∩ rightPrivateNeigh G x y).card ≤ 1) ∧
      (v ∈ secondNeighFinset G y → (G.neighborFinset v ∩ leftPrivateNeigh G x y).card ≤ 1) := by
  refine ⟨fun hvx ↦ ?_, fun hvy ↦ ?_⟩
  · have h := card_rightPrivate_add_compl_le_one_of_mem_secondNeigh_left (y := y)
      hfree (by omega) hvx
    omega
  · have h := card_leftPrivate_add_compl_le_one_of_mem_secondNeigh_right hfree hxy (by omega) hvy
    omega

/-- **Claim 4 (`fact-n`, combined parts `(i)`–`(v)`)**: full structural bounds on neighborhoods of
`v ∈ S'` around a `6`-`6` edge `xy` in a planar $W_{2,5}$-free graph with `3 ≤ δ(G)`. -/
theorem secondShell_neighbor_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar 2 5).Free G)
    (hmin3 : ∀ u, 3 ≤ G.degree u) {x y v : V}
    (hxy : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 6)
    (hv : v ∈ secondShellFinset G x y) :
    (G.neighborFinset v ∩ commonNeigh G x y).card ≤ 2 ∧
    (G.neighborFinset v ∩ (edgeNeighUnion G x y)ᶜ).card ≤ 1 ∧
    (G.neighborFinset v ∩ commonNeigh G x y = ∅ →
      2 ≤ (G.neighborFinset v ∩ leftPrivateNeigh G x y).card ∨
        2 ≤ (G.neighborFinset v ∩ rightPrivateNeigh G x y).card) ∧
    ((G.neighborFinset v ∩ commonNeigh G x y).card = 1 →
      (G.neighborFinset v ∩ leftPrivateNeigh G x y).card = 1 ∧
        (G.neighborFinset v ∩ rightPrivateNeigh G x y).card = 1) ∧
    ((v ∈ secondNeighFinset G x → (G.neighborFinset v ∩ rightPrivateNeigh G x y).card ≤ 1) ∧
      (v ∈ secondNeighFinset G y → (G.neighborFinset v ∩ leftPrivateNeigh G x y).card ≤ 1)) :=
  ⟨secondShell_commonNeigh_card_le_two hpl hxy hv,
   secondShell_compl_card_le_one hfree hxy hx hy hv,
   secondShell_privateNeigh_card_ge_two_of_commonNeigh_empty hfree hmin3 hxy hx hy hv,
   secondShell_privateNeigh_card_eq_one_of_commonNeigh_card_eq_one hfree hmin3 hxy hx hy hv,
   secondShell_privateNeigh_card_le_one hfree hxy hx hy⟩

end SecondShellAndClaimFour

section ClaimsFiveAndSix

private lemma card_le_rightPrivateNeigh_of_two_le_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (quasiDoubleStar 2 5).Free G) {x y : V}
    (hxy : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 6)
    {T : Finset V} (hT_sub : T ⊆ secondShellFinset G x y)
    (hT_sum : ∀ v ∈ T,
      2 ≤ (G.neighborFinset v ∩ leftPrivateNeigh G x y).card +
        (G.neighborFinset v ∩ rightPrivateNeigh G x y).card) :
    T.card ≤ (rightPrivateNeigh G x y).card := by
  obtain ⟨hLx, hRy⟩ := privateNeigh_inter_card_le_one hfree hxy hx hy
  have hT_compl : T ⊆ (edgeNeighUnion G x y)ᶜ := fun v hv ↦
    Finset.mem_compl.mpr ((mem_secondShellFinset G).mp (hT_sub hv)).2
  have hlow : 2 * T.card ≤
      (∑ v ∈ T, (G.neighborFinset v ∩ leftPrivateNeigh G x y).card) +
        (∑ v ∈ T, (G.neighborFinset v ∩ rightPrivateNeigh G x y).card) := by
    rw [← Finset.sum_add_distrib]
    calc 2 * T.card = ∑ _v ∈ T, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ T, ((G.neighborFinset v ∩ leftPrivateNeigh G x y).card +
            (G.neighborFinset v ∩ rightPrivateNeigh G x y).card) := Finset.sum_le_sum hT_sum
  have hhigh_x : ∑ v ∈ T, (G.neighborFinset v ∩ leftPrivateNeigh G x y).card ≤
      (leftPrivateNeigh G x y).card := by
    rw [sum_card_neighborFinset_inter_comm]
    calc ∑ u ∈ leftPrivateNeigh G x y, (G.neighborFinset u ∩ T).card
        ≤ ∑ u ∈ leftPrivateNeigh G x y,
            (G.neighborFinset u ∩ (leftPrivateNeigh G x y ∪ (edgeNeighUnion G x y)ᶜ)).card := by
              refine Finset.sum_le_sum fun u _ ↦ Finset.card_le_card fun w hw ↦ ?_
              exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
                Finset.mem_union_right _ (hT_compl (Finset.mem_inter.mp hw).2)⟩
      _ ≤ ∑ _u ∈ leftPrivateNeigh G x y, 1 := Finset.sum_le_sum hLx
      _ = (leftPrivateNeigh G x y).card := by simp
  have hhigh_y : ∑ v ∈ T, (G.neighborFinset v ∩ rightPrivateNeigh G x y).card ≤
      (rightPrivateNeigh G x y).card := by
    rw [sum_card_neighborFinset_inter_comm]
    calc ∑ u ∈ rightPrivateNeigh G x y, (G.neighborFinset u ∩ T).card
        ≤ ∑ u ∈ rightPrivateNeigh G x y,
            (G.neighborFinset u ∩ (rightPrivateNeigh G x y ∪ (edgeNeighUnion G x y)ᶜ)).card := by
              refine Finset.sum_le_sum fun u _ ↦ Finset.card_le_card fun w hw ↦ ?_
              exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
                Finset.mem_union_right _ (hT_compl (Finset.mem_inter.mp hw).2)⟩
      _ ≤ ∑ _u ∈ rightPrivateNeigh G x y, 1 := Finset.sum_le_sum hRy
      _ = (rightPrivateNeigh G x y).card := by simp
  have hSx_eq : (leftPrivateNeigh G x y).card = (rightPrivateNeigh G x y).card := by
    have h1 := leftPrivateNeigh_card_eq G hxy
    have h2 := rightPrivateNeigh_card_eq G hxy
    omega
  omega

/-- **Claim 5 (`fact-s251`)**: around a `6`-`6` edge `xy` with `2 ≤ |S_{xy}|` in a planar
$W_{2,5}$-free graph `G`, every `v ∈ S'` satisfies `d(v) ≤ 4`, and `|S'_4| ≤ |S_y|`. -/
theorem secondShell_degree_le_four_and_card_degFour_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar 2 5).Free G) {x y : V}
    (hxy : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 6)
    (hcomm : 2 ≤ (commonNeigh G x y).card) :
    (∀ v ∈ secondShellFinset G x y, G.degree v ≤ 4) ∧
      (secondShellDegFour G x y).card ≤ (rightPrivateNeigh G x y).card := by
  have hSx_le3 : (leftPrivateNeigh G x y).card ≤ 3 := by
    have h := leftPrivateNeigh_card_eq G hxy
    omega
  have hSy_le3 : (rightPrivateNeigh G x y).card ≤ 3 := by
    have h := rightPrivateNeigh_card_eq G hxy
    omega
  have hkey : ∀ v ∈ secondShellFinset G x y,
      G.degree v ≤ 4 ∧
        (G.degree v = 4 →
          2 ≤ (G.neighborFinset v ∩ leftPrivateNeigh G x y).card +
            (G.neighborFinset v ∩ rightPrivateNeigh G x y).card) := by
    intro v hv
    have hv_not := ((mem_secondShellFinset G).mp hv).2
    have hvx : v ≠ x := fun hEq ↦ hv_not ((mem_edgeNeighUnion G).mpr (Or.inl hEq))
    have hnxv : ¬ G.Adj x v :=
      fun hadj ↦ hv_not ((mem_edgeNeighUnion G).mpr (Or.inr (Or.inl hadj)))
    have hnyv : ¬ G.Adj y v :=
      fun hadj ↦ hv_not ((mem_edgeNeighUnion G).mpr (Or.inr (Or.inr hadj)))
    have hvy : v ≠ y := fun hEq ↦ hnxv (hEq ▸ hxy)
    have hdeg := degree_eq_sum_inter_of_notMem_edgeNeighUnion hv_not
    have hs0 := secondShell_commonNeigh_card_le_two hpl hxy hv
    have hc := secondShell_compl_card_le_one hfree hxy hx hy hv
    have ha_le : (G.neighborFinset v ∩ leftPrivateNeigh G x y).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hSx_le3
    have hb_le : (G.neighborFinset v ∩ rightPrivateNeigh G x y).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hSy_le3
    by_cases hs0_pos : 0 < (G.neighborFinset v ∩ commonNeigh G x y).card
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp hs0_pos
      have hvw : G.Adj v w := (mem_neighborFinset G v w).mp (Finset.mem_inter.mp hw).1
      obtain ⟨hxw, hyw⟩ := (mem_commonNeigh G).mp (Finset.mem_inter.mp hw).2
      have hvx2 : v ∈ secondNeighFinset G x :=
        (mem_secondNeighFinset_iff G).mpr ⟨hvx, hnxv, w, hxw, hvw.symm⟩
      have hvy2 : v ∈ secondNeighFinset G y :=
        (mem_secondNeighFinset_iff G).mpr ⟨hvy, hnyv, w, hyw, hvw.symm⟩
      have hbc := card_rightPrivate_add_compl_le_one_of_mem_secondNeigh_left (y := y)
        hfree (by omega) hvx2
      have hac := card_leftPrivate_add_compl_le_one_of_mem_secondNeigh_right
        hfree hxy (by omega) hvy2
      omega
    · by_cases ha_pos : 0 < (G.neighborFinset v ∩ leftPrivateNeigh G x y).card
      · by_cases hb_pos : 0 < (G.neighborFinset v ∩ rightPrivateNeigh G x y).card
        · obtain ⟨wx, hwx⟩ := Finset.card_pos.mp ha_pos
          obtain ⟨wy, hwy⟩ := Finset.card_pos.mp hb_pos
          have hvwx : G.Adj v wx := (mem_neighborFinset G v wx).mp (Finset.mem_inter.mp hwx).1
          have hxwx : G.Adj x wx := ((mem_leftPrivateNeigh G).mp (Finset.mem_inter.mp hwx).2).1
          have hvwy : G.Adj v wy := (mem_neighborFinset G v wy).mp (Finset.mem_inter.mp hwy).1
          have hywy : G.Adj y wy := ((mem_rightPrivateNeigh G).mp (Finset.mem_inter.mp hwy).2).1
          have hvx2 : v ∈ secondNeighFinset G x :=
            (mem_secondNeighFinset_iff G).mpr ⟨hvx, hnxv, wx, hxwx, hvwx.symm⟩
          have hvy2 : v ∈ secondNeighFinset G y :=
            (mem_secondNeighFinset_iff G).mpr ⟨hvy, hnyv, wy, hywy, hvwy.symm⟩
          have hbc := card_rightPrivate_add_compl_le_one_of_mem_secondNeigh_left (y := y)
            hfree (by omega) hvx2
          have hac := card_leftPrivate_add_compl_le_one_of_mem_secondNeigh_right
            hfree hxy (by omega) hvy2
          omega
        · omega
      · omega
  refine ⟨fun v hv ↦ (hkey v hv).1, ?_⟩
  refine card_le_rightPrivateNeigh_of_two_le_sum hfree hxy hx hy
    (fun v hv ↦ ((mem_secondShellDegFour G).mp hv).1) fun v hv ↦ ?_
  obtain ⟨hvS, hv4⟩ := (mem_secondShellDegFour G).mp hv
  exact (hkey v hvS).2 hv4

/-- **Claim 6 (`fact-s252`, integer form)**: around a `6`-`6` edge `xy` with `2 ≤ |S_{xy}|` in a
planar $W_{2,5}$-free graph `G` with `3 ≤ δ(G)` and `Δ(G) ≤ 6`,
`2 * |S'| + 3 * |S_y| ≤ 24`. -/
theorem two_mul_card_secondShell_add_three_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar 2 5).Free G)
    (hmin3 : ∀ u, 3 ≤ G.degree u) (hmax6 : ∀ u, G.degree u ≤ 6) {x y : V}
    (hxy : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 6)
    (hcomm : 2 ≤ (commonNeigh G x y).card) :
    2 * (secondShellFinset G x y).card + 3 * (rightPrivateNeigh G x y).card ≤ 24 := by
  let S' := secondShellFinset G x y
  let Sxy := commonNeigh G x y
  let S0 := S'.filter fun v ↦ (G.neighborFinset v ∩ Sxy).card = 0
  let S1 := S'.filter fun v ↦ (G.neighborFinset v ∩ Sxy).card = 1
  let S2 := S'.filter fun v ↦ (G.neighborFinset v ∩ Sxy).card = 2
  have hd01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro v hv01 hv2
    have h2 := (Finset.mem_filter.mp hv2).2
    rcases Finset.mem_union.mp hv01 with hv0 | hv1
    · have h0 := (Finset.mem_filter.mp hv0).2
      omega
    · have h1 := (Finset.mem_filter.mp hv1).2
      omega
  have hunion : S' = (S0 ∪ S1) ∪ S2 := by
    ext v
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      have hle2 : (G.neighborFinset v ∩ Sxy).card ≤ 2 :=
        secondShell_commonNeigh_card_le_two hpl hxy hv
      rcases (by omega : (G.neighborFinset v ∩ Sxy).card = 0 ∨
        (G.neighborFinset v ∩ Sxy).card = 1 ∨ (G.neighborFinset v ∩ Sxy).card = 2) with
          h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hv, h0⟩)
      · exact Or.inl (Or.inr ⟨hv, h1⟩)
      · exact Or.inr ⟨hv, h2⟩
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  have hS'_card : S'.card = S0.card + S1.card + S2.card := by
    rw [hunion, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
  have hS01_le : (S0 ∪ S1).card ≤ (rightPrivateNeigh G x y).card := by
    refine card_le_rightPrivateNeigh_of_two_le_sum hfree hxy hx hy
      (fun v hv ↦ by
        rcases Finset.mem_union.mp hv with hv0 | hv1
        · exact (Finset.mem_filter.mp hv0).1
        · exact (Finset.mem_filter.mp hv1).1)
      fun v hv ↦ ?_
    rcases Finset.mem_union.mp hv with hv0 | hv1
    · obtain ⟨hvS, hc0⟩ := Finset.mem_filter.mp hv0
      have hor := secondShell_privateNeigh_card_ge_two_of_commonNeigh_empty
        hfree hmin3 hxy hx hy hvS (Finset.card_eq_zero.mp hc0)
      omega
    · obtain ⟨hvS, hc1⟩ := Finset.mem_filter.mp hv1
      have hand := secondShell_privateNeigh_card_eq_one_of_commonNeigh_card_eq_one
        hfree hmin3 hxy hx hy hvS hc1
      omega
  rw [Finset.card_union_of_disjoint hd01] at hS01_le
  have hsum_left : ∑ v ∈ S', (G.neighborFinset v ∩ Sxy).card = S1.card + 2 * S2.card := by
    rw [hunion, Finset.sum_union hd012, Finset.sum_union hd01]
    have hs0 : ∑ v ∈ S0, (G.neighborFinset v ∩ Sxy).card = 0 :=
      Finset.sum_eq_zero fun v hv ↦ (Finset.mem_filter.mp hv).2
    have hs1 : ∑ v ∈ S1, (G.neighborFinset v ∩ Sxy).card = S1.card := by
      calc ∑ v ∈ S1, (G.neighborFinset v ∩ Sxy).card
          = ∑ _v ∈ S1, 1 := Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = S1.card := by simp
    have hs2 : ∑ v ∈ S2, (G.neighborFinset v ∩ Sxy).card = 2 * S2.card := by
      calc ∑ v ∈ S2, (G.neighborFinset v ∩ Sxy).card
          = ∑ _v ∈ S2, 2 := Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = 2 * S2.card := by simp [Nat.mul_comm]
    omega
  have hsum_right : ∑ z ∈ Sxy, (G.neighborFinset z ∩ S').card ≤ 4 * Sxy.card := by
    have heach : ∀ z ∈ Sxy, (G.neighborFinset z ∩ S').card ≤ 4 := by
      intro z hz
      obtain ⟨hxz, hyz⟩ := (mem_commonNeigh G).mp hz
      have hxy_sub : ({x, y} : Finset V) ⊆ G.neighborFinset z := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwy
        · exact (mem_neighborFinset G z w).mpr hxz.symm
        · rw [Finset.mem_singleton.mp hwy]
          exact (mem_neighborFinset G z y).mpr hyz.symm
      have hsub : G.neighborFinset z ∩ S' ⊆ G.neighborFinset z \ {x, y} := by
        intro v hv
        obtain ⟨hvz, hvS⟩ := Finset.mem_inter.mp hv
        have hv_not := ((mem_secondShellFinset G).mp hvS).2
        refine Finset.mem_sdiff.mpr ⟨hvz, fun hm ↦ ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hvy
        · exact hv_not ((mem_edgeNeighUnion G).mpr (Or.inl rfl))
        · rw [Finset.mem_singleton.mp hvy] at hv_not
          exact hv_not ((mem_edgeNeighUnion G).mpr (Or.inr (Or.inl hxy)))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hxy_sub, Finset.card_pair hxy.ne,
        card_neighborFinset_eq_degree] at hle
      have := hmax6 z
      omega
    calc ∑ z ∈ Sxy, (G.neighborFinset z ∩ S').card
        ≤ ∑ _z ∈ Sxy, 4 := Finset.sum_le_sum heach
      _ = 4 * Sxy.card := by simp [Nat.mul_comm]
  have h12_le : S1.card + 2 * S2.card ≤ 4 * Sxy.card := by
    rw [← hsum_left, sum_card_neighborFinset_inter_comm]
    exact hsum_right
  have hSy_card : (rightPrivateNeigh G x y).card + Sxy.card + 1 = 6 := by
    have h := rightPrivateNeigh_card_eq G hxy
    dsimp only [Sxy]
    omega
  have hcomm' : 2 ≤ Sxy.card := hcomm
  change 2 * S'.card + 3 * (rightPrivateNeigh G x y).card ≤ 24
  omega

/-- **Claim 6 (`fact-s252`)**: around a `6`-`6` edge `xy` with `2 ≤ |S_{xy}|` in a planar
$W_{2,5}$-free graph `G` with `3 ≤ δ(G)` and `Δ(G) ≤ 6`,
`|S'| ≤ 12 - (3 / 2) * |S_y|`. -/
theorem card_secondShellFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar 2 5).Free G)
    (hmin3 : ∀ u, 3 ≤ G.degree u) (hmax6 : ∀ u, G.degree u ≤ 6) {x y : V}
    (hxy : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 6)
    (hcomm : 2 ≤ (commonNeigh G x y).card) :
    ((secondShellFinset G x y).card : ℝ) ≤
      12 - (3 / 2 : ℝ) * ((rightPrivateNeigh G x y).card : ℝ) := by
  have hnat := two_mul_card_secondShell_add_three_mul_le hpl hfree hmin3 hmax6 hxy hx hy hcomm
  have hreal : 2 * ((secondShellFinset G x y).card : ℝ) +
      3 * ((rightPrivateNeigh G x y).card : ℝ) ≤ 24 := by exact_mod_cast hnat
  linarith

end ClaimsFiveAndSix

section MainBound

/-- **Subsection 3.3 main theorem**: if `G` is a finite topologically planar $W_{2,5}$-free graph
with `3 ≤ δ(G)`, `Δ(G) ≤ 7`, and inductive bound `(17 / 6) * |W|` on strictly smaller graphs, then
`e(G) ≤ (17 / 6) * n`. -/
theorem ncard_edgeSet_le_of_two_five {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar 2 5).Free G)
    (hmin3 : ∀ v, 3 ≤ G.degree v) (hmax7 : ∀ v, G.degree v ≤ 7)
    (hIH : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
      (quasiDoubleStar 2 5).Free H →
      (H.edgeSet.ncard : ℝ) ≤ (17 / 6 : ℝ) * (Fintype.card W : ℝ)) :
    (G.edgeSet.ncard : ℝ) ≤ (17 / 6 : ℝ) * (Fintype.card V : ℝ) := by
  classical
  by_cases hdeg7 : ∃ x, G.degree x = 7
  · exact ncard_edgeSet_le_of_deg_eq_seven hpl hfree hmin3 hmax7 hIH hdeg7
  · push Not at hdeg7
    have hmax6 : ∀ v, G.degree v ≤ 6 := fun v ↦ by
      have h1 := hmax7 v
      have h2 := hdeg7 v
      omega
    by_cases hsum11 : ∀ x y, G.Adj x y → G.degree x + G.degree y ≤ 11
    · have h114 := ncard_edgeSet_le_of_adj_deg_sum_le_eleven hsum11
      have hn_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
      linarith
    · push Not at hsum11
      obtain ⟨x, y, hxy, hsum12⟩ := hsum11
      have hx6 : G.degree x = 6 := by
        have hx_le := hmax6 x
        have hy_le := hmax6 y
        omega
      have hy6 : G.degree y = 6 := by
        have hx_le := hmax6 x
        have hy_le := hmax6 y
        omega
      by_cases hcomm1 : (commonNeigh G x y).card ≤ 1
      · exact ncard_edgeSet_le_of_commonNeigh_card_le_one hpl hfree hmax6 hIH
          ⟨hxy, Or.inl ⟨hx6, hy6⟩⟩ hcomm1
      · have hcomm2 : 2 ≤ (commonNeigh G x y).card := by omega
        let S := edgeNeighUnion G x y
        let S' := secondShellFinset G x y
        let S4 := secondShellDegFour G x y
        let Sy := rightPrivateNeigh G x y
        let U := S ∪ S'
        let F1 := betweenEdgeFinset G Uᶜ Uᶜ
        let F2 := betweenEdgeFinset G S S
        let F3 := betweenEdgeFinset G S' Finset.univ
        have hcover : G.edgeFinset ⊆ F1 ∪ F2 ∪ F3 := by
          intro e he
          induction e using Sym2.ind with | _ u v =>
          have huv : G.Adj u v := (G.mem_edgeFinset).mp he
          by_cases huS' : u ∈ S'
          · exact Finset.mem_union_right _
              ((mem_betweenEdgeFinset G).mpr ⟨he, u, huS', v, Finset.mem_univ v, rfl⟩)
          · by_cases hvS' : v ∈ S'
            · exact Finset.mem_union_right _
                ((mem_betweenEdgeFinset G).mpr ⟨he, v, hvS', u, Finset.mem_univ u, Sym2.eq_swap⟩)
            · by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  ((mem_betweenEdgeFinset G).mpr ⟨he, u, huS, v, hvS, rfl⟩))
              · exfalso
                apply hvS'
                exact (mem_secondShellFinset_iff G hxy).mpr
                  ⟨hvS, ⟨u, Finset.mem_inter.mpr
                    ⟨(mem_neighborFinset G v u).mpr huv.symm, huS⟩⟩⟩
              · exfalso
                apply huS'
                exact (mem_secondShellFinset_iff G hxy).mpr
                  ⟨huS, ⟨v, Finset.mem_inter.mpr ⟨(mem_neighborFinset G u v).mpr huv, hvS⟩⟩⟩
              · have huU : u ∈ Uᶜ := Finset.mem_compl.mpr fun hm ↦
                  (Finset.mem_union.mp hm).elim huS huS'
                have hvU : v ∈ Uᶜ := Finset.mem_compl.mpr fun hm ↦
                  (Finset.mem_union.mp hm).elim hvS hvS'
                exact Finset.mem_union_left _ (Finset.mem_union_left _
                  ((mem_betweenEdgeFinset G).mpr ⟨he, u, huU, v, hvU, rfl⟩))
        have hcard_union : G.edgeFinset.card ≤ F1.card + F2.card + F3.card := by
          have h0 := Finset.card_le_card hcover
          have h1 := Finset.card_union_le (F1 ∪ F2) F3
          have h2 := Finset.card_union_le F1 F2
          omega
        have hSy_eq : Sy.card + (commonNeigh G x y).card + 1 = 6 := by
          have h := rightPrivateNeigh_card_eq G hxy
          dsimp only [Sy]
          omega
        have hSy_le3 : Sy.card ≤ 3 := by omega
        have hS_card : S.card = 7 + Sy.card := by
          have h := card_edgeNeighUnion_eq G hxy
          dsimp only [S, Sy] at hSy_eq ⊢
          omega
        have hdisj_SS' : Disjoint S S' := by
          rw [Finset.disjoint_right]
          intro v hv
          exact ((mem_secondShellFinset G).mp hv).2
        have hU_card : U.card = 7 + Sy.card + S'.card := by
          dsimp [U]
          rw [Finset.card_union_of_disjoint hdisj_SS', hS_card]
        have hU_ne : U.Nonempty :=
          ⟨x, Finset.mem_union_left _ ((mem_edgeNeighUnion G).mpr (Or.inl rfl))⟩
        have hF1_r : (F1.card : ℝ) ≤ (17 / 6 : ℝ) * ((Fintype.card V : ℝ) - (U.card : ℝ)) := by
          have hIH_U := induce_compl_edgeSet_le_of_nonempty hpl hfree hIH hU_ne
          rw [ncard_induce_compl_edgeSet_eq, Nat.cast_sub (Finset.card_le_univ U)] at hIH_U
          exact hIH_U
        have hF2_le : F2.card ≤ 15 + 3 * Sy.card := by
          have hS_nat : Nat.card (S : Set V) = S.card := by
            rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
          have hEuler := (planar_ncard_edgeSet_le (hpl.induce (S : Set V)) (by omega)).1
          rw [hS_nat, ncard_induce_edgeSet_eq] at hEuler
          dsimp only [F2] at hEuler ⊢
          omega
        obtain ⟨hdeg4, hS4_le⟩ :=
          secondShell_degree_le_four_and_card_degFour_le hpl hfree hxy hx6 hy6 hcomm2
        have hF3_le : F3.card ≤ 3 * S'.card + Sy.card := by
          have hS4_sub : S4 ⊆ S' := fun v hv ↦ ((mem_secondShellDegFour G).mp hv).1
          have hdisj_sdiff : Disjoint (S' \ S4) S4 :=
            Finset.disjoint_left.mpr fun _ hv1 hv2 ↦ (Finset.mem_sdiff.mp hv1).2 hv2
          have hsplit_sum : ∑ v ∈ S', G.degree v =
              (∑ v ∈ S' \ S4, G.degree v) + (∑ v ∈ S4, G.degree v) := by
            rw [← Finset.sum_union hdisj_sdiff, Finset.sdiff_union_of_subset hS4_sub]
          have hle_rest : ∑ v ∈ S' \ S4, G.degree v ≤ 3 * (S' \ S4).card := by
            have heach : ∀ v ∈ S' \ S4, G.degree v ≤ 3 := by
              intro v hv
              obtain ⟨hvS, hv_not4⟩ := Finset.mem_sdiff.mp hv
              have h4 := hdeg4 v hvS
              have hne4 : G.degree v ≠ 4 := fun hEq ↦
                hv_not4 ((mem_secondShellDegFour G).mpr ⟨hvS, hEq⟩)
              omega
            calc ∑ v ∈ S' \ S4, G.degree v ≤ ∑ _v ∈ S' \ S4, 3 := Finset.sum_le_sum heach
              _ = 3 * (S' \ S4).card := by simp [Nat.mul_comm]
          have hle_four : ∑ v ∈ S4, G.degree v = 4 * S4.card := by
            calc ∑ v ∈ S4, G.degree v
                = ∑ _v ∈ S4, 4 := Finset.sum_congr rfl
                    fun v hv ↦ ((mem_secondShellDegFour G).mp hv).2
              _ = 4 * S4.card := by simp [Nat.mul_comm]
          have hsdiff_card : (S' \ S4).card + S4.card = S'.card :=
            Finset.card_sdiff_add_card_eq_card hS4_sub
          have hsum_deg := card_betweenEdgeFinset_univ_right_le_sum_degree G S'
          have hS4_le' : S4.card ≤ Sy.card := hS4_le
          dsimp only [F3]
          omega
        have hC6 := card_secondShellFinset_le hpl hfree hmin3 hmax6 hxy hx6 hy6 hcomm2
        have hC6' : (S'.card : ℝ) ≤ 12 - (3 / 2 : ℝ) * (Sy.card : ℝ) := hC6
        have hU_cast : (U.card : ℝ) = 7 + (Sy.card : ℝ) + (S'.card : ℝ) := by
          rw [hU_card]
          push_cast
          ring
        have hSy_r : (Sy.card : ℝ) ≤ 3 := by exact_mod_cast hSy_le3
        have hF23_r : (F2.card : ℝ) + (F3.card : ℝ) ≤
            15 + 4 * (Sy.card : ℝ) + 3 * (S'.card : ℝ) := by
          have hnat : F2.card + F3.card ≤ 15 + 4 * Sy.card + 3 * S'.card := by omega
          exact_mod_cast hnat
        have he_le : (G.edgeSet.ncard : ℝ) ≤ (F1.card : ℝ) + (F2.card : ℝ) + (F3.card : ℝ) := by
          rw [ncard_edgeSet_eq_card_edgeFinset]
          exact_mod_cast hcard_union
        linarith

end MainBound

end Papers.arxiv_2507_11860
