module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manju S Nair, Aparna Lakshmanan S, S
   Arumugam, "The k-Sudoku Number of Graphs", arXiv:2505.04920,
   https://arxiv.org/abs/2505.04920v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04920.ExtremalSubTwoFourCycle
public import Papers.arxiv_2505_04920.ExtremalSubTwoThreeNonLeaf

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Full Characterization of Connected Bipartite Graphs with $\mathrm{sn}(G, 3) = n - 2$

Formalization under standard Lean axioms of the complete characterization in Theorem 3.3 of
Manju S Nair, Aparna Lakshmanan S., and S Arumugam, *The $k$-Sudoku Number of Graphs*
(`arXiv:2505.04920v1`, `k-sudoku_number.tex`, lines 245--320):
for any finite connected bipartite graph $G = (V, E)$, $\mathrm{sn}(G, 3) = |V| - 2$ if and only
if $G$ is isomorphic to one of:
1. a double star `doubleStar m₁ m₂` with `1 ≤ m₁`, `1 ≤ m₂`, and `¬ (m₁ = 1 ∧ m₂ = 1)`,
2. `pathGraph 5` or `pathGraph 6`,
3. `cycleGraph 4`,
4. `attachGraph (cycleGraph 4) i Set.univ (⊥ : SimpleGraph Unit)` for some `i : Fin 4`,
5. `attachGraph (pathGraph 4) i Set.univ (⊥ : SimpleGraph (Fin l))` for `i ∈ {0, 3}` and `1 < l`,
6. `attachGraph (pathGraph 5) 2 Set.univ (⊥ : SimpleGraph Unit)`.

## Main declarations

- `kSudokuNumber_three_eq_card_sub_two_iff`: full characterization of finite connected bipartite
  graphs `G` satisfying `G.kSudokuNumber 3 = Fintype.card V - 2`.

## Source correspondence

Corresponds to Theorem 3.3 (`k-sudoku_number.tex`, `arXiv:2505.04920v1`, lines 245--320),
combining the forward evaluations (`BipartiteFamilies`, `AttachedFamilies`), Case I (`r = 2`,
`ExtremalForcing`), Case II (`r = 3`, `ExtremalSubTwoThreeNonLeaf`), Case III Subcases I--II
(`r ≥ 4`, $C_4$-free), and Case III Subcase III (`r ≥ 4`, $C_4$-containing,
`ExtremalSubTwoFourCycle`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_04920

open SimpleGraph

section ExtremalSubTwoChar

private lemma bicoloring_two_step {V : Type*} {G : SimpleGraph V} (b : G.Coloring (Fin 2))
    {p q r : V} (hpq : G.Adj p q) (hqr : G.Adj q r) : b p = b r := by
  have h1 := Fin.val_ne_of_ne (b.valid hpq)
  have h2 := Fin.val_ne_of_ne (b.valid hqr)
  have := (b p).isLt; have := (b q).isLt; have := (b r).isLt
  exact Fin.ext (by omega)

private lemma bicoloring_path_four {V : Type*} {G : SimpleGraph V} (b : G.Coloring (Fin 2))
    {x u v w : V} (hxu : G.Adj x u) (huv : G.Adj u v) (hvw : G.Adj v w) :
    x ≠ u ∧ u ≠ v ∧ v ≠ w ∧ b x = b v ∧ b u = b w ∧ b u ≠ b v ∧ x ≠ w := by
  have hxu_ne : x ≠ u := G.ne_of_adj hxu
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hvw_ne : v ≠ w := G.ne_of_adj hvw
  have hbx_bv : b x = b v := bicoloring_two_step b hxu huv
  have hbu_bw : b u = b w := bicoloring_two_step b huv hvw
  have hbu_bv : b u ≠ b v := b.valid huv
  have hxw_ne : x ≠ w := fun h ↦ hbu_bv (hbu_bw.trans ((congrArg b h).symm.trans hbx_bv))
  exact ⟨hxu_ne, huv_ne, hvw_ne, hbx_bv, hbu_bw, hbu_bv, hxw_ne⟩

private lemma card_ge_four_of_distinct {V : Type*} [Fintype V] {x u v w : V}
    (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    4 ≤ Fintype.card V := by
  have hsub : ({x, u, v, w} : Set V) ⊆ Set.univ := Set.subset_univ _
  have h4 : ({x, u, v, w} : Set V).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxu, hxv, hxw]),
      Set.ncard_insert_of_notMem (by simp [huv, huw]), Set.ncard_pair hvw]
  have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card, h4] at hnc

private lemma adj_eq_or_eq_of_degree_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v u w : V} (huw : u ≠ w) (hvu : G.Adj v u) (hvw : G.Adj v w)
    (hdeg : G.degree v = 2) : ∀ z : V, G.Adj v z → z = u ∨ z = w := by
  classical
  have hpair : ({u, w} : Finset V) ⊆ G.neighborFinset v := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl
    · exact hvu
    · exact hvw
  have heq := Finset.eq_of_subset_of_card_le hpair
    (by rw [card_neighborFinset_eq_degree, hdeg, Finset.card_pair huw])
  intro z hz
  have hmem : z ∈ G.neighborFinset v := (G.mem_neighborFinset v z).mpr hz
  rw [← heq] at hmem
  simpa using hmem

private lemma not_sn_of_induced_p4_deg_gt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (b : G.Coloring (Fin 2)) {x u v w : V}
    (hx_nl : G.IsNonLeaf x) (hw_nl : G.IsNonLeaf w)
    (hxv_ne : x ≠ v) (huw_ne : u ≠ w)
    (hxu : G.Adj x u) (huv : G.Adj u v) (hvw : G.Adj v w)
    (h3u : 3 ≤ G.degree u)
    (hno_c4 : ∀ a c d e : V, a ≠ c → a ≠ d → a ≠ e → c ≠ d → c ≠ e → d ≠ e →
      G.Adj a c → G.Adj c d → G.Adj d e → ¬ G.Adj e a)
    (hsn : G.kSudokuNumber 3 = Fintype.card V - 2) : False := by
  classical
  obtain ⟨hxu_ne, huv_ne, hvw_ne, _, hbu_bw, hbu_bv, hxw_ne⟩ :=
    bicoloring_path_four b hxu huv hvw
  have hcard4 := card_ge_four_of_distinct hxu_ne hxv_ne hxw_ne huv_ne huw_ne hvw_ne
  obtain ⟨u', huu', hu'x, hu'v⟩ : ∃ u', G.Adj u u' ∧ u' ≠ x ∧ u' ≠ v := by
    by_contra hall
    push Not at hall
    have hsub : G.neighborFinset u ⊆ {x, v} := fun z hz ↦ by
      rw [mem_neighborFinset] at hz
      by_cases hzx : z = x
      · simp [hzx]
      · simp [hall z hz hzx]
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [card_neighborFinset_eq_degree] at hle
    omega
  obtain ⟨x', hxx', hx'u⟩ : ∃ x', G.Adj x x' ∧ x' ≠ u := by
    obtain ⟨p, hp, q, hq, hpq⟩ := isNonLeaf_iff.mp hx_nl
    by_cases hpu : p = u
    · exact ⟨q, hq, fun hqu ↦ hpq (hpu.trans hqu.symm)⟩
    · exact ⟨p, hp, hpu⟩
  obtain ⟨w', hww', hw'v⟩ : ∃ w', G.Adj w w' ∧ w' ≠ v := by
    obtain ⟨p, hp, q, hq, hpq⟩ := isNonLeaf_iff.mp hw_nl
    by_cases hpv : p = v
    · exact ⟨q, hq, fun hqv ↦ hpq (hpv.trans hqv.symm)⟩
    · exact ⟨p, hp, hpv⟩
  have hbu'_bv : b u' = b v := bicoloring_two_step b huu'.symm huv
  have hbw'_bv : b w' = b v := bicoloring_two_step b hww'.symm hvw.symm
  have hbx'_bu : b x' = b u := bicoloring_two_step b hxx'.symm hxu
  have hu'w : u' ≠ w := fun h ↦ hbu_bv (hbu_bw.trans ((congrArg b h).symm.trans hbu'_bv))
  have hnot_wx : ¬ G.Adj w x :=
    hno_c4 x u v w hxu_ne hxv_ne hxw_ne huv_ne huw_ne hvw_ne hxu huv hvw
  have hw'x : w' ≠ x := fun h ↦ hnot_wx (h ▸ hww')
  have hx'w : x' ≠ w := fun h ↦ hnot_wx (h ▸ hxx').symm
  let col : V → Fin 3 := fun z ↦
    if b z = b v then (if z = v then 0 else 1)
    else if z = u ∨ z = w then 2
    else if G.Adj x z then 0
    else 2
  have hvalid : ∀ p q : V, G.Adj p q → col p ≠ col q := by
    have hsym : ∀ p q : V, G.Adj p q → b p = b v → col p ≠ col q := by
      intro p q hpq hbp
      have hbq : b q ≠ b v := fun h ↦ b.valid hpq (hbp.trans h.symm)
      dsimp only [col]
      simp only [hbp, hbq, ↓reduceIte]
      by_cases hpv : p = v
      · subst hpv
        simp only [↓reduceIte]
        by_cases hquw : q = u ∨ q = w
        · simp only [hquw, ↓reduceIte]; decide
        · simp only [hquw, ↓reduceIte]
          push Not at hquw
          have hnot_xq : ¬ G.Adj x q := fun hxq ↦
            hno_c4 x u p q hxu_ne hxv_ne (G.ne_of_adj hxq) huv_ne hquw.1.symm
              (G.ne_of_adj hpq) hxu huv hpq hxq.symm
          simp only [hnot_xq, ↓reduceIte]; decide
      · simp only [hpv, ↓reduceIte]
        split_ifs <;> decide
    intro p q hpq
    by_cases hbp : b p = b v
    · exact hsym p q hpq hbp
    · have hbq : b q = b v := by
        have h1 := Fin.val_ne_of_ne (b.valid hpq)
        have h2 := Fin.val_ne_of_ne hbp
        have := (b p).isLt; have := (b q).isLt; have := (b v).isLt
        exact Fin.ext (by omega)
      exact (hsym q p hpq.symm hbq).symm
  let c : G.Coloring (Fin 3) := Coloring.mk col fun {p q} hpq ↦ hvalid p q hpq
  have hcol_u : c v ≠ c u' := by
    change col v ≠ col u'
    dsimp only [col]
    simp only [hu'v, hbu'_bv, ↓reduceIte]; decide
  have hcol_w : c v ≠ c w' := by
    change col v ≠ col w'
    dsimp only [col]
    simp only [hw'v, hbw'_bv, ↓reduceIte]; decide
  have hcol_x : c u ≠ c x' := by
    change col u ≠ col x'
    dsimp only [col]
    simp only [hbu_bv, hbx'_bu, hx'u, hx'w, hxx', or_self, true_or, ↓reduceIte]; decide
  have hle := kSudokuNumber_three_le_card_sub_three_of_forced_triple c
    huw_ne hxu_ne.symm hxw_ne.symm
    huv huu' hvw_ne hxv_ne.symm hu'w hu'x hcol_u
    hvw.symm hww' hxv_ne.symm hw'x hcol_w
    hxu hxx' hcol_x
  omega

private lemma not_sn_of_induced_p4_end_deg_gt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (b : G.Coloring (Fin 2)) {x u v w : V}
    (hw_nl : G.IsNonLeaf w)
    (hxv_ne : x ≠ v) (huw_ne : u ≠ w)
    (hxu : G.Adj x u) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdeg_v : G.degree v = 2) (h3x : 3 ≤ G.degree x)
    (hno_c4 : ∀ a c d e : V, a ≠ c → a ≠ d → a ≠ e → c ≠ d → c ≠ e → d ≠ e →
      G.Adj a c → G.Adj c d → G.Adj d e → ¬ G.Adj e a)
    (hsn : G.kSudokuNumber 3 = Fintype.card V - 2) : False := by
  classical
  obtain ⟨hxu_ne, huv_ne, hvw_ne, hbx_bv, _, hbu_bv, hxw_ne⟩ :=
    bicoloring_path_four b hxu huv hvw
  have hcard4 := card_ge_four_of_distinct hxu_ne hxv_ne hxw_ne huv_ne huw_ne hvw_ne
  have hnot_wx : ¬ G.Adj w x :=
    hno_c4 x u v w hxu_ne hxv_ne hxw_ne huv_ne huw_ne hvw_ne hxu huv hvw
  have hnei_v := adj_eq_or_eq_of_degree_two huw_ne huv.symm hvw hdeg_v
  have h1_lt_erase : 1 < ((G.neighborFinset x).erase u).card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x u).mpr hxu),
      card_neighborFinset_eq_degree]
    omega
  obtain ⟨x₁, hx₁_mem, x₂, hy₂_mem, hx₁₂⟩ := Finset.one_lt_card.mp h1_lt_erase
  have hxx₁ : G.Adj x x₁ := (G.mem_neighborFinset x x₁).mp (Finset.mem_of_mem_erase hx₁_mem)
  have hx₁u : x₁ ≠ u := Finset.ne_of_mem_erase hx₁_mem
  have hxx₂ : G.Adj x x₂ := (G.mem_neighborFinset x x₂).mp (Finset.mem_of_mem_erase hy₂_mem)
  have hx₂u : x₂ ≠ u := Finset.ne_of_mem_erase hy₂_mem
  obtain ⟨w₁, hww₁, hw₁v⟩ : ∃ w₁, G.Adj w w₁ ∧ w₁ ≠ v := by
    obtain ⟨p, hp, q, hq, hpq⟩ := isNonLeaf_iff.mp hw_nl
    by_cases hpv : p = v
    · exact ⟨q, hq, fun hqv ↦ hpq (hpv.trans hqv.symm)⟩
    · exact ⟨p, hp, hpv⟩
  have hbw₁_bv : b w₁ = b v := bicoloring_two_step b hww₁.symm hvw.symm
  have hbx₁_bu : b x₁ = b u := bicoloring_two_step b hxx₁.symm hxu
  have hbx₂_bu : b x₂ = b u := bicoloring_two_step b hxx₂.symm hxu
  have hx₁w : x₁ ≠ w := fun h ↦ hnot_wx (h ▸ hxx₁).symm
  have hx₂w : x₂ ≠ w := fun h ↦ hnot_wx (h ▸ hxx₂).symm
  let col : V → Fin 3 := fun z ↦
    if b z = b v then (if z = v then 1 else 2)
    else if z = x₂ then 1
    else 0
  have hvalid : ∀ p q : V, G.Adj p q → col p ≠ col q := by
    have hsym : ∀ p q : V, G.Adj p q → b p = b v → col p ≠ col q := by
      intro p q hpq hbp
      have hbq : b q ≠ b v := fun h ↦ b.valid hpq (hbp.trans h.symm)
      dsimp only [col]
      simp only [hbp, hbq, ↓reduceIte]
      by_cases hpv : p = v
      · subst hpv
        simp only [↓reduceIte]
        rcases hnei_v q hpq with rfl | rfl
        · simp only [hx₂u.symm, ↓reduceIte]; decide
        · simp only [hx₂w.symm, ↓reduceIte]; decide
      · simp only [hpv, ↓reduceIte]
        split_ifs <;> decide
    intro p q hpq
    by_cases hbp : b p = b v
    · exact hsym p q hpq hbp
    · have hbq : b q = b v := by
        have h1 := Fin.val_ne_of_ne (b.valid hpq)
        have h2 := Fin.val_ne_of_ne hbp
        have := (b p).isLt; have := (b q).isLt; have := (b v).isLt
        exact Fin.ext (by omega)
      exact (hsym q p hpq.symm hbq).symm
  let c : G.Coloring (Fin 3) := Coloring.mk col fun {p q} hpq ↦ hvalid p q hpq
  have hcol_x : c x₁ ≠ c x₂ := by
    change col x₁ ≠ col x₂
    dsimp only [col]
    simp only [hbu_bv, hbx₁_bu, hbx₂_bu, hx₁₂, ↓reduceIte]; decide
  have hcol_u : c x ≠ c v := by
    change col x ≠ col v
    dsimp only [col]
    simp only [hbx_bv, hxv_ne, ↓reduceIte]; decide
  have hcol_w : c v ≠ c w₁ := by
    change col v ≠ col w₁
    dsimp only [col]
    simp only [hbw₁_bv, hw₁v, ↓reduceIte]; decide
  have hle := kSudokuNumber_three_le_card_sub_three_of_forced_triple c hxu_ne hxw_ne huw_ne
    hxx₁ hxx₂ hx₁u hx₁w hx₂u hx₂w hcol_x
    hxu.symm huv hxw_ne hvw_ne hcol_u
    hvw.symm hww₁ hcol_w
  omega

private lemma not_sn_of_induced_p4_deg_two_ext {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (b : G.Coloring (Fin 2)) {x u v w : V}
    (hxv_ne : x ≠ v) (huw_ne : u ≠ w)
    (hxu : G.Adj x u) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdeg_x : G.degree x = 2) (hdeg_u : G.degree u = 2)
    (hdeg_v : G.degree v = 2) (hdeg_w : G.degree w = 2)
    (hno_c4 : ∀ a c d e : V, a ≠ c → a ≠ d → a ≠ e → c ≠ d → c ≠ e → d ≠ e →
      G.Adj a c → G.Adj c d → G.Adj d e → ¬ G.Adj e a)
    (hsn : G.kSudokuNumber 3 = Fintype.card V - 2) :
    Nonempty (G ≃g pathGraph 6) := by
  classical
  obtain ⟨hxu_ne, huv_ne, hvw_ne, _, _, hbu_bv, hxw_ne⟩ :=
    bicoloring_path_four b hxu huv hvw
  have hnot_wx : ¬ G.Adj w x :=
    hno_c4 x u v w hxu_ne hxv_ne hxw_ne huv_ne huw_ne hvw_ne hxu huv hvw
  have hnei_u := adj_eq_or_eq_of_degree_two hxv_ne hxu.symm huv hdeg_u
  have hnei_v := adj_eq_or_eq_of_degree_two huw_ne huv.symm hvw hdeg_v
  obtain ⟨x₁, hxx₁, hx₁u⟩ : ∃ x₁, G.Adj x x₁ ∧ x₁ ≠ u := by
    have hcard_er : ((G.neighborFinset x).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x u).mpr hxu),
        card_neighborFinset_eq_degree]
      omega
    obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp hcard_er
    have hmem : x₁ ∈ (G.neighborFinset x).erase u := by
      rw [hx₁]; exact Finset.mem_singleton_self x₁
    exact ⟨x₁, (G.mem_neighborFinset x x₁).mp (Finset.mem_of_mem_erase hmem),
      Finset.ne_of_mem_erase hmem⟩
  obtain ⟨w₁, hww₁, hw₁v⟩ : ∃ w₁, G.Adj w w₁ ∧ w₁ ≠ v := by
    have hcard_er : ((G.neighborFinset w).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w v).mpr hvw.symm),
        card_neighborFinset_eq_degree]
      omega
    obtain ⟨w₁, hw₁⟩ := Finset.card_eq_one.mp hcard_er
    have hmem : w₁ ∈ (G.neighborFinset w).erase v := by
      rw [hw₁]; exact Finset.mem_singleton_self w₁
    exact ⟨w₁, (G.mem_neighborFinset w w₁).mp (Finset.mem_of_mem_erase hmem),
      Finset.ne_of_mem_erase hmem⟩
  have hnei_x := adj_eq_or_eq_of_degree_two hx₁u hxx₁ hxu hdeg_x
  have hnei_w := adj_eq_or_eq_of_degree_two hw₁v.symm hvw.symm hww₁ hdeg_w
  have hbx₁_bu : b x₁ = b u := bicoloring_two_step b hxx₁.symm hxu
  have hbw₁_bv : b w₁ = b v := bicoloring_two_step b hww₁.symm hvw.symm
  have hx₁x : x₁ ≠ x := (G.ne_of_adj hxx₁).symm
  have hx₁v : x₁ ≠ v := fun h ↦ hbu_bv (hbx₁_bu.symm.trans (congrArg b h))
  have hx₁w : x₁ ≠ w := fun h ↦ hnot_wx (h ▸ hxx₁).symm
  have hx₁w₁ : x₁ ≠ w₁ := fun h ↦ hbu_bv (hbx₁_bu.symm.trans ((congrArg b h).trans hbw₁_bv))
  have hxw₁ : x ≠ w₁ := fun h ↦ hnot_wx (h ▸ hww₁)
  have huw₁ : u ≠ w₁ := fun h ↦ hbu_bv ((congrArg b h).trans hbw₁_bv)
  have hvw₁ : v ≠ w₁ := hw₁v.symm
  have hww₁_ne : w ≠ w₁ := G.ne_of_adj hww₁
  have hex_branch_false : ∀ {y₁ y a c d z₁ : V},
      G.Adj y₁ y → G.Adj y a → G.Adj a c → G.Adj c d → G.Adj d z₁ →
      y ≠ c → y ≠ z₁ → c ≠ z₁ → a ≠ d → y₁ ≠ a →
      (∃ z₂, G.Adj z₁ z₂ ∧ z₂ ≠ d ∧ z₂ ≠ y₁) → False := by
    intro y₁ y a c d z₁ hy₁y hya hac hcd hdz₁ hyc_ne hyz₁ hcz₁ had_ne hy₁a ⟨z₂, hz₁z₂, hz₂d, hz₂y₁⟩
    have hby₁_ba : b y₁ = b a := bicoloring_two_step b hy₁y hya
    have hba_bd : b a = b d := bicoloring_two_step b hac hcd
    have hbd_bz₂ : b d = b z₂ := bicoloring_two_step b hdz₁ hz₁z₂
    have hbz₂_ba : b z₂ = b a := (hba_bd.trans hbd_bz₂).symm
    have hby_bc : b y = b c := bicoloring_two_step b hya hac
    have hbc_bz₁ : b c = b z₁ := bicoloring_two_step b hcd hdz₁
    have hba_bc : b a ≠ b c := b.valid hac
    have hside_ne : ∀ {p q : V}, b p = b a → b q = b c → p ≠ q :=
      fun hp hq h ↦ hba_bc (hp.symm.trans ((congrArg b h).trans hq))
    have hcard4 := card_ge_four_of_distinct
      (G.ne_of_adj hya) hyc_ne (hside_ne hba_bd.symm hby_bc).symm
      (G.ne_of_adj hac) had_ne (G.ne_of_adj hcd)
    let col : V → Fin 3 := fun q ↦
      if b q = b a then (if q = a ∨ q = z₂ then 1 else 0) else 2
    have hvalid : ∀ p q : V, G.Adj p q → col p ≠ col q := by
      intro p q hpq
      have hne_b : b p ≠ b q := b.valid hpq
      dsimp only [col]
      by_cases hbp : b p = b a
      · have hbq : b q ≠ b a := fun h ↦ hne_b (hbp.trans h.symm)
        simp only [hbp, hbq, ↓reduceIte]
        split_ifs <;> decide
      · have hbq : b q = b a := by
          have h1 := Fin.val_ne_of_ne hne_b
          have h2 := Fin.val_ne_of_ne hbp
          have := (b p).isLt; have := (b q).isLt; have := (b a).isLt
          exact Fin.ext (by omega)
        simp only [hbp, hbq, ↓reduceIte]
        split_ifs <;> decide
    let colG : G.Coloring (Fin 3) := Coloring.mk col fun {p q} hpq ↦ hvalid p q hpq
    have hcol_y : colG y₁ ≠ colG a := by
      change col y₁ ≠ col a
      dsimp only [col]
      simp only [hby₁_ba, hy₁a, hz₂y₁.symm, or_self, true_or, ↓reduceIte]; decide
    have hcol_c : colG a ≠ colG d := by
      change col a ≠ col d
      dsimp only [col]
      simp only [hba_bd.symm, had_ne.symm, hz₂d.symm, or_self, true_or, ↓reduceIte]; decide
    have hcol_z₁ : colG d ≠ colG z₂ := by
      change col d ≠ col z₂
      dsimp only [col]
      simp only [hba_bd.symm, hbz₂_ba, had_ne.symm, hz₂d.symm, or_self, or_true, ↓reduceIte]
      decide
    have hle := kSudokuNumber_three_le_card_sub_three_of_forced_triple colG hyc_ne hyz₁ hcz₁
      hy₁y.symm hya (hside_ne hby₁_ba rfl) (hside_ne hby₁_ba hbc_bz₁.symm)
      (hside_ne rfl rfl) (hside_ne rfl hbc_bz₁.symm) hcol_y
      hac.symm hcd (hside_ne rfl hbc_bz₁.symm) (hside_ne hba_bd.symm hbc_bz₁.symm) hcol_c
      hdz₁.symm hz₁z₂ hcol_z₁
    omega
  by_cases hex_w₂ : ∃ w₂, G.Adj w₁ w₂ ∧ w₂ ≠ w ∧ w₂ ≠ x₁
  · exact False.elim (hex_branch_false hxx₁.symm hxu huv hvw hww₁
      hxv_ne hxw₁ hvw₁ huw_ne hx₁u hex_w₂)
  · push Not at hex_w₂
    by_cases hex_x₂ : ∃ x₂, G.Adj x₁ x₂ ∧ x₂ ≠ x ∧ x₂ ≠ w₁
    · exact False.elim (hex_branch_false hww₁.symm hvw.symm huv.symm hxu.symm hxx₁
        huw_ne.symm hx₁w.symm hx₁u.symm hxv_ne.symm hw₁v hex_x₂)
    · push Not at hex_x₂
      let S₆ : Set V := {x₁, x, u, v, w, w₁}
      have hclosed : ∀ q ∈ S₆, ∀ z : V, G.Adj q z → z ∈ S₆ := by
        intro q hq z hqz
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · by_cases hzx : z = x
          · simp [S₆, hzx]
          · simp [S₆, hex_x₂ z hqz hzx]
        · rcases hnei_x z hqz with rfl | rfl <;> simp [S₆]
        · rcases hnei_u z hqz with rfl | rfl <;> simp [S₆]
        · rcases hnei_v z hqz with rfl | rfl <;> simp [S₆]
        · rcases hnei_w z hqz with rfl | rfl <;> simp [S₆]
        · by_cases hzw : z = w
          · simp [S₆, hzw]
          · simp [S₆, hex_w₂ z hqz hzw]
      have huniv : ∀ z : V, z ∈ S₆ := by
        intro z
        obtain ⟨p⟩ := hconn.preconnected x z
        have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ S₆ → b ∈ S₆ := by
          intro a b q ha
          induction q with
          | nil => exact ha
          | @cons y₁ y₂ y₃ hy₁₂ _ ih => exact ih (hclosed y₁ ha y₂ hy₁₂)
        exact hwalk p (by simp [S₆])
      have hcard6 : Fintype.card V = 6 := by
        have hS₆_eq : S₆ = Set.univ := Set.eq_univ_of_forall huniv
        have hnc : S₆.ncard = 6 := by
          dsimp [S₆]
          rw [Set.ncard_insert_of_notMem (by simp [hx₁x, hx₁u, hx₁v, hx₁w, hx₁w₁]),
            Set.ncard_insert_of_notMem (by simp [hxu_ne, hxv_ne, hxw_ne, hxw₁]),
            Set.ncard_insert_of_notMem (by simp [huv_ne, huw_ne, huw₁]),
            Set.ncard_insert_of_notMem (by simp [hvw_ne, hvw₁]),
            Set.ncard_pair hww₁_ne]
        rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← hS₆_eq, hnc]
      by_cases hadj_w₁x₁ : G.Adj w₁ x₁
      · exfalso
        obtain ⟨e⟩ := iso_cycleGraph_six_of_spine hx₁x hx₁u hx₁v hx₁w hx₁w₁
          hxu_ne hxv_ne hxw_ne hxw₁ huv_ne huw_ne huw₁ hvw_ne hvw₁ hww₁_ne
          hxx₁.symm hxu huv hvw hww₁ hadj_w₁x₁
          (fun z hz ↦ by
            by_cases hzx : z = x
            · exact Or.inl hzx
            · exact Or.inr (hex_x₂ z hz hzx))
          hnei_x hnei_u hnei_v hcard6
        have hsn6 := e.kSudokuNumber_eq 3
        rw [kSudokuNumber_cycleGraph_two_mul_three (by omega : 2 ≤ 3), hsn, hcard6] at hsn6
        omega
      · exact iso_six_vertex_spine hx₁x hx₁u hx₁v hx₁w hx₁w₁
          hxu_ne hxv_ne hxw_ne hxw₁ huv_ne huw_ne huw₁ hvw_ne hvw₁ hww₁_ne
          hxx₁.symm hxu huv hvw hww₁
          (fun z hz ↦ by
            by_cases hzx : z = x
            · exact hzx
            · exact False.elim (hadj_w₁x₁ ((hex_x₂ z hz hzx) ▸ hz.symm)))
          hnei_x hnei_u hnei_v
          (fun z hz ↦ by
            by_cases hzw : z = w
            · exact hzw
            · exact False.elim (hadj_w₁x₁ ((hex_w₂ z hz hzw) ▸ hz)))
          hcard6

/-! ### Main Characterization Theorem (`sn(G, 3) = n - 2`) -/

/-- On a finite connected bipartite graph `G = (V, E)`, `G.kSudokuNumber 3 = Fintype.card V - 2`
holds if and only if `G` is isomorphic to one of:
1. a double star `doubleStar m₁ m₂` with `1 ≤ m₁`, `1 ≤ m₂`, and `¬ (m₁ = 1 ∧ m₂ = 1)`,
2. `pathGraph 5` or `pathGraph 6`,
3. `cycleGraph 4`,
4. `attachGraph (cycleGraph 4) i Set.univ (⊥ : SimpleGraph Unit)` for some `i : Fin 4`,
5. `attachGraph (pathGraph 4) i Set.univ (⊥ : SimpleGraph (Fin l))` for `i ∈ {0, 3}` and `1 < l`,
6. `attachGraph (pathGraph 5) 2 Set.univ (⊥ : SimpleGraph Unit)`. -/
theorem kSudokuNumber_three_eq_card_sub_two_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) :
    G.kSudokuNumber 3 = Fintype.card V - 2 ↔
      (∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ ¬ (m₁ = 1 ∧ m₂ = 1) ∧
          Nonempty (G ≃g doubleStar m₁ m₂)) ∨
        Nonempty (G ≃g pathGraph 5) ∨ Nonempty (G ≃g pathGraph 6) ∨
        Nonempty (G ≃g cycleGraph 4) ∨
        (∃ i : Fin 4,
          Nonempty (G ≃g attachGraph (cycleGraph 4) i Set.univ (⊥ : SimpleGraph Unit))) ∨
        (∃ (i : Fin 4) (l : ℕ), (i = 0 ∨ i = 3) ∧ 1 < l ∧
          Nonempty (G ≃g attachGraph (pathGraph 4) i Set.univ (⊥ : SimpleGraph (Fin l)))) ∨
        Nonempty (G ≃g attachGraph (pathGraph 5) 2 Set.univ (⊥ : SimpleGraph Unit)) := by
  classical
  refine ⟨fun hsn ↦ ?_, fun h ↦ ?_⟩
  · have hne : Nonempty V := hconn.nonempty
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    have h4 : 4 ≤ Fintype.card V := by
      by_contra hlt4
      rcases (by omega : Fintype.card V ≤ 2 ∨ Fintype.card V = 3) with hle2 | hcard3
      · have hΔ : G.maxDegree ≤ 1 :=
          G.maxDegree_le_of_forall_degree_le 1 fun v ↦ by
            have := G.degree_lt_card_verts v
            omega
        have hfull := (kSudokuNumber_eq_card_iff_of_connected hconn 3).mpr (by omega)
        omega
      · obtain ⟨v, hv_nl⟩ := hconn.exists_isNonLeaf (by rw [Nat.card_eq_fintype_card]; omega)
        obtain ⟨w, hvw, u, hvu, hwu_ne⟩ := isNonLeaf_iff.mp hv_nl
        have hw_ne : w ≠ v := (G.ne_of_adj hvw).symm
        have hu_ne : u ≠ v := (G.ne_of_adj hvu).symm
        have ⟨b⟩ := hbip
        have hnot_wu : ¬ G.Adj w u := fun hwu ↦
          b.valid hwu (bicoloring_two_step b hvw.symm hvu)
        have huniv3 : ({v, w, u} : Set V) = Set.univ := by
          have hnc : ({v, w, u} : Set V).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem (by simp [hw_ne.symm, hu_ne.symm]),
              Set.ncard_pair hwu_ne]
          exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
            (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard3, hnc]) (Set.toFinite _)
        have hmem3 : ∀ z : V, z = v ∨ z = w ∨ z = u := fun z ↦ by
          have hz : z ∈ ({v, w, u} : Set V) := huniv3 ▸ Set.mem_univ z
          simpa using hz
        have hw_leaf : G.IsLeaf w := isLeaf_iff.mpr ⟨v, hvw.symm, fun z hzw ↦ by
          rcases hmem3 z with rfl | rfl | rfl
          · rfl
          · exact False.elim (G.irrefl hzw)
          · exact False.elim (hnot_wu hzw)⟩
        have hu_leaf : G.IsLeaf u := isLeaf_iff.mpr ⟨v, hvu.symm, fun z hzu ↦ by
          rcases hmem3 z with rfl | rfl | rfl
          · rfl
          · exact False.elim (hnot_wu hzu.symm)
          · exact False.elim (G.irrefl hzu)⟩
        have hsub_leaf : ({w, u} : Set V) ⊆ G.leafSet := by
          rintro z (rfl | rfl)
          · exact hw_leaf
          · exact hu_leaf
        have h2_le : 2 ≤ G.kSudokuNumber 3 := calc
          2 = ({w, u} : Set V).ncard := (Set.ncard_pair hwu_ne).symm
          _ ≤ G.leafSet.ncard := Set.ncard_le_ncard hsub_leaf (Set.toFinite _)
          _ ≤ G.kSudokuNumber 3 :=
              ncard_leafSet_le_kSudokuNumber (hbip.mono (by omega)) (by omega)
        omega
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hcompl : {x : V | G.IsNonLeaf x} = G.leafSetᶜ :=
      Set.ext fun _ ↦ isNonLeaf_iff_not_isLeaf hconn
    let r := {x : V | G.IsNonLeaf x}.ncard
    have hpart : G.leafSet.ncard + r = Fintype.card V := by
      dsimp only [r]
      rw [hcompl]
      simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl G.leafSet
    have hleaf_le : G.leafSet.ncard ≤ G.kSudokuNumber 3 :=
      ncard_leafSet_le_kSudokuNumber (hbip.mono (by omega)) (by omega)
    have hr2 : 2 ≤ r := by omega
    rcases (by omega : r = 2 ∨ r = 3 ∨ 4 ≤ r) with hr_two | hr_three | hr_four
    · obtain ⟨m₁, m₂, hm₁, hm₂, _, ⟨e⟩⟩ :=
        exists_iso_doubleStar_of_ncard_isNonLeaf_eq_two_of_connected hconn hr_two
      have hcard_eq : Fintype.card V = m₁ + m₂ + 2 := by
        have hc := Fintype.card_congr e.toEquiv
        simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hc
        omega
      have h11 : ¬ (m₁ = 1 ∧ m₂ = 1) := by
        rintro ⟨rfl, rfl⟩
        have hsn_ds : (doubleStar 1 1).kSudokuNumber 3 = 3 :=
          kSudokuNumber_doubleStar_one_one_three
        rw [← e.kSudokuNumber_eq, hsn, hcard_eq] at hsn_ds
        omega
      exact Or.inl ⟨m₁, m₂, hm₁, hm₂, h11, ⟨e⟩⟩
    · rcases char_of_ncard_isNonLeaf_eq_three hconn hbip hr_three hsn with h5 | hp4 | hp5
      · exact Or.inr (Or.inl h5)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp4)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp5)))))
    · by_cases hfour_cyc : ∃ u v w x : V,
          u ≠ v ∧ u ≠ w ∧ u ≠ x ∧ v ≠ w ∧ v ≠ x ∧ w ≠ x ∧
            G.Adj u v ∧ G.Adj v w ∧ G.Adj w x ∧ G.Adj x u
      · obtain ⟨u, v, w, x, huv_ne, huw_ne, hux_ne, hvw_ne, hvx_ne, hwx_ne,
            huv, hvw, hwx, hxu⟩ := hfour_cyc
        rcases eq_cycleGraph_four_or_attachGraph_of_fourCycle hconn hbip
            huv_ne huw_ne hux_ne hvw_ne hvx_ne hwx_ne huv hvw hwx hxu hsn with hc4 | hc4a
        · exact Or.inr (Or.inr (Or.inr (Or.inl hc4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc4a))))
      · push Not at hfour_cyc
        have hno_c4 : ∀ a c d e : V, a ≠ c → a ≠ d → a ≠ e → c ≠ d → c ≠ e → d ≠ e →
            G.Adj a c → G.Adj c d → G.Adj d e → ¬ G.Adj e a :=
          fun a c d e hac had hae hcd hce hde h1 h2 h3 h4 ↦
            hfour_cyc a c d e hac had hae hcd hce hde h1 h2 h3 h4
        obtain ⟨u, v, w, hu_nl, hv_nl, hw_nl, huw_ne, huv, hvw, -⟩ :=
          exists_isNonLeaf_induced_path_three hconn hbip (by omega)
        have huv_ne : u ≠ v := G.ne_of_adj huv
        have hvw_ne : v ≠ w := G.ne_of_adj hvw
        have hex_x : ∃ x : V, G.IsNonLeaf x ∧ x ≠ u ∧ x ≠ v ∧ x ≠ w ∧
            (G.Adj x u ∨ G.Adj x v ∨ G.Adj x w) := by
          have hpre : (G.induce G.leafSetᶜ).Preconnected :=
            hconn.preconnected.induce_compl_leafSet
          have hu_lc : u ∈ G.leafSetᶜ := (isNonLeaf_iff_not_isLeaf hconn).mp hu_nl
          have hv_lc : v ∈ G.leafSetᶜ := (isNonLeaf_iff_not_isLeaf hconn).mp hv_nl
          have hw_lc : w ∈ G.leafSetᶜ := (isNonLeaf_iff_not_isLeaf hconn).mp hw_nl
          let T : Set (G.leafSetᶜ : Set V) := {⟨u, hu_lc⟩, ⟨v, hv_lc⟩, ⟨w, hw_lc⟩}
          have hex_z : ∃ z : (G.leafSetᶜ : Set V), z ∉ T := by
            by_contra hall
            push Not at hall
            have hle := Set.ncard_le_ncard (s := Set.univ) (fun z _ ↦ hall z) (Set.toFinite _)
            have hT_nc : T.ncard = 3 := by
              dsimp [T]
              rw [Set.ncard_insert_of_notMem (by simp [huv_ne, huw_ne]),
                Set.ncard_pair (Subtype.ext_iff.ne.mpr hvw_ne)]
            rw [Set.ncard_univ, Nat.card_coe_set_eq, hT_nc, ← hcompl] at hle
            omega
          obtain ⟨z, hz⟩ := hex_z
          obtain ⟨q⟩ := hpre ⟨v, hv_lc⟩ z
          obtain ⟨d, -, hd₁, hd₂⟩ := q.exists_boundary_dart T (Or.inr (Or.inl rfl)) hz
          have hd_nl : G.IsNonLeaf d.snd.1 := (isNonLeaf_iff_not_isLeaf hconn).mpr d.snd.2
          have hd_ne : d.snd.1 ≠ u ∧ d.snd.1 ≠ v ∧ d.snd.1 ≠ w := ⟨
            fun h ↦ hd₂ (Or.inl (Subtype.ext h)),
            fun h ↦ hd₂ (Or.inr (Or.inl (Subtype.ext h))),
            fun h ↦ hd₂ (Or.inr (Or.inr (Subtype.ext h)))⟩
          refine ⟨d.snd.1, hd_nl, hd_ne.1, hd_ne.2.1, hd_ne.2.2, ?_⟩
          have hadj_dart : G.Adj d.fst.1 d.snd.1 := d.adj
          rcases hd₁ with h1 | h2 | h3
          · have hfst : d.fst.1 = u := congrArg Subtype.val h1
            exact Or.inl (hfst ▸ hadj_dart.symm)
          · have hfst : d.fst.1 = v := congrArg Subtype.val h2
            exact Or.inr (Or.inl (hfst ▸ hadj_dart.symm))
          · have hfst : d.fst.1 = w := congrArg Subtype.val h3
            exact Or.inr (Or.inr (hfst ▸ hadj_dart.symm))
        obtain ⟨x, hx_nl, hxu_ne, hxv_ne, hxw_ne, hxu_or⟩ := hex_x
        obtain ⟨b⟩ := hbip
        rcases hxu_or with hxu | hxv | hxw
        · by_cases h3u : 3 ≤ G.degree u
          · exact False.elim (not_sn_of_induced_p4_deg_gt b hx_nl hw_nl hxv_ne huw_ne
              hxu huv hvw h3u hno_c4 hsn)
          · by_cases h3v : 3 ≤ G.degree v
            · exact False.elim (not_sn_of_induced_p4_deg_gt b hw_nl hx_nl huw_ne.symm hxv_ne.symm
                hvw.symm huv.symm hxu.symm h3v (fun a c d e h1 h2 h3 h4 h5 h6 g1 g2 g3 ↦
                  hno_c4 a c d e h1 h2 h3 h4 h5 h6 g1 g2 g3) hsn)
            · have hdeg_u : G.degree u = 2 := by
                have := isNonLeaf_iff_two_le_degree.mp hu_nl; omega
              have hdeg_v : G.degree v = 2 := by
                have := isNonLeaf_iff_two_le_degree.mp hv_nl; omega
              by_cases h3x : 3 ≤ G.degree x
              · exact False.elim (not_sn_of_induced_p4_end_deg_gt b hw_nl hxv_ne huw_ne
                  hxu huv hvw hdeg_v h3x hno_c4 hsn)
              · by_cases h3w : 3 ≤ G.degree w
                · exact False.elim (not_sn_of_induced_p4_end_deg_gt b hx_nl huw_ne.symm hxv_ne.symm
                    hvw.symm huv.symm hxu.symm hdeg_u h3w hno_c4 hsn)
                · have hdeg_x : G.degree x = 2 := by
                    have := isNonLeaf_iff_two_le_degree.mp hx_nl; omega
                  have hdeg_w : G.degree w = 2 := by
                    have := isNonLeaf_iff_two_le_degree.mp hw_nl; omega
                  exact Or.inr (Or.inr (Or.inl
                    (not_sn_of_induced_p4_deg_two_ext hconn b hxv_ne huw_ne hxu huv hvw
                      hdeg_x hdeg_u hdeg_v hdeg_w hno_c4 hsn)))
        · exfalso
          have hcard4 := card_ge_four_of_distinct hxu_ne hxv_ne hxw_ne huv_ne huw_ne hvw_ne
          have hex_other : ∀ {y : V}, G.IsNonLeaf y → ∃ y', G.Adj y y' ∧ y' ≠ v := by
            intro y hy
            obtain ⟨p, hp, q, hq, hpq⟩ := isNonLeaf_iff.mp hy
            by_cases hpv : p = v
            · exact ⟨q, hq, fun hqv ↦ hpq (hpv.trans hqv.symm)⟩
            · exact ⟨p, hp, hpv⟩
          obtain ⟨u', huu', hu'v⟩ := hex_other hu_nl
          obtain ⟨w', hww', hw'v⟩ := hex_other hw_nl
          obtain ⟨x', hxx', hx'v⟩ := hex_other hx_nl
          have hbu'_bv : b u' = b v := bicoloring_two_step b huu'.symm huv
          have hbw'_bv : b w' = b v := bicoloring_two_step b hww'.symm hvw.symm
          have hbx'_bv : b x' = b v := bicoloring_two_step b hxx'.symm hxv
          have hu'w : u' ≠ w := fun h ↦ b.valid hvw (hbu'_bv.symm.trans (congrArg b h))
          have hu'x : u' ≠ x := fun h ↦ b.valid hxv ((congrArg b h).symm.trans hbu'_bv)
          have hw'x : w' ≠ x := fun h ↦ b.valid hxv ((congrArg b h).symm.trans hbw'_bv)
          let col : V → Fin 3 := fun z ↦
            if z = v then 2 else if b z = b v then 0 else 1
          have hvalid : ∀ p q : V, G.Adj p q → col p ≠ col q := by
            intro p q hpq
            dsimp only [col]
            by_cases hpv : p = v
            · have hqv : q ≠ v := hpv ▸ (G.ne_of_adj hpq).symm
              simp only [hpv, hqv, ↓reduceIte]; split_ifs <;> decide
            · by_cases hqv : q = v
              · simp only [hpv, hqv, ↓reduceIte]; split_ifs <;> decide
              · simp only [hpv, hqv, ↓reduceIte]
                have hne_b : b p ≠ b q := b.valid hpq
                by_cases hbp : b p = b v
                · have hbq : b q ≠ b v := fun h ↦ hne_b (hbp.trans h.symm)
                  simp only [hbp, hbq, ↓reduceIte]; decide
                · have hbq : b q = b v := by
                    have h1 := Fin.val_ne_of_ne hne_b
                    have h2 := Fin.val_ne_of_ne hbp
                    have := (b p).isLt; have := (b q).isLt; have := (b v).isLt
                    exact Fin.ext (by omega)
                  simp only [hbp, hbq, ↓reduceIte]; decide
          let c : G.Coloring (Fin 3) := Coloring.mk col fun {p q} hpq ↦ hvalid p q hpq
          have hcol_u : c v ≠ c u' := by
            change col v ≠ col u'
            dsimp only [col]; simp only [hu'v, hbu'_bv, ↓reduceIte]; decide
          have hcol_w : c v ≠ c w' := by
            change col v ≠ col w'
            dsimp only [col]; simp only [hw'v, hbw'_bv, ↓reduceIte]; decide
          have hcol_x : c v ≠ c x' := by
            change col v ≠ col x'
            dsimp only [col]; simp only [hx'v, hbx'_bv, ↓reduceIte]; decide
          have hle := kSudokuNumber_three_le_card_sub_three_of_forced_triple c
            huw_ne hxu_ne.symm hxw_ne.symm
            huv huu' hvw_ne hxv_ne.symm hu'w hu'x hcol_u
            hvw.symm hww' hxv_ne.symm hw'x hcol_w
            hxv hxx' hcol_x
          omega
        · by_cases h3w : 3 ≤ G.degree w
          · exact False.elim (not_sn_of_induced_p4_deg_gt b hx_nl hu_nl hxv_ne huw_ne.symm
              hxw hvw.symm huv.symm h3w hno_c4 hsn)
          · by_cases h3v : 3 ≤ G.degree v
            · exact False.elim (not_sn_of_induced_p4_deg_gt b hu_nl hx_nl huw_ne hxv_ne.symm
                huv hvw hxw.symm h3v hno_c4 hsn)
            · have hdeg_w : G.degree w = 2 := by
                have := isNonLeaf_iff_two_le_degree.mp hw_nl; omega
              have hdeg_v : G.degree v = 2 := by
                have := isNonLeaf_iff_two_le_degree.mp hv_nl; omega
              by_cases h3x : 3 ≤ G.degree x
              · exact False.elim (not_sn_of_induced_p4_end_deg_gt b hu_nl hxv_ne huw_ne.symm
                  hxw hvw.symm huv.symm hdeg_v h3x hno_c4 hsn)
              · by_cases h3u : 3 ≤ G.degree u
                · exact False.elim (not_sn_of_induced_p4_end_deg_gt b hx_nl huw_ne hxv_ne.symm
                    huv hvw hxw.symm hdeg_w h3u hno_c4 hsn)
                · have hdeg_x : G.degree x = 2 := by
                    have := isNonLeaf_iff_two_le_degree.mp hx_nl; omega
                  have hdeg_u : G.degree u = 2 := by
                    have := isNonLeaf_iff_two_le_degree.mp hu_nl; omega
                  exact Or.inr (Or.inr (Or.inl
                    (not_sn_of_induced_p4_deg_two_ext hconn b hxv_ne huw_ne.symm hxw hvw.symm
                      huv.symm hdeg_x hdeg_w hdeg_v hdeg_u hno_c4 hsn)))
  · rcases h with ⟨m₁, m₂, hm₁, hm₂, h11, hds⟩ | hp5 | hp6 | hc4 | ⟨i, hc4a⟩ |
        ⟨i, l, hi, hl, hp4⟩ | hp5c
    · obtain ⟨e⟩ := hds
      have hcard : Fintype.card V = m₁ + m₂ + 2 := by
        have hc := Fintype.card_congr e.toEquiv
        simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hc
        omega
      rw [e.kSudokuNumber_eq, kSudokuNumber_doubleStar_three_of_ne_one_one hm₁ hm₂ h11, hcard]
      omega
    · obtain ⟨e⟩ := hp5
      have hcard : Fintype.card V = 5 := by simpa using Fintype.card_congr e.toEquiv
      rw [e.kSudokuNumber_eq, kSudokuNumber_pathGraph_three (by omega : 1 ≤ 5), hcard]
    · obtain ⟨e⟩ := hp6
      have hcard : Fintype.card V = 6 := by simpa using Fintype.card_congr e.toEquiv
      rw [e.kSudokuNumber_eq, kSudokuNumber_pathGraph_three (by omega : 1 ≤ 6), hcard]
    · obtain ⟨e⟩ := hc4
      have hcard : Fintype.card V = 4 := by simpa using Fintype.card_congr e.toEquiv
      rw [e.kSudokuNumber_eq, kSudokuNumber_cycleGraph_two_mul_three (by omega : 2 ≤ 2), hcard]
    · obtain ⟨e⟩ := hc4a
      have hcard : Fintype.card V = 5 := by
        have hc := Fintype.card_congr e.toEquiv
        simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hc
        omega
      rw [e.kSudokuNumber_eq, kSudokuNumber_attachGraph_cycleGraph_four_unit_three_at i, hcard]
    · obtain ⟨e⟩ := hp4
      have hcard : Fintype.card V = 4 + l := by
        have hc := Fintype.card_congr e.toEquiv
        simp only [Fintype.card_sum, Fintype.card_fin] at hc
        omega
      rw [e.kSudokuNumber_eq, hcard]
      rcases hi with rfl | rfl
      · rw [kSudokuNumber_attachGraph_pathGraph_four_zero_three hl]; omega
      · rw [kSudokuNumber_attachGraph_pathGraph_four_three hl]; omega
    · obtain ⟨e⟩ := hp5c
      have hcard : Fintype.card V = 6 := by
        have hc := Fintype.card_congr e.toEquiv
        simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hc
        omega
      rw [e.kSudokuNumber_eq, kSudokuNumber_attachGraph_pathGraph_five_center_three, hcard]

end ExtremalSubTwoChar

end Papers.arxiv_2505_04920
