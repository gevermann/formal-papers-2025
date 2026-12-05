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

public import Papers.arxiv_2505_04920.BipartiteFamilies
public import Papers.arxiv_2505_04920.MaxDegree

/-!
# Extremal $3$-Sudoku Characterizations (`n` and `n - 1`) and Non-Leaf Spine Lemmas

Formalization under standard Lean axioms of non-leaf tree/bipartite spine structural lemmas and the
characterizations of connected bipartite graphs of order $n$ satisfying $\mathrm{sn}(G, 3) = n$ and
$\mathrm{sn}(G, 3) = n - 1$ (Theorem 3.2(i)--(ii)) together with the $K_{1, 1}$ boundary
counterexample from Section 3 of Nair, Lakshmanan S., and Arumugam (`arXiv:2505.04920v1`,
`k-sudoku_number.tex`, lines 222--244).

## Main declarations

- **Non-leaf spine structure**:
  - `isTree_of_ncard_isNonLeaf_le_two`: finite connected graphs with at most `2` non-leaf vertices
    are trees.
  - `exists_iso_doubleStar_of_ncard_isNonLeaf_eq_two_of_connected`: finite connected graphs with
    exactly `2` non-leaf vertices are isomorphic to `doubleStar m₁ m₂` (`1 ≤ m₁`, `1 ≤ m₂`,
    `m₁ + m₂ = G.leafSet.ncard`).
  - `exists_isNonLeaf_induced_path_three`: finite connected bipartite graphs with at least `3`
    non-leaf vertices contain an induced $3$-vertex path `u - v - w` of non-leaf vertices.
- **Extremal $3$-Sudoku bounds and characterizations (Theorem 3.2)**:
  - `card_leafFinset_le_kSudokuNumber_three_and_le_card`:
    `G.leafFinset.card ≤ G.kSudokuNumber 3 ∧ G.kSudokuNumber 3 ≤ Fintype.card V`.
  - `kSudokuNumber_three_eq_card_iff`:
    `G.kSudokuNumber 3 = Fintype.card V ↔
      Nonempty (G ≃g completeGraph (Fin 1)) ∨ Nonempty (G ≃g completeGraph (Fin 2))`.
  - `kSudokuNumber_three_eq_card_sub_one_iff`:
    `G.kSudokuNumber 3 = Fintype.card V - 1 ↔
      (∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin m))) ∨
        Nonempty (G ≃g pathGraph 4)`.
  - `kSudokuNumber_completeBipartiteGraph_one_one_three_counterexample`:
    `K_{1, 1}` is connected and bipartite of order `2` with `kSudokuNumber 3 = 2 ≠ 2 - 1`.

## Source correspondence

Corresponds to Section 3 of `k-sudoku_number.tex`
(`arXiv:2505.04920v1`, lines 222--244):
- Theorem 3.2 (lines 222--244):
  - Sandwich bounds: `card_leafFinset_le_kSudokuNumber_three_and_le_card`.
  - Part (i): `kSudokuNumber_three_eq_card_iff`.
  - Part (ii): `kSudokuNumber_three_eq_card_sub_one_iff` and
    `kSudokuNumber_completeBipartiteGraph_one_one_three_counterexample`.

## Formalization Notes

One boundary statement discrepancy occurs in Theorem 3.2(ii) (`k-sudoku_number.tex`, line 229):
Theorem 3.2(ii) omits the condition $n \ge 2$ on the star $K_{1, n}$, whereas $K_{1, 1} \cong K_2$
is connected and bipartite of order $2$ and satisfies $\mathrm{sn}(K_{1, 1}, 3) = 2 \ne 1$
(`kSudokuNumber_completeBipartiteGraph_one_one_three_counterexample`). Restricting the star branch
to `2 ≤ m` restores the exact equivalence (`kSudokuNumber_three_eq_card_sub_one_iff`).
-/

public section

namespace Papers.arxiv_2505_04920

open SimpleGraph

/-! ### 1. Non-Leaf Spine Structural Lemmas -/

section NonLeafSpine

/-- Every finite connected graph with at most two non-leaf vertices is a tree. -/
lemma isTree_of_ncard_isNonLeaf_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hle : {u : V | G.IsNonLeaf u}.ncard ≤ 2) :
    G.IsTree := by
  refine ⟨hconn, fun v p hp ↦ ?_⟩
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ u _ hvu q =>
    obtain ⟨hq_path, hnot_edge⟩ := (Walk.cons_isCycle_iff q hvu).mp hp
    cases q with
    | nil => exact G.ne_of_adj hvu rfl
    | @cons _ w _ huw q' =>
      cases q' with
      | nil => exact hnot_edge (List.mem_singleton.mpr Sym2.eq_swap)
      | @cons _ z _ hwz q'' =>
        have hnodup : (u :: w :: q''.support).Nodup := hq_path.support_nodup
        obtain ⟨hu_notin, hnodup_w⟩ := List.nodup_cons.mp hnodup
        obtain ⟨hw_notin, _⟩ := List.nodup_cons.mp hnodup_w
        have huv : u ≠ v := (G.ne_of_adj hvu).symm
        have huw_ne : u ≠ w := G.ne_of_adj huw
        have hwv_ne : w ≠ v := fun h ↦ hw_notin (h ▸ q''.end_mem_support)
        have huz_ne : u ≠ z := fun h ↦
          hu_notin (List.mem_cons_of_mem w (h ▸ q''.start_mem_support))
        have hu_nl : G.IsNonLeaf u := isNonLeaf_iff.mpr ⟨v, hvu.symm, w, huw, hwv_ne.symm⟩
        have hw_nl : G.IsNonLeaf w := isNonLeaf_iff.mpr ⟨u, huw.symm, z, hwz, huz_ne⟩
        have hv_nl : G.IsNonLeaf v := by
          cases hrev : (Walk.cons huw (Walk.cons hwz q'')).reverse with
          | nil =>
            have hlen := congrArg Walk.length hrev
            simp at hlen
          | @cons _ x _ hvx _ =>
            have hxu : x ≠ u := fun h ↦ by
              subst h
              have hedge : s(v, x) ∈ (Walk.cons huw (Walk.cons hwz q'')).reverse.edges := by
                rw [hrev]; exact List.mem_cons_self
              rw [Walk.edges_reverse, List.mem_reverse] at hedge
              exact hnot_edge hedge
            exact isNonLeaf_iff.mpr ⟨u, hvu, x, hvx, hxu.symm⟩
        have hsub : ({u, w, v} : Set V) ⊆ {x : V | G.IsNonLeaf x} := by
          intro x hx
          rcases hx with rfl | rfl | rfl
          · exact hu_nl
          · exact hw_nl
          · exact hv_nl
        have h3 : 3 ≤ ({u, w, v} : Set V).ncard := by
          rw [Set.ncard_insert_of_notMem (by simp [huw_ne, huv]), Set.ncard_pair hwv_ne]
        have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
        omega

/-- Every finite connected graph with exactly two non-leaf vertices is isomorphic to a double star
`doubleStar m₁ m₂` with `1 ≤ m₁`, `1 ≤ m₂`, and `m₁ + m₂ = G.leafSet.ncard`. -/
theorem exists_iso_doubleStar_of_ncard_isNonLeaf_eq_two_of_connected {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (h2 : {u : V | G.IsNonLeaf u}.ncard = 2) :
    ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m₁ + m₂ = G.leafSet.ncard ∧
      Nonempty (G ≃g doubleStar m₁ m₂) := by
  have htree := isTree_of_ncard_isNonLeaf_le_two hconn h2.le
  obtain ⟨u₁, u₂, hne, hu₁, hu₂, hsum, hiso⟩ :=
    htree.exists_iso_doubleStar_of_ncard_isNonLeaf_eq_two h2
  have h3 : 3 ≤ Nat.card V := three_le_card_of_isNonLeaf hu₁
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hset : {u : V | G.IsNonLeaf u} = {u₁, u₂} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ (by rw [h2, Set.ncard_pair hne])
      (Set.toFinite _)).symm
    intro x hx
    rcases hx with rfl | rfl
    · exact hu₁
    · exact hu₂
  have hpos_of : ∀ {x y : V}, x ≠ y → G.IsNonLeaf x →
      ({u : V | G.IsNonLeaf u} = {x, y}) → 1 ≤ (G.leafNeighbors x).ncard := by
    intro x y hxy hx hpair
    obtain ⟨a, ha, b, hb, hab⟩ := isNonLeaf_iff.mp hx
    have hex : ∃ w, G.Adj x w ∧ w ≠ y := by
      by_cases hay : a = y
      · exact ⟨b, hb, fun hby ↦ hab (hay.trans hby.symm)⟩
      · exact ⟨a, ha, hay⟩
    obtain ⟨w, hxw, hwy⟩ := hex
    have hw_leaf : G.IsLeaf w := by
      by_contra hnl
      have hmem : w ∈ ({u : V | G.IsNonLeaf u} : Set V) :=
        (isNonLeaf_iff_not_isLeaf hconn).mpr hnl
      rw [hpair] at hmem
      rcases hmem with rfl | rfl
      · exact G.ne_of_adj hxw rfl
      · exact hwy rfl
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, mem_leafNeighbors_iff.mpr ⟨hxw, hw_leaf⟩⟩
  have hm₁ : 1 ≤ (G.leafNeighbors u₁).ncard := hpos_of hne hu₁ hset
  have hm₂ : 1 ≤ (G.leafNeighbors u₂).ncard :=
    hpos_of hne.symm hu₂ (by rw [hset, Set.pair_comm])
  exact ⟨(G.leafNeighbors u₁).ncard, (G.leafNeighbors u₂).ncard, hm₁, hm₂, hsum, hiso⟩

/-- In any finite connected bipartite graph with at least `3` non-leaf vertices, the non-leaf
vertices contain an induced $3$-vertex path `u - v - w` (`u ≠ w`, `G.Adj u v`, `G.Adj v w`, and
`¬ G.Adj u w`). -/
theorem exists_isNonLeaf_induced_path_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite)
    (h3 : 3 ≤ {x : V | G.IsNonLeaf x}.ncard) :
    ∃ u v w : V, G.IsNonLeaf u ∧ G.IsNonLeaf v ∧ G.IsNonLeaf w ∧
      u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w := by
  classical
  obtain ⟨w₀, hw₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < {x | G.IsNonLeaf x}.ncard)
  have h3V : 3 ≤ Nat.card V := three_le_card_of_isNonLeaf hw₀
  have hntV : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hcompl : G.leafSetᶜ = {x : V | G.IsNonLeaf x} :=
    Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hconn).symm
  have h3c : 3 ≤ (G.leafSetᶜ : Set V).ncard := by rwa [hcompl]
  have hpre : (G.induce G.leafSetᶜ).Preconnected := hconn.preconnected.induce_compl_leafSet
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ :=
    Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < (G.leafSetᶜ : Set V).ncard)
  obtain ⟨p₀⟩ := hpre ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩
  cases p₀ with
  | nil => exact False.elim (hab₀ rfl)
  | @cons _ x₁ _ hx₀₁ _ =>
    let x₀ : (G.leafSetᶜ : Set V) := ⟨a₀, ha₀⟩
    have hx_ne : x₀ ≠ x₁ := (G.induce G.leafSetᶜ).ne_of_adj hx₀₁
    have hex_z : ∃ z : (G.leafSetᶜ : Set V), z ∉ ({x₀, x₁} : Set (G.leafSetᶜ : Set V)) := by
      by_contra hall
      push Not at hall
      have hle : (Set.univ : Set (G.leafSetᶜ : Set V)).ncard ≤ ({x₀, x₁} : Set _).ncard :=
        Set.ncard_le_ncard (fun z _ ↦ hall z) (Set.toFinite _)
      rw [Set.ncard_univ, Nat.card_coe_set_eq, Set.ncard_pair hx_ne] at hle
      omega
    obtain ⟨z, hz⟩ := hex_z
    obtain ⟨q⟩ := hpre x₀ z
    obtain ⟨d, -, hd₁, hd₂⟩ := q.exists_boundary_dart ({x₀, x₁} : Set _) (Or.inl rfl) hz
    obtain ⟨b⟩ := hbip
    have hnot_tri : ∀ {x y t : V}, G.Adj x y → G.Adj y t → ¬ G.Adj x t := by
      intro x y t hxy hyt hxt
      have h1 := Fin.val_ne_of_ne (b.valid hxy)
      have h2 := Fin.val_ne_of_ne (b.valid hyt)
      have h3' := Fin.val_ne_of_ne (b.valid hxt)
      have := (b x).isLt; have := (b y).isLt; have := (b t).isLt
      omega
    have hnl : ∀ s : (G.leafSetᶜ : Set V), G.IsNonLeaf s.1 :=
      fun s ↦ (isNonLeaf_iff_not_isLeaf hconn).mpr s.2
    rcases hd₁ with hfst0 | hfst1
    · have hadj_vw : G.Adj x₀.1 d.snd.1 := hfst0 ▸ d.adj
      have huw : x₁.1 ≠ d.snd.1 := fun h ↦ hd₂ (Or.inr (Subtype.ext h.symm))
      exact ⟨x₁.1, x₀.1, d.snd.1, hnl x₁, hnl x₀, hnl d.snd, huw,
        hx₀₁.symm, hadj_vw, hnot_tri hx₀₁.symm hadj_vw⟩
    · have hadj_vw : G.Adj x₁.1 d.snd.1 := hfst1 ▸ d.adj
      have huw : x₀.1 ≠ d.snd.1 := fun h ↦ hd₂ (Or.inl (Subtype.ext h.symm))
      exact ⟨x₀.1, x₁.1, d.snd.1, hnl x₀, hnl x₁, hnl d.snd, huw,
        hx₀₁, hadj_vw, hnot_tri hx₀₁ hadj_vw⟩

end NonLeafSpine

/-! ### 3. Extremal $3$-Sudoku Characterizations (`n` and `n - 1`) and `K_{1, 1}` Counterexample -/

section ExtremalCharacterizations

private def starOptionIsoCompleteBipartite (m : ℕ) :
    starGraph (none : Option (Fin m)) ≃g completeBipartiteGraph (Fin 1) (Fin m) where
  toFun
    | none => Sum.inl 0
    | some i => Sum.inr i
  invFun
    | Sum.inl _ => none
    | Sum.inr i => some i
  left_inv
    | none => rfl
    | some _ => rfl
  right_inv
    | Sum.inl i => by rw [Subsingleton.elim i 0]
    | Sum.inr _ => rfl
  map_rel_iff' {a b} := by
    rcases a with _ | i <;> rcases b with _ | j <;> simp [starGraph_adj]

/-- For every finite bipartite graph `G`, the number of pendant vertices `G.leafFinset.card` bounds
`G.kSudokuNumber 3` below and the vertex order `Fintype.card V` bounds `G.kSudokuNumber 3`
above. -/
theorem card_leafFinset_le_kSudokuNumber_three_and_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) :
    G.leafFinset.card ≤ G.kSudokuNumber 3 ∧ G.kSudokuNumber 3 ≤ Fintype.card V :=
  ⟨card_leafFinset_le_kSudokuNumber (hbip.mono (by omega)) (by omega), G.kSudokuNumber_le_card 3⟩

/-- On a finite connected graph `G`, `G.kSudokuNumber 3 = Fintype.card V` holds if and only if `G`
is isomorphic to `completeGraph (Fin 1)` or `completeGraph (Fin 2)`. -/
theorem kSudokuNumber_three_eq_card_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.kSudokuNumber 3 = Fintype.card V ↔
      Nonempty (G ≃g completeGraph (Fin 1)) ∨ Nonempty (G ≃g completeGraph (Fin 2)) := by
  classical
  rw [kSudokuNumber_eq_card_iff_of_connected hconn 3]
  refine ⟨fun hΔ ↦ ?_, fun h ↦ ?_⟩
  · have hne : Nonempty V := hconn.nonempty
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hle2 : Fintype.card V ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ Nat.card V := by rw [Nat.card_eq_fintype_card]; omega
      obtain ⟨v, hv⟩ := hconn.exists_isNonLeaf h3
      have hdeg2 : 2 ≤ G.degree v := isNonLeaf_iff_two_le_degree.mp hv
      have hdegΔ : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
      omega
    rcases (by omega : Fintype.card V = 1 ∨ Fintype.card V = 2) with h1 | h2
    · left
      let e : V ≃ Fin 1 := Fintype.equivFinOfCardEq h1
      have hss : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.le
      exact ⟨⟨e, fun {x y} ↦ by
        rw [Subsingleton.elim x y]
        exact iff_of_false (completeGraph (Fin 1)).irrefl G.irrefl⟩⟩
    · right
      let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq h2
      refine ⟨⟨e, fun {x y} ↦ ?_⟩⟩
      change e x ≠ e y ↔ G.Adj x y
      rw [e.injective.ne_iff]
      refine ⟨fun hxy ↦ ?_, G.ne_of_adj⟩
      obtain ⟨p⟩ := hconn.preconnected x y
      cases p with
      | nil => exact False.elim (hxy rfl)
      | @cons _ z _ hxz _ =>
        have hxz_ne : e x ≠ e z := e.injective.ne (G.ne_of_adj hxz)
        have hxy_ne : e x ≠ e y := e.injective.ne hxy
        have heq_ez : e z = e y := by
          have := (e x).isLt; have := (e y).isLt; have := (e z).isLt
          have h1 := Fin.val_ne_of_ne hxz_ne
          have h2' := Fin.val_ne_of_ne hxy_ne
          exact Fin.ext (by omega)
        exact e.injective heq_ez ▸ hxz
  · have hdeg_le : G.maxDegree ≤ 1 := by
      rcases h with h1 | h2
      · obtain ⟨e⟩ := h1
        refine G.maxDegree_le_of_forall_degree_le 1 fun v ↦ ?_
        have hcard : Fintype.card V = 1 := by simpa using Fintype.card_congr e.toEquiv
        have hlt := G.degree_lt_card_verts v
        omega
      · obtain ⟨e⟩ := h2
        refine G.maxDegree_le_of_forall_degree_le 1 fun v ↦ ?_
        have hcard : Fintype.card V = 2 := by simpa using Fintype.card_congr e.toEquiv
        have hlt := G.degree_lt_card_verts v
        omega
    omega

/-- On a finite connected bipartite graph `G`, `G.kSudokuNumber 3 = Fintype.card V - 1` holds if
and only if `G` is isomorphic either to a star `completeBipartiteGraph (Fin 1) (Fin m)` with
`2 ≤ m` or to `pathGraph 4`. -/
theorem kSudokuNumber_three_eq_card_sub_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) :
    G.kSudokuNumber 3 = Fintype.card V - 1 ↔
      (∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin m))) ∨
        Nonempty (G ≃g pathGraph 4) := by
  classical
  refine ⟨fun hsn ↦ ?_, fun h ↦ ?_⟩
  · have hne : Nonempty V := hconn.nonempty
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    have h3 : 3 ≤ Fintype.card V := by
      by_contra hlt3
      have hΔ : G.maxDegree ≤ 1 :=
        G.maxDegree_le_of_forall_degree_le 1 fun v ↦ by
          have := G.degree_lt_card_verts v
          omega
      have hfull := (kSudokuNumber_eq_card_iff_of_connected hconn 3).mpr (by omega)
      omega
    have h3_nat : 3 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hcompl : {x : V | G.IsNonLeaf x} = G.leafSetᶜ :=
      Set.ext fun _ ↦ isNonLeaf_iff_not_isLeaf hconn
    let r := {x : V | G.IsNonLeaf x}.ncard
    have hpart : G.leafSet.ncard + r = Fintype.card V := by
      dsimp only [r]
      rw [hcompl]
      simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl G.leafSet
    have hleaf_le : G.leafSet.ncard ≤ G.kSudokuNumber 3 :=
      ncard_leafSet_le_kSudokuNumber (hbip.mono (by omega)) (by omega)
    have hr1 : 1 ≤ r := by omega
    rcases (by omega : r = 1 ∨ r = 2 ∨ 3 ≤ r) with hr_one | hr_two | hr_three
    · have htree := isTree_of_ncard_isNonLeaf_le_two hconn (by omega)
      obtain ⟨c, -, -, hleaves, ⟨e₀⟩⟩ := htree.eq_starGraph_of_ncard_isNonLeaf_eq_one hr_one
      let m := (G.leafNeighbors c).ncard
      have hm_eq : m = Fintype.card V - 1 := by
        have hnc : G.leafSet.ncard = m := congrArg Set.ncard hleaves
        omega
      exact Or.inl ⟨m, by omega, ⟨e₀.trans (starOptionIsoCompleteBipartite m)⟩⟩
    · obtain ⟨m₁, m₂, hm₁, hm₂, hsum, ⟨e⟩⟩ :=
        exists_iso_doubleStar_of_ncard_isNonLeaf_eq_two_of_connected hconn hr_two
      have hcard_eq : Fintype.card V = m₁ + m₂ + 2 := by
        have hc := Fintype.card_congr e.toEquiv
        simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hc
        omega
      have hsn_ds : (doubleStar m₁ m₂).kSudokuNumber 3 = m₁ + m₂ + 1 := by
        rw [← e.kSudokuNumber_eq, hsn, hcard_eq]
        omega
      rw [kSudokuNumber_doubleStar_three hm₁ hm₂] at hsn_ds
      by_cases h11 : m₁ = 1 ∧ m₂ = 1
      · rcases h11 with ⟨rfl, rfl⟩
        right
        exact ⟨e.trans ((pathGraphTwoCoronaBotIsoDoubleStar 1).symm.trans
          pathGraphTwoCoronaBotFinOneIso)⟩
      · simp only [h11, ↓reduceIte] at hsn_ds
        omega
    · exfalso
      obtain ⟨u, v, w, hu_nl, -, hw_nl, huw, huv, hvw, -⟩ :=
        exists_isNonLeaf_induced_path_three hconn hbip hr_three
      have hex_other : ∀ {x : V}, G.IsNonLeaf x → ∃ x', G.Adj x x' ∧ x' ≠ v := by
        intro x hx
        obtain ⟨a, ha, b, hb, hab⟩ := isNonLeaf_iff.mp hx
        by_cases hav : a = v
        · exact ⟨b, hb, fun hbv ↦ hab (hav.trans hbv.symm)⟩
        · exact ⟨a, ha, hav⟩
      obtain ⟨u', huu', hu'v⟩ := hex_other hu_nl
      obtain ⟨w', hww', hw'v⟩ := hex_other hw_nl
      obtain ⟨b⟩ := hbip
      have hb_two_eq : ∀ {x y z : V}, G.Adj x y → G.Adj y z → b x = b z := by
        intro x y z hxy hyz
        have h1 := Fin.val_ne_of_ne (b.valid hxy)
        have h2 := Fin.val_ne_of_ne (b.valid hyz)
        have := (b x).isLt; have := (b y).isLt; have := (b z).isLt
        exact Fin.ext (by omega)
      have hbu'_eq_bv : b u' = b v := hb_two_eq huu'.symm huv
      have hbw'_eq_bv : b w' = b v := hb_two_eq hww'.symm hvw.symm
      have hu'w : u' ≠ w := fun h ↦ b.valid hvw (hbu'_eq_bv.symm.trans (h ▸ rfl))
      have hw'u : w' ≠ u := fun h ↦ b.valid huv.symm (hbw'_eq_bv.symm.trans (h ▸ rfl))
      let c : G.Coloring (Fin 3) :=
        Coloring.mk (fun z ↦ if z = v then 2 else if b z = b v then 0 else 1) fun {x y} hxy ↦ by
          by_cases hxv : x = v
          · have hyv : y ≠ v := hxv ▸ (G.ne_of_adj hxy).symm
            simp only [hxv, hyv, ↓reduceIte]; split_ifs <;> decide
          · by_cases hyv : y = v
            · simp only [hxv, hyv, ↓reduceIte]; split_ifs <;> decide
            · simp only [hxv, hyv, ↓reduceIte]
              have hne_b : b x ≠ b y := b.valid hxy
              by_cases hbx : b x = b v
              · have hby : b y ≠ b v := fun h ↦ hne_b (hbx.trans h.symm)
                simp only [hbx, hby, ↓reduceIte]; decide
              · have hby : b y = b v := by
                  have h1 := Fin.val_ne_of_ne hne_b
                  have h2 := Fin.val_ne_of_ne hbx
                  have := (b x).isLt; have := (b y).isLt; have := (b v).isLt
                  exact Fin.ext (by omega)
                simp only [hbx, hby, ↓reduceIte]; decide
      have hcol_u : c v ≠ c u' := by
        change (if v = v then (2 : Fin 3) else _) ≠
          (if u' = v then 2 else if b u' = b v then 0 else 1)
        simp only [hu'v, hbu'_eq_bv, ↓reduceIte]; decide
      have hcol_w : c v ≠ c w' := by
        change (if v = v then (2 : Fin 3) else _) ≠
          (if w' = v then 2 else if b w' = b v then 0 else 1)
        simp only [hw'v, hbw'_eq_bv, ↓reduceIte]; decide
      have hle := kSudokuNumber_three_le_card_sub_two_of_forced_pair c huw
        huv huu' (G.ne_of_adj hvw) hu'w hcol_u
        hvw.symm hww' (G.ne_of_adj huv).symm hw'u hcol_w
      omega
  · rcases h with ⟨m, hm, hm_iso⟩ | h4
    · obtain ⟨e⟩ := hm_iso
      have hcard : Fintype.card V = 1 + m := by simpa using Fintype.card_congr e.toEquiv
      rw [e.kSudokuNumber_eq, kSudokuNumber_completeBipartiteGraph_one_three hm, hcard]
      omega
    · obtain ⟨e⟩ := h4
      have hcard : Fintype.card V = 4 := by simpa using Fintype.card_congr e.toEquiv
      rw [e.kSudokuNumber_eq, kSudokuNumber_pathGraph_three (by omega : 1 ≤ 4), hcard]

/-- Boundary counterexample on `K_{1, 1}` (`completeBipartiteGraph (Fin 1) (Fin 1)`): `K_{1, 1}` is
connected and bipartite of order `2`, yet its `3`-Sudoku number equals `2` rather than
`Fintype.card (Fin 1 ⊕ Fin 1) - 1 = 1`. -/
theorem kSudokuNumber_completeBipartiteGraph_one_one_three_counterexample :
    (completeBipartiteGraph (Fin 1) (Fin 1)).Connected ∧
      (completeBipartiteGraph (Fin 1) (Fin 1)).IsBipartite ∧
      (completeBipartiteGraph (Fin 1) (Fin 1)).kSudokuNumber 3 = 2 ∧
      (completeBipartiteGraph (Fin 1) (Fin 1)).kSudokuNumber 3 ≠
        Fintype.card (Fin 1 ⊕ Fin 1) - 1 := by
  classical
  let K := completeBipartiteGraph (Fin 1) (Fin 1)
  have hconn : K.Connected := by
    refine (connected_iff_exists_forall_reachable K).mpr ⟨Sum.inl 0, fun x ↦ ?_⟩
    rcases x with i | j
    · rw [Subsingleton.elim i 0]
    · rw [Subsingleton.elim j 0]
      exact Adj.reachable (by simp [K])
  have hbip : K.IsBipartite :=
    ⟨Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) fun {x y} hxy ↦ by
      rcases x with i | j <;> rcases y with i' | j' <;> simp [K] at hxy ⊢⟩
  have hΔ : K.maxDegree ≤ 1 :=
    K.maxDegree_le_of_forall_degree_le 1 fun v ↦ by
      have hlt := K.degree_lt_card_verts v
      have hcard : Fintype.card (Fin 1 ⊕ Fin 1) = 2 := by decide
      omega
  have hsn : K.kSudokuNumber 3 = 2 := by
    have hfull := (kSudokuNumber_eq_card_iff_of_connected hconn 3).mpr (by omega)
    simpa using hfull
  exact ⟨hconn, hbip, hsn, by rw [hsn]; decide⟩

end ExtremalCharacterizations

end Papers.arxiv_2505_04920
