module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Bonte, Gauvain Devillez, Valentin
   Dusollier, Alain Hertz, Hadrien Mélot, "Extremal chemical graphs of maximum degree at most 3
   for 33 degree-based topological indices", arXiv:2501.02246, https://arxiv.org/abs/2501.02246.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02246.Defs

/-!
# Edge-Replacement Infrastructure for Chemical Graph Switching

Shared finite-graph neighborhood and edge-replacement (`switchEdges`) lemmas used across the
order- and size-preserving switching proofs of Section 4 (`\label{lem:V1}`–`\label{lem:V4}`) and
Section 5.1 under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02246.switchEdges`: replaces an edge subset `D` of a `SimpleGraph V` by a
  new edge subset `A`.
- `Papers.arxiv_2501_02246.switchEdges_connected`,
  `Papers.arxiv_2501_02246.switchEdges_degree_eq_of_count`,
  `Papers.arxiv_2501_02246.switchEdges_evalGraph_sub_of_subset`,
  `Papers.arxiv_2501_02246.sum_two_edges`, `Papers.arxiv_2501_02246.sum_three_edges`,
  `Papers.arxiv_2501_02246.sum_four_edges`,
  `Papers.arxiv_2501_02246.contradiction_of_switchEdges`: connectivity, degree-change,
  localized topological-index difference, edge-sum helpers, and optimality-contradiction lemmas
  for `switchEdges`.

## Source correspondence

Corresponds to the edge-switching perturbations in Section 4 and Section 5.1 of
`main.tex` (`arXiv:2501.02246v1`).

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2501_02246

lemma subset_eq_univ_of_closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {S : Finset V} (hne : S.Nonempty)
    (hclosed : ∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S) : S = Finset.univ := by
  ext v; refine ⟨fun _ ↦ Finset.mem_univ v, fun _ ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨p⟩ := hconn u₀ v
  have hw : ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∈ S := by
    intro a b q; induction q with
    | nil => exact id
    | @cons x y z hxy _ ih => exact fun hx ↦ ih (hclosed x hx y hxy)
  exact hw p hu₀

lemma card_lt_absurd_of_closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 7 ≤ Fintype.card V) {S : Finset V} (hne : S.Nonempty)
    (hcard : S.card ≤ 6) (hclosed : ∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S) : False := by
  have huniv := subset_eq_univ_of_closed hconn hne hclosed
  have hle : Fintype.card V ≤ S.card := by rw [← Finset.card_univ, ← huniv]
  omega

lemma exists_adj_of_edgeTypeCount_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {i j : ℕ} (h : 0 < edgeTypeCount G i j) :
    ∃ u v : V, G.Adj u v ∧ G.degree u = i ∧ G.degree v = j := by
  rw [edgeTypeCount_def, Set.ncard_pos] at h
  obtain ⟨e, heG, hedeg⟩ := h
  induction e using Sym2.ind with
  | _ u v =>
    have huv := G.mem_edgeSet.mp heG
    rcases (isEdgeOfDegrees_mk_iff_degree G i j u v).mp hedeg with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨u, v, huv, hu, hv⟩
    · exact ⟨v, u, huv.symm, hv, hu⟩

lemma neighborFinset_eq_singleton_deg_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v)
    (hdeg : G.degree v = 1) :
    G.neighborFinset v = {u} := by
  classical
  refine Finset.eq_singleton_iff_unique_mem.mpr
    ⟨(G.mem_neighborFinset v u).mpr hadj.symm, fun x hx ↦ ?_⟩
  by_contra hxu
  have hc : #({x, u} : Finset V) ≤ #(G.neighborFinset v) :=
    Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨hx, Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset v u).mpr hadj.symm)⟩)
  rw [Finset.card_pair hxu, G.card_neighborFinset_eq_degree, hdeg] at hc; omega

lemma exists_other_neighbor_of_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v)
    (hdeg : G.degree v = 2) :
    ∃ w : V, G.Adj v w ∧ w ≠ u ∧ G.neighborFinset v = {u, w} := by
  have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj.symm
  have hcard : #(G.neighborFinset v \ {u}) = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem), Finset.card_singleton,
      G.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard
  have hw_mem : w ∈ G.neighborFinset v \ {u} := hw_eq ▸ Finset.mem_singleton_self w
  obtain ⟨hw_nbr, hw_ne⟩ := Finset.mem_sdiff.mp hw_mem
  have hset : G.neighborFinset v = {u, w} := by
    ext x
    have hx := Finset.mem_sdiff (a := x) (s := G.neighborFinset v) (t := {u})
    rw [hw_eq, Finset.mem_singleton] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    constructor
    · intro hxv; by_cases hxu : x = u
      · exact Or.inl hxu
      · exact Or.inr (hx.mpr ⟨hxv, hxu⟩)
    · rintro (rfl | rfl)
      · exact hmem
      · exact hw_nbr
  exact ⟨w, (G.mem_neighborFinset v w).mp hw_nbr, Finset.mem_singleton.not.mp hw_ne, hset⟩

lemma exists_two_other_neighbors_of_deg_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v)
    (hdeg : G.degree v = 3) :
    ∃ x y : V, x ≠ y ∧ x ≠ u ∧ y ≠ u ∧ G.Adj v x ∧ G.Adj v y ∧
      G.neighborFinset v = {u, x, y} := by
  have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj.symm
  have hcard : #(G.neighborFinset v \ {u}) = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem), Finset.card_singleton,
      G.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨x, y, hxy, h_eq⟩ := Finset.card_eq_two.mp hcard
  have hx_mem : x ∈ G.neighborFinset v \ {u} := by rw [h_eq]; simp
  have hy_mem : y ∈ G.neighborFinset v \ {u} := by rw [h_eq]; simp
  obtain ⟨hx_nbr, hx_ne⟩ := Finset.mem_sdiff.mp hx_mem
  obtain ⟨hy_nbr, hy_ne⟩ := Finset.mem_sdiff.mp hy_mem
  have hset : G.neighborFinset v = {u, x, y} := by
    ext z
    have hz := Finset.mem_sdiff (a := z) (s := G.neighborFinset v) (t := {u})
    rw [h_eq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    constructor
    · intro hzv; by_cases hzu : z = u
      · exact Or.inl hzu
      · exact Or.inr (hz.mpr ⟨hzv, hzu⟩)
    · rintro (rfl | rfl | rfl)
      · exact hmem
      · exact hx_nbr
      · exact hy_nbr
  exact ⟨x, y, hxy, Finset.mem_singleton.not.mp hx_ne, Finset.mem_singleton.not.mp hy_ne,
    (G.mem_neighborFinset v x).mp hx_nbr, (G.mem_neighborFinset v y).mp hy_nbr, hset⟩

/-- Edge-replacement graph obtained by deleting `D` from `G` and adding `A`. -/
def switchEdges {V : Type*} (G : SimpleGraph V)
    (D A : Finset (Sym2 V)) : SimpleGraph V :=
  (G.deleteEdges (D : Set (Sym2 V))) ⊔ SimpleGraph.fromEdgeSet (A : Set (Sym2 V))

lemma switchEdges_adj {V : Type*} {G : SimpleGraph V}
    {D A : Finset (Sym2 V)} {u v : V} :
    (switchEdges G D A).Adj u v ↔
      (G.Adj u v ∧ s(u, v) ∉ D) ∨ (s(u, v) ∈ A ∧ u ≠ v) := by
  simp [switchEdges, SimpleGraph.deleteEdges_adj]

/-- Decidable adjacency on `switchEdges G D A`. -/
instance instDecidableRelSwitchEdgesAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D A : Finset (Sym2 V)) :
    DecidableRel (switchEdges G D A).Adj :=
  fun u v ↦ decidable_of_iff
    ((G.Adj u v ∧ s(u, v) ∉ D) ∨ (s(u, v) ∈ A ∧ u ≠ v)) switchEdges_adj.symm

lemma switchEdges_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D A : Finset (Sym2 V)}
    (hAnoDiag : ∀ e ∈ A, ¬ e.IsDiag) :
    (switchEdges G D A).edgeFinset = (G.edgeFinset \ D) ∪ A := by
  ext e; induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, switchEdges_adj,
      Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨ha, _⟩)
      · exact Or.inl h
      · exact Or.inr ha
    · rintro (h | ha)
      · exact Or.inl h
      · exact Or.inr ⟨ha, fun heq ↦ hAnoDiag _ ha (heq ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩

lemma card_switchEdges_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D A : Finset (Sym2 V)}
    (hDsub : D ⊆ G.edgeFinset) (hAdisj : Disjoint A G.edgeFinset)
    (hAnoDiag : ∀ e ∈ A, ¬ e.IsDiag) (hcard : #A = #D) :
    #(switchEdges G D A).edgeFinset = #G.edgeFinset := by
  rw [switchEdges_edgeFinset G hAnoDiag]
  have hdisj : Disjoint (G.edgeFinset \ D) A :=
    Finset.disjoint_left.mpr fun e he1 he2 ↦
      Finset.disjoint_left.mp hAdisj he2 (Finset.mem_sdiff.mp he1).1
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hDsub, hcard]
  have hle : #D ≤ #G.edgeFinset := Finset.card_le_card hDsub
  omega

lemma switchEdges_connected {V : Type*}
    {G : SimpleGraph V} {D A : Finset (Sym2 V)} (hconn : G.Connected)
    (hreach : ∀ e ∈ D, ∃ a b : V, e = s(a, b) ∧ (switchEdges G D A).Reachable a b) :
    (switchEdges G D A).Connected := by
  let G' := switchEdges G D A
  have _ : Nonempty V := hconn.nonempty
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := hconn u v
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy _ ih =>
    have hxy' : G'.Reachable x y := by
      by_cases hmem : s(x, y) ∈ D
      · obtain ⟨a, b, hab, hre⟩ := hreach s(x, y) hmem
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hre
        · exact hre.symm
      · exact SimpleGraph.Adj.reachable (switchEdges_adj.mpr (Or.inl ⟨hxy, hmem⟩))
    exact hxy'.trans ih

lemma switchEdges_degree_eq_of_count {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D A : Finset (Sym2 V)}
    (hDsub : D ⊆ G.edgeFinset) (hAdisj : Disjoint A G.edgeFinset)
    (hAnoDiag : ∀ e ∈ A, ¬ e.IsDiag) (z : V) :
    (switchEdges G D A).degree z = G.degree z - #(D.filter (z ∈ ·)) + #(A.filter (z ∈ ·)) := by
  let G' := switchEdges G D A
  have hinj_D : D.filter (z ∈ ·) ⊆ G.incidenceFinset z := fun e he ↦
    (G.mem_incidenceFinset).mpr ⟨G.mem_edgeFinset.mp (hDsub (Finset.mem_filter.mp he).1),
      (Finset.mem_filter.mp he).2⟩
  have hdisj : Disjoint (G.incidenceFinset z \ D.filter (z ∈ ·)) (A.filter (z ∈ ·)) :=
    Finset.disjoint_left.mpr fun e he1 he2 ↦ Finset.disjoint_left.mp hAdisj
      (Finset.mem_filter.mp he2).1 ((G.incidenceFinset_subset z) (Finset.mem_sdiff.mp he1).1)
  have hinc : G'.incidenceFinset z =
      (G.incidenceFinset z \ D.filter (z ∈ ·)) ∪ (A.filter (z ∈ ·)) := by
    ext e
    rw [SimpleGraph.incidenceFinset_eq_filter, SimpleGraph.incidenceFinset_eq_filter,
      Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter, switchEdges_edgeFinset G hAnoDiag, Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [← G'.card_incidenceFinset_eq_degree, hinc, Finset.card_union_of_disjoint hdisj,
    Finset.card_sdiff_of_subset hinj_D, G.card_incidenceFinset_eq_degree]

lemma switchEdges_evalGraph_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D A : Finset (Sym2 V)}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hmax : G.maxDegree ≤ 3)
    (hconn' : (switchEdges G D A).Connected) (hmax' : (switchEdges G D A).maxDegree ≤ 3)
    (f : TopologicalIndex) (T : Finset (Sym2 V))
    (hDsubT : D ⊆ T) (hAsubT : A ⊆ T) (hAnoDiag : ∀ e ∈ A, ¬ e.IsDiag)
    (hfix : ∀ e ∈ G.edgeFinset \ T, ∀ z ∈ e, (switchEdges G D A).degree z = G.degree z) :
    f.evalGraph (switchEdges G D A) - f.evalGraph G =
      (∑ e ∈ (switchEdges G D A).edgeFinset ∩ T,
        Sym2.lift ⟨fun u v ↦ f.coeff ((switchEdges G D A).degree u) ((switchEdges G D A).degree v),
          fun _ _ ↦ f.coeff_comm _ _⟩ e) -
      (∑ e ∈ G.edgeFinset ∩ T,
        Sym2.lift ⟨fun u v ↦ f.coeff (G.degree u) (G.degree v),
          fun _ _ ↦ f.coeff_comm _ _⟩ e) := by
  let G' := switchEdges G D A
  let w' : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ f.coeff (G'.degree u) (G'.degree v), fun _ _ ↦ f.coeff_comm _ _⟩
  let w : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ f.coeff (G.degree u) (G.degree v), fun _ _ ↦ f.coeff_comm _ _⟩
  have hev' : f.evalGraph G' = ∑ e ∈ G'.edgeFinset, w' e := by
    rw [TopologicalIndex.evalGraph_eq_edgeDegreeSum_coeff hconn' hn hmax' f,
      SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def]
  have hev : f.evalGraph G = ∑ e ∈ G.edgeFinset, w e := by
    rw [TopologicalIndex.evalGraph_eq_edgeDegreeSum_coeff hconn hn hmax f,
      SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def]
  have hsdiff_eq : G'.edgeFinset \ T = G.edgeFinset \ T := by
    ext e
    simp only [G', switchEdges_edgeFinset G hAnoDiag, Finset.mem_sdiff, Finset.mem_union]
    refine and_congr_left fun heT ↦ ?_
    constructor
    · rintro (⟨heG, _⟩ | heA)
      · exact heG
      · exact False.elim (heT (hAsubT heA))
    · intro heG
      exact Or.inl ⟨heG, fun heD ↦ heT (hDsubT heD)⟩
  have hsum_out : ∑ e ∈ G'.edgeFinset \ T, w' e = ∑ e ∈ G.edgeFinset \ T, w e := by
    rw [hsdiff_eq]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      change f.coeff (G'.degree a) (G'.degree b) = f.coeff (G.degree a) (G.degree b)
      rw [hfix s(a, b) he a (Sym2.mem_mk_left a b), hfix s(a, b) he b (Sym2.mem_mk_right a b)]
  have hsplit' : ∑ e ∈ G'.edgeFinset, w' e =
      ∑ e ∈ G'.edgeFinset ∩ T, w' e + ∑ e ∈ G'.edgeFinset \ T, w' e := by
    rw [← Finset.sum_filter_add_sum_filter_not G'.edgeFinset (· ∈ T) w',
      Finset.filter_mem_eq_inter]
    congr 1
    exact congrArg (fun s ↦ ∑ e ∈ s, w' e) (by ext e; simp)
  have hsplit : ∑ e ∈ G.edgeFinset, w e =
      ∑ e ∈ G.edgeFinset ∩ T, w e + ∑ e ∈ G.edgeFinset \ T, w e := by
    rw [← Finset.sum_filter_add_sum_filter_not G.edgeFinset (· ∈ T) w,
      Finset.filter_mem_eq_inter]
    congr 1
    exact congrArg (fun s ↦ ∑ e ∈ s, w e) (by ext e; simp)
  rw [hev', hev, hsplit', hsplit, hsum_out]
  ring

lemma contradiction_of_switchEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : TopologicalIndex} (hmax : Maximizes f G)
    {D A : Finset (Sym2 V)} (hDsub : D ⊆ G.edgeFinset) (hAdisj : Disjoint A G.edgeFinset)
    (hAnoDiag : ∀ e ∈ A, ¬ e.IsDiag) (hcard : #A = #D)
    (hconn' : (switchEdges G D A).Connected)
    (hmax' : ∀ v : V, (switchEdges G D A).degree v ≤ 3)
    (hlt : 0 < f.evalGraph (switchEdges G D A) - f.evalGraph G) : False := by
  let G' := switchEdges G D A
  obtain ⟨hG_chem, hG_opt⟩ := (maximizes_def f G).mp hmax
  have hm_eq : #G'.edgeFinset = #G.edgeFinset :=
    card_switchEdges_edgeFinset G hDsub hAdisj hAnoDiag hcard
  have hncard_eq : G'.edgeSet.ncard = G.edgeSet.ncard := by
    rw [← G'.coe_edgeFinset, ← G.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset, hm_eq]
  have hG_nat := (isChemicalGraph_iff_edgeFinset_nat G).mp hG_chem
  have hG'_chem : IsChemicalGraph G' :=
    (isChemicalGraph_iff_edgeFinset_nat G').mpr
      ⟨hconn', hG_nat.2.1, hm_eq ▸ hG_nat.2.2.1, G'.maxDegree_le_of_forall_degree_le 3 hmax'⟩
  have hle := hG_opt G' hG'_chem hncard_eq
  linarith

lemma switchEdges_evalGraph_sub_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D A : Finset (Sym2 V)}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hmax : G.maxDegree ≤ 3)
    (hAdisj : Disjoint A G.edgeFinset) (hAnoDiag : ∀ e ∈ A, ¬ e.IsDiag)
    (hconn' : (switchEdges G D A).Connected) (hmax' : (switchEdges G D A).maxDegree ≤ 3)
    (f : TopologicalIndex) (S : Finset (Sym2 V))
    (hDsubS : D ⊆ S) (hSsubG : S ⊆ G.edgeFinset)
    (hfix : ∀ e ∈ G.edgeFinset \ S, ∀ z ∈ e, (switchEdges G D A).degree z = G.degree z) :
    f.evalGraph (switchEdges G D A) - f.evalGraph G =
      (∑ e ∈ ((S \ D) ∪ A),
        Sym2.lift ⟨fun u v ↦ f.coeff ((switchEdges G D A).degree u) ((switchEdges G D A).degree v),
          fun _ _ ↦ f.coeff_comm _ _⟩ e) -
      (∑ e ∈ S,
        Sym2.lift ⟨fun u v ↦ f.coeff (G.degree u) (G.degree v),
          fun _ _ ↦ f.coeff_comm _ _⟩ e) := by
  let G' := switchEdges G D A
  let T := S ∪ A
  have hDsubT : D ⊆ T := hDsubS.trans Finset.subset_union_left
  have hAsubT : A ⊆ T := Finset.subset_union_right
  have hfixT : ∀ e ∈ G.edgeFinset \ T, ∀ z ∈ e, G'.degree z = G.degree z := by
    intro e he z hze
    obtain ⟨heG, heT⟩ := Finset.mem_sdiff.mp he
    exact hfix e (Finset.mem_sdiff.mpr ⟨heG, fun heS ↦ heT (Finset.mem_union_left _ heS)⟩) z hze
  have hev := switchEdges_evalGraph_sub hconn hn hmax hconn' hmax' f T hDsubT hAsubT hAnoDiag hfixT
  have hcap' : G'.edgeFinset ∩ T = (S \ D) ∪ A := by
    ext e
    simp only [G', T, switchEdges_edgeFinset G hAnoDiag, Finset.mem_inter, Finset.mem_union,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨heG, heD⟩ | heA, heS | heA'⟩
      · exact Or.inl ⟨heS, heD⟩
      · exact Or.inr heA'
      · exact Or.inr heA
      · exact Or.inr heA
    · rintro (⟨heS, heD⟩ | heA)
      · exact ⟨Or.inl ⟨hSsubG heS, heD⟩, Or.inl heS⟩
      · exact ⟨Or.inr heA, Or.inr heA⟩
  have hcap : G.edgeFinset ∩ T = S := by
    ext e
    simp only [T, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨heG, heS | heA⟩
      · exact heS
      · exact False.elim (Finset.disjoint_left.mp hAdisj heA heG)
    · intro heS; exact ⟨hSsubG heS, Or.inl heS⟩
  rw [hcap', hcap] at hev
  exact hev

lemma degree_le_three_of_isChemical {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsChemicalGraph G) (v : V) : G.degree v ≤ 3 :=
  (G.degree_le_maxDegree v).trans hG.maxDegree_le_three

lemma finset_card_four_le {V : Type*} [DecidableEq V] (a b c d : V) :
    #({a, b, c, d} : Finset V) ≤ 4 :=
  (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_insert_le _ _))))

lemma card_lt_absurd_of_closed_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 7 ≤ Fintype.card V) (a b c d : V)
    (hclosed : ∀ u ∈ ({a, b, c, d} : Finset V), ∀ v : V, G.Adj u v →
      v ∈ ({a, b, c, d} : Finset V)) : False :=
  card_lt_absurd_of_closed hconn hn (by simp) ((finset_card_four_le a b c d).trans (by omega))
    hclosed

lemma not_mem_pair_of_ne {V : Type*} {a b z : V} (ha : z ≠ a) (hb : z ≠ b) :
    z ∉ s(a, b) := by
  intro h; rcases Sym2.mem_iff.mp h with rfl | rfl <;> contradiction

lemma notMem_of_neighborFinset_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset (Sym2 V)} {c : V}
    (hsub : ∀ b ∈ G.neighborFinset c, s(c, b) ∈ S) {e : Sym2 V} (he : e ∈ G.edgeFinset \ S) :
    c ∉ e := by
  intro hce
  obtain ⟨heG, heS⟩ := Finset.mem_sdiff.mp he
  have hadj : G.Adj c (Sym2.Mem.other hce) := by
    have hs := Sym2.other_spec hce
    have he_adj := G.mem_edgeFinset.mp heG
    rwa [← hs] at he_adj
  exact heS (Sym2.other_spec hce ▸ hsub _ ((G.mem_neighborFinset c _).mpr hadj))

lemma switchEdges_adj_old {V : Type*} {G : SimpleGraph V}
    {D A : Finset (Sym2 V)} {u v : V} (h : G.Adj u v) (hn : s(u, v) ∉ D) :
    (switchEdges G D A).Adj u v :=
  switchEdges_adj.mpr (Or.inl ⟨h, hn⟩)

lemma switchEdges_adj_new {V : Type*} {G : SimpleGraph V}
    {D A : Finset (Sym2 V)} {u v : V} (h : s(u, v) ∈ A) (hne : u ≠ v) :
    (switchEdges G D A).Adj u v :=
  switchEdges_adj.mpr (Or.inr ⟨h, hne⟩)

lemma sym2_lift_coeff_mk {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (f : TopologicalIndex) (a b : V) :
    Sym2.lift ⟨fun u v ↦ f.coeff (G.degree u) (G.degree v),
      fun _ _ ↦ f.coeff_comm _ _⟩ s(a, b) = f.coeff (G.degree a) (G.degree b) := rfl

lemma sym2_map_injective_fin {k : ℕ} {V : Type*} (φ : Fin k → V)
    (hφ : Function.Injective φ) (e : List (Fin k × Fin k))
    (he_nd : (e.map fun p ↦ s(p.1, p.2)).Nodup) :
    (e.map fun p ↦ s(φ p.1, φ p.2)).Nodup := by
  have hmap : (e.map fun p ↦ s(φ p.1, φ p.2)) =
      (e.map fun p ↦ s(p.1, p.2)).map (Sym2.map φ) := by
    simp [List.map_map]
  rw [hmap]
  exact he_nd.map (Sym2.map.injective hφ)

lemma sum_sym2_of_fin_list {k : ℕ} {V : Type*} [DecidableEq V]
    (φ : Fin k → V) (hφ : Function.Injective φ) (S : Finset (Sym2 V))
    (l : List (Fin k × Fin k))
    (hl : (l.map fun p ↦ s(p.1, p.2)).Nodup)
    (hS : S = (l.map fun p ↦ s(φ p.1, φ p.2)).toFinset)
    (w : Sym2 V → ℝ) :
    ∑ e ∈ S, w e = (l.map fun p ↦ w s(φ p.1, φ p.2)).sum := by
  have hnd : (l.map fun p ↦ s(φ p.1, φ p.2)).Nodup := sym2_map_injective_fin φ hφ l hl
  rw [hS]
  clear hS
  induction l with
  | nil => simp
  | cons p t ih =>
    rw [List.map_cons] at hnd hl ⊢
    rw [List.nodup_cons] at hnd hl
    rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1),
      ih hl.2 hnd.2]
    simp

lemma sym2_ne_left {V : Type*} {a b c d : V} (hac : a ≠ c) (had : a ≠ d) :
    s(a, b) ≠ s(c, d) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hac h1; exact had h1]

lemma sym2_ne_right {V : Type*} {a b c d : V} (hbc : b ≠ c) (hbd : b ≠ d) :
    s(a, b) ≠ s(c, d) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨_, h1⟩ | ⟨_, h1⟩ <;> [exact hbd h1; exact hbc h1]

lemma fin4_inj {V : Type*} (v0 v1 v2 v3 : V)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) :
    Function.Injective (fun i : Fin 4 ↦ match i with
      | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij <;> first
    | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)

lemma fin5_inj {V : Type*} (v0 v1 v2 v3 v4 : V)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4) :
    Function.Injective (fun i : Fin 5 ↦ match i with
      | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij <;> first
    | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)

lemma fin6_inj {V : Type*} (v0 v1 v2 v3 v4 v5 : V)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h45 : v4 ≠ v5) :
    Function.Injective (fun i : Fin 6 ↦ match i with
      | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij <;> first
    | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)

lemma degree_mem_one_two_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsChemicalGraph G) (v : V) :
    G.degree v ∈ ({1, 2, 3} : Set ℕ) := by
  rcases hG.degree_eq_one_or_two_or_three v with h | h | h <;> simp [h]

lemma sdiff_three_fst {α : Type*} [DecidableEq α] {a b c d : α}
    (hba : b ≠ a) (hca : c ≠ a) : (({a, b, c} : Finset α) \ {a}) ∪ {d} = {b, c, d} := by
  ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (⟨rfl | rfl | rfl, h⟩ | rfl) <;> [exact absurd rfl h;
    exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)],
    by rintro (rfl | rfl | rfl) <;> [exact Or.inl ⟨Or.inr (Or.inl rfl), hba⟩;
      exact Or.inl ⟨Or.inr (Or.inr rfl), hca⟩; exact Or.inr rfl]⟩

lemma sdiff_four_fst {α : Type*} [DecidableEq α] {a b c d x : α}
    (hba : b ≠ a) (hca : c ≠ a) (hda : d ≠ a) :
    (({a, b, c, d} : Finset α) \ {a}) ∪ {x} = {b, c, d, x} := by
  ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (⟨rfl | rfl | rfl | rfl, h⟩ | rfl) <;> [exact absurd rfl h;
    exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl));
    exact Or.inr (Or.inr (Or.inr rfl))],
    by rintro (rfl | rfl | rfl | rfl) <;> [exact Or.inl ⟨Or.inr (Or.inl rfl), hba⟩;
      exact Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), hca⟩;
      exact Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), hda⟩; exact Or.inr rfl]⟩

private lemma card_filter_singleton_mem {V : Type*} (a : V) (e : Sym2 V)
    [DecidablePred (fun x : Sym2 V ↦ a ∈ x)] :
    #(({e} : Finset (Sym2 V)).filter (a ∈ ·)) = if a ∈ e then 1 else 0 := by
  rw [Finset.filter_singleton]; split_ifs <;> simp

lemma card_filter_pair_mem {V : Type*} [DecidableEq V] (a : V) {e₁ e₂ : Sym2 V}
    (hne : e₁ ≠ e₂) [DecidablePred (fun x : Sym2 V ↦ a ∈ x)] :
    #(({e₁, e₂} : Finset (Sym2 V)).filter (a ∈ ·)) =
      (if a ∈ e₁ then 1 else 0) + (if a ∈ e₂ then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_singleton]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  · simp
  · simp
  · simp

lemma card_filter_triple_mem {V : Type*} [DecidableEq V] (a : V) {e₁ e₂ e₃ : Sym2 V}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) [DecidablePred (fun x : Sym2 V ↦ a ∈ x)] :
    #(({e₁, e₂, e₃} : Finset (Sym2 V)).filter (a ∈ ·)) =
      (if a ∈ e₁ then 1 else 0) + (if a ∈ e₂ then 1 else 0) + (if a ∈ e₃ then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  · rw [Finset.card_insert_of_notMem (by simp [h12])]; simp
  · rw [Finset.card_insert_of_notMem (by simp [h13]), Finset.card_singleton]
  · simp
  · rw [Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  · simp
  · simp
  · simp

lemma sum_two_edges {α : Type*} [DecidableEq α] (e1 e2 : α) (h12 : e1 ≠ e2) (w : α → ℝ) :
    ∑ e ∈ ({e1, e2} : Finset α), w e = w e1 + w e2 := Finset.sum_pair h12

lemma sum_three_edges {α : Type*} [DecidableEq α] (e1 e2 e3 : α)
    (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3) (w : α → ℝ) :
    ∑ e ∈ ({e1, e2, e3} : Finset α), w e = w e1 + w e2 + w e3 := by
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring

lemma sum_four_edges {α : Type*} [DecidableEq α] (e1 e2 e3 e4 : α)
    (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h14 : e1 ≠ e4)
    (h23 : e2 ≠ e3) (h24 : e2 ≠ e4) (h34 : e3 ≠ e4) (w : α → ℝ) :
    ∑ e ∈ ({e1, e2, e3, e4} : Finset α), w e = w e1 + w e2 + w e3 + w e4 := by
  rw [Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34]; ring

lemma card_lt_absurd_of_closed_five {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 7 ≤ Fintype.card V) (a b c d e : V)
    (hclosed : ∀ u ∈ ({a, b, c, d, e} : Finset V), ∀ v : V, G.Adj u v →
      v ∈ ({a, b, c, d, e} : Finset V)) : False :=
  card_lt_absurd_of_closed hconn hn (by simp)
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (finset_card_four_le b c d e)) |>.trans
      (by omega)) hclosed

lemma two_le_degree_getVert_of_isPath {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} {p : G.Walk a b} (hp : p.IsPath) {i : ℕ}
    (hi0 : 0 < i) (hil : i < p.length) : 2 ≤ G.degree (p.getVert i) := by
  classical
  have h1 : p.getVert (i - 1) ∈ G.neighborFinset (p.getVert i) := by
    rw [G.mem_neighborFinset]
    have hs := p.adj_getVert_succ (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at hs; exact hs.symm
  have h2 : p.getVert (i + 1) ∈ G.neighborFinset (p.getVert i) :=
    (G.mem_neighborFinset _ _).mpr (p.adj_getVert_succ hil)
  have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun heq ↦ by
    have hinj := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
  have hc := Finset.card_le_card
    (Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩)
  rwa [Finset.card_pair hne, G.card_neighborFinset_eq_degree] at hc

lemma not_mem_isPath_of_deg_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} {p : G.Walk a b} (hp : p.IsPath) {x : V}
    (hx1 : G.degree x = 1) (hxa : x ≠ a) (hxb : x ≠ b) : x ∉ p.support := by
  intro hx
  obtain ⟨i, hi, hile⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  rcases Nat.eq_zero_or_pos i with rfl | hp0
  · rw [SimpleGraph.Walk.getVert_zero] at hi; exact hxa hi.symm
  rcases eq_or_lt_of_le hile with hlast | hlt
  · rw [hlast, SimpleGraph.Walk.getVert_length] at hi; exact hxb hi.symm
  have h2 := two_le_degree_getVert_of_isPath hp hp0 hlt; rw [hi] at h2; omega

private lemma switchEdges_pair_valid {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d) (hac : ¬ G.Adj a c) (hbd : ¬ G.Adj b d)
    (hac_ne : a ≠ c) (had_ne : a ≠ d) (hbd_ne : b ≠ d) :
    ({s(a, b), s(c, d)} : Finset (Sym2 V)) ⊆ G.edgeFinset ∧
      Disjoint ({s(a, c), s(b, d)} : Finset (Sym2 V)) G.edgeFinset ∧
      (∀ e ∈ ({s(a, c), s(b, d)} : Finset (Sym2 V)), ¬ e.IsDiag) ∧
      #({s(a, c), s(b, d)} : Finset (Sym2 V)) = #({s(a, b), s(c, d)} : Finset (Sym2 V)) := by
  refine ⟨fun e he ↦ ?_, Finset.disjoint_left.mpr fun e hA hG ↦ ?_, fun e he ↦ ?_, ?_⟩
  · rcases Finset.mem_insert.mp he with rfl | he
    · exact G.mem_edgeFinset.mpr hab
    · rw [Finset.mem_singleton.mp he]; exact G.mem_edgeFinset.mpr hcd
  · rcases Finset.mem_insert.mp hA with rfl | hA
    · exact hac (G.mem_edgeFinset.mp hG)
    · rw [Finset.mem_singleton.mp hA] at hG; exact hbd (G.mem_edgeFinset.mp hG)
  · rcases Finset.mem_insert.mp he with rfl | he
    · exact Sym2.mk_isDiag_iff.not.mpr hac_ne
    · rw [Finset.mem_singleton.mp he]; exact Sym2.mk_isDiag_iff.not.mpr hbd_ne
  · rw [Finset.card_pair (sym2_ne_left hab.ne had_ne),
      Finset.card_pair (sym2_ne_left hac_ne had_ne)]

lemma switchEdges_pair_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d) (hac : ¬ G.Adj a c) (hbd : ¬ G.Adj b d)
    (hac_ne : a ≠ c) (had_ne : a ≠ d) (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (z : V) :
    (switchEdges G {s(a, b), s(c, d)} {s(a, c), s(b, d)}).degree z = G.degree z := by
  obtain ⟨hDsub, hAdisj, hAnoDiag, _⟩ :=
    switchEdges_pair_valid hab hcd hac hbd hac_ne had_ne hbd_ne
  rw [switchEdges_degree_eq_of_count hDsub hAdisj hAnoDiag,
    card_filter_pair_mem z (sym2_ne_left hac_ne had_ne),
    card_filter_pair_mem z (sym2_ne_left hab.ne had_ne)]
  simp only [Sym2.mem_iff]
  have ha1 : 1 ≤ G.degree a := (G.degree_pos_iff_exists_adj a).mpr ⟨b, hab⟩
  have hb1 : 1 ≤ G.degree b := (G.degree_pos_iff_exists_adj b).mpr ⟨a, hab.symm⟩
  have hc1 : 1 ≤ G.degree c := (G.degree_pos_iff_exists_adj c).mpr ⟨d, hcd⟩
  have hd1 : 1 ≤ G.degree d := (G.degree_pos_iff_exists_adj d).mpr ⟨c, hcd.symm⟩
  rcases eq_or_ne z a with rfl | hza; · simp [hab.ne, hac_ne, had_ne]; omega
  rcases eq_or_ne z b with rfl | hzb; · simp [hab.ne', hbc_ne, hbd_ne]; omega
  rcases eq_or_ne z c with rfl | hzc; · simp [hac_ne.symm, hbc_ne.symm, hcd.ne]; omega
  rcases eq_or_ne z d with rfl | hzd; · simp [had_ne.symm, hbd_ne.symm, hcd.ne']; omega
  simp [hza, hzb, hzc, hzd]

lemma switchEdges_pair_evalGraph_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsChemicalGraph G) {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d) (hac : ¬ G.Adj a c) (hbd : ¬ G.Adj b d)
    (hac_ne : a ≠ c) (had_ne : a ≠ d) (hbc_ne : b ≠ c) (hbd_ne : b ≠ d)
    (hconn' : (switchEdges G {s(a, b), s(c, d)} {s(a, c), s(b, d)}).Connected)
    (f : TopologicalIndex) :
    f.evalGraph (switchEdges G {s(a, b), s(c, d)} {s(a, c), s(b, d)}) - f.evalGraph G =
      (f.coeff (G.degree a) (G.degree c) + f.coeff (G.degree b) (G.degree d)) -
      (f.coeff (G.degree a) (G.degree b) + f.coeff (G.degree c) (G.degree d)) := by
  obtain ⟨hDsub, hAdisj, hAnoDiag, _⟩ :=
    switchEdges_pair_valid hab hcd hac hbd hac_ne had_ne hbd_ne
  have hdeg_eq := switchEdges_pair_degree_eq hab hcd hac hbd hac_ne had_ne hbc_ne hbd_ne
  have hmax' : (switchEdges G {s(a, b), s(c, d)} {s(a, c), s(b, d)}).maxDegree ≤ 3 :=
    SimpleGraph.maxDegree_le_of_forall_degree_le _ 3 fun z ↦ by
      rw [hdeg_eq z]; exact degree_le_three_of_isChemical hG z
  have hev := switchEdges_evalGraph_sub_of_subset hG.connected (by have := hG.seven_le_card; omega)
    hG.maxDegree_le_three hAdisj hAnoDiag hconn' hmax' f {s(a, b), s(c, d)} Finset.Subset.rfl
    hDsub fun _ _ z _ ↦ hdeg_eq z
  rw [Finset.sdiff_self, Finset.empty_union, sum_two_edges _ _ (sym2_ne_left hab.ne had_ne),
    sum_two_edges _ _ (sym2_ne_left hac_ne had_ne)] at hev
  simpa only [sym2_lift_coeff_mk, hdeg_eq] using hev

lemma contradiction_of_switchEdges_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : TopologicalIndex} (hmax : Maximizes f G)
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d) (hac : ¬ G.Adj a c) (hbd : ¬ G.Adj b d)
    (hac_ne : a ≠ c) (had_ne : a ≠ d) (hbc_ne : b ≠ c) (hbd_ne : b ≠ d)
    (hconn' : (switchEdges G {s(a, b), s(c, d)} {s(a, c), s(b, d)}).Connected)
    (hlt : 0 < (f.coeff (G.degree a) (G.degree c) + f.coeff (G.degree b) (G.degree d)) -
      (f.coeff (G.degree a) (G.degree b) + f.coeff (G.degree c) (G.degree d))) : False := by
  have hG_chem := (maximizes_def f G).mp hmax |>.1
  obtain ⟨hDsub, hAdisj, hAnoDiag, hcard⟩ :=
    switchEdges_pair_valid hab hcd hac hbd hac_ne had_ne hbd_ne
  have hmax' : ∀ z : V, (switchEdges G {s(a, b), s(c, d)} {s(a, c), s(b, d)}).degree z ≤ 3 :=
    fun z ↦ by
      rw [switchEdges_pair_degree_eq hab hcd hac hbd hac_ne had_ne hbc_ne hbd_ne z]
      exact degree_le_three_of_isChemical hG_chem z
  have hev := switchEdges_pair_evalGraph_sub hG_chem hab hcd hac hbd hac_ne had_ne hbc_ne hbd_ne
    hconn' f
  exact contradiction_of_switchEdges hmax hDsub hAdisj hAnoDiag hcard hconn' hmax' (hev ▸ hlt)

/-- Degree function obtained after moving an incident edge from `a` to `b`. -/
@[expose] def moveDeg {V : Type*} [DecidableEq V] (d : V → ℕ) (a b z : V) : ℕ :=
  if z = a then d a - 1 else if z = b then d b + 1 else d z

lemma moveDeg_def {V : Type*} [DecidableEq V] (d : V → ℕ) (a b z : V) :
    moveDeg d a b z = if z = a then d a - 1 else if z = b then d b + 1 else d z := rfl

lemma sym2_lift_moveDeg {V : Type*} [DecidableEq V] (f : TopologicalIndex)
    (d : V → ℕ) (a b u v : V) :
    Sym2.lift ⟨fun x y ↦ f.coeff (moveDeg d a b x) (moveDeg d a b y),
      fun _ _ ↦ f.coeff_comm _ _⟩ s(u, v) = f.coeff (moveDeg d a b u) (moveDeg d a b v) := rfl

lemma moveDeg_left {V : Type*} [DecidableEq V] {d : V → ℕ} (a b : V) :
    moveDeg d a b a = d a - 1 := by simp [moveDeg]

lemma moveDeg_right {V : Type*} [DecidableEq V] {d : V → ℕ} {a b : V} (hab : a ≠ b) :
    moveDeg d a b b = d b + 1 := by simp [moveDeg, hab.symm]

lemma moveDeg_ne {V : Type*} [DecidableEq V] {d : V → ℕ} {a b z : V}
    (hza : z ≠ a) (hzb : z ≠ b) : moveDeg d a b z = d z := by simp [moveDeg, hza, hzb]

lemma switchEdges_move_degree_fn {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b c : V}
    (hac : G.Adj a c) (hbc_not : ¬ G.Adj b c) (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (z : V) :
    (switchEdges G {s(a, c)} {s(b, c)}).degree z = moveDeg (G.degree ·) a b z := by
  have hDsub : ({s(a, c)} : Finset (Sym2 V)) ⊆ G.edgeFinset :=
    Finset.singleton_subset_iff.mpr (G.mem_edgeFinset.mpr hac)
  have hAdisj : Disjoint ({s(b, c)} : Finset (Sym2 V)) G.edgeFinset :=
    Finset.disjoint_singleton_left.mpr fun h ↦ hbc_not (G.mem_edgeFinset.mp h)
  have hAnoDiag : ∀ e ∈ ({s(b, c)} : Finset (Sym2 V)), ¬ e.IsDiag := fun e he ↦ by
    rw [Finset.mem_singleton.mp he]; exact Sym2.mk_isDiag_iff.not.mpr hbc_ne
  rw [switchEdges_degree_eq_of_count hDsub hAdisj hAnoDiag z,
    card_filter_singleton_mem z s(a, c), card_filter_singleton_mem z s(b, c)]
  simp only [Sym2.mem_iff, moveDeg]
  have hc_pos : 1 ≤ G.degree c := (G.degree_pos_iff_exists_adj c).mpr ⟨a, hac.symm⟩
  rcases eq_or_ne z a with rfl | hza; · simp [hab_ne, hac.ne]
  rcases eq_or_ne z b with rfl | hzb; · simp [hab_ne.symm, hbc_ne]
  rcases eq_or_ne z c with rfl | hzc; · simp [hac.ne', hbc_ne.symm]; omega
  simp [hza, hzb, hzc]

lemma contradiction_of_switchEdges_move {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : TopologicalIndex} (hmax : Maximizes f G)
    {a b c : V} (hac : G.Adj a c) (hbc_not : ¬ G.Adj b c) (hab_ne : a ≠ b) (hbc_ne : b ≠ c)
    (hb2 : G.degree b ≤ 2) (hconn' : (switchEdges G {s(a, c)} {s(b, c)}).Connected)
    (S : Finset (Sym2 V)) (hac_mem : s(a, c) ∈ S) (hSsub : S ⊆ G.edgeFinset)
    (hNa : ∀ x ∈ G.neighborFinset a, s(a, x) ∈ S)
    (hNb : ∀ x ∈ G.neighborFinset b, s(b, x) ∈ S)
    (hlt : 0 < (∑ e ∈ (S \ {s(a, c)}) ∪ {s(b, c)},
        Sym2.lift ⟨fun u v ↦ f.coeff (moveDeg (G.degree ·) a b u) (moveDeg (G.degree ·) a b v),
          fun _ _ ↦ f.coeff_comm _ _⟩ e) -
      (∑ e ∈ S,
        Sym2.lift ⟨fun u v ↦ f.coeff (G.degree u) (G.degree v),
          fun _ _ ↦ f.coeff_comm _ _⟩ e)) : False := by
  have hG_chem := (maximizes_def f G).mp hmax |>.1
  have hDsub : ({s(a, c)} : Finset (Sym2 V)) ⊆ G.edgeFinset :=
    Finset.singleton_subset_iff.mpr (G.mem_edgeFinset.mpr hac)
  have hAdisj : Disjoint ({s(b, c)} : Finset (Sym2 V)) G.edgeFinset :=
    Finset.disjoint_singleton_left.mpr fun h ↦ hbc_not (G.mem_edgeFinset.mp h)
  have hAnoDiag : ∀ e ∈ ({s(b, c)} : Finset (Sym2 V)), ¬ e.IsDiag := fun e he ↦ by
    rw [Finset.mem_singleton.mp he]; exact Sym2.mk_isDiag_iff.not.mpr hbc_ne
  have hdeg := switchEdges_move_degree_fn hac hbc_not hab_ne hbc_ne
  have hmax' : ∀ z : V, (switchEdges G {s(a, c)} {s(b, c)}).degree z ≤ 3 := fun z ↦ by
    rw [hdeg z, moveDeg]; split_ifs
    · have := degree_le_three_of_isChemical hG_chem a; omega
    · omega
    · exact degree_le_three_of_isChemical hG_chem z
  have hfix : ∀ e ∈ G.edgeFinset \ S, ∀ z ∈ e,
      (switchEdges G {s(a, c)} {s(b, c)}).degree z = G.degree z := fun e he z hze ↦ by
    rw [hdeg z, moveDeg]; split_ifs with hza hzb
    · exact False.elim (notMem_of_neighborFinset_subset hNa he (hza ▸ hze))
    · exact False.elim (notMem_of_neighborFinset_subset hNb he (hzb ▸ hze))
    · rfl
  have hev := switchEdges_evalGraph_sub_of_subset hG_chem.connected
    (by have := hG_chem.seven_le_card; omega) hG_chem.maxDegree_le_three hAdisj hAnoDiag hconn'
    (SimpleGraph.maxDegree_le_of_forall_degree_le _ 3 hmax') f S
    (Finset.singleton_subset_iff.mpr hac_mem) hSsub hfix
  have hcongr : ∑ e ∈ (S \ {s(a, c)}) ∪ {s(b, c)},
      Sym2.lift ⟨fun u v ↦ f.coeff ((switchEdges G {s(a, c)} {s(b, c)}).degree u)
        ((switchEdges G {s(a, c)} {s(b, c)}).degree v), fun _ _ ↦ f.coeff_comm _ _⟩ e =
      ∑ e ∈ (S \ {s(a, c)}) ∪ {s(b, c)},
        Sym2.lift ⟨fun u v ↦ f.coeff (moveDeg (G.degree ·) a b u) (moveDeg (G.degree ·) a b v),
          fun _ _ ↦ f.coeff_comm _ _⟩ e := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      change f.coeff ((switchEdges G {s(a, c)} {s(b, c)}).degree u)
        ((switchEdges G {s(a, c)} {s(b, c)}).degree v) = _
      rw [hdeg u, hdeg v]; rfl
  rw [hcongr] at hev
  exact contradiction_of_switchEdges hmax hDsub hAdisj hAnoDiag (by simp) hconn' hmax' (hev ▸ hlt)

lemma reachable_of_walk_notMem {V : Type*} {G G' : SimpleGraph V} {v : V}
    (hadj : ∀ x y : V, G.Adj x y → x ≠ v → y ≠ v → G'.Reachable x y)
    {a b : V} (r : G.Walk a b) (hvr : v ∉ r.support) : G'.Reachable a b := by
  induction r with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy t ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hvr
    have hxv : x ≠ v := Ne.symm hvr.1
    have hyv : y ≠ v := fun h ↦ hvr.2 (h ▸ t.start_mem_support)
    exact (hadj x y hxy hxv hyv).trans (ih hvr.2)

end Papers.arxiv_2501_02246
