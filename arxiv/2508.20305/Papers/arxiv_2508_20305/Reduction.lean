module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Fischer, Yonggang Jiang, Sagnik
   Mukhopadhyay, Sorrachai Yingchareonthawornchai, "Directed and Undirected Vertex Connectivity
   Problems are Equivalent for Dense Graphs", arXiv:2508.20305,
   https://arxiv.org/abs/2508.20305. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20305.Construction

/-!
# Section 3: Reduction from Directed to Undirected Vertex Connectivity

This module formalizes all propositions, lemmas, corollaries, and the main reduction theorem from
Section 3 of Fischer, Jiang, Mukhopadhyay, and Yingchareonthawornchai (`arXiv:2508.20305`).

## Main definitions

* `Papers.arxiv_2508_20305.IsOrientedCut`: an undirected vertex cut `(L', S', R')` of `G'` with
  `L' ⊆ V_out` and `R' ⊆ V_in`.
* `Papers.arxiv_2508_20305.orientCut`: canonical orientation of any undirected cut of `G'` into
  an oriented cut with the same separator.
* `Papers.arxiv_2508_20305.extractDirectedCut`, `Papers.arxiv_2508_20305.liftDirectedCut`:
  explicit computable maps between directed vertex cuts of `G` and undirected vertex cuts of `G'`.

## Main results

* `Papers.arxiv_2508_20305.reductionGraph_cut_side_cases` (Proposition 3.2, `prop:cuts-in-G'`):
  every vertex cut `(L', S', R')` of `G'` satisfies either `L' ⊆ V_out, R' ⊆ V_in` or
  `L' ⊆ V_in, R' ⊆ V_out`.
* `Papers.arxiv_2508_20305.reductionGraph_cut_orient` and
  `Papers.arxiv_2508_20305.oriented_cut_projects` (Proposition 3.3, `prop:cuts-wlog`):
  every cut in `G'` can be oriented so `L' ⊆ V_out, R' ⊆ V_in`, and its projections `L, R ⊆ V`
  are nonempty, disjoint, and have no directed edge from `L` to `R`.
* `Papers.arxiv_2508_20305.weight_externalNeighborFinset_reductionGraph`
  (Lemma 3.4, `lemma:neighbors-G'-G`): for nonempty `R_in ⊆ V_in` with projection `R`,
  `w'(N_{G'}(R_in)) = w(N_G^in(R)) + w(V)`.
* `Papers.arxiv_2508_20305.undirectedMinVertexCut_reductionGraph`
  (Lemma 3.5, `lemma:min-cut-G'-G`): `κ_{G'} = κ_G + w(V)`.
* `Papers.arxiv_2508_20305.directedPairMinVertexCut_eq_reductionGraph`
  (Lemma 3.6, `lemma:pair-min-cut-G'-G`): for distinct non-adjacent `s, t`,
  `κ_G(s, t) = κ_{G'}(s_out, t_in) - w(V)`.
* `Papers.arxiv_2508_20305.directedSingleSourceMinVertexCut_eq_reductionGraph` and
  `Papers.arxiv_2508_20305.directedSingleSinkMinVertexCut_eq_reductionGraph`
  (Corollary 3.7, `corollary:single-source-min-cut-G'-G`):
  `κ_G(s, *) = κ_{G'}(s_out) - w(V)` and `κ_G(*, t) = κ_{G'}(t_in) - w(V)`.
* `Papers.arxiv_2508_20305.directedSteinerMinVertexCut_eq_reductionGraph`
  (Corollary 3.8, `corollary:steiner-min-cut-G'-G`): Steiner minimum vertex cut reduction on
  `T' = T_out ∪ T_in`.
* `Papers.arxiv_2508_20305.reduction_theorem` (Theorem 3.1, `thm:reduction`): combined size,
  cut-value, and cut-extraction reduction theorem across global, all-pairs, single-source/sink,
  and Steiner variants.
-/

public section

namespace Papers.arxiv_2508_20305

universe u

/-! ### Helper Arithmetic in `ℕ∞` -/

/-- Subtracting a finite natural number `c` from `x + c` in `ℕ∞` recovers `x`
(including `x = ⊤`). -/
private theorem enat_add_sub_natCast (x : ℕ∞) (c : ℕ) : x + (c : ℕ∞) - (c : ℕ∞) = x := by
  cases x with
  | top => simp
  | coe a =>
    norm_cast
    exact Nat.add_sub_cancel a c

/-! ### Section 3.1: Basic Facts (Propositions 3.2, 3.3 and Lemma 3.4) -/

/-- **Proposition 3.2 (`prop:cuts-in-G'`):** For every vertex cut `(L', S', R')` in `G'`, either
`L' ⊆ V_out` and `R' ⊆ V_in`, or `L' ⊆ V_in` and `R' ⊆ V_out`. -/
theorem reductionGraph_cut_side_cases {V : Type u} {G : Digraph V}
    (c : UndirectedVertexCut (reductionGraph G)) :
    ((∀ x ∈ c.left, x.isLeft) ∧ (∀ y ∈ c.right, y.isRight)) ∨
      ((∀ x ∈ c.left, x.isRight) ∧ (∀ y ∈ c.right, y.isLeft)) := by
  have hno_both_left : ∀ u v : V, Sum.inl u ∈ c.left → Sum.inl v ∈ c.right → False := by
    intro u v hu hv
    have hne : u ≠ v := by
      intro h
      subst h
      exact Finset.disjoint_left.1 c.disjoint_left_right hu hv
    exact c.no_edge (Sum.inl u) hu (Sum.inl v) hv ((reductionGraph_adj_inl_inl G u v).2 hne)
  have hno_both_right : ∀ u v : V, Sum.inr u ∈ c.left → Sum.inr v ∈ c.right → False := by
    intro u v hu hv
    have hne : u ≠ v := by
      intro h
      subst h
      exact Finset.disjoint_left.1 c.disjoint_left_right hu hv
    exact c.no_edge (Sum.inr u) hu (Sum.inr v) hv ((reductionGraph_adj_inr_inr G u v).2 hne)
  obtain ⟨x₀, hx₀⟩ := c.left_nonempty
  obtain ⟨y₀, hy₀⟩ := c.right_nonempty
  cases x₀ with
  | inl u₀ =>
    refine Or.inl ⟨?_, ?_⟩
    · intro x hx
      cases x with
      | inl _ => rfl
      | inr u =>
        cases y₀ with
        | inl v₀ => exact (hno_both_left u₀ v₀ hx₀ hy₀).elim
        | inr v₀ => exact (hno_both_right u v₀ hx hy₀).elim
    · intro y hy
      cases y with
      | inl v => exact (hno_both_left u₀ v hx₀ hy).elim
      | inr _ => rfl
  | inr u₀ =>
    refine Or.inr ⟨?_, ?_⟩
    · intro x hx
      cases x with
      | inl u =>
        cases y₀ with
        | inl v₀ => exact (hno_both_left u v₀ hx hy₀).elim
        | inr v₀ => exact (hno_both_right u₀ v₀ hx₀ hy₀).elim
      | inr _ => rfl
    · intro y hy
      cases y with
      | inl _ => rfl
      | inr v => exact (hno_both_right u₀ v hx₀ hy).elim

/-- An undirected vertex cut `(L', S', R')` of `G'` is *oriented* if `L' ⊆ V_out` and
`R' ⊆ V_in`. -/
def IsOrientedCut {V : Type u} {G : Digraph V}
    (c : UndirectedVertexCut (reductionGraph G)) : Prop :=
  (∀ x ∈ c.left, x.isLeft) ∧ (∀ y ∈ c.right, y.isRight)

theorem isOrientedCut_iff {V : Type u} {G : Digraph V}
    (c : UndirectedVertexCut (reductionGraph G)) :
    IsOrientedCut c ↔ (∀ x ∈ c.left, x.isLeft) ∧ (∀ y ∈ c.right, y.isRight) := by
  simp [IsOrientedCut]

/-- Canonically orient an undirected vertex cut of `G'` so that `L' ⊆ V_out` and `R' ⊆ V_in`,
leaving the separator unchanged (swapping `L'` and `R'` if necessary). -/
def orientCut {V : Type u} {G : Digraph V}
    (c : UndirectedVertexCut (reductionGraph G)) : UndirectedVertexCut (reductionGraph G) :=
  if ∀ x ∈ c.left, x.isLeft then c else c.swap

@[simp]
theorem orientCut_sep {V : Type u} {G : Digraph V}
    (c : UndirectedVertexCut (reductionGraph G)) :
    (orientCut c).sep = c.sep := by
  unfold orientCut
  split_ifs
  · rfl
  · exact c.swap_sep

@[simp]
theorem orientCut_weight {V : Type u} {G : Digraph V}
    (c : UndirectedVertexCut (reductionGraph G)) (w : V ⊕ V → ℕ) :
    (orientCut c).weight w = c.weight w := by
  rw [UndirectedVertexCut.weight_eq, UndirectedVertexCut.weight_eq, orientCut_sep]

theorem orientCut_eq_or_swap {V : Type u} {G : Digraph V}
    (c : UndirectedVertexCut (reductionGraph G)) :
    orientCut c = c ∨ orientCut c = c.swap := by
  unfold orientCut
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem orientCut_eq_self {V : Type u} {G : Digraph V}
    {c : UndirectedVertexCut (reductionGraph G)} (hc : IsOrientedCut c) :
    orientCut c = c := by
  rw [orientCut, ite_eq_left_iff]
  intro h
  exact (h hc.1).elim

theorem orientCut_eq_swap {V : Type u} {G : Digraph V}
    {c : UndirectedVertexCut (reductionGraph G)} (hc : ¬∀ x ∈ c.left, x.isLeft) :
    orientCut c = c.swap := by
  rw [orientCut, ite_eq_right_iff]
  intro h
  exact (hc h).elim

/-- **Proposition 3.3, part 1 (`prop:cuts-wlog`):** Without loss of generality, every vertex cut
in `G'` can be written (possibly after swapping `L'` and `R'`) with `L' ⊆ V_out` and
`R' ⊆ V_in`. -/
theorem reductionGraph_cut_orient {V : Type u} {G : Digraph V}
    (c : UndirectedVertexCut (reductionGraph G)) :
    IsOrientedCut (orientCut c) := by
  rcases reductionGraph_cut_side_cases c with h1 | h2
  · rw [orientCut_eq_self h1]
    exact h1
  · have hnot : ¬∀ x ∈ c.left, x.isLeft := by
      intro hall
      obtain ⟨x₀, hx₀⟩ := c.left_nonempty
      have hL := hall x₀ hx₀
      have hR := h2.1 x₀ hx₀
      cases x₀ <;> simp at hL hR
    rw [orientCut_eq_swap hnot]
    exact ⟨by simpa [UndirectedVertexCut.swap_left] using h2.2,
      by simpa [UndirectedVertexCut.swap_right] using h2.1⟩

/-- **Proposition 3.3, part 2 (`prop:cuts-wlog`):** For any oriented vertex cut `(L', S', R')` of
`G'` with `L' ⊆ V_out` and `R' ⊆ V_in`, the projections `L = {v : v_out ∈ L'}` and
`R = {v : v_in ∈ R'}` are nonempty, disjoint, and admit no directed edge `(u, v) ∈ E` with
`u ∈ L` and `v ∈ R`. -/
theorem oriented_cut_projects {V : Type u} {G : Digraph V}
    {c : UndirectedVertexCut (reductionGraph G)} (hc : IsOrientedCut c) :
    (projectOut c.left).Nonempty ∧
      (projectIn c.right).Nonempty ∧
      Disjoint (projectOut c.left) (projectIn c.right) ∧
      ∀ u ∈ projectOut c.left, ∀ v ∈ projectIn c.right, ¬G.Adj u v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := c.left_nonempty
    cases x with
    | inl u => exact ⟨u, mem_projectOut.2 hx⟩
    | inr u =>
      have := hc.1 (Sum.inr u) hx
      simp at this
  · obtain ⟨y, hy⟩ := c.right_nonempty
    cases y with
    | inl v =>
      have := hc.2 (Sum.inl v) hy
      simp at this
    | inr v => exact ⟨v, mem_projectIn.2 hy⟩
  · rw [Finset.disjoint_left]
    intro v hvL hvR
    exact c.no_edge (Sum.inl v) (mem_projectOut.1 hvL) (Sum.inr v) (mem_projectIn.1 hvR)
      ((reductionGraph_adj_inl_inr G v v).2 (Or.inl rfl))
  · intro u hu v hv hadj
    exact c.no_edge (Sum.inl u) (mem_projectOut.1 hu) (Sum.inr v) (mem_projectIn.1 hv)
      ((reductionGraph_adj_inl_inr G u v).2 (Or.inr hadj))

/-- Exact three-part partition of `N_{G'}(R_in)` into `V_in \ R_in`, `R_out`, and
`(N_G^in(R))_out` (proof of Lemma 3.4 of `arXiv:2508.20305`). -/
theorem externalNeighborFinset_reductionGraph_eq_union {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) {R_in : Finset (V ⊕ V)} (hRne : R_in.Nonempty)
    (hRin : ∀ x ∈ R_in, x.isRight) :
    externalNeighborFinset (reductionGraph G) R_in =
      inCopyFinset (Finset.univ \ projectIn R_in) ∪
        outCopyFinset (projectIn R_in) ∪
        outCopyFinset (externalInNeighborFinset G (projectIn R_in)) := by
  have hR_nonempty : (projectIn R_in).Nonempty := by
    obtain ⟨x, hx⟩ := hRne
    cases x with
    | inl u =>
      have := hRin (Sum.inl u) hx
      simp at this
    | inr u => exact ⟨u, mem_projectIn.2 hx⟩
  ext x
  cases x with
  | inr u =>
    simp only [mem_externalNeighborFinset, Finset.mem_union, inr_mem_inCopyFinset,
      Finset.mem_sdiff, Finset.mem_univ, true_and, mem_projectIn, inr_notMem_outCopyFinset,
      or_false]
    constructor
    · intro h
      exact h.1
    · intro hu
      refine ⟨hu, ?_⟩
      obtain ⟨v₀, hv₀⟩ := hR_nonempty
      refine ⟨Sum.inr v₀, mem_projectIn.1 hv₀, ?_⟩
      rw [reductionGraph_adj_inr_inr]
      intro hEq
      subst hEq
      exact hu (mem_projectIn.1 hv₀)
  | inl u =>
    simp only [mem_externalNeighborFinset, Finset.mem_union, inl_notMem_inCopyFinset, false_or,
      inl_mem_outCopyFinset, mem_projectIn, mem_externalInNeighborFinset]
    have hnotR : Sum.inl u ∉ R_in := by
      intro hmem
      have := hRin (Sum.inl u) hmem
      simp at this
    simp only [hnotR, not_false_eq_true, true_and]
    constructor
    · rintro ⟨y, hy, hadj⟩
      cases y with
      | inl v =>
        have := hRin (Sum.inl v) hy
        simp at this
      | inr v =>
        rcases (reductionGraph_adj_inr_inl G v u).1 hadj with rfl | huv
        · exact Or.inl hy
        · by_cases huR : Sum.inr u ∈ R_in
          · exact Or.inl huR
          · exact Or.inr ⟨huR, v, hy, huv⟩
    · rintro (huR | ⟨_, v, hvR, huv⟩)
      · exact ⟨Sum.inr u, huR, (reductionGraph_adj_inr_inl G u u).2 (Or.inl rfl)⟩
      · exact ⟨Sum.inr v, hvR, (reductionGraph_adj_inr_inl G v u).2 (Or.inr huv)⟩

/-- **Lemma 3.4 (`lemma:neighbors-G'-G`):** Let `∅ ≠ R_in ⊆ V_in` and let
`R = {v ∈ V : v_in ∈ R_in}`. Then `w'(N_{G'}(R_in)) = w(N_G^in(R)) + w(V)`. -/
theorem weight_externalNeighborFinset_reductionGraph {V : Type u} [Fintype V]
    (G : Digraph V) (w : V → ℕ) {R_in : Finset (V ⊕ V)} (hRne : R_in.Nonempty)
    (hRin : ∀ x ∈ R_in, x.isRight) :
    vertexWeight (reductionWeight w) (externalNeighborFinset (reductionGraph G) R_in) =
      vertexWeight w (externalInNeighborFinset G (projectIn R_in)) + totalWeight w := by
  classical
  set R := projectIn R_in
  have hpart := externalNeighborFinset_reductionGraph_eq_union G hRne hRin
  have hd12 : Disjoint (inCopyFinset (Finset.univ \ R)) (outCopyFinset R) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_inCopyFinset.1 hx1 with ⟨u, -, rfl⟩
    exact inr_notMem_outCopyFinset hx2
  have hd13 : Disjoint (inCopyFinset (Finset.univ \ R))
      (outCopyFinset (externalInNeighborFinset G R)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx3
    rcases mem_inCopyFinset.1 hx1 with ⟨u, -, rfl⟩
    exact inr_notMem_outCopyFinset hx3
  have hd23 : Disjoint (outCopyFinset R) (outCopyFinset (externalInNeighborFinset G R)) := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    rcases mem_outCopyFinset.1 hx2 with ⟨u, huR, rfl⟩
    exact Finset.disjoint_right.1 (disjoint_externalInNeighborFinset G R) huR
      (inl_mem_outCopyFinset.1 hx3)
  have hd12_3 : Disjoint (inCopyFinset (Finset.univ \ R) ∪ outCopyFinset R)
      (outCopyFinset (externalInNeighborFinset G R)) :=
    Finset.disjoint_union_left.2 ⟨hd13, hd23⟩
  rw [hpart, vertexWeight_union_of_disjoint hd12_3, vertexWeight_union_of_disjoint hd12,
    vertexWeight_inCopyFinset, vertexWeight_outCopyFinset, vertexWeight_outCopyFinset,
    vertexWeight_compl_add w R, add_comm]

/-! ### Explicit Cut Extraction and Lifting Between `G` and `G'` -/

/-- Extract a directed vertex cut `(L, S, R)` of `G` from any undirected vertex cut of `G'`,
orienting it so `L' ⊆ V_out, R' ⊆ V_in` and setting `L = {v : v_out ∈ L'}`, `R = {v : v_in ∈ R'}`,
and `S = V \ (L ∪ R)` (Section 3.5 of `arXiv:2508.20305`). -/
def extractDirectedCut {V : Type u} [Fintype V] [DecidableEq V] {G : Digraph V}
    (c : UndirectedVertexCut (reductionGraph G)) : DirectedVertexCut G :=
  let c' := orientCut c
  let hproj := oriented_cut_projects (reductionGraph_cut_orient c)
  let L := projectOut c'.left
  let R := projectIn c'.right
  { left := L
    sep := Finset.univ \ (L ∪ R)
    right := R
    left_nonempty := hproj.1
    right_nonempty := hproj.2.1
    disjoint_left_sep := by
      rw [Finset.disjoint_left]
      intro x hxL hxS
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hxS
      exact hxS.1 hxL
    disjoint_left_right := hproj.2.2.1
    disjoint_sep_right := by
      rw [Finset.disjoint_left]
      intro x hxS hxR
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hxS
      exact hxS.2 hxR
    cover := fun x ↦ by
      by_cases hxL : x ∈ L
      · exact Or.inl hxL
      · by_cases hxR : x ∈ R
        · exact Or.inr (Or.inr hxR)
        · exact Or.inr (Or.inl (by simp [hxL, hxR]))
    no_edge := hproj.2.2.2 }

theorem extractDirectedCut_left {V : Type u} [Fintype V] [DecidableEq V] {G : Digraph V}
    (c : UndirectedVertexCut (reductionGraph G)) :
    (extractDirectedCut c).left = projectOut (orientCut c).left := by
  simp [extractDirectedCut]

theorem extractDirectedCut_right {V : Type u} [Fintype V] [DecidableEq V] {G : Digraph V}
    (c : UndirectedVertexCut (reductionGraph G)) :
    (extractDirectedCut c).right = projectIn (orientCut c).right := by
  simp [extractDirectedCut]

theorem extractDirectedCut_sep {V : Type u} [Fintype V] [DecidableEq V] {G : Digraph V}
    (c : UndirectedVertexCut (reductionGraph G)) :
    (extractDirectedCut c).sep =
      Finset.univ \ ((extractDirectedCut c).left ∪ (extractDirectedCut c).right) := by
  simp [extractDirectedCut]

/-- Exact separator-weight identity for cut extraction:
`w(S) + w(V) = w'(S')` for every undirected vertex cut `(L', S', R')` of `G'`
(Section 3.5 of `arXiv:2508.20305`). -/
theorem weight_extractDirectedCut_add_totalWeight {V : Type u} [Fintype V] [DecidableEq V]
    {G : Digraph V} (w : V → ℕ) (c : UndirectedVertexCut (reductionGraph G)) :
    (extractDirectedCut c).weight w + totalWeight w = c.weight (reductionWeight w) := by
  have hori : IsOrientedCut (orientCut c) := reductionGraph_cut_orient c
  have hout : projectOut (orientCut c).sep = Finset.univ \ projectOut (orientCut c).left := by
    ext u
    simp only [mem_projectOut, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro hsep hL
      exact Finset.disjoint_left.1 (orientCut c).disjoint_left_sep hL hsep
    · intro hnotL
      rcases (orientCut c).cover (Sum.inl u) with hL | hS | hR
      · exact (hnotL hL).elim
      · exact hS
      · have := hori.2 (Sum.inl u) hR
        simp at this
  have hin : projectIn (orientCut c).sep = Finset.univ \ projectIn (orientCut c).right := by
    ext v
    simp only [mem_projectIn, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro hsep hR
      exact Finset.disjoint_left.1 (orientCut c).disjoint_sep_right hsep hR
    · intro hnotR
      rcases (orientCut c).cover (Sum.inr v) with hL | hS | hR
      · have := hori.1 (Sum.inr v) hL
        simp at this
      · exact hS
      · exact (hnotR hR).elim
  have hc_weight : c.weight (reductionWeight w) =
      vertexWeight w (Finset.univ \ projectOut (orientCut c).left) +
        vertexWeight w (Finset.univ \ projectIn (orientCut c).right) := by
    calc
      c.weight (reductionWeight w) = (orientCut c).weight (reductionWeight w) :=
        (orientCut_weight c _).symm
      _ = vertexWeight (reductionWeight w) (orientCut c).sep :=
        UndirectedVertexCut.weight_eq _ _
      _ = vertexWeight w (projectOut (orientCut c).sep) +
            vertexWeight w (projectIn (orientCut c).sep) :=
        vertexWeight_reductionWeight_eq_add w (orientCut c).sep
      _ = vertexWeight w (Finset.univ \ projectOut (orientCut c).left) +
            vertexWeight w (Finset.univ \ projectIn (orientCut c).right) := by rw [hout, hin]
  have hL_compl := vertexWeight_compl_add w (projectOut (orientCut c).left)
  have hR_compl := vertexWeight_compl_add w (projectIn (orientCut c).right)
  have htot := (extractDirectedCut c).totalWeight_eq_sum w
  rw [extractDirectedCut_left, extractDirectedCut_right] at htot
  omega

/-- Subtraction form `w(S) = w'(S') - w(V)` of the cut-extraction weight identity
(Proof of Theorem 3.1 of `arXiv:2508.20305`). -/
theorem weight_extractDirectedCut_eq_sub {V : Type u} [Fintype V] [DecidableEq V]
    {G : Digraph V} (w : V → ℕ) (c : UndirectedVertexCut (reductionGraph G)) :
    (extractDirectedCut c).weight w = c.weight (reductionWeight w) - totalWeight w := by
  have h := weight_extractDirectedCut_add_totalWeight w c
  omega

/-- Lift a directed vertex cut `(L, S, R)` of `G` to the oriented undirected vertex cut
`(L_out, (V_out \ L_out) ∪ (V_in \ R_in), R_in)` of `G'`. -/
def liftDirectedCut {V : Type u} [Fintype V] [DecidableEq V] {G : Digraph V}
    (d : DirectedVertexCut G) : UndirectedVertexCut (reductionGraph G) where
  left := outCopyFinset d.left
  sep := outCopyFinset (Finset.univ \ d.left) ∪ inCopyFinset (Finset.univ \ d.right)
  right := inCopyFinset d.right
  left_nonempty := by
    obtain ⟨u, hu⟩ := d.left_nonempty
    exact ⟨Sum.inl u, inl_mem_outCopyFinset.2 hu⟩
  right_nonempty := by
    obtain ⟨v, hv⟩ := d.right_nonempty
    exact ⟨Sum.inr v, inr_mem_inCopyFinset.2 hv⟩
  disjoint_left_sep := by
    refine Finset.disjoint_union_right.2 ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases mem_outCopyFinset.1 hx1 with ⟨u, hu, rfl⟩
      exact (Finset.mem_sdiff.1 (inl_mem_outCopyFinset.1 hx2)).2 hu
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases mem_outCopyFinset.1 hx1 with ⟨u, -, rfl⟩
      exact inl_notMem_inCopyFinset hx2
  disjoint_left_right := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_outCopyFinset.1 hx1 with ⟨u, -, rfl⟩
    exact inl_notMem_inCopyFinset hx2
  disjoint_sep_right := by
    refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases mem_outCopyFinset.1 hx1 with ⟨u, -, rfl⟩
      exact inl_notMem_inCopyFinset hx2
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases mem_inCopyFinset.1 hx2 with ⟨v, hv, rfl⟩
      exact (Finset.mem_sdiff.1 (inr_mem_inCopyFinset.1 hx1)).2 hv
  cover x := by
    cases x with
    | inl u =>
      by_cases hu : u ∈ d.left
      · exact Or.inl (inl_mem_outCopyFinset.2 hu)
      · exact Or.inr (Or.inl (Finset.mem_union_left _ (inl_mem_outCopyFinset.2 (by simp [hu]))))
    | inr v =>
      by_cases hv : v ∈ d.right
      · exact Or.inr (Or.inr (inr_mem_inCopyFinset.2 hv))
      · exact Or.inr (Or.inl (Finset.mem_union_right _ (inr_mem_inCopyFinset.2 (by simp [hv]))))
  no_edge x hx y hy hadj := by
    rcases mem_outCopyFinset.1 hx with ⟨u, hu, rfl⟩
    rcases mem_inCopyFinset.1 hy with ⟨v, hv, rfl⟩
    rcases (reductionGraph_adj_inl_inr G u v).1 hadj with rfl | huv
    · exact Finset.disjoint_left.1 d.disjoint_left_right hu hv
    · exact d.no_edge u hu v hv huv

@[simp]
theorem liftDirectedCut_left {V : Type u} [Fintype V] [DecidableEq V] {G : Digraph V}
    (d : DirectedVertexCut G) : (liftDirectedCut d).left = outCopyFinset d.left := by
  simp [liftDirectedCut]

@[simp]
theorem liftDirectedCut_right {V : Type u} [Fintype V] [DecidableEq V] {G : Digraph V}
    (d : DirectedVertexCut G) : (liftDirectedCut d).right = inCopyFinset d.right := by
  simp [liftDirectedCut]

theorem liftDirectedCut_isOriented {V : Type u} [Fintype V] [DecidableEq V] {G : Digraph V}
    (d : DirectedVertexCut G) : IsOrientedCut (liftDirectedCut d) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [liftDirectedCut_left] at hx
    rcases mem_outCopyFinset.1 hx with ⟨_, _, rfl⟩
    rfl
  · intro y hy
    rw [liftDirectedCut_right] at hy
    rcases mem_inCopyFinset.1 hy with ⟨_, _, rfl⟩
    rfl

@[simp]
theorem extractDirectedCut_liftDirectedCut {V : Type u} [Fintype V] [DecidableEq V]
    {G : Digraph V} (d : DirectedVertexCut G) :
    extractDirectedCut (liftDirectedCut d) = d := by
  have hori : orientCut (liftDirectedCut d) = liftDirectedCut d :=
    orientCut_eq_self (liftDirectedCut_isOriented d)
  ext x
  · rw [extractDirectedCut_left, hori, liftDirectedCut_left, projectOut_outCopyFinset]
  · rw [extractDirectedCut_sep, d.sep_eq_univ_sdiff, extractDirectedCut_left,
      extractDirectedCut_right, hori, liftDirectedCut_left, liftDirectedCut_right,
      projectOut_outCopyFinset, projectIn_inCopyFinset]
  · rw [extractDirectedCut_right, hori, liftDirectedCut_right, projectIn_inCopyFinset]

theorem liftDirectedCut_extractDirectedCut {V : Type u} [Fintype V] [DecidableEq V]
    {G : Digraph V} (c : UndirectedVertexCut (reductionGraph G)) :
    liftDirectedCut (extractDirectedCut c) = orientCut c := by
  have hori : IsOrientedCut (orientCut c) := reductionGraph_cut_orient c
  ext x
  · rw [liftDirectedCut_left, extractDirectedCut_left, outCopyFinset_projectOut_eq hori.1]
  · cases x with
    | inl u =>
      simp only [liftDirectedCut, extractDirectedCut_left, Finset.mem_union,
        inl_mem_outCopyFinset, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_projectOut,
        inl_notMem_inCopyFinset, or_false]
      constructor
      · intro hnotL
        rcases (orientCut c).cover (Sum.inl u) with hL | hS | hR
        · exact (hnotL hL).elim
        · exact hS
        · have := hori.2 (Sum.inl u) hR
          simp at this
      · intro hS hL
        exact Finset.disjoint_left.1 (orientCut c).disjoint_left_sep hL hS
    | inr v =>
      simp only [liftDirectedCut, extractDirectedCut_right, Finset.mem_union,
        inr_notMem_outCopyFinset, false_or, inr_mem_inCopyFinset, Finset.mem_sdiff,
        Finset.mem_univ, true_and, mem_projectIn]
      constructor
      · intro hnotR
        rcases (orientCut c).cover (Sum.inr v) with hL | hS | hR
        · have := hori.1 (Sum.inr v) hL
          simp at this
        · exact hS
        · exact (hnotR hR).elim
      · intro hS hR
        exact Finset.disjoint_left.1 (orientCut c).disjoint_sep_right hS hR
  · rw [liftDirectedCut_right, extractDirectedCut_right, inCopyFinset_projectIn_eq hori.2]

/-- Exact weight formula for lifted cuts: `w'(liftDirectedCut d) = w(d) + w(V)`. -/
theorem weight_liftDirectedCut {V : Type u} [Fintype V] [DecidableEq V] {G : Digraph V}
    (w : V → ℕ) (d : DirectedVertexCut G) :
    (liftDirectedCut d).weight (reductionWeight w) = d.weight w + totalWeight w := by
  have h := weight_extractDirectedCut_add_totalWeight w (liftDirectedCut d)
  rw [extractDirectedCut_liftDirectedCut] at h
  exact h.symm

/-- Neighborhood-cut construction from the proof of Lemma 3.5 / Lemma 3.6 (lines 434–435, 452–453):
given a directed vertex cut `(L, S, R)` of `G`, setting
`X = V_out \ (L_out ∪ N_{G'}(R_in))` produces the undirected vertex cut
`(L_out ∪ X, N_{G'}(R_in), R_in)` in `G'` with weight `w(N_G^in(R)) + w(V)`. -/
noncomputable def liftNeighborhoodCut {V : Type u} [Fintype V] {G : Digraph V}
    (d : DirectedVertexCut G) : UndirectedVertexCut (reductionGraph G) := by
  classical
  exact (liftDirectedCut d).tightenRight

theorem weight_liftNeighborhoodCut {V : Type u} [Fintype V] {G : Digraph V}
    (w : V → ℕ) (d : DirectedVertexCut G) :
    (liftNeighborhoodCut d).weight (reductionWeight w) =
      vertexWeight w (externalInNeighborFinset G d.right) + totalWeight w := by
  classical
  have hRin : ∀ x ∈ inCopyFinset d.right, x.isRight := by
    intro x hx
    rcases mem_inCopyFinset.1 hx with ⟨_, _, rfl⟩
    rfl
  have hRne : (inCopyFinset d.right).Nonempty := by
    obtain ⟨v, hv⟩ := d.right_nonempty
    exact ⟨Sum.inr v, inr_mem_inCopyFinset.2 hv⟩
  have hsep : (liftNeighborhoodCut d).sep =
      externalNeighborFinset (reductionGraph G) (inCopyFinset d.right) := by
    simp [liftNeighborhoodCut]
  rw [UndirectedVertexCut.weight_eq, hsep,
    weight_externalNeighborFinset_reductionGraph G w hRne hRin, projectIn_inCopyFinset]

/-! ### Section 3.2: Global Minimum Vertex Cut (Lemma 3.5) -/

/-- **Lemma 3.5 (`lemma:min-cut-G'-G`):** The global minimum weighted vertex cut of `G'` satisfies
`κ_{G'} = κ_G + w(V)` (in `ℕ∞`, holding for all `G` and `w : V → ℕ`, with both sides `⊤` iff `G`
is complete). -/
theorem undirectedMinVertexCut_reductionGraph {V : Type u} [Fintype V] (G : Digraph V)
    (w : V → ℕ) :
    undirectedMinVertexCut (reductionGraph G) (reductionWeight w) =
      directedMinVertexCut G w + (totalWeight w : ℕ∞) := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_directedMinVertexCut_add fun d ↦ ?_
    calc
      undirectedMinVertexCut (reductionGraph G) (reductionWeight w)
        ≤ ((liftDirectedCut d).weight (reductionWeight w) : ℕ∞) :=
        undirectedMinVertexCut_le (liftDirectedCut d)
      _ = (d.weight w : ℕ∞) + (totalWeight w : ℕ∞) := by
        rw [weight_liftDirectedCut, Nat.cast_add]
  · refine le_undirectedMinVertexCut fun c ↦ ?_
    calc
      directedMinVertexCut G w + (totalWeight w : ℕ∞)
        ≤ ((extractDirectedCut c).weight w : ℕ∞) + (totalWeight w : ℕ∞) :=
        add_le_add_left (directedMinVertexCut_le (extractDirectedCut c)) _
      _ = (c.weight (reductionWeight w) : ℕ∞) := by
        rw [← Nat.cast_add, weight_extractDirectedCut_add_totalWeight]

/-- Subtraction form of Lemma 3.5: `κ_G = κ_{G'} - w(V)`. -/
theorem directedMinVertexCut_eq_reductionGraph_sub {V : Type u} [Fintype V] (G : Digraph V)
    (w : V → ℕ) :
    directedMinVertexCut G w =
      undirectedMinVertexCut (reductionGraph G) (reductionWeight w) - (totalWeight w : ℕ∞) := by
  rw [undirectedMinVertexCut_reductionGraph, enat_add_sub_natCast]

/-- Optimality preservation under cut extraction for global minimum vertex cuts: if `c` is a
minimum vertex cut of `G'`, then `extractDirectedCut c` is a minimum directed vertex cut of `G`. -/
theorem extractDirectedCut_isMin_global {V : Type u} [Fintype V] [DecidableEq V] {G : Digraph V}
    (w : V → ℕ) {c : UndirectedVertexCut (reductionGraph G)}
    (hc : (c.weight (reductionWeight w) : ℕ∞) =
      undirectedMinVertexCut (reductionGraph G) (reductionWeight w)) :
    ((extractDirectedCut c).weight w : ℕ∞) = directedMinVertexCut G w := by
  rw [directedMinVertexCut_eq_reductionGraph_sub, ← hc,
    ← weight_extractDirectedCut_add_totalWeight w c, Nat.cast_add, enat_add_sub_natCast]

/-! ### Section 3.3: All-Pairs Minimum Vertex Cut (Lemma 3.6) -/

theorem extractDirectedCut_isPairCut {V : Type u} [Fintype V] [DecidableEq V] {G : Digraph V}
    {s t : V} {c : UndirectedVertexCut (reductionGraph G)}
    (hc : c.IsPairCut (Sum.inl s) (Sum.inr t)) :
    (extractDirectedCut c).IsPairCut s t := by
  rw [UndirectedVertexCut.isPairCut_iff] at hc
  have hori : IsOrientedCut c := by
    rcases reductionGraph_cut_side_cases c with h1 | h2
    · exact h1
    · have := h2.1 (Sum.inl s) hc.1
      simp at this
  have heq : orientCut c = c := orientCut_eq_self hori
  rw [DirectedVertexCut.isPairCut_iff]
  exact ⟨by simpa [extractDirectedCut_left, heq] using hc.1,
    by simpa [extractDirectedCut_right, heq] using hc.2⟩

theorem liftDirectedCut_isPairCut {V : Type u} [Fintype V] [DecidableEq V] {G : Digraph V}
    {s t : V} {d : DirectedVertexCut G} (hd : d.IsPairCut s t) :
    (liftDirectedCut d).IsPairCut (Sum.inl s) (Sum.inr t) := by
  rw [DirectedVertexCut.isPairCut_iff] at hd
  rw [UndirectedVertexCut.isPairCut_iff, liftDirectedCut_left, liftDirectedCut_right]
  exact ⟨inl_mem_outCopyFinset.2 hd.1, inr_mem_inCopyFinset.2 hd.2⟩

/-- **Lemma 3.6 (additive form, valid for all `s, t ∈ V`):**
`κ_{G'}(s_out, t_in) = κ_G(s, t) + w(V)` in `ℕ∞` (both sides equal `⊤` when `s = t` or
`(s, t) ∈ E`). -/
theorem undirectedPairMinVertexCut_reductionGraph {V : Type u} [Fintype V] (G : Digraph V)
    (w : V → ℕ) (s t : V) :
    undirectedPairMinVertexCut (reductionGraph G) (reductionWeight w) (Sum.inl s) (Sum.inr t) =
      directedPairMinVertexCut G w s t + (totalWeight w : ℕ∞) := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_directedPairMinVertexCut_add fun d hd ↦ ?_
    calc
      undirectedPairMinVertexCut (reductionGraph G) (reductionWeight w) (Sum.inl s) (Sum.inr t)
        ≤ ((liftDirectedCut d).weight (reductionWeight w) : ℕ∞) :=
        undirectedPairMinVertexCut_le (liftDirectedCut d) (liftDirectedCut_isPairCut hd)
      _ = (d.weight w : ℕ∞) + (totalWeight w : ℕ∞) := by
        rw [weight_liftDirectedCut, Nat.cast_add]
  · refine le_undirectedPairMinVertexCut fun c hc ↦ ?_
    calc
      directedPairMinVertexCut G w s t + (totalWeight w : ℕ∞)
        ≤ ((extractDirectedCut c).weight w : ℕ∞) + (totalWeight w : ℕ∞) :=
        add_le_add_left
          (directedPairMinVertexCut_le (extractDirectedCut c) (extractDirectedCut_isPairCut hc)) _
      _ = (c.weight (reductionWeight w) : ℕ∞) := by
        rw [← Nat.cast_add, weight_extractDirectedCut_add_totalWeight]

/-- **Lemma 3.6 (`lemma:pair-min-cut-G'-G`):** Let `s, t ∈ V` with `s ≠ t` and `(s, t) ∉ E`.
Then `κ_G(s, t) = κ_{G'}(s_out, t_in) - w(V)`. (The identity also holds unconditionally in `ℕ∞`.) -/
theorem directedPairMinVertexCut_eq_reductionGraph {V : Type u} [Fintype V] (G : Digraph V)
    (w : V → ℕ) (s t : V) :
    directedPairMinVertexCut G w s t =
      undirectedPairMinVertexCut (reductionGraph G) (reductionWeight w) (Sum.inl s) (Sum.inr t) -
        (totalWeight w : ℕ∞) := by
  rw [undirectedPairMinVertexCut_reductionGraph, enat_add_sub_natCast]

/-- Optimality preservation under cut extraction for `(s, t)`-minimum vertex cuts. -/
theorem extractDirectedCut_isMin_pair {V : Type u} [Fintype V] [DecidableEq V] {G : Digraph V}
    (w : V → ℕ) {s t : V} {c : UndirectedVertexCut (reductionGraph G)}
    (hc : c.IsPairCut (Sum.inl s) (Sum.inr t))
    (hmin : (c.weight (reductionWeight w) : ℕ∞) =
      undirectedPairMinVertexCut (reductionGraph G) (reductionWeight w) (Sum.inl s) (Sum.inr t)) :
    (extractDirectedCut c).IsPairCut s t ∧
      ((extractDirectedCut c).weight w : ℕ∞) = directedPairMinVertexCut G w s t := by
  refine ⟨extractDirectedCut_isPairCut hc, ?_⟩
  rw [directedPairMinVertexCut_eq_reductionGraph, ← hmin,
    ← weight_extractDirectedCut_add_totalWeight w c, Nat.cast_add, enat_add_sub_natCast]

/-! ### Section 3.4: Single-Source and Single-Sink Minimum Vertex Cut (Corollary 3.7) -/

/-- Additive form of Corollary 3.7 (single-source): `κ_{G'}(s_out) = κ_G(s, *) + w(V)`. -/
theorem undirectedSingleVertexMinVertexCut_reductionGraph_inl {V : Type u} [Fintype V]
    (G : Digraph V) (w : V → ℕ) (s : V) :
    undirectedSingleVertexMinVertexCut (reductionGraph G) (reductionWeight w) (Sum.inl s) =
      directedSingleSourceMinVertexCut G w s + (totalWeight w : ℕ∞) := by
  rw [undirectedSingleVertexMinVertexCut_eq_iInf_pair,
    directedSingleSourceMinVertexCut_eq_iInf_pair, iInf_add_natCast]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun v ↦ ?_
    rw [← undirectedPairMinVertexCut_reductionGraph]
    exact iInf_le _ (Sum.inr v)
  · refine le_iInf fun y ↦ ?_
    cases y with
    | inl v =>
      by_cases hsv : s = v
      · subst hsv
        rw [undirectedPairMinVertexCut_self]
        exact le_top
      · rw [undirectedPairMinVertexCut_of_adj _ ((reductionGraph_adj_inl_inl G s v).2 hsv)]
        exact le_top
    | inr v =>
      rw [undirectedPairMinVertexCut_reductionGraph]
      exact iInf_le _ v

/-- Additive form of Corollary 3.7 (single-sink): `κ_{G'}(t_in) = κ_G(*, t) + w(V)`. -/
theorem undirectedSingleVertexMinVertexCut_reductionGraph_inr {V : Type u} [Fintype V]
    (G : Digraph V) (w : V → ℕ) (t : V) :
    undirectedSingleVertexMinVertexCut (reductionGraph G) (reductionWeight w) (Sum.inr t) =
      directedSingleSinkMinVertexCut G w t + (totalWeight w : ℕ∞) := by
  rw [undirectedSingleVertexMinVertexCut_eq_iInf_pair,
    directedSingleSinkMinVertexCut_eq_iInf_pair, iInf_add_natCast]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun u ↦ ?_
    rw [← undirectedPairMinVertexCut_reductionGraph, undirectedPairMinVertexCut_comm]
    exact iInf_le _ (Sum.inl u)
  · refine le_iInf fun x ↦ ?_
    cases x with
    | inl u =>
      rw [undirectedPairMinVertexCut_comm, undirectedPairMinVertexCut_reductionGraph]
      exact iInf_le _ u
    | inr v =>
      by_cases htv : t = v
      · subst htv
        rw [undirectedPairMinVertexCut_self]
        exact le_top
      · rw [undirectedPairMinVertexCut_of_adj _ ((reductionGraph_adj_inr_inr G t v).2 htv)]
        exact le_top

/-- **Corollary 3.7, part 1 (`corollary:single-source-min-cut-G'-G`):**
`κ_G(s, *) = κ_{G'}(s_out) - w(V)`. -/
theorem directedSingleSourceMinVertexCut_eq_reductionGraph {V : Type u} [Fintype V]
    (G : Digraph V) (w : V → ℕ) (s : V) :
    directedSingleSourceMinVertexCut G w s =
      undirectedSingleVertexMinVertexCut (reductionGraph G) (reductionWeight w) (Sum.inl s) -
        (totalWeight w : ℕ∞) := by
  rw [undirectedSingleVertexMinVertexCut_reductionGraph_inl, enat_add_sub_natCast]

/-- **Corollary 3.7, part 2 (`corollary:single-source-min-cut-G'-G`):**
`κ_G(*, t) = κ_{G'}(t_in) - w(V)`. -/
theorem directedSingleSinkMinVertexCut_eq_reductionGraph {V : Type u} [Fintype V]
    (G : Digraph V) (w : V → ℕ) (t : V) :
    directedSingleSinkMinVertexCut G w t =
      undirectedSingleVertexMinVertexCut (reductionGraph G) (reductionWeight w) (Sum.inr t) -
        (totalWeight w : ℕ∞) := by
  rw [undirectedSingleVertexMinVertexCut_reductionGraph_inr, enat_add_sub_natCast]

/-- Optimality preservation under cut extraction for single-source `s`-vertex cuts. -/
theorem extractDirectedCut_isMin_singleSource {V : Type u} [Fintype V] [DecidableEq V]
    {G : Digraph V} (w : V → ℕ) {s : V} {c : UndirectedVertexCut (reductionGraph G)}
    (hc : c.IsVertexCutAt (Sum.inl s))
    (hmin : (c.weight (reductionWeight w) : ℕ∞) =
      undirectedSingleVertexMinVertexCut (reductionGraph G) (reductionWeight w) (Sum.inl s)) :
    (extractDirectedCut c).IsSourceCut s ∧
      ((extractDirectedCut c).weight w : ℕ∞) = directedSingleSourceMinVertexCut G w s := by
  rw [UndirectedVertexCut.isVertexCutAt_iff] at hc
  have hori : IsOrientedCut c := by
    rcases reductionGraph_cut_side_cases c with h1 | h2
    · exact h1
    · have := h2.1 (Sum.inl s) hc
      simp at this
  have heq : orientCut c = c := orientCut_eq_self hori
  refine ⟨?_, ?_⟩
  · rw [DirectedVertexCut.isSourceCut_iff, extractDirectedCut_left, heq, mem_projectOut]
    exact hc
  · rw [directedSingleSourceMinVertexCut_eq_reductionGraph, ← hmin,
      ← weight_extractDirectedCut_add_totalWeight w c, Nat.cast_add, enat_add_sub_natCast]

/-- Optimality preservation under cut extraction for single-sink `t`-vertex cuts. -/
theorem extractDirectedCut_isMin_singleSink {V : Type u} [Fintype V] [DecidableEq V]
    {G : Digraph V} (w : V → ℕ) {t : V} {c : UndirectedVertexCut (reductionGraph G)}
    (hc : c.IsVertexCutAt (Sum.inr t))
    (hmin : (c.weight (reductionWeight w) : ℕ∞) =
      undirectedSingleVertexMinVertexCut (reductionGraph G) (reductionWeight w) (Sum.inr t)) :
    (extractDirectedCut c).IsSinkCut t ∧
      ((extractDirectedCut c).weight w : ℕ∞) = directedSingleSinkMinVertexCut G w t := by
  rw [UndirectedVertexCut.isVertexCutAt_iff] at hc
  have hnot : ¬∀ x ∈ c.left, x.isLeft := by
    intro hall
    have := hall (Sum.inr t) hc
    simp at this
  have heq : orientCut c = c.swap := orientCut_eq_swap hnot
  refine ⟨?_, ?_⟩
  · rw [DirectedVertexCut.isSinkCut_iff, extractDirectedCut_right, heq,
      UndirectedVertexCut.swap_right, mem_projectIn]
    exact hc
  · rw [directedSingleSinkMinVertexCut_eq_reductionGraph, ← hmin,
      ← weight_extractDirectedCut_add_totalWeight w c, Nat.cast_add, enat_add_sub_natCast]

/-! ### Section 3.5: Steiner Minimum Vertex Cut (Corollary 3.8) -/

/-- Additive form of Corollary 3.8: the undirected Steiner minimum vertex cut of `G'` on
`T' = T_out ∪ T_in` equals the directed Steiner minimum vertex cut of `G` on `T` plus `w(V)`. -/
theorem undirectedSteinerMinVertexCut_reductionGraph {V : Type u} [Fintype V]
    (G : Digraph V) (w : V → ℕ) (T : Finset V) :
    undirectedSteinerMinVertexCut (reductionGraph G) (reductionWeight w) (reductionTerminals T) =
      directedSteinerMinVertexCut G w T + (totalWeight w : ℕ∞) := by
  rw [undirectedSteinerMinVertexCut_eq_iInf_pair, directedSteinerMinVertexCut_eq_iInf_pair,
    iInf_add_natCast]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun s ↦ ?_
    rw [iInf_add_natCast]
    refine le_iInf fun hs ↦ ?_
    rw [iInf_add_natCast]
    refine le_iInf fun t ↦ ?_
    rw [iInf_add_natCast]
    refine le_iInf fun ht ↦ ?_
    rw [← undirectedPairMinVertexCut_reductionGraph]
    exact (iInf₂_le (Sum.inl s) (mem_reductionTerminals_inl.2 hs)).trans
      (iInf₂_le (Sum.inr t) (mem_reductionTerminals_inr.2 ht))
  · refine le_iInf₂ fun s' hs' ↦ le_iInf₂ fun t' ht' ↦ ?_
    cases s' with
    | inl s =>
      cases t' with
      | inl t =>
        by_cases hst : s = t
        · subst hst
          rw [undirectedPairMinVertexCut_self]
          exact le_top
        · rw [undirectedPairMinVertexCut_of_adj _ ((reductionGraph_adj_inl_inl G s t).2 hst)]
          exact le_top
      | inr t =>
        have hs : s ∈ T := mem_reductionTerminals_inl.1 hs'
        have ht : t ∈ T := mem_reductionTerminals_inr.1 ht'
        rw [undirectedPairMinVertexCut_reductionGraph]
        refine (iInf_le _ s).trans ?_
        rw [iInf_add_natCast]
        refine (iInf_le _ hs).trans ?_
        rw [iInf_add_natCast]
        refine (iInf_le _ t).trans ?_
        rw [iInf_add_natCast]
        exact iInf_le _ ht
    | inr t =>
      cases t' with
      | inl s =>
        have hs : s ∈ T := mem_reductionTerminals_inl.1 ht'
        have ht : t ∈ T := mem_reductionTerminals_inr.1 hs'
        rw [undirectedPairMinVertexCut_comm, undirectedPairMinVertexCut_reductionGraph]
        refine (iInf_le _ s).trans ?_
        rw [iInf_add_natCast]
        refine (iInf_le _ hs).trans ?_
        rw [iInf_add_natCast]
        refine (iInf_le _ t).trans ?_
        rw [iInf_add_natCast]
        exact iInf_le _ ht
      | inr s =>
        by_cases hts : t = s
        · subst hts
          rw [undirectedPairMinVertexCut_self]
          exact le_top
        · rw [undirectedPairMinVertexCut_of_adj _ ((reductionGraph_adj_inr_inr G t s).2 hts)]
          exact le_top

/-- **Corollary 3.8 (`corollary:steiner-min-cut-G'-G`):** For any terminal set `T ⊆ V` and
`T' = T_out ∪ T_in`, the directed Steiner minimum vertex cut in `G` equals the undirected Steiner
minimum vertex cut in `G'` minus `w(V)`. -/
theorem directedSteinerMinVertexCut_eq_reductionGraph {V : Type u} [Fintype V]
    (G : Digraph V) (w : V → ℕ) (T : Finset V) :
    directedSteinerMinVertexCut G w T =
      undirectedSteinerMinVertexCut (reductionGraph G) (reductionWeight w) (reductionTerminals T) -
        (totalWeight w : ℕ∞) := by
  rw [undirectedSteinerMinVertexCut_reductionGraph, enat_add_sub_natCast]

/-- Explicit infimum form matching Corollary 3.8 (`corollary:steiner-min-cut-G'-G`):
`⨅ s ∈ T, ⨅ t ∈ T, κ_G(s, t) = (⨅ s' ∈ T', ⨅ t' ∈ T', κ_{G'}(s', t')) - w(V)`. -/
theorem iInf_pair_eq_reductionGraph_sub {V : Type u} [Fintype V]
    (G : Digraph V) (w : V → ℕ) (T : Finset V) :
    (⨅ s ∈ T, ⨅ t ∈ T, directedPairMinVertexCut G w s t) =
      (⨅ s' ∈ reductionTerminals T, ⨅ t' ∈ reductionTerminals T,
        undirectedPairMinVertexCut (reductionGraph G) (reductionWeight w) s' t') -
        (totalWeight w : ℕ∞) := by
  rw [← directedSteinerMinVertexCut_eq_iInf_pair, ← undirectedSteinerMinVertexCut_eq_iInf_pair]
  exact directedSteinerMinVertexCut_eq_reductionGraph G w T

/-- Optimality preservation under cut extraction for Steiner vertex cuts. -/
theorem extractDirectedCut_isMin_steiner {V : Type u} [Fintype V] [DecidableEq V]
    {G : Digraph V} (w : V → ℕ) {T : Finset V} {c : UndirectedVertexCut (reductionGraph G)}
    (hc : c.IsSteinerCut (reductionTerminals T))
    (hmin : (c.weight (reductionWeight w) : ℕ∞) =
      undirectedSteinerMinVertexCut (reductionGraph G) (reductionWeight w) (reductionTerminals T)) :
    (extractDirectedCut c).IsSteinerCut T ∧
      ((extractDirectedCut c).weight w : ℕ∞) = directedSteinerMinVertexCut G w T := by
  rw [UndirectedVertexCut.isSteinerCut_iff] at hc
  have hSteiner : (extractDirectedCut c).IsSteinerCut T := by
    rw [DirectedVertexCut.isSteinerCut_iff]
    have hori : IsOrientedCut (orientCut c) := reductionGraph_cut_orient c
    rcases orientCut_eq_or_swap c with heq | heq
    · rcases hc with ⟨⟨x, hxT, hxL⟩, ⟨y, hyT, hyR⟩⟩
      cases x with
      | inl s =>
        cases y with
        | inl t =>
          have := hori.2 (Sum.inl t) (by simpa [heq] using hyR)
          simp at this
        | inr t =>
          exact ⟨⟨s, mem_reductionTerminals_inl.1 hxT,
            by simpa [extractDirectedCut_left, heq] using hxL⟩,
            ⟨t, mem_reductionTerminals_inr.1 hyT,
              by simpa [extractDirectedCut_right, heq] using hyR⟩⟩
      | inr s =>
        have := hori.1 (Sum.inr s) (by simpa [heq] using hxL)
        simp at this
    · rcases hc with ⟨⟨x, hxT, hxL⟩, ⟨y, hyT, hyR⟩⟩
      cases x with
      | inl s =>
        have := hori.2 (Sum.inl s) (by simpa [heq] using hxL)
        simp at this
      | inr t =>
        cases y with
        | inl s =>
          exact ⟨⟨s, mem_reductionTerminals_inl.1 hyT,
            by simpa [extractDirectedCut_left, heq] using hyR⟩,
            ⟨t, mem_reductionTerminals_inr.1 hxT,
              by simpa [extractDirectedCut_right, heq] using hxL⟩⟩
        | inr s =>
          have := hori.1 (Sum.inr s) (by simpa [heq] using hyR)
          simp at this
  refine ⟨hSteiner, ?_⟩
  rw [directedSteinerMinVertexCut_eq_reductionGraph, ← hmin,
    ← weight_extractDirectedCut_add_totalWeight w c, Nat.cast_add, enat_add_sub_natCast]

/-! ### Section 3.6: Main Reduction Theorem (Theorem 3.1) -/

/-- **Theorem 3.1 (`thm:reduction`):** Given a vertex-weighted directed graph `G = (V, E, w)` on
`n = |V|` vertices, the undirected graph `G' = reductionGraph G` with weights
`w' = reductionWeight w` satisfies:
1. `|V'| = 2n` and `n^2 ≤ |E'| ≤ 2n^2` (with `|E'| ≤ 2 * C(n, 2) + n + m`),
2. global cut equivalence `κ_{G'} = κ_G + w(V)`,
3. all-pairs cut equivalence `κ_G(s, t) = κ_{G'}(s_out, t_in) - w(V)` for all `s, t ∈ V`,
4. single-source and single-sink cut equivalences `κ_G(s, *) = κ_{G'}(s_out) - w(V)` and
   `κ_G(*, t) = κ_{G'}(t_in) - w(V)`,
5. Steiner cut equivalence with `T' = reductionTerminals T` of size `2|T|`, and
6. explicit cut extraction `c ↦ extractDirectedCut c` satisfying `w(S) = w'(S') - w(V)` for every
   undirected vertex cut `c` of `G'`. -/
theorem reduction_theorem {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (w : V → ℕ) :
    Fintype.card (V ⊕ V) = 2 * Fintype.card V ∧
      (Fintype.card V) ^ 2 ≤ (reductionGraph G).edgeFinset.card ∧
      (reductionGraph G).edgeFinset.card ≤ 2 * (Fintype.card V) ^ 2 ∧
      (reductionGraph G).edgeFinset.card ≤
        2 * (Fintype.card V).choose 2 + Fintype.card V + (arcFinset G).card ∧
      undirectedMinVertexCut (reductionGraph G) (reductionWeight w) =
        directedMinVertexCut G w + (totalWeight w : ℕ∞) ∧
      (∀ s t : V, directedPairMinVertexCut G w s t =
        undirectedPairMinVertexCut (reductionGraph G) (reductionWeight w)
          (Sum.inl s) (Sum.inr t) - (totalWeight w : ℕ∞)) ∧
      (∀ s : V, directedSingleSourceMinVertexCut G w s =
        undirectedSingleVertexMinVertexCut (reductionGraph G) (reductionWeight w) (Sum.inl s) -
          (totalWeight w : ℕ∞)) ∧
      (∀ t : V, directedSingleSinkMinVertexCut G w t =
        undirectedSingleVertexMinVertexCut (reductionGraph G) (reductionWeight w) (Sum.inr t) -
          (totalWeight w : ℕ∞)) ∧
      (∀ T : Finset V, (reductionTerminals T).card = 2 * T.card ∧
        directedSteinerMinVertexCut G w T =
          undirectedSteinerMinVertexCut (reductionGraph G) (reductionWeight w)
            (reductionTerminals T) - (totalWeight w : ℕ∞)) ∧
      (∀ c : UndirectedVertexCut (reductionGraph G),
        (extractDirectedCut c).weight w = c.weight (reductionWeight w) - totalWeight w) :=
  ⟨card_reductionVertices,
    sq_le_card_edgeFinset_reductionGraph G,
    card_edgeFinset_reductionGraph_le G,
    card_edgeFinset_reductionGraph_le_formula G,
    undirectedMinVertexCut_reductionGraph G w,
    fun s t ↦ directedPairMinVertexCut_eq_reductionGraph G w s t,
    fun s ↦ directedSingleSourceMinVertexCut_eq_reductionGraph G w s,
    fun t ↦ directedSingleSinkMinVertexCut_eq_reductionGraph G w t,
    fun T ↦ ⟨card_reductionTerminals T, directedSteinerMinVertexCut_eq_reductionGraph G w T⟩,
    fun c ↦ weight_extractDirectedCut_eq_sub w c⟩

end Papers.arxiv_2508_20305
