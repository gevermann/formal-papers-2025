module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveed Ahmed Azam, Seemab Hayat,
   "Enumeration of Tree-like Multigraphs with a Given Number of Vertices, Self-loops and
   Multiple Edges", arXiv:2510.22302 (v1), https://arxiv.org/abs/2510.22302. Original paper
   copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22302.SubproblemBounds

/-!
# Section 3.4 Initial Conditions: Canonical Representatives and Lemma 4

Formalizes Section 3.4 initial conditions and Lemma 4 (`\label{lem_4}`, lines 483–529) of Naveed
Ahmed Azam and Seemab Hayat, *"Enumeration of Tree-like Multigraphs with a Given Number of
Vertices, Self-loops and Multiple Edges"* (`arXiv:2510.22302v1`), inside
`namespace Papers.arxiv_2510_22302` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Canonical representatives (`CanonicalRepresentatives`)**: isomorphism uniqueness
   `isoOfMaxVerticesEqOne` for depth-1 ($\mathrm{Max}_{\mathrm{v}} = 1$) multigraphs, 2-vertex
   representatives (`twoVertexMultigraph`, `nonempty_iso_twoVertexMultigraph`), and
   $n$-vertex star representatives (`starMultigraph`, `nonempty_iso_starMultigraph`).
2. **Initial conditions (`Lemma4`)**: all six items (`\label{4_i}`–`\label{4_vi}`) of Lemma 4,
   exact cumulative formulas `countEqLeLeLe_two_one_m` and `countLeLeLeLe_two_one_m` in the
   2-vertex $k = m$ case, and counterexamples to boundary omissions in line 491 (item (i)),
   line 518 (proof of item (iii)), and line 500 (item (iv)).
-/

public section

namespace Papers.arxiv_2510_22302

open SimpleGraph

namespace RootedTreeMultigraph

/-! ### 1. Canonical Representatives on `Fin 2` and `Fin n` -/

section CanonicalRepresentatives

private lemma mem_rootNeighbors_of_mem_children {V : Type*} (P : RootedTreeMultigraph V)
    [Fintype V] {u : V} (hu : u ∈ P.isTree.children P.root P.root) : u ∈ P.rootNeighbors :=
  P.mem_rootNeighbors_iff.mpr ((mem_neighborSet _ _ _).mp (P.children_root_eq_neighborSet ▸ hu))

private lemma card_children_root_eq {V : Type*} (P : RootedTreeMultigraph V) [Fintype V]
    [Fintype (P.isTree.children P.root P.root)] (hP1 : P.maxVertices = 1) :
    Fintype.card (P.isTree.children P.root P.root) = P.vertexCount - 1 := by
  rw [← P.card_rootNeighbors_of_maxVertices_eq_one hP1, ← Fintype.card_coe P.rootNeighbors]
  refine Fintype.card_congr
    ⟨fun u ↦ ⟨u.1, mem_rootNeighbors_of_mem_children P u.2⟩,
      fun u ↦ ⟨u.1, P.children_root_eq_neighborSet.symm ▸
        (mem_neighborSet _ _ _).mpr (P.mem_rootNeighbors_iff.mp u.2)⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩

/-- Uniqueness up to isomorphism for depth-1 rooted tree-like multigraphs
($\mathrm{Max}_{\mathrm{v}} = 1$) whose root children all have descendant self-loop count `g₀` and
root-to-child edge multiplicity `k₀`. -/
noncomputable def isoOfMaxVerticesEqOne {V W : Type*}
    (P : RootedTreeMultigraph V) (Q : RootedTreeMultigraph W)
    [Fintype V] [Fintype W] (g₀ k₀ : ℕ)
    (hcard : P.vertexCount = Q.vertexCount) (hP1 : P.maxVertices = 1) (hQ1 : Q.maxVertices = 1)
    (hroot : Q.selfLoops Q.root = P.selfLoops P.root)
    (hP_child : ∀ u ∈ P.rootNeighbors, P.descendantSelfLoops u = g₀ ∧ P.rootEdgeMult u = k₀)
    (hQ_child : ∀ w ∈ Q.rootNeighbors, Q.descendantSelfLoops w = g₀ ∧ Q.rootEdgeMult w = k₀) :
    P.Iso Q := by
  classical
  let e₁ : P.isTree.children P.root P.root ≃ Q.isTree.children Q.root Q.root :=
    Fintype.equivOfCardEq
      ((card_children_root_eq P hP1).trans (hcard ▸ (card_children_root_eq Q hQ1).symm))
  refine Iso.mkFirstLevel hroot e₁ (fun u ↦ ?_) (fun u ↦ ?_)
  · have hu := mem_rootNeighbors_of_mem_children P u.2
    have hwu := mem_rootNeighbors_of_mem_children Q (e₁ u).2
    have hPu_v : (P.descendantSubgraph u.1).vertexCount = 1 :=
      (P.descendantSubgraph_vertexCount u.1).trans
        (P.descendantVertexCount_eq_one_and_descendantMultEdges_eq_zero_of_maxVertices_eq_one
          hP1 hu).1
    have hQu_v : (Q.descendantSubgraph (e₁ u).1).vertexCount = 1 :=
      (Q.descendantSubgraph_vertexCount (e₁ u).1).trans
        (Q.descendantVertexCount_eq_one_and_descendantMultEdges_eq_zero_of_maxVertices_eq_one
          hQ1 hwu).1
    have hPu_s : (P.descendantSubgraph u.1).totalSelfLoops = g₀ :=
      (P.descendantSubgraph_totalSelfLoops u.1).trans (hP_child u.1 hu).1
    have hQu_s : (Q.descendantSubgraph (e₁ u).1).totalSelfLoops = g₀ :=
      (Q.descendantSubgraph_totalSelfLoops (e₁ u).1).trans (hQ_child (e₁ u).1 hwu).1
    exact ((P.descendantSubgraph u.1).isoSingleVertexMultigraph hPu_v hPu_s).trans
      ((Q.descendantSubgraph (e₁ u).1).isoSingleVertexMultigraph hQu_v hQu_s).symm
  · rw [(hQ_child (e₁ u).1 (mem_rootNeighbors_of_mem_children Q (e₁ u).2)).2,
      (hP_child u.1 (mem_rootNeighbors_of_mem_children P u.2)).2]

/-- In any 2-vertex rooted tree-like multigraph `P`, $\mathrm{Max}_{\mathrm{v}}(P) = 1$,
$\mathrm{Max}_{\mathrm{m}}(P) = 0$, $\mathrm{Max}_{\mathrm{l}}(P) = e(P)$, and
$s(r_P) + \mathrm{Max}_{\mathrm{s}}(P) = s(P)$. -/
theorem two_vertex_invariants {V : Type*} (P : RootedTreeMultigraph V) [Fintype V]
    (hn : P.vertexCount = 2) :
    P.maxVertices = 1 ∧ P.maxMultEdges = 0 ∧ P.maxRootMultEdges = P.totalMultEdges ∧
      P.selfLoops P.root + P.maxSelfLoops = P.totalSelfLoops ∧ ∀ v ∈ P.rootNeighbors,
        P.descendantSelfLoops v = P.maxSelfLoops ∧ P.rootEdgeMult v = P.totalMultEdges := by
  have hmv_pos : 1 ≤ P.maxVertices := P.maxVertices_pos_of_two_le_vertexCount (by omega)
  have hmv_le : P.maxVertices ≤ 1 := by have := P.maxVertices_le_vertexCount_sub_one; omega
  have hmv : P.maxVertices = 1 := by omega
  have hmm : P.maxMultEdges = 0 := P.maxMultEdges_eq_zero_of_maxVertices_eq_one hmv
  have hcard : P.rootNeighbors.card = 1 := by
    rw [P.card_rootNeighbors_of_maxVertices_eq_one hmv, hn]
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcard
  have hv₀_mem : v₀ ∈ P.rootNeighbors := hv₀ ▸ Finset.mem_singleton_self v₀
  obtain ⟨v, hv_adj, _, hvs, _, hvr⟩ := P.exists_adj_root_eq_max_of_two_le_vertexCount (by omega)
  have hvv₀ : v = v₀ := Finset.mem_singleton.mp (hv₀ ▸ P.mem_rootNeighbors_iff.mpr hv_adj)
  rw [hvv₀] at hvs hvr
  have htot_s : P.selfLoops P.root + P.maxSelfLoops = P.totalSelfLoops := by
    have h := P.totalSelfLoops_eq_root_add_sum_rootNeighbors
    rw [hv₀, Finset.sum_singleton, hvs] at h; exact h.symm
  have htot_m : P.maxRootMultEdges = P.totalMultEdges := by
    have h := P.totalMultEdges_eq_sum_rootNeighbors
    have hm0 :=
      (P.descendantVertexCount_eq_one_and_descendantMultEdges_eq_zero_of_maxVertices_eq_one hmv
        hv₀_mem).2
    rw [hv₀, Finset.sum_singleton, hm0, zero_add, hvr] at h; exact h.symm
  refine ⟨hmv, hmm, htot_m, htot_s, fun u hu ↦ ?_⟩
  have huv₀ : u = v₀ := Finset.mem_singleton.mp (hv₀ ▸ hu); rw [huv₀]
  exact ⟨hvs, hvr.trans htot_m⟩

/-- The canonical 2-vertex rooted tree-like multigraph on `Fin 2` with root `0`, child `1`,
`s₀` self-loops on the root, `s₁` self-loops on the child, and `m` multiple edges on `s(0, 1)`. -/
def twoVertexMultigraph (s₀ s₁ m : ℕ) : RootedTreeMultigraph (Fin 2) where
  graph := starGraph (0 : Fin 2)
  isTree := isTree_starGraph (0 : Fin 2)
  root := 0
  selfLoops v := if v = 0 then s₀ else s₁
  edgeMult e := if e = s((0 : Fin 2), 1) then m else 0
  edgeMult_eq_zero_of_not_adj u v h := by
    split_ifs with heq
    · exfalso; apply h; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rfl

@[simp] theorem twoVertexMultigraph_vertexCount (s₀ s₁ m : ℕ) :
    (twoVertexMultigraph s₀ s₁ m).vertexCount = 2 := rfl
@[simp] theorem twoVertexMultigraph_selfLoops_root (s₀ s₁ m : ℕ) :
    (twoVertexMultigraph s₀ s₁ m).selfLoops (twoVertexMultigraph s₀ s₁ m).root = s₀ := by
  unfold twoVertexMultigraph; rfl
@[simp] theorem twoVertexMultigraph_totalSelfLoops (s₀ s₁ m : ℕ) :
    (twoVertexMultigraph s₀ s₁ m).totalSelfLoops = s₀ + s₁ := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [totalSelfLoops_def, huniv, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]; rfl
@[simp] theorem twoVertexMultigraph_totalMultEdges (s₀ s₁ m : ℕ) :
    (twoVertexMultigraph s₀ s₁ m).totalMultEdges = m := by
  rw [totalMultEdges_def]
  change (∑ e : Sym2 (Fin 2), if e = s((0 : Fin 2), 1) then m else 0) = m
  simp
@[simp] theorem twoVertexMultigraph_maxVertices (s₀ s₁ m : ℕ) :
    (twoVertexMultigraph s₀ s₁ m).maxVertices = 1 :=
  ((twoVertexMultigraph s₀ s₁ m).two_vertex_invariants rfl).1
@[simp] theorem twoVertexMultigraph_maxSelfLoops (s₀ s₁ m : ℕ) :
    (twoVertexMultigraph s₀ s₁ m).maxSelfLoops = s₁ := by
  have h := ((twoVertexMultigraph s₀ s₁ m).two_vertex_invariants rfl).2.2.2.1
  rw [twoVertexMultigraph_selfLoops_root, twoVertexMultigraph_totalSelfLoops] at h; omega
@[simp] theorem twoVertexMultigraph_maxMultEdges (s₀ s₁ m : ℕ) :
    (twoVertexMultigraph s₀ s₁ m).maxMultEdges = 0 :=
  ((twoVertexMultigraph s₀ s₁ m).two_vertex_invariants rfl).2.1
@[simp] theorem twoVertexMultigraph_maxRootMultEdges (s₀ s₁ m : ℕ) :
    (twoVertexMultigraph s₀ s₁ m).maxRootMultEdges = m := by
  rw [((twoVertexMultigraph s₀ s₁ m).two_vertex_invariants rfl).2.2.1,
    twoVertexMultigraph_totalMultEdges]

/-- Every 2-vertex rooted tree-like multigraph `P` with $s(r_P) = s_0$,
$\mathrm{Max}_{\mathrm{s}}(P) = s_1$, and $e(P) = m$ is isomorphic to
`twoVertexMultigraph s₀ s₁ m`. -/
theorem nonempty_iso_twoVertexMultigraph {V : Type*} (P : RootedTreeMultigraph V) [Fintype V]
    {s₀ s₁ m : ℕ} (hn : P.vertexCount = 2) (hroot : P.selfLoops P.root = s₀)
    (hs₁ : P.maxSelfLoops = s₁) (hm : P.totalMultEdges = m) :
    Nonempty (P.Iso (twoVertexMultigraph s₀ s₁ m)) := by
  obtain ⟨hmvP, _, _, _, hchildP⟩ := P.two_vertex_invariants hn
  obtain ⟨hmvQ, _, _, _, hchildQ⟩ := (twoVertexMultigraph s₀ s₁ m).two_vertex_invariants rfl
  refine ⟨isoOfMaxVerticesEqOne P (twoVertexMultigraph s₀ s₁ m) s₁ m hn hmvP hmvQ hroot.symm
    (fun u hu ↦ ?_) (fun w hw ↦ ?_)⟩
  · obtain ⟨h1, h2⟩ := hchildP u hu; exact ⟨h1.trans hs₁, h2.trans hm⟩
  · obtain ⟨h1, h2⟩ := hchildQ w hw
    rw [twoVertexMultigraph_maxSelfLoops] at h1; rw [twoVertexMultigraph_totalMultEdges] at h2
    exact ⟨h1, h2⟩

/-- The canonical $n$-vertex star rooted tree-like multigraph on `Fin n` (`[NeZero n]`) with root
`0` adjacent to all `v ≠ 0`, `s₀` self-loops on root `0`, and `0` self-loops/multiple edges on
leaves. -/
def starMultigraph (n s₀ : ℕ) [NeZero n] : RootedTreeMultigraph (Fin n) where
  graph := starGraph (0 : Fin n)
  isTree := isTree_starGraph (0 : Fin n)
  root := 0
  selfLoops v := if v = 0 then s₀ else 0
  edgeMult _ := 0
  edgeMult_eq_zero_of_not_adj _ _ _ := rfl

@[simp] theorem starMultigraph_vertexCount (n s₀ : ℕ) [NeZero n] :
    (starMultigraph n s₀).vertexCount = n := Fintype.card_fin n
@[simp] theorem starMultigraph_selfLoops_root (n s₀ : ℕ) [NeZero n] :
    (starMultigraph n s₀).selfLoops (starMultigraph n s₀).root = s₀ := by
  unfold starMultigraph; rfl
@[simp] theorem starMultigraph_totalSelfLoops (n s₀ : ℕ) [NeZero n] :
    (starMultigraph n s₀).totalSelfLoops = s₀ := by
  rw [totalSelfLoops_def, Fintype.sum_eq_single (0 : Fin n)]
  · rfl
  · intro v hv; change (if v = 0 then s₀ else 0) = 0; simp [hv]
@[simp] theorem starMultigraph_totalMultEdges (n s₀ : ℕ) [NeZero n] :
    (starMultigraph n s₀).totalMultEdges = 0 := by
  rw [totalMultEdges_def]; exact Finset.sum_eq_zero fun _ _ ↦ rfl

/-- The root-neighbor set of `starMultigraph n s₀` is `Finset.univ.erase 0`. -/
theorem starMultigraph_rootNeighbors (n s₀ : ℕ) [NeZero n] :
    (starMultigraph n s₀).rootNeighbors = Finset.univ.erase 0 := by
  ext v; rw [mem_rootNeighbors_iff, Finset.mem_erase]
  change (starGraph (0 : Fin n)).Adj 0 v ↔ v ≠ 0 ∧ v ∈ Finset.univ
  rw [starGraph_adj]; simp [ne_comm]

/-- Subproblem invariants and child invariants of `starMultigraph n s₀` for `2 ≤ n`. -/
theorem starMultigraph_invariants {n : ℕ} (s₀ : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (starMultigraph n s₀).maxVertices = 1 ∧ (starMultigraph n s₀).maxSelfLoops = 0 ∧
      (starMultigraph n s₀).maxMultEdges = 0 ∧ (starMultigraph n s₀).maxRootMultEdges = 0 ∧
      ∀ v ∈ (starMultigraph n s₀).rootNeighbors,
        (starMultigraph n s₀).descendantSelfLoops v = 0 ∧
          (starMultigraph n s₀).rootEdgeMult v = 0 := by
  classical
  set S := starMultigraph n s₀
  have hcard : S.rootNeighbors.card = n - 1 := by
    rw [starMultigraph_rootNeighbors, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fin]
  have hsum_v : ∑ v ∈ S.rootNeighbors, 1 = ∑ v ∈ S.rootNeighbors, S.descendantVertexCount v := by
    have hv := S.vertexCount_eq_one_add_sum_rootNeighbors; rw [starMultigraph_vertexCount] at hv
    rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]; omega
  have hv_eq_one : ∀ v ∈ S.rootNeighbors, S.descendantVertexCount v = 1 := fun v hv ↦
    ((Finset.sum_eq_sum_iff_of_le fun u _ ↦ S.descendantVertexCount_pos u).mp hsum_v v hv).symm
  have hmv_pos : 1 ≤ S.maxVertices :=
    S.maxVertices_pos_of_two_le_vertexCount (by rw [starMultigraph_vertexCount]; exact hn)
  have hmv_le : S.maxVertices ≤ 1 := by
    rw [S.maxVertices_def]; exact Finset.sup_le fun v hv ↦ by rw [hv_eq_one v hv]
  have hmv : S.maxVertices = 1 := by omega
  have hsum_s : ∑ v ∈ S.rootNeighbors, S.descendantSelfLoops v = 0 := by
    have hs := S.totalSelfLoops_eq_root_add_sum_rootNeighbors
    rw [starMultigraph_totalSelfLoops, starMultigraph_selfLoops_root] at hs; omega
  have hs_eq_zero : ∀ v ∈ S.rootNeighbors, S.descendantSelfLoops v = 0 :=
    Finset.sum_eq_zero_iff.mp hsum_s
  have hms : S.maxSelfLoops = 0 := by
    rw [S.maxSelfLoops_def, ← Nat.le_zero]
    exact Finset.sup_le fun v hv ↦ by rw [hs_eq_zero v (Finset.mem_filter.mp hv).1]
  have hmm : S.maxMultEdges = 0 := S.maxMultEdges_eq_zero_of_maxVertices_eq_one hmv
  have hml : S.maxRootMultEdges = 0 := by
    have h := S.maxRootMultEdges_le_totalMultEdges; rw [starMultigraph_totalMultEdges] at h; omega
  exact ⟨hmv, hms, hmm, hml, fun v hv ↦ ⟨hs_eq_zero v hv, rfl⟩⟩

/-- For $n \ge 2$, every rooted tree-like multigraph `P` with $v(P) = n$, $s(P) = s_0$,
$\mathrm{Max}_{\mathrm{v}}(P) = 1$, $\mathrm{Max}_{\mathrm{s}}(P) = 0$, and
$\mathrm{Max}_{\mathrm{l}}(P) = 0$ is isomorphic to `starMultigraph n s₀`. -/
theorem nonempty_iso_starMultigraph {V : Type*} (P : RootedTreeMultigraph V) [Fintype V]
    {n s₀ : ℕ} [NeZero n] (hn2 : 2 ≤ n) (hn : P.vertexCount = n) (hs : P.totalSelfLoops = s₀)
    (hmv : P.maxVertices = 1) (hms : P.maxSelfLoops = 0) (hml : P.maxRootMultEdges = 0) :
    Nonempty (P.Iso (starMultigraph n s₀)) := by
  obtain ⟨_, hrootP, hchildP⟩ :=
    P.totalMultEdges_eq_zero_and_selfLoops_root_of_maxVertices_eq_one hmv hms hml
  obtain ⟨hmvQ, _, _, _, hchildQ⟩ := starMultigraph_invariants s₀ hn2
  exact ⟨isoOfMaxVerticesEqOne P (starMultigraph n s₀) 0 0
    (hn.trans (starMultigraph_vertexCount n s₀).symm) hmv hmvQ
    (by rw [starMultigraph_selfLoops_root, hrootP, hs]) hchildP hchildQ⟩

end CanonicalRepresentatives

/-! ### 2. Section 3.4 Initial Conditions — Lemma 4 (`\label{lem_4}`, Items (i)–(vi)) -/

section Lemma4

/-- For $f = 0$, $\mathcal{P}(n, s, m, 0_{=}, g_{=}, h_{=}, k_{=})$ is the singleton
$\{[\text{singleVertexMultigraph } s]\}$ when $n = 1 \land m = 0 \land g = 0 \land h = 0 \land
k = 0$, and $\emptyset$ otherwise. -/
theorem subproblemEqEqEqEq_zero_maxVertices (n s m g h k : ℕ) :
    subproblemEqEqEqEq n s m 0 g h k =
      if n = 1 ∧ m = 0 ∧ g = 0 ∧ h = 0 ∧ k = 0 then {(singleVertexMultigraph s).toIsoClass}
      else ∅ := by
  ext c; rw [mem_subproblemEqEqEqEq_iff, mem_isoClassFinset_iff]
  split_ifs with hcond
  · rcases hcond with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [← mem_isoClassFinset_iff, isoClassFinset_one_zero, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩; subst h
    have hv1 : (singleVertexMultigraph s).toIsoClass.vertexCount = 1 := by simp
    exact ⟨IsoClass.maxVertices_eq_zero_of_vertexCount_eq_one hv1,
      IsoClass.maxSelfLoops_eq_zero_of_vertexCount_eq_one hv1,
      IsoClass.maxMultEdges_eq_zero_of_vertexCount_eq_one hv1,
      IsoClass.maxRootMultEdges_eq_zero_of_vertexCount_eq_one hv1⟩
  · simp only [Finset.notMem_empty, iff_false]; rintro ⟨⟨hn, hs, hm⟩, hmv, hms, hmm, hml⟩
    have hc1 : c.vertexCount = 1 := c.maxVertices_eq_zero_iff.mp hmv
    have hm0 : m = 0 := by
      have hmem : c ∈ isoClassFinset 1 s m := mem_isoClassFinset_iff.mpr ⟨hc1, hs, hm⟩
      by_contra hne; rw [isoClassFinset_one_of_pos s (by omega)] at hmem
      exact Finset.notMem_empty c hmem
    exact hcond ⟨hn.symm.trans hc1, hm0,
      hms.symm.trans (c.maxSelfLoops_eq_zero_of_vertexCount_eq_one hc1),
      hmm.symm.trans (c.maxMultEdges_eq_zero_of_vertexCount_eq_one hc1),
      hml.symm.trans (c.maxRootMultEdges_eq_zero_of_vertexCount_eq_one hc1)⟩

/-- Exact characterization of $p(n, s, m, 0_{=}, g_{=}, h_{=}, k_{=})$ across all parameters. -/
theorem countEqEqEqEq_zero_maxVertices (n s m g h k : ℕ) :
    countEqEqEqEq n s m 0 g h k = if n = 1 ∧ m = 0 ∧ g = 0 ∧ h = 0 ∧ k = 0 then 1 else 0 := by
  rw [countEqEqEqEq_def, subproblemEqEqEqEq_zero_maxVertices]; split_ifs <;> simp

/-- Base case $p(1, 0, 0, 0_{=}, 0_{=}, 0_{=}, 0_{=}) = 1$. -/
theorem lemma4_i_eq_one : countEqEqEqEq 1 0 0 0 0 0 0 = 1 := by
  rw [countEqEqEqEq_zero_maxVertices]; simp

/-- For $n = 1, m = 0$, $\mathcal{P}(1, s, 0, 0_{\le}, g_{\le}, h_{\le}, k_{\le})$ is the
singleton $\{[\text{singleVertexMultigraph } s]\}$. -/
theorem subproblemLeLeLeLe_one_zero (s g h k : ℕ) :
    subproblemLeLeLeLe 1 s 0 0 g h k = {(singleVertexMultigraph s).toIsoClass} := by
  ext c; rw [mem_subproblemLeLeLeLe_iff, isoClassFinset_one_zero, Finset.mem_singleton]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩; subst h
  have hv1 : (singleVertexMultigraph s).toIsoClass.vertexCount = 1 := by simp
  simp [IsoClass.maxVertices_eq_zero_of_vertexCount_eq_one hv1,
    IsoClass.maxSelfLoops_eq_zero_of_vertexCount_eq_one hv1,
    IsoClass.maxMultEdges_eq_zero_of_vertexCount_eq_one hv1,
    IsoClass.maxRootMultEdges_eq_zero_of_vertexCount_eq_one hv1]

/-- For any $s, g, h, k \ge 0$, $p(1, s, 0, 0_{\le}, g_{\le}, h_{\le}, k_{\le}) = 1$. -/
theorem countLeLeLeLe_one_zero (s g h k : ℕ) : countLeLeLeLe 1 s 0 0 g h k = 1 := by
  rw [countLeLeLeLe_def, subproblemLeLeLeLe_one_zero, Finset.card_singleton]
/-- For $n = 1$ and $m \ge 1$, $p(1, s, m, 0_{\le}, g_{\le}, h_{\le}, k_{\le}) = 0$. -/
theorem lemma4_i_eq_zero_of_multEdges_pos (s g h k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    countLeLeLeLe 1 s m 0 g h k = 0 := countLeLeLeLe_one_of_multEdges_pos hm
/-- For $n \ge 2$, $p(n, s, m, 0_{\le}, g_{\le}, h_{\le}, k_{\le}) = 0$. -/
theorem lemma4_i_eq_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) (s m g h k : ℕ) :
    countLeLeLeLe n s m 0 g h k = 0 := countLeLeLeLe_of_two_le_zero hn
/-- Counterexample showing $p(1, s, 0, 0_{\le}, g_{\le}, h_{\le}, k_{\le}) = 1$ even for
$s \ge 1$. -/
theorem counterexample_lemma4_i_selfLoops : countLeLeLeLe 1 1 0 0 0 0 0 = 1 :=
  countLeLeLeLe_one_zero 1 0 0 0

/-- Equality between $p(n, s, m, 0_{=}, g_{\le}, h_{\le}, k_{\le})$ and
$p(n, s, m, 0_{\le}, g_{\le}, h_{\le}, k_{\le})$. -/
theorem lemma4_ii_eq (n s m g h k : ℕ) :
    countEqLeLeLe n s m 0 g h k = countLeLeLeLe n s m 0 g h k :=
  (countLeLeLeLe_zero n s m g h k).symm
/-- When $n = 1, s = 0, m = 0$, both $p(1, 0, 0, 0_{=}, g_{\le}, h_{\le}, k_{\le})$ and
$p(1, 0, 0, 0_{\le}, g_{\le}, h_{\le}, k_{\le})$ equal $1$. -/
theorem lemma4_ii_one_zero_zero (g h k : ℕ) :
    countEqLeLeLe 1 0 0 0 g h k = 1 ∧ countLeLeLeLe 1 0 0 0 g h k = 1 := by
  rw [lemma4_ii_eq]; exact ⟨countLeLeLeLe_one_zero 0 g h k, countLeLeLeLe_one_zero 0 g h k⟩
/-- When $n \ge 2$, both $p(n, s, m, 0_{=}, g_{\le}, h_{\le}, k_{\le})$ and
$p(n, s, m, 0_{\le}, g_{\le}, h_{\le}, k_{\le})$ vanish. -/
theorem lemma4_ii_of_two_le {n : ℕ} (hn : 2 ≤ n) (s m g h k : ℕ) :
    countEqLeLeLe n s m 0 g h k = 0 ∧ countLeLeLeLe n s m 0 g h k = 0 := by
  rw [lemma4_ii_eq]
  exact ⟨lemma4_i_eq_zero_of_two_le hn s m g h k, lemma4_i_eq_zero_of_two_le hn s m g h k⟩

/-- For $h \ge 1$, $p(n, s, m, 1_{=}, g_{=}, h_{=}, k_{\le}) = 0$. -/
theorem lemma4_iii_of_h_pos {n s m g h k : ℕ} (hh : 1 ≤ h) :
    countEqEqEqLe n s m 1 g h k = 0 := by
  rw [countEqEqEqLe_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc; rw [mem_subproblemEqEqEqLe_iff] at hc; obtain ⟨_, P, rfl⟩ := c.exists_rep
  rw [IsoClass.maxVertices_toIsoClass, IsoClass.maxMultEdges_toIsoClass] at hc
  have hm0 := P.maxMultEdges_eq_zero_of_maxVertices_eq_one hc.2.1; omega

/-- Corollary for exact root-edge multiplicity: for $h \ge 1$,
$p(n, s, m, 1_{=}, g_{=}, h_{=}, k_{=}) = 0$. -/
theorem countEqEqEqEq_one_of_h_pos {n s m g h k : ℕ} (hh : 1 ≤ h) :
    countEqEqEqEq n s m 1 g h k = 0 := by
  rw [countEqEqEqEq_def, subproblemEqEqEqEq_eq_filter, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]; intro c hc
  have h0 := lemma4_iii_of_h_pos (n := n) (s := s) (m := m) (g := g) (k := k) hh
  rw [countEqEqEqLe_def, Finset.card_eq_zero] at h0; rw [h0] at hc
  exact (Finset.notMem_empty c hc).elim

/-- For $m \ge 1$, $p(n, s, m, 1_{=}, 0_{=}, 0_{=}, 0_{\le}) = 0$; this strictly generalizes the
$s \ge 1 \land m \ge 1$ vanishing clause to arbitrary $s : \mathbb{N}$. -/
theorem lemma4_iii_of_m_pos {n s m : ℕ} (hm : 1 ≤ m) : countEqEqEqLe n s m 1 0 0 0 = 0 := by
  rw [countEqEqEqLe_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc; rw [mem_subproblemEqEqEqLe_iff, mem_isoClassFinset_iff, Nat.le_zero] at hc
  obtain ⟨_, P, rfl⟩ := c.exists_rep
  simp only [IsoClass.totalMultEdges_toIsoClass, IsoClass.maxVertices_toIsoClass,
    IsoClass.maxSelfLoops_toIsoClass, IsoClass.maxRootMultEdges_toIsoClass] at hc
  have hm0 := (P.totalMultEdges_eq_zero_and_selfLoops_root_of_maxVertices_eq_one
    hc.2.1 hc.2.2.1 hc.2.2.2.2).1; omega

/-- For $n \ge 2$ and $m = 0$, $p(n, s, 0, 1_{=}, 0_{=}, 0_{=}, 0_{\le}) = 1$ for every
$s \ge 0$, realized uniquely by `starMultigraph n s`. -/
theorem lemma4_iii_proof_s_pos_m_zero_eq_one {n : ℕ} (hn : 2 ≤ n) (s : ℕ) :
    countEqEqEqLe n s 0 1 0 0 0 = 1 := by
  have : NeZero n := ⟨by omega⟩
  have hsub : subproblemEqEqEqLe n s 0 1 0 0 0 = {(starMultigraph n s).toIsoClass} := by
    ext c; rw [mem_subproblemEqEqEqLe_iff, mem_isoClassFinset_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hcv, hcs, _⟩, hmv, hms, _, hml⟩; obtain ⟨_, P, rfl⟩ := c.exists_rep
      simp only [IsoClass.vertexCount_toIsoClass, IsoClass.totalSelfLoops_toIsoClass,
        IsoClass.maxVertices_toIsoClass, IsoClass.maxSelfLoops_toIsoClass,
        IsoClass.maxRootMultEdges_toIsoClass, Nat.le_zero] at hcv hcs hmv hms hml
      exact (toIsoClass_eq_iff _ _).mpr (P.nonempty_iso_starMultigraph hn hcv hcs hmv hms hml)
    · rintro rfl; obtain ⟨hmv, hms, hmm, hml, _⟩ := starMultigraph_invariants s hn
      simp [hmv, hms, hmm, hml]
  rw [countEqEqEqLe_def, hsub, Finset.card_singleton]

/-- Counterexample refuting the disjunctive claim in the proof of the vanishing condition when
$s \ge 1$ and $m = 0$: at $(n, s, m, f, g, h, k) = (2, 1, 0, 1, 0, 0, 0)$, all standing bounds
hold and `countEqEqEqLe 2 1 0 1 0 0 0 = 1 ≠ 0`. -/
theorem counterexample_lemma4_iii_proof_s_pos_m_zero :
    countEqEqEqLe 2 1 0 1 0 0 0 = 1 ∧ countEqEqEqLe 2 1 0 1 0 0 0 ≠ 0 := by
  have h1 := lemma4_iii_proof_s_pos_m_zero_eq_one (n := 2) (by decide) 1
  exact ⟨h1, by omega⟩

/-- Exact 2-vertex family $\mathcal{P}(2, s, m, 1_{=}, g_{=}, h_{\le}, m_{\le})$ for $g \le s$. -/
theorem subproblemEqEqLeLe_two {s m g h : ℕ} (hgs : g ≤ s) :
    subproblemEqEqLeLe 2 s m 1 g h m = {(twoVertexMultigraph (s - g) g m).toIsoClass} := by
  ext c; rw [mem_subproblemEqEqLeLe_iff, mem_isoClassFinset_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hn, hs, hm⟩, _, hg, _, _⟩; obtain ⟨_, P, rfl⟩ := c.exists_rep
    simp only [IsoClass.vertexCount_toIsoClass, IsoClass.totalSelfLoops_toIsoClass,
      IsoClass.totalMultEdges_toIsoClass, IsoClass.maxSelfLoops_toIsoClass] at hn hs hm hg
    have hroot : P.selfLoops P.root = s - g := by
      have htot := (P.two_vertex_invariants hn).2.2.2.1; omega
    exact toIsoClass_eq_iff _ _ |>.mpr (P.nonempty_iso_twoVertexMultigraph hn hroot hg hm)
  · rintro rfl; simp [Nat.sub_add_cancel hgs]

/-- Exact 2-vertex family $\mathcal{P}(2, s, m, 1_{=}, g_{=}, 0_{=}, m_{\le})$ for $g \le s$. -/
theorem subproblemEqEqEqLe_two {s m g : ℕ} (hgs : g ≤ s) :
    subproblemEqEqEqLe 2 s m 1 g 0 m = {(twoVertexMultigraph (s - g) g m).toIsoClass} := by
  rw [← subproblemEqEqLeLe_zero, subproblemEqEqLeLe_two hgs]

/-- Exact 2-vertex family $\mathcal{P}(2, s, m, 1_{=}, g_{=}, 0_{=}, m_{=})$ for $g \le s$. -/
theorem subproblemEqEqEqEq_two {s m g : ℕ} (hgs : g ≤ s) :
    subproblemEqEqEqEq 2 s m 1 g 0 m = {(twoVertexMultigraph (s - g) g m).toIsoClass} := by
  rw [subproblemEqEqEqEq_eq_filter, subproblemEqEqEqLe_two hgs, Finset.filter_singleton]; simp

/-- Exact 2-vertex count identities for $n = 2, g \le s, k = m$. -/
theorem lemma4_iv_two_vertex {s m g h : ℕ} (hgs : g ≤ s) :
    countEqEqEqEq 2 s m 1 g 0 m = 1 ∧ countEqEqEqLe 2 s m 1 g 0 m = 1 ∧
      countEqEqLeLe 2 s m 1 g h m = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [countEqEqEqEq_def, subproblemEqEqEqEq_two hgs, Finset.card_singleton]
  · rw [countEqEqEqLe_def, subproblemEqEqEqLe_two hgs, Finset.card_singleton]
  · rw [countEqEqLeLe_def, subproblemEqEqLeLe_two hgs, Finset.card_singleton]

/-- Exact 2-vertex cumulative counts when $n = 2, g = 0, k = m$. -/
theorem lemma4_iv_two_vertex_g_zero (s m h : ℕ) :
    countEqLeLeLe 2 s m 1 0 h m = 1 ∧ countLeLeLeLe 2 s m 1 0 h m = 1 := by
  have h1 : countEqLeLeLe 2 s m 1 0 h m = 1 := by
    rw [countEqLeLeLe_zero, (lemma4_iv_two_vertex (Nat.zero_le s)).2.2]
  refine ⟨h1, ?_⟩; rw [countLeLeLeLe_pos (by decide : 1 ≤ 1),
    lemma4_i_eq_zero_of_two_le (by decide : 2 ≤ 2), zero_add, h1]

/-- Sharp cumulative formula $p(2, s, m, 1_{=}, g_{\le}, h_{\le}, m_{\le}) = \min(g, s) + 1$
for all $s, m, g, h \ge 0$. -/
theorem countEqLeLeLe_two_one_m (s m g h : ℕ) :
    countEqLeLeLe 2 s m 1 g h m = min g s + 1 := by
  induction g with
  | zero =>
    rw [countEqLeLeLe_zero, (lemma4_iv_two_vertex (Nat.zero_le s)).2.2, Nat.zero_min]
  | succ g ih =>
    rw [countEqLeLeLe_pos (Nat.succ_pos g), Nat.succ_sub_one, ih]
    by_cases hgs : g + 1 ≤ s
    · rw [(lemma4_iv_two_vertex hgs).2.2, min_eq_left (Nat.le_of_succ_le hgs), min_eq_left hgs]
    · have hempty : subproblemEqEqLeLe 2 s m 1 (g + 1) h m = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
        rw [mem_subproblemEqEqLeLe_iff, mem_isoClassFinset_iff] at hc
        have hle := hc.1.2.1 ▸ hc.2.2.1 ▸ c.maxSelfLoops_le_totalSelfLoops; omega
      have h0 : countEqEqLeLe 2 s m 1 (g + 1) h m = 0 := by
        rw [countEqEqLeLe_def, hempty, Finset.card_empty]
      rw [h0, add_zero, min_eq_right (by omega), min_eq_right (by omega)]

/-- Sharp cumulative formula $p(2, s, m, 1_{\le}, g_{\le}, h_{\le}, m_{\le}) = \min(g, s) + 1$
for all $s, m, g, h \ge 0$. -/
theorem countLeLeLeLe_two_one_m (s m g h : ℕ) :
    countLeLeLeLe 2 s m 1 g h m = min g s + 1 := by
  rw [countLeLeLeLe_pos (by decide : 1 ≤ 1),
    lemma4_i_eq_zero_of_two_le (by decide : 2 ≤ 2), zero_add, countEqLeLeLe_two_one_m]

/-- Counterexample refuting the $g_{\le}$ cumulative counts equal to $1$ in the 2-vertex
$k = m$ case when $g \ge 1$: at $(n, s, m, f, g, h, k) = (2, 1, 0, 1, 1, 0, 0)$, all standing
bounds hold, yet both cumulative counts equal $2 \ne 1$. -/
theorem counterexample_lemma4_iv_two_vertex_g_le :
    countEqLeLeLe 2 1 0 1 1 0 0 = 2 ∧ countLeLeLeLe 2 1 0 1 1 0 0 = 2 ∧
      countEqLeLeLe 2 1 0 1 1 0 0 ≠ 1 ∧ countLeLeLeLe 2 1 0 1 1 0 0 ≠ 1 := by
  have h1 := countEqLeLeLe_two_one_m 1 0 1 0
  have h2 := countLeLeLeLe_two_one_m 1 0 1 0
  simp only [min_self] at h1 h2; exact ⟨h1, h2, by omega, by omega⟩

/-- Exact star family $\mathcal{P}(n, s, 0, 1_{\le}, 0_{\le}, h_{\le}, 0_{\le})$ for
$n \ge 2$. -/
theorem subproblemLeLeLeLe_star {n : ℕ} (hn : 2 ≤ n) (s h : ℕ) :
    have : NeZero n := ⟨by omega⟩
    subproblemLeLeLeLe n s 0 1 0 h 0 = {(starMultigraph n s).toIsoClass} := by
  have : NeZero n := ⟨by omega⟩
  ext c; rw [mem_subproblemLeLeLeLe_iff, mem_isoClassFinset_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hcv, hcs, _⟩, hmv, hms, _, hml⟩; obtain ⟨_, P, rfl⟩ := c.exists_rep
    simp only [IsoClass.vertexCount_toIsoClass, IsoClass.totalSelfLoops_toIsoClass,
      IsoClass.maxVertices_toIsoClass, IsoClass.maxSelfLoops_toIsoClass,
      IsoClass.maxRootMultEdges_toIsoClass, Nat.le_zero] at hcv hcs hmv hms hml
    have hmv_pos : 1 ≤ P.maxVertices := P.maxVertices_pos_of_two_le_vertexCount (by omega)
    exact toIsoClass_eq_iff _ _ |>.mpr
      (P.nonempty_iso_starMultigraph hn hcv hcs (by omega) hms hml)
  · rintro rfl; obtain ⟨hmv, hms, hmm, hml, _⟩ := starMultigraph_invariants s hn
    simp [hmv, hms, hmm, hml]

/-- All five star-case counts equal $1$ when $n \ge 2, m = 0, g = 0, k = 0$. -/
theorem lemma4_iv_star {n : ℕ} (hn : 2 ≤ n) (s h : ℕ) :
    countEqEqEqEq n s 0 1 0 0 0 = 1 ∧ countEqEqEqLe n s 0 1 0 0 0 = 1 ∧
      countEqEqLeLe n s 0 1 0 h 0 = 1 ∧ countEqLeLeLe n s 0 1 0 h 0 = 1 ∧
      countLeLeLeLe n s 0 1 0 h 0 = 1 := by
  have : NeZero n := ⟨by omega⟩
  have h5 (h' : ℕ) : countLeLeLeLe n s 0 1 0 h' 0 = 1 := by
    rw [countLeLeLeLe_def, subproblemLeLeLeLe_star hn s h', Finset.card_singleton]
  have h4 (h' : ℕ) : countEqLeLeLe n s 0 1 0 h' 0 = 1 := by
    have hpos := countLeLeLeLe_pos (n := n) (s := s) (m := 0) (f := 1) (g := 0)
      (h := h') (k := 0) (by decide)
    rw [h5 h', lemma4_i_eq_zero_of_two_le hn, zero_add] at hpos; exact hpos.symm
  have h3 (h' : ℕ) : countEqEqLeLe n s 0 1 0 h' 0 = 1 := by rw [← countEqLeLeLe_zero, h4 h']
  have h2 : countEqEqEqLe n s 0 1 0 0 0 = 1 := by rw [← countEqEqLeLe_zero, h3 0]
  have h1 : countEqEqEqEq n s 0 1 0 0 0 = 1 := by rw [← countEqEqEqLe_zero, h2]
  exact ⟨h1, h2, h3 h, h4 h, h5 h⟩

/-- Counterexample showing that $p(n, s, m, 1_{=}, 0_{=}, 0_{=}, 0_{=}) = 0$ whenever $m \ge 1$,
so the $n \ge 3, g = 0, k = 0$ unit-count assertion requires $m = 0$. -/
theorem counterexample_lemma4_iv_m_pos {n s m : ℕ} (hm : 1 ≤ m) :
    countEqEqEqEq n s m 1 0 0 0 = 0 := by
  rw [← countEqEqEqLe_zero]; exact lemma4_iii_of_m_pos hm

/-- Concrete standing-hypothesis witness at $(3, 0, 1, 1, 0, 0, 0)$ refuting the $n \ge 3, g = 0,
k = 0$ unit-count claim when $m \ge 1$. -/
theorem counterexample_lemma4_iv_m_pos_witness :
    countEqEqEqEq 3 0 1 1 0 0 0 = 0 ∧ countEqEqEqEq 3 0 1 1 0 0 0 ≠ 1 := by
  have h := counterexample_lemma4_iv_m_pos (n := 3) (s := 0) (m := 1) (by decide)
  exact ⟨h, by omega⟩

/-- If $g > s$ or $h + k > m$, then $p(n, s, m, f_{=}, g_{=}, h_{=}, k_{=}) = 0$. -/
theorem lemma4_v {n s m f g h k : ℕ} (hbound : s < g ∨ m < h + k) :
    countEqEqEqEq n s m f g h k = 0 := by
  rw [countEqEqEqEq_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc; rw [mem_subproblemEqEqEqEq_iff, mem_isoClassFinset_iff] at hc
  have hgs : g ≤ s := by rw [← hc.2.2.1, ← hc.1.2.1]; exact c.maxSelfLoops_le_totalSelfLoops
  have hhkm : h + k ≤ m := by
    rw [← hc.2.2.2.1, ← hc.2.2.2.2, ← hc.1.2.2]
    exact c.maxMultEdges_add_maxRootMultEdges_le_totalMultEdges
  omega

/-- Conjunctive form: if $g > s$ and $h + k > m$, then
$p(n, s, m, f_{=}, g_{=}, h_{=}, k_{=}) = 0$. -/
theorem lemma4_v_and {n s m f g h k : ℕ} (hbound : s < g ∧ m < h + k) :
    countEqEqEqEq n s m f g h k = 0 := lemma4_v (Or.inl hbound.1)

/-- If $f \ge n$, then all four exact-$f$ counts vanish. -/
theorem lemma4_vi {n s m f g h k : ℕ} (hfn : n ≤ f) :
    countEqEqEqEq n s m f g h k = 0 ∧ countEqEqEqLe n s m f g h k = 0 ∧
      countEqEqLeLe n s m f g h k = 0 ∧ countEqLeLeLe n s m f g h k = 0 := by
  have hempty : subproblemEqLeLeLe n s m f g h k = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
    rw [mem_subproblemEqLeLeLe_iff, mem_isoClassFinset_iff] at hc
    have hpos : 1 ≤ n := hc.1.1 ▸ c.vertexCount_pos
    have hle : f ≤ n - 1 := by
      rw [← hc.2.1, ← hc.1.1]; exact c.maxVertices_le_vertexCount_sub_one
    omega
  have h3 : subproblemEqEqLeLe n s m f g h k = ∅ := by
    rw [subproblemEqEqLeLe_eq_filter, hempty, Finset.filter_empty]
  have h2 : subproblemEqEqEqLe n s m f g h k = ∅ := by
    rw [subproblemEqEqEqLe_eq_filter, h3, Finset.filter_empty]
  have h1 : subproblemEqEqEqEq n s m f g h k = ∅ := by
    rw [subproblemEqEqEqEq_eq_filter, h2, Finset.filter_empty]
  simp [countEqEqEqEq_def, countEqEqEqLe_def, countEqEqLeLe_def, countEqLeLeLe_def,
    h1, h2, h3, hempty]

end Lemma4

end RootedTreeMultigraph

end Papers.arxiv_2510_22302
