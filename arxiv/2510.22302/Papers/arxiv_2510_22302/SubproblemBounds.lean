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

public import Papers.arxiv_2510_22302.Subproblems

/-!
# Depth-1 Structural Lemmas, Section 3.2 Bounds, Equations (1)–(8), and Lemma 3

Formalizes Section 3.2 (properties (i)–(v), emptiness and non-emptiness claims, Equations
`(\ref{equ1})`–`(\ref{equ4p})`) and Section 3.3 Lemma 3 (`\label{lem_3}`, (i)–(viii)) of Azam
and Hayat (`arXiv:2510.22302v1`) in `namespace Papers.arxiv_2510_22302`: depth-1 lemmas,
truncation bounds, `(1, 0, 0)` non-emptiness, standing-hypothesis witness, refutation of the
non-emptiness claims at `(3, 0, 1, 1, 0, 0, 0)`, partition/counting identities (with repaired
`h_=`, `1 ≤ k`), and the counterexample to literal `h_≤` at `(4, 0, 2, 2, 0, 1, 1)`.
-/

public section

namespace Papers.arxiv_2510_22302

open SimpleGraph

namespace RootedTreeMultigraph

/-! ### 1. Depth-1 (`maxVertices = 1`) Structural Lemmas -/

section DepthOneStructure

variable {V : Type*}

/-- In any rooted tree-like multigraph whose maximum descendant vertex count is `1`, every
root neighbor has descendant vertex count `1` and `0` descendant multiple edges. -/
theorem descendantVertexCount_eq_one_and_descendantMultEdges_eq_zero_of_maxVertices_eq_one
    (P : RootedTreeMultigraph V) [Fintype V] (h : P.maxVertices = 1) {v : V}
    (hv : v ∈ P.rootNeighbors) :
    P.descendantVertexCount v = 1 ∧ P.descendantMultEdges v = 0 := by
  classical
  have hv1 : P.descendantVertexCount v = 1 := by
    have := P.descendantVertexCount_pos v
    have := (P.le_maxVertices_of_adj (P.mem_rootNeighbors_iff.mp hv)).trans_eq h; omega
  refine ⟨hv1, ?_⟩
  rw [← P.descendantSubgraph_totalMultEdges v]
  exact (P.descendantSubgraph v).totalMultEdges_eq_zero_of_vertexCount_eq_one
    (by rw [P.descendantSubgraph_vertexCount, hv1])

/-- In any rooted tree-like multigraph with `maxVertices = 1`, the number of root neighbors equals
`P.vertexCount - 1`. -/
theorem card_rootNeighbors_of_maxVertices_eq_one (P : RootedTreeMultigraph V) [Fintype V]
    (h : P.maxVertices = 1) : P.rootNeighbors.card = P.vertexCount - 1 := by
  have hsum : ∑ v ∈ P.rootNeighbors, P.descendantVertexCount v = P.rootNeighbors.card := by
    rw [← Nat.mul_one P.rootNeighbors.card, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact (P.descendantVertexCount_eq_one_and_descendantMultEdges_eq_zero_of_maxVertices_eq_one
      h hv).1
  have hv := P.vertexCount_eq_one_add_sum_rootNeighbors; omega

/-- Any rooted tree-like multigraph with `maxVertices = 1` satisfies `maxMultEdges = 0`. -/
theorem maxMultEdges_eq_zero_of_maxVertices_eq_one (P : RootedTreeMultigraph V) [Fintype V]
    (h : P.maxVertices = 1) : P.maxMultEdges = 0 := by
  classical
  rw [P.maxMultEdges_def, ← Nat.le_zero]; refine Finset.sup_le fun v hv ↦ ?_
  rw [(P.descendantVertexCount_eq_one_and_descendantMultEdges_eq_zero_of_maxVertices_eq_one h
    (Finset.mem_filter.mp hv).1).2]

/-- Any rooted tree-like multigraph with `maxVertices = 1`, `maxSelfLoops = 0`, and
`maxRootMultEdges = 0` has no multiple edges, concentrates all self-loops at the root, and has
zero descendant self-loops and root-edge multiplicities on every child. -/
theorem totalMultEdges_eq_zero_and_selfLoops_root_of_maxVertices_eq_one
    (P : RootedTreeMultigraph V) [Fintype V] (hmv : P.maxVertices = 1)
    (hms : P.maxSelfLoops = 0) (hml : P.maxRootMultEdges = 0) :
    P.totalMultEdges = 0 ∧ P.selfLoops P.root = P.totalSelfLoops ∧
      ∀ v ∈ P.rootNeighbors, P.descendantSelfLoops v = 0 ∧ P.rootEdgeMult v = 0 := by
  have hmm := P.maxMultEdges_eq_zero_of_maxVertices_eq_one hmv
  have hchild : ∀ v ∈ P.rootNeighbors,
      P.descendantMultEdges v = 0 ∧ P.descendantSelfLoops v = 0 ∧ P.rootEdgeMult v = 0 := by
    intro v hv; have hadj := P.mem_rootNeighbors_iff.mp hv
    obtain ⟨hv1, hvm0⟩ :=
      P.descendantVertexCount_eq_one_and_descendantMultEdges_eq_zero_of_maxVertices_eq_one hmv hv
    have hvs0 : P.descendantSelfLoops v = 0 := by
      have := P.le_maxSelfLoops_of_adj hadj (hv1.trans hmv.symm); omega
    have hvr0 : P.rootEdgeMult v = 0 := by
      have := P.le_maxRootMultEdges_of_adj hadj (hv1.trans hmv.symm)
        (hvs0.trans hms.symm) (hvm0.trans hmm.symm); omega
    exact ⟨hvm0, hvs0, hvr0⟩
  refine ⟨?_, ?_, fun v hv ↦ (hchild v hv).2⟩
  · rw [P.totalMultEdges_eq_sum_rootNeighbors, Finset.sum_eq_zero_iff]
    intro v hv; obtain ⟨h1, _, h3⟩ := hchild v hv; omega
  · have := P.totalSelfLoops_eq_root_add_sum_rootNeighbors
    rw [Finset.sum_eq_zero fun v hv ↦ (hchild v hv).2.1, add_zero] at this; exact this.symm

end DepthOneStructure

/-! ### 2. Truncation Properties (i)–(v) -/

/-- When `n ≤ f`, the upper bound `maxVertices ≤ f` is redundant and reduces to `n - 1`. -/
theorem subproblemLeLeLeLe_eq_of_vertexCount_le {n s m f g h k : ℕ} (hfn : n ≤ f) :
    subproblemLeLeLeLe n s m f g h k = subproblemLeLeLeLe n s m (n - 1) g h k := by
  ext c; simp only [mem_subproblemLeLeLeLe_iff, mem_isoClassFinset_iff]
  refine and_congr_right fun ⟨hn, _, _⟩ ↦ ?_
  have := hn ▸ c.maxVertices_le_vertexCount_sub_one; omega
/-- Counting form of `subproblemLeLeLeLe_eq_of_vertexCount_le`. -/
theorem countLeLeLeLe_eq_of_vertexCount_le {n s m f g h k : ℕ} (hfn : n ≤ f) :
    countLeLeLeLe n s m f g h k = countLeLeLeLe n s m (n - 1) g h k := by
  rw [countLeLeLeLe_def, countLeLeLeLe_def, subproblemLeLeLeLe_eq_of_vertexCount_le hfn]

/-- When `s ≤ g`, the upper bound `maxSelfLoops ≤ g` is redundant and reduces to `s`. -/
theorem subproblemLeLeLeLe_eq_of_totalSelfLoops_le {n s m f g h k : ℕ} (hsg : s ≤ g) :
    subproblemLeLeLeLe n s m f g h k = subproblemLeLeLeLe n s m f s h k := by
  ext c; simp only [mem_subproblemLeLeLeLe_iff, mem_isoClassFinset_iff]
  refine and_congr_right fun ⟨_, hs, _⟩ ↦ ?_
  have := hs ▸ c.maxSelfLoops_le_totalSelfLoops; omega
/-- Counting form of `subproblemLeLeLeLe_eq_of_totalSelfLoops_le`. -/
theorem countLeLeLeLe_eq_of_totalSelfLoops_le {n s m f g h k : ℕ} (hsg : s ≤ g) :
    countLeLeLeLe n s m f g h k = countLeLeLeLe n s m f s h k := by
  rw [countLeLeLeLe_def, countLeLeLeLe_def, subproblemLeLeLeLe_eq_of_totalSelfLoops_le hsg]

/-- When `m ≤ h`, the upper bound `maxMultEdges ≤ h` is redundant and reduces to `m`. -/
theorem subproblemLeLeLeLe_eq_of_totalMultEdges_le {n s m f g h k : ℕ} (hmh : m ≤ h) :
    subproblemLeLeLeLe n s m f g h k = subproblemLeLeLeLe n s m f g m k := by
  ext c; simp only [mem_subproblemLeLeLeLe_iff, mem_isoClassFinset_iff]
  refine and_congr_right fun ⟨_, _, hm⟩ ↦ ?_
  have := hm ▸ c.maxMultEdges_le_totalMultEdges; omega
/-- Counting form of `subproblemLeLeLeLe_eq_of_totalMultEdges_le`. -/
theorem countLeLeLeLe_eq_of_totalMultEdges_le {n s m f g h k : ℕ} (hmh : m ≤ h) :
    countLeLeLeLe n s m f g h k = countLeLeLeLe n s m f g m k := by
  rw [countLeLeLeLe_def, countLeLeLeLe_def, subproblemLeLeLeLe_eq_of_totalMultEdges_le hmh]

/-- When `m ≤ k`, the upper bound `maxRootMultEdges ≤ k` is redundant and reduces to `m`. -/
theorem subproblemLeLeLeLe_eq_of_rootMultEdges_le {n s m f g h k : ℕ} (hmk : m ≤ k) :
    subproblemLeLeLeLe n s m f g h k = subproblemLeLeLeLe n s m f g h m := by
  ext c; simp only [mem_subproblemLeLeLeLe_iff, mem_isoClassFinset_iff]
  refine and_congr_right fun ⟨_, _, hm⟩ ↦ ?_
  have := hm ▸ c.maxRootMultEdges_le_totalMultEdges; omega
/-- Counting form of `subproblemLeLeLeLe_eq_of_rootMultEdges_le`. -/
theorem countLeLeLeLe_eq_of_rootMultEdges_le {n s m f g h k : ℕ} (hmk : m ≤ k) :
    countLeLeLeLe n s m f g h k = countLeLeLeLe n s m f g h m := by
  rw [countLeLeLeLe_def, countLeLeLeLe_def, subproblemLeLeLeLe_eq_of_rootMultEdges_le hmk]

/-- The full enumeration space coincides with the subproblem family with maximal bounds
`(n - 1, s, m, m)`. -/
theorem isoClassFinset_eq_subproblemLeLeLeLe (n s m : ℕ) :
    isoClassFinset n s m = subproblemLeLeLeLe n s m (n - 1) s m m := by
  ext c; simp only [mem_subproblemLeLeLeLe_iff, mem_isoClassFinset_iff]
  refine ⟨fun ⟨hn, hs, hm⟩ ↦ ⟨⟨hn, hs, hm⟩, hn ▸ c.maxVertices_le_vertexCount_sub_one,
    hs ▸ c.maxSelfLoops_le_totalSelfLoops, hm ▸ c.maxMultEdges_le_totalMultEdges,
    hm ▸ c.maxRootMultEdges_le_totalMultEdges⟩, fun h ↦ h.1⟩
/-- Counting form of `isoClassFinset_eq_subproblemLeLeLeLe`. -/
theorem count_eq_countLeLeLeLe (n s m : ℕ) :
    count n s m = countLeLeLeLe n s m (n - 1) s m m := by
  rw [count_def, countLeLeLeLe_def, isoClassFinset_eq_subproblemLeLeLeLe]

/-! ### 3. Emptiness, Non-Emptiness, Non-Vacuity Witness, and Refutations -/

/-- For `n = 1` and `1 ≤ m`, `subproblemLeLeLeLe` is empty. -/
theorem subproblemLeLeLeLe_one_of_multEdges_pos {s m f g h k : ℕ} (hm : 1 ≤ m) :
    subproblemLeLeLeLe 1 s m f g h k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
  rw [mem_subproblemLeLeLeLe_iff, isoClassFinset_one_of_pos s hm] at hc
  exact Finset.notMem_empty c hc.1
/-- For `n = 1` and `1 ≤ m`, `subproblemEqLeLeLe` is empty. -/
theorem subproblemEqLeLeLe_one_of_multEdges_pos {s m f g h k : ℕ} (hm : 1 ≤ m) :
    subproblemEqLeLeLe 1 s m f g h k = ∅ := by
  simp [subproblemEqLeLeLe_eq_filter, subproblemLeLeLeLe_one_of_multEdges_pos hm]
/-- For `n = 1` and `1 ≤ m`, `subproblemEqEqLeLe` is empty. -/
theorem subproblemEqEqLeLe_one_of_multEdges_pos {s m f g h k : ℕ} (hm : 1 ≤ m) :
    subproblemEqEqLeLe 1 s m f g h k = ∅ := by
  simp [subproblemEqEqLeLe_eq_filter, subproblemEqLeLeLe_one_of_multEdges_pos hm]
/-- For `n = 1` and `1 ≤ m`, `subproblemEqEqEqLe` is empty. -/
theorem subproblemEqEqEqLe_one_of_multEdges_pos {s m f g h k : ℕ} (hm : 1 ≤ m) :
    subproblemEqEqEqLe 1 s m f g h k = ∅ := by
  simp [subproblemEqEqEqLe_eq_filter, subproblemEqEqLeLe_one_of_multEdges_pos hm]
/-- For `n = 1` and `1 ≤ m`, `subproblemEqEqEqEq` is empty. -/
theorem subproblemEqEqEqEq_one_of_multEdges_pos {s m f g h k : ℕ} (hm : 1 ≤ m) :
    subproblemEqEqEqEq 1 s m f g h k = ∅ := by
  simp [subproblemEqEqEqEq_eq_filter, subproblemEqEqEqLe_one_of_multEdges_pos hm]

/-- For `n = 1` and `1 ≤ m`, `countLeLeLeLe` vanishes. -/
theorem countLeLeLeLe_one_of_multEdges_pos {s m f g h k : ℕ} (hm : 1 ≤ m) :
    countLeLeLeLe 1 s m f g h k = 0 := by
  simp [countLeLeLeLe_def, subproblemLeLeLeLe_one_of_multEdges_pos hm]
/-- For `n = 1` and `1 ≤ m`, `countEqLeLeLe` vanishes. -/
theorem countEqLeLeLe_one_of_multEdges_pos {s m f g h k : ℕ} (hm : 1 ≤ m) :
    countEqLeLeLe 1 s m f g h k = 0 := by
  simp [countEqLeLeLe_def, subproblemEqLeLeLe_one_of_multEdges_pos hm]
/-- For `n = 1` and `1 ≤ m`, `countEqEqLeLe` vanishes. -/
theorem countEqEqLeLe_one_of_multEdges_pos {s m f g h k : ℕ} (hm : 1 ≤ m) :
    countEqEqLeLe 1 s m f g h k = 0 := by
  simp [countEqEqLeLe_def, subproblemEqEqLeLe_one_of_multEdges_pos hm]
/-- For `n = 1` and `1 ≤ m`, `countEqEqEqLe` vanishes. -/
theorem countEqEqEqLe_one_of_multEdges_pos {s m f g h k : ℕ} (hm : 1 ≤ m) :
    countEqEqEqLe 1 s m f g h k = 0 := by
  simp [countEqEqEqLe_def, subproblemEqEqEqLe_one_of_multEdges_pos hm]
/-- For `n = 1` and `1 ≤ m`, `countEqEqEqEq` vanishes. -/
theorem countEqEqEqEq_one_of_multEdges_pos {s m f g h k : ℕ} (hm : 1 ≤ m) :
    countEqEqEqEq 1 s m f g h k = 0 := by
  simp [countEqEqEqEq_def, subproblemEqEqEqEq_one_of_multEdges_pos hm]

/-- For `2 ≤ n` and `f = 0`, `subproblemLeLeLeLe` is empty. -/
theorem subproblemLeLeLeLe_of_two_le_zero {n s m g h k : ℕ} (hn : 2 ≤ n) :
    subproblemLeLeLeLe n s m 0 g h k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
  rw [mem_subproblemLeLeLeLe_iff, mem_isoClassFinset_iff, Nat.le_zero,
    IsoClass.maxVertices_eq_zero_iff] at hc; omega
/-- For `2 ≤ n` and `f = 0`, `subproblemEqLeLeLe` is empty. -/
theorem subproblemEqLeLeLe_of_two_le_zero {n s m g h k : ℕ} (hn : 2 ≤ n) :
    subproblemEqLeLeLe n s m 0 g h k = ∅ := by
  simp [subproblemEqLeLeLe_eq_filter, subproblemLeLeLeLe_of_two_le_zero hn]
/-- For `2 ≤ n` and `f = 0`, `subproblemEqEqLeLe` is empty. -/
theorem subproblemEqEqLeLe_of_two_le_zero {n s m g h k : ℕ} (hn : 2 ≤ n) :
    subproblemEqEqLeLe n s m 0 g h k = ∅ := by
  simp [subproblemEqEqLeLe_eq_filter, subproblemEqLeLeLe_of_two_le_zero hn]
/-- For `2 ≤ n` and `f = 0`, `subproblemEqEqEqLe` is empty. -/
theorem subproblemEqEqEqLe_of_two_le_zero {n s m g h k : ℕ} (hn : 2 ≤ n) :
    subproblemEqEqEqLe n s m 0 g h k = ∅ := by
  simp [subproblemEqEqEqLe_eq_filter, subproblemEqEqLeLe_of_two_le_zero hn]
/-- For `2 ≤ n` and `f = 0`, `subproblemEqEqEqEq` is empty. -/
theorem subproblemEqEqEqEq_of_two_le_zero {n s m g h k : ℕ} (hn : 2 ≤ n) :
    subproblemEqEqEqEq n s m 0 g h k = ∅ := by
  simp [subproblemEqEqEqEq_eq_filter, subproblemEqEqEqLe_of_two_le_zero hn]

/-- For `2 ≤ n` and `f = 0`, `countLeLeLeLe` vanishes. -/
theorem countLeLeLeLe_of_two_le_zero {n s m g h k : ℕ} (hn : 2 ≤ n) :
    countLeLeLeLe n s m 0 g h k = 0 := by
  simp [countLeLeLeLe_def, subproblemLeLeLeLe_of_two_le_zero hn]
/-- For `2 ≤ n` and `f = 0`, `countEqLeLeLe` vanishes. -/
theorem countEqLeLeLe_of_two_le_zero {n s m g h k : ℕ} (hn : 2 ≤ n) :
    countEqLeLeLe n s m 0 g h k = 0 := by
  simp [countEqLeLeLe_def, subproblemEqLeLeLe_of_two_le_zero hn]
/-- For `2 ≤ n` and `f = 0`, `countEqEqLeLe` vanishes. -/
theorem countEqEqLeLe_of_two_le_zero {n s m g h k : ℕ} (hn : 2 ≤ n) :
    countEqEqLeLe n s m 0 g h k = 0 := by
  simp [countEqEqLeLe_def, subproblemEqEqLeLe_of_two_le_zero hn]
/-- For `2 ≤ n` and `f = 0`, `countEqEqEqLe` vanishes. -/
theorem countEqEqEqLe_of_two_le_zero {n s m g h k : ℕ} (hn : 2 ≤ n) :
    countEqEqEqLe n s m 0 g h k = 0 := by
  simp [countEqEqEqLe_def, subproblemEqEqEqLe_of_two_le_zero hn]
/-- For `2 ≤ n` and `f = 0`, `countEqEqEqEq` vanishes. -/
theorem countEqEqEqEq_of_two_le_zero {n s m g h k : ℕ} (hn : 2 ≤ n) :
    countEqEqEqEq n s m 0 g h k = 0 := by
  simp [countEqEqEqEq_def, subproblemEqEqEqEq_of_two_le_zero hn]

private lemma singleVertexZero_mem_subproblemEqEqEqEq :
    (singleVertexMultigraph 0).toIsoClass ∈ subproblemEqEqEqEq 1 0 0 0 0 0 0 := by
  have hv1 : (singleVertexMultigraph 0).toIsoClass.vertexCount = 1 := by
    rw [IsoClass.vertexCount_toIsoClass, singleVertexMultigraph_vertexCount]
  rw [mem_subproblemEqEqEqEq_iff, mem_isoClassFinset_iff]
  exact ⟨⟨hv1, by simp, by simp⟩,
    IsoClass.maxVertices_eq_zero_of_vertexCount_eq_one hv1,
    IsoClass.maxSelfLoops_eq_zero_of_vertexCount_eq_one hv1,
    IsoClass.maxMultEdges_eq_zero_of_vertexCount_eq_one hv1,
    IsoClass.maxRootMultEdges_eq_zero_of_vertexCount_eq_one hv1⟩

/-- For `(n, s, m) = (1, 0, 0)`, `subproblemLeLeLeLe` is nonempty. -/
theorem subproblemLeLeLeLe_one_zero_zero_nonempty (f g h k : ℕ) :
    (subproblemLeLeLeLe 1 0 0 f g h k).Nonempty := by
  have hm := mem_subproblemEqEqEqEq_iff.mp singleVertexZero_mem_subproblemEqEqEqEq
  exact ⟨_, mem_subproblemLeLeLeLe_iff.mpr ⟨hm.1, by omega, by omega, by omega, by omega⟩⟩
/-- For `(n, s, m, f) = (1, 0, 0, 0)`, `subproblemEqLeLeLe` is nonempty. -/
theorem subproblemEqLeLeLe_one_zero_zero_nonempty (g h k : ℕ) :
    (subproblemEqLeLeLe 1 0 0 0 g h k).Nonempty := by
  have hm := mem_subproblemEqEqEqEq_iff.mp singleVertexZero_mem_subproblemEqEqEqEq
  exact ⟨_, mem_subproblemEqLeLeLe_iff.mpr ⟨hm.1, hm.2.1, by omega, by omega, by omega⟩⟩
/-- For `(n, s, m, f, g) = (1, 0, 0, 0, 0)`, `subproblemEqEqLeLe` is nonempty. -/
theorem subproblemEqEqLeLe_one_zero_zero_nonempty (h k : ℕ) :
    (subproblemEqEqLeLe 1 0 0 0 0 h k).Nonempty := by
  have hm := mem_subproblemEqEqEqEq_iff.mp singleVertexZero_mem_subproblemEqEqEqEq
  exact ⟨_, mem_subproblemEqEqLeLe_iff.mpr ⟨hm.1, hm.2.1, hm.2.2.1, by omega, by omega⟩⟩
/-- For `(n, s, m, f, g, h) = (1, 0, 0, 0, 0, 0)`, `subproblemEqEqEqLe` is nonempty. -/
theorem subproblemEqEqEqLe_one_zero_zero_nonempty (k : ℕ) :
    (subproblemEqEqEqLe 1 0 0 0 0 0 k).Nonempty := by
  have hm := mem_subproblemEqEqEqEq_iff.mp singleVertexZero_mem_subproblemEqEqEqEq
  exact ⟨_, mem_subproblemEqEqEqLe_iff.mpr ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, by omega⟩⟩
/-- For `(n, s, m, f, g, h, k) = (1, 0, 0, 0, 0, 0, 0)`, `subproblemEqEqEqEq` is nonempty. -/
theorem subproblemEqEqEqEq_one_zero_zero_nonempty :
    (subproblemEqEqEqEq 1 0 0 0 0 0 0).Nonempty :=
  ⟨(singleVertexMultigraph 0).toIsoClass, singleVertexZero_mem_subproblemEqEqEqEq⟩

/-- The canonical 3-vertex star rooted tree-like multigraph on `Fin 3` with zero self-loops and
zero multiple edges, witnessing joint satisfiability of all standing parameter bounds at
`(3, 0, 0, 1, 0, 0, 0)`. -/
def standingWitnessFin3 : RootedTreeMultigraph (Fin 3) where
  graph := starGraph (0 : Fin 3)
  isTree := isTree_starGraph (0 : Fin 3)
  root := 0
  selfLoops _ := 0
  edgeMult _ := 0
  edgeMult_eq_zero_of_not_adj _ _ _ := rfl

/-- Non-vacuity witness for the standing parameter inequalities on `Fin 3` at
`(3, 0, 0, 1, 0, 0, 0)`. -/
theorem standing_hypotheses_nonempty_witness :
    standingWitnessFin3.toIsoClass ∈ subproblemEqEqEqEq 3 0 0 1 0 0 0 ∧
      3 - 1 ≥ 1 ∧ 1 ≥ 1 ∧ 0 ≥ 0 ∧ 0 ≥ 0 + 0 := by
  classical
  set P := standingWitnessFin3
  have hv : P.vertexCount = 3 := by rw [vertexCount_def, Fintype.card_fin]
  have hs : P.totalSelfLoops = 0 := by
    rw [totalSelfLoops_def]; exact Finset.sum_eq_zero fun _ _ ↦ rfl
  have hm : P.totalMultEdges = 0 := by
    rw [totalMultEdges_def]; exact Finset.sum_eq_zero fun _ _ ↦ rfl
  have hnb : P.rootNeighbors = {1, 2} := by
    ext v; rw [mem_rootNeighbors_iff]
    change (starGraph (0 : Fin 3)).Adj 0 v ↔ v ∈ ({1, 2} : Finset (Fin 3))
    fin_cases v <;> simp [starGraph_adj]
  have hpart := P.vertexCount_eq_one_add_sum_rootNeighbors
  rw [hv, hnb, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at hpart
  have h1 := P.descendantVertexCount_pos 1; have h2 := P.descendantVertexCount_pos 2
  have hmv : P.maxVertices = 1 := by
    have hpos := P.maxVertices_pos_of_two_le_vertexCount (by omega)
    have hle : P.maxVertices ≤ 1 := by
      rw [P.maxVertices_def, hnb]; refine Finset.sup_le fun v hv_mem ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
      rcases hv_mem with rfl | rfl <;> omega
    omega
  have hms : P.maxSelfLoops = 0 := by have := P.maxSelfLoops_le_totalSelfLoops; omega
  have hmm := P.maxMultEdges_eq_zero_of_maxVertices_eq_one hmv
  have hml : P.maxRootMultEdges = 0 := by have := P.maxRootMultEdges_le_totalMultEdges; omega
  refine ⟨?_, by decide⟩
  simp [mem_subproblemEqEqEqEq_iff, mem_isoClassFinset_iff, hv, hs, hm, hmv, hms, hmm, hml]

/-- Refutation of all five claimed non-emptiness assertions for `1 ≤ f ≤ n - 1`: at
`(n, s, m, f, g, h, k) = (3, 0, 1, 1, 0, 0, 0)`, every standing hypothesis holds yet all five
subproblem families are empty and their counts vanish. -/
theorem counterexample_subproblem_nonempty_claims :
    (3 - 1 ≥ 1 ∧ 1 ≥ 1 ∧ 0 ≥ 0 ∧ 1 ≥ 0 + 0) ∧
      subproblemLeLeLeLe 3 0 1 1 0 0 0 = ∅ ∧ subproblemEqLeLeLe 3 0 1 1 0 0 0 = ∅ ∧
      subproblemEqEqLeLe 3 0 1 1 0 0 0 = ∅ ∧ subproblemEqEqEqLe 3 0 1 1 0 0 0 = ∅ ∧
      subproblemEqEqEqEq 3 0 1 1 0 0 0 = ∅ ∧ countLeLeLeLe 3 0 1 1 0 0 0 = 0 ∧
      countEqLeLeLe 3 0 1 1 0 0 0 = 0 ∧ countEqEqLeLe 3 0 1 1 0 0 0 = 0 ∧
      countEqEqEqLe 3 0 1 1 0 0 0 = 0 ∧ countEqEqEqEq 3 0 1 1 0 0 0 = 0 := by
  have he1 : subproblemLeLeLeLe 3 0 1 1 0 0 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
    rw [mem_subproblemLeLeLeLe_iff, mem_isoClassFinset_iff] at hc
    obtain ⟨⟨hn, _, hm⟩, hmv_le, hms_le, _, hml_le⟩ := hc
    obtain ⟨_, P, rfl⟩ := c.exists_rep
    simp only [IsoClass.vertexCount_toIsoClass, IsoClass.totalMultEdges_toIsoClass,
      IsoClass.maxVertices_toIsoClass, IsoClass.maxSelfLoops_toIsoClass,
      IsoClass.maxRootMultEdges_toIsoClass] at hn hm hmv_le hms_le hml_le
    have := P.maxVertices_pos_of_two_le_vertexCount (by omega)
    have := (P.totalMultEdges_eq_zero_and_selfLoops_root_of_maxVertices_eq_one
      (by omega) (by omega) (by omega)).1; omega
  refine ⟨by decide, he1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [subproblemEqLeLeLe_eq_filter, subproblemEqEqLeLe_eq_filter,
      subproblemEqEqEqLe_eq_filter, subproblemEqEqEqEq_eq_filter, countLeLeLeLe_def,
      countEqLeLeLe_def, countEqEqLeLe_def, countEqEqEqLe_def, countEqEqEqEq_def, he1]

/-! ### 4. Set-Partition Relations and Disjointness -/

private lemma le_iff_le_sub_one_or_eq {a b : ℕ} (hb : 1 ≤ b) :
    a ≤ b ↔ a ≤ b - 1 ∨ a = b := by omega

/-- Base partition relation at `f = 0` for `subproblemLeLeLeLe`. -/
theorem subproblemLeLeLeLe_zero (n s m g h k : ℕ) :
    subproblemLeLeLeLe n s m 0 g h k = subproblemEqLeLeLe n s m 0 g h k := by
  ext c; simp only [mem_subproblemLeLeLeLe_iff, mem_subproblemEqLeLeLe_iff, Nat.le_zero]
/-- Inductive partition relation for `subproblemLeLeLeLe` when `1 ≤ f`. -/
theorem subproblemLeLeLeLe_pos {n s m f g h k : ℕ} (hf : 1 ≤ f) :
    ∀ [DecidableEq IsoClass],
      subproblemLeLeLeLe n s m f g h k =
        subproblemLeLeLeLe n s m (f - 1) g h k ∪ subproblemEqLeLeLe n s m f g h k := by
  intro _; ext c; simp only [Finset.mem_union, mem_subproblemLeLeLeLe_iff,
    mem_subproblemEqLeLeLe_iff, le_iff_le_sub_one_or_eq hf]; tauto
/-- Pairwise disjointness in `subproblemLeLeLeLe_pos` when `1 ≤ f`. -/
theorem disjoint_subproblemLeLeLeLe_subproblemEqLeLeLe {n s m f g h k : ℕ} (hf : 1 ≤ f) :
    Disjoint (subproblemLeLeLeLe n s m (f - 1) g h k) (subproblemEqLeLeLe n s m f g h k) := by
  rw [Finset.disjoint_left]; intro c h1 h2
  rw [mem_subproblemLeLeLeLe_iff] at h1; rw [mem_subproblemEqLeLeLe_iff] at h2; omega

/-- Base partition relation at `g = 0` for `subproblemEqLeLeLe`. -/
theorem subproblemEqLeLeLe_zero (n s m f h k : ℕ) :
    subproblemEqLeLeLe n s m f 0 h k = subproblemEqEqLeLe n s m f 0 h k := by
  ext c; simp only [mem_subproblemEqLeLeLe_iff, mem_subproblemEqEqLeLe_iff, Nat.le_zero]
/-- Inductive partition relation for `subproblemEqLeLeLe` when `1 ≤ g`. -/
theorem subproblemEqLeLeLe_pos {n s m f g h k : ℕ} (hg : 1 ≤ g) :
    ∀ [DecidableEq IsoClass],
      subproblemEqLeLeLe n s m f g h k =
        subproblemEqLeLeLe n s m f (g - 1) h k ∪ subproblemEqEqLeLe n s m f g h k := by
  intro _; ext c; simp only [Finset.mem_union, mem_subproblemEqLeLeLe_iff,
    mem_subproblemEqEqLeLe_iff, le_iff_le_sub_one_or_eq hg]; tauto
/-- Pairwise disjointness in `subproblemEqLeLeLe_pos` when `1 ≤ g`. -/
theorem disjoint_subproblemEqLeLeLe_subproblemEqEqLeLe {n s m f g h k : ℕ} (hg : 1 ≤ g) :
    Disjoint (subproblemEqLeLeLe n s m f (g - 1) h k) (subproblemEqEqLeLe n s m f g h k) := by
  rw [Finset.disjoint_left]; intro c h1 h2
  rw [mem_subproblemEqLeLeLe_iff] at h1; rw [mem_subproblemEqEqLeLe_iff] at h2; omega

/-- Base partition relation at `h = 0` for `subproblemEqEqLeLe`. -/
theorem subproblemEqEqLeLe_zero (n s m f g k : ℕ) :
    subproblemEqEqLeLe n s m f g 0 k = subproblemEqEqEqLe n s m f g 0 k := by
  ext c; simp only [mem_subproblemEqEqLeLe_iff, mem_subproblemEqEqEqLe_iff, Nat.le_zero]
/-- Inductive partition relation for `subproblemEqEqLeLe` when `1 ≤ h`. -/
theorem subproblemEqEqLeLe_pos {n s m f g h k : ℕ} (hh : 1 ≤ h) :
    ∀ [DecidableEq IsoClass],
      subproblemEqEqLeLe n s m f g h k =
        subproblemEqEqLeLe n s m f g (h - 1) k ∪ subproblemEqEqEqLe n s m f g h k := by
  intro _; ext c; simp only [Finset.mem_union, mem_subproblemEqEqLeLe_iff,
    mem_subproblemEqEqEqLe_iff, le_iff_le_sub_one_or_eq hh]; tauto
/-- Pairwise disjointness in `subproblemEqEqLeLe_pos` when `1 ≤ h`. -/
theorem disjoint_subproblemEqEqLeLe_subproblemEqEqEqLe {n s m f g h k : ℕ} (hh : 1 ≤ h) :
    Disjoint (subproblemEqEqLeLe n s m f g (h - 1) k) (subproblemEqEqEqLe n s m f g h k) := by
  rw [Finset.disjoint_left]; intro c h1 h2
  rw [mem_subproblemEqEqLeLe_iff] at h1; rw [mem_subproblemEqEqEqLe_iff] at h2; omega

/-- Base partition relation at `k = 0` for `subproblemEqEqEqLe`. -/
theorem subproblemEqEqEqLe_zero (n s m f g h : ℕ) :
    subproblemEqEqEqLe n s m f g h 0 = subproblemEqEqEqEq n s m f g h 0 := by
  ext c; simp only [mem_subproblemEqEqEqLe_iff, mem_subproblemEqEqEqEq_iff, Nat.le_zero]
/-- Repaired inductive partition relation for `subproblemEqEqEqLe` when `1 ≤ k` (keeping
`maxMultEdges = h`). -/
theorem subproblemEqEqEqLe_pos {n s m f g h k : ℕ} (hk : 1 ≤ k) :
    ∀ [DecidableEq IsoClass],
      subproblemEqEqEqLe n s m f g h k =
        subproblemEqEqEqLe n s m f g h (k - 1) ∪ subproblemEqEqEqEq n s m f g h k := by
  intro _; ext c; simp only [Finset.mem_union, mem_subproblemEqEqEqLe_iff,
    mem_subproblemEqEqEqEq_iff, le_iff_le_sub_one_or_eq hk]; tauto
/-- Pairwise disjointness in `subproblemEqEqEqLe_pos` when `1 ≤ k`. -/
theorem disjoint_subproblemEqEqEqLe_subproblemEqEqEqEq {n s m f g h k : ℕ} (hk : 1 ≤ k) :
    Disjoint (subproblemEqEqEqLe n s m f g h (k - 1)) (subproblemEqEqEqEq n s m f g h k) := by
  rw [Finset.disjoint_left]; intro c h1 h2
  rw [mem_subproblemEqEqEqLe_iff] at h1; rw [mem_subproblemEqEqEqEq_iff] at h2; omega

/-! ### 5. Recursive Counting Relations -/

/-- Base counting identity at `f = 0` for `countLeLeLeLe`. -/
theorem countLeLeLeLe_zero (n s m g h k : ℕ) :
    countLeLeLeLe n s m 0 g h k = countEqLeLeLe n s m 0 g h k := by
  rw [countLeLeLeLe_def, countEqLeLeLe_def, subproblemLeLeLeLe_zero]
/-- Recursive counting identity for `countLeLeLeLe` when `1 ≤ f`. -/
theorem countLeLeLeLe_pos {n s m f g h k : ℕ} (hf : 1 ≤ f) :
    countLeLeLeLe n s m f g h k =
      countLeLeLeLe n s m (f - 1) g h k + countEqLeLeLe n s m f g h k := by
  classical
  rw [countLeLeLeLe_def, countLeLeLeLe_def, countEqLeLeLe_def, subproblemLeLeLeLe_pos hf,
    Finset.card_union_of_disjoint (disjoint_subproblemLeLeLeLe_subproblemEqLeLeLe hf)]

/-- Base counting identity at `g = 0` for `countEqLeLeLe`. -/
theorem countEqLeLeLe_zero (n s m f h k : ℕ) :
    countEqLeLeLe n s m f 0 h k = countEqEqLeLe n s m f 0 h k := by
  rw [countEqLeLeLe_def, countEqEqLeLe_def, subproblemEqLeLeLe_zero]
/-- Recursive counting identity for `countEqLeLeLe` when `1 ≤ g`. -/
theorem countEqLeLeLe_pos {n s m f g h k : ℕ} (hg : 1 ≤ g) :
    countEqLeLeLe n s m f g h k =
      countEqLeLeLe n s m f (g - 1) h k + countEqEqLeLe n s m f g h k := by
  classical
  rw [countEqLeLeLe_def, countEqLeLeLe_def, countEqEqLeLe_def, subproblemEqLeLeLe_pos hg,
    Finset.card_union_of_disjoint (disjoint_subproblemEqLeLeLe_subproblemEqEqLeLe hg)]

/-- Base counting identity at `h = 0` for `countEqEqLeLe`. -/
theorem countEqEqLeLe_zero (n s m f g k : ℕ) :
    countEqEqLeLe n s m f g 0 k = countEqEqEqLe n s m f g 0 k := by
  rw [countEqEqLeLe_def, countEqEqEqLe_def, subproblemEqEqLeLe_zero]
/-- Recursive counting identity for `countEqEqLeLe` when `1 ≤ h`. -/
theorem countEqEqLeLe_pos {n s m f g h k : ℕ} (hh : 1 ≤ h) :
    countEqEqLeLe n s m f g h k =
      countEqEqLeLe n s m f g (h - 1) k + countEqEqEqLe n s m f g h k := by
  classical
  rw [countEqEqLeLe_def, countEqEqLeLe_def, countEqEqEqLe_def, subproblemEqEqLeLe_pos hh,
    Finset.card_union_of_disjoint (disjoint_subproblemEqEqLeLe_subproblemEqEqEqLe hh)]

/-- Base counting identity at `k = 0` for `countEqEqEqLe`. -/
theorem countEqEqEqLe_zero (n s m f g h : ℕ) :
    countEqEqEqLe n s m f g h 0 = countEqEqEqEq n s m f g h 0 := by
  rw [countEqEqEqLe_def, countEqEqEqEq_def, subproblemEqEqEqLe_zero]
/-- Repaired recursive counting identity for `countEqEqEqLe` when `1 ≤ k` (keeping
`maxMultEdges = h`). -/
theorem countEqEqEqLe_pos {n s m f g h k : ℕ} (hk : 1 ≤ k) :
    countEqEqEqLe n s m f g h k =
      countEqEqEqLe n s m f g h (k - 1) + countEqEqEqEq n s m f g h k := by
  classical
  rw [countEqEqEqLe_def, countEqEqEqLe_def, countEqEqEqEq_def, subproblemEqEqEqLe_pos hk,
    Finset.card_union_of_disjoint (disjoint_subproblemEqEqEqLe_subproblemEqEqEqEq hk)]

/-! ### 6. Counterexample to Literal `h_≤` in `(\ref{equ4p})` and Lemma 3(viii) -/

private def equ4pParentFin4 (v : Fin 4) : Fin 4 := ![0, 0, 1, 0] v
private lemma equ4pParentFin4_lt {v : Fin 4} (hv : v ≠ 0) : equ4pParentFin4 v < v := by
  fin_cases v <;> [exact absurd rfl hv; decide; decide; decide]
private def equ4pGraphFin4 : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (equ4pParentFin4 u = v ∨ equ4pParentFin4 v = u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
private instance : DecidableRel equ4pGraphFin4.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (equ4pParentFin4 u = v ∨ equ4pParentFin4 v = u)))
private lemma isTree_equ4pGraphFin4 : equ4pGraphFin4.IsTree := by
  rw [isTree_iff_connected_and_card]
  have hreach : ∀ v : Fin 4, equ4pGraphFin4.Reachable 0 v := by
    intro v; obtain ⟨k, hk⟩ : ∃ k : ℕ, v.val = k := ⟨v.val, rfl⟩
    induction k using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      by_cases hv : v = 0
      · subst hv; exact .refl 0
      · have hlt := equ4pParentFin4_lt hv
        exact (ih _ (hk ▸ hlt) _ rfl).trans (Adj.reachable ⟨Fin.ne_of_lt hlt, Or.inr rfl⟩)
  refine ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, ← edgeFinset_card]
  decide

/-- Concrete 4-vertex rooted tree-like multigraph on `Fin 4` with root `0`, branch `0-1-2` of
multiplicity `0`, leaf `3` attached to `0` with additional edge multiplicity `2`, and zero
self-loops. -/
def counterexampleEqu4pFin4 : RootedTreeMultigraph (Fin 4) where
  graph := equ4pGraphFin4
  isTree := isTree_equ4pGraphFin4
  root := 0
  selfLoops _ := 0
  edgeMult e := if e = s((0 : Fin 4), 3) then 2 else 0
  edgeMult_eq_zero_of_not_adj u v h := by
    split_ifs with heq
    · exfalso; apply h; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rfl

private lemma counterexampleEqu4pFin4_invariants :
    counterexampleEqu4pFin4.vertexCount = 4 ∧ counterexampleEqu4pFin4.totalSelfLoops = 0 ∧
      counterexampleEqu4pFin4.totalMultEdges = 2 ∧ counterexampleEqu4pFin4.maxVertices = 2 ∧
      counterexampleEqu4pFin4.maxSelfLoops = 0 ∧ counterexampleEqu4pFin4.maxMultEdges = 0 ∧
      counterexampleEqu4pFin4.maxRootMultEdges = 0 := by
  classical
  set P := counterexampleEqu4pFin4
  have hv : P.vertexCount = 4 := by rw [vertexCount_def, Fintype.card_fin]
  have hs : P.totalSelfLoops = 0 := by
    rw [totalSelfLoops_def]; exact Finset.sum_eq_zero fun _ _ ↦ rfl
  have hm : P.totalMultEdges = 2 := by
    rw [totalMultEdges_def]; exact Finset.sum_ite_eq' Finset.univ s((0 : Fin 4), 3) (fun _ ↦ 2)
  have hnb : P.rootNeighbors = {1, 3} := by
    ext v; rw [mem_rootNeighbors_iff]
    change equ4pGraphFin4.Adj 0 v ↔ v ∈ ({1, 3} : Finset (Fin 4)); fin_cases v <;> decide
  have hv1_ge : 2 ≤ P.descendantVertexCount 1 := by
    let p : equ4pGraphFin4.Walk 0 2 :=
      .cons (by decide : equ4pGraphFin4.Adj 0 1) (.cons (by decide) .nil)
    have hp : p.IsPath := Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp)) (by simp)
    have h2 : (2 : Fin 4) ∈ P.isTree.sector P.root 1 := by
      rw [IsTree.mem_sector_iff, IsTree.isAncestor_def]
      change (1 : Fin 4) ∈ (isTree_equ4pGraphFin4.uniquePath 0 2).support
      rw [← isTree_equ4pGraphFin4.uniquePath_eq_of_isPath hp]; simp [p]
    have hne : (⟨1, P.isTree.self_mem_sector 0 1⟩ : P.isTree.sector P.root 1) ≠ ⟨2, h2⟩ :=
      mt (congrArg Subtype.val) (by decide : (1 : Fin 4) ≠ 2)
    rw [← P.descendantSubgraph_vertexCount 1, vertexCount_def, ← Finset.card_univ]
    exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card (Finset.subset_univ _))
  have hpart := P.vertexCount_eq_one_add_sum_rootNeighbors
  rw [hv, hnb, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)] at hpart
  have hpos3 := P.descendantVertexCount_pos 3
  have hmv : P.maxVertices = 2 := by
    rw [P.maxVertices_def, hnb, Finset.sup_insert, Finset.sup_singleton,
      show P.descendantVertexCount 1 = 2 by omega, show P.descendantVertexCount 3 = 1 by omega]
    decide
  have hms : P.maxSelfLoops = 0 := by have := P.maxSelfLoops_le_totalSelfLoops; omega
  have hr1 : P.rootEdgeMult 1 = 0 := by decide
  have hr3 : P.rootEdgeMult 3 = 2 := by decide
  have hm_part := P.totalMultEdges_eq_sum_rootNeighbors
  rw [hm, hnb, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)] at hm_part
  have hmm : P.maxMultEdges = 0 := by
    rw [P.maxMultEdges_def, ← Nat.le_zero]; refine Finset.sup_le fun v hmem ↦ ?_
    simp only [Finset.mem_filter, hnb, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem.1 with rfl | rfl <;> omega
  have hml : P.maxRootMultEdges = 0 := by
    rw [P.maxRootMultEdges_def, ← Nat.le_zero]; refine Finset.sup_le fun v hmem ↦ ?_
    simp only [Finset.mem_filter, hnb, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem.1 with rfl | rfl <;> omega
  exact ⟨hv, hs, hm, hmv, hms, hmm, hml⟩

/-- Counterexample refuting the literal version of the final recursive decomposition using weak
`maxMultEdges ≤ h` on the first right-hand summand at `(4, 0, 2, 2, 0, 1, 1)`. -/
theorem counterexample_equ4p_and_lemma3_viii_h_le :
    counterexampleEqu4pFin4.toIsoClass ∈ subproblemEqEqLeLe 4 0 2 2 0 1 0 ∧
      counterexampleEqu4pFin4.toIsoClass ∉ subproblemEqEqEqLe 4 0 2 2 0 1 1 ∧
      countEqEqEqLe 4 0 2 2 0 1 1 ≠
        countEqEqLeLe 4 0 2 2 0 1 0 + countEqEqEqEq 4 0 2 2 0 1 1 := by
  obtain ⟨hv, hs, hm, hmv, hms, hmm, hml⟩ := counterexampleEqu4pFin4_invariants
  have hmem : counterexampleEqu4pFin4.toIsoClass ∈ subproblemEqEqLeLe 4 0 2 2 0 1 0 := by
    simp [mem_subproblemEqEqLeLe_iff, mem_isoClassFinset_iff, hv, hs, hm, hmv, hms, hmm, hml]
  have hnot : counterexampleEqu4pFin4.toIsoClass ∉ subproblemEqEqEqLe 4 0 2 2 0 1 1 := by
    simp [mem_subproblemEqEqEqLe_iff, hmm]
  have hlt : countEqEqEqLe 4 0 2 2 0 1 0 < countEqEqLeLe 4 0 2 2 0 1 0 := by
    rw [countEqEqEqLe_def, countEqEqLeLe_def]; refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨_, hmem, by simp [mem_subproblemEqEqEqLe_iff, hmm]⟩
    · intro c hc; rw [mem_subproblemEqEqEqLe_iff] at hc; rw [mem_subproblemEqEqLeLe_iff]
      exact ⟨hc.1, hc.2.1, hc.2.2.1, le_of_eq hc.2.2.2.1, hc.2.2.2.2⟩
  have hrep : countEqEqEqLe 4 0 2 2 0 1 1 =
      countEqEqEqLe 4 0 2 2 0 1 0 + countEqEqEqEq 4 0 2 2 0 1 1 :=
    countEqEqEqLe_pos (by decide : 1 ≤ 1)
  exact ⟨hmem, hnot, by omega⟩

/-- Set-inequality form of `counterexample_equ4p_and_lemma3_viii_h_le`. -/
theorem counterexample_equ4p_set_ne :
    (subproblemEqEqEqLe 4 0 2 2 0 1 1 : Set IsoClass) ≠
      (subproblemEqEqLeLe 4 0 2 2 0 1 0 : Set IsoClass) ∪
        (subproblemEqEqEqEq 4 0 2 2 0 1 1 : Set IsoClass) := by
  intro heq
  obtain ⟨hmem, hnot, _⟩ := counterexample_equ4p_and_lemma3_viii_h_le
  exact hnot (Finset.mem_coe.mp (heq ▸ Set.mem_union_left _ (Finset.mem_coe.mpr hmem)))

end RootedTreeMultigraph

end Papers.arxiv_2510_22302
