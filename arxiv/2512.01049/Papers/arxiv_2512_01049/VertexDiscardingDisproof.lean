module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heman Shakeri, Torben Amtoft, Behnaz
   Moradi-Jamei, Nathan Albin, Pietro Poggi-Corradini, "A Fast Algorithm for Finding Minimum
   Weight Cycles in Mining Cyclic Graph Topologies", arXiv:2512.01049 (v1),
   https://arxiv.org/abs/2512.01049. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01049.DijkstraExecution

/-!
# 18-Vertex Counterexample Refuting Algorithm 1's Vertex Discarding Step

This module formalizes a concrete 18-vertex connected graph (`CounterexampleVert`) showing that
the vertex discarding rule (Lines 30–36) of Algorithm 1 in H. Shakeri, T. Amtoft, B. Moradi-Jamei,
N. Albin, and P. Poggi-Corradini, *A Fast Algorithm for Finding Minimum Weight Cycles in Mining
Cyclic Graph Topologies* (`arXiv:2512.01049v1`) is unsound, using standard Lean axioms only:

- `nonvacuity_algo1_counterexample`: `mwcCounterexampleGraph` is finite, connected, non-acyclic,
  positively and symmetrically weighted, and has unique MWC length $18$ attained by
  `mwcCounterexampleCycle`.
- `disproof_lem_vertex_discarding`: an exact execution of Algorithm 1 (`Algo1OuterReachable`)
  reaches a state satisfying `OuterLoopInvariant`, then discards an MWC vertex in a single
  `IsAlgo1OuterStep` (refuting Lemma 3 and Lemma 2 Invariant (16)).
- `disproof_thm_overall_correctness`: a complete exact execution of Algorithm 1 terminates
  (`V_active ⊆ X`) with `γ = 19 ≠ 18 = mwcLength` (refuting Theorem 3).
-/

public section

namespace Papers.arxiv_2512_01049

open SimpleGraph

/-! ### 18-Vertex Counterexample Graph and MWC Characterization -/

/-- Vertex type of the 18-vertex connected graph refuting Algorithm 1's vertex discarding step
(Lemma 3, Lemma 2 Invariant (16), and Theorem 3):
- `mwc i` ($i \in \mathrm{Fin}\ 3$): the unique MWC triangle of length $18$;
- `root i` ($i \in \mathrm{Fin}\ 3$): three bridge roots attaching each `mwc i` to a decoy triangle;
- `decoy i j` ($i, j \in \mathrm{Fin}\ 3$): three decoy triangles $D_i$ of length $20$;
- `init j` ($j \in \mathrm{Fin}\ 3$): the initial triangle $c_0$ of length $19$. -/
inductive CounterexampleVert
  | mwc (i : Fin 3)
  | root (i : Fin 3)
  | decoy (i : Fin 3) (j : Fin 3)
  | init (j : Fin 3)
  deriving DecidableEq

private def allCounterexampleVerts : List CounterexampleVert :=
  [.mwc 0, .mwc 1, .mwc 2, .root 0, .root 1, .root 2,
   .decoy 0 0, .decoy 0 1, .decoy 0 2, .decoy 1 0, .decoy 1 1, .decoy 1 2,
   .decoy 2 0, .decoy 2 1, .decoy 2 2, .init 0, .init 1, .init 2]

private lemma mem_allCounterexampleVerts (v : CounterexampleVert) :
    v ∈ allCounterexampleVerts := by
  rcases v with i | i | ⟨i, j⟩ | j
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals decide

/-- `CounterexampleVert` is finite (18 vertices). -/
instance instFiniteCounterexampleVert : Finite CounterexampleVert :=
  Set.finite_univ_iff.mp <| allCounterexampleVerts.finite_toSet.subset fun v _ ↦
    mem_allCounterexampleVerts v

/-- Boolean adjacency matrix of the 18-vertex counterexample graph `mwcCounterexampleGraph`. -/
@[expose] def mwcAdjBool : CounterexampleVert → CounterexampleVert → Bool
  | .mwc i, .mwc j => i != j
  | .root i, .mwc j => i == j
  | .mwc j, .root i => i == j
  | .root i, .decoy k j => i == k && j == 0
  | .decoy k j, .root i => i == k && j == 0
  | .decoy i j₁, .decoy k j₂ => i == k && j₁ != j₂
  | .init j₁, .init j₂ => j₁ != j₂
  | .init 0, .root 0 => true
  | .root 0, .init 0 => true
  | _, _ => false

/-- The 18-vertex connected simple graph for the Algorithm 1 vertex-discarding counterexample. -/
@[expose] def mwcCounterexampleGraph : SimpleGraph CounterexampleVert where
  Adj u v := mwcAdjBool u v = true
  symm := ⟨fun u v h ↦ by
    have hsymm : ∀ a ∈ allCounterexampleVerts, ∀ b ∈ allCounterexampleVerts,
        mwcAdjBool a b = mwcAdjBool b a := by decide
    rw [← hsymm u (mem_allCounterexampleVerts u) v (mem_allCounterexampleVerts v)]
    exact h⟩
  loopless := ⟨fun u h ↦ by
    have hloop : ∀ a ∈ allCounterexampleVerts, mwcAdjBool a a = false := by decide
    rw [hloop u (mem_allCounterexampleVerts u)] at h
    exact Bool.false_ne_true h⟩

/-- Decidability of adjacency in `mwcCounterexampleGraph`. -/
instance instDecidableRelMwcCounterexampleGraphAdj :
    DecidableRel mwcCounterexampleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (mwcAdjBool u v = true))

/-- Natural-number edge weight table for `mwcCounterexampleGraph`. -/
@[expose] def mwcWeightNat (u v : CounterexampleVert) : ℕ :=
  if mwcAdjBool u v then
    match u, v with
    | .mwc _, .mwc _ => 6
    | .root _, .mwc _ | .mwc _, .root _ => 4
    | .root _, .decoy _ _ | .decoy _ _, .root _ => 4
    | .decoy _ j₁, .decoy _ j₂ => if j₁ = 0 ∨ j₂ = 0 then 5 else 10
    | .init j₁, .init j₂ => if j₁ = 1 ∨ j₂ = 1 then 6 else 7
    | .init _, .root _ | .root _, .init _ => 20
    | _, _ => 1
  else 1

/-- Positive symmetric edge weights on `mwcCounterexampleGraph`: MWC triangle edges have weight
$6$ (length $18$), root bridges have weight $4$, decoy triangles have weights $(5, 5, 10)$
(length $20$), initial triangle $c_0$ has weights $(6, 6, 7)$ (length $19$), bridge
`(init 0, root 0)` has weight $20$, and non-edges default to $1$. -/
@[expose] def mwcCounterexampleWeight (u v : CounterexampleVert) : ℝ := (mwcWeightNat u v : ℝ)

private lemma mwcCounterexampleGraph_isPosEdgeWeight :
    mwcCounterexampleGraph.IsPosEdgeWeight mwcCounterexampleWeight := by
  have hpos : ∀ a ∈ allCounterexampleVerts, ∀ b ∈ allCounterexampleVerts,
      0 < mwcWeightNat a b := by decide
  have hsymm : ∀ a ∈ allCounterexampleVerts, ∀ b ∈ allCounterexampleVerts,
      mwcWeightNat a b = mwcWeightNat b a := by decide
  exact ⟨fun u v _ ↦ Nat.cast_pos.mpr
      (hpos u (mem_allCounterexampleVerts u) v (mem_allCounterexampleVerts v)),
    fun u v ↦ congrArg Nat.cast
      (hsymm u (mem_allCounterexampleVerts u) v (mem_allCounterexampleVerts v))⟩

private lemma mwcCounterexampleGraph_connected : mwcCounterexampleGraph.Connected := by
  have : Nonempty CounterexampleVert := ⟨.mwc 0⟩
  refine Connected.mk fun u v ↦ ?_
  have hto : ∀ z : CounterexampleVert, mwcCounterexampleGraph.Reachable z (.mwc 0) := by
    intro z
    rcases z with i | i | ⟨i, j⟩ | j
    all_goals try fin_cases i
    all_goals try fin_cases j
    · exact Reachable.refl _
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.root 1) (.mwc 1))).trans
        (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.root 2) (.mwc 2))).trans
        (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.decoy 0 0) (.root 0))).trans
        (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide :
          mwcCounterexampleGraph.Adj (.decoy 0 1) (.decoy 0 0))).trans
        ((Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.decoy 0 0) (.root 0))).trans
          (Adj.reachable (by decide)))
    · exact (Adj.reachable (by decide :
          mwcCounterexampleGraph.Adj (.decoy 0 2) (.decoy 0 0))).trans
        ((Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.decoy 0 0) (.root 0))).trans
          (Adj.reachable (by decide)))
    · exact (Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.decoy 1 0) (.root 1))).trans
        ((Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.root 1) (.mwc 1))).trans
          (Adj.reachable (by decide)))
    · exact (Adj.reachable (by decide :
          mwcCounterexampleGraph.Adj (.decoy 1 1) (.decoy 1 0))).trans
        ((Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.decoy 1 0) (.root 1))).trans
          ((Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.root 1) (.mwc 1))).trans
            (Adj.reachable (by decide))))
    · exact (Adj.reachable (by decide :
          mwcCounterexampleGraph.Adj (.decoy 1 2) (.decoy 1 0))).trans
        ((Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.decoy 1 0) (.root 1))).trans
          ((Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.root 1) (.mwc 1))).trans
            (Adj.reachable (by decide))))
    · exact (Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.decoy 2 0) (.root 2))).trans
        ((Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.root 2) (.mwc 2))).trans
          (Adj.reachable (by decide)))
    · exact (Adj.reachable (by decide :
          mwcCounterexampleGraph.Adj (.decoy 2 1) (.decoy 2 0))).trans
        ((Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.decoy 2 0) (.root 2))).trans
          ((Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.root 2) (.mwc 2))).trans
            (Adj.reachable (by decide))))
    · exact (Adj.reachable (by decide :
          mwcCounterexampleGraph.Adj (.decoy 2 2) (.decoy 2 0))).trans
        ((Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.decoy 2 0) (.root 2))).trans
          ((Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.root 2) (.mwc 2))).trans
            (Adj.reachable (by decide))))
    · exact (Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.init 0) (.root 0))).trans
        (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.init 1) (.init 0))).trans
        ((Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.init 0) (.root 0))).trans
          (Adj.reachable (by decide)))
    · exact (Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.init 2) (.init 0))).trans
        ((Adj.reachable (by decide : mwcCounterexampleGraph.Adj (.init 0) (.root 0))).trans
          (Adj.reachable (by decide)))
  exact (hto u).trans (hto v).symm

/-- The Minimum Weight Cycle `mwc 0 → mwc 1 → mwc 2 → mwc 0` of length $18$ in
`mwcCounterexampleGraph`. -/
def mwcCounterexampleCycle : SimpleCycle mwcCounterexampleGraph :=
  SimpleGraph.SimpleCycle.ofWalk
    (Walk.cons (by decide : mwcCounterexampleGraph.Adj (.mwc 0) (.mwc 1))
      (Walk.cons (by decide : mwcCounterexampleGraph.Adj (.mwc 1) (.mwc 2))
        (Walk.cons (by decide : mwcCounterexampleGraph.Adj (.mwc 2) (.mwc 0)) Walk.nil)))
    (by rw [Walk.isCycle_def]; exact ⟨⟨by decide⟩, by decide, by decide⟩)

private lemma mwcCounterexampleCycle_length :
    cycleLength mwcCounterexampleWeight mwcCounterexampleCycle = 18 := by
  rw [mwcCounterexampleCycle, cycleLength_ofWalk mwcCounterexampleGraph_isPosEdgeWeight.symm]
  simp [Walk.weight_cons, Walk.weight_nil, mwcCounterexampleWeight, mwcWeightNat, mwcAdjBool]
  norm_num

private def vertCluster : CounterexampleVert → Fin 8
  | .mwc _ => 0
  | .init _ => 1
  | .decoy i _ => ⟨2 + i.1, by omega⟩
  | .root i => ⟨5 + i.1, by omega⟩

private lemma cycle_edges_same_cluster {r : CounterexampleVert}
    (c : mwcCounterexampleGraph.Walk r r) (hc : c.IsCycle) :
    ∀ a b, s(a, b) ∈ c.edges →
      vertCluster a = vertCluster r ∧ vertCluster b = vertCluster r := by
  have hbr_init : s(CounterexampleVert.init 0, .root 0) ∉ c.edges := by
    rw [← SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff c hc]
    refine bridge_not_mem_cycle_edges (fun | .init _ => true | _ => false) ?_
      (SimpleGraph.SimpleCycle.ofWalk c hc)
    have h : ∀ u ∈ allCounterexampleVerts, ∀ v ∈ allCounterexampleVerts,
        mwcCounterexampleGraph.Adj u v →
          ((match u with | .init _ => true | _ => false) ≠
           (match v with | .init _ => true | _ => false) ↔
           s(u, v) = s(CounterexampleVert.init 0, .root 0)) := by decide
    exact fun u v ↦ h u (mem_allCounterexampleVerts u) v (mem_allCounterexampleVerts v)
  have hbr_dec : ∀ i : Fin 3, s(CounterexampleVert.root i, .decoy i 0) ∉ c.edges := by
    intro i
    rw [← SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff c hc]
    refine bridge_not_mem_cycle_edges (fun | .decoy k _ => k == i | _ => false) ?_
      (SimpleGraph.SimpleCycle.ofWalk c hc)
    have h : ∀ k : Fin 3, ∀ u ∈ allCounterexampleVerts, ∀ v ∈ allCounterexampleVerts,
        mwcCounterexampleGraph.Adj u v →
          ((match u with | .decoy j _ => j == k | _ => false) ≠
           (match v with | .decoy j _ => j == k | _ => false) ↔
           s(u, v) = s(CounterexampleVert.root k, .decoy k 0)) := by decide
    exact fun u v ↦ h i u (mem_allCounterexampleVerts u) v (mem_allCounterexampleVerts v)
  have hbr_mwc : ∀ i : Fin 3, s(CounterexampleVert.root i, .mwc i) ∉ c.edges := by
    intro i
    rw [← SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff c hc]
    refine bridge_not_mem_cycle_edges
      (fun | .root k => k == i | .decoy k _ => k == i | .init _ => i == 0 | _ => false) ?_
      (SimpleGraph.SimpleCycle.ofWalk c hc)
    have h : ∀ k : Fin 3, ∀ u ∈ allCounterexampleVerts, ∀ v ∈ allCounterexampleVerts,
        mwcCounterexampleGraph.Adj u v →
          ((match u with
              | .root j => j == k
              | .decoy j _ => j == k
              | .init _ => k == 0
              | _ => false) ≠
           (match v with
              | .root j => j == k
              | .decoy j _ => j == k
              | .init _ => k == 0
              | _ => false) ↔
           s(u, v) = s(CounterexampleVert.root k, .mwc k)) := by decide
    exact fun u v ↦ h i u (mem_allCounterexampleVerts u) v (mem_allCounterexampleVerts v)
  have hcl_edge : ∀ u ∈ allCounterexampleVerts, ∀ v ∈ allCounterexampleVerts,
      mwcCounterexampleGraph.Adj u v →
      s(u, v) ≠ s(.init 0, .root 0) →
      (∀ i : Fin 3, s(u, v) ≠ s(.root i, .decoy i 0)) →
      (∀ i : Fin 3, s(u, v) ≠ s(.root i, .mwc i)) →
      vertCluster u = vertCluster v := by decide
  have aux : ∀ {u v : CounterexampleVert} (p : mwcCounterexampleGraph.Walk u v),
      (∀ e ∈ p.edges, e ∈ c.edges) → ∀ a b, s(a, b) ∈ p.edges →
        vertCluster a = vertCluster u ∧ vertCluster b = vertCluster u := by
    intro u v p hp
    induction p with
    | nil => intro _ _ h; simp at h
    | @cons u u' v hadj q ih =>
      have hmem : s(u, u') ∈ c.edges := hp _ (by simp)
      have hcl : vertCluster u = vertCluster u' :=
        hcl_edge u (mem_allCounterexampleVerts u) u' (mem_allCounterexampleVerts u') hadj
          (fun h ↦ hbr_init (h ▸ hmem)) (fun i h ↦ hbr_dec i (h ▸ hmem))
          (fun i h ↦ hbr_mwc i (h ▸ hmem))
      intro a b hab
      rw [Walk.edges_cons, List.mem_cons] at hab
      rcases hab with hhead | htail
      · rw [Sym2.eq_iff] at hhead
        rcases hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, hcl.symm⟩
        · exact ⟨hcl.symm, rfl⟩
      · have hq := ih (fun e he ↦ hp e (by simp [he])) a b htail
        exact ⟨hq.1.trans hcl.symm, hq.2.trans hcl.symm⟩
  exact aux c fun _ h ↦ h

private lemma mwcCounterexampleCycle_isMWC :
    IsMWC mwcCounterexampleGraph mwcCounterexampleWeight mwcCounterexampleCycle := by
  rw [isMWC_iff]
  intro C
  obtain ⟨r, c, hc, rfl⟩ := C.exists_ofWalk_eq
  rw [mwcCounterexampleCycle_length, cycleLength_ofWalk mwcCounterexampleGraph_isPosEdgeWeight.symm]
  have hcl := cycle_edges_same_cluster c hc
  have hlen3 : (3 : ℝ) ≤ (c.length : ℝ) := by exact_mod_cast hc.three_le_length
  have hmin6 : ∀ a ∈ allCounterexampleVerts, ∀ b ∈ allCounterexampleVerts,
      mwcCounterexampleGraph.Adj a b → (vertCluster a = 0 ∨ vertCluster a = 1) →
      vertCluster b = vertCluster a → 6 ≤ mwcWeightNat a b := by decide
  have hmin5 : ∀ i : Fin 3, ∀ a ∈ allCounterexampleVerts, ∀ b ∈ allCounterexampleVerts,
      mwcCounterexampleGraph.Adj a b → vertCluster a = vertCluster (.decoy i 0) →
      vertCluster b = vertCluster (.decoy i 0) → 5 ≤ mwcWeightNat a b := by decide
  have hroot_none : ∀ i : Fin 3, ∀ b ∈ allCounterexampleVerts,
      mwcCounterexampleGraph.Adj (.root i) b → vertCluster b ≠ vertCluster (.root i) := by
    decide
  cases r with
  | mwc i =>
    have h6 : ∀ a b, s(a, b) ∈ c.edges → (6 : ℝ) ≤ mwcCounterexampleWeight a b := by
      intro a b hab
      have ⟨ha, hb⟩ := hcl a b hab
      exact Nat.cast_le.mpr (hmin6 a (mem_allCounterexampleVerts a) b (mem_allCounterexampleVerts b)
        (c.adj_of_mem_edges hab) (Or.inl ha) (hb.trans ha.symm))
    linarith [walk_length_mul_le_weight c h6]
  | root i =>
    exfalso
    cases h : c with
    | nil => exact hc.not_nil (h ▸ Walk.Nil.nil)
    | @cons _ u' _ hadj _ =>
      have ⟨_, hu'⟩ := hcl (.root i) u' (by rw [h]; simp)
      exact hroot_none i u' (mem_allCounterexampleVerts u') hadj hu'
  | decoy i j =>
    have h5 : ∀ a b, s(a, b) ∈ c.edges → (5 : ℝ) ≤ mwcCounterexampleWeight a b := by
      intro a b hab
      have ⟨ha, hb⟩ := hcl a b hab
      exact Nat.cast_le.mpr (hmin5 i a (mem_allCounterexampleVerts a) b
        (mem_allCounterexampleVerts b) (c.adj_of_mem_edges hab) ha hb)
    have h12 : s(CounterexampleVert.decoy i 1, .decoy i 2) ∈ c.edges := by
      by_contra hnot
      have h3e : ∀ k : Fin 3, ∀ a ∈ allCounterexampleVerts, ∀ b ∈ allCounterexampleVerts,
          mwcCounterexampleGraph.Adj a b →
          vertCluster a = vertCluster (.decoy k 0) →
          vertCluster b = vertCluster (.decoy k 0) →
          s(a, b) = s(.decoy k 0, .decoy k 1) ∨ s(a, b) = s(.decoy k 0, .decoy k 2) ∨
          s(a, b) = s(.decoy k 1, .decoy k 2) := by decide
      have hsub : c.edges.toFinset ⊆
          ({s(CounterexampleVert.decoy i 0, .decoy i 1),
            s(CounterexampleVert.decoy i 0, .decoy i 2)} :
            Finset (Sym2 CounterexampleVert)) := by
        intro e he; rw [List.mem_toFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          have ⟨ha, hb⟩ := hcl a b he
          rcases h3e i a (mem_allCounterexampleVerts a) b (mem_allCounterexampleVerts b)
            (c.adj_of_mem_edges he) ha hb with h | h | h
          · simp [h]
          · simp [h]
          · exact (hnot (h ▸ he)).elim
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup,
        Walk.length_edges] at hcard
      have hle2 : ({s(CounterexampleVert.decoy i 0, .decoy i 1),
          s(CounterexampleVert.decoy i 0, .decoy i 2)} : Finset _).card ≤ 2 :=
        Finset.card_le_two
      have h3 := hc.three_le_length
      omega
    have hge := walk_weight_ge_with_heavy_edge mwcCounterexampleGraph_isPosEdgeWeight.symm
      c h12 h5
    have hw10 : mwcCounterexampleWeight (.decoy i 1) (.decoy i 2) = 10 := by
      simp [mwcCounterexampleWeight, mwcWeightNat, mwcAdjBool]
    rw [hw10] at hge; linarith
  | init j =>
    have h6 : ∀ a b, s(a, b) ∈ c.edges → (6 : ℝ) ≤ mwcCounterexampleWeight a b := by
      intro a b hab
      have ⟨ha, hb⟩ := hcl a b hab
      exact Nat.cast_le.mpr (hmin6 a (mem_allCounterexampleVerts a) b (mem_allCounterexampleVerts b)
        (c.adj_of_mem_edges hab) (Or.inr ha) (hb.trans ha.symm))
    linarith [walk_length_mul_le_weight c h6]

/-- **Non-vacuity of the 18-vertex Algorithm 1 counterexample**: `mwcCounterexampleGraph` is a
finite connected non-acyclic simple graph with positive symmetric edge weights whose unique MWC
length is $18$, attained by `mwcCounterexampleCycle`. -/
theorem nonvacuity_algo1_counterexample :
    Finite CounterexampleVert ∧
    mwcCounterexampleGraph.Connected ∧
    Nonempty (SimpleCycle mwcCounterexampleGraph) ∧
    mwcCounterexampleGraph.IsPosEdgeWeight mwcCounterexampleWeight ∧
    cycleLength mwcCounterexampleWeight mwcCounterexampleCycle = 18 ∧
    IsMWC mwcCounterexampleGraph mwcCounterexampleWeight mwcCounterexampleCycle ∧
    mwcLength mwcCounterexampleGraph mwcCounterexampleWeight = 18 := by
  have hmwc := mwcCounterexampleCycle_isMWC
  have hlen := mwcCounterexampleCycle_length
  have hpos := mwcCounterexampleGraph_isPosEdgeWeight
  exact ⟨inferInstance, mwcCounterexampleGraph_connected, ⟨mwcCounterexampleCycle⟩, hpos, hlen,
    hmwc, (hmwc.length_eq_mwcLength fun _ _ h ↦ hpos.nonneg h).symm.trans hlen⟩

/-! ### Exact Algorithm 1 Outer-Step Lemmas on `mwcCounterexampleGraph` -/

private lemma init_weightedDist_eq (a b : Fin 3) :
    mwcCounterexampleGraph.weightedDist mwcCounterexampleWeight (.init a) (.init b) =
      if a = b then 0 else mwcCounterexampleWeight (.init a) (.init b) := by
  let fNat : Fin 3 → CounterexampleVert → ℕ := fun r v ↦ match v with
    | .init j => if r = j then 0 else mwcWeightNat (.init r) (.init j)
    | _ => 7
  have hlipNat : ∀ r : Fin 3, ∀ u ∈ allCounterexampleVerts, ∀ v ∈ allCounterexampleVerts,
      mwcCounterexampleGraph.Adj u v → fNat r v ≤ fNat r u + mwcWeightNat u v := by decide
  have hge := weightedDist_ge_of_potential (w := mwcCounterexampleWeight)
    mwcCounterexampleGraph_connected (fun v ↦ (fNat a v : ℝ)) (.init a) (by simp [fNat])
    (fun u v h ↦ by
      simpa [mwcCounterexampleWeight] using (Nat.cast_le (α := ℝ)).mpr
        (hlipNat a u (mem_allCounterexampleVerts u) v (mem_allCounterexampleVerts v) h))
    (.init b)
  refine le_antisymm ?_ (by simpa [fNat, mwcCounterexampleWeight] using hge)
  by_cases hab : a = b
  · subst hab
    simp [SimpleGraph.weightedDist_self fun _ _ h ↦
      mwcCounterexampleGraph_isPosEdgeWeight.nonneg h]
  · simp only [hab, ↓reduceIte]
    exact SimpleGraph.weightedDist_adj_le
      (fun _ _ h ↦ mwcCounterexampleGraph_isPosEdgeWeight.nonneg h)
      (by simp [mwcCounterexampleGraph, mwcAdjBool, hab])

private lemma mwcAdj_of_bool {u v : CounterexampleVert} (h : mwcAdjBool u v = true) :
    mwcCounterexampleGraph.Adj u v := h

private def mkInitLca (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    LcaCycleData mwcCounterexampleGraph (.init a) (.init c) (.init b) where
  pathPY := Walk.cons (mwcAdj_of_bool (by simp [mwcAdjBool, hac])) Walk.nil
  pathPZ := Walk.cons (mwcAdj_of_bool (by simp [mwcAdjBool, hab])) Walk.nil
  adjYZ := mwcAdj_of_bool (by simp [mwcAdjBool, hbc.symm])
  isPathPY := by simp [Walk.isPath_def, hac]
  isPathPZ := by simp [Walk.isPath_def, hab]
  inter_eq_lca := by
    intro v h1 h2
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp_all [hac.symm, hbc.symm]
  notMem_edges_pathPY := by simp [hbc, hab.symm, hac.symm]
  notMem_edges_pathPZ := by simp [hab.symm, hac.symm, hbc.symm]

private lemma algo1OuterStep_init (a b c : Fin 3) (γOpt : Option ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hγmin : optMin γOpt (some 19) = some 19)
    (hok1 : runNoCycleStepsOk mwcCounterexampleGraph mwcWeightNat allCounterexampleVerts γOpt
      (NatState.init (.init a)) [.init a, .init b] = true)
    (hok2 : natStepFirstCycleOk mwcCounterexampleGraph allCounterexampleVerts
      (runNoCycleSteps mwcCounterexampleGraph mwcWeightNat (NatState.init (.init a))
        [.init a, .init b]) (.init c) (.init b) γOpt = true)
    (hterm : natTerminatedOk allCounterexampleVerts
      (natStep mwcCounterexampleGraph mwcWeightNat
        (runNoCycleSteps mwcCounterexampleGraph mwcWeightNat (NatState.init (.init a))
          [.init a, .init b]) (.init c)) 19 = true)
    {O : OuterState CounterexampleVert} (hact : .init a ∈ O.V_active)
    (hnotX : .init a ∉ O.X) (hγ : O.γ = toWithTopReal γOpt) :
    ∃ S : InnerState mwcCounterexampleGraph,
      IsAlgo1OuterStep mwcCounterexampleGraph mwcCounterexampleWeight
        O { X := insert (.init a) O.X, V_active := O.V_active, γ := ↑(19 : ℝ) } (.init a) S := by
  let D := mkInitLca a b c hab hac hbc
  have hlenD : cycleLength mwcCounterexampleWeight D.detectedCycle = (19 : ℕ) := by
    rw [D.detectedCycle_length_raw mwcCounterexampleGraph_isPosEdgeWeight.symm]
    simp only [D, mkInitLca, Walk.weight_cons, Walk.weight_nil, add_zero, mwcCounterexampleWeight]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc |
        (simp [mwcWeightNat, mwcAdjBool]; norm_num)
  let st₂ := runNoCycleSteps mwcCounterexampleGraph mwcWeightNat (NatState.init (.init a))
    [.init a, .init b]
  let st₃ := natStep mwcCounterexampleGraph mwcWeightNat st₂ (.init c)
  have hpred_c : st₂.pred (.init c) = .init a := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | decide
  have hpred_b : st₂.pred (.init b) = .init a := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | decide
  have hlca : IsPredLcaDetectedCycle mwcCounterexampleGraph mwcCounterexampleWeight
      st₂.pred (.init a) (.init c) (.init b) D.detectedCycle := by
    refine ⟨.init a, D, rfl, ⟨hpred_c, trivial⟩, ⟨hpred_b, trivial⟩, ?_, ?_⟩
    · rw [init_weightedDist_eq a c, init_weightedDist_eq a a]
      simp [D, mkInitLca, hac, Walk.weight_cons, Walk.weight_nil]
    · rw [init_weightedDist_eq a b, init_weightedDist_eq a a]
      simp [D, mkInitLca, hab, Walk.weight_cons, Walk.weight_nil]
  have hreach₂ := algo1Reach_of_runNoCycleStepsOk mwcCounterexampleGraph mwcWeightNat
    mem_allCounterexampleVerts (.init a) γOpt (NatState.init (.init a)) [.init a, .init b] hok1
  rw [natState_init_toInnerState, ← hγ] at hreach₂
  have hstep₃ := isAlgo1InnerStep_natFirstCycle mwcCounterexampleGraph mwcWeightNat
    mem_allCounterexampleVerts (.init a) γOpt st₂ (.init c) (.init b) D.detectedCycle 19 hlenD
    hlca hok2
  let S₃ := st₃.toInnerStateCycle mwcCounterexampleGraph mwcCounterexampleWeight (.init a)
    (optMin γOpt (some 19)) D.detectedCycle
  have hS₃γ : S₃.γ = ↑(19 : ℝ) := by simp [S₃, hγmin]
  refine ⟨S₃, hact, hnotX, rfl, Algo1InnerReachable.step hreach₂ hstep₃,
    isInnerTerminated_of_ok mem_allCounterexampleVerts rfl rfl hS₃γ hterm, hS₃γ.symm,
    ⟨fun ⟨γ₀, hγ₀, _, hlt, _⟩ ↦ ?_, fun _ ↦ rfl⟩⟩
  exfalso
  have : γ₀ = 19 := WithTop.coe_inj.mp (hγ₀.symm.trans hS₃γ)
  subst this
  simp [S₃, hlenD] at hlt

private lemma root_weightedDist_decoy (i : Fin 3) :
    mwcCounterexampleGraph.weightedDist mwcCounterexampleWeight (.root i) (.decoy i 0) = 4 ∧
    mwcCounterexampleGraph.weightedDist mwcCounterexampleWeight (.root i) (.decoy i 1) = 9 ∧
    mwcCounterexampleGraph.weightedDist mwcCounterexampleWeight (.root i) (.decoy i 2) = 9 := by
  let fNat : Fin 3 → CounterexampleVert → ℕ := fun r v ↦ match v with
    | .root k => if k = r then 0 else 9
    | .mwc k => if k = r then 4 else 9
    | .decoy k j => if k = r then (if j = 0 then 4 else 9) else 9
    | .init _ => 9
  have hlipNat : ∀ r : Fin 3, ∀ u ∈ allCounterexampleVerts, ∀ v ∈ allCounterexampleVerts,
      mwcCounterexampleGraph.Adj u v → fNat r v ≤ fNat r u + mwcWeightNat u v := by decide
  have hge := weightedDist_ge_of_potential (w := mwcCounterexampleWeight)
    mwcCounterexampleGraph_connected (fun v ↦ (fNat i v : ℝ)) (.root i) (by simp [fNat])
    (fun u v h ↦ by
      simpa [mwcCounterexampleWeight] using (Nat.cast_le (α := ℝ)).mpr
        (hlipNat i u (mem_allCounterexampleVerts u) v (mem_allCounterexampleVerts v) h))
  have hnn : ∀ ⦃a b⦄, mwcCounterexampleGraph.Adj a b → 0 ≤ mwcCounterexampleWeight a b :=
    fun _ _ h ↦ mwcCounterexampleGraph_isPosEdgeWeight.nonneg h
  have ha0 : mwcCounterexampleGraph.Adj (.root i) (.decoy i 0) := by
    simp [mwcCounterexampleGraph, mwcAdjBool]
  have ha1 : mwcCounterexampleGraph.Adj (.decoy i 0) (.decoy i 1) := by
    simp [mwcCounterexampleGraph, mwcAdjBool]
  have ha2 : mwcCounterexampleGraph.Adj (.decoy i 0) (.decoy i 2) := by
    simp [mwcCounterexampleGraph, mwcAdjBool]
  refine ⟨le_antisymm ?_ (by simpa [fNat] using hge (.decoy i 0)),
    le_antisymm ?_ (by simpa [fNat] using hge (.decoy i 1)),
    le_antisymm ?_ (by simpa [fNat] using hge (.decoy i 2))⟩
  · have := SimpleGraph.weightedDist_le_weight hnn (Walk.cons ha0 Walk.nil)
    simpa [Walk.weight_cons, Walk.weight_nil, mwcCounterexampleWeight, mwcWeightNat, mwcAdjBool]
      using this
  · have := SimpleGraph.weightedDist_le_weight hnn (Walk.cons ha0 (Walk.cons ha1 Walk.nil))
    simp [Walk.weight_cons, Walk.weight_nil, mwcCounterexampleWeight, mwcWeightNat, mwcAdjBool]
      at this; linarith
  · have := SimpleGraph.weightedDist_le_weight hnn (Walk.cons ha0 (Walk.cons ha2 Walk.nil))
    simp [Walk.weight_cons, Walk.weight_nil, mwcCounterexampleWeight, mwcWeightNat, mwcAdjBool]
      at this; linarith

private def mkDecoyLca (i : Fin 3) :
    LcaCycleData mwcCounterexampleGraph (.decoy i 0) (.decoy i 2) (.decoy i 1) where
  pathPY := Walk.cons (mwcAdj_of_bool (by simp [mwcAdjBool])) Walk.nil
  pathPZ := Walk.cons (mwcAdj_of_bool (by simp [mwcAdjBool])) Walk.nil
  adjYZ := mwcAdj_of_bool (by simp [mwcAdjBool])
  isPathPY := by simp [Walk.isPath_def]
  isPathPZ := by simp [Walk.isPath_def]
  inter_eq_lca := by
    intro v h1 h2
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp_all
  notMem_edges_pathPY := by simp
  notMem_edges_pathPZ := by simp

private lemma algo1OuterStep_root (i : Fin 3) {O : OuterState CounterexampleVert}
    (hact : .root i ∈ O.V_active) (hnotX : .root i ∉ O.X) (hγ : O.γ = ↑(19 : ℝ))
    (hmwcX : .mwc i ∉ O.X) (hdecX : .decoy i 0 ∉ O.X) :
    ∃ S : InnerState mwcCounterexampleGraph,
      IsAlgo1OuterStep mwcCounterexampleGraph mwcCounterexampleWeight O
        { X := insert (.root i) O.X, V_active := O.V_active \ {.mwc i, .decoy i 0},
          γ := ↑(19 : ℝ) } (.root i) S := by
  let D := mkDecoyLca i
  have ⟨hd0, hd1, hd2⟩ := root_weightedDist_decoy i
  have hlenD : cycleLength mwcCounterexampleWeight D.detectedCycle = (20 : ℕ) := by
    rw [D.detectedCycle_length_raw mwcCounterexampleGraph_isPosEdgeWeight.symm]
    simp [D, mkDecoyLca, Walk.weight_cons, Walk.weight_nil, mwcCounterexampleWeight,
      mwcWeightNat, mwcAdjBool]; norm_num
  have hdyD : mwcCounterexampleGraph.weightedDist mwcCounterexampleWeight (.root i) (.decoy i 2) =
      mwcCounterexampleGraph.weightedDist mwcCounterexampleWeight (.root i) (.decoy i 0) +
        D.pathPY.weight mwcCounterexampleWeight := by
    simp [D, mkDecoyLca, Walk.weight_cons, Walk.weight_nil, hd0, hd2,
      mwcCounterexampleWeight, mwcWeightNat, mwcAdjBool]; norm_num
  have hdzD : mwcCounterexampleGraph.weightedDist mwcCounterexampleWeight (.root i) (.decoy i 1) =
      mwcCounterexampleGraph.weightedDist mwcCounterexampleWeight (.root i) (.decoy i 0) +
        D.pathPZ.weight mwcCounterexampleWeight := by
    simp [D, mkDecoyLca, Walk.weight_cons, Walk.weight_nil, hd0, hd1,
      mwcCounterexampleWeight, mwcWeightNat, mwcAdjBool]; norm_num
  have hdistD : distToCycle mwcCounterexampleGraph mwcCounterexampleWeight (.root i)
      D.detectedCycle = 4 := by
    simpa [hd0] using D.distToCycle_detectedCycle_eq
      (fun _ _ h ↦ mwcCounterexampleGraph_isPosEdgeWeight.nonneg h) (.root i)
      (δ := mwcCounterexampleGraph.weightedDist mwcCounterexampleWeight (.root i)) rfl hdyD hdzD
  have hcompD : compositeDistToCycle mwcCounterexampleGraph mwcCounterexampleWeight (.root i)
      D.detectedCycle = 24 := by
    rw [compositeDistToCycle_def, hdistD, hlenD]; norm_num
  let st₄ := runNoCycleSteps mwcCounterexampleGraph mwcWeightNat (NatState.init (.root i))
    [.root i, .mwc i, .decoy i 0, .decoy i 1]
  let st₅ := natStep mwcCounterexampleGraph mwcWeightNat st₄ (.decoy i 2)
  have hpred_d2 : st₄.pred (.decoy i 2) = .decoy i 0 := by fin_cases i <;> decide
  have hpred_d1 : st₄.pred (.decoy i 1) = .decoy i 0 := by fin_cases i <;> decide
  have hlca : IsPredLcaDetectedCycle mwcCounterexampleGraph mwcCounterexampleWeight
      st₄.pred (.root i) (.decoy i 2) (.decoy i 1) D.detectedCycle :=
    ⟨.decoy i 0, D, rfl, ⟨hpred_d2, trivial⟩, ⟨hpred_d1, trivial⟩, hdyD, hdzD⟩
  have hok1 : runNoCycleStepsOk mwcCounterexampleGraph mwcWeightNat allCounterexampleVerts
      (some 19) (NatState.init (.root i)) [.root i, .mwc i, .decoy i 0, .decoy i 1] = true := by
    fin_cases i <;> decide
  have hok2 : natStepFirstCycleOk mwcCounterexampleGraph allCounterexampleVerts st₄
      (.decoy i 2) (.decoy i 1) (some 19) = true := by fin_cases i <;> decide
  have hterm : natTerminatedOk allCounterexampleVerts st₅ 19 = true := by fin_cases i <;> decide
  have hdisc : ∀ z ∈ allCounterexampleVerts,
      (z ≠ .root i ∧ optLe (st₅.δ z) (some 4) = true) ↔
        (z = .mwc i ∨ z = .decoy i 0) := by fin_cases i <;> decide
  have hreach₄ := algo1Reach_of_runNoCycleStepsOk mwcCounterexampleGraph mwcWeightNat
    mem_allCounterexampleVerts (.root i) (some 19) (NatState.init (.root i))
    [.root i, .mwc i, .decoy i 0, .decoy i 1] hok1
  rw [natState_init_toInnerState] at hreach₄
  have hγ' : O.γ = toWithTopReal (some 19) := hγ
  rw [← hγ'] at hreach₄
  have hstep₅ := isAlgo1InnerStep_natFirstCycle mwcCounterexampleGraph mwcWeightNat
    mem_allCounterexampleVerts (.root i) (some 19) st₄ (.decoy i 2) (.decoy i 1)
    D.detectedCycle 20 hlenD hlca hok2
  let S₅ := st₅.toInnerStateCycle mwcCounterexampleGraph mwcCounterexampleWeight (.root i)
    (optMin (some 19) (some 20)) D.detectedCycle
  have hS₅γ : S₅.γ = ↑(19 : ℝ) := by simp [S₅]
  refine ⟨S₅, hact, hnotX, rfl, Algo1InnerReachable.step hreach₄ hstep₅,
    isInnerTerminated_of_ok mem_allCounterexampleVerts rfl rfl hS₅γ hterm, hS₅γ.symm,
    ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩⟩
  · ext z
    have hle4 : toWithTopReal (st₅.δ z) ≤ ↑(4 : ℝ) ↔ optLe (st₅.δ z) (some 4) = true := by
      simpa using (optLe_iff (st₅.δ z) (some 4)).symm
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      S₅, NatState.toInnerStateCycle_δ, NatState.toInnerStateCycle_dToCycle, hdistD]
    refine and_congr_right fun _ ↦ not_congr ⟨fun h ↦ ?_, fun ⟨hne, _, hle⟩ ↦ ?_⟩
    · rcases h with rfl | rfl
      · have h := (hdisc (.mwc i) (mem_allCounterexampleVerts _)).mpr (Or.inl rfl)
        exact ⟨h.1, hmwcX, hle4.mpr h.2⟩
      · have h := (hdisc (.decoy i 0) (mem_allCounterexampleVerts _)).mpr (Or.inr rfl)
        exact ⟨h.1, hdecX, hle4.mpr h.2⟩
    · exact (hdisc z (mem_allCounterexampleVerts z)).mp ⟨hne, hle4.mp hle⟩
  · exact (hnot ⟨19, hS₅γ, by simp [S₅],
      by simp only [S₅, NatState.toInnerStateCycle_lBest, hlenD, WithTop.coe_lt_coe]; norm_num,
      by simp only [S₅, NatState.toInnerStateCycle_dPlusMin, hcompD, WithTop.coe_lt_coe];
         norm_num⟩).elim

/-- **Disproof of Lemma 3 (`lem:vertex_discarding`) and Lemma 2 Invariant (16) (`eq:active_correct`)
for Exact Algorithm 1 (with Lines 30–36)**:
after processing `init 0`, Algorithm 1 reaches an outer state `O₁` satisfying `OuterLoopInvariant`,
and in the very next exact outer step processing `root 0`, Lines 30–36 discard the MWC vertex
`mwc 0 ∈ cycleVertices mwcCounterexampleCycle` from `V_active`, violating `OuterLoopInvariant`. -/
theorem disproof_lem_vertex_discarding :
    ∃ (O₁ O₂ : OuterState CounterexampleVert) (S : InnerState mwcCounterexampleGraph),
      Algo1OuterReachable mwcCounterexampleGraph mwcCounterexampleWeight
        (OuterState.init CounterexampleVert) O₁ ∧
      OuterLoopInvariant mwcCounterexampleGraph mwcCounterexampleWeight O₁ ∧
      IsAlgo1OuterStep mwcCounterexampleGraph mwcCounterexampleWeight O₁ O₂ (.root 0) S ∧
      CounterexampleVert.mwc 0 ∈ cycleVertices mwcCounterexampleCycle ∧
      CounterexampleVert.mwc 0 ∈ O₁.V_active ∧
      CounterexampleVert.mwc 0 ∉ O₂.V_active ∧
      ¬ OuterLoopInvariant mwcCounterexampleGraph mwcCounterexampleWeight O₂ := by
  let O₀ := OuterState.init CounterexampleVert
  let O₁ : OuterState CounterexampleVert :=
    { X := {.init 0}, V_active := Set.univ, γ := ↑(19 : ℝ) }
  let O₂ : OuterState CounterexampleVert :=
    { X := {.root 0, .init 0}, V_active := Set.univ \ {.mwc 0, .decoy 0 0}, γ := ↑(19 : ℝ) }
  obtain ⟨S₁, hstep₁⟩ := algo1OuterStep_init 0 1 2 none (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (O := O₀) (Set.mem_univ _) (Set.notMem_empty _) rfl
  have hreach₁ : Algo1OuterReachable mwcCounterexampleGraph mwcCounterexampleWeight O₀ O₁ :=
    Algo1OuterReachable.step (x := .init 0) (S := S₁) (Algo1OuterReachable.refl O₀)
      (by simpa [O₀, O₁] using hstep₁)
  have hγinv := lem_outer_gamma_invariants mwcCounterexampleGraph_isPosEdgeWeight hreach₁
  have hinv₁ : OuterLoopInvariant mwcCounterexampleGraph mwcCounterexampleWeight O₁ :=
    ⟨hγinv.1, hγinv.2, fun _ _ _ _ ↦ Set.mem_univ _⟩
  obtain ⟨S₂, hstep₂⟩ := algo1OuterStep_root 0 (O := O₁) (Set.mem_univ _) (by simp [O₁]) rfl
    (by simp [O₁]) (by simp [O₁])
  have hmwc_mem : CounterexampleVert.mwc 0 ∈ cycleVertices mwcCounterexampleCycle :=
    (mem_cycleVertices_ofWalk_iff _ _ _).mpr (Walk.start_mem_support _)
  have hnot_act : CounterexampleVert.mwc 0 ∉ O₂.V_active := by simp [O₂]
  refine ⟨O₁, O₂, S₂, hreach₁, hinv₁, hstep₂, hmwc_mem, Set.mem_univ _, hnot_act, ?_⟩
  intro hinv₂
  exact hnot_act (hinv₂.active_correct mwcCounterexampleCycle mwcCounterexampleCycle_isMWC hmwc_mem)

private lemma algo1OuterStep_decoy (i k : Fin 3) (hk : k ≠ 0) {O : OuterState CounterexampleVert}
    (hact : .decoy i k ∈ O.V_active) (hnotX : .decoy i k ∉ O.X) (hγ : O.γ = ↑(19 : ℝ)) :
    ∃ S : InnerState mwcCounterexampleGraph,
      IsAlgo1OuterStep mwcCounterexampleGraph mwcCounterexampleWeight
        O { X := insert (.decoy i k) O.X, V_active := O.V_active, γ := ↑(19 : ℝ) }
        (.decoy i k) S := by
  let ys : List CounterexampleVert := [.decoy i k, .decoy i 0, .root i]
  have hok : runNoCycleStepsOk mwcCounterexampleGraph mwcWeightNat allCounterexampleVerts
      (some 19) (NatState.init (.decoy i k)) ys = true := by
    fin_cases i <;> fin_cases k <;> first | exact absurd rfl hk | decide
  have hterm : natTerminatedOk allCounterexampleVerts
      (runNoCycleSteps mwcCounterexampleGraph mwcWeightNat (NatState.init (.decoy i k)) ys)
      19 = true := by
    fin_cases i <;> fin_cases k <;> first | exact absurd rfl hk | decide
  have hreach := algo1Reach_of_runNoCycleStepsOk mwcCounterexampleGraph mwcWeightNat
    mem_allCounterexampleVerts (.decoy i k) (some 19) (NatState.init (.decoy i k)) ys hok
  rw [natState_init_toInnerState] at hreach
  have hγ' : O.γ = toWithTopReal (some 19) := hγ
  rw [← hγ'] at hreach
  let S₃ := (runNoCycleSteps mwcCounterexampleGraph mwcWeightNat
    (NatState.init (.decoy i k)) ys).toInnerState mwcCounterexampleGraph (some 19)
  exact ⟨S₃, hact, hnotX, rfl, hreach,
    isInnerTerminated_of_ok mem_allCounterexampleVerts rfl rfl rfl hterm, rfl,
    ⟨fun ⟨_, _, hne, _, _⟩ ↦ (hne rfl).elim, fun _ ↦ rfl⟩⟩

private lemma reach_step_root {O₀ O : OuterState CounterexampleVert}
    (hreach : Algo1OuterReachable mwcCounterexampleGraph mwcCounterexampleWeight O₀ O)
    (i : Fin 3) (hact : .root i ∈ O.V_active) (hnotX : .root i ∉ O.X) (hγ : O.γ = ↑(19 : ℝ))
    (hmwcX : .mwc i ∉ O.X) (hdecX : .decoy i 0 ∉ O.X) :
    Algo1OuterReachable mwcCounterexampleGraph mwcCounterexampleWeight O₀
      { X := insert (.root i) O.X, V_active := O.V_active \ {.mwc i, .decoy i 0},
        γ := ↑(19 : ℝ) } :=
  let ⟨_, hstep⟩ := algo1OuterStep_root i hact hnotX hγ hmwcX hdecX
  Algo1OuterReachable.step hreach hstep

private lemma reach_step_init {O₀ O : OuterState CounterexampleVert}
    (hreach : Algo1OuterReachable mwcCounterexampleGraph mwcCounterexampleWeight O₀ O)
    (a b c : Fin 3) (γOpt : Option ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hγmin : optMin γOpt (some 19) = some 19)
    (hok1 : runNoCycleStepsOk mwcCounterexampleGraph mwcWeightNat allCounterexampleVerts γOpt
      (NatState.init (.init a)) [.init a, .init b] = true)
    (hok2 : natStepFirstCycleOk mwcCounterexampleGraph allCounterexampleVerts
      (runNoCycleSteps mwcCounterexampleGraph mwcWeightNat (NatState.init (.init a))
        [.init a, .init b]) (.init c) (.init b) γOpt = true)
    (hterm : natTerminatedOk allCounterexampleVerts
      (natStep mwcCounterexampleGraph mwcWeightNat
        (runNoCycleSteps mwcCounterexampleGraph mwcWeightNat (NatState.init (.init a))
          [.init a, .init b]) (.init c)) 19 = true)
    (hact : .init a ∈ O.V_active) (hnotX : .init a ∉ O.X) (hγ : O.γ = toWithTopReal γOpt) :
    Algo1OuterReachable mwcCounterexampleGraph mwcCounterexampleWeight O₀
      { X := insert (.init a) O.X, V_active := O.V_active, γ := ↑(19 : ℝ) } :=
  let ⟨_, hstep⟩ := algo1OuterStep_init a b c γOpt hab hac hbc hγmin hok1 hok2 hterm hact hnotX hγ
  Algo1OuterReachable.step hreach hstep

private lemma reach_step_decoy {O₀ O : OuterState CounterexampleVert}
    (hreach : Algo1OuterReachable mwcCounterexampleGraph mwcCounterexampleWeight O₀ O)
    (i k : Fin 3) (hk : k ≠ 0) (hact : .decoy i k ∈ O.V_active) (hnotX : .decoy i k ∉ O.X)
    (hγ : O.γ = ↑(19 : ℝ)) :
    Algo1OuterReachable mwcCounterexampleGraph mwcCounterexampleWeight O₀
      { X := insert (.decoy i k) O.X, V_active := O.V_active, γ := ↑(19 : ℝ) } :=
  let ⟨_, hstep⟩ := algo1OuterStep_decoy i k hk hact hnotX hγ
  Algo1OuterReachable.step hreach hstep

/-- **Disproof of Theorem 3 (`thm:overall_correctness`) for Exact Algorithm 1 (with Lines 30–36)**:
there exists a complete exact Algorithm 1 outer-loop execution reaching a terminal state `O_final`
with `O_final.V_active ⊆ O_final.X` and `O_final.γ = 19`, whereas the true MWC length is `18`. -/
theorem disproof_thm_overall_correctness :
    ∃ O_final : OuterState CounterexampleVert,
      Algo1OuterReachable mwcCounterexampleGraph mwcCounterexampleWeight
        (OuterState.init CounterexampleVert) O_final ∧
      O_final.V_active ⊆ O_final.X ∧
      O_final.γ = ↑(19 : ℝ) ∧
      mwcLength mwcCounterexampleGraph mwcCounterexampleWeight = 18 ∧
      O_final.γ ≠ ↑(mwcLength mwcCounterexampleGraph mwcCounterexampleWeight) := by
  let G := mwcCounterexampleGraph
  let w := mwcCounterexampleWeight
  have r₀ : Algo1OuterReachable G w (OuterState.init CounterexampleVert)
      (OuterState.init CounterexampleVert) := Algo1OuterReachable.refl _
  have r₁ := reach_step_init r₀ 0 1 2 none (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (Set.mem_univ _) (Set.notMem_empty _) rfl
  have r₂ := reach_step_root r₁ 0 (by simp) (by simp) rfl (by simp) (by simp)
  have r₃ := reach_step_root r₂ 1 (by simp) (by simp) rfl (by simp) (by simp)
  have r₄ := reach_step_root r₃ 2 (by simp) (by simp) rfl (by simp) (by simp)
  have r₅ := reach_step_init r₄ 1 0 2 (some 19) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (by simp) (by simp) rfl
  have r₆ := reach_step_init r₅ 2 1 0 (some 19) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (by simp) (by simp) rfl
  have r₇ := reach_step_decoy r₆ 0 1 (by decide) (by simp) (by simp) rfl
  have r₈ := reach_step_decoy r₇ 0 2 (by decide) (by simp) (by simp) rfl
  have r₉ := reach_step_decoy r₈ 1 1 (by decide) (by simp) (by simp) rfl
  have r₁₀ := reach_step_decoy r₉ 1 2 (by decide) (by simp) (by simp) rfl
  have r₁₁ := reach_step_decoy r₁₀ 2 1 (by decide) (by simp) (by simp) rfl
  have r₁₂ := reach_step_decoy r₁₁ 2 2 (by decide) (by simp) (by simp) rfl
  have hmwc_len : mwcLength G w = 18 := nonvacuity_algo1_counterexample.2.2.2.2.2.2
  refine ⟨_, r₁₂, ?_, rfl, hmwc_len, ?_⟩
  · clear r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ hmwc_len
    intro v hv
    rcases v with i | i | ⟨i, j⟩ | j
    all_goals try fin_cases i
    all_goals try fin_cases j
    all_goals simp at hv ⊢
  · rw [hmwc_len, ne_eq, WithTop.coe_inj]; norm_num

end Papers.arxiv_2512_01049
