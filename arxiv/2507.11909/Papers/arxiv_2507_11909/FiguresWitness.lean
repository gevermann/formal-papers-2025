module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Buslov, "Splitting a graph by a
   given partition of the set of vertices based on the minimum weight of the induced trees",
   arXiv:2507.11909 (v1) (2025-09-21), https://arxiv.org/abs/2507.11909v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11909.MinimalPrincipals

/-!
# Concrete 9-Vertex Witness from Figures 1–3 (`Splitting.tex` lines 255–501, 733–853)

Formalizes the 9-vertex weighted digraph `Ψ` on `Fin 9` (`0 = s`, `1 = t`, `3 = x`, `4 = u`,
`6 = y`, `7 = v`, `2 = p`, `5 = r`, `8 = q`) with partition `ℵ = {X, Y, Z}` where
`X = {s, t, x, u}`, `Y = {y, v}`, and `Z = {p, r, q}` from Figures 1–3 of V. A. Buslov,
*Splitting a graph by a given partition of the set of vertices based on the minimum weight of the
induced trees* (`Splitting.tex`, `arXiv:2507.11909v1`), establishing
joint non-vacuity of `IsTreeDivisibleBy` and verifying the splitting arc `(X, Y)` weight bounds
`λ^•_X ≤ 3` and `λ_{XY} ≤ 8` (`Figure 1`, line 385).
-/

@[expose] public section

open Finset Function Relation Digraph

namespace Papers.arxiv_2507_11909

section FiguresOneToThreeWitness

/-- The 9-vertex weighted digraph `Ψ` of Figures 1–3 (`Splitting.tex` lines 255–326). -/
def figNineDigraph : Digraph (Fin 9) where
  Adj a b :=
    (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ -- (s,x):1, (x,s):2
    (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ -- (t,s):3, (t,x):1
    (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨ -- (t,u):3, (u,t):2
    (a = 3 ∧ b = 4) ∨                   -- (x,u):1
    (a = 3 ∧ b = 6) ∨ (a = 6 ∧ b = 3) ∨ -- (x,y):4, (y,x):1
    (a = 4 ∧ b = 7) ∨ (a = 4 ∧ b = 6) ∨ -- (u,v):4, (u,y):6
    (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6) ∨ -- (y,v):5, (v,y):7
    (a = 1 ∧ b = 2) ∨ (a = 5 ∧ b = 4) ∨ -- (t,p):1, (r,u):1
    (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2) ∨ -- (p,r):2, (r,p):2
    (a = 8 ∧ b = 5) ∨ (a = 5 ∧ b = 8)   -- (q,r):2, (r,q):1

instance : DecidableRel figNineDigraph.Adj := fun a b ↦ by
  unfold figNineDigraph; dsimp; infer_instance

/-- Arc weight function `ψ` of Figure 1 (`Splitting.tex` lines 306–326, 385). -/
def figNineWeight (a b : Fin 9) : ℝ :=
  if a = 0 ∧ b = 3 then 1
  else if a = 3 ∧ b = 0 then 2
  else if a = 1 ∧ b = 0 then 3
  else if a = 1 ∧ b = 3 then 1
  else if a = 1 ∧ b = 4 then 3
  else if a = 4 ∧ b = 1 then 2
  else if a = 3 ∧ b = 4 then 1
  else if a = 3 ∧ b = 6 then 4
  else if a = 6 ∧ b = 3 then 1
  else if a = 4 ∧ b = 7 then 4
  else if a = 4 ∧ b = 6 then 6
  else if a = 6 ∧ b = 7 then 5
  else if a = 7 ∧ b = 6 then 7
  else if a = 1 ∧ b = 2 then 1
  else if a = 5 ∧ b = 4 then 1
  else if a = 2 ∧ b = 5 then 2
  else if a = 5 ∧ b = 2 then 2
  else if a = 8 ∧ b = 5 then 2
  else if a = 5 ∧ b = 8 then 1
  else 0

/-- Partition `ℵ = {X, Y, Z}` where `X = {s,t,x,u}`, `Y = {y,v}`, `Z = {p,r,q}`. -/
def figNinePartition : Finpartition (Finset.univ : Finset (Fin 9)) where
  parts := {{0, 1, 3, 4}, {6, 7}, {2, 5, 8}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    all_goals first | exact (hne rfl).elim |
      (dsimp only [Function.onFun, id]; rw [Finset.disjoint_left]; intro x h1 h2;
       fin_cases x <;> simp at h1 h2)
  sup_parts := by
    ext x
    fin_cases x <;> simp [Finset.sup_insert, Finset.sup_singleton]
  bot_notMem := by
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1 | h2
    · have : (0 : Fin 9) ∈ (⊥ : Finset (Fin 9)) := h0.symm ▸ Finset.mem_insert_self 0 {1, 3, 4}
      simp at this
    · have : (6 : Fin 9) ∈ (⊥ : Finset (Fin 9)) := h1.symm ▸ Finset.mem_insert_self 6 {7}
      simp at this
    · have : (2 : Fin 9) ∈ (⊥ : Finset (Fin 9)) := h2.symm ▸ Finset.mem_insert_self 2 {5, 8}
      simp at this

/-- Minimum-weight tree on `X = {0,1,3,4}` rooted at `u = 4`: `(s,x), (t,x), (x,u)` (weight `3`,
`Splitting.tex` line 385). -/
def figNineTreeX : Subdigraph figNineDigraph where
  verts := ({0, 1, 3, 4} : Finset (Fin 9))
  Adj a b := (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 4)
  adj_sub := by intro a b h; unfold figNineDigraph; grind
  fst_mem := by intro a b h; simp; grind
  snd_mem := by intro a b h; simp; grind

/-- Witness tree on `Y = {6,7}` rooted at `v = 7`: `(y,v)` (weight `5`). -/
def figNineTreeY : Subdigraph figNineDigraph where
  verts := ({6, 7} : Finset (Fin 9))
  Adj a b := a = 6 ∧ b = 7
  adj_sub := by intro a b h; unfold figNineDigraph; grind
  fst_mem := by intro a b h; simp; grind
  snd_mem := by intro a b h; simp; grind

/-- Witness tree on `Z = {2,5,8}` rooted at `q = 8`: `(p,r), (r,q)` (weight `3`). -/
def figNineTreeZ : Subdigraph figNineDigraph where
  verts := ({2, 5, 8} : Finset (Fin 9))
  Adj a b := (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 8)
  adj_sub := by intro a b h; unfold figNineDigraph; grind
  fst_mem := by intro a b h; simp; grind
  snd_mem := by intro a b h; simp; grind

/-- Minimum-weight partition-arc tree in `T_{XY}`: `(u,t), (t,x), (s,x), (x,y)` (weight `8`,
`Splitting.tex` line 385). -/
def figNineTreeXY : Subdigraph figNineDigraph where
  verts := ({0, 1, 3, 4, 6} : Finset (Fin 9))
  Adj a b := (a = 4 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 6)
  adj_sub := by intro a b h; unfold figNineDigraph; grind
  fst_mem := by intro a b h; simp; grind
  snd_mem := by intro a b h; simp; grind

private lemma figNine_isSubsetTree_of_height {T : Subdigraph figNineDigraph} {D : Finset (Fin 9)}
    (hverts : T.verts = (D : Set (Fin 9))) (h : Fin 9 → ℕ)
    (hdec : ∀ a b, T.Adj a b → h b < h a)
    (hout : ∀ v u₁ u₂, T.Adj v u₁ → T.Adj v u₂ → u₁ = u₂)
    (hconn : T.coe.toSimpleGraphInclusive.Connected) :
    T.IsSubsetTree (D : Set (Fin 9)) := by
  refine ⟨hverts, ⟨?_, ?_⟩, hconn⟩
  · intro v hcycle
    have hlt : ∀ {a b : T.verts}, TransGen T.coe.reverse.Adj a b → h a.1 < h b.1 := by
      intro a b hab
      induction hab with
      | single h1 =>
        rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h1
        exact hdec _ _ h1
      | tail _ h1 ih =>
        rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h1
        exact lt_trans ih (hdec _ _ h1)
    exact Nat.lt_irrefl _ (hlt hcycle)
  · intro v u₁ u₂ h1 h2
    rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h1 h2
    exact Subtype.ext (hout _ _ _ h1 h2)

private lemma figNine_toSimpleGraph_adj {T : Subdigraph figNineDigraph} {a b : T.verts}
    (hab : T.Adj a.1 b.1 ∨ T.Adj b.1 a.1) (hne : a ≠ b) :
    T.coe.toSimpleGraphInclusive.Adj a b :=
  ⟨hne, hab.imp (fun h ↦ (Subdigraph.coe_adj T a b).mpr h)
    (fun h ↦ (Subdigraph.coe_adj T b a).mpr h)⟩

private lemma figNineTreeX_isSubsetTree :
    figNineTreeX.IsSubsetTree (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9)) := by
  refine figNine_isSubsetTree_of_height (by simp [figNineTreeX])
    (fun i ↦ if i = 4 then 0 else if i = 3 then 1 else 2)
    (by intro a b h; dsimp [figNineTreeX] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by intro v u₁ u₂ h1 h2; dsimp [figNineTreeX] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp at h2a ⊢) ?_
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let v3 : figNineTreeX.verts := ⟨3, by simp [figNineTreeX]⟩
  let v4 : figNineTreeX.verts := ⟨4, by simp [figNineTreeX]⟩
  refine ⟨v4, fun ⟨u, hu⟩ ↦ ?_⟩
  have hu' : u ∈ ({0, 1, 3, 4} : Finset (Fin 9)) := by simpa [figNineTreeX] using hu
  fin_cases u <;> simp at hu'
  · exact (SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj (b := v3)
      (Or.inr (by simp [figNineTreeX, v4, v3]))
      (by intro h; injection h with h'; revert h'; decide))).trans
      (SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj (a := v3)
        (Or.inr (by simp [figNineTreeX, v3]))
        (by intro h; injection h with h'; revert h'; decide)))
  · exact (SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj (b := v3)
      (Or.inr (by simp [figNineTreeX, v4, v3]))
      (by intro h; injection h with h'; revert h'; decide))).trans
      (SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj (a := v3)
        (Or.inr (by simp [figNineTreeX, v3]))
        (by intro h; injection h with h'; revert h'; decide)))
  · exact SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj
      (Or.inr (by simp [figNineTreeX, v4]))
      (by intro h; injection h with h'; revert h'; decide))
  · exact SimpleGraph.Reachable.refl _

/-- `figNineDigraph` is tree-divisible by `figNinePartition`, establishing joint non-vacuity of
`IsTreeDivisibleBy` on a non-trivial 9-vertex 3-part digraph (`Figures 1–3`). -/
theorem figNineDigraph_isTreeDivisibleBy :
    IsTreeDivisibleBy figNineDigraph figNinePartition := by
  intro D hD
  have hmem : D = {0, 1, 3, 4} ∨ D = {6, 7} ∨ D = {2, 5, 8} := by
    simpa [figNinePartition] using hD
  rcases hmem with rfl | rfl | rfl
  · exact ⟨figNineTreeX, figNineTreeX_isSubsetTree⟩
  · refine ⟨figNineTreeY, figNine_isSubsetTree_of_height (by simp [figNineTreeY])
      (fun i ↦ if i = 7 then 0 else 1)
      (by intro a b h; dsimp [figNineTreeY] at h; rcases h with ⟨rfl, rfl⟩; decide)
      (by intro v u₁ u₂ h1 h2; dsimp [figNineTreeY] at h1 h2
          rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨_, rfl⟩; rfl) ?_⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨7, by simp [figNineTreeY]⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    have hu' : u ∈ ({6, 7} : Finset (Fin 9)) := by simpa [figNineTreeY] using hu
    fin_cases u <;> simp at hu'
    · exact SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj
        (Or.inr (by simp [figNineTreeY]))
        (by intro h; injection h with h'; revert h'; decide))
    · exact SimpleGraph.Reachable.refl _
  · refine ⟨figNineTreeZ, figNine_isSubsetTree_of_height (by simp [figNineTreeZ])
      (fun i ↦ if i = 8 then 0 else if i = 5 then 1 else 2)
      (by intro a b h; dsimp [figNineTreeZ] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      (by intro v u₁ u₂ h1 h2; dsimp [figNineTreeZ] at h1 h2
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp at h2a ⊢) ?_⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let v5 : figNineTreeZ.verts := ⟨5, by simp [figNineTreeZ]⟩
    let v8 : figNineTreeZ.verts := ⟨8, by simp [figNineTreeZ]⟩
    refine ⟨v8, fun ⟨u, hu⟩ ↦ ?_⟩
    have hu' : u ∈ ({2, 5, 8} : Finset (Fin 9)) := by simpa [figNineTreeZ] using hu
    fin_cases u <;> simp at hu'
    · exact (SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj (b := v5)
        (Or.inr (by simp [figNineTreeZ, v8, v5]))
        (by intro h; injection h with h'; revert h'; decide))).trans
        (SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj (a := v5)
          (Or.inr (by simp [figNineTreeZ, v5]))
          (by intro h; injection h with h'; revert h'; decide)))
    · exact SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj
        (Or.inr (by simp [figNineTreeZ, v8]))
        (by intro h; injection h with h'; revert h'; decide))
    · exact SimpleGraph.Reachable.refl _

private lemma figNineTreeX_totalWeight : figNineTreeX.totalWeight figNineWeight = 3 := by
  simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
  have hsum_eq :
      (@Finset.filter (Fin 9 × Fin 9)
        (fun p : Fin 9 × Fin 9 ↦ p.1 ∈ Set.univ ∧ figNineTreeX.toDigraph.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ) = {(0, 3), (1, 3), (3, 4)} := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [Finset.mem_filter, figNineTreeX]
  rw [hsum_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [figNineWeight]; norm_num

private lemma figNineTreeXY_totalWeight : figNineTreeXY.totalWeight figNineWeight = 8 := by
  simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
  have hsum_eq :
      (@Finset.filter (Fin 9 × Fin 9)
        (fun p : Fin 9 × Fin 9 ↦ p.1 ∈ Set.univ ∧ figNineTreeXY.toDigraph.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ) = {(4, 1), (1, 3), (0, 3), (3, 6)} := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [Finset.mem_filter, figNineTreeXY]
  rw [hsum_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [figNineWeight]; norm_num

/-- Witness that `(X, Y)` is an arc of `figNineDigraph | figNinePartition` with `λ^•_X ≤ 3` and
`λ_{XY} ≤ 8` (`Splitting.tex` Figure 1, line 385). -/
theorem figNine_splittingDigraph_adj_and_weights :
    let X : figNinePartition.parts := ⟨{0, 1, 3, 4}, by simp [figNinePartition]⟩
    let Y : figNinePartition.parts := ⟨{6, 7}, by simp [figNinePartition]⟩
    (splittingDigraph figNineDigraph figNinePartition).Adj X Y ∧
      subsetTreeWeight figNineDigraph figNineWeight (X.1 : Set (Fin 9)) ≤ (3 : ℝ) ∧
      partitionArcTreeWeight figNineDigraph figNineWeight
        (X.1 : Set (Fin 9)) (Y.1 : Set (Fin 9)) ≤ (8 : ℝ) := by
  intro X Y
  have hXY_tree : figNineTreeXY.IsPartitionArcTree (X.1 : Set (Fin 9)) (Y.1 : Set (Fin 9)) := by
    have hXY_sub :
        figNineTreeXY.IsSubsetTree (({0, 1, 3, 4, 6} : Finset (Fin 9)) : Set (Fin 9)) := by
      refine figNine_isSubsetTree_of_height
        (T := figNineTreeXY) (D := ({0, 1, 3, 4, 6} : Finset (Fin 9)))
        (by simp [figNineTreeXY])
        (fun i ↦ if i = 6 then 0 else if i = 3 then 1 else if i = 1 ∨ i = 0 then 2 else 3)
        (by intro a b h; dsimp [figNineTreeXY] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
        (by intro v u₁ u₂ h1 h2; dsimp [figNineTreeXY] at h1 h2
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;>
            simp at h2a ⊢) ?_
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      let v1 : figNineTreeXY.verts := ⟨1, by simp [figNineTreeXY]⟩
      let v3 : figNineTreeXY.verts := ⟨3, by simp [figNineTreeXY]⟩
      let v6 : figNineTreeXY.verts := ⟨6, by simp [figNineTreeXY]⟩
      refine ⟨v6, fun ⟨u, hu⟩ ↦ ?_⟩
      have hu' : u ∈ ({0, 1, 3, 4, 6} : Finset (Fin 9)) := by simpa [figNineTreeXY] using hu
      fin_cases u <;> simp at hu'
      · exact (SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj (b := v3)
          (Or.inr (by simp [figNineTreeXY, v6, v3]))
          (by intro h; injection h with h'; revert h'; decide))).trans
          (SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj (a := v3)
            (Or.inr (by simp [figNineTreeXY, v3]))
            (by intro h; injection h with h'; revert h'; decide)))
      · exact (SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj (b := v3)
          (Or.inr (by simp [figNineTreeXY, v6, v3]))
          (by intro h; injection h with h'; revert h'; decide))).trans
          (SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj (a := v3)
            (Or.inr (by simp [figNineTreeXY, v3]))
            (by intro h; injection h with h'; revert h'; decide)))
      · exact SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj
          (Or.inr (by simp [figNineTreeXY, v6]))
          (by intro h; injection h with h'; revert h'; decide))
      · exact (SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj (b := v3)
          (Or.inr (by simp [figNineTreeXY, v6, v3]))
          (by intro h; injection h with h'; revert h'; decide))).trans
          ((SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj (a := v3) (b := v1)
            (Or.inr (by simp [figNineTreeXY, v3, v1]))
            (by intro h; injection h with h'; revert h'; decide))).trans
            (SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj (a := v1)
              (Or.inr (by simp [figNineTreeXY, v1]))
              (by intro h; injection h with h'; revert h'; decide))))
      · exact SimpleGraph.Reachable.refl _
    refine ⟨by simp [X, Y], ⟨hXY_sub.2,
      (by intro a ha; fin_cases a <;> simp [figNineTreeXY, X] at ha ⊢),
      ?_, ?_, ?_⟩, ?_⟩
    · refine figNine_isSubsetTree_of_height
        (T := figNineTreeXY.induce (X.1 : Set (Fin 9))) (D := X.1)
        (by ext a; fin_cases a <;> simp [Subdigraph.induce_verts, figNineTreeXY, X])
        (fun i ↦ if i = 3 then 0 else if i = 1 ∨ i = 0 then 1 else 2)
        (by intro a b h
            simp only [Subdigraph.induce_adj, figNineTreeXY, X, Finset.coe_insert,
              Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at h
            rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _, hb⟩
            all_goals first | decide | (exfalso; revert hb; decide))
        (by intro v u₁ u₂ h1 h2
            simp only [Subdigraph.induce_adj, figNineTreeXY, X, Finset.coe_insert,
              Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
            rcases h1 with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _, hb1⟩ <;>
            rcases h2 with ⟨⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩, _, hb2⟩ <;>
            simp at h2a hb1 hb2 ⊢) ?_
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      let v1 : (figNineTreeXY.induce (X.1 : Set (Fin 9))).verts :=
        ⟨1, by simp [Subdigraph.induce_verts, figNineTreeXY, X]⟩
      let v3 : (figNineTreeXY.induce (X.1 : Set (Fin 9))).verts :=
        ⟨3, by simp [Subdigraph.induce_verts, figNineTreeXY, X]⟩
      refine ⟨v3, fun ⟨u, hu⟩ ↦ ?_⟩
      have hu' : u ∈ ({0, 1, 3, 4} : Finset (Fin 9)) := by
        simpa [Subdigraph.induce_verts, figNineTreeXY, X] using hu
      fin_cases u <;> simp at hu'
      · exact SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj
          (Or.inr (by simp [Subdigraph.induce_adj, figNineTreeXY, v3, X]))
          (by intro h; injection h with h'; revert h'; decide))
      · exact SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj
          (Or.inr (by simp [Subdigraph.induce_adj, figNineTreeXY, v3, X]))
          (by intro h; injection h with h'; revert h'; decide))
      · exact SimpleGraph.Reachable.refl _
      · exact (SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj (b := v1)
          (Or.inr (by simp [Subdigraph.induce_adj, figNineTreeXY, v3, v1, X]))
          (by intro h; injection h with h'; revert h'; decide))).trans
          (SimpleGraph.Adj.reachable (figNine_toSimpleGraph_adj (a := v1)
            (Or.inr (by simp [Subdigraph.induce_adj, figNineTreeXY, v1, X]))
            (by intro h; injection h with h'; revert h'; decide)))
    · have hdiff : figNineTreeXY.verts \ (X.1 : Set (Fin 9)) = {6} := by
        ext a; fin_cases a <;> simp [figNineTreeXY, X]
      rw [hdiff, Set.ncard_singleton]
    · intro x hx
      simp only [figNineTreeXY, X, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨3, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨6, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
      · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · intro a ha
      simp only [Set.mem_sdiff, figNineTreeXY, X, Y, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      rcases ha with ⟨rfl | rfl | rfl | rfl | rfl, hnot⟩ <;> simp_all
  refine ⟨⟨by intro h; injection h with h'; revert h'; decide, figNineTreeXY, hXY_tree⟩, ?_, ?_⟩
  · exact (subsetTreeWeight_le_of_mem figNineTreeX_isSubsetTree).trans
      (by rw [figNineTreeX_totalWeight])
  · exact (partitionArcTreeWeight_le_of_mem hXY_tree).trans
      (by rw [figNineTreeXY_totalWeight])

end FiguresOneToThreeWitness

end Papers.arxiv_2507_11909
