module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Arnau, A. González Cortés, E. A. Sánchez
   Pérez, S. Sanjuan, "Metric spaces of walks and Lipschitz duality on graphs", arXiv:2508.19709
   (v1), https://arxiv.org/abs/2508.19709v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19709.ExtensionsAndExamples

/-!
# Illustrative 10-Vertex Graph Walk Clustering Example

This module formalizes the concrete $10$-vertex graph clustering example of Section 5
(`arXivMetWalks.tex`, lines 950–1187) of R. Arnau, A. González Cortés, E. A. Sánchez Pérez, and
S. Sanjuan, *Metric spaces of walks and Lipschitz duality on graphs* (`arXiv:2508.19709v1`).

## Main declarations

- `Papers.arxiv_2508_19709.exampleGraph` and `Papers.arxiv_2508_19709.exampleGraph_connected`:
  the $10$-vertex, $15$-edge connected undirected graph (`Fin 10`, with `0` for $v_1$ and `9` for
  $v_{10}$).
- `Papers.arxiv_2508_19709.exampleWalk1`, `exampleWalk2`, `exampleWalk3` and
  `Papers.arxiv_2508_19709.exploredVertices_exampleExploredWalks`: the three explored walks
  $w_1, w_2, w_3$, proof that each is eventually constant at $v_{10}$, and exact identification of
  `exploredVertices {exampleWalk1, exampleWalk2, exampleWalk3}` with `exampleExploredSet`.
- `Papers.arxiv_2508_19709.examplePhi0`, `Papers.arxiv_2508_19709.examplePhiHat`,
  `Papers.arxiv_2508_19709.examplePhiHat_norm_eq_one`, and
  `Papers.arxiv_2508_19709.examplePhiHat_values`: preliminary $1$-Lipschitz evaluation
  $\varphi_0(v) = d(v, v_{10}) - 3$ on `exampleExploredSet`, its unit-norm McShane–Whitney mean
  extension $\widehat{\varphi} \in B_{E(G)}$, and exact values on all $10$ vertices.
- `Papers.arxiv_2508_19709.example_v6_whitney_value`: verification that at $v_6$ (`5`),
  adjacency to $v_{10}$ (`9`) gives $f^W(v_6) = -2$ and $\widehat{\varphi}(v_6) = -2$ (rather than
  $-1$ and $-3/2$ as written in `arXivMetWalks.tex` lines 1088–1090).
- `Papers.arxiv_2508_19709.exampleWalk4`, `exampleWalk5`, `exampleWalk6`,
  `Papers.arxiv_2508_19709.exampleProximity`, `Papers.arxiv_2508_19709.exampleProximity_table`,
  and `Papers.arxiv_2508_19709.tenVertexExample_nonvacuous`: unexplored walks, exact rational
  proximity table, cluster memberships $w_4 \in C_{w_1}$, $w_5 \in C_{w_2}$, $w_6 \in C_{w_3}$, and
  non-vacuity witness.
-/

public section

namespace Papers.arxiv_2508_19709

open Filter Function Metric Set Topology
open scoped NNReal BigOperators

/-! ### 10-Vertex Graph $G$ and Shortest-Path Distances -/

section GraphAndDistances

/-- Boolean adjacency relation for the 10-vertex undirected graph $G$ of Section 5
(`arXivMetWalks.tex` lines 959–986), indexed by `Fin 10` (`0..9` corresponding to
$v_1 \dots v_{10}$) with 15 undirected edges. -/
@[expose]
def exampleAdjB (u v : Fin 10) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 0 && v == 2) || (u == 2 && v == 0) ||
  (u == 1 && v == 3) || (u == 3 && v == 1) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 1 && v == 4) || (u == 4 && v == 1) ||
  (u == 3 && v == 5) || (u == 5 && v == 3) ||
  (u == 3 && v == 8) || (u == 8 && v == 3) ||
  (u == 4 && v == 8) || (u == 8 && v == 4) ||
  (u == 5 && v == 7) || (u == 7 && v == 5) ||
  (u == 4 && v == 6) || (u == 6 && v == 4) ||
  (u == 6 && v == 8) || (u == 8 && v == 6) ||
  (u == 2 && v == 7) || (u == 7 && v == 2) ||
  (u == 5 && v == 9) || (u == 9 && v == 5) ||
  (u == 8 && v == 9) || (u == 9 && v == 8) ||
  (u == 7 && v == 9) || (u == 9 && v == 7)

/-- The 10-vertex undirected graph $G$ of Section 5 (`arXivMetWalks.tex` lines 959–986). -/
@[expose]
def exampleGraph : SimpleGraph (Fin 10) where
  Adj u v := exampleAdjB u v = true
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

instance instDecidableRelExampleGraphAdj : DecidableRel exampleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (exampleAdjB u v = true))

theorem exampleGraph_connected : exampleGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  suffices h0 : ∀ x : Fin 10, exampleGraph.Reachable 0 x from
    (h0 u).symm.trans (h0 v)
  intro x
  fin_cases x
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (u := 0) (v := 2) (by decide) |>.trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact SimpleGraph.Adj.reachable (u := 0) (v := 1) (by decide) |>.trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact (SimpleGraph.Adj.reachable (u := 0) (v := 2) (by decide) |>.trans
      (SimpleGraph.Adj.reachable (u := 2) (v := 3) (by decide))) |>.trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact (SimpleGraph.Adj.reachable (u := 0) (v := 1) (by decide) |>.trans
      (SimpleGraph.Adj.reachable (u := 1) (v := 4) (by decide))) |>.trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact SimpleGraph.Adj.reachable (u := 0) (v := 2) (by decide) |>.trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact (SimpleGraph.Adj.reachable (u := 0) (v := 1) (by decide) |>.trans
      (SimpleGraph.Adj.reachable (u := 1) (v := 4) (by decide))) |>.trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact (SimpleGraph.Adj.reachable (u := 0) (v := 2) (by decide) |>.trans
      (SimpleGraph.Adj.reachable (u := 2) (v := 7) (by decide))) |>.trans
      (SimpleGraph.Adj.reachable (by decide))

private theorem exampleGraph_dist_le_of_path :
    ∀ (u v : Fin 10) (k : ℕ),
      (∃ p : exampleGraph.Walk u v, p.length ≤ k) → exampleGraph.dist u v ≤ k
  | _, _, _, ⟨p, hp⟩ => (SimpleGraph.dist_le p).trans hp

private theorem exampleGraph_dist_ge_of_not_adj {u v : Fin 10} (hne : u ≠ v)
    (hnadj : ¬ exampleGraph.Adj u v) : 2 ≤ exampleGraph.dist u v := by
  by_contra hlt
  push Not at hlt
  have h01 : exampleGraph.dist u v = 0 ∨ exampleGraph.dist u v = 1 := by omega
  rcases h01 with h0 | h1
  · exact hne (exampleGraph_connected.dist_eq_zero_iff.mp h0)
  · exact hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)

private theorem exampleGraph_dist_ge_three {u v : Fin 10} (hne : u ≠ v)
    (hnadj : ¬ exampleGraph.Adj u v)
    (hno2 : ∀ w : Fin 10, ¬ (exampleGraph.Adj u w ∧ exampleGraph.Adj w v)) :
    3 ≤ exampleGraph.dist u v := by
  by_contra hlt
  push Not at hlt
  have hge2 := exampleGraph_dist_ge_of_not_adj hne hnadj
  have hd2 : exampleGraph.dist u v = 2 := by omega
  obtain ⟨p, hp_len⟩ := exampleGraph_connected.exists_walk_length_eq_dist u v
  rw [hd2] at hp_len
  rcases p with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · simp at hp_len
  · simp at hp_len
  · exact hno2 _ ⟨h1, h2⟩
  · simp at hp_len

theorem exampleGraph_dist_to_9 :
    exampleGraph.dist 0 9 = 3 ∧
    exampleGraph.dist 1 9 = 3 ∧
    exampleGraph.dist 2 9 = 2 ∧
    exampleGraph.dist 3 9 = 2 ∧
    exampleGraph.dist 4 9 = 2 ∧
    exampleGraph.dist 5 9 = 1 ∧
    exampleGraph.dist 6 9 = 2 ∧
    exampleGraph.dist 7 9 = 1 ∧
    exampleGraph.dist 8 9 = 1 ∧
    exampleGraph.dist 9 9 = 0 := by
  have hd59 : exampleGraph.dist 5 9 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd79 : exampleGraph.dist 7 9 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd89 : exampleGraph.dist 8 9 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd29 : exampleGraph.dist 2 9 = 2 := le_antisymm
    (exampleGraph_dist_le_of_path 2 9 2
      ⟨.cons (v := 7) (by decide) (.cons (by decide) .nil), le_rfl⟩)
    (exampleGraph_dist_ge_of_not_adj (by decide) (by decide))
  have hd39 : exampleGraph.dist 3 9 = 2 := le_antisymm
    (exampleGraph_dist_le_of_path 3 9 2
      ⟨.cons (v := 5) (by decide) (.cons (by decide) .nil), le_rfl⟩)
    (exampleGraph_dist_ge_of_not_adj (by decide) (by decide))
  have hd49 : exampleGraph.dist 4 9 = 2 := le_antisymm
    (exampleGraph_dist_le_of_path 4 9 2
      ⟨.cons (v := 8) (by decide) (.cons (by decide) .nil), le_rfl⟩)
    (exampleGraph_dist_ge_of_not_adj (by decide) (by decide))
  have hd69 : exampleGraph.dist 6 9 = 2 := le_antisymm
    (exampleGraph_dist_le_of_path 6 9 2
      ⟨.cons (v := 8) (by decide) (.cons (by decide) .nil), le_rfl⟩)
    (exampleGraph_dist_ge_of_not_adj (by decide) (by decide))
  have hd09 : exampleGraph.dist 0 9 = 3 := le_antisymm
    (exampleGraph_dist_le_of_path 0 9 3
      ⟨.cons (v := 2) (by decide) (.cons (v := 7) (by decide) (.cons (by decide) .nil)), le_rfl⟩)
    (exampleGraph_dist_ge_three (by decide) (by decide) (by decide))
  have hd19 : exampleGraph.dist 1 9 = 3 := le_antisymm
    (exampleGraph_dist_le_of_path 1 9 3
      ⟨.cons (v := 3) (by decide) (.cons (v := 5) (by decide) (.cons (by decide) .nil)), le_rfl⟩)
    (exampleGraph_dist_ge_three (by decide) (by decide) (by decide))
  exact ⟨hd09, hd19, hd29, hd39, hd49, hd59, hd69, hd79, hd89, by simp⟩

theorem exampleGraph_dist_from_5 :
    exampleGraph.dist 5 0 = 3 ∧
    exampleGraph.dist 5 1 = 2 ∧
    exampleGraph.dist 5 2 = 2 ∧
    exampleGraph.dist 5 3 = 1 ∧
    exampleGraph.dist 5 4 = 3 ∧
    exampleGraph.dist 5 7 = 1 ∧
    exampleGraph.dist 5 8 = 2 ∧
    exampleGraph.dist 5 9 = 1 := by
  have hd53 : exampleGraph.dist 5 3 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd57 : exampleGraph.dist 5 7 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd59 : exampleGraph.dist 5 9 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd51 : exampleGraph.dist 5 1 = 2 := le_antisymm
    (exampleGraph_dist_le_of_path 5 1 2
      ⟨.cons (v := 3) (by decide) (.cons (by decide) .nil), le_rfl⟩)
    (exampleGraph_dist_ge_of_not_adj (by decide) (by decide))
  have hd52 : exampleGraph.dist 5 2 = 2 := le_antisymm
    (exampleGraph_dist_le_of_path 5 2 2
      ⟨.cons (v := 3) (by decide) (.cons (by decide) .nil), le_rfl⟩)
    (exampleGraph_dist_ge_of_not_adj (by decide) (by decide))
  have hd58 : exampleGraph.dist 5 8 = 2 := le_antisymm
    (exampleGraph_dist_le_of_path 5 8 2
      ⟨.cons (v := 3) (by decide) (.cons (by decide) .nil), le_rfl⟩)
    (exampleGraph_dist_ge_of_not_adj (by decide) (by decide))
  have hd50 : exampleGraph.dist 5 0 = 3 := le_antisymm
    (exampleGraph_dist_le_of_path 5 0 3
      ⟨.cons (v := 3) (by decide) (.cons (v := 1) (by decide) (.cons (by decide) .nil)), le_rfl⟩)
    (exampleGraph_dist_ge_three (by decide) (by decide) (by decide))
  have hd54 : exampleGraph.dist 5 4 = 3 := le_antisymm
    (exampleGraph_dist_le_of_path 5 4 3
      ⟨.cons (v := 3) (by decide) (.cons (v := 1) (by decide) (.cons (by decide) .nil)), le_rfl⟩)
    (exampleGraph_dist_ge_three (by decide) (by decide) (by decide))
  exact ⟨hd50, hd51, hd52, hd53, hd54, hd57, hd58, hd59⟩

theorem exampleGraph_dist_from_6 :
    exampleGraph.dist 6 0 = 3 ∧
    exampleGraph.dist 6 1 = 2 ∧
    exampleGraph.dist 6 2 = 3 ∧
    exampleGraph.dist 6 3 = 2 ∧
    exampleGraph.dist 6 4 = 1 ∧
    exampleGraph.dist 6 7 = 3 ∧
    exampleGraph.dist 6 8 = 1 ∧
    exampleGraph.dist 6 9 = 2 := by
  have hd64 : exampleGraph.dist 6 4 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd68 : exampleGraph.dist 6 8 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd61 : exampleGraph.dist 6 1 = 2 := le_antisymm
    (exampleGraph_dist_le_of_path 6 1 2
      ⟨.cons (v := 4) (by decide) (.cons (by decide) .nil), le_rfl⟩)
    (exampleGraph_dist_ge_of_not_adj (by decide) (by decide))
  have hd63 : exampleGraph.dist 6 3 = 2 := le_antisymm
    (exampleGraph_dist_le_of_path 6 3 2
      ⟨.cons (v := 8) (by decide) (.cons (by decide) .nil), le_rfl⟩)
    (exampleGraph_dist_ge_of_not_adj (by decide) (by decide))
  have hd69 : exampleGraph.dist 6 9 = 2 := le_antisymm
    (exampleGraph_dist_le_of_path 6 9 2
      ⟨.cons (v := 8) (by decide) (.cons (by decide) .nil), le_rfl⟩)
    (exampleGraph_dist_ge_of_not_adj (by decide) (by decide))
  have hd60 : exampleGraph.dist 6 0 = 3 := le_antisymm
    (exampleGraph_dist_le_of_path 6 0 3
      ⟨.cons (v := 4) (by decide) (.cons (v := 1) (by decide) (.cons (by decide) .nil)), le_rfl⟩)
    (exampleGraph_dist_ge_three (by decide) (by decide) (by decide))
  have hd62 : exampleGraph.dist 6 2 = 3 := le_antisymm
    (exampleGraph_dist_le_of_path 6 2 3
      ⟨.cons (v := 8) (by decide) (.cons (v := 3) (by decide) (.cons (by decide) .nil)), le_rfl⟩)
    (exampleGraph_dist_ge_three (by decide) (by decide) (by decide))
  have hd67 : exampleGraph.dist 6 7 = 3 := le_antisymm
    (exampleGraph_dist_le_of_path 6 7 3
      ⟨.cons (v := 8) (by decide) (.cons (v := 9) (by decide) (.cons (by decide) .nil)), le_rfl⟩)
    (exampleGraph_dist_ge_three (by decide) (by decide) (by decide))
  exact ⟨hd60, hd61, hd62, hd63, hd64, hd67, hd68, hd69⟩

end GraphAndDistances

instance instFactExampleGraphConnected : Fact exampleGraph.Connected :=
  ⟨exampleGraph_connected⟩

/-! ### Explored Walks, Preliminary Evaluation $\varphi_0$, and Extension $\widehat{\varphi}$ -/

section ExploredWalksAndExtension

/-- Explored walk $w_1 = (v_1, v_2, v_5, v_9, v_{10}, v_{10}, \dots)$ (line 997). -/
@[expose]
def exampleWalk1 : GraphWalk exampleGraph where
  toFun
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 8
    | _ + 4 => 9
  step' i := by
    rcases i with _ | _ | _ | _ | k
    · left; decide
    · left; decide
    · left; decide
    · left; decide
    · right; rfl

/-- Explored walk $w_2 = (v_1, v_3, v_4, v_9, v_{10}, v_{10}, \dots)$ (line 998). -/
@[expose]
def exampleWalk2 : GraphWalk exampleGraph where
  toFun
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 8
    | _ + 4 => 9
  step' i := by
    rcases i with _ | _ | _ | _ | k
    · left; decide
    · left; decide
    · left; decide
    · left; decide
    · right; rfl

/-- Explored walk $w_3 = (v_1, v_3, v_8, v_{10}, v_{10}, \dots)$ (line 999). -/
@[expose]
def exampleWalk3 : GraphWalk exampleGraph where
  toFun
    | 0 => 0
    | 1 => 2
    | 2 => 7
    | _ + 3 => 9
  step' i := by
    rcases i with _ | _ | _ | k
    · left; decide
    · left; decide
    · left; decide
    · right; rfl

theorem exampleWalks_eventuallyConstant :
    IsEventuallyConstantWalk exampleWalk1 ∧
    IsEventuallyConstantWalk exampleWalk2 ∧
    IsEventuallyConstantWalk exampleWalk3 :=
  ⟨(isEventuallyConstantWalk_iff_exists_eq _).mpr
      ⟨4, 9, fun n hn ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_comm]; rfl⟩,
   (isEventuallyConstantWalk_iff_exists_eq _).mpr
      ⟨4, 9, fun n hn ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_comm]; rfl⟩,
   (isEventuallyConstantWalk_iff_exists_eq _).mpr
      ⟨3, 9, fun n hn ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_comm]; rfl⟩⟩

/-- The set of explored vertices
$V_{\text{explored}} = \{v_1, v_2, v_3, v_4, v_5, v_8, v_9, v_{10}\}$
(indices `0, 1, 2, 3, 4, 7, 8, 9`, excluding $v_6$ (`5`) and $v_7$ (`6`), line 1062). -/
@[expose]
def exampleExploredSet : Set (Fin 10) :=
  { x : Fin 10 | x ≠ 5 ∧ x ≠ 6 }

instance instDecidablePredExampleExploredSet : DecidablePred (· ∈ exampleExploredSet) :=
  fun x ↦ inferInstanceAs (Decidable (x ≠ 5 ∧ x ≠ 6))

/-- Exact equality between `exploredVertices {w₁, w₂, w₃}` and `exampleExploredSet`
(line 1062). -/
theorem exploredVertices_exampleExploredWalks :
    exploredVertices ({exampleWalk1, exampleWalk2, exampleWalk3} :
      Set (GraphWalk exampleGraph)) = exampleExploredSet := by
  ext x
  simp only [mem_exploredVertices_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    exampleExploredSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, i, rfl | rfl | rfl, rfl⟩
    · rcases i with _ | _ | _ | _ | k <;> simp [exampleWalk1]
    · rcases i with _ | _ | _ | _ | k <;> simp [exampleWalk2]
    · rcases i with _ | _ | _ | k <;> simp [exampleWalk3]
  · intro hx
    fin_cases x
    · exact ⟨exampleWalk1, 0, Or.inl rfl, rfl⟩
    · exact ⟨exampleWalk1, 1, Or.inl rfl, rfl⟩
    · exact ⟨exampleWalk2, 1, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨exampleWalk2, 2, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨exampleWalk1, 2, Or.inl rfl, rfl⟩
    · exact absurd hx (by decide)
    · exact absurd hx (by decide)
    · exact ⟨exampleWalk3, 2, Or.inr (Or.inr rfl), rfl⟩
    · exact ⟨exampleWalk1, 3, Or.inl rfl, rfl⟩
    · exact ⟨exampleWalk1, 4, Or.inl rfl, rfl⟩

/-- Preliminary $1$-Lipschitz evaluation $\varphi_0(v) = d(v, v_{10}) - 3$ on $V_{\text{explored}}$
(line 1065). -/
@[expose]
noncomputable def examplePhi0 (u : exampleExploredSet) : ℝ :=
  (exampleGraph.dist u.1 9 : ℝ) - 3

theorem examplePhi0_lipschitz : ∀ u w : exampleExploredSet,
    |examplePhi0 u - examplePhi0 w| ≤ (exampleGraph.dist u.1 w.1 : ℝ) := by
  intro u w
  simp only [examplePhi0, sub_sub_sub_cancel_right, abs_le]
  constructor
  · have htri : (exampleGraph.dist w.1 9 : ℝ) ≤
        (exampleGraph.dist u.1 w.1 : ℝ) + (exampleGraph.dist u.1 9 : ℝ) := by
      rw [SimpleGraph.dist_comm (u := u.1) (v := w.1)]
      exact_mod_cast exampleGraph_connected.dist_triangle (u := w.1) (v := u.1) (w := 9)
    linarith
  · have htri : (exampleGraph.dist u.1 9 : ℝ) ≤
        (exampleGraph.dist u.1 w.1 : ℝ) + (exampleGraph.dist w.1 9 : ℝ) := by
      exact_mod_cast exampleGraph_connected.dist_triangle (u := u.1) (v := w.1) (w := 9)
    linarith

theorem examplePhi0_base : examplePhi0 ⟨0, by decide⟩ = 0 := by
  simp [examplePhi0, exampleGraph_dist_to_9.1]

/-- The mean McShane–Whitney extension
$\widehat{\varphi}(v) = \frac{1}{2}(f_M(v) + f_W(v)) \in E(G)$ (line 1080). -/
@[expose]
noncomputable def examplePhiHat : GraphEval exampleGraph (0 : Fin 10) :=
  mcShaneWhitneyEval (by decide : (0 : Fin 10) ∈ exampleExploredSet)
    examplePhi0_lipschitz examplePhi0_base (α := (1 / 2 : ℝ)) (by norm_num) (by norm_num)

theorem examplePhiHat_norm_eq_one : ‖examplePhiHat‖ = 1 :=
  norm_mcShaneWhitneyEval_eq_one
    (by decide : (0 : Fin 10) ∈ exampleExploredSet)
    examplePhi0_lipschitz examplePhi0_base (α := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide)
    (by simp [examplePhi0, exampleGraph_dist_to_9.1])

private theorem ciSup_exampleExplored_eq_max (f : exampleExploredSet → ℝ) :
    (⨆ u : exampleExploredSet, f u) =
      max (max (max (f ⟨0, by decide⟩) (f ⟨1, by decide⟩))
               (max (f ⟨2, by decide⟩) (f ⟨3, by decide⟩)))
          (max (max (f ⟨4, by decide⟩) (f ⟨7, by decide⟩))
               (max (f ⟨8, by decide⟩) (f ⟨9, by decide⟩))) := by
  have : Nonempty exampleExploredSet := ⟨⟨0, by decide⟩⟩
  have hbdd : BddAbove (Set.range f) := Set.Finite.bddAbove (Set.finite_range f)
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun ⟨x, hx⟩ ↦ ?_
    simp only [exampleExploredSet, Set.mem_ofPred_eq] at hx
    fin_cases x
    all_goals first
      | exact absurd hx (by decide)
      | simp [le_max_iff]
  · repeat' apply max_le
    all_goals exact le_ciSup hbdd _

private theorem ciInf_exampleExplored_eq_min (f : exampleExploredSet → ℝ) :
    (⨅ u : exampleExploredSet, f u) =
      min (min (min (f ⟨0, by decide⟩) (f ⟨1, by decide⟩))
               (min (f ⟨2, by decide⟩) (f ⟨3, by decide⟩)))
          (min (min (f ⟨4, by decide⟩) (f ⟨7, by decide⟩))
               (min (f ⟨8, by decide⟩) (f ⟨9, by decide⟩))) := by
  have : Nonempty exampleExploredSet := ⟨⟨0, by decide⟩⟩
  have hbdd : BddBelow (Set.range f) := Set.Finite.bddBelow (Set.finite_range f)
  refine le_antisymm ?_ ?_
  · repeat' apply le_min
    all_goals exact ciInf_le hbdd _
  · refine le_ciInf fun ⟨x, hx⟩ ↦ ?_
    simp only [exampleExploredSet, Set.mem_ofPred_eq] at hx
    fin_cases x
    all_goals first
      | exact absurd hx (by decide)
      | simp [min_le_iff]

/-- Exact values of $\widehat{\varphi}$ on all 10 vertices of `exampleGraph` (lines 1071–1092). -/
theorem examplePhiHat_values :
    examplePhiHat (.ofVert 0) = 0 ∧
    examplePhiHat (.ofVert 1) = 0 ∧
    examplePhiHat (.ofVert 2) = -1 ∧
    examplePhiHat (.ofVert 3) = -1 ∧
    examplePhiHat (.ofVert 4) = -1 ∧
    examplePhiHat (.ofVert 5) = -2 ∧
    examplePhiHat (.ofVert 6) = -(3 / 2 : ℝ) ∧
    examplePhiHat (.ofVert 7) = -2 ∧
    examplePhiHat (.ofVert 8) = -2 ∧
    examplePhiHat (.ofVert 9) = -3 := by
  have hd9 := exampleGraph_dist_to_9
  have hd5 := exampleGraph_dist_from_5
  have hd6 := exampleGraph_dist_from_6
  have hexpl : ∀ u : exampleExploredSet, examplePhiHat (.ofVert u.1) = examplePhi0 u := fun u ↦ by
    rw [examplePhiHat, mcShaneWhitneyEval_apply]
    exact graphMcShaneWhitneyExt_eq_on examplePhi0_lipschitz (1 / 2 : ℝ) u
  have hv0 : examplePhiHat (.ofVert 0) = 0 := by simp [examplePhiHat]
  have hv1 : examplePhiHat (.ofVert 1) = 0 := by
    rw [hexpl ⟨1, by decide⟩]; simp [examplePhi0, hd9.2.1]
  have hv2 : examplePhiHat (.ofVert 2) = -1 := by
    rw [hexpl ⟨2, by decide⟩]; simp only [examplePhi0, hd9.2.2.1]; norm_num
  have hv3 : examplePhiHat (.ofVert 3) = -1 := by
    rw [hexpl ⟨3, by decide⟩]; simp only [examplePhi0, hd9.2.2.2.1]; norm_num
  have hv4 : examplePhiHat (.ofVert 4) = -1 := by
    rw [hexpl ⟨4, by decide⟩]; simp only [examplePhi0, hd9.2.2.2.2.1]; norm_num
  have hv7 : examplePhiHat (.ofVert 7) = -2 := by
    rw [hexpl ⟨7, by decide⟩]; simp only [examplePhi0, hd9.2.2.2.2.2.2.2.1]; norm_num
  have hv8 : examplePhiHat (.ofVert 8) = -2 := by
    rw [hexpl ⟨8, by decide⟩]; simp only [examplePhi0, hd9.2.2.2.2.2.2.2.2.1]; norm_num
  have hv9 : examplePhiHat (.ofVert 9) = -3 := by
    rw [hexpl ⟨9, by decide⟩]; simp [examplePhi0]
  have hfM5 : graphMcShaneExt exampleGraph exampleExploredSet examplePhi0 5 = -2 := by
    rw [graphMcShaneExt_eq_iSup, ciSup_exampleExplored_eq_max]
    simp only [examplePhi0, hd5.1, hd5.2.1, hd5.2.2.1, hd5.2.2.2.1, hd5.2.2.2.2.1,
      hd5.2.2.2.2.2.1, hd5.2.2.2.2.2.2.1, hd5.2.2.2.2.2.2.2,
      hd9.1, hd9.2.1, hd9.2.2.1, hd9.2.2.2.1, hd9.2.2.2.2.1,
      hd9.2.2.2.2.2.2.2.1, hd9.2.2.2.2.2.2.2.2.1, hd9.2.2.2.2.2.2.2.2.2]
    norm_num
  have hfW5 : graphWhitneyExt exampleGraph exampleExploredSet examplePhi0 5 = -2 := by
    rw [graphWhitneyExt_eq_iInf, ciInf_exampleExplored_eq_min]
    simp only [examplePhi0, hd5.1, hd5.2.1, hd5.2.2.1, hd5.2.2.2.1, hd5.2.2.2.2.1,
      hd5.2.2.2.2.2.1, hd5.2.2.2.2.2.2.1, hd5.2.2.2.2.2.2.2,
      hd9.1, hd9.2.1, hd9.2.2.1, hd9.2.2.2.1, hd9.2.2.2.2.1,
      hd9.2.2.2.2.2.2.2.1, hd9.2.2.2.2.2.2.2.2.1, hd9.2.2.2.2.2.2.2.2.2]
    norm_num
  have hv5 : examplePhiHat (.ofVert 5) = -2 := by
    rw [examplePhiHat, mcShaneWhitneyEval_apply, graphMcShaneWhitneyExt_def, hfM5, hfW5]
    norm_num
  have hfM6 : graphMcShaneExt exampleGraph exampleExploredSet examplePhi0 6 = -2 := by
    rw [graphMcShaneExt_eq_iSup, ciSup_exampleExplored_eq_max]
    simp only [examplePhi0, hd6.1, hd6.2.1, hd6.2.2.1, hd6.2.2.2.1, hd6.2.2.2.2.1,
      hd6.2.2.2.2.2.1, hd6.2.2.2.2.2.2.1, hd6.2.2.2.2.2.2.2,
      hd9.1, hd9.2.1, hd9.2.2.1, hd9.2.2.2.1, hd9.2.2.2.2.1,
      hd9.2.2.2.2.2.2.2.1, hd9.2.2.2.2.2.2.2.2.1, hd9.2.2.2.2.2.2.2.2.2]
    norm_num
  have hfW6 : graphWhitneyExt exampleGraph exampleExploredSet examplePhi0 6 = -1 := by
    rw [graphWhitneyExt_eq_iInf, ciInf_exampleExplored_eq_min]
    simp only [examplePhi0, hd6.1, hd6.2.1, hd6.2.2.1, hd6.2.2.2.1, hd6.2.2.2.2.1,
      hd6.2.2.2.2.2.1, hd6.2.2.2.2.2.2.1, hd6.2.2.2.2.2.2.2,
      hd9.1, hd9.2.1, hd9.2.2.1, hd9.2.2.2.1, hd9.2.2.2.2.1,
      hd9.2.2.2.2.2.2.2.1, hd9.2.2.2.2.2.2.2.2.1, hd9.2.2.2.2.2.2.2.2.2]
    norm_num
  have hv6 : examplePhiHat (.ofVert 6) = -(3 / 2 : ℝ) := by
    rw [examplePhiHat, mcShaneWhitneyEval_apply, graphMcShaneWhitneyExt_def, hfM6, hfW6]
    norm_num
  exact ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9⟩

/-- **Source note (`arXivMetWalks.tex`, Section 5, lines 1088–1090)**: on the 10-vertex graph,
$v_6$ (index `5`) is adjacent to $v_{10}$ (index `9`) with $\varphi_0(v_{10}) = -3$, so the true
Whitney extension value at $v_6$ is $f^W(v_6) = -2$ (not $-1$) and the true mean extension value
is $\widehat{\varphi}(v_6) = -2$ (not $-3/2$). -/
theorem example_v6_whitney_value :
    graphWhitneyExt exampleGraph exampleExploredSet examplePhi0 5 = -2 ∧
    graphWhitneyExt exampleGraph exampleExploredSet examplePhi0 5 ≠ -1 ∧
    examplePhiHat (.ofVert 5) = -2 ∧
    examplePhiHat (.ofVert 5) ≠ -(3 / 2 : ℝ) := by
  have hd9 := exampleGraph_dist_to_9
  have hd5 := exampleGraph_dist_from_5
  have hfW5 : graphWhitneyExt exampleGraph exampleExploredSet examplePhi0 5 = -2 := by
    rw [graphWhitneyExt_eq_iInf, ciInf_exampleExplored_eq_min]
    simp only [examplePhi0, hd5.1, hd5.2.1, hd5.2.2.1, hd5.2.2.2.1, hd5.2.2.2.2.1,
      hd5.2.2.2.2.2.1, hd5.2.2.2.2.2.2.1, hd5.2.2.2.2.2.2.2,
      hd9.1, hd9.2.1, hd9.2.2.1, hd9.2.2.2.1, hd9.2.2.2.2.1,
      hd9.2.2.2.2.2.2.2.1, hd9.2.2.2.2.2.2.2.2.1, hd9.2.2.2.2.2.2.2.2.2]
    norm_num
  have hv5 := examplePhiHat_values.2.2.2.2.2.1
  exact ⟨hfW5, by rw [hfW5]; norm_num, hv5, by rw [hv5]; norm_num⟩

end ExploredWalksAndExtension

/-! ### Unexplored Walks, Exact Rational Proximity Table, and Clustering -/

section UnexploredWalksAndTable

/-- Unexplored walk $w_4 = (v_1, v_2, v_5, v_7, v_9, v_{10}, v_{10}, \dots)$ (line 1108). -/
@[expose]
def exampleWalk4 : GraphWalk exampleGraph where
  toFun
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 6
    | 4 => 8
    | _ + 5 => 9
  step' i := by
    rcases i with _ | _ | _ | _ | _ | k
    · left; decide
    · left; decide
    · left; decide
    · left; decide
    · left; decide
    · right; rfl

/-- Unexplored walk $w_5 = (v_1, v_3, v_4, v_6, v_{10}, v_{10}, \dots)$ (line 1109). -/
@[expose]
def exampleWalk5 : GraphWalk exampleGraph where
  toFun
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 5
    | _ + 4 => 9
  step' i := by
    rcases i with _ | _ | _ | _ | k
    · left; decide
    · left; decide
    · left; decide
    · left; decide
    · right; rfl

/-- Unexplored walk $w_6 = (v_1, v_3, v_8, v_6, v_{10}, v_{10}, \dots)$ (line 1110). -/
@[expose]
def exampleWalk6 : GraphWalk exampleGraph where
  toFun
    | 0 => 0
    | 1 => 2
    | 2 => 7
    | 3 => 5
    | _ + 4 => 9
  step' i := by
    rcases i with _ | _ | _ | _ | k
    · left; decide
    · left; decide
    · left; decide
    · left; decide
    · right; rfl

/-- The proximity function
$P(w^1, w^2) = \sum_{i=1}^\infty 2^{-i} |\widehat{\varphi}(w^1(i)) - \widehat{\varphi}(w^2(i))|$
of Section 5 (line 1097) with $\tau_i = 2^{-(i+1)}$ and $s_i = 1$. -/
@[expose]
noncomputable def exampleProximity :
    GraphWalk exampleGraph → GraphWalk exampleGraph → Set ℕ → ℝ :=
  avgProximity WeightSeq.geometricTwo (fun _ ↦ 1) examplePhiHat

private theorem exampleProximity_univ_of_eq_after_five (u w : GraphWalk exampleGraph)
    (h5 : ∀ k : ℕ, u (k + 5) = w (k + 5)) :
    exampleProximity u w Set.univ =
      (1 / 2 : ℝ) * |examplePhiHat (.ofVert (u 0)) - examplePhiHat (.ofVert (w 0))| +
      (1 / 4 : ℝ) * |examplePhiHat (.ofVert (u 1)) - examplePhiHat (.ofVert (w 1))| +
      (1 / 8 : ℝ) * |examplePhiHat (.ofVert (u 2)) - examplePhiHat (.ofVert (w 2))| +
      (1 / 16 : ℝ) * |examplePhiHat (.ofVert (u 3)) - examplePhiHat (.ofVert (w 3))| +
      (1 / 32 : ℝ) * |examplePhiHat (.ofVert (u 4)) - examplePhiHat (.ofVert (w 4))| := by
  classical
  rw [exampleProximity, avgProximity_def]
  refine (tsum_eq_sum (s := Finset.range 5) fun i hi ↦ ?_).trans ?_
  · simp only [Finset.mem_range, not_lt] at hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm]
    simp [h5 k]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Set.mem_univ, ↓reduceIte, mul_one, WeightSeq.geometricTwo_apply]
    norm_num

/-- **Section 5 Proximity Table & Clustering Result (lines 1171–1187)**: exact rational
proximity distances between $(w_4, w_5, w_6)$ and $(w_1, w_2, w_3)$ on the 10-vertex graph,
establishing the cluster assignments $w_4 \in C_{w_1}$, $w_5 \in C_{w_2}$, and $w_6 \in C_{w_3}$. -/
theorem exampleProximity_table :
    (exampleProximity exampleWalk4 exampleWalk1 Set.univ = 1 / 16 ∧
     exampleProximity exampleWalk4 exampleWalk2 Set.univ = 5 / 16 ∧
     exampleProximity exampleWalk4 exampleWalk3 Set.univ = 1 / 2) ∧
    (exampleProximity exampleWalk5 exampleWalk1 Set.univ = 1 / 4 ∧
     exampleProximity exampleWalk5 exampleWalk2 Set.univ = 0 ∧
     exampleProximity exampleWalk5 exampleWalk3 Set.univ = 3 / 16) ∧
    (exampleProximity exampleWalk6 exampleWalk1 Set.univ = 3 / 8 ∧
     exampleProximity exampleWalk6 exampleWalk2 Set.univ = 1 / 8 ∧
     exampleProximity exampleWalk6 exampleWalk3 Set.univ = 1 / 16) ∧
    (let ref : Fin 3 → GraphWalk exampleGraph := ![exampleWalk1, exampleWalk2, exampleWalk3]
     exampleWalk4 ∈ walkCluster exampleProximity ref 0 ∧
     exampleWalk5 ∈ walkCluster exampleProximity ref 1 ∧
     exampleWalk6 ∈ walkCluster exampleProximity ref 2) := by
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9⟩ := examplePhiHat_values
  have hp41 : exampleProximity exampleWalk4 exampleWalk1 Set.univ = 1 / 16 := by
    rw [exampleProximity_univ_of_eq_after_five exampleWalk4 exampleWalk1 (fun _ ↦ rfl)]
    change (1 / 2 : ℝ) * |examplePhiHat (.ofVert 0) - examplePhiHat (.ofVert 0)| +
      (1 / 4 : ℝ) * |examplePhiHat (.ofVert 1) - examplePhiHat (.ofVert 1)| +
      (1 / 8 : ℝ) * |examplePhiHat (.ofVert 4) - examplePhiHat (.ofVert 4)| +
      (1 / 16 : ℝ) * |examplePhiHat (.ofVert 6) - examplePhiHat (.ofVert 8)| +
      (1 / 32 : ℝ) * |examplePhiHat (.ofVert 8) - examplePhiHat (.ofVert 9)| = 1 / 16
    rw [hv0, hv1, hv4, hv6, hv8, hv9]; norm_num
  have hp42 : exampleProximity exampleWalk4 exampleWalk2 Set.univ = 5 / 16 := by
    rw [exampleProximity_univ_of_eq_after_five exampleWalk4 exampleWalk2 (fun _ ↦ rfl)]
    change (1 / 2 : ℝ) * |examplePhiHat (.ofVert 0) - examplePhiHat (.ofVert 0)| +
      (1 / 4 : ℝ) * |examplePhiHat (.ofVert 1) - examplePhiHat (.ofVert 2)| +
      (1 / 8 : ℝ) * |examplePhiHat (.ofVert 4) - examplePhiHat (.ofVert 3)| +
      (1 / 16 : ℝ) * |examplePhiHat (.ofVert 6) - examplePhiHat (.ofVert 8)| +
      (1 / 32 : ℝ) * |examplePhiHat (.ofVert 8) - examplePhiHat (.ofVert 9)| = 5 / 16
    rw [hv0, hv1, hv2, hv3, hv4, hv6, hv8, hv9]; norm_num
  have hp43 : exampleProximity exampleWalk4 exampleWalk3 Set.univ = 1 / 2 := by
    rw [exampleProximity_univ_of_eq_after_five exampleWalk4 exampleWalk3 (fun _ ↦ rfl)]
    change (1 / 2 : ℝ) * |examplePhiHat (.ofVert 0) - examplePhiHat (.ofVert 0)| +
      (1 / 4 : ℝ) * |examplePhiHat (.ofVert 1) - examplePhiHat (.ofVert 2)| +
      (1 / 8 : ℝ) * |examplePhiHat (.ofVert 4) - examplePhiHat (.ofVert 7)| +
      (1 / 16 : ℝ) * |examplePhiHat (.ofVert 6) - examplePhiHat (.ofVert 9)| +
      (1 / 32 : ℝ) * |examplePhiHat (.ofVert 8) - examplePhiHat (.ofVert 9)| = 1 / 2
    rw [hv0, hv1, hv2, hv4, hv6, hv7, hv8, hv9]; norm_num
  have hp51 : exampleProximity exampleWalk5 exampleWalk1 Set.univ = 1 / 4 := by
    rw [exampleProximity_univ_of_eq_after_five exampleWalk5 exampleWalk1 (fun _ ↦ rfl)]
    change (1 / 2 : ℝ) * |examplePhiHat (.ofVert 0) - examplePhiHat (.ofVert 0)| +
      (1 / 4 : ℝ) * |examplePhiHat (.ofVert 2) - examplePhiHat (.ofVert 1)| +
      (1 / 8 : ℝ) * |examplePhiHat (.ofVert 3) - examplePhiHat (.ofVert 4)| +
      (1 / 16 : ℝ) * |examplePhiHat (.ofVert 5) - examplePhiHat (.ofVert 8)| +
      (1 / 32 : ℝ) * |examplePhiHat (.ofVert 9) - examplePhiHat (.ofVert 9)| = 1 / 4
    rw [hv0, hv1, hv2, hv3, hv4, hv5, hv8, hv9]; norm_num
  have hp52 : exampleProximity exampleWalk5 exampleWalk2 Set.univ = 0 := by
    rw [exampleProximity_univ_of_eq_after_five exampleWalk5 exampleWalk2 (fun _ ↦ rfl)]
    change (1 / 2 : ℝ) * |examplePhiHat (.ofVert 0) - examplePhiHat (.ofVert 0)| +
      (1 / 4 : ℝ) * |examplePhiHat (.ofVert 2) - examplePhiHat (.ofVert 2)| +
      (1 / 8 : ℝ) * |examplePhiHat (.ofVert 3) - examplePhiHat (.ofVert 3)| +
      (1 / 16 : ℝ) * |examplePhiHat (.ofVert 5) - examplePhiHat (.ofVert 8)| +
      (1 / 32 : ℝ) * |examplePhiHat (.ofVert 9) - examplePhiHat (.ofVert 9)| = 0
    rw [hv0, hv2, hv3, hv5, hv8, hv9]; norm_num
  have hp53 : exampleProximity exampleWalk5 exampleWalk3 Set.univ = 3 / 16 := by
    rw [exampleProximity_univ_of_eq_after_five exampleWalk5 exampleWalk3 (fun _ ↦ rfl)]
    change (1 / 2 : ℝ) * |examplePhiHat (.ofVert 0) - examplePhiHat (.ofVert 0)| +
      (1 / 4 : ℝ) * |examplePhiHat (.ofVert 2) - examplePhiHat (.ofVert 2)| +
      (1 / 8 : ℝ) * |examplePhiHat (.ofVert 3) - examplePhiHat (.ofVert 7)| +
      (1 / 16 : ℝ) * |examplePhiHat (.ofVert 5) - examplePhiHat (.ofVert 9)| +
      (1 / 32 : ℝ) * |examplePhiHat (.ofVert 9) - examplePhiHat (.ofVert 9)| = 3 / 16
    rw [hv0, hv2, hv3, hv5, hv7, hv9]; norm_num
  have hp61 : exampleProximity exampleWalk6 exampleWalk1 Set.univ = 3 / 8 := by
    rw [exampleProximity_univ_of_eq_after_five exampleWalk6 exampleWalk1 (fun _ ↦ rfl)]
    change (1 / 2 : ℝ) * |examplePhiHat (.ofVert 0) - examplePhiHat (.ofVert 0)| +
      (1 / 4 : ℝ) * |examplePhiHat (.ofVert 2) - examplePhiHat (.ofVert 1)| +
      (1 / 8 : ℝ) * |examplePhiHat (.ofVert 7) - examplePhiHat (.ofVert 4)| +
      (1 / 16 : ℝ) * |examplePhiHat (.ofVert 5) - examplePhiHat (.ofVert 8)| +
      (1 / 32 : ℝ) * |examplePhiHat (.ofVert 9) - examplePhiHat (.ofVert 9)| = 3 / 8
    rw [hv0, hv1, hv2, hv4, hv5, hv7, hv8, hv9]; norm_num
  have hp62 : exampleProximity exampleWalk6 exampleWalk2 Set.univ = 1 / 8 := by
    rw [exampleProximity_univ_of_eq_after_five exampleWalk6 exampleWalk2 (fun _ ↦ rfl)]
    change (1 / 2 : ℝ) * |examplePhiHat (.ofVert 0) - examplePhiHat (.ofVert 0)| +
      (1 / 4 : ℝ) * |examplePhiHat (.ofVert 2) - examplePhiHat (.ofVert 2)| +
      (1 / 8 : ℝ) * |examplePhiHat (.ofVert 7) - examplePhiHat (.ofVert 3)| +
      (1 / 16 : ℝ) * |examplePhiHat (.ofVert 5) - examplePhiHat (.ofVert 8)| +
      (1 / 32 : ℝ) * |examplePhiHat (.ofVert 9) - examplePhiHat (.ofVert 9)| = 1 / 8
    rw [hv0, hv2, hv3, hv5, hv7, hv8, hv9]; norm_num
  have hp63 : exampleProximity exampleWalk6 exampleWalk3 Set.univ = 1 / 16 := by
    rw [exampleProximity_univ_of_eq_after_five exampleWalk6 exampleWalk3 (fun _ ↦ rfl)]
    change (1 / 2 : ℝ) * |examplePhiHat (.ofVert 0) - examplePhiHat (.ofVert 0)| +
      (1 / 4 : ℝ) * |examplePhiHat (.ofVert 2) - examplePhiHat (.ofVert 2)| +
      (1 / 8 : ℝ) * |examplePhiHat (.ofVert 7) - examplePhiHat (.ofVert 7)| +
      (1 / 16 : ℝ) * |examplePhiHat (.ofVert 5) - examplePhiHat (.ofVert 9)| +
      (1 / 32 : ℝ) * |examplePhiHat (.ofVert 9) - examplePhiHat (.ofVert 9)| = 1 / 16
    rw [hv0, hv2, hv5, hv7, hv9]; norm_num
  refine ⟨⟨hp41, hp42, hp43⟩, ⟨hp51, hp52, hp53⟩, ⟨hp61, hp62, hp63⟩, ?_⟩
  dsimp only
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j <;> simp [hp41, hp42, hp43] <;> norm_num
  · fin_cases j <;> simp [hp51, hp52, hp53]; norm_num
  · fin_cases j
    · change exampleProximity exampleWalk6 exampleWalk3 Set.univ ≤
        exampleProximity exampleWalk6 exampleWalk1 Set.univ
      rw [hp61, hp63]; norm_num
    · simp [hp62, hp63]; norm_num
    · simp [hp63]

/-- Non-vacuity witness for `TenVertexExample`: `exampleGraph` is connected with bounded diameter,
and `exampleProximity` satisfies Lemma 5.2 with $K = 1$. -/
theorem tenVertexExample_nonvacuous :
    ∃ (_hconn : Fact exampleGraph.Connected) (hD : IsGraphBounded exampleGraph 6),
      ‖examplePhiHat‖ = 1 ∧
      IsProximity WeightSeq.geometricTwo hD (0 : Fin 10) ⊤ exampleProximity ∧
      IsAdditiveProximity ⊤ exampleProximity ∧
      IsOneConcaveProximity WeightSeq.geometricTwo (0 : Fin 10) ⊤ exampleProximity 1 := by
  have hD : IsGraphBounded exampleGraph 6 := fun u v ↦ by
    have htri : exampleGraph.dist u v ≤ exampleGraph.dist u 9 + exampleGraph.dist 9 v :=
      exampleGraph_connected.dist_triangle
    rw [SimpleGraph.dist_comm (u := 9) (v := v)] at htri
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exampleGraph_dist_to_9
    have hub : ∀ x : Fin 10, exampleGraph.dist x 9 ≤ 3 := fun x ↦
      match x with
      | 0 => h0.le
      | 1 => h1.le
      | 2 => h2.le.trans (by decide)
      | 3 => h3.le.trans (by decide)
      | 4 => h4.le.trans (by decide)
      | 5 => h5.le.trans (by decide)
      | 6 => h6.le.trans (by decide)
      | 7 => h7.le.trans (by decide)
      | 8 => h8.le.trans (by decide)
      | 9 => h9.le.trans (by decide)
    exact htri.trans ((add_le_add (hub u) (hub v)).trans (by norm_num))
  have hlemma := avgProximity_lemma5_2 WeightSeq.geometricTwo hD (K := 1) zero_lt_one
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) examplePhiHat examplePhiHat_norm_eq_one.le
  refine ⟨instFactExampleGraphConnected, hD, examplePhiHat_norm_eq_one, ?_, ?_, ?_⟩
  · simpa only [exampleProximity] using hlemma.1.1
  · simpa only [exampleProximity] using hlemma.1.2.1
  · simpa only [exampleProximity] using hlemma.1.2.2.2

end UnexploredWalksAndTable

end Papers.arxiv_2508_19709
