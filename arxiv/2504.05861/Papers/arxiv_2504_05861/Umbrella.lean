module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.AxisAlignedBoxes
public import Papers.arxiv_2504_05861.AxisAlignedBoxes1D
public import Papers.arxiv_2504_05861.BorsukUlam
public import Papers.arxiv_2504_05861.CADFiberPartition
public import Papers.arxiv_2504_05861.Defs
public import Papers.arxiv_2504_05861.Elementary
public import Papers.arxiv_2504_05861.FatObjects
public import Papers.arxiv_2504_05861.FatObjectsQuadtree
public import Papers.arxiv_2504_05861.HalfspacePerturb
public import Papers.arxiv_2504_05861.HalfspaceSpanners
public import Papers.arxiv_2504_05861.HalfspaceSpanners2Hop
public import Papers.arxiv_2504_05861.HalfspaceVC
public import Papers.arxiv_2504_05861.KyFanAlternating
public import Papers.arxiv_2504_05861.KyFanTriangulation
public import Papers.arxiv_2504_05861.LowerBoundsBoxes
public import Papers.arxiv_2504_05861.LowerBoundsCongruent
public import Papers.arxiv_2504_05861.LowerBoundsFaure
public import Papers.arxiv_2504_05861.LowerBoundsHalfspaces
public import Papers.arxiv_2504_05861.LowerBoundsLines
public import Papers.arxiv_2504_05861.MilnorThom
public import Papers.arxiv_2504_05861.OpenBallPartition
public import Papers.arxiv_2504_05861.PolyPartitionCaseI
public import Papers.arxiv_2504_05861.PolyPartitionCaseII
public import Papers.arxiv_2504_05861.PolyPartitionCells
public import Papers.arxiv_2504_05861.PolyPartitionConnected
public import Papers.arxiv_2504_05861.SemiAlgebraic2Hop
public import Papers.arxiv_2504_05861.SemiAlgebraic3Hop
public import Papers.arxiv_2504_05861.ShallowCutting
public import Papers.arxiv_2504_05861.ShallowVertices
public import Papers.arxiv_2504_05861.Simplex3DGeom
public import Papers.arxiv_2504_05861.SimplexEncoding
public import Papers.arxiv_2504_05861.SimplexEncoding3D
public import Papers.arxiv_2504_05861.SolymosiTao

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sparse Bounded Hop-Spanners for Geometric Intersection Graphs (`arXiv:2504.05861`)

Complete Lean 4 formalization of Sujoy Bhore, Timothy M. Chan, Zhengcheng Huang, Shakhar
Smorodinsky, and Csaba D. Toth, *"Sparse Bounded Hop-Spanners for Geometric Intersection Graphs"*
(`arXiv:2504.05861`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module structure

* `Defs`: hop-spanners (`IsHopSpanner`), intersection graphs, semi-algebraic description complexity
  (`HasBoundedDescriptionComplexity`), halfspaces, axis-aligned boxes, Euclidean balls, geometric
  simplices, fat object families (`IsFatFamily`), and graph VC-dimension (`graphVCDim`).
* `Elementary`: Theorem 1.1 (`thm_althofer`), Lemma 2.1 (`lem_easy_3hop`), Corollary 2.2
  (`cor_easy_3hop`), Lemma 3.1 (`lem_easy_2hop`), Corollary 3.2 (`cor_easy_2hop`), Observation 5.1
  (`obs_lb_3hop`), and Lemma 5.2 (`lem_lb_2hop`).
* `KyFanAlternating`, `KyFanTriangulation`, `BorsukUlam`: Ky Fan's lemma, Borsuk–Ulam theorem,
  polynomial ham-sandwich theorem, Theorem 2.1 (`thm_GK15`), and Theorem 2.2 (`thm_Fox17`).
* `MilnorThom`, `SolymosiTao`, `PolyPartitionCells`, `CADFiberPartition`, `OpenBallPartition`,
  `PolyPartitionCaseI`, `PolyPartitionCaseII`, `PolyPartitionConnected`: Milnor–Thom component
  bound, Solymosi–Tao crossing bound, discrete open-ball semi-algebraic partitioning, and
  **Corollary 2.3** (`cor_polypartition`).
* `SemiAlgebraic3Hop`, `SimplexEncoding`, `Simplex3DGeom`, `SimplexEncoding3D`: **Theorem 2.4**
  (`thm_3hop`) and **Corollary 2.5** (`cor_3hop_polyhedra`, `cor_3hop_simplices`,
  `cor_3hop_simplices_d3` with $O^*(n^{10/7})$ in $\mathbb{R}^3$).
* `HalfspaceVC`, `ShallowVertices`, `HalfspacePerturb`, `ShallowCutting`, `HalfspaceSpanners`,
  `HalfspaceSpanners2Hop`: shallow cuttings, **Theorem 2.6** (`thm_3hop_halfspace`),
  **Corollary 2.7** (`cor_3hop_ball`), **Theorem 3.4** (`thm_2hop_halfspace`), **Theorem 3.8**
  (`thm_2hop_fat_halfspace`), and **Corollary 3.9** (`cor_2hop_ball`).
* `FatObjectsQuadtree`, `FatObjects`, `SemiAlgebraic2Hop`: shifted quadtree reduction,
  **Theorem 3.5** (`thm_2hop_fat_general`), **Theorem 3.3** (`thm_2hop`), **Theorem 3.6**
  (`thm_2hop_fat`), **Corollary 3.7** (`cor_2hop_fat_simplices`, `cor_2hop_fat_simplices_d3`),
  and **Theorem 3.10** (`thm_2hop_fatbox`).
* `AxisAlignedBoxes1D`, `AxisAlignedBoxes`: **Theorem 4.1** (`thm_3hop_boxes`).
* `LowerBoundsLines`, `LowerBoundsHalfspaces`, `LowerBoundsCongruent`, `LowerBoundsFaure`,
  `LowerBoundsBoxes`: **Lemma 5.3** (`lem_K22_a`–`lem_K22_h`), **Theorem 5.4** (`thm_lb_i`–
  `thm_lb_v`), and **Theorem 5.5** (`thm_bipartite_boundedVC_LB`).
-/

namespace Papers.arxiv_2504_05861

public section

/-! ### Unconditional Non-Degenerate Carrier & Predicate Witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate witness that `Halfspace 3` separates points of `ℝ³` cleanly. -/
theorem halfspace_nonvacuity :
    ∃ H : Halfspace 3, (0 : Fin 3 → ℝ) ∈ H.toSet ∧ (fun _ : Fin 3 ↦ (2 : ℝ)) ∉ H.toSet := by
  let H : Halfspace 3 :=
    { normal := ![1, 0, 0]
      offset := 1
      normal_ne_zero := fun h ↦ by
        have := congrFun h 0
        norm_num at this }
  refine ⟨H, ?_, ?_⟩
  · simp [H]
  · simp [H, Fin.sum_univ_three]

/-- Non-degenerate witness of two distinct overlapping 2D unit hypercubes (`AxisAlignedBox 2`,
`IsAxisAlignedHypercube`, and `intersectionGraph`). -/
theorem axisAlignedBox_nonvacuity :
    ∃ b₁ b₂ : AxisAlignedBox 2,
      b₁ ≠ b₂ ∧ IsAxisAlignedHypercube b₁ 1 ∧ IsAxisAlignedHypercube b₂ 1 ∧
      (b₁.toSet ∩ b₂.toSet).Nonempty := by
  let b₁ : AxisAlignedBox 2 := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by norm_num⟩
  let b₂ : AxisAlignedBox 2 := ⟨fun _ ↦ 1 / 2, fun _ ↦ 3 / 2, fun _ ↦ by norm_num⟩
  refine ⟨b₁, b₂, ?_, ⟨by norm_num, fun _ ↦ by norm_num⟩, ⟨by norm_num, fun _ ↦ by norm_num⟩, ?_⟩
  · intro h
    have := congrFun (congrArg AxisAlignedBox.lo h) 0
    norm_num [b₁, b₂] at this
  · rw [AxisAlignedBox.nonempty_inter_iff]
    intro i; simp only [b₁, b₂]; norm_num

/-- Non-degenerate witness of a fat family of non-singleton Euclidean balls in `ℝ³`. -/
theorem isFatFamily_balls_nonvacuity :
    ∃ (c : ℕ) (B : Fin 2 → EuclideanBall 3),
      B 0 ≠ B 1 ∧ (B 0).radius = 1 ∧ (B 1).radius = 1 ∧
      IsFatFamily c (Set.range fun i ↦ (B i).toSet) := by
  obtain ⟨c, hc⟩ := isFatFamily_euclideanBalls 3
  let B : Fin 2 → EuclideanBall 3 := fun i ↦
    if i = 0 then ⟨0, 1, zero_le_one⟩ else ⟨WithLp.toLp 2 ![1, 0, 0], 1, zero_le_one⟩
  have hsub : (Set.range fun i ↦ (B i).toSet) ⊆ Set.range (fun b : EuclideanBall 3 ↦ b.toSet) := by
    rintro _ ⟨i, rfl⟩; exact ⟨B i, rfl⟩
  refine ⟨c, B, ?_, rfl, rfl,
    ⟨fun u hu ↦ hc.1 u (hsub hu), fun a ℓ hℓ ↦
      let ⟨Q, hQc, hQhit⟩ := hc.2 a ℓ hℓ
      ⟨Q, hQc, fun u hu ↦ hQhit u (hsub hu)⟩⟩⟩
  intro h
  have h0 := congrArg (fun b : EuclideanBall 3 ↦ b.center 0) h
  norm_num [B] at h0

/-- Non-degenerate witness of a degree-2 semi-algebraic unit disk in `ℝ²`
(`HasBoundedDescriptionComplexity 1 2`) that is neither empty nor `Set.univ`. -/
theorem semialgebraic_disk_nonvacuity :
    ∃ S : Set (Fin 2 → ℝ),
      HasBoundedDescriptionComplexity 1 2 S ∧
      (0 : Fin 2 → ℝ) ∈ S ∧ (fun _ : Fin 2 ↦ (2 : ℝ)) ∉ S := by
  let p : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.X 1 - MvPolynomial.C 1
  let S : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | x 0 * x 0 + x 1 * x 1 ≤ 1}
  have hp_deg : p.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hS_comp : HasBoundedDescriptionComplexity 1 2 S := by
    refine ⟨fun _ ↦ p, fun sig ↦ sig 0 ≠ SignType.pos, fun _ ↦ hp_deg, ?_⟩
    ext x
    simp only [S, p, Set.mem_ofPred_eq, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
    constructor
    · intro h hpos
      have : 0 < x 0 * x 0 + x 1 * x 1 - 1 := by
        rcases lt_trichotomy (x 0 * x 0 + x 1 * x 1 - 1) 0 with hn | hz | hp
        · rw [sign_neg hn] at hpos; cases hpos
        · rw [hz, sign_zero] at hpos; cases hpos
        · exact hp
      linarith
    · intro hne
      by_contra hgt; push Not at hgt
      exact hne (sign_pos (by linarith))
  refine ⟨S, hS_comp, ?_, ?_⟩
  · simp [S]
  · simp [S]; norm_num

/-- Non-degenerate witness of a `K_{2,2}`-free bipartite graph with 2 edges (`IsK22Free`,
`bipartiteGraph`, `graphVCDim`, and `IsHopSpanner`). -/
theorem k22Free_hopSpanner_nonvacuity :
    ∃ G : SimpleGraph (Fin 2 ⊕ Fin 2),
      G.Adj (Sum.inl 0) (Sum.inr 0) ∧
      G.Adj (Sum.inl 1) (Sum.inr 1) ∧
      IsK22Free G ∧ graphVCDim G ≤ 2 ∧ IsHopSpanner G 3 G := by
  let G : SimpleGraph (Fin 2 ⊕ Fin 2) := bipartiteGraph fun u v : Fin 2 ↦ u = v
  have hk22 : IsK22Free G :=
    isK22Free_bipartiteGraph_iff.mpr
      fun _ _ _ _ hu _ h11 _ h21 _ ↦ hu (h11.trans h21.symm)
  exact ⟨G, rfl, rfl, hk22, graphVCDim_le_two_of_isK22Free hk22, isHopSpanner_self G (by omega)⟩

/-- Non-degenerate witness of a connected square `[0, 2]²` crossed by a hyperplane (`Crosses`). -/
theorem crosses_nonvacuity :
    ∃ (Δ : Set (Fin 2 → ℝ)) (h : MvPolynomial (Fin 2) ℝ),
      IsConnected Δ ∧ h.totalDegree ≤ 1 ∧ Crosses (polyZeroSet h) Δ := by
  let Δ : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2
  let h : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - MvPolynomial.C 1
  refine ⟨Δ, h, isConnected_univ_pi.mpr fun _ ↦ isConnected_Icc (by norm_num),
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp)), ?_, ?_⟩
  · refine ⟨fun _ ↦ 1, fun _ _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [mem_polyZeroSet_iff, h]
  · refine ⟨0, fun _ _ ↦ ⟨le_rfl, by norm_num⟩, ?_⟩
    simp [mem_polyZeroSet_iff, h]

/-- Non-degenerate witness of congruent regular tetrahedra and congruent rotated cubes in `ℝ³`
(`IsRegularTetrahedron`, `IsCongruentCube`). -/
theorem congruent_shapes_nonvacuity :
    (∃ (M : ℝ) (T : Set (EuclideanSpace ℝ (Fin 3))), IsRegularTetrahedron M T) ∧
    (∃ (M : ℝ) (C : Set (EuclideanSpace ℝ (Fin 3))), IsCongruentCube M C) := by
  obtain ⟨_, _, ht⟩ := lem_K22_c_tetrahedra
  obtain ⟨n₁, n₂, hsum₁, M₁, R₁, B₁, _, hR₁, hB₁, _, _, _, _⟩ := ht 2 (by omega)
  obtain ⟨_, _, hc⟩ := lem_K22_c_cubes
  obtain ⟨m₁, m₂, hsum₂, M₂, R₂, B₂, _, hR₂, hB₂, _, _⟩ := hc 2 (by omega)
  constructor
  · rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
    · exact ⟨M₁, B₁ ⟨0, by omega⟩, hB₁ ⟨0, by omega⟩⟩
    · exact ⟨M₁, R₁ ⟨0, hn₁⟩, hR₁ ⟨0, hn₁⟩⟩
  · rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
    · exact ⟨M₂, B₂ ⟨0, by omega⟩, hB₂ ⟨0, by omega⟩⟩
    · exact ⟨M₂, R₂ ⟨0, hm₁⟩, hR₂ ⟨0, hm₁⟩⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2504_05861
