module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Miguel Martínez-Antón,
   "Optimal Mediated Graphs: The role of Combinatorics in Conic Optimization", arXiv:2502.03288,
   https://arxiv.org/abs/2502.03288. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03288.Properties

/-!
# Example 2.1: The Five $10$-Vertex Mediated Graphs (`arXiv:2502.03288`, Section 2.1)

This module formalizes the five graphs of Example 2.1 (`ex:listMinMG`, figures
`MMG_1.tex`–`MMG_5.tex`), presented in the paper as the five minimal $\mathbb{Z}^2$-mediated
graphs for $\mathcal{A} = \{(0,0), (7,0), (0,7)\}$ and $\mathcal{B} = \{(1,1)\}$:
- Validity as reduced $\mathcal{A}$-mediated graphs on $\mathbb{Z}^2$ containing $(1,1)$ and
  exact vertex count $10$ (`example21_all_valid`).
- Pairwise distinctness of the five graphs (`example21_pairwise_distinct`).
- Reflection symmetries across the diagonal $\{x_1 = x_2\}$ (`example21_symmetries`):
  `MMG_1 ↔ MMG_5`, `MMG_2 ↔ MMG_3`, and `MMG_4` fixed.
-/

public section

namespace Papers.arxiv_2502_03288

open Finset

/-- The base set $\mathcal{A} = \{(0,0), (7,0), (0,7)\} \subset \mathbb{Z}^2$ of Example 2.1. -/
noncomputable def example21Base : Finset (Fin 2 → ℝ) :=
  {pt2 0 0, pt2 7 0, pt2 0 7}

theorem example21Base_def :
    example21Base = {pt2 0 0, pt2 7 0, pt2 0 7} := by rfl

private theorem example21Base_subset_intLattice :
    ∀ a ∈ example21Base, a ∈ intLattice 2 := by
  intro a ha
  simp only [example21Base_def, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · simpa using pt2_mem_intLattice 0 0
  · simpa using pt2_mem_intLattice 7 0
  · simpa using pt2_mem_intLattice 0 7

private theorem example21Base_card : example21Base.card = 3 := by
  rw [example21Base_def]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [pt2_eq_iff]
  · simp [pt2_eq_iff]

private theorem pt2_mid_of_eq {x₁ y₁ x₂ y₂ vx vy : ℝ}
    (hx : x₁ + x₂ = 2 * vx) (hy : y₁ + y₂ = 2 * vy) :
    pt2 x₁ y₁ + pt2 x₂ y₂ = 2 • pt2 vx vy := by
  ext i
  fin_cases i
  · simp; linarith
  · simp; linarith

private theorem certify_example21_graph
    (triples : List ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (hclosed : ∀ t ∈ triples,
      t.2.1 ∈ example21Base ∪ (triples.map Prod.fst).toFinset ∧
      t.2.2 ∈ example21Base ∪ (triples.map Prod.fst).toFinset)
    (hloopless : ∀ t ∈ triples, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2)
    (hM_T : ∀ t ∈ triples, t.1 ∈ intLattice 2)
    (hdisj : ∀ t ∈ triples, t.1 ∉ example21Base)
    (hnodup : (triples.map Prod.fst).Nodup)
    (hmid : ∀ t ∈ triples, t.2.1 + t.2.2 = 2 • t.1)
    (hdistinct : ∀ t ∈ triples, t.2.1 ≠ t.2.2)
    (hlen : triples.length = 7)
    (h11 : pt2 1 1 ∈ (triples.map Prod.fst).toFinset) :
    InReducedMediatedFamily (intLattice 2) example21Base {pt2 1 1}
      (mkReducedGeoDigraph example21Base triples hclosed hloopless) ∧
    (mkReducedGeoDigraph example21Base triples hclosed hloopless).vertices.card = 10 := by
  classical
  have hred := mkReducedGeoDigraph_isReducedMediatedGraph example21Base triples hclosed hloopless
    example21Base_subset_intLattice hM_T hdisj hnodup hmid hdistinct
  refine ⟨inReducedMediatedFamily_iff.mpr ⟨hred, ?_⟩, ?_⟩
  · intro b hb
    rw [mem_singleton] at hb
    subst hb
    rw [mkReducedGeoDigraph_vertices]
    exact mem_union_right _ h11
  · rw [mkReducedGeoDigraph_vertices, Finset.card_union_of_disjoint]
    · rw [example21Base_card, List.toFinset_card_of_nodup hnodup, List.length_map, hlen]
    · rw [Finset.disjoint_right]
      intro v hv
      rcases List.mem_map.mp (List.mem_toFinset.mp hv) with ⟨t, ht, rfl⟩
      exact hdisj t ht

/-- Parent-children triples of the first minimal mediated graph (`MMG_1.tex`) in Example 2.1. -/
noncomputable def example21Triples1 :
    List ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  [ (pt2 2 4, pt2 0 7, pt2 4 1),
    (pt2 4 0, pt2 1 0, pt2 7 0),
    (pt2 1 2, pt2 0 0, pt2 2 4),
    (pt2 1 1, pt2 1 0, pt2 1 2),
    (pt2 2 0, pt2 0 0, pt2 4 0),
    (pt2 1 0, pt2 2 0, pt2 0 0),
    (pt2 4 1, pt2 7 0, pt2 1 2) ]

/-- Parent-children triples of the second minimal mediated graph (`MMG_2.tex`) in Example 2.1. -/
noncomputable def example21Triples2 :
    List ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  [ (pt2 2 1, pt2 4 2, pt2 0 0),
    (pt2 1 1, pt2 2 2, pt2 0 0),
    (pt2 4 2, pt2 1 4, pt2 7 0),
    (pt2 1 4, pt2 0 7, pt2 2 1),
    (pt2 2 3, pt2 3 2, pt2 1 4),
    (pt2 2 2, pt2 2 3, pt2 2 1),
    (pt2 3 2, pt2 4 2, pt2 2 2) ]

/-- Parent-children triples of the third minimal mediated graph (`MMG_3.tex`) in Example 2.1. -/
noncomputable def example21Triples3 :
    List ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  [ (pt2 2 4, pt2 0 7, pt2 4 1),
    (pt2 1 2, pt2 0 0, pt2 2 4),
    (pt2 1 1, pt2 2 2, pt2 0 0),
    (pt2 2 3, pt2 2 4, pt2 2 2),
    (pt2 2 2, pt2 1 2, pt2 3 2),
    (pt2 3 2, pt2 2 3, pt2 4 1),
    (pt2 4 1, pt2 7 0, pt2 1 2) ]

/-- Parent-children triples of the fourth minimal mediated graph (`MMG_4.tex`) in Example 2.1. -/
noncomputable def example21Triples4 :
    List ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  [ (pt2 0 1, pt2 0 0, pt2 0 2),
    (pt2 4 0, pt2 1 0, pt2 7 0),
    (pt2 0 4, pt2 0 1, pt2 0 7),
    (pt2 1 1, pt2 2 0, pt2 0 2),
    (pt2 2 0, pt2 0 0, pt2 4 0),
    (pt2 0 2, pt2 0 0, pt2 0 4),
    (pt2 1 0, pt2 2 0, pt2 0 0) ]

/-- Parent-children triples of the fifth minimal mediated graph (`MMG_5.tex`) in Example 2.1. -/
noncomputable def example21Triples5 :
    List ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  [ (pt2 0 1, pt2 0 0, pt2 0 2),
    (pt2 0 4, pt2 0 1, pt2 0 7),
    (pt2 2 1, pt2 4 2, pt2 0 0),
    (pt2 1 1, pt2 2 1, pt2 0 1),
    (pt2 4 2, pt2 1 4, pt2 7 0),
    (pt2 1 4, pt2 0 7, pt2 2 1),
    (pt2 0 2, pt2 0 0, pt2 0 4) ]

/-- First minimal mediated graph (`MMG_1.tex`) in Example 2.1. -/
noncomputable def example21MMG1 : GeoDigraph 2 :=
  mkReducedGeoDigraph example21Base example21Triples1
    (by
      intro t ht
      simp only [example21Triples1, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [example21Base_def, example21Triples1])
    (by
      intro t ht
      simp only [example21Triples1, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        constructor <;> intro h <;> rw [pt2_eq_iff] at h <;> norm_num at h)

/-- Second minimal mediated graph (`MMG_2.tex`) in Example 2.1. -/
noncomputable def example21MMG2 : GeoDigraph 2 :=
  mkReducedGeoDigraph example21Base example21Triples2
    (by
      intro t ht
      simp only [example21Triples2, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [example21Base_def, example21Triples2])
    (by
      intro t ht
      simp only [example21Triples2, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        constructor <;> intro h <;> rw [pt2_eq_iff] at h <;> norm_num at h)

/-- Third minimal mediated graph (`MMG_3.tex`) in Example 2.1. -/
noncomputable def example21MMG3 : GeoDigraph 2 :=
  mkReducedGeoDigraph example21Base example21Triples3
    (by
      intro t ht
      simp only [example21Triples3, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [example21Base_def, example21Triples3])
    (by
      intro t ht
      simp only [example21Triples3, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        constructor <;> intro h <;> rw [pt2_eq_iff] at h <;> norm_num at h)

/-- Fourth minimal mediated graph (`MMG_4.tex`) in Example 2.1. -/
noncomputable def example21MMG4 : GeoDigraph 2 :=
  mkReducedGeoDigraph example21Base example21Triples4
    (by
      intro t ht
      simp only [example21Triples4, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [example21Base_def, example21Triples4])
    (by
      intro t ht
      simp only [example21Triples4, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        constructor <;> intro h <;> rw [pt2_eq_iff] at h <;> norm_num at h)

/-- Fifth minimal mediated graph (`MMG_5.tex`) in Example 2.1. -/
noncomputable def example21MMG5 : GeoDigraph 2 :=
  mkReducedGeoDigraph example21Base example21Triples5
    (by
      intro t ht
      simp only [example21Triples5, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [example21Base_def, example21Triples5])
    (by
      intro t ht
      simp only [example21Triples5, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        constructor <;> intro h <;> rw [pt2_eq_iff] at h <;> norm_num at h)

/-- All five graphs of Example 2.1 (`MMG_1`–`MMG_5`) are valid reduced $\mathcal{A}$-mediated
graphs on $\mathbb{Z}^2$ containing $(1, 1)$, each having $10$ vertices. -/
theorem example21_all_valid :
    (InReducedMediatedFamily (intLattice 2) example21Base {pt2 1 1} example21MMG1 ∧
      example21MMG1.vertices.card = 10) ∧
    (InReducedMediatedFamily (intLattice 2) example21Base {pt2 1 1} example21MMG2 ∧
      example21MMG2.vertices.card = 10) ∧
    (InReducedMediatedFamily (intLattice 2) example21Base {pt2 1 1} example21MMG3 ∧
      example21MMG3.vertices.card = 10) ∧
    (InReducedMediatedFamily (intLattice 2) example21Base {pt2 1 1} example21MMG4 ∧
      example21MMG4.vertices.card = 10) ∧
    (InReducedMediatedFamily (intLattice 2) example21Base {pt2 1 1} example21MMG5 ∧
      example21MMG5.vertices.card = 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine certify_example21_graph example21Triples1 _ _ ?_ ?_ ?_ ?_ ?_ rfl
      (by simp [example21Triples1])
    · intro t ht
      simp only [example21Triples1, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using pt2_mem_intLattice 2 4
      · simpa using pt2_mem_intLattice 4 0
      · simpa using pt2_mem_intLattice 1 2
      · simpa using pt2_mem_intLattice 1 1
      · simpa using pt2_mem_intLattice 2 0
      · simpa using pt2_mem_intLattice 1 0
      · simpa using pt2_mem_intLattice 4 1
    · intro t ht
      simp only [example21Triples1, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [example21Base_def, pt2_eq_iff]
    · simp only [example21Triples1, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, pt2_eq_iff]; norm_num
    · intro t ht
      simp only [example21Triples1, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact pt2_mid_of_eq (by norm_num) (by norm_num)
    · intro t ht
      simp only [example21Triples1, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro h; rw [pt2_eq_iff] at h; norm_num at h)
  · refine certify_example21_graph example21Triples2 _ _ ?_ ?_ ?_ ?_ ?_ rfl
      (by simp [example21Triples2])
    · intro t ht
      simp only [example21Triples2, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using pt2_mem_intLattice 2 1
      · simpa using pt2_mem_intLattice 1 1
      · simpa using pt2_mem_intLattice 4 2
      · simpa using pt2_mem_intLattice 1 4
      · simpa using pt2_mem_intLattice 2 3
      · simpa using pt2_mem_intLattice 2 2
      · simpa using pt2_mem_intLattice 3 2
    · intro t ht
      simp only [example21Triples2, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [example21Base_def, pt2_eq_iff]
    · simp only [example21Triples2, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, pt2_eq_iff]; norm_num
    · intro t ht
      simp only [example21Triples2, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact pt2_mid_of_eq (by norm_num) (by norm_num)
    · intro t ht
      simp only [example21Triples2, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro h; rw [pt2_eq_iff] at h; norm_num at h)
  · refine certify_example21_graph example21Triples3 _ _ ?_ ?_ ?_ ?_ ?_ rfl
      (by simp [example21Triples3])
    · intro t ht
      simp only [example21Triples3, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using pt2_mem_intLattice 2 4
      · simpa using pt2_mem_intLattice 1 2
      · simpa using pt2_mem_intLattice 1 1
      · simpa using pt2_mem_intLattice 2 3
      · simpa using pt2_mem_intLattice 2 2
      · simpa using pt2_mem_intLattice 3 2
      · simpa using pt2_mem_intLattice 4 1
    · intro t ht
      simp only [example21Triples3, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [example21Base_def, pt2_eq_iff]
    · simp only [example21Triples3, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, pt2_eq_iff]; norm_num
    · intro t ht
      simp only [example21Triples3, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact pt2_mid_of_eq (by norm_num) (by norm_num)
    · intro t ht
      simp only [example21Triples3, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro h; rw [pt2_eq_iff] at h; norm_num at h)
  · refine certify_example21_graph example21Triples4 _ _ ?_ ?_ ?_ ?_ ?_ rfl
      (by simp [example21Triples4])
    · intro t ht
      simp only [example21Triples4, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using pt2_mem_intLattice 0 1
      · simpa using pt2_mem_intLattice 4 0
      · simpa using pt2_mem_intLattice 0 4
      · simpa using pt2_mem_intLattice 1 1
      · simpa using pt2_mem_intLattice 2 0
      · simpa using pt2_mem_intLattice 0 2
      · simpa using pt2_mem_intLattice 1 0
    · intro t ht
      simp only [example21Triples4, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [example21Base_def, pt2_eq_iff]
    · simp only [example21Triples4, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, pt2_eq_iff]; norm_num
    · intro t ht
      simp only [example21Triples4, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact pt2_mid_of_eq (by norm_num) (by norm_num)
    · intro t ht
      simp only [example21Triples4, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro h; rw [pt2_eq_iff] at h; norm_num at h)
  · refine certify_example21_graph example21Triples5 _ _ ?_ ?_ ?_ ?_ ?_ rfl
      (by simp [example21Triples5])
    · intro t ht
      simp only [example21Triples5, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using pt2_mem_intLattice 0 1
      · simpa using pt2_mem_intLattice 0 4
      · simpa using pt2_mem_intLattice 2 1
      · simpa using pt2_mem_intLattice 1 1
      · simpa using pt2_mem_intLattice 4 2
      · simpa using pt2_mem_intLattice 1 4
      · simpa using pt2_mem_intLattice 0 2
    · intro t ht
      simp only [example21Triples5, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [example21Base_def, pt2_eq_iff]
    · simp only [example21Triples5, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, pt2_eq_iff]; norm_num
    · intro t ht
      simp only [example21Triples5, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact pt2_mid_of_eq (by norm_num) (by norm_num)
    · intro t ht
      simp only [example21Triples5, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro h; rw [pt2_eq_iff] at h; norm_num at h)

private theorem ne_of_mem_not_mem_vertices {G₁ G₂ : GeoDigraph 2} (p : Fin 2 → ℝ)
    (h1 : p ∈ G₁.vertices) (h2 : p ∉ G₂.vertices) : G₁ ≠ G₂ := by
  intro hEq
  exact h2 (hEq ▸ h1)

/-- The five $10$-vertex mediated graphs of Example 2.1 are pairwise distinct. -/
theorem example21_pairwise_distinct :
    example21MMG1 ≠ example21MMG2 ∧
    example21MMG1 ≠ example21MMG3 ∧
    example21MMG1 ≠ example21MMG4 ∧
    example21MMG1 ≠ example21MMG5 ∧
    example21MMG2 ≠ example21MMG3 ∧
    example21MMG2 ≠ example21MMG4 ∧
    example21MMG2 ≠ example21MMG5 ∧
    example21MMG3 ≠ example21MMG4 ∧
    example21MMG3 ≠ example21MMG5 ∧
    example21MMG4 ≠ example21MMG5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ne_of_mem_not_mem_vertices (pt2 4 0)
      (by simp [example21MMG1, example21Triples1])
      (by simp [example21MMG2, example21Triples2, example21Base_def, pt2_eq_iff])
  · exact ne_of_mem_not_mem_vertices (pt2 4 0)
      (by simp [example21MMG1, example21Triples1])
      (by simp [example21MMG3, example21Triples3, example21Base_def, pt2_eq_iff])
  · exact ne_of_mem_not_mem_vertices (pt2 2 4)
      (by simp [example21MMG1, example21Triples1])
      (by simp [example21MMG4, example21Triples4, example21Base_def, pt2_eq_iff])
  · exact ne_of_mem_not_mem_vertices (pt2 4 0)
      (by simp [example21MMG1, example21Triples1])
      (by simp [example21MMG5, example21Triples5, example21Base_def, pt2_eq_iff])
  · exact ne_of_mem_not_mem_vertices (pt2 4 2)
      (by simp [example21MMG2, example21Triples2])
      (by simp [example21MMG3, example21Triples3, example21Base_def, pt2_eq_iff])
  · exact ne_of_mem_not_mem_vertices (pt2 2 2)
      (by simp [example21MMG2, example21Triples2])
      (by simp [example21MMG4, example21Triples4, example21Base_def, pt2_eq_iff])
  · exact ne_of_mem_not_mem_vertices (pt2 2 2)
      (by simp [example21MMG2, example21Triples2])
      (by simp [example21MMG5, example21Triples5, example21Base_def, pt2_eq_iff])
  · exact ne_of_mem_not_mem_vertices (pt2 2 2)
      (by simp [example21MMG3, example21Triples3])
      (by simp [example21MMG4, example21Triples4, example21Base_def, pt2_eq_iff])
  · exact ne_of_mem_not_mem_vertices (pt2 2 2)
      (by simp [example21MMG3, example21Triples3])
      (by simp [example21MMG5, example21Triples5, example21Base_def, pt2_eq_iff])
  · exact ne_of_mem_not_mem_vertices (pt2 4 0)
      (by simp [example21MMG4, example21Triples4])
      (by simp [example21MMG5, example21Triples5, example21Base_def, pt2_eq_iff])

/-- Reflection across the diagonal $\{x_1 = x_2\}$ in $\mathbb{R}^2$. -/
def swap2 (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  pt2 (p 1) (p 0)

@[simp]
theorem swap2_pt2 (x y : ℝ) : swap2 (pt2 x y) = pt2 y x := by
  simp [swap2]

theorem swap2_invol (p : Fin 2 → ℝ) : swap2 (swap2 p) = p := by
  ext i; fin_cases i <;> simp [swap2]

/-- Reflection across $\{x_1 = x_2\}$ maps the vertex sets of Example 2.1 as
`MMG_1 ↔ MMG_5`, `MMG_2 ↔ MMG_3`, and fixes `MMG_4`. -/
theorem example21_symmetries :
    (example21MMG1.vertices.image swap2 = example21MMG5.vertices) ∧
    (example21MMG5.vertices.image swap2 = example21MMG1.vertices) ∧
    (example21MMG2.vertices.image swap2 = example21MMG3.vertices) ∧
    (example21MMG3.vertices.image swap2 = example21MMG2.vertices) ∧
    (example21MMG4.vertices.image swap2 = example21MMG4.vertices) := by
  classical
  have hinv : ∀ S T : Finset (Fin 2 → ℝ), S.image swap2 = T → T.image swap2 = S := by
    intro S T h
    rw [← h, Finset.image_image]
    simp [Function.comp_def, swap2_invol]
  have h15 : example21MMG1.vertices.image swap2 = example21MMG5.vertices := by
    simp only [example21MMG1, example21MMG5, mkReducedGeoDigraph_vertices, example21Base_def,
      example21Triples1, example21Triples5, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.image_union, Finset.image_insert, Finset.image_singleton,
      Finset.image_empty, swap2_pt2]
    ext p
    simp only [mem_union, mem_insert, mem_singleton, Finset.notMem_empty, or_false]
    tauto
  have h23 : example21MMG2.vertices.image swap2 = example21MMG3.vertices := by
    simp only [example21MMG2, example21MMG3, mkReducedGeoDigraph_vertices, example21Base_def,
      example21Triples2, example21Triples3, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.image_union, Finset.image_insert, Finset.image_singleton,
      Finset.image_empty, swap2_pt2]
    ext p
    simp only [mem_union, mem_insert, mem_singleton, Finset.notMem_empty, or_false]
    tauto
  have h44 : example21MMG4.vertices.image swap2 = example21MMG4.vertices := by
    simp only [example21MMG4, mkReducedGeoDigraph_vertices, example21Base_def,
      example21Triples4, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.image_union, Finset.image_insert, Finset.image_singleton,
      Finset.image_empty, swap2_pt2]
    ext p
    simp only [mem_union, mem_insert, mem_singleton, Finset.notMem_empty, or_false]
    tauto
  exact ⟨h15, hinv _ _ h15, h23, hinv _ _ h23, h44⟩

end Papers.arxiv_2502_03288
