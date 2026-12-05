module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phapaengmuang Sukkasem, Supanut Chaidee,
   Watit Khokthong, "An Algorithm for Illuminating $n$ Nonoverlapping Circular Discs' Boundaries
   on the Plane with Application to Tree Stem Illumination Problem", arXiv:2503.20440,
   https://arxiv.org/abs/2503.20440, DOI:
   https://doi.org/10.2306/scienceasia1513-1874.2025.s018. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20440.ShapeWitnesses

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Corollary 1 and Algorithm 1 for Disc Illumination (`arXiv:2503.20440`)

This module formalizes **Corollary 1** (`main.tex:287-295`) and **Algorithm 1**
(`main.tex:299-317`) on overlapping feasible regions and centroid-based illuminating point
placement, reusing `Cslib.Polyhedra.IsPolytope.inter`, `Cslib.Polyhedra.vertexCentroid`, and
`Cslib.Polyhedra.vertexCentroid_mem` from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2503_20440.DiscTriple`: a triple of pairwise nonoverlapping, non-collinear
  circular discs (a triangle in the Laguerre–Delaunay triangulation $C^*$).
* `Papers.arxiv_2503_20440.interFeasibleRegion`: the intersection $\bigcap_{T \in S} F(T)$ of
  feasible regions of a finite collection of disc triples.
* `Papers.arxiv_2503_20440.greedyMergeGroups`, `Papers.arxiv_2503_20440.algorithm1Regions`, and
  `Papers.arxiv_2503_20440.algorithm1Points`: the greedy maximum-overlap merging loop (Steps 5–11
  of Algorithm 1) producing the merged regions $Q$ and their vertex centroids $R$.

## Main results

* `interFeasibleRegion_isPolytope`: a finite nonempty intersection of feasible regions is a compact
  convex polytope (`Cslib.Polyhedra.IsPolytope`).
* `interFeasibleRegion_illuminates_all_objectiveArcs` (**Corollary 1**): every point in the
  intersection of overlapping feasible regions illuminates all objective arcs of every constituent
  triple.
* `vertexCentroid_interFeasibleRegion_illuminates`: the vertex centroid of a nonempty intersection
  of feasible regions lies in the intersection and illuminates all constituent objective arcs.
* `algorithm1_soundness`, `algorithm1Points_length_le_card`, and
  `algorithm1Points_length_lt_card_of_overlap`: Algorithm 1 terminates, returns nonempty convex
  polytopes $Q$ and illuminating points $R$ covering every objective arc of every input triple,
  uses at most $|F|$ points, and strictly compresses $|R| < |F|$ whenever two feasible regions
  overlap.
* `exists_overlapping_feasibleRegions_compressed`: concrete 4-disc, 2-triangle witness where two
  distinct feasible regions overlap at `(8, 6)` and Algorithm 1 merges them into a single
  illuminating centroid (`R.length = 1 < 2`).
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_20440

noncomputable section

/-! ### Non-Degenerate Triples of Nonoverlapping Discs -/

/-- A non-degenerate triple of pairwise nonoverlapping circular discs (e.g., a triangle of the
Laguerre–Delaunay triangulation $C^*$ in Algorithm 1). -/
@[ext]
structure DiscTriple where
  /-- First circular disc of the triangle. -/
  c₁ : CircularDisc
  /-- Second circular disc of the triangle. -/
  c₂ : CircularDisc
  /-- Third circular disc of the triangle. -/
  c₃ : CircularDisc
  /-- First and second discs are nonoverlapping. -/
  nonoverlapping₁₂ : Nonoverlapping c₁ c₂
  /-- Second and third discs are nonoverlapping. -/
  nonoverlapping₂₃ : Nonoverlapping c₂ c₃
  /-- First and third discs are nonoverlapping. -/
  nonoverlapping₁₃ : Nonoverlapping c₁ c₃
  /-- The three disc centers are non-collinear. -/
  affineIndependent : AffineIndependent ℝ ![c₁.center, c₂.center, c₃.center]

namespace DiscTriple

/-- The feasible region associated with a disc triple. -/
def feasibleRegion (T : DiscTriple) : Set Plane :=
  Papers.arxiv_2503_20440.feasibleRegion T.c₁ T.c₂ T.c₃

/-- The 3-element set of discs belonging to `T`. -/
def discSet (T : DiscTriple) : Set CircularDisc :=
  {T.c₁, T.c₂, T.c₃}

/-- A point `q` illuminates all three objective arcs of `T`, unobstructed by the discs of `T`. -/
def IlluminatesAllArcs (T : DiscTriple) (q : Plane) : Prop :=
  (∀ p ∈ objectiveArc T.c₁ T.c₂ T.c₃, IlluminatesAmong T.discSet T.c₁ p q) ∧
  (∀ p ∈ objectiveArc T.c₂ T.c₁ T.c₃, IlluminatesAmong T.discSet T.c₂ p q) ∧
  (∀ p ∈ objectiveArc T.c₃ T.c₁ T.c₂, IlluminatesAmong T.discSet T.c₃ p q)

theorem mem_feasibleRegion_iff (T : DiscTriple) {x : Plane} :
    x ∈ T.feasibleRegion ↔ x ∈ Papers.arxiv_2503_20440.feasibleRegion T.c₁ T.c₂ T.c₃ := by rfl

theorem illuminatesAllArcs_iff (T : DiscTriple) {q : Plane} :
    T.IlluminatesAllArcs q ↔
      (∀ p ∈ objectiveArc T.c₁ T.c₂ T.c₃, IlluminatesAmong {T.c₁, T.c₂, T.c₃} T.c₁ p q) ∧
      (∀ p ∈ objectiveArc T.c₂ T.c₁ T.c₃, IlluminatesAmong {T.c₁, T.c₂, T.c₃} T.c₂ p q) ∧
      (∀ p ∈ objectiveArc T.c₃ T.c₁ T.c₂, IlluminatesAmong {T.c₁, T.c₂, T.c₃} T.c₃ p q) := by
  rfl

/-- Every disc triple has a compact convex polytope feasible region (Lemma 3). -/
theorem isPolytope (T : DiscTriple) : Cslib.Polyhedra.IsPolytope T.feasibleRegion :=
  feasibleRegion_isPolytope T.nonoverlapping₁₂ T.nonoverlapping₂₃ T.nonoverlapping₁₃
    T.affineIndependent

/-- Every disc triple has a convex feasible region. -/
theorem convex_feasibleRegion (T : DiscTriple) : Convex ℝ T.feasibleRegion :=
  Papers.arxiv_2503_20440.convex_feasibleRegion T.c₁ T.c₂ T.c₃

/-- Every disc triple has a nonempty feasible region, witnessed by its radical center. -/
theorem feasibleRegion_nonempty (T : DiscTriple) : T.feasibleRegion.Nonempty :=
  ⟨radicalCenter T.c₁ T.c₂ T.c₃,
    interior_subset (radicalCenter_mem_interior_feasibleRegion
      T.nonoverlapping₁₂ T.nonoverlapping₂₃ T.nonoverlapping₁₃ T.affineIndependent)⟩

/-- Every point of `T.feasibleRegion` illuminates all three objective arcs of `T` (Theorem 1). -/
theorem illuminatesAllArcs_of_mem (T : DiscTriple) {q : Plane} (hq : q ∈ T.feasibleRegion) :
    T.IlluminatesAllArcs q :=
  feasibleRegion_illuminates_all_objectiveArcs
    T.nonoverlapping₁₂ T.nonoverlapping₂₃ T.nonoverlapping₁₃ hq

end DiscTriple

/-! ### Corollary 1: Overlapping Feasible Regions (`main.tex:287-295`) -/

/-- The common intersection $\bigcap_{T \in S} F(T)$ of the feasible regions of a finite set of
disc triples. -/
def interFeasibleRegion (S : Finset DiscTriple) : Set Plane :=
  ⋂ T ∈ S, T.feasibleRegion

theorem mem_interFeasibleRegion_iff {S : Finset DiscTriple} {q : Plane} :
    q ∈ interFeasibleRegion S ↔ ∀ T ∈ S, q ∈ T.feasibleRegion := by
  simp only [interFeasibleRegion, Set.mem_iInter]

theorem interFeasibleRegion_singleton (T : DiscTriple) :
    interFeasibleRegion {T} = T.feasibleRegion := by
  ext q
  simp only [mem_interFeasibleRegion_iff, Finset.mem_singleton, forall_eq]

private theorem interFeasibleRegion_insert [DecidableEq DiscTriple] (T : DiscTriple)
    (S : Finset DiscTriple) :
    interFeasibleRegion (insert T S) = T.feasibleRegion ∩ interFeasibleRegion S := by
  ext q
  simp only [mem_interFeasibleRegion_iff, Finset.mem_insert, Set.mem_inter_iff, forall_eq_or_imp]

private theorem interFeasibleRegion_pair [DecidableEq DiscTriple] (T₁ T₂ : DiscTriple) :
    interFeasibleRegion {T₁, T₂} = T₁.feasibleRegion ∩ T₂.feasibleRegion := by
  rw [interFeasibleRegion_insert, interFeasibleRegion_singleton]

/-- The intersection of any finite set of feasible regions is convex. -/
theorem convex_interFeasibleRegion (S : Finset DiscTriple) :
    Convex ℝ (interFeasibleRegion S) := by
  rw [interFeasibleRegion]
  exact convex_iInter fun T ↦ convex_iInter fun _ ↦ T.convex_feasibleRegion

/-- Any finite nonempty intersection of feasible regions is again a compact convex polytope
(`main.tex:287`, via `Cslib.Polyhedra.IsPolytope.inter`). -/
theorem interFeasibleRegion_isPolytope {S : Finset DiscTriple} (hS : S.Nonempty) :
    Cslib.Polyhedra.IsPolytope (interFeasibleRegion S) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton T =>
    rw [interFeasibleRegion_singleton]
    exact T.isPolytope
  | cons T S hT hS ih =>
    rw [Finset.cons_eq_insert, interFeasibleRegion_insert]
    exact T.isPolytope.inter ih

/-- **Corollary 1** (`main.tex:289-295`, indexed family form): any point in the intersection of a
family of overlapping feasible regions illuminates all objective arcs of every feasible region in
the family. -/
theorem iInter_feasibleRegion_illuminates_all_objectiveArcs {ι : Type*}
    (T : ι → DiscTriple) {q : Plane} (hq : q ∈ ⋂ i, (T i).feasibleRegion) (i : ι) :
    (T i).IlluminatesAllArcs q :=
  (T i).illuminatesAllArcs_of_mem (Set.mem_iInter.mp hq i)

/-- **Corollary 1** (`main.tex:289-295`, finite-set form): any point in `interFeasibleRegion S`
illuminates all objective arcs of every `T ∈ S`. -/
theorem interFeasibleRegion_illuminates_all_objectiveArcs {S : Finset DiscTriple}
    {q : Plane} (hq : q ∈ interFeasibleRegion S) {T : DiscTriple} (hT : T ∈ S) :
    T.IlluminatesAllArcs q :=
  T.illuminatesAllArcs_of_mem (mem_interFeasibleRegion_iff.mp hq T hT)

/-- The vertex centroid (`Cslib.Polyhedra.vertexCentroid`) of a nonempty finite intersection of
feasible regions lies in that intersection. -/
theorem vertexCentroid_mem_interFeasibleRegion {S : Finset DiscTriple} (hS : S.Nonempty)
    (hne : (interFeasibleRegion S).Nonempty) :
    Cslib.Polyhedra.vertexCentroid (interFeasibleRegion S) ∈ interFeasibleRegion S :=
  Cslib.Polyhedra.vertexCentroid_mem (interFeasibleRegion_isPolytope hS) hne

/-- The vertex centroid of a nonempty finite intersection of feasible regions illuminates all
objective arcs of every constituent disc triple (Algorithm 1 Step 10 + Corollary 1). -/
theorem vertexCentroid_interFeasibleRegion_illuminates {S : Finset DiscTriple} (hS : S.Nonempty)
    (hne : (interFeasibleRegion S).Nonempty) {T : DiscTriple} (hT : T ∈ S) :
    T.IlluminatesAllArcs (Cslib.Polyhedra.vertexCentroid (interFeasibleRegion S)) :=
  interFeasibleRegion_illuminates_all_objectiveArcs
    (vertexCentroid_mem_interFeasibleRegion hS hne) hT

/-! ### Algorithm 1: Greedy Merging and Centroid Placement (`main.tex:299-317`) -/

/-- All nonempty subsets `G ⊆ F` whose feasible regions have a nonempty common intersection. -/
def feasibleSubgroups (F : Finset DiscTriple) : Finset (Finset DiscTriple) := by
  classical
  exact F.powerset.filter fun G ↦ G.Nonempty ∧ (interFeasibleRegion G).Nonempty

theorem mem_feasibleSubgroups_iff {F G : Finset DiscTriple} :
    G ∈ feasibleSubgroups F ↔ G ⊆ F ∧ G.Nonempty ∧ (interFeasibleRegion G).Nonempty := by
  classical
  simp only [feasibleSubgroups, Finset.mem_filter, Finset.mem_powerset]

theorem singleton_mem_feasibleSubgroups {F : Finset DiscTriple} {T : DiscTriple} (hT : T ∈ F) :
    {T} ∈ feasibleSubgroups F := by
  rw [mem_feasibleSubgroups_iff]
  refine ⟨Finset.singleton_subset_iff.mpr hT, Finset.singleton_nonempty T, ?_⟩
  rw [interFeasibleRegion_singleton]
  exact T.feasibleRegion_nonempty

theorem feasibleSubgroups_nonempty {F : Finset DiscTriple} (hF : F.Nonempty) :
    (feasibleSubgroups F).Nonempty := by
  obtain ⟨T, hT⟩ := hF
  exact ⟨{T}, singleton_mem_feasibleSubgroups hT⟩

/-- Greedy Step 7–8 selector of Algorithm 1: given a nonempty remaining set `F` of disc triples,
choose a maximum-cardinality nonempty subset `G ⊆ F` with nonempty common feasible intersection. -/
def chooseLargestFeasibleGroup (F : Finset DiscTriple) (hF : F.Nonempty) : Finset DiscTriple :=
  (Finset.exists_max_image (feasibleSubgroups F) Finset.card
    (feasibleSubgroups_nonempty hF)).choose

theorem chooseLargestFeasibleGroup_mem (F : Finset DiscTriple) (hF : F.Nonempty) :
    chooseLargestFeasibleGroup F hF ∈ feasibleSubgroups F :=
  (Finset.exists_max_image (feasibleSubgroups F) Finset.card
    (feasibleSubgroups_nonempty hF)).choose_spec.1

theorem chooseLargestFeasibleGroup_subset (F : Finset DiscTriple) (hF : F.Nonempty) :
    chooseLargestFeasibleGroup F hF ⊆ F :=
  (mem_feasibleSubgroups_iff.mp (chooseLargestFeasibleGroup_mem F hF)).1

theorem chooseLargestFeasibleGroup_nonempty (F : Finset DiscTriple) (hF : F.Nonempty) :
    (chooseLargestFeasibleGroup F hF).Nonempty :=
  (mem_feasibleSubgroups_iff.mp (chooseLargestFeasibleGroup_mem F hF)).2.1

theorem chooseLargestFeasibleGroup_inter_nonempty (F : Finset DiscTriple) (hF : F.Nonempty) :
    (interFeasibleRegion (chooseLargestFeasibleGroup F hF)).Nonempty :=
  (mem_feasibleSubgroups_iff.mp (chooseLargestFeasibleGroup_mem F hF)).2.2

theorem card_le_chooseLargestFeasibleGroup (F : Finset DiscTriple) (hF : F.Nonempty)
    {H : Finset DiscTriple} (hH : H ∈ feasibleSubgroups F) :
    H.card ≤ (chooseLargestFeasibleGroup F hF).card :=
  (Finset.exists_max_image (feasibleSubgroups F) Finset.card
    (feasibleSubgroups_nonempty hF)).choose_spec.2 H hH

private def eraseGroup (F G : Finset DiscTriple) : Finset DiscTriple := by
  classical
  exact F \ G

private theorem eraseGroup_eq [DecidableEq DiscTriple] (F G : Finset DiscTriple) :
    eraseGroup F G = F \ G := by
  ext x
  simp only [eraseGroup, Finset.mem_sdiff]

private theorem card_eraseGroup_chooseLargest_lt (F : Finset DiscTriple) (hF : F.Nonempty) :
    (eraseGroup F (chooseLargestFeasibleGroup F hF)).card < F.card := by
  classical
  rw [eraseGroup_eq]
  have hsub := chooseLargestFeasibleGroup_subset F hF
  have hne := chooseLargestFeasibleGroup_nonempty F hF
  rw [Finset.card_sdiff_of_subset hsub]
  have hpos : 0 < (chooseLargestFeasibleGroup F hF).card := Finset.card_pos.mpr hne
  have hle : (chooseLargestFeasibleGroup F hF).card ≤ F.card := Finset.card_le_card hsub
  omega

private theorem card_sdiff_chooseLargest_lt [DecidableEq DiscTriple]
    (F : Finset DiscTriple) (hF : F.Nonempty) :
    (F \ chooseLargestFeasibleGroup F hF).card < F.card := by
  rw [← eraseGroup_eq]
  exact card_eraseGroup_chooseLargest_lt F hF

/-- Greedy merging loop of **Algorithm 1** (`main.tex:309-315`): repeatedly selects a
maximum-cardinality nonempty overlapping group `G ⊆ F`, records it, and recurses on `F \ G`
until `F` is empty. -/
def greedyMergeGroups (F : Finset DiscTriple) : List (Finset DiscTriple) :=
  if hF : F.Nonempty then
    let G := chooseLargestFeasibleGroup F hF
    G :: greedyMergeGroups (eraseGroup F G)
  else
    []
termination_by F.card
decreasing_by exact card_eraseGroup_chooseLargest_lt F hF

/-- Output set $Q$ of merged feasible regions computed by **Algorithm 1** (`main.tex:301, 312`). -/
def algorithm1Regions (F : Finset DiscTriple) : List (Set Plane) :=
  (greedyMergeGroups F).map interFeasibleRegion

/-- Output set $R$ of illuminating point coordinates (vertex centroids of regions in $Q$) computed
by **Algorithm 1** (`main.tex:301, 314-315`). -/
def algorithm1Points (F : Finset DiscTriple) : List Plane :=
  (algorithm1Regions F).map Cslib.Polyhedra.vertexCentroid

theorem greedyMergeGroups_empty : greedyMergeGroups ∅ = [] := by
  rw [greedyMergeGroups]
  simp

private theorem greedyMergeGroups_cons [DecidableEq DiscTriple] (F : Finset DiscTriple)
    (hF : F.Nonempty) :
    greedyMergeGroups F =
      chooseLargestFeasibleGroup F hF ::
        greedyMergeGroups (F \ chooseLargestFeasibleGroup F hF) := by
  conv_lhs => rw [greedyMergeGroups]
  simp only [hF, ↓reduceDIte, eraseGroup_eq]

/-- Every group produced by `greedyMergeGroups F` is a nonempty subset of `F` with nonempty
common feasible intersection. -/
theorem greedyMergeGroups_spec (F : Finset DiscTriple) :
    ∀ G ∈ greedyMergeGroups F, G ⊆ F ∧ G.Nonempty ∧ (interFeasibleRegion G).Nonempty := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    by_cases hF : F.Nonempty
    · rw [greedyMergeGroups_cons F hF]
      intro G hG
      simp only [List.mem_cons] at hG
      rcases hG with rfl | hG_tail
      · exact ⟨chooseLargestFeasibleGroup_subset F hF,
          chooseLargestFeasibleGroup_nonempty F hF,
          chooseLargestFeasibleGroup_inter_nonempty F hF⟩
      · have hlt : (F \ chooseLargestFeasibleGroup F hF).card < n := by
          rw [← hn]; exact card_sdiff_chooseLargest_lt F hF
        obtain ⟨hsub, hne, hinter⟩ :=
          ih _ hlt (F \ chooseLargestFeasibleGroup F hF) rfl G hG_tail
        exact ⟨hsub.trans Finset.sdiff_subset, hne, hinter⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, greedyMergeGroups_empty]
      intro G hG
      simp at hG

/-- Every input disc triple `T ∈ F` is covered by some merged group in `greedyMergeGroups F`. -/
theorem greedyMergeGroups_covers (F : Finset DiscTriple) {T : DiscTriple} (hT : T ∈ F) :
    ∃ G ∈ greedyMergeGroups F, T ∈ G := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    have hF : F.Nonempty := ⟨T, hT⟩
    rw [greedyMergeGroups_cons F hF]
    by_cases hTG : T ∈ chooseLargestFeasibleGroup F hF
    · exact ⟨chooseLargestFeasibleGroup F hF, List.mem_cons_self, hTG⟩
    · have hlt : (F \ chooseLargestFeasibleGroup F hF).card < n := by
        rw [← hn]; exact card_sdiff_chooseLargest_lt F hF
      have hTsdiff : T ∈ F \ chooseLargestFeasibleGroup F hF :=
        Finset.mem_sdiff.mpr ⟨hT, hTG⟩
      obtain ⟨G, hGmem, hTG'⟩ :=
        ih _ hlt (F \ chooseLargestFeasibleGroup F hF) hTsdiff rfl
      exact ⟨G, List.mem_cons_of_mem _ hGmem, hTG'⟩

/-- Every merged region `J ∈ algorithm1Regions F` (output $Q$) is a nonempty compact convex
polytope (`Cslib.Polyhedra.IsPolytope`). -/
theorem algorithm1Regions_isPolytope_and_nonempty (F : Finset DiscTriple)
    {J : Set Plane} (hJ : J ∈ algorithm1Regions F) :
    Cslib.Polyhedra.IsPolytope J ∧ J.Nonempty := by
  simp only [algorithm1Regions, List.mem_map] at hJ
  obtain ⟨G, hG, rfl⟩ := hJ
  obtain ⟨_, hGne, hinter⟩ := greedyMergeGroups_spec F G hG
  exact ⟨interFeasibleRegion_isPolytope hGne, hinter⟩

/-- **Algorithm 1 soundness** (`main.tex:300-317`): for every input disc triple `T ∈ F`, the output
set `R = algorithm1Points F` contains a vertex centroid `q` lying inside `T.feasibleRegion` that
illuminates all three objective arcs of `T`. -/
theorem algorithm1_soundness (F : Finset DiscTriple) {T : DiscTriple} (hT : T ∈ F) :
    ∃ q ∈ algorithm1Points F, q ∈ T.feasibleRegion ∧ T.IlluminatesAllArcs q := by
  obtain ⟨G, hGmem, hTG⟩ := greedyMergeGroups_covers F hT
  obtain ⟨_, hGne, hinter⟩ := greedyMergeGroups_spec F G hGmem
  set q := Cslib.Polyhedra.vertexCentroid (interFeasibleRegion G)
  have hqR : q ∈ algorithm1Points F := by
    simp only [algorithm1Points, algorithm1Regions, List.mem_map]
    exact ⟨interFeasibleRegion G, ⟨G, hGmem, rfl⟩, rfl⟩
  have hqG : q ∈ interFeasibleRegion G := vertexCentroid_mem_interFeasibleRegion hGne hinter
  exact ⟨q, hqR, mem_interFeasibleRegion_iff.mp hqG T hTG,
    vertexCentroid_interFeasibleRegion_illuminates hGne hinter hTG⟩

/-- The number of illuminating points equals the number of merged feasible regions (`|R| = |Q|`). -/
theorem algorithm1Points_length_eq_regions (F : Finset DiscTriple) :
    (algorithm1Points F).length = (algorithm1Regions F).length := by
  simp only [algorithm1Points, List.length_map]

private theorem greedyMergeGroups_length_le_card (F : Finset DiscTriple) :
    (greedyMergeGroups F).length ≤ F.card := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    by_cases hF : F.Nonempty
    · rw [greedyMergeGroups_cons F hF, List.length_cons]
      have hsub := chooseLargestFeasibleGroup_subset F hF
      have hne := chooseLargestFeasibleGroup_nonempty F hF
      have hlt : (F \ chooseLargestFeasibleGroup F hF).card < n := by
        rw [← hn]; exact card_sdiff_chooseLargest_lt F hF
      have hrec := ih _ hlt (F \ chooseLargestFeasibleGroup F hF) rfl
      have hcard_sdiff : (F \ chooseLargestFeasibleGroup F hF).card =
          F.card - (chooseLargestFeasibleGroup F hF).card := Finset.card_sdiff_of_subset hsub
      have hpos : 1 ≤ (chooseLargestFeasibleGroup F hF).card := Finset.card_pos.mpr hne
      have hle : (chooseLargestFeasibleGroup F hF).card ≤ F.card := Finset.card_le_card hsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, greedyMergeGroups_empty]
      simp

/-- Algorithm 1 never outputs more illuminating points than input triangles (`|R| ≤ |F|`). -/
theorem algorithm1Points_length_le_card (F : Finset DiscTriple) :
    (algorithm1Points F).length ≤ F.card := by
  have hlen : (algorithm1Points F).length = (greedyMergeGroups F).length := by
    simp only [algorithm1Points, algorithm1Regions, List.length_map]
  rw [hlen]
  exact greedyMergeGroups_length_le_card F

/-- **Strict compression theorem** (`main.tex:297`): whenever `F` contains two distinct disc triples
whose feasible regions overlap, Algorithm 1 strictly reduces the number of illuminating points
(`|R| < |F|`). -/
theorem algorithm1Points_length_lt_card_of_overlap {F : Finset DiscTriple}
    {T₁ T₂ : DiscTriple} (hT₁ : T₁ ∈ F) (hT₂ : T₂ ∈ F) (hne : T₁ ≠ T₂)
    (hoverlap : (T₁.feasibleRegion ∩ T₂.feasibleRegion).Nonempty) :
    (algorithm1Points F).length < F.card := by
  classical
  have hF : F.Nonempty := ⟨T₁, hT₁⟩
  have hpair_mem : ({T₁, T₂} : Finset DiscTriple) ∈ feasibleSubgroups F := by
    rw [mem_feasibleSubgroups_iff]
    refine ⟨?_, Finset.insert_nonempty T₁ {T₂}, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rwa [interFeasibleRegion_pair]
  have hcard2 : 2 ≤ (chooseLargestFeasibleGroup F hF).card := by
    have hle := card_le_chooseLargestFeasibleGroup F hF hpair_mem
    rwa [Finset.card_pair hne] at hle
  have hsub := chooseLargestFeasibleGroup_subset F hF
  have hcard_le : (chooseLargestFeasibleGroup F hF).card ≤ F.card := Finset.card_le_card hsub
  have hlen : (algorithm1Points F).length =
      (algorithm1Points (F \ chooseLargestFeasibleGroup F hF)).length + 1 := by
    simp only [algorithm1Points, algorithm1Regions, greedyMergeGroups_cons F hF, List.map_cons,
      List.length_cons]
  have hrec := algorithm1Points_length_le_card (F \ chooseLargestFeasibleGroup F hF)
  have hsdiff : (F \ chooseLargestFeasibleGroup F hF).card =
      F.card - (chooseLargestFeasibleGroup F hF).card := Finset.card_sdiff_of_subset hsub
  omega

/-! ### Concrete 4-Disc, 2-Triangle Overlapping Witness -/

/-- Joint non-vacuity and compression witness for **Corollary 1** and **Algorithm 1**: four
unit-radius circular discs at the corners of the $16 \times 12$ rectangle form two distinct
non-degenerate triangles `T₁ = (C₁, C₂, C₃)` and `T₂ = (C₄, C₃, C₂)` whose feasible regions both
contain `(8, 6)` (their shared Voronoi / radical center). Algorithm 1 merges `F = {T₁, T₂}` into a
single convex polytope region and outputs a single illuminating centroid (`length = 1 < 2`) that
illuminates all objective arcs of both triangles. -/
theorem exists_overlapping_feasibleRegions_compressed :
    ∃ (T₁ T₂ : DiscTriple) (F : Finset DiscTriple),
      T₁ ≠ T₂ ∧
      (∀ T : DiscTriple, T ∈ F ↔ T = T₁ ∨ T = T₂) ∧
      F.card = 2 ∧
      (T₁.feasibleRegion ∩ T₂.feasibleRegion).Nonempty ∧
      (algorithm1Points F).length = 1 ∧
      ∃ q ∈ algorithm1Points F,
        q ∈ T₁.feasibleRegion ∩ T₂.feasibleRegion ∧
        T₁.IlluminatesAllArcs q ∧ T₂.IlluminatesAllArcs q := by
  classical
  let c₁ : Plane := mkPlane 0 0
  let c₂ : Plane := mkPlane 16 0
  let c₃ : Plane := mkPlane 0 12
  let c₄ : Plane := mkPlane 16 12
  let D₁ : CircularDisc := ⟨⟨c₁, 1⟩, by norm_num⟩
  let D₂ : CircularDisc := ⟨⟨c₂, 1⟩, by norm_num⟩
  let D₃ : CircularDisc := ⟨⟨c₃, 1⟩, by norm_num⟩
  let D₄ : CircularDisc := ⟨⟨c₄, 1⟩, by norm_num⟩
  have hdist : ∀ a b : Plane, ∀ d : ℝ, 0 ≤ d →
      (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = d ^ 2 → dist a b = d := fun a b d hd hsq ↦ by
    have h : dist a b ^ 2 = d ^ 2 := by rw [dist_sq_plane_eq]; exact hsq
    nlinarith [dist_nonneg (x := a) (y := b)]
  have hd12 : dist c₁ c₂ = 16 := hdist c₁ c₂ 16 (by norm_num) (by norm_num [c₁, c₂])
  have hd23 : dist c₂ c₃ = 20 := hdist c₂ c₃ 20 (by norm_num) (by norm_num [c₂, c₃])
  have hd13 : dist c₁ c₃ = 12 := hdist c₁ c₃ 12 (by norm_num) (by norm_num [c₁, c₃])
  have hd43 : dist c₄ c₃ = 16 := hdist c₄ c₃ 16 (by norm_num) (by norm_num [c₄, c₃])
  have hd42 : dist c₄ c₂ = 12 := hdist c₄ c₂ 12 (by norm_num) (by norm_num [c₄, c₂])
  have hn12 : Nonoverlapping D₁ D₂ := nonoverlapping_iff_radius_add_lt_dist.mpr (by
    change (1 : ℝ) + 1 < dist c₁ c₂; rw [hd12]; norm_num)
  have hn23 : Nonoverlapping D₂ D₃ := nonoverlapping_iff_radius_add_lt_dist.mpr (by
    change (1 : ℝ) + 1 < dist c₂ c₃; rw [hd23]; norm_num)
  have hn13 : Nonoverlapping D₁ D₃ := nonoverlapping_iff_radius_add_lt_dist.mpr (by
    change (1 : ℝ) + 1 < dist c₁ c₃; rw [hd13]; norm_num)
  have hn43 : Nonoverlapping D₄ D₃ := nonoverlapping_iff_radius_add_lt_dist.mpr (by
    change (1 : ℝ) + 1 < dist c₄ c₃; rw [hd43]; norm_num)
  have hn32 : Nonoverlapping D₃ D₂ := hn23.symm
  have hn42 : Nonoverlapping D₄ D₂ := nonoverlapping_iff_radius_add_lt_dist.mpr (by
    change (1 : ℝ) + 1 < dist c₄ c₂; rw [hd42]; norm_num)
  have haff1 : AffineIndependent ℝ ![D₁.center, D₂.center, D₃.center] := by
    rw [affineIndependent_iff_det2_ne_zero, det2_eq_coords]
    simp only [PiLp.sub_apply, D₁, D₂, D₃, c₁, c₂, c₃, mkPlane_apply_zero, mkPlane_apply_one]
    norm_num
  have haff2 : AffineIndependent ℝ ![D₄.center, D₃.center, D₂.center] := by
    rw [affineIndependent_iff_det2_ne_zero, det2_eq_coords]
    simp only [PiLp.sub_apply, D₄, D₃, D₂, c₄, c₃, c₂, mkPlane_apply_zero, mkPlane_apply_one]
    norm_num
  let T₁ : DiscTriple := ⟨D₁, D₂, D₃, hn12, hn23, hn13, haff1⟩
  let T₂ : DiscTriple := ⟨D₄, D₃, D₂, hn43, hn32, hn42, haff2⟩
  have hTne : T₁ ≠ T₂ := by
    intro h
    have h0 := congrArg (fun T : DiscTriple ↦ T.c₁.center 0) h
    simp only [T₁, T₂, D₁, D₄, c₁, c₄, mkPlane_apply_zero] at h0
    norm_num at h0
  let o : Plane := mkPlane 8 6
  have hpow : ∀ D : CircularDisc, D.radius = 1 → dist o D.center = 10 →
      laguerreDistance o D = 99 := fun D hr hd ↦ by
    rw [laguerreDistance_eq, hd, hr]; norm_num
  have hp1 : laguerreDistance o D₁ = 99 := hpow D₁ rfl
    (hdist o c₁ 10 (by norm_num) (by norm_num [o, c₁]))
  have hp2 : laguerreDistance o D₂ = 99 := hpow D₂ rfl
    (hdist o c₂ 10 (by norm_num) (by norm_num [o, c₂]))
  have hp3 : laguerreDistance o D₃ = 99 := hpow D₃ rfl
    (hdist o c₃ 10 (by norm_num) (by norm_num [o, c₃]))
  have hp4 : laguerreDistance o D₄ = 99 := hpow D₄ rfl
    (hdist o c₄ 10 (by norm_num) (by norm_num [o, c₄]))
  have ho1 : o ∈ T₁.feasibleRegion := by
    have heq : o = radicalCenter D₁ D₂ D₃ :=
      eq_radicalCenter_of_laguerreDistance_eq haff1 (hp1.trans hp2.symm) (hp2.trans hp3.symm)
    rw [heq]
    exact interior_subset (radicalCenter_mem_interior_feasibleRegion hn12 hn23 hn13 haff1)
  have ho2 : o ∈ T₂.feasibleRegion := by
    have heq : o = radicalCenter D₄ D₃ D₂ :=
      eq_radicalCenter_of_laguerreDistance_eq haff2 (hp4.trans hp3.symm) (hp3.trans hp2.symm)
    rw [heq]
    exact interior_subset (radicalCenter_mem_interior_feasibleRegion hn43 hn32 hn42 haff2)
  have hoverlap : (T₁.feasibleRegion ∩ T₂.feasibleRegion).Nonempty := ⟨o, ho1, ho2⟩
  let F : Finset DiscTriple := {T₁, T₂}
  have hFmem : ∀ T : DiscTriple, T ∈ F ↔ T = T₁ ∨ T = T₂ := fun T ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_singleton]
  have hT₁F : T₁ ∈ F := (hFmem T₁).mpr (Or.inl rfl)
  have hT₂F : T₂ ∈ F := (hFmem T₂).mpr (Or.inr rfl)
  have hFcard : F.card = 2 := Finset.card_pair hTne
  have hlt : (algorithm1Points F).length < F.card :=
    algorithm1Points_length_lt_card_of_overlap hT₁F hT₂F hTne hoverlap
  have hpos : 0 < (algorithm1Points F).length := by
    obtain ⟨q, hqR, _, _⟩ := algorithm1_soundness F hT₁F
    exact List.length_pos_of_mem hqR
  have hlen1 : (algorithm1Points F).length = 1 := by omega
  obtain ⟨q, hqR, hq1, hill1⟩ := algorithm1_soundness F hT₁F
  obtain ⟨q', hq'R, hq2, hill2⟩ := algorithm1_soundness F hT₂F
  have hqq' : q = q' := by
    rcases List.length_eq_one_iff.mp hlen1 with ⟨x, hx⟩
    rw [hx, List.mem_singleton] at hqR hq'R
    exact hqR.trans hq'R.symm
  subst hqq'
  exact ⟨T₁, T₂, F, hTne, hFmem, hFcard, hoverlap, hlen1, q, hqR, ⟨hq1, hq2⟩, hill1, hill2⟩

end

end Papers.arxiv_2503_20440
