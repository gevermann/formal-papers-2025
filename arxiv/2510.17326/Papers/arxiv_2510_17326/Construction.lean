module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Yu, Jiabao Jin, Xiaoyao Zhong, Peng
   Cheng, Lei Chen, Zhitao Shen, Jingkuan Song, Hengtao Shen, Xuemin Lin, "Approximate Nearest
   Neighbor Search of Large Scale Vectors on Distributed Storage", arXiv:2510.17326,
   https://arxiv.org/abs/2510.17326. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17326.Defs

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Index Construction: Naive PAG, DRS, Graph-based Redundancy, and CIC

This module formalizes the index construction algorithms and structural invariants from
Section 4 of *Approximate Nearest Neighbor Search of Large Scale Vectors on Distributed Storage*
(`arXiv:2510.17326`):

- Section 4.1 & Algorithm 2 (`algo:naive_pag_build`, `main.tex:576-594`, `617-618`): naive PAG
  partitioning and its equivalence with 0-iteration Voronoi / K-means partitioning under exact
  nearest-neighbor retrieval.
- Section 4.2 & Algorithm 3 (`algo:drs`, `main.tex:596-758`): Dynamic Representation Selection
  (DRS) capacity bounds, adaptive capped radii, partition disjointness, cardinality conservation,
  and necessary point promotion.
- Section 4.3 & Definition 5 (`def:rng`, `main.tex:778-848`): acyclicity of RNG occlusion,
  preservation of nearest aggregation points, `60°` (`inner ≤ (1/2)‖u‖‖v‖`) angular separation of
  non-occluding pairs, and greedy RNG redundancy selection.
- Section 4.4 & Algorithm 4 (`algo:cic`, `main.tex:850-931`): Concurrent Index Construction
  distance-threshold partition filtering and pruned merged proximity graph validity.

## Main definitions

- `naivePagPartitionList`: residual partition list produced by Algorithm 2.
- `drsCapacity`, `drsCappedRadius`, `DrsState`, `DrsValid`, `drsStep`, `drsRun`: Dynamic
  Representation Selection state, invariant, step, and full loop (Algorithm 3).
- `rngSelect`: greedy RNG-based redundant partition selector (Section 4.3).
- `CicPartitionFilter`, `cicPrunedGraph`: CIC neighboring-partition filter and pruned merged
  proximity graph (Section 4.4, Algorithm 4).

## Main results

- `naivePag_voronoi_of_exact_nn`: exact NN assignment in Algorithm 2 places every residual point
  in the Voronoi cell of its assigned aggregation point (`main.tex:617-618`).
- `drsRun_valid`, `drsRun_covered`, `drsRun_card_conservation`, `drsRun_agg_card_lower_bound`,
  `drsRun_promotion_necessary`, `drsRun_isPointAggregationGraph`: soundness, capacity/radius
  invariants, and PAG validity of DRS (Algorithm 3).
- `rngOccludes_wellFounded`, `not_rngOccludes_of_isNearestNeighbor`, `rngNonOccluded_inner_le`,
  `rngSelect_pairwise_not_occludes`: acyclicity, angular separation, and independent-set
  properties of RNG-based redundancy (Definition 5).
- `cicPartitionFilter_self`, `cicPartitionFilter_of_closer`, `cicPrunedGraph_isProximityGraph`:
  properties of CIC partition filtering and graph merging (Algorithm 4).
-/

public section

namespace Papers.arxiv_2510_17326

/-! ### Algorithm 2: Naive PAG Construction & Voronoi Property (`main.tex:576-594, 617-618`) -/

section NaivePag

variable {d : ℕ}

/-- The partition list `L(a)` built by Algorithm 2 (`algo:naive_pag_build`, `main.tex:576-594`)
from a residual-to-aggregation assignment `assign`. -/
noncomputable def naivePagPartitionList {X Xa : Finset (EuclideanSpace ℝ (Fin d))}
    (assign : { v : X // v.1 ∉ Xa } → Xa) (a : Xa) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact (X \ Xa).filter (fun x ↦ ∃ (hx : x ∈ X) (hxa : x ∉ Xa), assign ⟨⟨x, hx⟩, hxa⟩ = a)

/-- Membership characterization for `naivePagPartitionList`. -/
theorem mem_naivePagPartitionList_iff {X Xa : Finset (EuclideanSpace ℝ (Fin d))}
    {assign : { v : X // v.1 ∉ Xa } → Xa} {a : Xa} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ naivePagPartitionList assign a ↔
      ∃ (hx : x ∈ X) (hxa : x ∉ Xa), assign ⟨⟨x, hx⟩, hxa⟩ = a := by
  classical
  unfold naivePagPartitionList
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨hx, hxa, heq⟩
    exact ⟨⟨hx, hxa⟩, hx, hxa, heq⟩

/-- The partition lists of Algorithm 2 coincide with the canonical PAG partition lists of
`pagGraphOfAssignment`. -/
theorem naivePagPartitionList_eq_pag {X Xa : Finset (EuclideanSpace ℝ (Fin d))}
    {θ r : ℝ} {Gp : SimpleGraph Xa} (hsub : Xa ⊆ X) (hGp : IsProximityGraph Xa θ Gp)
    (assign : { v : X // v.1 ∉ Xa } → Xa)
    (hrad : ∀ v : { v : X // v.1 ∉ Xa }, sqEuclideanDist (assign v).1 v.1.1 ≤ r) (a : Xa) :
    naivePagPartitionList assign a =
      (isPointAggregationGraph_ofAssignment hsub hGp assign hrad).partitionList a := by
  ext x
  rw [mem_naivePagPartitionList_iff,
    (isPointAggregationGraph_ofAssignment hsub hGp assign hrad).mem_partitionList_iff]
  constructor
  · rintro ⟨hx, hxa, heq⟩
    refine ⟨hx, hxa, ?_⟩
    rw [pagGraphOfAssignment_adj_cross_iff (u := ⟨a.1, hsub a.2⟩) (v := ⟨x, hx⟩) a.2 hxa]
    exact congrArg Subtype.val heq
  · rintro ⟨hx, hxa, hadj⟩
    rw [pagGraphOfAssignment_adj_cross_iff (u := ⟨a.1, hsub a.2⟩) (v := ⟨x, hx⟩) a.2 hxa] at hadj
    exact ⟨hx, hxa, Subtype.ext hadj⟩

/-- Voronoi / 0-iteration K-means property (`main.tex:617-618`): if Algorithm 2 assigns each
residual vector to an exact nearest neighbor in `Xa`, then every vector in partition `L(a)` lies
in the closed Voronoi cell of `a` with respect to `Xa`. -/
theorem naivePag_voronoi_of_exact_nn {X Xa : Finset (EuclideanSpace ℝ (Fin d))}
    {assign : { v : X // v.1 ∉ Xa } → Xa}
    (hNN : ∀ v : { v : X // v.1 ∉ Xa }, IsNearestNeighbor Xa v.1.1 (assign v).1)
    {a : Xa} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ naivePagPartitionList assign a) :
    ∀ b ∈ Xa, sqEuclideanDist x a.1 ≤ sqEuclideanDist x b := by
  obtain ⟨hxX, hxXa, heq⟩ := mem_naivePagPartitionList_iff.mp hx
  intro b hb
  have hle := (hNN ⟨⟨x, hxX⟩, hxXa⟩).le hb
  rw [heq] at hle
  rwa [sqEuclideanDist_comm x a.1, sqEuclideanDist_comm x b]

end NaivePag

/-! ### Section 4.2 & Algorithm 3: Dynamic Representation Selection (DRS, `main.tex:596-758`) -/

section Drs

variable {d : ℕ}

/-- Partition capacity bound `c = λ / p` in Dynamic Representation Selection
(`main.tex:652, 712`). -/
noncomputable def drsCapacity (p lam : ℝ) : ℝ :=
  lam / p

/-- For `0 < p` and `λ ≥ 1`, the DRS capacity bound `λ / p` is at least the ideal size `1 / p`. -/
theorem drsCapacity_ge_ideal {p lam : ℝ} (hp : 0 < p) (hlam : 1 ≤ lam) :
    1 / p ≤ drsCapacity p lam := by
  unfold drsCapacity
  exact div_le_div_of_nonneg_right hlam hp.le

/-- For `0 < p < 1` and `λ ≥ 1`, the DRS capacity bound strictly exceeds `1`. -/
theorem one_lt_drsCapacity {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam : 1 ≤ lam) :
    1 < drsCapacity p lam := by
  unfold drsCapacity
  rw [one_lt_div hp0]
  linarith

/-- Adaptive capped aggregation radius `min(d_i, d_o)` computed in Algorithm 3 lines 736–739. -/
noncomputable def drsCappedRadius {α : Type*} (d0 : α → ℝ) (dCap : ℝ) (a : α) : ℝ :=
  min (d0 a) dCap

/-- Each capped radius is bounded above by its initial `γ₁`-percentile neighbor distance. -/
theorem drsCappedRadius_le_initial {α : Type*} (d0 : α → ℝ) (dCap : ℝ) (a : α) :
    drsCappedRadius d0 dCap a ≤ d0 a :=
  min_le_left _ _

/-- Each capped radius is uniformly bounded above by the global `γ₂`-percentile cap `dCap`. -/
theorem drsCappedRadius_le_cap {α : Type*} (d0 : α → ℝ) (dCap : ℝ) (a : α) :
    drsCappedRadius d0 dCap a ≤ dCap :=
  min_le_right _ _

/-- State of Dynamic Representation Selection (Algorithm 3, `main.tex:707-758`):
current aggregation point set `agg` and partition-list map `part`. -/
@[ext]
structure DrsState (d : ℕ) where
  /-- Current set of aggregation points (initial sample plus dynamically promoted points). -/
  agg : Finset (EuclideanSpace ℝ (Fin d))
  /-- Partition list `L(a)` of residual points assigned to aggregation point `a`. -/
  part : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d))

/-- The set of all dataset vectors covered by a DRS state: aggregation points together with
all currently assigned residual points. -/
noncomputable def drsCovered (st : DrsState d) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact st.agg ∪ st.agg.biUnion st.part

/-- Loop invariant for Algorithm 3 (DRS) with dataset `X`, integer partition capacity `cap`,
and aggregation radius map `rad`. -/
structure DrsValid (X : Finset (EuclideanSpace ℝ (Fin d))) (cap : ℕ)
    (rad : EuclideanSpace ℝ (Fin d) → ℝ) (st : DrsState d) : Prop where
  /-- All aggregation points belong to the dataset `X`. -/
  agg_subset : st.agg ⊆ X
  /-- Every residual point in every active partition list belongs to `X`. -/
  part_subset : ∀ a ∈ st.agg, st.part a ⊆ X
  /-- Capacity constraint (`main.tex:652, 744`): each partition list has size at most `cap`. -/
  card_le_cap : ∀ a ∈ st.agg, (st.part a).card ≤ cap
  /-- Distance constraint (`main.tex:653, 744`): every residual point lies within `rad a`. -/
  dist_le_rad : ∀ a ∈ st.agg, ∀ y ∈ st.part a, sqEuclideanDist y a ≤ rad a
  /-- Aggregation points are disjoint from every residual partition list. -/
  disjoint_agg_part : ∀ a ∈ st.agg, Disjoint st.agg (st.part a)
  /-- Distinct aggregation points hold pairwise disjoint residual partition lists. -/
  pairwise_disjoint_part : ∀ a₁ ∈ st.agg, ∀ a₂ ∈ st.agg, a₁ ≠ a₂ →
    Disjoint (st.part a₁) (st.part a₂)

/-- Initial DRS state before iterating over residual points: `agg = Xa`, empty partitions. -/
def drsInit (Xa : Finset (EuclideanSpace ℝ (Fin d))) : DrsState d where
  agg := Xa
  part := fun _ ↦ ∅

/-- The initial DRS state covers exactly `Xa`. -/
theorem drsCovered_init (Xa : Finset (EuclideanSpace ℝ (Fin d))) :
    drsCovered (drsInit Xa) = Xa := by
  classical
  unfold drsCovered drsInit
  simp

/-- The initial DRS state satisfies `DrsValid` for any `Xa ⊆ X`. -/
theorem drsValid_init {X Xa : Finset (EuclideanSpace ℝ (Fin d))} (hsub : Xa ⊆ X)
    (cap : ℕ) (rad : EuclideanSpace ℝ (Fin d) → ℝ) :
    DrsValid X cap rad (drsInit Xa) where
  agg_subset := hsub
  part_subset := fun _ _ ↦ Finset.empty_subset X
  card_le_cap := fun _ _ ↦ Nat.zero_le cap
  dist_le_rad := fun _ _ _ hy ↦ (Finset.notMem_empty _ hy).elim
  disjoint_agg_part := fun _ _ ↦ Finset.disjoint_empty_right _
  pairwise_disjoint_part := fun _ _ _ _ _ ↦ Finset.disjoint_empty_left _

/-- Single iteration of the DRS residual-processing loop (Algorithm 3 lines 741–753):
given candidate aggregation neighbors `cands`, assign `x` to the first candidate `a ∈ st.agg`
satisfying `δ(x, a) ≤ rad a` and `|L(a)| < cap`, or else promote `x` into `st.agg`. -/
noncomputable def drsStep (cap : ℕ) (rad : EuclideanSpace ℝ (Fin d) → ℝ)
    (cands : List (EuclideanSpace ℝ (Fin d))) (st : DrsState d)
    (x : EuclideanSpace ℝ (Fin d)) : DrsState d := by
  classical
  exact
    match cands.find?
      (fun a ↦ decide (a ∈ st.agg ∧ sqEuclideanDist x a ≤ rad a ∧ (st.part a).card < cap)) with
    | some a =>
      { agg := st.agg
        part := fun b ↦ if b = a then insert x (st.part a) else st.part b }
    | none =>
      { agg := insert x st.agg
        part := fun b ↦ if b = x then ∅ else st.part b }

/-- Full sequential DRS loop (Algorithm 3 lines 741–753) over a list of residual points `xs`,
using a candidate-neighbor oracle `candFn` (representing greedy `k`-NN search on the PG). -/
noncomputable def drsRun (cap : ℕ) (rad : EuclideanSpace ℝ (Fin d) → ℝ)
    (candFn : DrsState d → EuclideanSpace ℝ (Fin d) → List (EuclideanSpace ℝ (Fin d)))
    (st : DrsState d) : List (EuclideanSpace ℝ (Fin d)) → DrsState d
  | [] => st
  | x :: xs => drsRun cap rad candFn (drsStep cap rad (candFn st x) st x) xs

/-- A single DRS step never removes existing aggregation points. -/
theorem drsStep_agg_subset (cap : ℕ) (rad : EuclideanSpace ℝ (Fin d) → ℝ)
    (cands : List (EuclideanSpace ℝ (Fin d))) (st : DrsState d)
    (x : EuclideanSpace ℝ (Fin d)) :
    st.agg ⊆ (drsStep cap rad cands st x).agg := by
  classical
  unfold drsStep
  cases h : cands.find?
      (fun a ↦ decide (a ∈ st.agg ∧ sqEuclideanDist x a ≤ rad a ∧ (st.part a).card < cap)) with
  | none => exact Finset.subset_insert x st.agg
  | some a => exact Finset.Subset.refl st.agg

/-- A single DRS step adds exactly `x` to the covered set of vectors. -/
theorem drsCovered_step (cap : ℕ) (rad : EuclideanSpace ℝ (Fin d) → ℝ)
    (cands : List (EuclideanSpace ℝ (Fin d))) (st : DrsState d)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∉ drsCovered st) :
    drsCovered (drsStep cap rad cands st x) = insert x (drsCovered st) := by
  classical
  have hxAgg : x ∉ st.agg := fun h ↦ hx (Finset.mem_union_left _ h)
  unfold drsStep
  cases h : cands.find?
      (fun a ↦ decide (a ∈ st.agg ∧ sqEuclideanDist x a ≤ rad a ∧ (st.part a).card < cap)) with
  | none =>
    ext y
    simp only [drsCovered, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro ((rfl | hy) | ⟨b, hb, hyb⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hy)
      · rcases hb with rfl | hb'
        · simp at hyb
        · have hne : b ≠ x := fun hbx ↦ hxAgg (hbx ▸ hb')
          simp only [hne, ↓reduceIte] at hyb
          exact Or.inr (Or.inr ⟨b, hb', hyb⟩)
    · rintro (rfl | hy | ⟨b, hb, hyb⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hy)
      · have hne : b ≠ x := fun hbx ↦ hxAgg (hbx ▸ hb)
        refine Or.inr ⟨b, Or.inr hb, ?_⟩
        simpa [hne] using hyb
  | some a =>
    have haProp : a ∈ st.agg ∧ sqEuclideanDist x a ≤ rad a ∧ (st.part a).card < cap := by
      simpa using List.find?_some h
    ext y
    simp only [drsCovered, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro (hy | ⟨b, hb, hyb⟩)
      · exact Or.inr (Or.inl hy)
      · by_cases hba : b = a
        · subst hba
          simp only [↓reduceIte, Finset.mem_insert] at hyb
          rcases hyb with rfl | hyb'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨b, hb, hyb'⟩)
        · simp only [hba, ↓reduceIte] at hyb
          exact Or.inr (Or.inr ⟨b, hb, hyb⟩)
    · rintro (rfl | hy | ⟨b, hb, hyb⟩)
      · refine Or.inr ⟨a, haProp.1, ?_⟩
        simp
      · exact Or.inl hy
      · refine Or.inr ⟨b, hb, ?_⟩
        by_cases hba : b = a
        · subst hba
          simp [hyb]
        · simp [hba, hyb]

/-- Each DRS step preserves the full invariant `DrsValid X cap rad`. -/
theorem drsStep_preserves_valid {X : Finset (EuclideanSpace ℝ (Fin d))} {cap : ℕ}
    {rad : EuclideanSpace ℝ (Fin d) → ℝ} {cands : List (EuclideanSpace ℝ (Fin d))}
    {st : DrsState d} {x : EuclideanSpace ℝ (Fin d)}
    (hValid : DrsValid X cap rad st) (hxX : x ∈ X) (hxCov : x ∉ drsCovered st) :
    DrsValid X cap rad (drsStep cap rad cands st x) := by
  classical
  have hxAgg : x ∉ st.agg := fun h ↦ hxCov (Finset.mem_union_left _ h)
  have hxPart : ∀ a ∈ st.agg, x ∉ st.part a := fun a ha hxa ↦
    hxCov (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, hxa⟩))
  unfold drsStep
  cases h : cands.find?
      (fun a ↦ decide (a ∈ st.agg ∧ sqEuclideanDist x a ≤ rad a ∧ (st.part a).card < cap)) with
  | none =>
    refine
      { agg_subset := Finset.insert_subset hxX hValid.agg_subset
        part_subset := ?_
        card_le_cap := ?_
        dist_le_rad := ?_
        disjoint_agg_part := ?_
        pairwise_disjoint_part := ?_ }
    · intro a ha
      by_cases hax : a = x
      · subst hax; simp
      · have ha' : a ∈ st.agg := (Finset.mem_insert.mp ha).resolve_left hax
        simpa [hax] using hValid.part_subset a ha'
    · intro a ha
      by_cases hax : a = x
      · subst hax; simp
      · have ha' : a ∈ st.agg := (Finset.mem_insert.mp ha).resolve_left hax
        simpa [hax] using hValid.card_le_cap a ha'
    · intro a ha y hy
      by_cases hax : a = x
      · subst hax; simp at hy
      · have ha' : a ∈ st.agg := (Finset.mem_insert.mp ha).resolve_left hax
        simp only [hax, ↓reduceIte] at hy
        exact hValid.dist_le_rad a ha' y hy
    · intro a ha
      by_cases hax : a = x
      · subst hax; simp
      · have ha' : a ∈ st.agg := (Finset.mem_insert.mp ha).resolve_left hax
        simp only [hax, ↓reduceIte]
        rw [Finset.disjoint_left]
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hxPart a ha'
        · exact Finset.disjoint_left.mp (hValid.disjoint_agg_part a ha') hy'
    · intro a₁ ha₁ a₂ ha₂ hne
      by_cases h1 : a₁ = x
      · subst h1; simp
      · by_cases h2 : a₂ = x
        · subst h2; simp
        · have ha₁' : a₁ ∈ st.agg := (Finset.mem_insert.mp ha₁).resolve_left h1
          have ha₂' : a₂ ∈ st.agg := (Finset.mem_insert.mp ha₂).resolve_left h2
          simpa [h1, h2] using hValid.pairwise_disjoint_part a₁ ha₁' a₂ ha₂' hne
  | some a =>
    have haProp : a ∈ st.agg ∧ sqEuclideanDist x a ≤ rad a ∧ (st.part a).card < cap := by
      simpa using List.find?_some h
    refine
      { agg_subset := hValid.agg_subset
        part_subset := ?_
        card_le_cap := ?_
        dist_le_rad := ?_
        disjoint_agg_part := ?_
        pairwise_disjoint_part := ?_ }
    · intro b hb
      by_cases hba : b = a
      · subst hba
        simpa using Finset.insert_subset hxX (hValid.part_subset b hb)
      · simpa [hba] using hValid.part_subset b hb
    · intro b hb
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte]
        rw [Finset.card_insert_of_notMem (hxPart b hb)]
        exact haProp.2.2
      · simpa [hba] using hValid.card_le_cap b hb
    · intro b hb y hy
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte, Finset.mem_insert] at hy
        rcases hy with rfl | hy'
        · exact haProp.2.1
        · exact hValid.dist_le_rad b hb y hy'
      · simp only [hba, ↓reduceIte] at hy
        exact hValid.dist_le_rad b hb y hy
    · intro b hb
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte]
        rw [Finset.disjoint_right]
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hxAgg
        · exact Finset.disjoint_right.mp (hValid.disjoint_agg_part b hb) hy'
      · simpa [hba] using hValid.disjoint_agg_part b hb
    · intro b₁ hb₁ b₂ hb₂ hne
      by_cases h1 : b₁ = a
      · subst h1
        have h2 : b₂ ≠ b₁ := hne.symm
        simp only [↓reduceIte, h2]
        rw [Finset.disjoint_left]
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hxPart b₂ hb₂
        · exact Finset.disjoint_left.mp (hValid.pairwise_disjoint_part b₁ hb₁ b₂ hb₂ hne) hy'
      · by_cases h2 : b₂ = a
        · subst h2
          simp only [h1, ↓reduceIte]
          rw [Finset.disjoint_right]
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hxPart b₁ hb₁
          · exact Finset.disjoint_right.mp (hValid.pairwise_disjoint_part b₁ hb₁ b₂ hb₂ hne) hy'
        · simpa [h1, h2] using hValid.pairwise_disjoint_part b₁ hb₁ b₂ hb₂ hne

/-- Auxiliary induction lemma for `drsRun` over a nodup list of uncovered points in `X`. -/
private theorem drsRun_spec_aux {X : Finset (EuclideanSpace ℝ (Fin d))} {cap : ℕ}
    {rad : EuclideanSpace ℝ (Fin d) → ℝ}
    (candFn : DrsState d → EuclideanSpace ℝ (Fin d) → List (EuclideanSpace ℝ (Fin d))) :
    ∀ (xs : List (EuclideanSpace ℝ (Fin d))) (st : DrsState d),
      DrsValid X cap rad st →
      xs.Nodup →
      (∀ x ∈ xs, x ∈ X) →
      (∀ x ∈ xs, x ∉ drsCovered st) →
      DrsValid X cap rad (drsRun cap rad candFn st xs) ∧
        drsCovered (drsRun cap rad candFn st xs) = drsCovered st ∪ xs.toFinset ∧
        st.agg ⊆ (drsRun cap rad candFn st xs).agg
  | [], st, hValid, _, _, _ => by
    classical
    refine ⟨hValid, ?_, Finset.Subset.refl _⟩
    simp [drsRun]
  | x :: xs, st, hValid, hNodup, hMem, hDisj => by
    classical
    rw [List.nodup_cons] at hNodup
    have hxX : x ∈ X := hMem x (List.mem_cons_self ..)
    have hxCov : x ∉ drsCovered st := hDisj x (List.mem_cons_self ..)
    let st' := drsStep cap rad (candFn st x) st x
    have hValid' : DrsValid X cap rad st' := drsStep_preserves_valid hValid hxX hxCov
    have hCov' : drsCovered st' = insert x (drsCovered st) :=
      drsCovered_step cap rad (candFn st x) st x hxCov
    have hAgg' : st.agg ⊆ st'.agg := drsStep_agg_subset cap rad (candFn st x) st x
    have hMem' : ∀ y ∈ xs, y ∈ X := fun y hy ↦ hMem y (List.mem_cons_of_mem x hy)
    have hDisj' : ∀ y ∈ xs, y ∉ drsCovered st' := by
      intro y hy hyCov
      rw [hCov', Finset.mem_insert] at hyCov
      rcases hyCov with rfl | hyOld
      · exact hNodup.1 hy
      · exact hDisj y (List.mem_cons_of_mem x hy) hyOld
    obtain ⟨hValidEnd, hCovEnd, hAggEnd⟩ :=
      drsRun_spec_aux candFn xs st' hValid' hNodup.2 hMem' hDisj'
    refine ⟨hValidEnd, ?_, hAgg'.trans hAggEnd⟩
    change drsCovered (drsRun cap rad candFn st' xs) = _
    rw [hCovEnd, hCov']
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
    tauto

/-- End-to-end correctness of Algorithm 3 (`algo:drs`, `main.tex:707-758`):
running DRS from initial aggregation set `Xa ⊆ X` over any nodup enumeration `xs` of `X \ Xa`
preserves all capacity, distance, and disjointness invariants, covers the entire dataset `X`,
and preserves `Xa ⊆ final.agg`. -/
theorem drsRun_sound {X Xa : Finset (EuclideanSpace ℝ (Fin d))} (hsub : Xa ⊆ X)
    (cap : ℕ) (rad : EuclideanSpace ℝ (Fin d) → ℝ)
    (candFn : DrsState d → EuclideanSpace ℝ (Fin d) → List (EuclideanSpace ℝ (Fin d)))
    {xs : List (EuclideanSpace ℝ (Fin d))}
    (hNodup : xs.Nodup)
    (hToFinset : xs.toFinset = X \ Xa) :
    let final := drsRun cap rad candFn (drsInit Xa) xs
    DrsValid X cap rad final ∧ drsCovered final = X ∧ Xa ⊆ final.agg := by
  classical
  have hMem : ∀ x ∈ xs, x ∈ X := by
    intro x hx
    have : x ∈ X \ Xa := by rw [← hToFinset]; exact List.mem_toFinset.mpr hx
    exact (Finset.mem_sdiff.mp this).1
  have hDisj : ∀ x ∈ xs, x ∉ drsCovered (drsInit Xa) := by
    intro x hx
    rw [drsCovered_init]
    have : x ∈ X \ Xa := by rw [← hToFinset]; exact List.mem_toFinset.mpr hx
    exact (Finset.mem_sdiff.mp this).2
  obtain ⟨hV, hC, hA⟩ :=
    drsRun_spec_aux candFn xs (drsInit Xa) (drsValid_init hsub cap rad) hNodup hMem hDisj
  refine ⟨hV, ?_, hA⟩
  rw [hC, drsCovered_init, hToFinset, Finset.union_sdiff_of_subset hsub]

/-- Exact cardinality conservation for any valid DRS state:
`|agg| + ∑ a ∈ agg, |L(a)| = |drsCovered st|`. -/
theorem DrsValid.card_conservation {X : Finset (EuclideanSpace ℝ (Fin d))} {cap : ℕ}
    {rad : EuclideanSpace ℝ (Fin d) → ℝ} {st : DrsState d} (h : DrsValid X cap rad st) :
    st.agg.card + ∑ a ∈ st.agg, (st.part a).card = (drsCovered st).card := by
  classical
  unfold drsCovered
  have hDisjUnion : Disjoint st.agg (st.agg.biUnion st.part) := by
    rw [Finset.disjoint_biUnion_right]
    exact fun a ha ↦ h.disjoint_agg_part a ha
  rw [Finset.card_union_of_disjoint hDisjUnion,
    Finset.card_biUnion (fun a₁ ha₁ a₂ ha₂ hne ↦ h.pairwise_disjoint_part a₁ ha₁ a₂ ha₂ hne)]

/-- Lower bound on the number of aggregation points under DRS capacity constraint `cap`:
`|drsCovered st| ≤ |st.agg| * (cap + 1)`. -/
theorem DrsValid.covered_card_le {X : Finset (EuclideanSpace ℝ (Fin d))} {cap : ℕ}
    {rad : EuclideanSpace ℝ (Fin d) → ℝ} {st : DrsState d} (h : DrsValid X cap rad st) :
    (drsCovered st).card ≤ st.agg.card * (cap + 1) := by
  rw [← h.card_conservation]
  have hSum : ∑ a ∈ st.agg, (st.part a).card ≤ ∑ _a ∈ st.agg, cap :=
    Finset.sum_le_sum fun a ha ↦ h.card_le_cap a ha
  rw [Finset.sum_const, smul_eq_mul] at hSum
  linarith

/-- Necessity of dynamic promotion (`main.tex:667-672`):
if the initial sample size `|Xa|` cannot hold `|X|` points within capacity `cap`
(i.e. `|Xa| * (cap + 1) < |X|`), then DRS strictly promotes at least one residual point
(`|Xa| < |final.agg|`). -/
theorem drsRun_promotion_necessary {X Xa : Finset (EuclideanSpace ℝ (Fin d))} (hsub : Xa ⊆ X)
    {cap : ℕ} (rad : EuclideanSpace ℝ (Fin d) → ℝ)
    (candFn : DrsState d → EuclideanSpace ℝ (Fin d) → List (EuclideanSpace ℝ (Fin d)))
    {xs : List (EuclideanSpace ℝ (Fin d))}
    (hNodup : xs.Nodup) (hToFinset : xs.toFinset = X \ Xa)
    (hOverflow : Xa.card * (cap + 1) < X.card) :
    Xa.card < (drsRun cap rad candFn (drsInit Xa) xs).agg.card := by
  obtain ⟨hV, hCov, _⟩ := drsRun_sound hsub cap rad candFn hNodup hToFinset
  have hLe := hV.covered_card_le
  rw [hCov] at hLe
  by_contra hGe
  push Not at hGe
  have hMul : (drsRun cap rad candFn (drsInit Xa) xs).agg.card * (cap + 1) ≤
      Xa.card * (cap + 1) := Nat.mul_le_mul_right (cap + 1) hGe
  omega

/-- Every complete valid DRS state covering `X` with radii uniformly bounded by `r` induces a
valid Point Aggregation Graph (Definition 4) on `X` with aggregation set `st.agg`. -/
theorem DrsValid.exists_isPointAggregationGraph {X : Finset (EuclideanSpace ℝ (Fin d))}
    {cap : ℕ} {rad : EuclideanSpace ℝ (Fin d) → ℝ} {st : DrsState d}
    (h : DrsValid X cap rad st) (hCov : drsCovered st = X)
    {θ r : ℝ} {Gp : SimpleGraph st.agg} (hGp : IsProximityGraph st.agg θ Gp)
    (hRad : ∀ a ∈ st.agg, rad a ≤ r) :
    ∃ G : SimpleGraph X, IsPointAggregationGraph X st.agg θ r Gp G := by
  classical
  have hEx : ∀ v : { v : X // v.1 ∉ st.agg }, ∃ a : st.agg, v.1.1 ∈ st.part a.1 := by
    intro v
    have hvCov : v.1.1 ∈ drsCovered st := hCov.symm ▸ v.1.2
    unfold drsCovered at hvCov
    rcases Finset.mem_union.mp hvCov with hAgg | hBi
    · exact (v.2 hAgg).elim
    · obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hBi
      exact ⟨⟨a, ha⟩, hva⟩
  let assign : { v : X // v.1 ∉ st.agg } → st.agg := fun v ↦ (hEx v).choose
  have hAssignRad : ∀ v : { v : X // v.1 ∉ st.agg },
      sqEuclideanDist (assign v).1 v.1.1 ≤ r := by
    intro v
    have hmem : v.1.1 ∈ st.part (assign v).1 := (hEx v).choose_spec
    rw [sqEuclideanDist_comm]
    exact (h.dist_le_rad (assign v).1 (assign v).2 v.1.1 hmem).trans
      (hRad (assign v).1 (assign v).2)
  exact ⟨pagGraphOfAssignment Gp assign,
    isPointAggregationGraph_ofAssignment h.agg_subset hGp assign hAssignRad⟩

end Drs

/-! ### Section 4.3 & Definition 5: Graph-based Redundancy & RNG Rules (`main.tex:778-848`) -/

section RngRedundancy

variable {d : ℕ}

/-- On any finite set `S ⊆ E^d`, RNG occlusion is well-founded (and in particular acyclic),
since `RngOccludes xr a b` strictly decreases `δ(·, xr)`. -/
theorem rngOccludes_wellFounded (xr : EuclideanSpace ℝ (Fin d))
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    WellFounded (fun a b : S ↦ RngOccludes xr a.1 b.1) := by
  classical
  let rank : S → ℕ :=
    fun a ↦ (Finset.univ.filter (fun c : S ↦ sqEuclideanDist c.1 xr < sqEuclideanDist a.1 xr)).card
  refine Subrelation.wf (r := InvImage (· < ·) rank) ?_ (InvImage.wf rank Nat.lt_wfRel.wf)
  intro a b hOcc
  change rank a < rank b
  refine Finset.card_lt_card ⟨fun c hc ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact lt_trans hc hOcc.sqDist_lt
  · have haIn : a ∈ Finset.univ.filter
        (fun c : S ↦ sqEuclideanDist c.1 xr < sqEuclideanDist b.1 xr) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hOcc.sqDist_lt
    have haNot := hsub haIn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at haNot
    exact lt_irrefl _ haNot

/-- An exact nearest aggregation point to `xr` in `Xa` is never occluded by any point in `Xa`. -/
theorem not_rngOccludes_of_isNearestNeighbor {Xa : Finset (EuclideanSpace ℝ (Fin d))}
    {xr aStar : EuclideanSpace ℝ (Fin d)} (hNN : IsNearestNeighbor Xa xr aStar)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ Xa) :
    ¬ RngOccludes xr a aStar := by
  intro hOcc
  have hle := hNN.le ha
  linarith [hOcc.sqDist_lt]

/-- Geometric angular separation of RNG-based redundancy (`main.tex:810-819, 832-839`):
if `a₁` is strictly closer to `xr` than `a₂` and does not occlude `a₂`, then
`dist a₂ xr ≤ dist a₁ a₂` and `⟪a₁ - xr, a₂ - xr⟫_ℝ ≤ (1 / 2) * ‖a₁ - xr‖ * ‖a₂ - xr‖`
(corresponding to an angular separation of at least `60°`). -/
theorem rngNonOccluded_inner_le {xr a₁ a₂ : EuclideanSpace ℝ (Fin d)}
    (hCloser : dist a₁ xr < dist a₂ xr) (hNotOcc : ¬ RngOccludes xr a₁ a₂) :
    dist a₂ xr ≤ dist a₁ a₂ ∧
      inner ℝ (a₁ - xr) (a₂ - xr) ≤ (1 / 2 : ℝ) * ‖a₁ - xr‖ * ‖a₂ - xr‖ := by
  have hdist : dist a₂ xr ≤ dist a₁ a₂ := by
    by_contra hlt
    push Not at hlt
    exact hNotOcc (rngOccludes_iff_dist.mpr ⟨hCloser, hlt⟩)
  refine ⟨hdist, ?_⟩
  have hnorm1 : ‖a₁ - xr‖ < ‖a₂ - xr‖ := by simpa [dist_eq_norm] using hCloser
  have hnormLe : ‖a₂ - xr‖ ≤ ‖(a₁ - xr) - (a₂ - xr)‖ := by
    have hsub : (a₁ - xr) - (a₂ - xr) = a₁ - a₂ := by abel
    rw [hsub]
    simpa [dist_eq_norm] using hdist
  have hsq : ‖a₂ - xr‖ ^ 2 ≤ ‖(a₁ - xr) - (a₂ - xr)‖ ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hnormLe
  rw [norm_sub_sq_real (a₁ - xr) (a₂ - xr)] at hsq
  have h2inner : 2 * inner ℝ (a₁ - xr) (a₂ - xr) ≤ ‖a₁ - xr‖ ^ 2 := by linarith
  have hmul : ‖a₁ - xr‖ ^ 2 ≤ ‖a₁ - xr‖ * ‖a₂ - xr‖ := by
    nlinarith [norm_nonneg (a₁ - xr)]
  linarith

/-- Single step of greedy RNG redundancy selection. -/
private noncomputable def rngSelectStep (xr : EuclideanSpace ℝ (Fin d)) (R : ℕ)
    (acc : List (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)) :
    List (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if acc.length < R ∧ ∀ a ∈ acc, ¬ RngOccludes xr a c then acc ++ [c] else acc

/-- Greedy RNG-based redundant partition selection (Section 4.3, `main.tex:822-839`):
scans a list of candidate aggregation points and retains up to `R` candidates that are not
occluded by any already-selected point. -/
noncomputable def rngSelect (xr : EuclideanSpace ℝ (Fin d)) (R : ℕ)
    (cands : List (EuclideanSpace ℝ (Fin d))) : List (EuclideanSpace ℝ (Fin d)) :=
  cands.foldl (rngSelectStep xr R) []

private theorem rngSelect_foldl_inv (xr : EuclideanSpace ℝ (Fin d)) (R : ℕ) :
    ∀ (cands acc : List (EuclideanSpace ℝ (Fin d))),
      acc.length ≤ R →
      (∀ a ∈ acc, ∀ b ∈ acc, ¬ RngOccludes xr a b) →
      (∀ a ∈ acc, ∀ c ∈ cands, sqEuclideanDist a xr ≤ sqEuclideanDist c xr) →
      cands.Pairwise (fun a b ↦ sqEuclideanDist a xr ≤ sqEuclideanDist b xr) →
      let res := cands.foldl (rngSelectStep xr R) acc
      res.length ≤ R ∧
        (∀ x ∈ res, x ∈ acc ∨ x ∈ cands) ∧
        (∀ a ∈ res, ∀ b ∈ res, ¬ RngOccludes xr a b)
  | [], acc, hLen, hIndep, _, _ =>
    ⟨hLen, fun _ hx ↦ Or.inl hx, hIndep⟩
  | c :: cs, acc, hLen, hIndep, hCross, hPair => by
    classical
    rw [List.pairwise_cons] at hPair
    simp only [List.foldl_cons]
    by_cases hCond : acc.length < R ∧ ∀ a ∈ acc, ¬ RngOccludes xr a c
    · have hStep : rngSelectStep xr R acc c = acc ++ [c] := by
        unfold rngSelectStep
        split_ifs
        rfl
      rw [hStep]
      have hLen' : (acc ++ [c]).length ≤ R := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hIndep' : ∀ a ∈ acc ++ [c], ∀ b ∈ acc ++ [c], ¬ RngOccludes xr a b := by
        intro a ha b hb
        simp only [List.mem_append, List.mem_singleton] at ha hb
        rcases ha with ha | rfl <;> rcases hb with hb | rfl
        · exact hIndep a ha b hb
        · exact hCond.2 a ha
        · intro hOcc
          have hle := hCross b hb a (List.mem_cons_self ..)
          linarith [hOcc.sqDist_lt]
        · exact rngOccludes_irrefl xr _
      have hCross' : ∀ a ∈ acc ++ [c], ∀ y ∈ cs,
          sqEuclideanDist a xr ≤ sqEuclideanDist y xr := by
        intro a ha y hy
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hCross a ha y (List.mem_cons_of_mem c hy)
        · exact hPair.1 y hy
      obtain ⟨hL, hSub, hI⟩ :=
        rngSelect_foldl_inv xr R cs (acc ++ [c]) hLen' hIndep' hCross' hPair.2
      refine ⟨hL, ?_, hI⟩
      intro x hx
      rcases hSub x hx with hInAcc | hInCs
      · simp only [List.mem_append, List.mem_singleton] at hInAcc
        rcases hInAcc with hA | rfl
        · exact Or.inl hA
        · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem c hInCs)
    · have hStep : rngSelectStep xr R acc c = acc := by
        unfold rngSelectStep
        split_ifs
        rfl
      rw [hStep]
      have hCross' : ∀ a ∈ acc, ∀ y ∈ cs,
          sqEuclideanDist a xr ≤ sqEuclideanDist y xr :=
        fun a ha y hy ↦ hCross a ha y (List.mem_cons_of_mem c hy)
      obtain ⟨hL, hSub, hI⟩ :=
        rngSelect_foldl_inv xr R cs acc hLen hIndep hCross' hPair.2
      refine ⟨hL, ?_, hI⟩
      intro x hx
      rcases hSub x hx with hA | hCs
      · exact Or.inl hA
      · exact Or.inr (List.mem_cons_of_mem c hCs)

/-- Greedy RNG redundancy selection returns at most `R` partitions, selects only from the
candidate list, and produces a mutually non-occluding (independent) set whenever candidates
are ordered by non-decreasing distance to `xr`. -/
theorem rngSelect_sound (xr : EuclideanSpace ℝ (Fin d)) (R : ℕ)
    {cands : List (EuclideanSpace ℝ (Fin d))}
    (hSorted : cands.Pairwise (fun a b ↦ sqEuclideanDist a xr ≤ sqEuclideanDist b xr)) :
    (rngSelect xr R cands).length ≤ R ∧
      (∀ x ∈ rngSelect xr R cands, x ∈ cands) ∧
      (∀ a ∈ rngSelect xr R cands, ∀ b ∈ rngSelect xr R cands, ¬ RngOccludes xr a b) := by
  obtain ⟨hL, hSub, hI⟩ := rngSelect_foldl_inv xr R cands [] (Nat.zero_le R)
    (fun _ h ↦ (List.not_mem_nil h).elim)
    (fun _ h ↦ (List.not_mem_nil h).elim) hSorted
  refine ⟨hL, ?_, hI⟩
  intro x hx
  rcases hSub x hx with hNil | hIn
  · exact (List.not_mem_nil hNil).elim
  · exact hIn

/-- Whenever `R ≥ 1` and the candidate list is nonempty, greedy RNG selection always retains
the first candidate `c₀`. -/
theorem rngSelect_head_mem (xr : EuclideanSpace ℝ (Fin d)) {R : ℕ} (hR : 1 ≤ R)
    (c₀ : EuclideanSpace ℝ (Fin d)) (cs : List (EuclideanSpace ℝ (Fin d))) :
    c₀ ∈ rngSelect xr R (c₀ :: cs) := by
  classical
  have hStep : ∀ (l acc : List (EuclideanSpace ℝ (Fin d))),
      c₀ ∈ acc → c₀ ∈ l.foldl (rngSelectStep xr R) acc := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons y ys ih =>
      intro acc h
      simp only [List.foldl_cons]
      by_cases hc : acc.length < R ∧ ∀ a ∈ acc, ¬ RngOccludes xr a y
      · have hs : rngSelectStep xr R acc y = acc ++ [y] := by
          unfold rngSelectStep
          split_ifs
          rfl
        rw [hs]
        exact ih (acc ++ [y]) (List.mem_append_left [y] h)
      · have hs : rngSelectStep xr R acc y = acc := by
          unfold rngSelectStep
          split_ifs
          rfl
        rw [hs]
        exact ih acc h
  unfold rngSelect
  simp only [List.foldl_cons]
  have hInit : rngSelectStep xr R [] c₀ = [c₀] := by
    unfold rngSelectStep
    have hc : ([] : List (EuclideanSpace ℝ (Fin d))).length < R ∧
        ∀ a ∈ ([] : List (EuclideanSpace ℝ (Fin d))), ¬ RngOccludes xr a c₀ :=
      ⟨by simp; omega, fun _ h ↦ (List.not_mem_nil h).elim⟩
    split_ifs
    rfl
  rw [hInit]
  exact hStep cs [c₀] (List.mem_singleton_self c₀)

end RngRedundancy

/-! ### Section 4.4 & Algorithm 4: Concurrent Index Construction (`main.tex:850-931`) -/

section Cic

variable {d : ℕ}

/-- Distance-threshold partition filter in Concurrent Index Construction (Algorithm 4 line 903,
`main.tex:927`): partition with centroid `cOther` is searched for point `x` in home partition
with centroid `cHome` when `δ(x, cOther) ≤ η * δ(x, cHome)`. -/
def CicPartitionFilter (x cHome cOther : EuclideanSpace ℝ (Fin d)) (η : ℝ) : Prop :=
  sqEuclideanDist x cOther ≤ η * sqEuclideanDist x cHome

/-- For `η ≥ 1`, a point's own home partition always satisfies the CIC distance filter. -/
theorem cicPartitionFilter_self (x cHome : EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 1 ≤ η) :
    CicPartitionFilter x cHome cHome η := by
  unfold CicPartitionFilter
  nlinarith [sqEuclideanDist_nonneg x cHome]

/-- For `η ≥ 1`, any partition whose centroid is at least as close to `x` as `cHome` satisfies
the CIC distance filter. -/
theorem cicPartitionFilter_of_closer {x cHome cOther : EuclideanSpace ℝ (Fin d)} {η : ℝ}
    (hη : 1 ≤ η) (hCloser : sqEuclideanDist x cOther ≤ sqEuclideanDist x cHome) :
    CicPartitionFilter x cHome cOther η := by
  unfold CicPartitionFilter
  nlinarith [sqEuclideanDist_nonneg x cHome]

/-- Monotonicity of the CIC partition filter in the scaling factor `η`. -/
theorem CicPartitionFilter.mono {x cHome cOther : EuclideanSpace ℝ (Fin d)} {η₁ η₂ : ℝ}
    (h : CicPartitionFilter x cHome cOther η₁) (hη : η₁ ≤ η₂) :
    CicPartitionFilter x cHome cOther η₂ := by
  unfold CicPartitionFilter at h ⊢
  nlinarith [sqEuclideanDist_nonneg x cHome]

/-- Merged proximity graph constructed by pruning candidate neighbor lists `cand` collected
from partitioned proximity graphs (Algorithm 4 line 910, `main.tex:910`) to pairs within
squared Euclidean distance `θ`. -/
def cicPrunedGraph {X : Finset (EuclideanSpace ℝ (Fin d))}
    (cand : X → Finset X) (θ : ℝ) : SimpleGraph X where
  Adj u v := u ≠ v ∧ (v ∈ cand u ∨ u ∈ cand v) ∧ sqEuclideanDist u.1 v.1 ≤ θ
  symm := by
    refine ⟨fun u v h ↦ ?_⟩
    exact ⟨h.1.symm, h.2.1.symm, by rw [sqEuclideanDist_comm]; exact h.2.2⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

/-- Pruning candidate neighbor lists in Algorithm 4 preserves the Proximity Graph property
(Definition 3) w.r.t. threshold `θ`. -/
theorem cicPrunedGraph_isProximityGraph {X : Finset (EuclideanSpace ℝ (Fin d))}
    (cand : X → Finset X) (θ : ℝ) :
    IsProximityGraph X θ (cicPrunedGraph cand θ) :=
  isProximityGraph_iff.mpr fun _ _ hadj ↦ hadj.2.2

end Cic

end Papers.arxiv_2510_17326

end
