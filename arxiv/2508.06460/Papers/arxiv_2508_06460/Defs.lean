module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Pareek, Supratim Shit, "A Simple PTAS
   for Weighted $k$-means and Sensor Coverage", arXiv:2508.06460,
   https://arxiv.org/abs/2508.06460. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Parallel-Axis Identity for Weighted $k$-Means

This module formalizes the foundational definitions and Section 2 preliminaries of Akash Pareek and
Supratim Shit, *"A Simple PTAS for Weighted $k$-means and Sensor Coverage"* (`arXiv:2508.06460`):

* Weighted and unweighted centroids (`weightedCentroid`, `unweightedCentroid`, `sampleMean`,
  `weightedTupleCentroid`), built on Mathlib's `Finset.centerMass` and `Finset.centroid`.
* Weighted and unweighted $k$-means clustering costs (`weightedCostOne`, `weightedCost`,
  `optWeightedCost`) and optimal $k$-clusterings (`OptimalClustering`), together with an algebraic
  existence proof for optimal $k$-centers and optimal $k$-clusterings.
* **Lemma 1** (`lem:differentcenter`, `main.tex:712-716`): the weighted parallel-axis / variance
  decomposition `weightedCostOne_eq_centroid_add`.
* **Definition** (`main.tex:701-704`): weighted $(k, \varepsilon)$-irreducibility
  (`IsWeightedIrreducible`).
* **Definition** (`main.tex:685-696`): weighted $D^2$-sampling distributions (`weightedInitPMF`,
  `weightedD2PMF`, `weightedD2SeqPMF`).
* **Algorithm 1** (`alg:PTASkmeans`, `main.tex:768-786`): candidate centers produced by weighted
  centroids of size-$M$ samples (`Alg1CandidateCenter`, `Alg1SubsetCandidateCenter`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2508_06460

open scoped BigOperators RealInnerProductSpace

section WeightBasics

variable {E : Type*}

/-- Total weight `W_P = ∑ p ∈ P, w p` of a finite weighted point set. -/
noncomputable def weightedWeight (P : Finset E) (w : E → ℝ) : ℝ :=
  ∑ p ∈ P, w p

/-- Sum formula for `weightedWeight`. -/
theorem weightedWeight_eq_sum (P : Finset E) (w : E → ℝ) :
    weightedWeight P w = ∑ p ∈ P, w p := by
  rfl

/-- Total weight of a singleton. -/
@[simp]
theorem weightedWeight_singleton (p : E) (w : E → ℝ) :
    weightedWeight ({p} : Finset E) w = w p := by
  simp [weightedWeight]

/-- Total weight of `insert p s` when `p ∉ s`. -/
theorem weightedWeight_insert [DecidableEq E] {p : E} {s : Finset E} (hp : p ∉ s) (w : E → ℝ) :
    weightedWeight (insert p s) w = w p + weightedWeight s w := by
  exact Finset.sum_insert hp

/-- Total weight of a nonempty point set with positive weights is positive. -/
theorem weightedWeight_pos {P : Finset E} {w : E → ℝ} (hP : P.Nonempty)
    (hw : ∀ p ∈ P, 0 < w p) : 0 < weightedWeight P w :=
  Finset.sum_pos hw hP

/-- Total weight of a point set with nonnegative weights is nonnegative. -/
theorem weightedWeight_nonneg {P : Finset E} {w : E → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) :
    0 ≤ weightedWeight P w :=
  Finset.sum_nonneg hw

/-- Total weight of the empty set is zero. -/
@[simp]
theorem weightedWeight_empty (w : E → ℝ) : weightedWeight (∅ : Finset E) w = 0 := by
  simp [weightedWeight]

/-- Total weight for unit weights equals the cardinality. -/
@[simp]
theorem weightedWeight_one (P : Finset E) : weightedWeight P (fun _ ↦ 1) = P.card := by
  simp [weightedWeight]

/-- Total weight is additive over pairwise disjoint finite unions. -/
theorem weightedWeight_biUnion [DecidableEq E] {ι : Type*} (s : Finset ι) (f : ι → Finset E)
    (w : E → ℝ) (hdisj : (s : Set ι).PairwiseDisjoint f) :
    weightedWeight (s.biUnion f) w = ∑ i ∈ s, weightedWeight (f i) w :=
  Finset.sum_biUnion hdisj

end WeightBasics

section NormedDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Squared Euclidean distance `d(p, C)² = min_{i} ‖p - C i‖²` from `p` to a nonempty tuple of
centers `C : Fin k → E`. -/
noncomputable def pointDistSq {k : ℕ} [NeZero k] (p : E) (C : Fin k → E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ‖p - C i‖ ^ 2)

/-- Weighted 1-means cost `∑ p ∈ P, w p * ‖p - c‖²` with respect to a single center `c`. -/
noncomputable def weightedCostOne (P : Finset E) (w : E → ℝ) (c : E) : ℝ :=
  ∑ p ∈ P, w p * ‖p - c‖ ^ 2

/-- Unweighted 1-means cost `∑ p ∈ P, ‖p - c‖²` with respect to a single center `c`. -/
noncomputable def unweightedCostOne (P : Finset E) (c : E) : ℝ :=
  weightedCostOne P (fun _ ↦ 1) c

/-- Weighted $k$-means clustering cost `Δ^w(P, C) = ∑ p ∈ P, w p * d(p, C)²`. -/
noncomputable def weightedCost (P : Finset E) (w : E → ℝ) {k : ℕ} [NeZero k] (C : Fin k → E) :
    ℝ :=
  ∑ p ∈ P, w p * pointDistSq p C

/-- Unweighted $k$-means clustering cost `Δ(P, C) = ∑ p ∈ P, d(p, C)²`. -/
noncomputable def unweightedCost (P : Finset E) {k : ℕ} [NeZero k] (C : Fin k → E) : ℝ :=
  weightedCost P (fun _ ↦ 1) C

/-- Optimal weighted $k$-means cost `Δ_k^w(P) = inf_C Δ^w(P, C)`. -/
noncomputable def optWeightedCost (P : Finset E) (w : E → ℝ) (k : ℕ) [NeZero k] : ℝ :=
  sInf (Set.range (weightedCost P w (k := k)))

/-- Optimal unweighted $k$-means cost `Δ_k(P) = inf_C Δ(P, C)`. -/
noncomputable def optUnweightedCost (P : Finset E) (k : ℕ) [NeZero k] : ℝ :=
  optWeightedCost P (fun _ ↦ 1) k

/-- Sum formula for `weightedCostOne`. -/
theorem weightedCostOne_eq_sum (P : Finset E) (w : E → ℝ) (c : E) :
    weightedCostOne P w c = ∑ p ∈ P, w p * ‖p - c‖ ^ 2 := by
  rfl

/-- Unweighted 1-means cost equals weighted 1-means cost with unit weights. -/
theorem unweightedCostOne_eq_weightedCostOne (P : Finset E) (c : E) :
    unweightedCostOne P c = weightedCostOne P (fun _ ↦ 1) c := by
  rfl

/-- Sum formula for `weightedCost`. -/
theorem weightedCost_eq_sum (P : Finset E) (w : E → ℝ) {k : ℕ} [NeZero k] (C : Fin k → E) :
    weightedCost P w C = ∑ p ∈ P, w p * pointDistSq p C := by
  rfl

/-- Unweighted $k$-means cost equals weighted $k$-means cost with unit weights. -/
theorem unweightedCost_eq_weightedCost (P : Finset E) {k : ℕ} [NeZero k] (C : Fin k → E) :
    unweightedCost P C = weightedCost P (fun _ ↦ 1) C := by
  rfl

/-- Optimal unweighted $k$-means cost equals optimal weighted $k$-means cost with unit weights. -/
theorem optUnweightedCost_eq_optWeightedCost (P : Finset E) (k : ℕ) [NeZero k] :
    optUnweightedCost P k = optWeightedCost P (fun _ ↦ 1) k := by
  rfl

/-- Weighted 1-means cost of a singleton. -/
@[simp]
theorem weightedCostOne_singleton (p : E) (w : E → ℝ) (c : E) :
    weightedCostOne ({p} : Finset E) w c = w p * ‖p - c‖ ^ 2 := by
  simp [weightedCostOne]

/-- Weighted 1-means cost of `insert p s` when `p ∉ s`. -/
theorem weightedCostOne_insert [DecidableEq E] {p : E} {s : Finset E} (hp : p ∉ s)
    (w : E → ℝ) (c : E) :
    weightedCostOne (insert p s) w c = w p * ‖p - c‖ ^ 2 + weightedCostOne s w c := by
  exact Finset.sum_insert hp

/-- Weighted $k$-means cost of a singleton. -/
@[simp]
theorem weightedCost_singleton (p : E) (w : E → ℝ) {k : ℕ} [NeZero k] (C : Fin k → E) :
    weightedCost ({p} : Finset E) w C = w p * pointDistSq p C := by
  simp [weightedCost]

/-- Weighted $k$-means cost of `insert p s` when `p ∉ s`. -/
theorem weightedCost_insert [DecidableEq E] {p : E} {s : Finset E} (hp : p ∉ s)
    (w : E → ℝ) {k : ℕ} [NeZero k] (C : Fin k → E) :
    weightedCost (insert p s) w C = w p * pointDistSq p C + weightedCost s w C := by
  exact Finset.sum_insert hp

/-- Weighted 1-means cost is nonnegative for nonnegative weights. -/
theorem weightedCostOne_nonneg {P : Finset E} {w : E → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (c : E) :
    0 ≤ weightedCostOne P w c :=
  Finset.sum_nonneg fun p hp ↦ mul_nonneg (hw p hp) (sq_nonneg _)

/-- Weighted 1-means cost of the empty set is zero. -/
@[simp]
theorem weightedCostOne_empty (w : E → ℝ) (c : E) :
    weightedCostOne (∅ : Finset E) w c = 0 := by
  simp [weightedCostOne]

/-- Squared distance to a center tuple is nonnegative. -/
theorem pointDistSq_nonneg {k : ℕ} [NeZero k] (p : E) (C : Fin k → E) :
    0 ≤ pointDistSq p C :=
  Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ sq_nonneg ‖p - C i‖

/-- Squared distance to a center tuple is bounded by the squared distance to every center. -/
theorem pointDistSq_le {k : ℕ} [NeZero k] (p : E) (C : Fin k → E) (i : Fin k) :
    pointDistSq p C ≤ ‖p - C i‖ ^ 2 :=
  Finset.inf'_le (f := fun j ↦ ‖p - C j‖ ^ 2) (Finset.mem_univ i)

/-- Every point attains its minimum squared distance at some center index. -/
theorem exists_eq_pointDistSq {k : ℕ} [NeZero k] (p : E) (C : Fin k → E) :
    ∃ i : Fin k, pointDistSq p C = ‖p - C i‖ ^ 2 := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ ‖p - C j‖ ^ 2)
  exact ⟨i, hi⟩

/-- Compatibility between `pointDistSq` and `dist`-based infima (used in Voronoi cells). -/
theorem pointDistSq_eq_inf'_dist_sq {k : ℕ} [NeZero k] (p : E) (C : Fin k → E) :
    pointDistSq p C = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ dist p (C i) ^ 2) := by
  simp only [pointDistSq, dist_eq_norm]

/-- `pointDistSq` at a single center equals `‖p - C 0‖²`. -/
@[simp]
theorem pointDistSq_one (p : E) (C : Fin 1 → E) :
    pointDistSq p C = ‖p - C 0‖ ^ 2 := by
  apply le_antisymm
  · exact pointDistSq_le p C 0
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [Fin.eq_zero i]

/-- Adding centers (via an arbitrary reindexing whose range contains `C`) does not increase
`pointDistSq`. -/
theorem pointDistSq_le_of_subset_range {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    (p : E) (C₁ : Fin k₁ → E) (C₂ : Fin k₂ → E)
    (hsub : ∀ i : Fin k₁, ∃ j : Fin k₂, C₂ j = C₁ i) :
    pointDistSq p C₂ ≤ pointDistSq p C₁ := by
  obtain ⟨i, hi⟩ := exists_eq_pointDistSq p C₁
  obtain ⟨j, hj⟩ := hsub i
  rw [hi, ← hj]
  exact pointDistSq_le p C₂ j

/-- Weighted $k$-means cost is nonnegative for nonnegative weights. -/
theorem weightedCost_nonneg {P : Finset E} {w : E → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {k : ℕ} [NeZero k] (C : Fin k → E) : 0 ≤ weightedCost P w C :=
  Finset.sum_nonneg fun p hp ↦ mul_nonneg (hw p hp) (pointDistSq_nonneg p C)

/-- Weighted 1-means cost via `weightedCost` equals `weightedCostOne`. -/
theorem weightedCost_one_eq (P : Finset E) (w : E → ℝ) (C : Fin 1 → E) :
    weightedCost P w C = weightedCostOne P w (C 0) := by
  simp [weightedCost, weightedCostOne]

/-- Weighted $k$-means cost is bounded above by the weighted 1-means cost to any center `C i`. -/
theorem weightedCost_le_weightedCostOne {P : Finset E} {w : E → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {k : ℕ} [NeZero k] (C : Fin k → E) (i : Fin k) :
    weightedCost P w C ≤ weightedCostOne P w (C i) :=
  Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (pointDistSq_le p C i) (hw p hp)

/-- Weighted $k$-means cost is monotone in the point set for nonnegative weights. -/
@[gcongr]
theorem weightedCost_mono_subset {P Q : Finset E} (hPQ : P ⊆ Q) {w : E → ℝ}
    (hw : ∀ p ∈ Q, 0 ≤ w p) {k : ℕ} [NeZero k] (C : Fin k → E) :
    weightedCost P w C ≤ weightedCost Q w C :=
  Finset.sum_le_sum_of_subset_of_nonneg hPQ fun p hp _ ↦
    mul_nonneg (hw p hp) (pointDistSq_nonneg p C)

/-- Weighted $k$-means cost is additive over pairwise disjoint unions. -/
theorem weightedCost_biUnion [DecidableEq E] {ι : Type*} (s : Finset ι) (f : ι → Finset E)
    (w : E → ℝ) {k : ℕ} [NeZero k] (C : Fin k → E) (hdisj : (s : Set ι).PairwiseDisjoint f) :
    weightedCost (s.biUnion f) w C = ∑ i ∈ s, weightedCost (f i) w C :=
  Finset.sum_biUnion hdisj

/-- Weighted $k$-means cost does not increase when adding centers. -/
theorem weightedCost_le_of_subset_range {P : Finset E} {w : E → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂] (C₁ : Fin k₁ → E) (C₂ : Fin k₂ → E)
    (hsub : ∀ i : Fin k₁, ∃ j : Fin k₂, C₂ j = C₁ i) :
    weightedCost P w C₂ ≤ weightedCost P w C₁ :=
  Finset.sum_le_sum fun p hp ↦
    mul_le_mul_of_nonneg_left (pointDistSq_le_of_subset_range p C₁ C₂ hsub) (hw p hp)

/-- Scaling all weights by `α` scales `weightedCost` by `α`. -/
theorem weightedCost_smul_weights (P : Finset E) (w : E → ℝ) (α : ℝ)
    {k : ℕ} [NeZero k] (C : Fin k → E) :
    weightedCost P (fun p ↦ α * w p) C = α * weightedCost P w C := by
  simp only [weightedCost, mul_assoc, Finset.mul_sum]

/-- Optimal weighted $k$-means cost is bounded above by the cost of every $k$-center tuple. -/
theorem optWeightedCost_le {P : Finset E} {w : E → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {k : ℕ} [NeZero k] (C : Fin k → E) :
    optWeightedCost P w k ≤ weightedCost P w C := by
  refine csInf_le ⟨0, ?_⟩ ⟨C, rfl⟩
  rintro _ ⟨C', rfl⟩
  exact weightedCost_nonneg hw C'

/-- Lower bound principle for `optWeightedCost`: if `b ≤ Δ^w(P, C)` for every `C : Fin k → E`,
then `b ≤ Δ_k^w(P)`. -/
theorem le_optWeightedCost {P : Finset E} {w : E → ℝ} {k : ℕ} [NeZero k] {b : ℝ}
    (h : ∀ C : Fin k → E, b ≤ weightedCost P w C) :
    b ≤ optWeightedCost P w k := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨C, rfl⟩
  exact h C

/-- Optimal weighted $k$-means cost is nonnegative for nonnegative weights. -/
theorem optWeightedCost_nonneg {P : Finset E} {w : E → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    (k : ℕ) [NeZero k] :
    0 ≤ optWeightedCost P w k := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨C, rfl⟩
  exact weightedCost_nonneg hw C

/-- Optimal weighted $k$-means cost is antitone in the number of centers `k`. -/
theorem optWeightedCost_anti {P : Finset E} {w : E → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂] (hk : k₁ ≤ k₂) :
    optWeightedCost P w k₂ ≤ optWeightedCost P w k₁ := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨C₁, rfl⟩
  let C₂ : Fin k₂ → E := fun j ↦
    if h : j.1 < k₁ then C₁ ⟨j.1, h⟩ else C₁ ⟨0, NeZero.pos k₁⟩
  have hsub : ∀ i : Fin k₁, ∃ j : Fin k₂, C₂ j = C₁ i := fun i ↦ by
    refine ⟨⟨i.1, lt_of_lt_of_le i.2 hk⟩, ?_⟩
    simp [C₂, i.2]
  exact (optWeightedCost_le hw C₂).trans (weightedCost_le_of_subset_range hw C₁ C₂ hsub)

/-- Scaling all weights by `α ≥ 0` scales `optWeightedCost` by `α`. -/
theorem optWeightedCost_smul_weights {P : Finset E} {w : E → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {α : ℝ} (hα : 0 ≤ α) (k : ℕ) [NeZero k] :
    optWeightedCost P (fun p ↦ α * w p) k = α * optWeightedCost P w k := by
  have hw' : ∀ p ∈ P, 0 ≤ α * w p := fun p hp ↦ mul_nonneg hα (hw p hp)
  apply le_antisymm
  · by_cases hα0 : α = 0
    · subst hα0
      have h0 : weightedCost P (fun p ↦ (0 : ℝ) * w p) (fun _ : Fin k ↦ (0 : E)) = 0 := by
        simp [weightedCost]
      calc
        optWeightedCost P (fun p ↦ (0 : ℝ) * w p) k
            ≤ weightedCost P (fun p ↦ (0 : ℝ) * w p) (fun _ : Fin k ↦ (0 : E)) :=
              optWeightedCost_le hw' (fun _ : Fin k ↦ (0 : E))
        _ = 0 := h0
        _ = 0 * optWeightedCost P w k := by ring
    · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
      rw [← div_le_iff₀' hαpos]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨C, rfl⟩
      rw [div_le_iff₀' hαpos, ← weightedCost_smul_weights]
      exact optWeightedCost_le hw' C
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨C, rfl⟩
    rw [weightedCost_smul_weights]
    exact mul_le_mul_of_nonneg_left (optWeightedCost_le hw C) hα

/-- **Definition (Weighted Irreducibility)** (`main.tex:701-704`): for `k ≥ 2`, `(P, w)` is
`(k, ε)`-irreducible if `Δ_{k-1}^w(P) ≥ (1 + ε) Δ_k^w(P)`. -/
def IsWeightedIrreducible (P : Finset E) (w : E → ℝ) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ _ : 2 ≤ k,
    let _ : NeZero (k - 1) := ⟨by omega⟩
    let _ : NeZero k := ⟨by omega⟩
    (1 + ε) * optWeightedCost P w k ≤ optWeightedCost P w (k - 1)

/-- Characterization of `IsWeightedIrreducible` when `[NeZero k]` and `[NeZero (k - 1)]` are
available. -/
theorem isWeightedIrreducible_iff (P : Finset E) (w : E → ℝ) {k : ℕ}
    (hk : 2 ≤ k) [NeZero k] [NeZero (k - 1)] (ε : ℝ) :
    IsWeightedIrreducible P w k ε ↔
      (1 + ε) * optWeightedCost P w k ≤ optWeightedCost P w (k - 1) := by
  constructor
  · rintro ⟨_, h⟩
    convert h
  · intro h
    refine ⟨hk, ?_⟩
    convert h

/-- Weighted `(k, ε)`-irreducibility implies `2 ≤ k`. -/
theorem IsWeightedIrreducible.two_le {P : Finset E} {w : E → ℝ} {k : ℕ} {ε : ℝ}
    (hirr : IsWeightedIrreducible P w k ε) : 2 ≤ k :=
  hirr.1

/-- Weighted `(k, ε)`-irreducibility implies `(1 + ε) * Δ_k^w(P) ≤ Δ_{k-1}^w(P)`. -/
theorem IsWeightedIrreducible.cost_le {P : Finset E} {w : E → ℝ} {k : ℕ} {ε : ℝ}
    [NeZero k] [NeZero (k - 1)] (hirr : IsWeightedIrreducible P w k ε) :
    (1 + ε) * optWeightedCost P w k ≤ optWeightedCost P w (k - 1) :=
  (isWeightedIrreducible_iff P w hirr.two_le ε).mp hirr

end NormedDefs

section InnerProductDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weighted centroid `G(P) = (∑ p ∈ P, w p • p) / (∑ p ∈ P, w p)` via `Finset.centerMass`. -/
noncomputable def weightedCentroid (P : Finset E) (w : E → ℝ) : E :=
  P.centerMass w id

/-- Unweighted centroid `G(P) = |P|⁻¹ • ∑ p ∈ P, p` via `Finset.centroid`. -/
noncomputable def unweightedCentroid (P : Finset E) : E :=
  P.centroid ℝ id

/-- Unweighted arithmetic mean of an indexed sample `S : ι → E`. -/
noncomputable def sampleMean {ι : Type*} [Fintype ι] (S : ι → E) : E :=
  Finset.univ.centroid ℝ S

/-- Weighted centroid of an indexed sample `T : ι → E` under weight function `w : E → ℝ`. -/
noncomputable def weightedTupleCentroid {ι : Type*} [Fintype ι] (w : E → ℝ) (T : ι → E) : E :=
  Finset.univ.centerMass (fun j ↦ w (T j)) T

/-- Formula for `weightedCentroid` in terms of `weightedWeight`. -/
theorem weightedCentroid_eq_smul_sum (P : Finset E) (w : E → ℝ) :
    weightedCentroid P w = (weightedWeight P w)⁻¹ • ∑ p ∈ P, w p • p := by
  rw [weightedCentroid, Finset.centerMass, weightedWeight]
  rfl

/-- Unweighted centroid equals `|P|⁻¹ • ∑ p ∈ P, p` for nonempty `P`. -/
theorem unweightedCentroid_eq_smul_sum {P : Finset E} (hP : P.Nonempty) :
    unweightedCentroid P = (P.card : ℝ)⁻¹ • ∑ p ∈ P, p := by
  rw [unweightedCentroid, Finset.centroid_eq_centerMass P hP id, Finset.centerMass]
  rw [Finset.sum_centroidWeights_eq_one_of_nonempty ℝ P hP, inv_one, one_smul]
  simp only [Finset.centroidWeights_apply, id_eq, Finset.smul_sum]

/-- Unweighted centroid coincides with weighted centroid for unit weights on nonempty `P`. -/
theorem unweightedCentroid_eq_weightedCentroid {P : Finset E} (hP : P.Nonempty) :
    unweightedCentroid P = weightedCentroid P (fun _ ↦ 1) := by
  rw [unweightedCentroid_eq_smul_sum hP, weightedCentroid_eq_smul_sum, weightedWeight_one]
  simp

/-- Unweighted sample mean equals `(Fintype.card ι : ℝ)⁻¹ • ∑ j, S j` for nonempty `ι`. -/
theorem sampleMean_eq_smul_sum {ι : Type*} [Fintype ι] [Nonempty ι] (S : ι → E) :
    sampleMean S = (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, S j := by
  have huniv : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  rw [sampleMean, Finset.centroid_eq_centerMass Finset.univ huniv S, Finset.centerMass]
  rw [Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ huniv, inv_one, one_smul]
  simp only [Finset.centroidWeights_apply, Finset.card_univ, Finset.smul_sum]

/-- Weighted tuple centroid equals `(∑ j, w (T j))⁻¹ • ∑ j, w (T j) • T j`. -/
theorem weightedTupleCentroid_eq_smul_sum {ι : Type*} [Fintype ι] (w : E → ℝ) (T : ι → E) :
    weightedTupleCentroid w T = (∑ j : ι, w (T j))⁻¹ • ∑ j : ι, w (T j) • T j := by
  rfl

/-- Centered weighted sum `∑ p ∈ P, w p • (p - weightedCentroid P w)` vanishes when the total
weight is nonzero. -/
theorem sum_smul_sub_weightedCentroid {P : Finset E} {w : E → ℝ}
    (hW : weightedWeight P w ≠ 0) :
    ∑ p ∈ P, w p • (p - weightedCentroid P w) = 0 := by
  have h1 : ∑ p ∈ P, w p • (p - weightedCentroid P w) =
      (∑ p ∈ P, w p • p) - (∑ p ∈ P, w p) • weightedCentroid P w := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [h1, weightedCentroid_eq_smul_sum, ← weightedWeight, smul_smul, mul_inv_cancel₀ hW,
    one_smul, sub_self]

/-- **Lemma 1** (`lem:differentcenter`, `main.tex:712-716`): weighted parallel-axis / variance
decomposition around the weighted centroid `G(P)`. -/
theorem weightedCostOne_eq_centroid_add {P : Finset E} {w : E → ℝ} (c : E)
    (hW : weightedWeight P w ≠ 0) :
    weightedCostOne P w c =
      weightedCostOne P w (weightedCentroid P w) +
        weightedWeight P w * ‖c - weightedCentroid P w‖ ^ 2 := by
  set g := weightedCentroid P w
  have hexpand : ∀ p : E, ‖p - c‖ ^ 2 =
      ‖p - g‖ ^ 2 + ‖g - c‖ ^ 2 + 2 * ⟪p - g, g - c⟫ := fun p ↦ by
    have hsplit : p - c = (p - g) + (g - c) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  have hcross : ∑ p ∈ P, w p * ⟪p - g, g - c⟫ = 0 := by
    calc
      ∑ p ∈ P, w p * ⟪p - g, g - c⟫
          = ∑ p ∈ P, ⟪w p • (p - g), g - c⟫ := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [real_inner_smul_left]
      _ = ⟪∑ p ∈ P, w p • (p - g), g - c⟫ := (sum_inner P _ _).symm
      _ = ⟪(0 : E), g - c⟫ := by rw [sum_smul_sub_weightedCentroid hW]
      _ = 0 := inner_zero_left _
  calc
    weightedCostOne P w c
        = ∑ p ∈ P, w p * (‖p - g‖ ^ 2 + ‖g - c‖ ^ 2 + 2 * ⟪p - g, g - c⟫) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hexpand p]
    _ = (∑ p ∈ P, w p * ‖p - g‖ ^ 2) + (∑ p ∈ P, w p) * ‖g - c‖ ^ 2 +
          2 * ∑ p ∈ P, w p * ⟪p - g, g - c⟫ := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ = weightedCostOne P w g + weightedWeight P w * ‖c - g‖ ^ 2 := by
          rw [hcross, mul_zero, add_zero, norm_sub_rev g c]
          rfl

/-- Unweighted specialization of Lemma 1 (`lem:differentcenter`). -/
theorem unweightedCostOne_eq_centroid_add {P : Finset E} (hP : P.Nonempty) (c : E) :
    unweightedCostOne P c =
      unweightedCostOne P (unweightedCentroid P) +
        (P.card : ℝ) * ‖c - unweightedCentroid P‖ ^ 2 := by
  have hW : weightedWeight P (fun _ ↦ 1) ≠ 0 := by
    rw [weightedWeight_one]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hP).ne'
  rw [unweightedCostOne, unweightedCostOne, unweightedCentroid_eq_weightedCentroid hP,
    weightedCostOne_eq_centroid_add c hW, weightedWeight_one]

/-- The weighted centroid minimizes the weighted 1-means cost. -/
theorem weightedCostOne_centroid_le {P : Finset E} {w : E → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (c : E) :
    weightedCostOne P w (weightedCentroid P w) ≤ weightedCostOne P w c := by
  by_cases hW : weightedWeight P w = 0
  · have hzero : ∀ p ∈ P, w p = 0 := fun p hp ↦
      (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW p hp
    have hL : weightedCostOne P w (weightedCentroid P w) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by simp [hzero p hp]
    have hR : weightedCostOne P w c = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by simp [hzero p hp]
    rw [hL, hR]
  · rw [weightedCostOne_eq_centroid_add c hW]
    have hWnn : 0 ≤ weightedWeight P w := weightedWeight_nonneg hw
    linarith [mul_nonneg hWnn (sq_nonneg ‖c - weightedCentroid P w‖)]

/-- Optimal weighted 1-means cost equals the weighted 1-means cost of the weighted centroid. -/
theorem optWeightedCost_one {P : Finset E} {w : E → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) :
    optWeightedCost P w 1 = weightedCostOne P w (weightedCentroid P w) := by
  apply le_antisymm
  · simpa [weightedCost_one_eq] using
      optWeightedCost_le hw (fun _ : Fin 1 ↦ weightedCentroid P w)
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨C, rfl⟩
    rw [weightedCost_one_eq]
    exact weightedCostOne_centroid_le hw (C 0)

/-- An optimal weighted $k$-clustering of `(P, w)` consists of pairwise disjoint clusters
`O_1, …, O_k` partitioning `P` whose centroid cost attains `optWeightedCost P w k`. -/
@[ext]
structure OptimalClustering (P : Finset E) (w : E → ℝ) (k : ℕ) [NeZero k] where
  /-- The `k` clusters `O_0, …, O_{k-1}`. -/
  cluster : Fin k → Finset E
  /-- Distinct clusters are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (Function.onFun Disjoint cluster)
  /-- The clusters cover `P` exactly. -/
  mem_iff_exists : ∀ p : E, p ∈ P ↔ ∃ i : Fin k, p ∈ cluster i
  /-- Total weighted centroid cost equals `optWeightedCost P w k`. -/
  cost_eq_opt :
    ∑ i : Fin k, weightedCostOne (cluster i) w (weightedCentroid (cluster i) w) =
      optWeightedCost P w k

namespace OptimalClustering

variable {P : Finset E} {w : E → ℝ} {k : ℕ} [NeZero k]

/-- Weighted centroid `c_i = G(O_i)` of cluster `i`. -/
noncomputable def centroid (oc : OptimalClustering P w k) (i : Fin k) : E :=
  weightedCentroid (oc.cluster i) w

/-- Total weight `W_i = ∑ p ∈ O_i, w p` of cluster `i`. -/
noncomputable def weight (oc : OptimalClustering P w k) (i : Fin k) : ℝ :=
  weightedWeight (oc.cluster i) w

/-- Average clustering cost `r_i = Δ^w(O_i, c_i) / W_i` of cluster `i`. -/
noncomputable def avgCost (oc : OptimalClustering P w k) (i : Fin k) : ℝ :=
  weightedCostOne (oc.cluster i) w (oc.centroid i) / oc.weight i

/-- Formula for `oc.centroid i`. -/
theorem centroid_eq (oc : OptimalClustering P w k) (i : Fin k) :
    oc.centroid i = weightedCentroid (oc.cluster i) w := by
  rfl

/-- Formula for `oc.weight i`. -/
theorem weight_eq (oc : OptimalClustering P w k) (i : Fin k) :
    oc.weight i = weightedWeight (oc.cluster i) w := by
  rfl

/-- Sum of optimal cluster 1-means costs equals `optWeightedCost P w k`. -/
theorem sum_weightedCostOne_centroid (oc : OptimalClustering P w k) :
    ∑ i : Fin k, weightedCostOne (oc.cluster i) w (oc.centroid i) = optWeightedCost P w k :=
  oc.cost_eq_opt

/-- Every cluster is a subset of `P`. -/
theorem cluster_subset (oc : OptimalClustering P w k) (i : Fin k) :
    oc.cluster i ⊆ P := fun p hp ↦ (oc.mem_iff_exists p).mpr ⟨i, hp⟩

/-- Every point of `P` belongs to a unique cluster. -/
theorem exists_unique_cluster (oc : OptimalClustering P w k) {p : E} (hp : p ∈ P) :
    ∃! i : Fin k, p ∈ oc.cluster i := by
  obtain ⟨i, hi⟩ := (oc.mem_iff_exists p).mp hp
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (oc.pairwise_disjoint hne) hj hi

/-- Sum of cluster weights equals the total weight of `P`. -/
theorem sum_weight_eq (oc : OptimalClustering P w k) :
    ∑ i : Fin k, oc.weight i = weightedWeight P w := by
  classical
  have hbi : Finset.univ.biUnion oc.cluster = P := by
    ext p
    simp [oc.mem_iff_exists]
  calc
    ∑ i : Fin k, oc.weight i
        = weightedWeight (Finset.univ.biUnion oc.cluster) w := by
          symm
          exact weightedWeight_biUnion Finset.univ oc.cluster w fun i _ j _ hij ↦
            oc.pairwise_disjoint hij
    _ = weightedWeight P w := by rw [hbi]

/-- Sum of cluster costs for any center tuple `C` equals `weightedCost P w C`. -/
theorem sum_weightedCost_eq (oc : OptimalClustering P w k) {m : ℕ} [NeZero m] (C : Fin m → E) :
    ∑ i : Fin k, weightedCost (oc.cluster i) w C = weightedCost P w C := by
  classical
  have hbi : Finset.univ.biUnion oc.cluster = P := by
    ext p
    simp [oc.mem_iff_exists]
  calc
    ∑ i : Fin k, weightedCost (oc.cluster i) w C
        = weightedCost (Finset.univ.biUnion oc.cluster) w C := by
          symm
          exact weightedCost_biUnion Finset.univ oc.cluster w C fun i _ j _ hij ↦
            oc.pairwise_disjoint hij
    _ = weightedCost P w C := by rw [hbi]

/-- The optimal centroids attain `optWeightedCost P w k`. -/
theorem weightedCost_centroid_eq_opt (oc : OptimalClustering P w k) (hw : ∀ p ∈ P, 0 ≤ w p) :
    weightedCost P w oc.centroid = optWeightedCost P w k := by
  apply le_antisymm
  · rw [← oc.cost_eq_opt, ← oc.sum_weightedCost_eq]
    exact Finset.sum_le_sum fun i _ ↦
      weightedCost_le_weightedCostOne (fun p hp ↦ hw p (oc.cluster_subset i hp)) oc.centroid i
  · exact optWeightedCost_le hw oc.centroid

/-- For nonnegative weights, `avgCost` is nonnegative. -/
theorem avgCost_nonneg (oc : OptimalClustering P w k) (hw : ∀ p ∈ P, 0 ≤ w p) (i : Fin k) :
    0 ≤ oc.avgCost i := by
  refine div_nonneg ?_ ?_
  · exact weightedCostOne_nonneg (fun p hp ↦ hw p (oc.cluster_subset i hp)) _
  · exact weightedWeight_nonneg (fun p hp ↦ hw p (oc.cluster_subset i hp))

/-- For a positive-weight cluster, `weight i * avgCost i = Δ^w(O_i, c_i)`. -/
theorem weight_mul_avgCost (oc : OptimalClustering P w k) {i : Fin k} (hW : oc.weight i ≠ 0) :
    oc.weight i * oc.avgCost i = weightedCostOne (oc.cluster i) w (oc.centroid i) :=
  mul_div_cancel₀ _ hW

/-- For positive weights, every point in `O_i` is at least as close to `c_i` as to any `c_j`
(the Voronoi optimality property). -/
theorem mem_cluster_dist_le (oc : OptimalClustering P w k) (hw : ∀ p ∈ P, 0 < w p)
    {i : Fin k} {p : E} (hp : p ∈ oc.cluster i) (j : Fin k) :
    ‖p - oc.centroid i‖ ^ 2 ≤ ‖p - oc.centroid j‖ ^ 2 := by
  have hwnn : ∀ q ∈ P, 0 ≤ w q := fun q hq ↦ (hw q hq).le
  by_contra hlt
  push Not at hlt
  have hpoint : pointDistSq p oc.centroid < ‖p - oc.centroid i‖ ^ 2 :=
    lt_of_le_of_lt (pointDistSq_le p oc.centroid j) hlt
  have hstrict : weightedCost (oc.cluster i) w oc.centroid <
      weightedCostOne (oc.cluster i) w (oc.centroid i) := by
    refine Finset.sum_lt_sum (fun q hq ↦
        mul_le_mul_of_nonneg_left (pointDistSq_le q oc.centroid i)
          (hwnn q (oc.cluster_subset i hq)))
      ⟨p, hp, mul_lt_mul_of_pos_left hpoint (hw p (oc.cluster_subset i hp))⟩
  have htotal : weightedCost P w oc.centroid < optWeightedCost P w k := by
    rw [← oc.cost_eq_opt, ← oc.sum_weightedCost_eq]
    exact Finset.sum_lt_sum (fun l _ ↦
        weightedCost_le_weightedCostOne (fun q hq ↦ hwnn q (oc.cluster_subset l hq))
          oc.centroid l)
      ⟨i, Finset.mem_univ i, hstrict⟩
  exact absurd htotal (not_lt.mpr (optWeightedCost_le hwnn oc.centroid))

/-- Under `(k, ε)`-irreducibility with `ε > 0` and positive optimal cost `Δ_k^w(P) > 0`, every
optimal cluster is nonempty. -/
theorem cluster_nonempty_of_irreducible (oc : OptimalClustering P w k) (hw : ∀ p ∈ P, 0 ≤ w p)
    {ε : ℝ} (hε : 0 < ε) (hopt : 0 < optWeightedCost P w k)
    (hirr : IsWeightedIrreducible P w k ε) (i : Fin k) :
    (oc.cluster i).Nonempty := by
  obtain ⟨hk, hbound⟩ := hirr
  have hsub1 : NeZero (k - 1) := ⟨by omega⟩
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  let e : Fin (k - 1) → Fin k := fun j ↦
    if _ : j.1 < i.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
  let C' : Fin (k - 1) → E := fun j ↦ oc.centroid (e j)
  have hcover : ∀ l : Fin k, l ≠ i → ∃ j : Fin (k - 1), e j = l := fun l hli ↦ by
    by_cases hlt : l.1 < i.1
    · refine ⟨⟨l.1, by omega⟩, ?_⟩
      ext
      simp only [e, hlt, ↓reduceDIte]
    · have hgt : i.1 < l.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hli (Fin.ext h.symm))
      refine ⟨⟨l.1 - 1, by omega⟩, ?_⟩
      ext
      have hnot : ¬ (l.1 - 1 < i.1) := by omega
      simp only [e, hnot, ↓reduceDIte]
      omega
  have hle : weightedCost P w C' ≤ optWeightedCost P w k := by
    rw [← oc.cost_eq_opt, ← oc.sum_weightedCost_eq]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    by_cases hli : l = i
    · subst hli
      simp [hemp, weightedCost, weightedCostOne]
    · obtain ⟨j, hj⟩ := hcover l hli
      calc
        weightedCost (oc.cluster l) w C'
            ≤ weightedCostOne (oc.cluster l) w (C' j) :=
              weightedCost_le_weightedCostOne
                (fun p hp ↦ hw p (oc.cluster_subset l hp)) C' j
        _ = weightedCostOne (oc.cluster l) w (oc.centroid l) := by simp [C', hj]
  have hlt : optWeightedCost P w (k - 1) ≤ optWeightedCost P w k :=
    (optWeightedCost_le hw C').trans hle
  have hstrict : optWeightedCost P w k < (1 + ε) * optWeightedCost P w k := by
    nlinarith
  have hbound' : (1 + ε) * optWeightedCost P w k ≤ optWeightedCost P w (k - 1) := by
    convert hbound
  linarith

end OptimalClustering

/-- Every finite nonnegative-weight point set admits an optimal $k$-clustering (algebraic proof
via finiteness of cluster assignments and Lemma 1). -/
theorem exists_optimalClustering (P : Finset E) (w : E → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p)
    (k : ℕ) [NeZero k] : Nonempty (OptimalClustering P w k) := by
  classical
  let assignCost (α : {p // p ∈ P} → Fin k) : ℝ :=
    ∑ i : Fin k,
      let C := P.filter fun p ↦ ∃ hp : p ∈ P, α ⟨p, hp⟩ = i
      weightedCostOne C w (weightedCentroid C w)
  have hne : (Finset.univ : Finset ({p // p ∈ P} → Fin k)).Nonempty :=
    ⟨fun _ ↦ ⟨0, NeZero.pos k⟩, Finset.mem_univ _⟩
  obtain ⟨α₀, _, hα₀⟩ := Finset.exists_min_image Finset.univ assignCost hne
  let cl (i : Fin k) : Finset E := P.filter fun p ↦ ∃ hp : p ∈ P, α₀ ⟨p, hp⟩ = i
  have hdisj : Pairwise (Function.onFun Disjoint cl) := by
    intro i j hij
    change Disjoint (cl i) (cl j)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    simp only [cl, Finset.mem_filter] at hpi hpj
    obtain ⟨_, _, h1⟩ := hpi
    obtain ⟨_, _, h2⟩ := hpj
    exact hij (h1.symm.trans h2)
  have hmem : ∀ p : E, p ∈ P ↔ ∃ i : Fin k, p ∈ cl i := fun p ↦ by
    simp only [cl, Finset.mem_filter]
    constructor
    · intro hp
      exact ⟨α₀ ⟨p, hp⟩, hp, hp, rfl⟩
    · rintro ⟨_, hp, _⟩
      exact hp
  have hbi : Finset.univ.biUnion cl = P := by
    ext p
    simp [hmem]
  have hcost : assignCost α₀ = optWeightedCost P w k := by
    apply le_antisymm
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨C, rfl⟩
      let β : {p // p ∈ P} → Fin k := fun p ↦ (exists_eq_pointDistSq p.1 C).choose
      have hβ : ∀ p : {p // p ∈ P}, pointDistSq p.1 C = ‖p.1 - C (β p)‖ ^ 2 := fun p ↦
        (exists_eq_pointDistSq p.1 C).choose_spec
      let clβ (i : Fin k) : Finset E := P.filter fun p ↦ ∃ hp : p ∈ P, β ⟨p, hp⟩ = i
      have hdisjβ : Pairwise (Function.onFun Disjoint clβ) := by
        intro i j hij
        change Disjoint (clβ i) (clβ j)
        rw [Finset.disjoint_left]
        intro p hpi hpj
        simp only [clβ, Finset.mem_filter] at hpi hpj
        obtain ⟨_, _, h1⟩ := hpi
        obtain ⟨_, _, h2⟩ := hpj
        exact hij (h1.symm.trans h2)
      have hbiβ : Finset.univ.biUnion clβ = P := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, clβ, Finset.mem_filter]
        exact ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦ ⟨β ⟨p, hp⟩, hp, hp, rfl⟩⟩
      calc
        assignCost α₀ ≤ assignCost β := hα₀ β (Finset.mem_univ β)
        _ ≤ ∑ i : Fin k, weightedCostOne (clβ i) w (C i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact weightedCostOne_centroid_le
              (fun p hp ↦ hw p (Finset.mem_filter.mp hp).1) (C i)
        _ = ∑ i : Fin k, weightedCost (clβ i) w C := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            obtain ⟨hpP, _, hβi⟩ := Finset.mem_filter.mp hp
            rw [hβ ⟨p, hpP⟩, hβi]
        _ = weightedCost P w C := by
            rw [← hbiβ, weightedCost_biUnion]
            intro i _ j _ hij
            exact hdisjβ hij
    · let C₀ : Fin k → E := fun i ↦ weightedCentroid (cl i) w
      have hle : weightedCost P w C₀ ≤ assignCost α₀ := by
        rw [← hbi, weightedCost_biUnion]
        · exact Finset.sum_le_sum fun i _ ↦
            weightedCost_le_weightedCostOne
              (fun p hp ↦ hw p (Finset.mem_filter.mp hp).1) C₀ i
        · intro i _ j _ hij
          exact hdisj hij
      exact (optWeightedCost_le hw C₀).trans hle
  exact ⟨⟨cl, hdisj, hmem, hcost⟩⟩

/-- Every finite nonnegative-weight point set attains `optWeightedCost P w k` at some `k`-center
tuple. -/
theorem exists_optimal_centers (P : Finset E) (w : E → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p)
    (k : ℕ) [NeZero k] :
    ∃ C : Fin k → E, weightedCost P w C = optWeightedCost P w k := by
  obtain ⟨oc⟩ := exists_optimalClustering P w hw k
  exact ⟨oc.centroid, oc.weightedCost_centroid_eq_opt hw⟩

end InnerProductDefs

section WeightedD2Sampling

/-- Build a `PMF` on a finite type from nonnegative real weights with positive sum. -/
noncomputable def pmfOfNonnegWeights {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hsum : 0 < ∑ a, f a) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (f a / ∑ b, f b)) <| by
    have hnn : ∀ a : α, 0 ≤ f a / ∑ b, f b := fun a ↦ div_nonneg (hf a) hsum.le
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hnn a)]
    have h1 : (∑ a : α, f a / ∑ b, f b) = 1 := by
      rw [← Finset.sum_div, div_self hsum.ne']
    rw [h1, ENNReal.ofReal_one]

/-- Exact real probability mass of `pmfOfNonnegWeights`. -/
theorem pmfOfNonnegWeights_apply_toReal {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hsum : 0 < ∑ a, f a) (a : α) :
    (pmfOfNonnegWeights f hf hsum a).toReal = f a / ∑ b, f b := by
  simp only [pmfOfNonnegWeights, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (hf a) hsum.le)

/-- Support characterization of `pmfOfNonnegWeights`. -/
theorem mem_support_pmfOfNonnegWeights {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hsum : 0 < ∑ a, f a) (a : α) :
    a ∈ (pmfOfNonnegWeights f hf hsum).support ↔ 0 < f a := by
  rw [PMF.mem_support_iff, pmfOfNonnegWeights, PMF.ofFintype_apply, ne_eq,
    ENNReal.ofReal_eq_zero, not_le, div_pos_iff_of_pos_right hsum]

variable {E : Type*}

/-- **Definition (Weighted $D^2$-sampling, Step 1)** (`main.tex:690`): sample the initial center
from `P` with probability proportional to `w p`. -/
noncomputable def weightedInitPMF (P : Finset E) (w : E → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hW : 0 < weightedWeight P w) : PMF {p // p ∈ P} :=
  pmfOfNonnegWeights (fun p : {p // p ∈ P} ↦ w p.1) (fun p ↦ hw p.1 p.2) <| by
    simpa only [Finset.sum_coe_sort, weightedWeight] using hW

/-- Real probability mass of `weightedInitPMF`. -/
theorem weightedInitPMF_apply_toReal (P : Finset E) (w : E → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hW : 0 < weightedWeight P w) (p : {p // p ∈ P}) :
    (weightedInitPMF P w hw hW p).toReal = w p.1 / weightedWeight P w := by
  rw [weightedInitPMF, pmfOfNonnegWeights_apply_toReal, Finset.sum_coe_sort]
  rfl

/-- For unit weights on a nonempty finite set, `weightedInitPMF` equals
`Cslib.Probability.PMF.uniformOfFintype`. -/
theorem weightedInitPMF_unit_eq_uniform {P : Finset E} (hP : P.Nonempty) :
    weightedInitPMF P (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
      (by simpa [weightedWeight] using hP) =
      @Cslib.Probability.PMF.uniformOfFintype {p // p ∈ P} _ (Finset.Nonempty.to_subtype hP) := by
  have : Nonempty {p // p ∈ P} := Finset.Nonempty.to_subtype hP
  ext p
  simp only [weightedInitPMF, pmfOfNonnegWeights, PMF.ofFintype_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul, mul_one, one_div]
  rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hP)),
    ENNReal.ofReal_natCast]

section NormedSampling

variable [NormedAddCommGroup E]

/-- **Definition (Weighted $D^2$-sampling, Step 2)** (`main.tex:692`): sample the next center from
`P` with probability `w p * d(p, C)² / Δ^w(P, C)`. -/
noncomputable def weightedD2PMF (P : Finset E) (w : E → ℝ) {m : ℕ} [NeZero m] (C : Fin m → E)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hpos : 0 < weightedCost P w C) : PMF {p // p ∈ P} :=
  pmfOfNonnegWeights (fun p : {p // p ∈ P} ↦ w p.1 * pointDistSq p.1 C)
    (fun p ↦ mul_nonneg (hw p.1 p.2) (pointDistSq_nonneg p.1 C)) <| by
      have hsum : ∑ p : {p // p ∈ P}, w p.1 * pointDistSq p.1 C = weightedCost P w C :=
        Finset.sum_coe_sort P (fun p ↦ w p * pointDistSq p C)
      rwa [hsum]

/-- Real probability mass of `weightedD2PMF`. -/
theorem weightedD2PMF_apply_toReal (P : Finset E) (w : E → ℝ) {m : ℕ} [NeZero m] (C : Fin m → E)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hpos : 0 < weightedCost P w C) (p : {p // p ∈ P}) :
    (weightedD2PMF P w C hw hpos p).toReal = w p.1 * pointDistSq p.1 C / weightedCost P w C := by
  rw [weightedD2PMF, pmfOfNonnegWeights_apply_toReal]
  have hsum : ∑ b : {p // p ∈ P}, w b.1 * pointDistSq b.1 C = weightedCost P w C :=
    Finset.sum_coe_sort P (fun q ↦ w q * pointDistSq q C)
  rw [hsum]

/-- Conditional probability `w p * d(p, C)² / Δ^w(O, C)` of sampling `p ∈ O` given that a weighted
$D^2$-sample w.r.t. `C` falls in cluster `O`. -/
noncomputable def weightedD2CondProb (O : Finset E) (w : E → ℝ) {m : ℕ} [NeZero m] (C : Fin m → E)
    (p : E) : ℝ :=
  w p * pointDistSq p C / weightedCost O w C

/-- Explicit ratio formula for `weightedD2CondProb`. -/
theorem weightedD2CondProb_eq (O : Finset E) (w : E → ℝ) {m : ℕ} [NeZero m] (C : Fin m → E)
    (p : E) :
    weightedD2CondProb O w C p = w p * pointDistSq p C / weightedCost O w C := by
  rfl

/-- Totalized single-step weighted $D^2$-sampling distribution (falls back to `weightedInitPMF`
when `Δ^w(P, C) = 0`, i.e., all positive-weight points are already covered by `C`). -/
noncomputable def weightedD2StepPMF (P : Finset E) (w : E → ℝ) {m : ℕ} [NeZero m] (C : Fin m → E)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hW : 0 < weightedWeight P w) : PMF {p // p ∈ P} := by
  classical
  exact if hpos : 0 < weightedCost P w C then
    weightedD2PMF P w C hw hpos
  else
    weightedInitPMF P w hw hW

/-- **Definition (Weighted $D^2$-sampling, Steps 1–3)** (`main.tex:685-696`): sequential `k`-center
weighted $D^2$-sampling distribution on `Fin k → {p // p ∈ P}`. -/
noncomputable def weightedD2SeqPMF (P : Finset E) (w : E → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hW : 0 < weightedWeight P w) :
    (k : ℕ) → [NeZero k] → PMF (Fin k → {p // p ∈ P})
  | 0, h => absurd rfl h.out
  | 1, _ => (weightedInitPMF P w hw hW).map fun p _ ↦ p
  | m + 2, _ =>
      (weightedD2SeqPMF P w hw hW (m + 1)).bind fun C ↦
        (weightedD2StepPMF P w (fun j ↦ (C j : E)) hw hW).map fun next ↦
          Fin.snoc C next

end NormedSampling

end WeightedD2Sampling

section Algorithm1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Candidate center produced in Line 6 of **Algorithm 1** (`alg:PTASkmeans`, `main.tex:782-783`)
as the weighted centroid `G(T)` of an `M`-element sample tuple (multiset) `T` from `P`. -/
def Alg1CandidateCenter (P : Finset E) (w : E → ℝ) (M : ℕ) (c : E) : Prop :=
  ∃ T : Fin M → {p // p ∈ P}, c = weightedTupleCentroid w (fun j ↦ (T j : E))

/-- Characterization of `Alg1CandidateCenter`. -/
theorem alg1CandidateCenter_iff (P : Finset E) (w : E → ℝ) (M : ℕ) (c : E) :
    Alg1CandidateCenter P w M c ↔
      ∃ T : Fin M → {p // p ∈ P}, c = weightedTupleCentroid w (fun j ↦ (T j : E)) := by
  rfl

/-- Candidate center produced in Line 6 of **Algorithm 1** (`alg:PTASkmeans`, `main.tex:782-783`)
under the duplicate-free subset reading (`T ⊆ P`, `|T| = M`, `c = G(T)`). -/
def Alg1SubsetCandidateCenter (P : Finset E) (w : E → ℝ) (M : ℕ) (c : E) : Prop :=
  ∃ T : Finset E, T ⊆ P ∧ T.card = M ∧ c = weightedCentroid T w

/-- Every duplicate-free subset candidate center is also a tuple/multiset candidate center. -/
theorem Alg1SubsetCandidateCenter.toCandidateCenter {P : Finset E} {w : E → ℝ} {M : ℕ} {c : E}
    (h : Alg1SubsetCandidateCenter P w M c) : Alg1CandidateCenter P w M c := by
  classical
  obtain ⟨T, hTP, hcard, rfl⟩ := h
  let e : Fin M ≃ T := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  refine ⟨fun j ↦ ⟨(e j).1, hTP (e j).2⟩, ?_⟩
  rw [weightedCentroid_eq_smul_sum, weightedTupleCentroid_eq_smul_sum, weightedWeight]
  have h1 : ∑ j : Fin M, w (e j).1 = ∑ p ∈ T, w p := by
    rw [Equiv.sum_comp e (fun x : T ↦ w x.1), Finset.sum_coe_sort T w]
  have h2 : ∑ j : Fin M, w (e j).1 • (e j).1 = ∑ p ∈ T, w p • p := by
    rw [Equiv.sum_comp e (fun x : T ↦ w x.1 • x.1), Finset.sum_coe_sort T (fun p ↦ w p • p)]
  rw [h1, h2]

end Algorithm1

end Papers.arxiv_2508_06460
