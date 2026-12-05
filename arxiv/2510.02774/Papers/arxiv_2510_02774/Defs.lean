module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Qiong Chang, Yun Li, Jun
   Miyazaki, "GRNND: A GPU-Parallel Relative NN-Descent Algorithm for Efficient Approximate
   Nearest Neighbor Graph Construction", arXiv:2510.02774, https://arxiv.org/abs/2510.02774.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Nodup
public import Mathlib.Order.WithBot

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for GRNND and RNN-Descent (`arXiv:2510.02774`)

This module defines the shared mathematical objects from Table 1, Section 2, and Section 3 of
Xiang Li, Qiong Chang, Yun Li, and Jun Miyazaki, *"GRNND: A GPU-Parallel Relative NN-Descent
Algorithm for Efficient Approximate Nearest Neighbor Graph Construction"* (`arXiv:2510.02774`,
`main.tex`):

## Main definitions

- `rngRetain`: the pairwise Relative Neighborhood Graph (RNG) retention criterion of Equation (1)
  (`main.tex:216-221`).
- `relativeNeighborhoodGraph`: the undirected Relative Neighborhood Graph (`SimpleGraph V`) on a
  vertex set `V` embedded in a pseudometric space (`main.tex:215-224`).
- `IsRngNeighborhood`: the local RNG invariant for a vertex's refined neighbor list.
- `recallAtK`: Recall@k retrieval accuracy (`main.tex:193`).
- `closerPair`, `fartherPair`, `disorderedRedirectCond`: the disordered pairwise RNG comparison
  and redirection condition of Equation (2) (`main.tex:363-370`).
- `FixedPool`: a fixed-capacity neighbor pool of capacity `R` (`main.tex:459-518`) with
  `size`, `IsCompacted`, `IsDedup`, `entryList`, `entryFinset`, `maxDist`, `minDist`, `sumDist`,
  and `distMultiset`.
- `DoubleBuffer`: double-buffered per-vertex pools (`pool_1`, `pool_2`) with `clearAndSwap` and
  graph projection `toDigraph` (`main.tex:378, 397-398, 511-518`).

## Main results

- `rngRetain_iff_max_lt`: equivalence of Equation (1) with
  `max (dist v n₁) (dist v n₂) < dist n₁ n₂`.
- `rngRetain_euclidean_inner_lt`: in `EuclideanSpace ℝ (Fin D)`, Equation (1) implies strictly
  acute-bounded inner products (`2 * ⟪n₁ - v, n₂ - v⟫ < min ‖n₁ - v‖^2 ‖n₂ - v‖^2`, corresponding
  to pairwise angles strictly exceeding `60°`).
- `disorderedRedirect_strict_descent`: whenever Equation (2) triggers redirection, the redirected
  edge `(n_close, n_far)` is strictly shorter than the pruned edge `(v, n_far)`.
- `disorderedRedirect_iff_not_rngRetain_of_ne`: exact equivalence between Equation (2) and the
  negation of Equation (1) away from equidistant ties.
-/

public section

namespace Papers.arxiv_2510_02774

/-! ### Equation (1): Relative Neighborhood Graph Criterion and Recall@k -/

section RngDefs

variable {V X : Type*} [PseudoMetricSpace X]

/-- Pairwise Relative Neighborhood Graph (RNG) retention criterion from Equation (1)
(`main.tex:216-221`): for a center `v` and two candidate neighbors `n₁`, `n₂`, both edges are
retained only if `d(n₁, v) < d(n₁, n₂)` and `d(n₂, v) < d(n₁, n₂)`. -/
def rngRetain (v n₁ n₂ : X) : Prop :=
  dist n₁ v < dist n₁ n₂ ∧ dist n₂ v < dist n₁ n₂

/-- Unfolding characterization of `rngRetain`. -/
theorem rngRetain_iff (v n₁ n₂ : X) :
    rngRetain v n₁ n₂ ↔ dist n₁ v < dist n₁ n₂ ∧ dist n₂ v < dist n₁ n₂ :=
  Iff.rfl

/-- Symmetry of Equation (1) in the two candidate neighbors `n₁`, `n₂`. -/
theorem rngRetain_symm {v n₁ n₂ : X} (h : rngRetain v n₁ n₂) : rngRetain v n₂ n₁ := by
  rw [rngRetain_iff] at h ⊢
  rw [dist_comm n₂ n₁]
  exact ⟨h.2, h.1⟩

/-- Irreflexivity of Equation (1): a candidate cannot satisfy `rngRetain` with itself. -/
theorem not_rngRetain_self (v n : X) : ¬ rngRetain v n n := by
  intro h
  have h1 : dist n v < 0 := by simpa [dist_self] using h.1
  linarith [dist_nonneg (x := n) (y := v)]

/-- Equation (1) holds if and only if `max (dist v n₁) (dist v n₂) < dist n₁ n₂`. -/
theorem rngRetain_iff_max_lt (v n₁ n₂ : X) :
    rngRetain v n₁ n₂ ↔ max (dist v n₁) (dist v n₂) < dist n₁ n₂ := by
  rw [rngRetain_iff, max_lt_iff, dist_comm v n₁, dist_comm v n₂]

/-- The undirected Relative Neighborhood Graph (`SimpleGraph V`) induced by `pos : V → X`
(`main.tex:215-224`): distinct vertices `u`, `w` are adjacent iff no third vertex `z` is strictly
closer to both `u` and `w` than `u` and `w` are to each other. -/
def relativeNeighborhoodGraph (pos : V → X) : SimpleGraph V where
  Adj u w :=
    u ≠ w ∧ ∀ z : V, z ≠ u → z ≠ w →
      ¬ (dist (pos z) (pos u) < dist (pos u) (pos w) ∧
         dist (pos z) (pos w) < dist (pos u) (pos w))
  symm := ⟨fun u w h ↦ by
    refine ⟨h.1.symm, fun z hzw hzu hlt ↦ h.2 z hzu hzw ?_⟩
    rw [dist_comm (pos u) (pos w)]
    exact ⟨hlt.2, hlt.1⟩⟩
  loopless := ⟨fun v h ↦ h.1 rfl⟩

/-- Adjacency characterization of `relativeNeighborhoodGraph`. -/
theorem relativeNeighborhoodGraph_adj (pos : V → X) (u w : V) :
    (relativeNeighborhoodGraph pos).Adj u w ↔
      u ≠ w ∧ ∀ z : V, z ≠ u → z ≠ w →
        ¬ (dist (pos z) (pos u) < dist (pos u) (pos w) ∧
           dist (pos z) (pos w) < dist (pos u) (pos w)) :=
  Iff.rfl

/-- Local RNG neighborhood invariant for a candidate list `N` around `v` (`main.tex:215-224`):
every pair of distinct neighbors in `N` satisfies Equation (1). -/
def IsRngNeighborhood (pos : V → X) (v : V) (N : List V) : Prop :=
  ∀ ⦃n₁ n₂ : V⦄, n₁ ∈ N → n₂ ∈ N → n₁ ≠ n₂ →
    rngRetain (pos v) (pos n₁) (pos n₂)

/-- Characterization of `IsRngNeighborhood`. -/
theorem isRngNeighborhood_iff (pos : V → X) (v : V) (N : List V) :
    IsRngNeighborhood pos v N ↔
      ∀ ⦃n₁ n₂ : V⦄, n₁ ∈ N → n₂ ∈ N → n₁ ≠ n₂ →
        rngRetain (pos v) (pos n₁) (pos n₂) :=
  Iff.rfl

/-- The empty neighbor list trivially satisfies the local RNG invariant. -/
@[simp]
theorem isRngNeighborhood_nil (pos : V → X) (v : V) : IsRngNeighborhood pos v [] := by
  intro n₁ _ h₁
  cases h₁

/-- A singleton neighbor list trivially satisfies the local RNG invariant. -/
@[simp]
theorem isRngNeighborhood_singleton (pos : V → X) (v n : V) : IsRngNeighborhood pos v [n] := by
  intro n₁ n₂ h₁ h₂ hne
  simp only [List.mem_singleton] at h₁ h₂
  exact (hne (h₁.trans h₂.symm)).elim

/-- In `EuclideanSpace ℝ (Fin D)`, any two neighbors satisfying Equation (1) around `v` satisfy the
strict inner-product bound `2 * ⟪n₁ - v, n₂ - v⟫ < min ‖n₁ - v‖^2 ‖n₂ - v‖^2` (angular separation
strictly greater than `π / 3`), explaining the geometric sparsity of RNG-pruned neighborhoods. -/
theorem rngRetain_euclidean_inner_lt {D : ℕ} (v n₁ n₂ : EuclideanSpace ℝ (Fin D))
    (h : rngRetain v n₁ n₂) :
    2 * @inner ℝ _ _ (n₁ - v) (n₂ - v) < min (‖n₁ - v‖ ^ 2) (‖n₂ - v‖ ^ 2) := by
  rw [rngRetain_iff] at h
  have h1sq : ‖n₁ - v‖ ^ 2 < ‖n₁ - n₂‖ ^ 2 := by
    have h1 : ‖n₁ - v‖ < ‖n₁ - n₂‖ := by simpa [dist_eq_norm] using h.1
    nlinarith [norm_nonneg (n₁ - v), norm_nonneg (n₁ - n₂)]
  have h2sq : ‖n₂ - v‖ ^ 2 < ‖n₁ - n₂‖ ^ 2 := by
    have h2 : ‖n₂ - v‖ < ‖n₁ - n₂‖ := by simpa [dist_eq_norm] using h.2
    nlinarith [norm_nonneg (n₂ - v), norm_nonneg (n₁ - n₂)]
  have hexp :
      ‖n₁ - n₂‖ ^ 2 = ‖n₁ - v‖ ^ 2 - 2 * @inner ℝ _ _ (n₁ - v) (n₂ - v) + ‖n₂ - v‖ ^ 2 := by
    have hsub : n₁ - n₂ = (n₁ - v) - (n₂ - v) := by abel
    rw [hsub, norm_sub_sq_real]
  rw [lt_min_iff]
  constructor <;> linarith

/-- Recall@k retrieval accuracy (`main.tex:193`): the fraction of true nearest neighbors `truth`
retrieved in `retrieved`, guarded against `truth = ∅` by returning `0`. -/
noncomputable def recallAtK [DecidableEq V] (retrieved truth : Finset V) : ℝ :=
  if truth.card = 0 then 0 else ((retrieved ∩ truth).card : ℝ) / (truth.card : ℝ)

/-- Recall@k is always non-negative. -/
theorem recallAtK_nonneg [DecidableEq V] (retrieved truth : Finset V) :
    0 ≤ recallAtK retrieved truth := by
  unfold recallAtK
  split_ifs
  · exact le_rfl
  · positivity

/-- Recall@k is always at most `1`. -/
theorem recallAtK_le_one [DecidableEq V] (retrieved truth : Finset V) :
    recallAtK retrieved truth ≤ 1 := by
  unfold recallAtK
  split_ifs with h
  · norm_num
  · have hpos : (0 : ℝ) < (truth.card : ℝ) := by
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    rw [div_le_one hpos]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)

/-- Exact retrieval achieves Recall@k equal to `1` whenever the ground-truth set is nonempty. -/
theorem recallAtK_self [DecidableEq V] {truth : Finset V} (h : truth.Nonempty) :
    recallAtK truth truth = 1 := by
  have hne : truth.card ≠ 0 := Nat.ne_of_gt h.card_pos
  unfold recallAtK
  simp only [hne, ↓reduceIte, Finset.inter_self]
  exact div_self (Nat.cast_ne_zero.mpr hne)

/-- Recall@k is monotone in the retrieved neighbor set. -/
@[gcongr]
theorem recallAtK_mono [DecidableEq V] {r₁ r₂ truth : Finset V} (hsub : r₁ ⊆ r₂) :
    recallAtK r₁ truth ≤ recallAtK r₂ truth := by
  unfold recallAtK
  split_ifs with h
  · exact le_rfl
  · gcongr

end RngDefs

/-! ### Equation (2): Disordered Neighbor Propagation Comparison -/

section DisorderedDefs

variable {V X : Type*} [PseudoMetricSpace X]

/-- Redirection predicate of Equation (2) (`main.tex:366`) and Algorithm 4 line 6 (`main.tex:383`):
`d(n₁, n₂) < max(d(v, n₁), d(v, n₂))`. -/
def disorderedRedirectCond (v n₁ n₂ : X) : Prop :=
  dist n₁ n₂ < max (dist v n₁) (dist v n₂)

/-- Characterization of `disorderedRedirectCond`. -/
theorem disorderedRedirectCond_iff (v n₁ n₂ : X) :
    disorderedRedirectCond v n₁ n₂ ↔ dist n₁ n₂ < max (dist v n₁) (dist v n₂) :=
  Iff.rfl

/-- Symmetry of `disorderedRedirectCond` in the two candidate neighbors. -/
theorem disorderedRedirectCond_symm {v n₁ n₂ : X} (h : disorderedRedirectCond v n₁ n₂) :
    disorderedRedirectCond v n₂ n₁ := by
  rw [disorderedRedirectCond_iff] at h ⊢
  rw [dist_comm n₂ n₁, max_comm]
  exact h

/-- Away from equidistant ties `d(n₁, n₂) = max(d(v, n₁), d(v, n₂))`, Equation (2)'s redirection
condition is equivalent to the negation of Equation (1). -/
theorem disorderedRedirect_iff_not_rngRetain_of_ne {v n₁ n₂ : X}
    (hne : dist n₁ n₂ ≠ max (dist v n₁) (dist v n₂)) :
    disorderedRedirectCond v n₁ n₂ ↔ ¬ rngRetain v n₁ n₂ := by
  rw [disorderedRedirectCond_iff, rngRetain_iff_max_lt, not_lt]
  exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hne⟩

/-- Closer vertex `n_close = argmin_{x ∈ {n₁, n₂}} d(v, x)` of Equation (2) (`main.tex:365`),
breaking exact distance ties consistently by the vertex order `LinearOrder V`. -/
noncomputable def closerPair [LinearOrder V] (pos : V → X) (v n₁ n₂ : V) : V :=
  if dist (pos v) (pos n₁) < dist (pos v) (pos n₂) ∨
     (dist (pos v) (pos n₁) = dist (pos v) (pos n₂) ∧ n₁ ≤ n₂) then n₁ else n₂

/-- Farther vertex `n_far = argmax_{x ∈ {n₁, n₂}} d(v, x)` of Equation (2) (`main.tex:365`),
breaking exact distance ties consistently by the vertex order `LinearOrder V`. -/
noncomputable def fartherPair [LinearOrder V] (pos : V → X) (v n₁ n₂ : V) : V :=
  if dist (pos v) (pos n₁) < dist (pos v) (pos n₂) ∨
     (dist (pos v) (pos n₁) = dist (pos v) (pos n₂) ∧ n₁ ≤ n₂) then n₂ else n₁

/-- `closerPair` is symmetric in the two candidates `n₁`, `n₂`. -/
theorem closerPair_symm [LinearOrder V] (pos : V → X) (v n₁ n₂ : V) :
    closerPair pos v n₁ n₂ = closerPair pos v n₂ n₁ := by
  classical
  unfold closerPair
  by_cases hlt : dist (pos v) (pos n₁) < dist (pos v) (pos n₂)
  · have h2 : ¬ (dist (pos v) (pos n₂) < dist (pos v) (pos n₁) ∨
        (dist (pos v) (pos n₂) = dist (pos v) (pos n₁) ∧ n₂ ≤ n₁)) := by
      rintro (h | ⟨heq, _⟩) <;> linarith
    simp only [Or.inl hlt, ↓reduceIte, h2]
  · by_cases hgt : dist (pos v) (pos n₂) < dist (pos v) (pos n₁)
    · have h1 : ¬ (dist (pos v) (pos n₁) < dist (pos v) (pos n₂) ∨
          (dist (pos v) (pos n₁) = dist (pos v) (pos n₂) ∧ n₁ ≤ n₂)) := by
        rintro (h | ⟨heq, _⟩) <;> linarith
      simp only [h1, ↓reduceIte, Or.inl hgt]
    · have heq : dist (pos v) (pos n₁) = dist (pos v) (pos n₂) := le_antisymm
        (not_lt.mp hgt) (not_lt.mp hlt)
      rcases lt_trichotomy n₁ n₂ with hord | rfl | hord
      · have h1 : dist (pos v) (pos n₁) < dist (pos v) (pos n₂) ∨
            (dist (pos v) (pos n₁) = dist (pos v) (pos n₂) ∧ n₁ ≤ n₂) :=
          Or.inr ⟨heq, le_of_lt hord⟩
        have h2 : ¬ (dist (pos v) (pos n₂) < dist (pos v) (pos n₁) ∨
            (dist (pos v) (pos n₂) = dist (pos v) (pos n₁) ∧ n₂ ≤ n₁)) := by
          rintro (h | ⟨_, hle⟩)
          · exact hgt h
          · exact not_le_of_gt hord hle
        simp only [h1, ↓reduceIte, h2]
      · simp
      · have h1 : ¬ (dist (pos v) (pos n₁) < dist (pos v) (pos n₂) ∨
            (dist (pos v) (pos n₁) = dist (pos v) (pos n₂) ∧ n₁ ≤ n₂)) := by
          rintro (h | ⟨_, hle⟩)
          · exact hlt h
          · exact not_le_of_gt hord hle
        have h2 : dist (pos v) (pos n₂) < dist (pos v) (pos n₁) ∨
            (dist (pos v) (pos n₂) = dist (pos v) (pos n₁) ∧ n₂ ≤ n₁) :=
          Or.inr ⟨heq.symm, le_of_lt hord⟩
        simp only [h1, ↓reduceIte, h2]

/-- `fartherPair` is symmetric in the two candidates `n₁`, `n₂`. -/
theorem fartherPair_symm [LinearOrder V] (pos : V → X) (v n₁ n₂ : V) :
    fartherPair pos v n₁ n₂ = fartherPair pos v n₂ n₁ := by
  classical
  unfold fartherPair
  by_cases hlt : dist (pos v) (pos n₁) < dist (pos v) (pos n₂)
  · have h2 : ¬ (dist (pos v) (pos n₂) < dist (pos v) (pos n₁) ∨
        (dist (pos v) (pos n₂) = dist (pos v) (pos n₁) ∧ n₂ ≤ n₁)) := by
      rintro (h | ⟨heq, _⟩) <;> linarith
    simp only [Or.inl hlt, ↓reduceIte, h2]
  · by_cases hgt : dist (pos v) (pos n₂) < dist (pos v) (pos n₁)
    · have h1 : ¬ (dist (pos v) (pos n₁) < dist (pos v) (pos n₂) ∨
          (dist (pos v) (pos n₁) = dist (pos v) (pos n₂) ∧ n₁ ≤ n₂)) := by
        rintro (h | ⟨heq, _⟩) <;> linarith
      simp only [h1, ↓reduceIte, Or.inl hgt]
    · have heq : dist (pos v) (pos n₁) = dist (pos v) (pos n₂) := le_antisymm
        (not_lt.mp hgt) (not_lt.mp hlt)
      rcases lt_trichotomy n₁ n₂ with hord | rfl | hord
      · have h1 : dist (pos v) (pos n₁) < dist (pos v) (pos n₂) ∨
            (dist (pos v) (pos n₁) = dist (pos v) (pos n₂) ∧ n₁ ≤ n₂) :=
          Or.inr ⟨heq, le_of_lt hord⟩
        have h2 : ¬ (dist (pos v) (pos n₂) < dist (pos v) (pos n₁) ∨
            (dist (pos v) (pos n₂) = dist (pos v) (pos n₁) ∧ n₂ ≤ n₁)) := by
          rintro (h | ⟨_, hle⟩)
          · exact hgt h
          · exact not_le_of_gt hord hle
        simp only [h1, ↓reduceIte, h2]
      · simp
      · have h1 : ¬ (dist (pos v) (pos n₁) < dist (pos v) (pos n₂) ∨
            (dist (pos v) (pos n₁) = dist (pos v) (pos n₂) ∧ n₁ ≤ n₂)) := by
          rintro (h | ⟨_, hle⟩)
          · exact hlt h
          · exact not_le_of_gt hord hle
        have h2 : dist (pos v) (pos n₂) < dist (pos v) (pos n₁) ∨
            (dist (pos v) (pos n₂) = dist (pos v) (pos n₁) ∧ n₂ ≤ n₁) :=
          Or.inr ⟨heq.symm, le_of_lt hord⟩
        simp only [h1, ↓reduceIte, h2]

/-- `closerPair` attains `min (dist (pos v) (pos n₁)) (dist (pos v) (pos n₂))`. -/
theorem dist_closerPair [LinearOrder V] (pos : V → X) (v n₁ n₂ : V) :
    dist (pos v) (pos (closerPair pos v n₁ n₂)) =
      min (dist (pos v) (pos n₁)) (dist (pos v) (pos n₂)) := by
  classical
  unfold closerPair
  split_ifs with h
  · rcases h with hlt | ⟨heq, _⟩
    · exact (min_eq_left (le_of_lt hlt)).symm
    · rw [heq, min_self]
  · push Not at h
    rcases h with ⟨hle, hne⟩
    exact (min_eq_right hle).symm

/-- `fartherPair` attains `max (dist (pos v) (pos n₁)) (dist (pos v) (pos n₂))`. -/
theorem dist_fartherPair [LinearOrder V] (pos : V → X) (v n₁ n₂ : V) :
    dist (pos v) (pos (fartherPair pos v n₁ n₂)) =
      max (dist (pos v) (pos n₁)) (dist (pos v) (pos n₂)) := by
  classical
  unfold fartherPair
  split_ifs with h
  · rcases h with hlt | ⟨heq, _⟩
    · exact (max_eq_right (le_of_lt hlt)).symm
    · rw [heq, max_self]
  · push Not at h
    exact (max_eq_left h.1).symm

/-- Distance between `closerPair` and `fartherPair` equals `dist (pos n₁) (pos n₂)`. -/
theorem dist_closerPair_fartherPair [LinearOrder V] (pos : V → X) (v n₁ n₂ : V) :
    dist (pos (closerPair pos v n₁ n₂)) (pos (fartherPair pos v n₁ n₂)) =
      dist (pos n₁) (pos n₂) := by
  classical
  unfold closerPair fartherPair
  split_ifs
  · rfl
  · exact dist_comm (pos n₂) (pos n₁)

/-- For distinct candidates `n₁ ≠ n₂`, `closerPair` and `fartherPair` are distinct. -/
theorem closerPair_ne_fartherPair [LinearOrder V] (pos : V → X) (v : V) {n₁ n₂ : V}
    (hne : n₁ ≠ n₂) : closerPair pos v n₁ n₂ ≠ fartherPair pos v n₁ n₂ := by
  classical
  unfold closerPair fartherPair
  split_ifs
  · exact hne
  · exact hne.symm

/-- Both `closerPair` and `fartherPair` belong to `{n₁, n₂}`. -/
theorem closerPair_mem [LinearOrder V] (pos : V → X) (v n₁ n₂ : V) :
    closerPair pos v n₁ n₂ = n₁ ∨ closerPair pos v n₁ n₂ = n₂ := by
  classical
  unfold closerPair
  split_ifs <;> simp

/-- `fartherPair` is one of `n₁` or `n₂`. -/
theorem fartherPair_mem [LinearOrder V] (pos : V → X) (v n₁ n₂ : V) :
    fartherPair pos v n₁ n₂ = n₁ ∨ fartherPair pos v n₁ n₂ = n₂ := by
  classical
  unfold fartherPair
  split_ifs <;> simp

/-- Strict distance comparison determines `closerPair` and `fartherPair` without invoking the
tie-breaker. -/
theorem closerPair_fartherPair_of_lt [LinearOrder V] (pos : V → X) {v n₁ n₂ : V}
    (hlt : dist (pos v) (pos n₁) < dist (pos v) (pos n₂)) :
    closerPair pos v n₁ n₂ = n₁ ∧ fartherPair pos v n₁ n₂ = n₂ := by
  classical
  constructor
  · unfold closerPair
    simp only [Or.inl hlt, ↓reduceIte]
  · unfold fartherPair
    simp only [Or.inl hlt, ↓reduceIte]

/-- Strict-descent property of Equation (2) (`main.tex:363-370`): whenever redirection triggers on
`(n₁, n₂)`, the redirected edge `(n_close, n_far)` is strictly shorter than the pruned edge
`(v, n_far)`, and `d(v, n_close) ≤ d(v, n_far)`. -/
theorem disorderedRedirect_strict_descent [LinearOrder V] (pos : V → X) {v n₁ n₂ : V}
    (h : disorderedRedirectCond (pos v) (pos n₁) (pos n₂)) :
    dist (pos (closerPair pos v n₁ n₂)) (pos (fartherPair pos v n₁ n₂)) <
      dist (pos v) (pos (fartherPair pos v n₁ n₂)) ∧
    dist (pos v) (pos (closerPair pos v n₁ n₂)) ≤
      dist (pos v) (pos (fartherPair pos v n₁ n₂)) := by
  rw [dist_closerPair_fartherPair, dist_fartherPair, dist_closerPair]
  exact ⟨h, min_le_max⟩

/-- Lexicographic minimality prevents eviction: if `n*` is lexicographically minimal in
`(dist (pos v) (pos ·), ·)` against `n` with `n ≠ n*`, then `fartherPair pos v n* n ≠ n*` and
`fartherPair pos v n n* ≠ n*`. -/
theorem fartherPair_ne_of_lex_lt [LinearOrder V] (pos : V → X) {v nStar n : V}
    (hlex : dist (pos v) (pos nStar) < dist (pos v) (pos n) ∨
      (dist (pos v) (pos nStar) = dist (pos v) (pos n) ∧ nStar < n)) :
    fartherPair pos v nStar n ≠ nStar ∧ fartherPair pos v n nStar ≠ nStar := by
  classical
  have hne : n ≠ nStar := by
    rintro rfl
    rcases hlex with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
  have h1 : dist (pos v) (pos nStar) < dist (pos v) (pos n) ∨
      (dist (pos v) (pos nStar) = dist (pos v) (pos n) ∧ nStar ≤ n) := by
    rcases hlex with hlt | ⟨heq, hlt⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, le_of_lt hlt⟩
  have hfar : fartherPair pos v nStar n = n := by
    unfold fartherPair
    simp only [h1, ↓reduceIte]
  refine ⟨by rw [hfar]; exact hne, ?_⟩
  rw [fartherPair_symm, hfar]
  exact hne

end DisorderedDefs

/-! ### Fixed-Capacity Neighbor Pool and Double-Buffered Graph State -/

section FixedPoolDefs

/-- A fixed-capacity neighbor buffer of capacity `R` storing optional vertex entries (`none`
representing an empty slot `⊥`), corresponding to `pool_1[v]` and `pool_2[v]` in Algorithms 4 and
6 (`main.tex:378, 459-518`). -/
@[ext]
structure FixedPool (V : Type*) (R : ℕ) where
  /-- The `R` fixed slots of the neighbor buffer. -/
  slots : Fin R → Option V

namespace FixedPool

variable {V X : Type*} {R : ℕ}

/-- The empty fixed-capacity pool with all `R` slots set to `none` (`⊥`). -/
def empty (V : Type*) (R : ℕ) : FixedPool V R :=
  ⟨fun _ ↦ none⟩

instance : Inhabited (FixedPool V R) :=
  ⟨empty V R⟩

/-- Slot lookup on `FixedPool.empty`. -/
@[simp]
theorem empty_slots (i : Fin R) : (empty V R).slots i = none := by
  rfl

/-- Replace a single slot `i : Fin R` in a fixed-capacity pool. -/
def setSlot (p : FixedPool V R) (i : Fin R) (val : Option V) : FixedPool V R :=
  ⟨Function.update p.slots i val⟩

/-- Reading back the updated slot of `setSlot`. -/
@[simp]
theorem setSlot_slots_same (p : FixedPool V R) (i : Fin R) (val : Option V) :
    (p.setSlot i val).slots i = val := by
  simp [setSlot]

/-- Reading an untouched slot of `setSlot`. -/
@[simp]
theorem setSlot_slots_of_ne (p : FixedPool V R) {i j : Fin R} (h : j ≠ i) (val : Option V) :
    (p.setSlot i val).slots j = p.slots j := by
  simp [setSlot, h]

/-- Membership of a vertex `v` in a fixed-capacity pool (some slot holds `some v`). -/
def Mem (p : FixedPool V R) (v : V) : Prop :=
  ∃ i : Fin R, p.slots i = some v

/-- Characterization of `FixedPool.Mem`. -/
theorem mem_iff (p : FixedPool V R) (v : V) : p.Mem v ↔ ∃ i : Fin R, p.slots i = some v :=
  Iff.rfl

/-- No vertex belongs to the empty pool. -/
@[simp]
theorem not_mem_empty (v : V) : ¬ (empty V R).Mem v := by
  rintro ⟨i, hi⟩
  simp at hi

/-- Number of valid (`isSome`) entries in a fixed-capacity pool (`count` in Algorithm 6 line 10,
`main.tex:475`). -/
def size (p : FixedPool V R) : ℕ :=
  (Finset.univ.filter fun i : Fin R ↦ (p.slots i).isSome).card

/-- The empty pool has size `0`. -/
@[simp]
theorem size_empty : (empty V R).size = 0 := by
  simp [size]

/-- Pool size never exceeds the fixed capacity `R`. -/
theorem size_le (p : FixedPool V R) : p.size ≤ R := by
  calc p.size
      ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_filter_le _ _
    _ = R := Fintype.card_fin R

/-- A pool has `size = 0` iff every slot is `none`. -/
theorem size_eq_zero_iff (p : FixedPool V R) :
    p.size = 0 ↔ ∀ i : Fin R, p.slots i = none := by
  simp only [size, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, Option.not_isSome_iff_eq_none]

/-- A pool has `size = R` iff every slot is occupied (`isSome`). -/
theorem size_eq_cap_iff (p : FixedPool V R) :
    p.size = R ↔ ∀ i : Fin R, (p.slots i).isSome := by
  have h1 : p.size = (Finset.univ : Finset (Fin R)).card ↔
      ∀ i ∈ (Finset.univ : Finset (Fin R)), (p.slots i).isSome :=
    Finset.card_filter_eq_iff
  simpa [Fintype.card_fin] using h1

/-- Compacted buffer invariant: valid entries occupy the contiguous prefix `0, ..., size - 1`
(`main.tex:475-478`). -/
def IsCompacted (p : FixedPool V R) : Prop :=
  ∀ i : Fin R, (p.slots i).isSome ↔ i.1 < p.size

/-- Characterization of `IsCompacted`. -/
theorem isCompacted_iff (p : FixedPool V R) :
    p.IsCompacted ↔ ∀ i : Fin R, (p.slots i).isSome ↔ i.1 < p.size :=
  Iff.rfl

/-- The empty pool is compacted. -/
@[simp]
theorem isCompacted_empty : (empty V R).IsCompacted := by
  intro i
  simp

/-- In a compacted pool, every slot at index `≥ size` is `none`. -/
theorem slots_eq_none_of_ge_size {p : FixedPool V R} (hc : p.IsCompacted) {i : Fin R}
    (hi : p.size ≤ i.1) : p.slots i = none := by
  rw [← Option.not_isSome_iff_eq_none, hc i]
  exact Nat.not_lt.mpr hi

/-- In a compacted pool, every slot at index `< size` is `isSome`. -/
theorem slots_isSome_of_lt_size {p : FixedPool V R} (hc : p.IsCompacted) {i : Fin R}
    (hi : i.1 < p.size) : (p.slots i).isSome :=
  (hc i).mpr hi

/-- Deduplication invariant: no vertex appears in two distinct slots of `p`. -/
def IsDedup (p : FixedPool V R) : Prop :=
  ∀ ⦃i j : Fin R⦄ ⦃v : V⦄, p.slots i = some v → p.slots j = some v → i = j

/-- Characterization of `IsDedup`. -/
theorem isDedup_iff (p : FixedPool V R) :
    p.IsDedup ↔ ∀ ⦃i j : Fin R⦄ ⦃v : V⦄, p.slots i = some v → p.slots j = some v → i = j :=
  Iff.rfl

/-- The empty pool is deduplicated. -/
@[simp]
theorem isDedup_empty : (empty V R).IsDedup := by
  intro i _ _ hi
  simp at hi

/-- Ordered list of valid entries in slot order `0, 1, ..., R - 1`. -/
def entryList (p : FixedPool V R) : List V :=
  (List.finRange R).filterMap p.slots

/-- Membership in `entryList` is equivalent to `FixedPool.Mem`. -/
theorem mem_entryList_iff (p : FixedPool V R) (v : V) :
    v ∈ p.entryList ↔ p.Mem v := by
  simp [entryList, Mem]

/-- The empty pool has empty `entryList`. -/
@[simp]
theorem entryList_empty : (empty V R).entryList = [] := by
  simp [entryList]

/-- The length of `entryList` equals `p.size`. -/
theorem length_entryList (p : FixedPool V R) : p.entryList.length = p.size := by
  classical
  have h1 :
      p.entryList.length = ((List.finRange R).filter fun i ↦ (p.slots i).isSome).length := by
    unfold entryList
    induction (List.finRange R) with
    | nil => simp
    | cons a l ih =>
      cases h : p.slots a with
      | none => simp [h, ih]
      | some x => simp [h, ih]
  rw [h1, size]
  have hnodup : ((List.finRange R).filter fun i ↦ (p.slots i).isSome).Nodup :=
    (List.nodup_finRange R).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp

/-- `p.IsDedup` holds if and only if `p.entryList.Nodup`. -/
theorem isDedup_iff_entryList_nodup (p : FixedPool V R) :
    p.IsDedup ↔ p.entryList.Nodup := by
  classical
  constructor
  · intro hd
    unfold entryList
    refine (List.nodup_finRange R).filterMap (f := p.slots) ?_
    intro a b v ha hb
    exact hd ha hb
  · intro hnd i j v hi hj
    by_contra hne
    have hnodup : (List.finRange R).Nodup := List.nodup_finRange R
    have hi_mem : i ∈ List.finRange R := List.mem_finRange i
    have hj_mem : j ∈ List.finRange R := List.mem_finRange j
    have hcnt : 2 ≤ p.entryList.count v := by
      have hcount : ∀ l : List (Fin R), l.Nodup → i ∈ l → j ∈ l → i ≠ j →
          2 ≤ (l.filterMap p.slots).count v := by
        intro l
        induction l with
        | nil => intro _ hi'; cases hi'
        | cons a t ih =>
          intro hnt hia hja hij
          rw [List.nodup_cons] at hnt
          rcases List.mem_cons.mp hia with rfl | hit
          · rcases List.mem_cons.mp hja with hEq | hjt
            · exact (hij hEq.symm).elim
            · simp only [List.filterMap_cons, hi, List.count_cons, beq_self_eq_true,
                ite_true]
              have hmem : v ∈ t.filterMap p.slots :=
                List.mem_filterMap.mpr ⟨j, hjt, hj⟩
              have hpos : 1 ≤ (t.filterMap p.slots).count v :=
                List.count_pos_iff.mpr hmem
              omega
          · rcases List.mem_cons.mp hja with rfl | hjt
            · simp only [List.filterMap_cons, hj, List.count_cons, beq_self_eq_true,
                ite_true]
              have hmem : v ∈ t.filterMap p.slots :=
                List.mem_filterMap.mpr ⟨i, hit, hi⟩
              have hpos : 1 ≤ (t.filterMap p.slots).count v :=
                List.count_pos_iff.mpr hmem
              omega
            · have hrec := ih hnt.2 hit hjt hij
              cases hslot : p.slots a with
              | none => simp [hslot, hrec]
              | some y =>
                simp only [List.filterMap_cons, hslot, List.count_cons]
                omega
      exact hcount (List.finRange R) hnodup hi_mem hj_mem hne
    have hle1 : p.entryList.count v ≤ 1 := List.nodup_iff_count_le_one.mp hnd v
    omega

/-- Finite set of distinct valid neighbors stored in `p`. -/
def entryFinset [DecidableEq V] (p : FixedPool V R) : Finset V :=
  Finset.univ.biUnion fun i : Fin R ↦ (p.slots i).toFinset

/-- Membership in `entryFinset` is equivalent to `FixedPool.Mem`. -/
theorem mem_entryFinset_iff [DecidableEq V] (p : FixedPool V R) (v : V) :
    v ∈ p.entryFinset ↔ p.Mem v := by
  simp [entryFinset, Mem]

/-- The empty pool has empty `entryFinset`. -/
@[simp]
theorem entryFinset_empty [DecidableEq V] : (empty V R).entryFinset = ∅ := by
  ext v
  simp [mem_entryFinset_iff]

/-- In a deduplicated pool, `entryFinset.card = p.size`. -/
theorem card_entryFinset_of_isDedup [DecidableEq V] {p : FixedPool V R} (hd : p.IsDedup) :
    p.entryFinset.card = p.size := by
  have hnd : p.entryList.Nodup := (isDedup_iff_entryList_nodup p).mp hd
  have heq : p.entryFinset = p.entryList.toFinset := by
    ext v
    simp [mem_entryFinset_iff, mem_entryList_iff]
  rw [heq, List.toFinset_card_of_nodup hnd, length_entryList]

/-- Inserting into the next free slot `p.size` when `p` is compacted and not full preserves
compactedness and increments `size` by `1`. -/
theorem setSlot_size_compacted {p : FixedPool V R} (hc : p.IsCompacted) (hlt : p.size < R)
    (v : V) :
    let idx : Fin R := ⟨p.size, hlt⟩
    (p.setSlot idx (some v)).size = p.size + 1 ∧
    (p.setSlot idx (some v)).IsCompacted := by
  intro idx
  have hnone : p.slots idx = none := slots_eq_none_of_ge_size hc le_rfl
  have hfilt :
      Finset.univ.filter (fun i : Fin R ↦ ((p.setSlot idx (some v)).slots i).isSome) =
        insert idx (Finset.univ.filter fun i : Fin R ↦ (p.slots i).isSome) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hi : i = idx
    · subst hi
      simp [setSlot]
    · simp [setSlot, hi]
  have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin R ↦ (p.slots i).isSome) := by
    simp [hnone]
  have hsize : (p.setSlot idx (some v)).size = p.size + 1 := by
    unfold size
    rw [hfilt, Finset.card_insert_of_notMem hnotmem]
  refine ⟨hsize, ?_⟩
  intro i
  rw [hsize]
  by_cases hi : i = idx
  · subst hi
    simp [idx]
  · rw [setSlot_slots_of_ne p hi, hc i]
    have hvalne : i.1 ≠ p.size := fun heq ↦ hi (Fin.ext heq)
    omega

/-- Overwriting an already occupied slot preserves `size` and `IsCompacted`. -/
theorem setSlot_occupied_size_compacted {p : FixedPool V R} {idx : Fin R}
    (hocc : (p.slots idx).isSome) (v : V) :
    (p.setSlot idx (some v)).size = p.size ∧
    (p.IsCompacted → (p.setSlot idx (some v)).IsCompacted) := by
  have hfilt :
      Finset.univ.filter (fun i : Fin R ↦ ((p.setSlot idx (some v)).slots i).isSome) =
        Finset.univ.filter fun i : Fin R ↦ (p.slots i).isSome := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i = idx
    · subst hi
      simp [hocc]
    · simp [hi]
  have hsize : (p.setSlot idx (some v)).size = p.size := by
    unfold size
    rw [hfilt]
  refine ⟨hsize, fun hc i ↦ ?_⟩
  rw [hsize]
  by_cases hi : i = idx
  · subst hi
    simp [(hc i).mp hocc]
  · rw [setSlot_slots_of_ne p hi, hc i]

/-- Overwriting a single slot with a fresh element not already present in `p` preserves
`IsDedup`. -/
theorem setSlot_isDedup_of_not_mem {p : FixedPool V R} (hd : p.IsDedup) {idx : Fin R} {v : V}
    (hnot : ¬ p.Mem v) : (p.setSlot idx (some v)).IsDedup := by
  intro i j w hi hj
  by_cases h1 : i = idx <;> by_cases h2 : j = idx
  · exact h1.trans h2.symm
  · subst h1
    rw [setSlot_slots_same] at hi
    rw [setSlot_slots_of_ne p h2] at hj
    cases hi
    exact (hnot ⟨j, hj⟩).elim
  · subst h2
    rw [setSlot_slots_same] at hj
    rw [setSlot_slots_of_ne p h1] at hi
    cases hj
    exact (hnot ⟨i, hi⟩).elim
  · rw [setSlot_slots_of_ne p h1] at hi
    rw [setSlot_slots_of_ne p h2] at hj
    exact hd hi hj

/-- Membership characterization after replacing a single slot with `some v`. -/
theorem mem_setSlot_iff (p : FixedPool V R) (idx : Fin R) (v w : V) :
    (p.setSlot idx (some v)).Mem w ↔ w = v ∨ ∃ i : Fin R, i ≠ idx ∧ p.slots i = some w := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i = idx
    · subst h
      rw [setSlot_slots_same] at hi
      exact Or.inl (Option.some.inj hi).symm
    · rw [setSlot_slots_of_ne p h] at hi
      exact Or.inr ⟨i, h, hi⟩
  · rintro (rfl | ⟨i, hne, hi⟩)
    · exact ⟨idx, setSlot_slots_same p idx (some w)⟩
    · exact ⟨i, by rw [setSlot_slots_of_ne p hne]; exact hi⟩

section MetricStats

variable [PseudoMetricSpace X]

/-- Maximum distance from `center` to any valid neighbor in `p`, valued in `WithBot ℝ` so an empty
pool has `maxDist = ⊥` (`-∞`, matching Algorithm 6 line 16 `main.tex:483`). -/
noncomputable def maxDist (pos : V → X) (center : V) (p : FixedPool V R) : WithBot ℝ :=
  Finset.univ.sup fun i : Fin R ↦
    (p.slots i).elim ⊥ (fun n ↦ (dist (pos center) (pos n) : WithBot ℝ))

/-- Minimum distance from `center` to any valid neighbor in `p`, valued in `WithTop ℝ` so an empty
pool has `minDist = ⊤` (`+∞`). -/
noncomputable def minDist (pos : V → X) (center : V) (p : FixedPool V R) : WithTop ℝ :=
  Finset.univ.inf fun i : Fin R ↦
    (p.slots i).elim ⊤ (fun n ↦ (dist (pos center) (pos n) : WithTop ℝ))

/-- Sum of distances from `center` to all valid entries in `p` (Lyapunov energy for strict
replacement in Algorithm 6). -/
noncomputable def sumDist (pos : V → X) (center : V) (p : FixedPool V R) : ℝ :=
  ∑ i : Fin R, (p.slots i).elim 0 (fun n ↦ dist (pos center) (pos n))

/-- Multiset of distances from `center` to all valid entries in `p`. -/
noncomputable def distMultiset (pos : V → X) (center : V) (p : FixedPool V R) : Multiset ℝ :=
  (p.entryList.map fun n ↦ dist (pos center) (pos n) : Multiset ℝ)

/-- Every occupied slot has distance at most `p.maxDist`. -/
theorem dist_le_maxDist (pos : V → X) (center : V) {p : FixedPool V R} {i : Fin R} {n : V}
    (h : p.slots i = some n) :
    (dist (pos center) (pos n) : WithBot ℝ) ≤ p.maxDist pos center := by
  have hle := Finset.le_sup (f := fun j : Fin R ↦
    (p.slots j).elim (⊥ : WithBot ℝ) (fun m ↦ (dist (pos center) (pos m) : WithBot ℝ)))
    (Finset.mem_univ i)
  simpa [maxDist, h] using hle

/-- Every occupied slot has distance at least `p.minDist`. -/
theorem minDist_le_dist (pos : V → X) (center : V) {p : FixedPool V R} {i : Fin R} {n : V}
    (h : p.slots i = some n) :
    p.minDist pos center ≤ (dist (pos center) (pos n) : WithTop ℝ) := by
  have hle := Finset.inf_le (f := fun j : Fin R ↦
    (p.slots j).elim (⊤ : WithTop ℝ) (fun m ↦ (dist (pos center) (pos m) : WithTop ℝ)))
    (Finset.mem_univ i)
  simpa [minDist, h] using hle

/-- Upper-bound characterization of `p.maxDist`: `p.maxDist pos center ≤ b` iff every occupied slot
has distance at most `b`. -/
theorem maxDist_le_iff (pos : V → X) (center : V) (p : FixedPool V R) (b : WithBot ℝ) :
    p.maxDist pos center ≤ b ↔
      ∀ (i : Fin R) (n : V), p.slots i = some n →
        (dist (pos center) (pos n) : WithBot ℝ) ≤ b := by
  unfold maxDist
  rw [Finset.sup_le_iff]
  constructor
  · intro h i n hs
    have hi := h i (Finset.mem_univ i)
    simpa [hs] using hi
  · intro h i _
    cases hs : p.slots i with
    | none => simp
    | some n => simpa [hs] using h i n hs

/-- Lower-bound characterization of `p.minDist`: `b ≤ p.minDist pos center` iff every occupied slot
has distance at least `b`. -/
theorem le_minDist_iff (pos : V → X) (center : V) (p : FixedPool V R) (b : WithTop ℝ) :
    b ≤ p.minDist pos center ↔
      ∀ (i : Fin R) (n : V), p.slots i = some n →
        b ≤ (dist (pos center) (pos n) : WithTop ℝ) := by
  unfold minDist
  rw [Finset.le_inf_iff]
  constructor
  · intro h i n hs
    have hi := h i (Finset.mem_univ i)
    simpa [hs] using hi
  · intro h i _
    cases hs : p.slots i with
    | none => simp
    | some n => simpa [hs] using h i n hs

/-- `distMultiset` is the multiset of distances of `p.entryList`. -/
theorem distMultiset_eq_entryList_map (pos : V → X) (center : V) (p : FixedPool V R) :
    p.distMultiset pos center =
      (p.entryList : Multiset V).map (fun n ↦ dist (pos center) (pos n)) := by
  unfold distMultiset
  simp

/-- `p.maxDist` is `⊥` if and only if every slot of `p` is `none`. -/
theorem maxDist_eq_bot_iff (pos : V → X) (center : V) (p : FixedPool V R) :
    p.maxDist pos center = ⊥ ↔ ∀ i : Fin R, p.slots i = none := by
  unfold maxDist
  rw [Finset.sup_eq_bot_iff]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    cases hs : p.slots i with
    | none => rfl
    | some n => simp [hs] at hi
  · intro h i _
    simp [h i]

/-- If `p` is nonempty (`0 < p.size`), then `p.maxDist` is attained by some occupied slot. -/
theorem exists_slot_eq_maxDist (pos : V → X) (center : V) {p : FixedPool V R}
    (hpos : 0 < p.size) :
    ∃ (i : Fin R) (n : V), p.slots i = some n ∧
      (dist (pos center) (pos n) : WithBot ℝ) = p.maxDist pos center := by
  have hne : (Finset.univ : Finset (Fin R)).Nonempty := by
    have hR : 0 < R := lt_of_lt_of_le hpos p.size_le
    exact ⟨⟨0, hR⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin R)) hne
    (fun j : Fin R ↦ (p.slots j).elim (⊥ : WithBot ℝ)
      (fun m ↦ (dist (pos center) (pos m) : WithBot ℝ)))
  cases hs : p.slots i with
  | none =>
    have hbot : p.maxDist pos center = ⊥ := by
      unfold maxDist
      rw [hi, hs]
      rfl
    have hall := (maxDist_eq_bot_iff pos center p).mp hbot
    have h0 : p.size = 0 := (size_eq_zero_iff p).mpr hall
    omega
  | some n =>
    exact ⟨i, n, hs, by unfold maxDist; rw [hi, hs]; rfl⟩

/-- Replacing an occupied slot `idx` holding `old` with `cand` changes `sumDist` by
`dist center cand - dist center old`. -/
theorem sumDist_setSlot_of_some (pos : V → X) (center : V) {p : FixedPool V R} {idx : Fin R}
    {old : V} (h : p.slots idx = some old) (cand : V) :
    (p.setSlot idx (some cand)).sumDist pos center + dist (pos center) (pos old) =
      p.sumDist pos center + dist (pos center) (pos cand) := by
  classical
  unfold sumDist
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
      ← Finset.add_sum_erase _ (fun i : Fin R ↦ (p.slots i).elim 0
        (fun n ↦ dist (pos center) (pos n))) (Finset.mem_univ idx)]
  have hrest :
      ∑ i ∈ Finset.univ.erase idx,
          ((p.setSlot idx (some cand)).slots i).elim 0 (fun n ↦ dist (pos center) (pos n)) =
        ∑ i ∈ Finset.univ.erase idx,
          (p.slots i).elim 0 (fun n ↦ dist (pos center) (pos n)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [setSlot_slots_of_ne p (Finset.ne_of_mem_erase hi)]
  rw [hrest, setSlot_slots_same, h]
  simp only [Option.elim_some]
  ring

/-- `distMultiset` has cardinality equal to `p.size`. -/
theorem card_distMultiset (pos : V → X) (center : V) (p : FixedPool V R) :
    (p.distMultiset pos center).card = p.size := by
  simp [distMultiset, length_entryList]

/-- `distMultiset` equals the `Finset.univ` image-filterMap multiset over `Fin R`. -/
theorem distMultiset_eq_filterMap (pos : V → X) (center : V) (p : FixedPool V R) :
    p.distMultiset pos center =
      (Finset.univ : Finset (Fin R)).val.filterMap
        (fun i ↦ (p.slots i).map fun n ↦ dist (pos center) (pos n)) := by
  have huniv : (Finset.univ : Finset (Fin R)).val = (List.finRange R : Multiset (Fin R)) := by
    have hnd : (List.finRange R).Nodup := List.nodup_finRange R
    have hset : (List.finRange R).toFinset = (Finset.univ : Finset (Fin R)) := by
      ext i
      simp
    rw [← hset, List.toFinset_val, List.dedup_eq_self.mpr hnd]
  rw [huniv]
  unfold distMultiset entryList
  rw [Multiset.filterMap_coe]
  congr 1
  induction (List.finRange R) with
  | nil => simp
  | cons a l ih =>
    cases hs : p.slots a with
    | none => simp [hs, ih]
    | some n => simp [hs, ih]

private theorem multiset_filterMap_congr {α β : Type*} {s : Multiset α} {f g : α → Option β}
    (h : ∀ a ∈ s, f a = g a) : s.filterMap f = s.filterMap g := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    have ha : f a = g a := h a (Multiset.mem_cons_self a t)
    have ht : t.filterMap f = t.filterMap g :=
      ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
    cases hfa : f a with
    | none =>
      have hga : g a = none := ha.symm.trans hfa
      rw [Multiset.filterMap_cons_none (f := f) _ _ hfa,
          Multiset.filterMap_cons_none (f := g) _ _ hga, ht]
    | some b =>
      have hga : g a = some b := ha.symm.trans hfa
      rw [Multiset.filterMap_cons_some _ _ _ hfa, Multiset.filterMap_cons_some _ _ _ hga, ht]

/-- Replacing an empty slot `idx` with `some cand` adds `dist center cand` to `distMultiset`. -/
theorem distMultiset_setSlot_of_none (pos : V → X) (center : V) {p : FixedPool V R} {idx : Fin R}
    (h : p.slots idx = none) (cand : V) :
    (p.setSlot idx (some cand)).distMultiset pos center =
      dist (pos center) (pos cand) ::ₘ p.distMultiset pos center := by
  classical
  rw [distMultiset_eq_filterMap, distMultiset_eq_filterMap]
  have hcons :
      (Finset.univ : Finset (Fin R)).val = idx ::ₘ (Finset.univ.erase idx).val := by
    have h1 := Finset.insert_val_of_notMem (Finset.notMem_erase idx (Finset.univ : Finset (Fin R)))
    rwa [Finset.insert_erase (Finset.mem_univ idx)] at h1
  rw [hcons]
  let f₁ : Fin R → Option ℝ := fun i ↦
    ((p.setSlot idx (some cand)).slots i).map fun n ↦ dist (pos center) (pos n)
  let f₂ : Fin R → Option ℝ := fun i ↦
    (p.slots i).map fun n ↦ dist (pos center) (pos n)
  have hs1 : f₁ idx = some (dist (pos center) (pos cand)) := by simp [f₁]
  have hs2 : f₂ idx = none := by simp [f₂, h]
  change Multiset.filterMap f₁ _ = dist (pos center) (pos cand) ::ₘ Multiset.filterMap f₂ _
  rw [Multiset.filterMap_cons_some f₁ idx _ hs1, Multiset.filterMap_cons_none (f := f₂) idx _ hs2]
  congr 1
  refine multiset_filterMap_congr fun i hi ↦ ?_
  have hne : i ≠ idx := Finset.ne_of_mem_erase (Finset.mem_val.mp hi)
  simp [f₁, f₂, setSlot_slots_of_ne p hne]

/-- Replacing an occupied slot `idx` holding `old` with `cand` swaps `dist center old` for
`dist center cand` in `distMultiset`. -/
theorem distMultiset_setSlot_of_some (pos : V → X) (center : V) {p : FixedPool V R} {idx : Fin R}
    {old : V} (h : p.slots idx = some old) (cand : V) :
    dist (pos center) (pos old) ::ₘ (p.setSlot idx (some cand)).distMultiset pos center =
      dist (pos center) (pos cand) ::ₘ p.distMultiset pos center := by
  classical
  rw [distMultiset_eq_filterMap, distMultiset_eq_filterMap]
  have hcons :
      (Finset.univ : Finset (Fin R)).val = idx ::ₘ (Finset.univ.erase idx).val := by
    have h1 := Finset.insert_val_of_notMem (Finset.notMem_erase idx (Finset.univ : Finset (Fin R)))
    rwa [Finset.insert_erase (Finset.mem_univ idx)] at h1
  rw [hcons]
  let f₁ : Fin R → Option ℝ := fun i ↦
    ((p.setSlot idx (some cand)).slots i).map fun n ↦ dist (pos center) (pos n)
  let f₂ : Fin R → Option ℝ := fun i ↦
    (p.slots i).map fun n ↦ dist (pos center) (pos n)
  have hs1 : f₁ idx = some (dist (pos center) (pos cand)) := by simp [f₁]
  have hs2 : f₂ idx = some (dist (pos center) (pos old)) := by simp [f₂, h]
  change dist (pos center) (pos old) ::ₘ Multiset.filterMap f₁ _ =
    dist (pos center) (pos cand) ::ₘ Multiset.filterMap f₂ _
  rw [Multiset.filterMap_cons_some f₁ idx _ hs1, Multiset.filterMap_cons_some f₂ idx _ hs2,
      Multiset.cons_swap]
  congr 2
  refine multiset_filterMap_congr fun i hi ↦ ?_
  have hne : i ≠ idx := Finset.ne_of_mem_erase (Finset.mem_val.mp hi)
  simp [f₁, f₂, setSlot_slots_of_ne p hne]

/-- Inserting into an empty slot cannot increase `minDist`, and bounds `minDist` by the inserted
candidate's distance. -/
theorem minDist_setSlot_of_none_le (pos : V → X) (center : V) {p : FixedPool V R} {idx : Fin R}
    (h : p.slots idx = none) (cand : V) :
    (p.setSlot idx (some cand)).minDist pos center ≤ p.minDist pos center ∧
    (p.setSlot idx (some cand)).minDist pos center ≤
      (dist (pos center) (pos cand) : WithTop ℝ) := by
  refine ⟨?_, minDist_le_dist pos center (setSlot_slots_same p idx (some cand))⟩
  unfold minDist
  refine Finset.le_inf fun j _ ↦ ?_
  by_cases hj : j = idx
  · subst hj
    simp [h]
  · have hle := Finset.inf_le (f := fun k : Fin R ↦
      ((p.setSlot idx (some cand)).slots k).elim (⊤ : WithTop ℝ)
        (fun m ↦ (dist (pos center) (pos m) : WithTop ℝ))) (Finset.mem_univ j)
    simpa [setSlot_slots_of_ne p hj] using hle

/-- Replacing an occupied slot holding `old` with a strictly closer candidate `cand` does not
increase `minDist` or `maxDist`. -/
theorem minDist_maxDist_setSlot_le (pos : V → X) (center : V) {p : FixedPool V R} {idx : Fin R}
    {old : V} (h : p.slots idx = some old) {cand : V}
    (hlt : dist (pos center) (pos cand) ≤ dist (pos center) (pos old)) :
    (p.setSlot idx (some cand)).minDist pos center ≤ p.minDist pos center ∧
    (p.setSlot idx (some cand)).maxDist pos center ≤ p.maxDist pos center := by
  constructor
  · unfold minDist
    refine Finset.le_inf fun j _ ↦ ?_
    by_cases hj : j = idx
    · subst hj
      have h1 := minDist_le_dist pos center (setSlot_slots_same p j (some cand))
      have h2 : (dist (pos center) (pos cand) : WithTop ℝ) ≤
          (dist (pos center) (pos old) : WithTop ℝ) := WithTop.coe_le_coe.mpr hlt
      simpa [minDist, h] using h1.trans h2
    · have hle := Finset.inf_le (f := fun k : Fin R ↦
        ((p.setSlot idx (some cand)).slots k).elim (⊤ : WithTop ℝ)
          (fun m ↦ (dist (pos center) (pos m) : WithTop ℝ))) (Finset.mem_univ j)
      simpa [setSlot_slots_of_ne p hj] using hle
  · unfold maxDist
    refine Finset.sup_le fun j _ ↦ ?_
    by_cases hj : j = idx
    · subst hj
      have h1 : (dist (pos center) (pos cand) : WithBot ℝ) ≤
          (dist (pos center) (pos old) : WithBot ℝ) := WithBot.coe_le_coe.mpr hlt
      have h2 := dist_le_maxDist pos center h
      simpa [maxDist, setSlot_slots_same] using h1.trans h2
    · have hle := Finset.le_sup (f := fun k : Fin R ↦
        (p.slots k).elim (⊥ : WithBot ℝ)
          (fun m ↦ (dist (pos center) (pos m) : WithBot ℝ))) (Finset.mem_univ j)
      simpa [setSlot_slots_of_ne p hj] using hle

/-- Every real entry of `distMultiset` comes from some occupied slot of `p`. -/
theorem mem_distMultiset_iff (pos : V → X) (center : V) (p : FixedPool V R) (r : ℝ) :
    r ∈ p.distMultiset pos center ↔
      ∃ (i : Fin R) (n : V), p.slots i = some n ∧ dist (pos center) (pos n) = r := by
  simp only [distMultiset, Multiset.mem_coe, List.mem_map, mem_entryList_iff, mem_iff]
  constructor
  · rintro ⟨n, ⟨i, hi⟩, hr⟩
    exact ⟨i, n, hi, hr⟩
  · rintro ⟨i, n, hi, hr⟩
    exact ⟨n, ⟨i, hi⟩, hr⟩

/-- `p.minDist` is `⊤` if and only if every slot of `p` is `none`. -/
theorem minDist_eq_top_iff (pos : V → X) (center : V) (p : FixedPool V R) :
    p.minDist pos center = ⊤ ↔ ∀ i : Fin R, p.slots i = none := by
  unfold minDist
  rw [Finset.inf_eq_top_iff]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    cases hs : p.slots i with
    | none => rfl
    | some n => simp [hs] at hi
  · intro h i _
    simp [h i]

/-- A pool containing some vertex has strictly positive `size`. -/
theorem size_pos_of_mem {p : FixedPool V R} {v : V} (hv : p.Mem v) : 0 < p.size := by
  rcases hv with ⟨i, hi⟩
  refine Finset.card_pos.mpr ⟨i, ?_⟩
  simp [hi]

end MetricStats

end FixedPool

/-- Double-buffered neighbor pools per vertex (`pool_1`, `pool_2`) from Algorithm 4 and
Section 3.5 (`main.tex:378, 397-398, 511-518`). -/
@[ext]
structure DoubleBuffer (V : Type*) (R : ℕ) where
  /-- Read buffer `pool_1[v]` holding the current iteration's neighbor sets. -/
  readBuf : V → FixedPool V R
  /-- Write buffer `pool_2[v]` accumulating filtered updates for the next iteration. -/
  writeBuf : V → FixedPool V R

namespace DoubleBuffer

variable {V : Type*} {R : ℕ}

/-- Initialize a `DoubleBuffer` with read buffer `init` and empty write buffer. -/
def ofRead (init : V → FixedPool V R) : DoubleBuffer V R :=
  ⟨init, fun _ ↦ FixedPool.empty V R⟩

/-- Read buffer of `DoubleBuffer.ofRead`. -/
@[simp]
theorem ofRead_readBuf (init : V → FixedPool V R) :
    (ofRead init).readBuf = init := by
  rfl

/-- Write buffer of `DoubleBuffer.ofRead` is empty at every vertex. -/
@[simp]
theorem ofRead_writeBuf (init : V → FixedPool V R) (v : V) :
    (ofRead init).writeBuf v = FixedPool.empty V R := by
  rfl

/-- Clear `pool_1` and swap `pool_1 ↔ pool_2` (Algorithm 4 lines 17–18, `main.tex:397-398`). -/
def clearAndSwap (buf : DoubleBuffer V R) : DoubleBuffer V R :=
  ⟨buf.writeBuf, fun _ ↦ FixedPool.empty V R⟩

/-- After `clearAndSwap`, the new read buffer equals the previous write buffer. -/
@[simp]
theorem clearAndSwap_readBuf (buf : DoubleBuffer V R) :
    buf.clearAndSwap.readBuf = buf.writeBuf := by
  rfl

/-- After `clearAndSwap`, the new write buffer is empty for every vertex. -/
@[simp]
theorem clearAndSwap_writeBuf (buf : DoubleBuffer V R) (v : V) :
    buf.clearAndSwap.writeBuf v = FixedPool.empty V R := by
  rfl

/-- Directed proximity graph `Digraph V` represented by the read buffer (`(v, n) ∈ E ↔ n ∈ N_v`). -/
def toDigraph (buf : DoubleBuffer V R) : Digraph V where
  Adj v n := (buf.readBuf v).Mem n

/-- Adjacency in `buf.toDigraph` is membership in `buf.readBuf v`. -/
theorem toDigraph_adj (buf : DoubleBuffer V R) (v n : V) :
    buf.toDigraph.Adj v n ↔ (buf.readBuf v).Mem n :=
  Iff.rfl

/-- A `DoubleBuffer` is loop-free if no vertex belongs to its own read buffer. -/
def IsLoopFree (buf : DoubleBuffer V R) : Prop :=
  ∀ v : V, ¬ (buf.readBuf v).Mem v

/-- Characterization of `DoubleBuffer.IsLoopFree`. -/
theorem isLoopFree_iff (buf : DoubleBuffer V R) :
    buf.IsLoopFree ↔ ∀ v : V, ¬ (buf.readBuf v).Mem v :=
  Iff.rfl

/-- Every `DoubleBuffer` represents a graph with out-degree bounded by the fixed capacity `R`. -/
theorem outDegree_le (buf : DoubleBuffer V R) (v : V) :
    (buf.readBuf v).size ≤ R :=
  (buf.readBuf v).size_le

end DoubleBuffer

end FixedPoolDefs

end Papers.arxiv_2510_02774

end
