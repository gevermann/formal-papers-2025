module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elishan C. Braun, Gabriella Bretti, Melania
   Di Fazio, Laura Medeghini, Mario Pezzella, "Data-Informed Mathematical Characterization of
   Absorption Properties in Artificial and Natural Porous Materials", arXiv:2506.07656,
   https://arxiv.org/abs/2506.07656, DOI: https://doi.org/10.1016/j.amc.2026.130132. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Dynamic Time Warping Discrepancy and Bellman Dynamic Programming

Formalization under standard Lean axioms of the admissible warping paths and Euclidean Dynamic
Time Warping (DTW) distance from Section 5 of
Elishan C. Braun, Gabriella Bretti, Melania Di Fazio, Laura Medeghini, and Mario Pezzella,
*Data-Informed Mathematical Characterization of Absorption Properties in Artificial and Natural
Porous Materials* (`arXiv:2506.07656v1`).

## Main declarations

- **Admissible warping paths and finite enumeration**:
  `Papers.arxiv_2506_07656.IsWarpingStep`,
  `Papers.arxiv_2506_07656.IsWarpingPath`,
  `Papers.arxiv_2506_07656.IsWarpingPath.one_le_length`,
  `Papers.arxiv_2506_07656.IsWarpingPath.length_le`,
  `Papers.arxiv_2506_07656.warpingPathFinset`,
  `Papers.arxiv_2506_07656.mem_warpingPathFinset_iff`,
  `Papers.arxiv_2506_07656.diagWarpingPath`,
  `Papers.arxiv_2506_07656.isWarpingPath_diagWarpingPath`,
  `Papers.arxiv_2506_07656.cornerWarpingPath`,
  `Papers.arxiv_2506_07656.isWarpingPath_cornerWarpingPath`,
  `Papers.arxiv_2506_07656.warpingPathFinset_nonempty`.
- **Euclidean Dynamic Time Warping, Bellman DP, and separation witnesses**:
  `Papers.arxiv_2506_07656.warpingPathSqCost`,
  `Papers.arxiv_2506_07656.warpingPathL2Cost`,
  `Papers.arxiv_2506_07656.dtwError`,
  `Papers.arxiv_2506_07656.dtwError_nonneg`,
  `Papers.arxiv_2506_07656.dtwError_self`,
  `Papers.arxiv_2506_07656.dtwError_comm`,
  `Papers.arxiv_2506_07656.dtwError_le_l2Norm`,
  `Papers.arxiv_2506_07656.abs_sub_zero_le_dtwError`,
  `Papers.arxiv_2506_07656.abs_sub_last_le_dtwError`,
  `Papers.arxiv_2506_07656.continuous_dtwError`,
  `Papers.arxiv_2506_07656.dtwBellmanSq`,
  `Papers.arxiv_2506_07656.dtwBellmanSq_last_eq_inf_sqCost`,
  `Papers.arxiv_2506_07656.sqrt_dtwBellmanSq_last_eq_dtwError`,
  `Papers.arxiv_2506_07656.dtwError_delayedImbibition_eq_zero`,
  `Papers.arxiv_2506_07656.not_triangle_dtwError_fin3`,
  `Papers.arxiv_2506_07656.exists_dtwError_gt_add`.

## Source correspondence

- `BBDMP.tex` (`arXiv:2506.07656v1`), Section 5
  (`\label{sec:Calibration}`, lines 454--458): admissible warping path
  set $\mathcal{A}(\bm{p})$ and Euclidean Dynamic Time Warping path-minimum discrepancy.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_07656

/-! ### 1. Admissible Warping Paths and Finite Path Enumeration -/

/-- One-step admissibility relation on grid indices `Fin (N + 1) × Fin (M + 1)`: a step advances
the first index by `1`, the second index by `1`, or both indices simultaneously by `1`. -/
def IsWarpingStep {N M : ℕ} (p q : Fin (N + 1) × Fin (M + 1)) : Prop :=
  ((q.1 : ℕ) = (p.1 : ℕ) + 1 ∧ (q.2 : ℕ) = (p.2 : ℕ)) ∨
    ((q.1 : ℕ) = (p.1 : ℕ) ∧ (q.2 : ℕ) = (p.2 : ℕ) + 1) ∨
    ((q.1 : ℕ) = (p.1 : ℕ) + 1 ∧ (q.2 : ℕ) = (p.2 : ℕ) + 1)

theorem isWarpingStep_def {N M : ℕ} (p q : Fin (N + 1) × Fin (M + 1)) :
    IsWarpingStep p q ↔
      ((q.1 : ℕ) = (p.1 : ℕ) + 1 ∧ (q.2 : ℕ) = (p.2 : ℕ)) ∨
        ((q.1 : ℕ) = (p.1 : ℕ) ∧ (q.2 : ℕ) = (p.2 : ℕ) + 1) ∨
        ((q.1 : ℕ) = (p.1 : ℕ) + 1 ∧ (q.2 : ℕ) = (p.2 : ℕ) + 1) := Iff.rfl

/-- Every admissible warping step strictly increases `(p.1 : ℕ) + (p.2 : ℕ)`. -/
theorem IsWarpingStep.coord_sum_lt {N M : ℕ} {p q : Fin (N + 1) × Fin (M + 1)}
    (h : IsWarpingStep p q) : (p.1 : ℕ) + (p.2 : ℕ) < (q.1 : ℕ) + (q.2 : ℕ) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

@[simp, grind =]
theorem isWarpingStep_swap_iff {N M : ℕ} {p q : Fin (N + 1) × Fin (M + 1)} :
    IsWarpingStep p.swap q.swap ↔ IsWarpingStep p q := by
  simp only [IsWarpingStep, Prod.fst_swap, Prod.snd_swap]; tauto

/-- An admissible warping path between `Fin (N + 1)` and `Fin (M + 1)` starts at `(0, 0)`, ends at
`(Fin.last N, Fin.last M)`, and moves exclusively by `IsWarpingStep` transitions. -/
def IsWarpingPath (N M : ℕ) (path : List (Fin (N + 1) × Fin (M + 1))) : Prop :=
  path.head? = some ((0 : Fin (N + 1)), (0 : Fin (M + 1))) ∧
    path.getLast? = some (Fin.last N, Fin.last M) ∧ path.IsChain IsWarpingStep

theorem isWarpingPath_def (N M : ℕ) (path : List (Fin (N + 1) × Fin (M + 1))) :
    IsWarpingPath N M path ↔
      path.head? = some ((0 : Fin (N + 1)), (0 : Fin (M + 1))) ∧
        path.getLast? = some (Fin.last N, Fin.last M) ∧ path.IsChain IsWarpingStep := Iff.rfl

/-- Every admissible warping path is nonempty. -/
theorem IsWarpingPath.ne_nil {N M : ℕ} {path : List (Fin (N + 1) × Fin (M + 1))}
    (h : IsWarpingPath N M path) : path ≠ [] := by rintro rfl; simp [IsWarpingPath] at h

/-- Every admissible warping path has length at least `1`. -/
theorem IsWarpingPath.one_le_length {N M : ℕ} {path : List (Fin (N + 1) × Fin (M + 1))}
    (h : IsWarpingPath N M path) : 1 ≤ path.length := List.length_pos_iff.mpr h.ne_nil

private lemma coord_sum_add_length_le_of_isChain {N M : ℕ} :
    ∀ (rest : List (Fin (N + 1) × Fin (M + 1))) (a : Fin (N + 1) × Fin (M + 1)),
      (a :: rest).IsChain IsWarpingStep →
      (a.1 : ℕ) + (a.2 : ℕ) + rest.length ≤
        (((a :: rest).getLast (List.cons_ne_nil a rest)).1 : ℕ) +
          (((a :: rest).getLast (List.cons_ne_nil a rest)).2 : ℕ)
  | [], _, _ => by simp
  | c :: rest, _, hchain => by
    rw [List.isChain_cons_cons] at hchain
    have hstep := hchain.1.coord_sum_lt
    have ih := coord_sum_add_length_le_of_isChain rest c hchain.2
    simp only [List.length_cons, List.getLast_cons_cons] at ih ⊢; omega

/-- Every admissible warping path between `Fin (N + 1)` and `Fin (M + 1)` has length at most
`N + M + 1`. -/
theorem IsWarpingPath.length_le {N M : ℕ} {path : List (Fin (N + 1) × Fin (M + 1))}
    (h : IsWarpingPath N M path) : path.length ≤ N + M + 1 := by
  rcases path with _ | ⟨a, rest⟩
  · exact absurd rfl h.ne_nil
  · rcases h with ⟨hhead, hlast, hchain⟩
    simp only [List.head?_cons, Option.some.injEq] at hhead
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a rest), Option.some.injEq] at hlast
    have hbound := coord_sum_add_length_le_of_isChain rest a hchain
    rw [hlast] at hbound; subst hhead
    simp only [Fin.val_zero, Fin.val_last, zero_add] at hbound
    simp only [List.length_cons]; omega

@[simp, grind =]
theorem isWarpingPath_map_swap_iff {N M : ℕ} {path : List (Fin (N + 1) × Fin (M + 1))} :
    IsWarpingPath M N (path.map Prod.swap) ↔ IsWarpingPath N M path := by
  rcases path with _ | ⟨a, rest⟩
  · simp [IsWarpingPath]
  · have hne : (a :: rest).map Prod.swap ≠ [] := by simp
    rw [IsWarpingPath, IsWarpingPath, List.getLast?_eq_some_getLast hne,
      List.getLast?_eq_some_getLast (List.cons_ne_nil a rest), List.getLast_map, List.isChain_map,
      List.IsChain.iff fun _ _ ↦ isWarpingStep_swap_iff]
    simp only [List.map_cons, List.head?_cons, Option.some.injEq, Prod.ext_iff,
      Prod.fst_swap, Prod.snd_swap]; tauto

/-- The finite set of all admissible warping paths between `Fin (N + 1)` and `Fin (M + 1)`. -/
noncomputable def warpingPathFinset (N M : ℕ) : Finset (List (Fin (N + 1) × Fin (M + 1))) :=
  @Finset.filter _ (IsWarpingPath N M) (Classical.decPred _)
    ((Finset.range (N + M + 2)).biUnion fun k ↦ Finset.univ.image (List.ofFn (n := k)))

@[simp, grind =]
theorem mem_warpingPathFinset_iff {N M : ℕ} {path : List (Fin (N + 1) × Fin (M + 1))} :
    path ∈ warpingPathFinset N M ↔ IsWarpingPath N M path := by
  rw [warpingPathFinset, @Finset.mem_filter _ (IsWarpingPath N M) (Classical.decPred _)]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [Finset.mem_biUnion]
  refine ⟨path.length, Finset.mem_range.mpr (Nat.lt_succ_of_le h.length_le), ?_⟩
  exact Finset.mem_image.mpr ⟨path.get, Finset.mem_univ _, List.ofFn_get path⟩

attribute [irreducible] warpingPathFinset

/-- The synchronous diagonal warping path `[(0, 0), (1, 1), ..., (N, N)]` on `Fin (N + 1)`. -/
def diagWarpingPath (N : ℕ) : List (Fin (N + 1) × Fin (N + 1)) :=
  List.ofFn fun i : Fin (N + 1) ↦ (i, i)

@[simp, grind =]
theorem length_diagWarpingPath (N : ℕ) : (diagWarpingPath N).length = N + 1 := by
  simp [diagWarpingPath]

/-- The diagonal path `diagWarpingPath N` is an admissible warping path on `Fin (N + 1)`. -/
theorem isWarpingPath_diagWarpingPath (N : ℕ) : IsWarpingPath N N (diagWarpingPath N) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [diagWarpingPath, List.head?_eq_some_head (by simp)]; simp
  · rw [diagWarpingPath, List.getLast?_eq_some_getLast (by simp), Option.some.injEq,
      List.getLast_eq_getElem]
    simp only [List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]; rfl
  · rw [diagWarpingPath, List.isChain_iff_getElem]
    intro k hk; rw [List.length_ofFn] at hk
    simp only [List.getElem_ofFn, IsWarpingStep]; exact Or.inr (Or.inr ⟨trivial, trivial⟩)

/-- Canonical axis-aligned corner warping path of length `N + M + 1` traversing `(0, 0) → (N, 0)`
followed by `(N, 0) → (N, M)`. -/
def cornerWarpingPath (N M : ℕ) : List (Fin (N + 1) × Fin (M + 1)) :=
  List.ofFn fun k : Fin (N + M + 1) ↦
    if h : (k : ℕ) ≤ N then (⟨k, Nat.lt_succ_of_le h⟩, 0)
    else (Fin.last N, ⟨(k : ℕ) - N, by omega⟩)

@[simp, grind =]
theorem length_cornerWarpingPath (N M : ℕ) : (cornerWarpingPath N M).length = N + M + 1 := by
  simp [cornerWarpingPath]

/-- For every `N` and `M`, `cornerWarpingPath N M` is an admissible warping path. -/
theorem isWarpingPath_cornerWarpingPath (N M : ℕ) : IsWarpingPath N M (cornerWarpingPath N M) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cornerWarpingPath, List.head?_eq_some_head (by simp), Option.some.injEq,
      List.head_eq_getElem_zero]
    simp only [List.getElem_ofFn, Nat.zero_le, ↓reduceDIte]; rfl
  · rw [cornerWarpingPath, List.getLast?_eq_some_getLast (by simp), Option.some.injEq,
      List.getLast_eq_getElem]
    simp only [List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
    by_cases h : N + M ≤ N
    · simp only [h, ↓reduceDIte]
      have hM : M = 0 := by omega
      subst hM; exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
    · simp only [h, ↓reduceDIte]; exact Prod.ext rfl (Fin.ext (by simp))
  · rw [cornerWarpingPath, List.isChain_iff_getElem]
    intro k hk; rw [List.length_ofFn] at hk; simp only [List.getElem_ofFn, IsWarpingStep]
    by_cases hk1 : k + 1 ≤ N
    · have hk0 : k ≤ N := by omega
      simp only [hk0, hk1, ↓reduceDIte, Fin.val_zero]; exact Or.inl ⟨trivial, trivial⟩
    · by_cases hk0 : k ≤ N
      · have hkN : k = N := by omega
        subst hkN; simp only [le_refl, hk1, ↓reduceDIte, Fin.val_last, Fin.val_zero]
        exact Or.inr (Or.inl ⟨trivial, by omega⟩)
      · simp only [hk0, hk1, ↓reduceDIte, Fin.val_last]; exact Or.inr (Or.inl ⟨trivial, by omega⟩)

/-- The finite set of admissible warping paths is nonempty for every pair of lengths `(N, M)`. -/
theorem warpingPathFinset_nonempty (N M : ℕ) : (warpingPathFinset N M).Nonempty :=
  ⟨cornerWarpingPath N M, mem_warpingPathFinset_iff.mpr (isWarpingPath_cornerWarpingPath N M)⟩

/-! ### 2. Path Costs, Euclidean Dynamic Time Warping Distance, and Continuity -/

/-- Squared Euclidean discrepancy accumulated along a path of index pairs. -/
def warpingPathSqCost {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ)
    (path : List (Fin (N + 1) × Fin (M + 1))) : ℝ :=
  (path.map fun pq ↦ (x pq.1 - y pq.2) ^ 2).sum

theorem warpingPathSqCost_def {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ)
    (path : List (Fin (N + 1) × Fin (M + 1))) :
    warpingPathSqCost x y path = (path.map fun pq ↦ (x pq.1 - y pq.2) ^ 2).sum := by
  unfold warpingPathSqCost; rfl

@[simp, grind =]
theorem warpingPathSqCost_nil {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) :
    warpingPathSqCost x y [] = 0 := by simp [warpingPathSqCost_def]

@[simp, grind =]
theorem warpingPathSqCost_cons {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ)
    (pq : Fin (N + 1) × Fin (M + 1)) (rest : List (Fin (N + 1) × Fin (M + 1))) :
    warpingPathSqCost x y (pq :: rest) = (x pq.1 - y pq.2) ^ 2 + warpingPathSqCost x y rest := by
  simp [warpingPathSqCost_def]

@[simp, grind =]
theorem warpingPathSqCost_append {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ)
    (l₁ l₂ : List (Fin (N + 1) × Fin (M + 1))) :
    warpingPathSqCost x y (l₁ ++ l₂) = warpingPathSqCost x y l₁ + warpingPathSqCost x y l₂ := by
  simp [warpingPathSqCost]

/-- The squared Euclidean path cost is nonnegative for every path. -/
theorem warpingPathSqCost_nonneg {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ)
    (path : List (Fin (N + 1) × Fin (M + 1))) : 0 ≤ warpingPathSqCost x y path :=
  List.sum_nonneg fun _ hr ↦ by rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; exact sq_nonneg _

@[simp, grind =]
theorem warpingPathSqCost_map_swap {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ)
    (path : List (Fin (N + 1) × Fin (M + 1))) :
    warpingPathSqCost y x (path.map Prod.swap) = warpingPathSqCost x y path := by
  rw [warpingPathSqCost, warpingPathSqCost, List.map_map]; congr 1
  refine List.map_congr_left fun pq _ ↦ ?_
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]; ring

@[simp, grind =]
theorem warpingPathSqCost_diagWarpingPath {N : ℕ} (x y : Fin (N + 1) → ℝ) :
    warpingPathSqCost x y (diagWarpingPath N) = ∑ i : Fin (N + 1), (x i - y i) ^ 2 := by
  rw [warpingPathSqCost, diagWarpingPath, List.map_ofFn]; exact Fin.sum_ofFn _

/-- Euclidean `ℓ²` path cost along a sequence of index pairs. -/
noncomputable def warpingPathL2Cost {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ)
    (path : List (Fin (N + 1) × Fin (M + 1))) : ℝ := Real.sqrt (warpingPathSqCost x y path)

theorem warpingPathL2Cost_def {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ)
    (path : List (Fin (N + 1) × Fin (M + 1))) :
    warpingPathL2Cost x y path = Real.sqrt (warpingPathSqCost x y path) := by
  unfold warpingPathL2Cost; rfl

/-- The `ℓ²` warping path cost is always nonnegative. -/
theorem warpingPathL2Cost_nonneg {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ)
    (path : List (Fin (N + 1) × Fin (M + 1))) : 0 ≤ warpingPathL2Cost x y path :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem warpingPathL2Cost_map_swap {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ)
    (path : List (Fin (N + 1) × Fin (M + 1))) :
    warpingPathL2Cost y x (path.map Prod.swap) = warpingPathL2Cost x y path := by
  simp [warpingPathL2Cost]

/-- Every matched pair along a path lower-bounds the Euclidean path cost. -/
theorem abs_sub_le_warpingPathL2Cost_of_mem {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ)
    {path : List (Fin (N + 1) × Fin (M + 1))} {pq : Fin (N + 1) × Fin (M + 1)} (hmem : pq ∈ path) :
    |x pq.1 - y pq.2| ≤ warpingPathL2Cost x y path := by
  rw [← Real.sqrt_sq_eq_abs, warpingPathL2Cost]; refine Real.sqrt_le_sqrt ?_
  induction path with
  | nil => cases hmem
  | cons a rest ih =>
    rw [warpingPathSqCost_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact le_add_of_nonneg_right (warpingPathSqCost_nonneg x y rest)
    · exact le_add_of_nonneg_of_le (sq_nonneg _) (ih hrest)

/-- Euclidean Dynamic Time Warping distance minimizing `warpingPathL2Cost x y` over all admissible
warping paths in `warpingPathFinset N M`. -/
noncomputable def dtwError {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) : ℝ :=
  (warpingPathFinset N M).inf' (warpingPathFinset_nonempty N M) (warpingPathL2Cost x y)

theorem dtwError_def {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) :
    dtwError x y =
      (warpingPathFinset N M).inf' (warpingPathFinset_nonempty N M) (warpingPathL2Cost x y) := by
  unfold dtwError; rfl

/-- `dtwError x y` is bounded above by the `ℓ²` cost of any admissible warping path. -/
theorem dtwError_le_warpingPathL2Cost {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ)
    {path : List (Fin (N + 1) × Fin (M + 1))} (hpath : IsWarpingPath N M path) :
    dtwError x y ≤ warpingPathL2Cost x y path :=
  Finset.inf'_le _ (mem_warpingPathFinset_iff.mpr hpath)

/-- There exists an admissible warping path attaining `dtwError x y`. -/
theorem exists_isWarpingPath_dtwError_eq {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) :
    ∃ path, IsWarpingPath N M path ∧ warpingPathL2Cost x y path = dtwError x y := by
  obtain ⟨path, hmem, heq⟩ :=
    Finset.exists_mem_eq_inf' (warpingPathFinset_nonempty N M) (warpingPathL2Cost x y)
  exact ⟨path, mem_warpingPathFinset_iff.mp hmem, heq.symm⟩

/-- The Dynamic Time Warping error is nonnegative. -/
theorem dtwError_nonneg {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) :
    0 ≤ dtwError x y := Finset.le_inf' _ _ fun path _ ↦ warpingPathL2Cost_nonneg x y path

/-- Dynamic Time Warping error is bounded above by the synchronous pointwise `ℓ²` distance. -/
theorem dtwError_le_l2Norm {N : ℕ} (x y : Fin (N + 1) → ℝ) :
    dtwError x y ≤ Real.sqrt (∑ i : Fin (N + 1), (x i - y i) ^ 2) := by
  simpa [warpingPathL2Cost] using
    dtwError_le_warpingPathL2Cost x y (isWarpingPath_diagWarpingPath N)

@[simp, grind =]
theorem dtwError_self {N : ℕ} (x : Fin (N + 1) → ℝ) : dtwError x x = 0 :=
  le_antisymm (by simpa using dtwError_le_l2Norm x x) (dtwError_nonneg x x)

private lemma dtwError_le_comm {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) :
    dtwError x y ≤ dtwError y x := by
  refine Finset.le_inf' _ _ fun path hmem ↦ ?_
  simpa using dtwError_le_warpingPathL2Cost x y
    (isWarpingPath_map_swap_iff.mpr (mem_warpingPathFinset_iff.mp hmem))

/-- Dynamic Time Warping error is symmetric in its two input sequences. -/
theorem dtwError_comm {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) :
    dtwError x y = dtwError y x := le_antisymm (dtwError_le_comm x y) (dtwError_le_comm y x)

/-- Initial-endpoint discrepancy lower-bounds the Dynamic Time Warping error. -/
theorem abs_sub_zero_le_dtwError {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) :
    |x 0 - y 0| ≤ dtwError x y :=
  Finset.le_inf' _ _ fun _ hmem ↦ abs_sub_le_warpingPathL2Cost_of_mem x y
    (List.mem_of_head? (mem_warpingPathFinset_iff.mp hmem).1)

/-- Final-endpoint discrepancy lower-bounds the Dynamic Time Warping error. -/
theorem abs_sub_last_le_dtwError {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) :
    |x (Fin.last N) - y (Fin.last M)| ≤ dtwError x y :=
  Finset.le_inf' _ _ fun _ hmem ↦ abs_sub_le_warpingPathL2Cost_of_mem x y
    (List.mem_of_getLast? (mem_warpingPathFinset_iff.mp hmem).2.1)

private lemma continuous_finset_inf'_pointwise {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs fun i ↦ f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t _ hne ih =>
    simp only [Finset.inf'_cons hne]
    exact (hf a (Finset.mem_cons_self a t)).min
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuous_warpingPathSqCost {N M : ℕ} (path : List (Fin (N + 1) × Fin (M + 1))) :
    Continuous (fun p : (Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ) ↦
      warpingPathSqCost p.1 p.2 path) := by
  induction path with
  | nil => exact continuous_const
  | cons _ _ ih => simp only [warpingPathSqCost_cons]; exact Continuous.add (by fun_prop) ih

/-- Joint continuity of `dtwError` on `(Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)`. -/
theorem continuous_dtwError {N M : ℕ} :
    Continuous (fun p : (Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ) ↦ dtwError p.1 p.2) :=
  continuous_finset_inf'_pointwise (warpingPathFinset_nonempty N M) fun path _ ↦
    Real.continuous_sqrt.comp (continuous_warpingPathSqCost path)

/-! ### 3. Dynamic Programming Bellman Characterization and Separation Witnesses -/

/-- Dynamic programming Bellman table for the cumulative squared warping cost from `(0, 0)` to
`(i, j)`, computed row-by-row via structural induction on `Fin`. -/
def dtwBellmanSq {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) :
    Fin (N + 1) → Fin (M + 1) → ℝ :=
  Fin.induction
    (Fin.induction ((x 0 - y 0) ^ 2) fun j prev ↦ (x 0 - y j.succ) ^ 2 + prev)
    fun i prevRow ↦
      Fin.induction ((x i.succ - y 0) ^ 2 + prevRow 0) fun j curLeft ↦
        (x i.succ - y j.succ) ^ 2 + min (prevRow j.castSucc) (min curLeft (prevRow j.succ))

@[simp, grind =]
theorem dtwBellmanSq_zero_zero {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) :
    dtwBellmanSq x y 0 0 = (x 0 - y 0) ^ 2 := by simp only [dtwBellmanSq, Fin.induction_zero]

@[simp, grind =]
theorem dtwBellmanSq_succ_zero {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) (i : Fin N) :
    dtwBellmanSq x y i.succ 0 = (x i.succ - y 0) ^ 2 + dtwBellmanSq x y i.castSucc 0 := by
  simp only [dtwBellmanSq, Fin.induction_succ, Fin.induction_zero]

@[simp, grind =]
theorem dtwBellmanSq_zero_succ {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) (j : Fin M) :
    dtwBellmanSq x y 0 j.succ = (x 0 - y j.succ) ^ 2 + dtwBellmanSq x y 0 j.castSucc := by
  simp only [dtwBellmanSq, Fin.induction_zero, Fin.induction_succ]

@[simp, grind =]
theorem dtwBellmanSq_succ_succ {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ)
    (i : Fin N) (j : Fin M) :
    dtwBellmanSq x y i.succ j.succ =
      (x i.succ - y j.succ) ^ 2 +
        min (dtwBellmanSq x y i.castSucc j.castSucc)
          (min (dtwBellmanSq x y i.succ j.castSucc) (dtwBellmanSq x y i.castSucc j.succ)) := by
  simp only [dtwBellmanSq, Fin.induction_succ]

private def IsWarpingPathTo {N M : ℕ} (i : Fin (N + 1)) (j : Fin (M + 1))
    (path : List (Fin (N + 1) × Fin (M + 1))) : Prop :=
  path.head? = some ((0 : Fin (N + 1)), (0 : Fin (M + 1))) ∧
    path.getLast? = some (i, j) ∧ path.IsChain IsWarpingStep

private lemma dtwBellmanSq_le_step {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ)
    {p q : Fin (N + 1) × Fin (M + 1)} (hstep : IsWarpingStep p q) :
    dtwBellmanSq x y q.1 q.2 ≤ dtwBellmanSq x y p.1 p.2 + (x q.1 - y q.2) ^ 2 := by
  rcases p with ⟨⟨pi, hpi⟩, ⟨pj, hpj⟩⟩; rcases q with ⟨⟨qi, hqi⟩, ⟨qj, hqj⟩⟩
  rcases hstep with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · dsimp only at hi hj; obtain ⟨rfl, rfl⟩ : qi = pi + 1 ∧ qj = pj := ⟨hi, hj⟩
    let i0 : Fin N := ⟨pi, by omega⟩
    cases qj with
    | zero =>
      change dtwBellmanSq x y i0.succ 0 ≤ dtwBellmanSq x y i0.castSucc 0 + (x i0.succ - y 0) ^ 2
      rw [dtwBellmanSq_succ_zero, add_comm]
    | succ pj' =>
      let j0 : Fin M := ⟨pj', by omega⟩
      change dtwBellmanSq x y i0.succ j0.succ ≤
        dtwBellmanSq x y i0.castSucc j0.succ + (x i0.succ - y j0.succ) ^ 2
      rw [dtwBellmanSq_succ_succ, add_comm]; gcongr
      exact le_trans (min_le_right _ _) (min_le_right _ _)
  · dsimp only at hi hj; obtain ⟨rfl, rfl⟩ : qi = pi ∧ qj = pj + 1 := ⟨hi, hj⟩
    let j0 : Fin M := ⟨pj, by omega⟩
    cases qi with
    | zero =>
      change dtwBellmanSq x y 0 j0.succ ≤ dtwBellmanSq x y 0 j0.castSucc + (x 0 - y j0.succ) ^ 2
      rw [dtwBellmanSq_zero_succ, add_comm]
    | succ pi' =>
      let i0 : Fin N := ⟨pi', by omega⟩
      change dtwBellmanSq x y i0.succ j0.succ ≤
        dtwBellmanSq x y i0.succ j0.castSucc + (x i0.succ - y j0.succ) ^ 2
      rw [dtwBellmanSq_succ_succ, add_comm]; gcongr
      exact le_trans (min_le_right _ _) (min_le_left _ _)
  · dsimp only at hi hj; obtain ⟨rfl, rfl⟩ : qi = pi + 1 ∧ qj = pj + 1 := ⟨hi, hj⟩
    let i0 : Fin N := ⟨pi, by omega⟩
    let j0 : Fin M := ⟨pj, by omega⟩
    change dtwBellmanSq x y i0.succ j0.succ ≤
      dtwBellmanSq x y i0.castSucc j0.castSucc + (x i0.succ - y j0.succ) ^ 2
    rw [dtwBellmanSq_succ_succ, add_comm]; gcongr; exact min_le_left _ _

private lemma dtwBellmanSq_le_of_isWarpingPathTo {N M : ℕ}
    (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) :
    ∀ (path : List (Fin (N + 1) × Fin (M + 1))) (i : Fin (N + 1)) (j : Fin (M + 1)),
      IsWarpingPathTo i j path → dtwBellmanSq x y i j ≤ warpingPathSqCost x y path := by
  intro path
  induction path using List.reverseRecOn with
  | nil => intro _ _ h; simp [IsWarpingPathTo] at h
  | append_singleton pre _ ih =>
    intro i j ⟨hhead, hlast, hchain⟩
    simp only [List.getLast?_concat, Option.some.injEq] at hlast; subst hlast
    induction pre using List.reverseRecOn with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead
      rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩; simp
    | append_singleton init p _ =>
      have hhead_pre : (init ++ [p]).head? = some (0, 0) := by
        simpa [List.append_assoc] using hhead
      have hchain_split : (init ++ [p]).IsChain IsWarpingStep ∧ IsWarpingStep p (i, j) := by
        simp only [List.append_assoc, List.singleton_append] at hchain
        rw [List.isChain_split] at hchain; exact ⟨hchain.1, List.isChain_pair.mp hchain.2⟩
      have hprev := ih p.1 p.2 ⟨hhead_pre, by simp, hchain_split.1⟩
      have hstep := dtwBellmanSq_le_step x y hchain_split.2
      rw [warpingPathSqCost_append]
      simp only [warpingPathSqCost_cons, warpingPathSqCost_nil, add_zero]; linarith

private lemma isWarpingPathTo_snoc {N M : ℕ} {p1 q1 : Fin (N + 1)} {p2 q2 : Fin (M + 1)}
    {pre : List (Fin (N + 1) × Fin (M + 1))} (hpre : IsWarpingPathTo p1 p2 pre)
    (hstep : IsWarpingStep (p1, p2) (q1, q2)) : IsWarpingPathTo q1 q2 (pre ++ [(q1, q2)]) := by
  rcases hpre with ⟨hhead, hlast, hchain⟩
  induction pre using List.reverseRecOn with
  | nil => simp at hhead
  | append_singleton init r _ =>
    simp only [List.getLast?_concat, Option.some.injEq] at hlast; subst hlast
    refine ⟨by simpa [List.append_assoc] using hhead, by simp, ?_⟩
    simp only [List.append_assoc, List.singleton_append]
    rw [List.isChain_split]; exact ⟨hchain, List.isChain_pair.mpr hstep⟩

private lemma exists_isWarpingPathTo_dtwBellmanSq {N M : ℕ}
    (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) :
    ∀ (s : ℕ) (i : Fin (N + 1)) (j : Fin (M + 1)), (i : ℕ) + (j : ℕ) = s →
      ∃ path, IsWarpingPathTo i j path ∧ warpingPathSqCost x y path = dtwBellmanSq x y i j := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hs; dsimp only at hs
    match iv, jv with
    | 0, 0 =>
      refine ⟨[(0, 0)], ⟨rfl, rfl, .singleton _⟩, ?_⟩
      change warpingPathSqCost x y [(0, 0)] = dtwBellmanSq x y 0 0; simp
    | iv' + 1, 0 =>
      let i0 : Fin N := ⟨iv', by omega⟩
      change ∃ path, IsWarpingPathTo i0.succ 0 path ∧
        warpingPathSqCost x y path = dtwBellmanSq x y i0.succ 0
      obtain ⟨pre, hpre, hcost⟩ := ih (iv' + 0) (by omega) i0.castSucc 0 rfl
      refine ⟨pre ++ [(i0.succ, 0)], isWarpingPathTo_snoc hpre (Or.inl ⟨rfl, rfl⟩), ?_⟩
      rw [warpingPathSqCost_append, dtwBellmanSq_succ_zero, ← hcost]; simp [add_comm]
    | 0, jv' + 1 =>
      let j0 : Fin M := ⟨jv', by omega⟩
      change ∃ path, IsWarpingPathTo 0 j0.succ path ∧
        warpingPathSqCost x y path = dtwBellmanSq x y 0 j0.succ
      obtain ⟨pre, hpre, hcost⟩ := ih (0 + jv') (by omega) 0 j0.castSucc rfl
      refine ⟨pre ++ [(0, j0.succ)], isWarpingPathTo_snoc hpre (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
      rw [warpingPathSqCost_append, dtwBellmanSq_zero_succ, ← hcost]; simp [add_comm]
    | iv' + 1, jv' + 1 =>
      let i0 : Fin N := ⟨iv', by omega⟩
      let j0 : Fin M := ⟨jv', by omega⟩
      change ∃ path, IsWarpingPathTo i0.succ j0.succ path ∧
        warpingPathSqCost x y path = dtwBellmanSq x y i0.succ j0.succ
      rw [dtwBellmanSq_succ_succ]
      rcases min_choice (dtwBellmanSq x y i0.castSucc j0.castSucc)
          (min (dtwBellmanSq x y i0.succ j0.castSucc)
            (dtwBellmanSq x y i0.castSucc j0.succ)) with hmin | hmin
      · obtain ⟨pre, hpre, hcost⟩ := ih (iv' + jv') (by omega) i0.castSucc j0.castSucc rfl
        refine ⟨pre ++ [(i0.succ, j0.succ)],
          isWarpingPathTo_snoc hpre (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
        rw [warpingPathSqCost_append, hmin, ← hcost]; simp [add_comm]
      · rcases min_choice (dtwBellmanSq x y i0.succ j0.castSucc)
            (dtwBellmanSq x y i0.castSucc j0.succ) with hmin2 | hmin2
        · obtain ⟨pre, hpre, hcost⟩ := ih ((iv' + 1) + jv') (by omega) i0.succ j0.castSucc rfl
          refine ⟨pre ++ [(i0.succ, j0.succ)],
            isWarpingPathTo_snoc hpre (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
          rw [warpingPathSqCost_append, hmin, hmin2, ← hcost]; simp [add_comm]
        · obtain ⟨pre, hpre, hcost⟩ := ih (iv' + (jv' + 1)) (by omega) i0.castSucc j0.succ rfl
          refine ⟨pre ++ [(i0.succ, j0.succ)], isWarpingPathTo_snoc hpre (Or.inl ⟨rfl, rfl⟩), ?_⟩
          rw [warpingPathSqCost_append, hmin, hmin2, ← hcost]; simp [add_comm]

/-- The Bellman dynamic programming value at `(Fin.last N, Fin.last M)` equals the minimum squared
warping cost over `warpingPathFinset N M`. -/
theorem dtwBellmanSq_last_eq_inf_sqCost {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) :
    dtwBellmanSq x y (Fin.last N) (Fin.last M) =
      (warpingPathFinset N M).inf' (warpingPathFinset_nonempty N M) (warpingPathSqCost x y) := by
  refine le_antisymm (Finset.le_inf' _ _ fun path hmem ↦
    dtwBellmanSq_le_of_isWarpingPathTo x y path _ _ (mem_warpingPathFinset_iff.mp hmem)) ?_
  obtain ⟨path, hpath, hcost⟩ :=
    exists_isWarpingPathTo_dtwBellmanSq x y (N + M) (Fin.last N) (Fin.last M) (by simp)
  exact hcost ▸ Finset.inf'_le _ (mem_warpingPathFinset_iff.mpr hpath)

/-- Taking the square root of `dtwBellmanSq x y (Fin.last N) (Fin.last M)` recovers `dtwError x y`.
-/
theorem sqrt_dtwBellmanSq_last_eq_dtwError {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin (M + 1) → ℝ) :
    Real.sqrt (dtwBellmanSq x y (Fin.last N) (Fin.last M)) = dtwError x y := by
  refine le_antisymm (Finset.le_inf' _ _ fun path hmem ↦ Real.sqrt_le_sqrt
    (dtwBellmanSq_le_of_isWarpingPathTo x y path _ _ (mem_warpingPathFinset_iff.mp hmem))) ?_
  obtain ⟨path, hpath, hcost⟩ :=
    exists_isWarpingPathTo_dtwBellmanSq x y (N + M) (Fin.last N) (Fin.last M) (by simp)
  exact hcost ▸ dtwError_le_warpingPathL2Cost x y hpath

private lemma dtwBellmanSq_fin3_of_rows (x y : Fin 3 → ℝ)
    (d00 d01 d02 d10 d11 d12 d20 d21 d22 : ℝ)
    (h : (x 0 - y 0) ^ 2 = d00 ∧ (x 0 - y 1) ^ 2 + d00 = d01 ∧ (x 0 - y 2) ^ 2 + d01 = d02 ∧
      (x 1 - y 0) ^ 2 + d00 = d10 ∧ (x 1 - y 1) ^ 2 + min d00 (min d10 d01) = d11 ∧
      (x 1 - y 2) ^ 2 + min d01 (min d11 d02) = d12 ∧ (x 2 - y 0) ^ 2 + d10 = d20 ∧
      (x 2 - y 1) ^ 2 + min d10 (min d20 d11) = d21 ∧
      (x 2 - y 2) ^ 2 + min d11 (min d21 d12) = d22) :
    dtwBellmanSq x y (Fin.last 2) (Fin.last 2) = d22 := by
  rcases h with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  have hc0 : (Fin.castSucc (0 : Fin 2) : Fin 3) = 0 := rfl
  have hs0 : (Fin.succ (0 : Fin 2) : Fin 3) = 1 := rfl
  have hc1 : (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 := rfl
  have hs1 : (Fin.succ (1 : Fin 2) : Fin 3) = 2 := rfl
  have e00 : dtwBellmanSq x y 0 0 = d00 := by rw [dtwBellmanSq_zero_zero, h00]
  have e01 : dtwBellmanSq x y 0 1 = d01 := by
    rw [← hs0, dtwBellmanSq_zero_succ, hc0, hs0, e00, h01]
  have e02 : dtwBellmanSq x y 0 2 = d02 := by
    rw [← hs1, dtwBellmanSq_zero_succ, hc1, hs1, e01, h02]
  have e10 : dtwBellmanSq x y 1 0 = d10 := by
    rw [← hs0, dtwBellmanSq_succ_zero, hc0, hs0, e00, h10]
  have e11 : dtwBellmanSq x y 1 1 = d11 := by
    rw [← hs0, dtwBellmanSq_succ_succ, hc0, hs0, e00, e10, e01, h11]
  have e12 : dtwBellmanSq x y 1 2 = d12 := by
    change dtwBellmanSq x y (Fin.succ 0) (Fin.succ 1) = d12
    rw [dtwBellmanSq_succ_succ, hc0, hc1, hs0, hs1, e01, e11, e02, h12]
  have e20 : dtwBellmanSq x y 2 0 = d20 := by
    rw [← hs1, dtwBellmanSq_succ_zero, hc1, hs1, e10, h20]
  have e21 : dtwBellmanSq x y 2 1 = d21 := by
    change dtwBellmanSq x y (Fin.succ 1) (Fin.succ 0) = d21
    rw [dtwBellmanSq_succ_succ, hc1, hs1, hc0, hs0, e10, e20, e11, h21]
  change dtwBellmanSq x y (Fin.succ 1) (Fin.succ 1) = d22
  rw [dtwBellmanSq_succ_succ, hc1, hs1, e11, e21, e12, h22]

/-- Early-onset unit imbibition step profile `![0, 1, 1]` on `Fin 3`. -/
def delayedImbibitionEarly : Fin 3 → ℝ := ![0, 1, 1]

/-- Delayed-onset unit imbibition step profile `![0, 0, 1]` on `Fin 3`. -/
def delayedImbibitionLate : Fin 3 → ℝ := ![0, 0, 1]

/-- Zero-uptake reference profile `![0, 0, 0]` on `Fin 3`. -/
def zeroImbibition : Fin 3 → ℝ := ![0, 0, 0]

/-- Temporal-shift invariance witness: `delayedImbibitionEarly` and `delayedImbibitionLate` have
zero Dynamic Time Warping distance while their pointwise squared Euclidean distance is `1`. -/
theorem dtwError_delayedImbibition_eq_zero :
    dtwError delayedImbibitionEarly delayedImbibitionLate = 0 ∧
      ∑ i : Fin 3, (delayedImbibitionEarly i - delayedImbibitionLate i) ^ 2 = 1 := by
  refine ⟨?_, by norm_num [Fin.sum_univ_three, delayedImbibitionEarly, delayedImbibitionLate]⟩
  rw [← sqrt_dtwBellmanSq_last_eq_dtwError]
  have hb := dtwBellmanSq_fin3_of_rows delayedImbibitionEarly delayedImbibitionLate
    0 0 1 1 1 0 2 2 0 (by norm_num [delayedImbibitionEarly, delayedImbibitionLate])
  rw [hb, Real.sqrt_zero]

/-- Concrete witness on `Fin 3` showing that `dtwError` violates the metric triangle inequality:
`dtwError zeroImbibition delayedImbibitionLate = 1` and
`dtwError delayedImbibitionLate delayedImbibitionEarly = 0`, whereas
`dtwError zeroImbibition delayedImbibitionEarly = √2 > 1`. -/
theorem not_triangle_dtwError_fin3 :
    dtwError zeroImbibition delayedImbibitionLate +
      dtwError delayedImbibitionLate delayedImbibitionEarly <
        dtwError zeroImbibition delayedImbibitionEarly := by
  have h01 : dtwError zeroImbibition delayedImbibitionLate = 1 := by
    rw [← sqrt_dtwBellmanSq_last_eq_dtwError]
    have hb := dtwBellmanSq_fin3_of_rows zeroImbibition delayedImbibitionLate
      0 0 1 0 0 1 0 0 1 (by norm_num [zeroImbibition, delayedImbibitionLate])
    rw [hb, Real.sqrt_one]
  have h12 : dtwError delayedImbibitionLate delayedImbibitionEarly = 0 :=
    dtwError_comm _ _ ▸ dtwError_delayedImbibition_eq_zero.1
  have h02 : dtwError zeroImbibition delayedImbibitionEarly = Real.sqrt 2 := by
    rw [← sqrt_dtwBellmanSq_last_eq_dtwError]
    have hb := dtwBellmanSq_fin3_of_rows zeroImbibition delayedImbibitionEarly
      0 1 2 0 1 2 0 1 2 (by norm_num [zeroImbibition, delayedImbibitionEarly])
    rw [hb]
  rw [h01, h12, h02, add_zero]; exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Existential witness that Dynamic Time Warping fails the triangle inequality on `Fin 3 → ℝ`. -/
theorem exists_dtwError_gt_add :
    ∃ x y z : Fin 3 → ℝ, dtwError x y + dtwError y z < dtwError x z :=
  ⟨zeroImbibition, delayedImbibitionLate, delayedImbibitionEarly, not_triangle_dtwError_fin3⟩

end Papers.arxiv_2506_07656
