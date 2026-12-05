module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vade Shah, Yohan John, Ethan Freifeld,
Lily Y. Chen, and Jason R. Marden, "Cooling Under Convexity: An Inventory Control Perspective
on Industrial Refrigeration", arXiv:2510.03448 (v1), https://arxiv.org/abs/2510.03448.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2510_03448.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Deterministic Optimal Load Shifting (Algorithm 1 & Theorem 1)

Implementation of the greedy `LoadShift` algorithm (Algorithm 1) and structural, monotonicity,
and feasibility properties for Theorem 1 in deterministic inventory control with convex ordering
costs (`arXiv:2510.03448v1`, Section IV). The supporting-slope optimality and uniqueness proof of
Theorem 1 lives in `Papers.arxiv_2510_03448.DeterministicOptimality`.

## Main declarations

- `Papers.arxiv_2510_03448.shiftDemand`: adjusts `w_0` to `w_0 + Δ` (line 2 of Algorithm 1).
- `Papers.arxiv_2510_03448.rangeSum`, `Papers.arxiv_2510_03448.blockAvg`,
  `Papers.arxiv_2510_03448.bestEnd`: batch sums, averages `(∑_{i=k}^{m-1} w_i - x) / (m - k)`,
  and largest maximizing batch endpoint `j ∈ {k + 1, ..., N}` (lines 4–5 of Algorithm 1).
- `Papers.arxiv_2510_03448.loadShift`: Algorithm 1 (`LoadShift(w, Δ, x)`), recursively computing
  flat batches on `[k, bestEnd)` and advancing `k ← bestEnd`.
- `Papers.arxiv_2510_03448.loadShift_feasible`: `loadShift w 0 0` is feasible for `w` whenever
  `w ≥ 0`.
- `Papers.arxiv_2510_03448.loadShift_sum_eq`: `∑ k, loadShift w 0 0 k = ∑ k, w k`.
- `Papers.arxiv_2510_03448.loadShift_delta_sum_eq`: `∑ k, loadShift μ Δ 0 k = Δ + ∑ k, μ k`.
- `Papers.arxiv_2510_03448.loadShift_delta_prefix_ge`: for all `k`,
  `Δ + ∑ j ≤ k, μ j ≤ ∑ j ≤ k, loadShift μ Δ 0 j`.
- `Papers.arxiv_2510_03448.loadShift_antitone`: `loadShift w 0 0` is non-increasing
  (`u*_{k+1} ≤ u*_k`).

## Source correspondence

- `acc_draft.tex`:
  - Section IV-B, Algorithm 1: `loadShift` (using the valid index
    range `j ∈ {1, ..., N - k}` rather than the typographical `N - k + 1` in line 4).
  - Section IV-B, Theorem 1: `loadShift_feasible` and
    `loadShift_antitone` (optimality and uniqueness proved in
    `Papers.arxiv_2510_03448.DeterministicOptimality`).

## Implementation notes

Algorithm 1 in `arXiv:2510.03448v1` prints `j ∈ {1, ..., N - k + 1}` on line 4 (`acc_draft.tex`,
line 372), whereas the valid `0`-indexed endpoints are `j ∈ {1, ..., N - k}` (`m ∈ {k + 1, ..., N}`
in `validEnds`), and prints line 7 (`acc_draft.tex`, line 375) without `- x`; for `x = 0` (used in
Theorems 1–3) both agree, while deducting `x` in `blockAvg` matches line 4 when `x > 0` in `RHH`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03448

open Finset Set

/-! ### 1. Greedy Load Shifting (`LoadShift`) -/

/-- Adjusts the first demand entry `w_0` to `w_0 + Δ`. -/
def shiftDemand {N : ℕ} (w : Fin N → ℝ) (Δ : ℝ) : Fin N → ℝ :=
  fun i ↦ if i.val = 0 then w i + Δ else w i

/-- Definitional unfolding of `shiftDemand`. -/
theorem shiftDemand_def {N : ℕ} (w : Fin N → ℝ) (Δ : ℝ) (i : Fin N) :
    shiftDemand w Δ i = if i.val = 0 then w i + Δ else w i := by
  rw [shiftDemand]

@[simp, grind =]
theorem shiftDemand_zero_delta {N : ℕ} (w : Fin N → ℝ) : shiftDemand w 0 = w := by
  ext i; simp [shiftDemand]

/-- At index `0`, `shiftDemand w Δ` equals `w 0 + Δ`. -/
theorem shiftDemand_apply_zero {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (Δ : ℝ) :
    shiftDemand w Δ ⟨0, hN⟩ = w ⟨0, hN⟩ + Δ := by
  simp [shiftDemand]

/-- At positive indices `i ≠ 0`, `shiftDemand w Δ` agrees with `w`. -/
theorem shiftDemand_apply_of_ne_zero {N : ℕ} (w : Fin N → ℝ) (Δ : ℝ) {i : Fin N}
    (hi : i.val ≠ 0) : shiftDemand w Δ i = w i := by
  simp [shiftDemand, hi]

/-- The total sum of `shiftDemand w Δ` equals `Δ + ∑ i, w i` when `0 < N`. -/
theorem sum_shiftDemand {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (Δ : ℝ) :
    (∑ i : Fin N, shiftDemand w Δ i) = Δ + ∑ i : Fin N, w i := by
  have h1 : shiftDemand w Δ = fun i ↦ w i + if i = ⟨0, hN⟩ then Δ else 0 := by
    ext i
    by_cases h : i = ⟨0, hN⟩
    · subst h; simp [shiftDemand]
    · have hv : i.val ≠ 0 := fun hv ↦ h (Fin.ext hv)
      simp [shiftDemand, h, hv]
  rw [h1, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Sum of `w` over indices `i : Fin N` with `a ≤ i.val < b`. -/
def rangeSum {N : ℕ} (w : Fin N → ℝ) (a b : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ a ≤ i.val ∧ i.val < b), w i

/-- Definitional unfolding of `rangeSum`. -/
theorem rangeSum_def {N : ℕ} (w : Fin N → ℝ) (a b : ℕ) :
    rangeSum w a b = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ a ≤ i.val ∧ i.val < b), w i := by
  rw [rangeSum]

/-- `rangeSum` over an empty range `[a, a)` vanishes. -/
theorem rangeSum_self {N : ℕ} (w : Fin N → ℝ) (a : ℕ) : rangeSum w a a = 0 := by
  have hempty : Finset.univ.filter (fun i : Fin N ↦ a ≤ i.val ∧ i.val < a) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [rangeSum_def, hempty, Finset.sum_empty]

/-- Additivity of `rangeSum` across an intermediate split point `a ≤ b ≤ c`. -/
theorem rangeSum_add_rangeSum {N : ℕ} (w : Fin N → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    rangeSum w a b + rangeSum w b c = rangeSum w a c := by
  rw [rangeSum_def, rangeSum_def, rangeSum_def, ← Finset.sum_union]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega

/-- `rangeSum w 0 N` is the full sum over `Fin N`. -/
theorem rangeSum_zero_full {N : ℕ} (w : Fin N → ℝ) :
    rangeSum w 0 N = ∑ i : Fin N, w i := by
  rw [rangeSum_def]
  congr 1
  ext i
  simp

/-- `rangeSum w 0 (k.val + 1)` equals the prefix sum over `Finset.Iic k`. -/
theorem rangeSum_zero_succ {N : ℕ} (w : Fin N → ℝ) (k : Fin N) :
    rangeSum w 0 (k.val + 1) = ∑ j ∈ Finset.Iic k, w j := by
  rw [rangeSum_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, Finset.mem_Iic,
    Nat.lt_succ_iff]
  rfl

/-- `rangeSum` of a constant function over `[a, b)` with `b ≤ N`. -/
theorem rangeSum_const {N : ℕ} (c : ℝ) {a b : ℕ} (hb : b ≤ N) :
    rangeSum (fun _ : Fin N ↦ c) a b = ((b - a : ℕ) : ℝ) * c := by
  rw [rangeSum_def, Finset.sum_const, nsmul_eq_mul]
  congr 1
  norm_cast
  have hbij : Finset.univ.filter (fun i : Fin N ↦ a ≤ i.val ∧ i.val < b) =
      (Finset.Ico a b).attach.image
        (fun x ↦ (⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 hb⟩ : Fin N)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Finset.mem_Ico, Subtype.exists, Fin.ext_iff]
    constructor
    · intro h; exact ⟨i.val, h, rfl⟩
    · rintro ⟨m, hm, hm_eq⟩; rw [← hm_eq]; exact hm
  rw [hbij, Finset.card_image_of_injective]
  · simp [Nat.card_Ico]
  · intro x y hxy
    exact Subtype.ext (congrArg Fin.val hxy)

/-- Average of `w` over `{k, ..., m - 1}` minus `x / (m - k)`. -/
def blockAvg {N : ℕ} (w : Fin N → ℝ) (x : ℝ) (k m : ℕ) : ℝ :=
  (rangeSum w k m - x) / ((m - k : ℕ) : ℝ)

/-- Definitional unfolding of `blockAvg`. -/
theorem blockAvg_def {N : ℕ} (w : Fin N → ℝ) (x : ℝ) (k m : ℕ) :
    blockAvg w x k m = (rangeSum w k m - x) / ((m - k : ℕ) : ℝ) := by
  rw [blockAvg]

/-- The nonempty finset of valid batch endpoints `{k + 1, ..., N}` when `k < N`. -/
def validEnds (N k : ℕ) : Finset ℕ :=
  Finset.Icc (k + 1) N

/-- Definitional unfolding of `validEnds`. -/
theorem validEnds_def (N k : ℕ) : validEnds N k = Finset.Icc (k + 1) N := by
  rw [validEnds]

/-- `validEnds N k` is nonempty whenever `k < N`. -/
theorem validEnds_nonempty {N k : ℕ} (hk : k < N) : (validEnds N k).Nonempty :=
  ⟨k + 1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩

/-- Maximum value of `blockAvg w x k m` over `m ∈ {k + 1, ..., N}`. -/
def maxBlockAvg {N : ℕ} (w : Fin N → ℝ) (x : ℝ) (k : ℕ) (hk : k < N) : ℝ :=
  ((validEnds N k).image (blockAvg w x k)).max' ((validEnds_nonempty hk).image _)

/-- Definitional unfolding of `maxBlockAvg`. -/
theorem maxBlockAvg_def {N : ℕ} (w : Fin N → ℝ) (x : ℝ) (k : ℕ) (hk : k < N) :
    maxBlockAvg w x k hk =
      ((validEnds N k).image (blockAvg w x k)).max' ((validEnds_nonempty hk).image _) := by
  rw [maxBlockAvg]

private lemma argmaxEnds_nonempty {N : ℕ} (w : Fin N → ℝ) (x : ℝ) {k : ℕ} (hk : k < N) :
    ((validEnds N k).filter (fun m ↦ blockAvg w x k m = maxBlockAvg w x k hk)).Nonempty := by
  have hmem : maxBlockAvg w x k hk ∈ (validEnds N k).image (blockAvg w x k) :=
    Finset.max'_mem ((validEnds N k).image (blockAvg w x k)) ((validEnds_nonempty hk).image _)
  obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp hmem
  exact ⟨m, Finset.mem_filter.mpr ⟨hm, hm_eq⟩⟩

/-- The largest maximizing batch endpoint `j ∈ {k + 1, ..., N}` for `blockAvg w x k`. -/
def bestEnd {N : ℕ} (w : Fin N → ℝ) (x : ℝ) (k : ℕ) (hk : k < N) : ℕ :=
  ((validEnds N k).filter (fun m ↦ blockAvg w x k m = maxBlockAvg w x k hk)).max'
    (argmaxEnds_nonempty w x hk)

/-- `bestEnd w x k hk` belongs to `validEnds N k`. -/
theorem bestEnd_mem_validEnds {N : ℕ} (w : Fin N → ℝ) (x : ℝ) {k : ℕ} (hk : k < N) :
    bestEnd w x k hk ∈ validEnds N k := by
  have hmem := Finset.max'_mem
    ((validEnds N k).filter (fun m ↦ blockAvg w x k m = maxBlockAvg w x k hk))
    (argmaxEnds_nonempty w x hk)
  exact (Finset.mem_filter.mp hmem).1

/-- `bestEnd w x k hk` strictly exceeds `k`. -/
theorem lt_bestEnd {N : ℕ} (w : Fin N → ℝ) (x : ℝ) {k : ℕ} (hk : k < N) :
    k < bestEnd w x k hk := by
  have h := Finset.mem_Icc.mp (bestEnd_mem_validEnds w x hk)
  omega

/-- `bestEnd w x k hk` is at most `N`. -/
theorem bestEnd_le {N : ℕ} (w : Fin N → ℝ) (x : ℝ) {k : ℕ} (hk : k < N) :
    bestEnd w x k hk ≤ N :=
  (Finset.mem_Icc.mp (bestEnd_mem_validEnds w x hk)).2

/-- `blockAvg w x k` attains `maxBlockAvg w x k hk` at `bestEnd w x k hk`. -/
theorem blockAvg_bestEnd_eq_max {N : ℕ} (w : Fin N → ℝ) (x : ℝ) {k : ℕ} (hk : k < N) :
    blockAvg w x k (bestEnd w x k hk) = maxBlockAvg w x k hk := by
  have hmem := Finset.max'_mem
    ((validEnds N k).filter (fun m ↦ blockAvg w x k m = maxBlockAvg w x k hk))
    (argmaxEnds_nonempty w x hk)
  exact (Finset.mem_filter.mp hmem).2

/-- Any valid endpoint attaining `maxBlockAvg w x k hk` is at most `bestEnd w x k hk`. -/
theorem le_bestEnd_of_eq_maxBlockAvg {N : ℕ} (w : Fin N → ℝ) (x : ℝ) {k m : ℕ} (hk : k < N)
    (hm_mem : m ∈ validEnds N k) (hm_eq : blockAvg w x k m = maxBlockAvg w x k hk) :
    m ≤ bestEnd w x k hk := by
  rw [bestEnd]
  exact Finset.le_max' _ m (Finset.mem_filter.mpr ⟨hm_mem, hm_eq⟩)

/-- For every `m` with `k < m ≤ N`, `blockAvg w x k m ≤ blockAvg w x k (bestEnd w x k hk)`. -/
theorem blockAvg_le_bestEnd {N : ℕ} (w : Fin N → ℝ) (x : ℝ) {k m : ℕ} (hk : k < N)
    (hm1 : k < m) (hm2 : m ≤ N) :
    blockAvg w x k m ≤ blockAvg w x k (bestEnd w x k hk) := by
  rw [blockAvg_bestEnd_eq_max]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hm1, hm2⟩))

/-- Every valid endpoint strictly past `bestEnd w x k hk` has strictly smaller block average. -/
theorem blockAvg_lt_bestEnd_of_gt {N : ℕ} (w : Fin N → ℝ) (x : ℝ) {k m : ℕ} (hk : k < N)
    (hgt : bestEnd w x k hk < m) (hm2 : m ≤ N) :
    blockAvg w x k m < blockAvg w x k (bestEnd w x k hk) := by
  have hle := blockAvg_le_bestEnd w x hk (lt_trans (lt_bestEnd w x hk) hgt) hm2
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [blockAvg_bestEnd_eq_max] at heq
  have hm_mem : m ∈ (validEnds N k).filter (fun m' ↦ blockAvg w x k m' = maxBlockAvg w x k hk) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lt_trans (lt_bestEnd w x hk) hgt, hm2⟩, heq⟩
  have hle' : m ≤ bestEnd w x k hk := Finset.le_max' _ _ hm_mem
  omega

/-- Auxiliary recursion for greedy load shifting starting from index `k` with initial-buffer
offset `x` applied on the first batch (`x = 0` on subsequent batches). -/
def loadShiftFrom {N : ℕ} (w : Fin N → ℝ) (x : ℝ) (k : ℕ) : Fin N → ℝ :=
  if hk : k < N then
    let j := bestEnd w x k hk
    let avg := blockAvg w x k j
    let rest := loadShiftFrom w 0 j
    fun i ↦ if k ≤ i.val ∧ i.val < j then avg else rest i
  else
    fun _ ↦ 0
termination_by N - k
decreasing_by
  have h1 := lt_bestEnd w x hk
  omega

/-- Greedy load-shifting operator `LoadShift(w, Δ, x)`: sets `w₀ ← w₀ + Δ` and iteratively
partitions `{0, ..., N - 1}` into greedy maximum-average batches. -/
def loadShift {N : ℕ} (w : Fin N → ℝ) (Δ x : ℝ) : Fin N → ℝ :=
  loadShiftFrom (shiftDemand w Δ) x 0

/-- Definitional unfolding of `loadShift`. -/
theorem loadShift_def {N : ℕ} (w : Fin N → ℝ) (Δ x : ℝ) :
    loadShift w Δ x = loadShiftFrom (shiftDemand w Δ) x 0 := by
  rw [loadShift]

/-! ### 2. Structural Properties of `loadShiftFrom` (for `x = 0`) -/

/-- On indices `i` strictly before `k`, `loadShiftFrom w 0 k i = 0`. -/
theorem loadShiftFrom_of_lt {N : ℕ} (w : Fin N → ℝ) (k : ℕ) {i : Fin N} (hi : i.val < k) :
    loadShiftFrom w 0 k i = 0 := by
  conv_lhs => unfold loadShiftFrom
  by_cases hk : k < N
  · have hnot : ¬(k ≤ i.val ∧ i.val < bestEnd w 0 k hk) := by omega
    simp only [hk, ↓reduceDIte, hnot, ↓reduceIte]
    exact loadShiftFrom_of_lt w (bestEnd w 0 k hk) (lt_trans hi (lt_bestEnd w 0 hk))
  · simp only [hk, ↓reduceDIte]
termination_by N - k
decreasing_by
  have := lt_bestEnd w 0 hk
  omega

/-- On the first batch `[k, bestEnd w 0 k hk)`, `loadShiftFrom w 0 k` is constant and equals
`blockAvg w 0 k (bestEnd w 0 k hk)`. -/
theorem loadShiftFrom_eq_on_first_batch {N : ℕ} (w : Fin N → ℝ) {k : ℕ} (hk : k < N)
    {i : Fin N} (hi1 : k ≤ i.val) (hi2 : i.val < bestEnd w 0 k hk) :
    loadShiftFrom w 0 k i = blockAvg w 0 k (bestEnd w 0 k hk) := by
  conv_lhs => unfold loadShiftFrom
  simp only [hk, ↓reduceDIte, hi1, hi2, and_self, ↓reduceIte]

/-- Beyond the first batch (`bestEnd w 0 k hk ≤ i.val`), `loadShiftFrom w 0 k` agrees with
`loadShiftFrom w 0 (bestEnd w 0 k hk)`. -/
theorem loadShiftFrom_eq_tail {N : ℕ} (w : Fin N → ℝ) {k : ℕ} (hk : k < N)
    {i : Fin N} (hi : bestEnd w 0 k hk ≤ i.val) :
    loadShiftFrom w 0 k i = loadShiftFrom w 0 (bestEnd w 0 k hk) i := by
  conv_lhs => unfold loadShiftFrom
  have hnot : ¬(k ≤ i.val ∧ i.val < bestEnd w 0 k hk) := by omega
  simp only [hk, ↓reduceDIte, hnot, ↓reduceIte]

/-- For any initial offset `x` and `0 < N`, the first entry `loadShiftFrom w x 0 ⟨0, hN⟩` equals
`maxBlockAvg w x 0 hN`. -/
theorem loadShiftFrom_zero_apply_zero {N : ℕ} (w : Fin N → ℝ) (x : ℝ) (hN : 0 < N) :
    loadShiftFrom w x 0 ⟨0, hN⟩ = maxBlockAvg w x 0 hN := by
  conv_lhs => unfold loadShiftFrom
  have hlt : 0 < bestEnd w x 0 hN := lt_bestEnd w x hN
  simp only [hN, ↓reduceDIte, le_rfl, hlt, and_self, ↓reduceIte]
  exact blockAvg_bestEnd_eq_max w x hN

/-- If the average over `[k, m)` is strictly less than the average over `[k, j)` for `j < m`,
then the tail average over `[j, m)` is strictly less than the average over `[k, j)`. -/
theorem blockAvg_tail_lt_of_lt {N : ℕ} (w : Fin N → ℝ) {k j m : ℕ} (hkj : k < j)
    (hjm : j < m) (hlt : blockAvg w 0 k m < blockAvg w 0 k j) :
    blockAvg w 0 j m < blockAvg w 0 k j := by
  simp only [blockAvg_def, sub_zero] at hlt ⊢
  have hkj_pos : (0 : ℝ) < ((j - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkj
  have hjm_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hjm
  have hkm_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (lt_trans hkj hjm)
  have hlen : ((m - k : ℕ) : ℝ) = ((j - k : ℕ) : ℝ) + ((m - j : ℕ) : ℝ) := by
    exact_mod_cast (show m - k = (j - k) + (m - j) by omega)
  have hsum : rangeSum w k m = rangeSum w k j + rangeSum w j m :=
    (rangeSum_add_rangeSum w hkj.le hjm.le).symm
  rw [div_lt_div_iff₀ hkm_pos hkj_pos] at hlt
  rw [div_lt_div_iff₀ hjm_pos hkj_pos]
  rw [hsum, hlen] at hlt
  nlinarith

/-- Total sum of `loadShiftFrom w 0 k` over `[k, N)` equals `rangeSum w k N`. -/
theorem rangeSum_loadShiftFrom_eq {N : ℕ} (w : Fin N → ℝ) (k : ℕ) (hkN : k ≤ N) :
    rangeSum (loadShiftFrom w 0 k) k N = rangeSum w k N := by
  by_cases hk : k < N
  · set j := bestEnd w 0 k hk
    have hkj : k < j := lt_bestEnd w 0 hk
    have hjN : j ≤ N := bestEnd_le w 0 hk
    rw [← rangeSum_add_rangeSum (loadShiftFrom w 0 k) hkj.le hjN,
      ← rangeSum_add_rangeSum w hkj.le hjN]
    have hfirst : rangeSum (loadShiftFrom w 0 k) k j = rangeSum w k j := by
      have hcongr : rangeSum (loadShiftFrom w 0 k) k j =
          rangeSum (fun _ : Fin N ↦ blockAvg w 0 k j) k j := by
        rw [rangeSum_def, rangeSum_def]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
        exact loadShiftFrom_eq_on_first_batch w hk hi1 hi2
      rw [hcongr, rangeSum_const _ hjN, blockAvg_def, sub_zero]
      have hpos : ((j - k : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.sub_pos_of_lt hkj).ne'
      field_simp [hpos]
    have htail : rangeSum (loadShiftFrom w 0 k) j N = rangeSum (loadShiftFrom w 0 j) j N := by
      rw [rangeSum_def, rangeSum_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi1, _⟩ := (Finset.mem_filter.mp hi).2
      exact loadShiftFrom_eq_tail w hk hi1
    rw [hfirst, htail, rangeSum_loadShiftFrom_eq w j hjN]
  · have hkeq : k = N := by omega
    subst hkeq
    rw [rangeSum_self, rangeSum_self]
termination_by N - k
decreasing_by
  have := lt_bestEnd w 0 hk
  omega

/-- Prefix sums of `loadShiftFrom w 0 k` dominate those of `w` on `[k, m)` for all `k ≤ m ≤ N`. -/
theorem rangeSum_loadShiftFrom_ge {N : ℕ} (w : Fin N → ℝ) (k m : ℕ) (hkm : k ≤ m) (hmN : m ≤ N) :
    rangeSum w k m ≤ rangeSum (loadShiftFrom w 0 k) k m := by
  by_cases hk : k < N
  · set j := bestEnd w 0 k hk
    have hkj : k < j := lt_bestEnd w 0 hk
    have hjN : j ≤ N := bestEnd_le w 0 hk
    by_cases hmj : m ≤ j
    · by_cases hkm' : k = m
      · subst hkm'; simp [rangeSum_self]
      · have hkm_lt : k < m := lt_of_le_of_ne hkm hkm'
        have hcongr : rangeSum (loadShiftFrom w 0 k) k m =
            rangeSum (fun _ : Fin N ↦ blockAvg w 0 k j) k m := by
          rw [rangeSum_def, rangeSum_def]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
          exact loadShiftFrom_eq_on_first_batch w hk hi1 (lt_of_lt_of_le hi2 hmj)
        rw [hcongr, rangeSum_const _ hmN]
        have hle := blockAvg_le_bestEnd w 0 hk hkm_lt hmN
        rw [blockAvg_def, sub_zero] at hle
        have hm_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkm_lt
        rw [div_le_iff₀ hm_pos] at hle
        linarith
    · have hjm : j ≤ m := by omega
      rw [← rangeSum_add_rangeSum w hkj.le hjm,
        ← rangeSum_add_rangeSum (loadShiftFrom w 0 k) hkj.le hjm]
      have hfirst : rangeSum (loadShiftFrom w 0 k) k j = rangeSum w k j := by
        have hcongr : rangeSum (loadShiftFrom w 0 k) k j =
            rangeSum (fun _ : Fin N ↦ blockAvg w 0 k j) k j := by
          rw [rangeSum_def, rangeSum_def]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
          exact loadShiftFrom_eq_on_first_batch w hk hi1 hi2
        rw [hcongr, rangeSum_const _ hjN, blockAvg_def, sub_zero]
        have hpos : ((j - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hkj).ne'
        field_simp [hpos]
      have htail : rangeSum (loadShiftFrom w 0 k) j m = rangeSum (loadShiftFrom w 0 j) j m := by
        rw [rangeSum_def, rangeSum_def]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hi1, _⟩ := (Finset.mem_filter.mp hi).2
        exact loadShiftFrom_eq_tail w hk hi1
      rw [hfirst, htail]
      linarith [rangeSum_loadShiftFrom_ge w j m hjm hmN]
  · have hkeq : k = m := by omega
    subst hkeq; simp [rangeSum_self]
termination_by N - k
decreasing_by
  have := lt_bestEnd w 0 hk
  omega

/-- Every value produced by `loadShiftFrom w 0 k` on `[k, N)` is bounded above by the first-batch
average `blockAvg w 0 k (bestEnd w 0 k hk)`. -/
theorem loadShiftFrom_le_first_batch {N : ℕ} (w : Fin N → ℝ) {k : ℕ} (hk : k < N)
    {i : Fin N} (hi : k ≤ i.val) :
    loadShiftFrom w 0 k i ≤ blockAvg w 0 k (bestEnd w 0 k hk) := by
  set j := bestEnd w 0 k hk
  have hkj : k < j := lt_bestEnd w 0 hk
  by_cases hij : i.val < j
  · rw [loadShiftFrom_eq_on_first_batch w hk hi hij]
  · have hji : j ≤ i.val := not_lt.mp hij
    have hjN : j < N := lt_of_le_of_lt hji i.isLt
    rw [loadShiftFrom_eq_tail w hk hji]
    have hrec := loadShiftFrom_le_first_batch w hjN hji
    set j₂ := bestEnd w 0 j hjN
    have hjj₂ : j < j₂ := lt_bestEnd w 0 hjN
    have hj₂N : j₂ ≤ N := bestEnd_le w 0 hjN
    have hlt := blockAvg_lt_bestEnd_of_gt w 0 hk hjj₂ hj₂N
    have htail_lt := blockAvg_tail_lt_of_lt w hkj hjj₂ hlt
    exact le_trans hrec htail_lt.le
termination_by N - k
decreasing_by
  have := lt_bestEnd w 0 hk
  omega

/-- `loadShiftFrom w 0 k` is antitone (non-increasing) on `[k, N)`. -/
theorem loadShiftFrom_antitone_on {N : ℕ} (w : Fin N → ℝ) (k : ℕ) :
    ∀ {a b : Fin N}, k ≤ a.val → a ≤ b → loadShiftFrom w 0 k b ≤ loadShiftFrom w 0 k a := by
  intro a b hka hab
  have hk : k < N := lt_of_le_of_lt hka a.isLt
  set j := bestEnd w 0 k hk
  by_cases haj : a.val < j
  · rw [loadShiftFrom_eq_on_first_batch w hk hka haj]
    exact loadShiftFrom_le_first_batch w hk (le_trans hka hab)
  · have hja : j ≤ a.val := not_lt.mp haj
    have hjb : j ≤ b.val := le_trans hja hab
    rw [loadShiftFrom_eq_tail w hk hja, loadShiftFrom_eq_tail w hk hjb]
    exact loadShiftFrom_antitone_on w j hja hab
termination_by N - k
decreasing_by
  have := lt_bestEnd w 0 hk
  omega

/-- Generic bound propagation on `[k, N)` for `loadShiftFrom w 0 k`: any relation `R : ℝ → ℝ → Prop`
satisfied on `(a, w i)` for all `i ≥ k` and preserved under strict/nonstrict block averages
transfers to `(a, loadShiftFrom w 0 k i)` for all `i ≥ k`. -/
private lemma loadShiftFrom_bound_aux {N : ℕ} (w : Fin N → ℝ) (k : ℕ)
    (P : ℝ → Prop) (hP_avg : ∀ k' j' : ℕ, k' < j' → j' ≤ N →
      (∀ t : Fin N, k' ≤ t.val → t.val < j' → P (w t)) → P (blockAvg w 0 k' j'))
    (hw : ∀ i : Fin N, k ≤ i.val → P (w i)) {i : Fin N} (hi : k ≤ i.val) :
    P (loadShiftFrom w 0 k i) := by
  have hk : k < N := lt_of_le_of_lt hi i.isLt
  set j := bestEnd w 0 k hk
  have hkj : k < j := lt_bestEnd w 0 hk
  have hjN : j ≤ N := bestEnd_le w 0 hk
  by_cases hij : i.val < j
  · rw [loadShiftFrom_eq_on_first_batch w hk hi hij]
    exact hP_avg k j hkj hjN fun t ht1 _ ↦ hw t ht1
  · have hji : j ≤ i.val := not_lt.mp hij
    rw [loadShiftFrom_eq_tail w hk hji]
    exact loadShiftFrom_bound_aux w j P hP_avg (fun t ht ↦ hw t (le_trans hkj.le ht)) hji
termination_by N - k
decreasing_by
  have := lt_bestEnd w 0 hk
  omega

/-- Every value of `loadShiftFrom w 0 k` on `[k, N)` is strictly greater than any strict lower
bound `c` of `w` on `[k, N)`. -/
theorem lt_loadShiftFrom_of_forall_lt {N : ℕ} (w : Fin N → ℝ) {c : ℝ} (k : ℕ)
    (hc : ∀ i : Fin N, k ≤ i.val → c < w i) {i : Fin N} (hi : k ≤ i.val) :
    c < loadShiftFrom w 0 k i := by
  refine loadShiftFrom_bound_aux w k (fun y ↦ c < y) (fun k' j' hkj' hj'N hw' ↦ ?_) hc hi
  rw [blockAvg_def, sub_zero]
  have hpos : (0 : ℝ) < ((j' - k' : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkj'
  rw [lt_div_iff₀ hpos, mul_comm, ← rangeSum_const c hj'N, rangeSum_def, rangeSum_def]
  refine Finset.sum_lt_sum_of_nonempty
    ⟨⟨k', lt_of_lt_of_le hkj' hj'N⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hkj'⟩⟩
    fun t ht ↦ ?_
  obtain ⟨ht1, ht2⟩ := (Finset.mem_filter.mp ht).2
  exact hw' t ht1 ht2

/-- Every value of `loadShiftFrom w 0 k` on `[k, N)` is bounded below by any lower bound `c` of
`w` on `[k, N)`. -/
theorem le_loadShiftFrom_of_forall_le {N : ℕ} (w : Fin N → ℝ) {c : ℝ} (k : ℕ)
    (hc : ∀ i : Fin N, k ≤ i.val → c ≤ w i) {i : Fin N} (hi : k ≤ i.val) :
    c ≤ loadShiftFrom w 0 k i := by
  refine loadShiftFrom_bound_aux w k (fun y ↦ c ≤ y) (fun k' j' hkj' hj'N hw' ↦ ?_) hc hi
  rw [blockAvg_def, sub_zero]
  have hpos : (0 : ℝ) < ((j' - k' : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkj'
  rw [le_div_iff₀ hpos, mul_comm, ← rangeSum_const c hj'N, rangeSum_def, rangeSum_def]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  obtain ⟨ht1, ht2⟩ := (Finset.mem_filter.mp ht).2
  exact hw' t ht1 ht2

/-- Every value of `loadShiftFrom w 0 k` on `[k, N)` is bounded above by any upper bound `C` of
`w` on `[k, N)`. -/
theorem loadShiftFrom_le_of_forall_le {N : ℕ} (w : Fin N → ℝ) {C : ℝ} (k : ℕ)
    (hC : ∀ i : Fin N, k ≤ i.val → w i ≤ C) {i : Fin N} (hi : k ≤ i.val) :
    loadShiftFrom w 0 k i ≤ C := by
  refine loadShiftFrom_bound_aux w k (fun y ↦ y ≤ C) (fun k' j' hkj' hj'N hw' ↦ ?_) hC hi
  rw [blockAvg_def, sub_zero]
  have hpos : (0 : ℝ) < ((j' - k' : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkj'
  rw [div_le_iff₀ hpos, mul_comm, ← rangeSum_const C hj'N, rangeSum_def, rangeSum_def]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  obtain ⟨ht1, ht2⟩ := (Finset.mem_filter.mp ht).2
  exact hw' t ht1 ht2

/-! ### 3. Public Properties of `loadShift` -/

/-- `loadShift w 0 0` is non-increasing: `u*_{k+1} ≤ u*_k` for all `k`. -/
theorem loadShift_antitone {N : ℕ} (w : Fin N → ℝ) : Antitone (loadShift w 0 0) := by
  intro a b hab
  rw [loadShift_def, shiftDemand_zero_delta]
  exact loadShiftFrom_antitone_on w 0 (Nat.zero_le _) hab

/-- `loadShift w Δ 0` is non-increasing for any `Δ`. -/
theorem loadShift_delta_antitone {N : ℕ} (w : Fin N → ℝ) (Δ : ℝ) : Antitone (loadShift w Δ 0) := by
  intro a b hab
  rw [loadShift_def]
  exact loadShiftFrom_antitone_on (shiftDemand w Δ) 0 (Nat.zero_le _) hab

/-- The total sum of `loadShift w 0 0` equals the total demand `∑ k, w k`. -/
theorem loadShift_sum_eq {N : ℕ} (w : Fin N → ℝ) :
    (∑ k : Fin N, loadShift w 0 0 k) = ∑ k : Fin N, w k := by
  rw [loadShift_def, shiftDemand_zero_delta, ← rangeSum_zero_full, ← rangeSum_zero_full]
  exact rangeSum_loadShiftFrom_eq w 0 (Nat.zero_le N)

/-- The total sum of `loadShift μ Δ 0` equals `Δ + ∑ k, μ k` (when `0 < N`). -/
theorem loadShift_delta_sum_eq {N : ℕ} (hN : 0 < N) (μ : Fin N → ℝ) (Δ : ℝ) :
    (∑ k : Fin N, loadShift μ Δ 0 k) = Δ + ∑ k : Fin N, μ k := by
  rw [loadShift_def, ← rangeSum_zero_full, rangeSum_loadShiftFrom_eq _ 0 (Nat.zero_le N),
    rangeSum_zero_full, sum_shiftDemand hN μ Δ]

/-- For every `k : Fin N`, the prefix sum of `loadShift μ Δ 0` up to `k` is at least
`Δ + ∑ j ≤ k, μ j`. -/
theorem loadShift_delta_prefix_ge {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) (k : Fin N) :
    Δ + ∑ j ∈ Finset.Iic k, μ j ≤ ∑ j ∈ Finset.Iic k, loadShift μ Δ 0 j := by
  rw [loadShift_def]
  have hge := rangeSum_loadShiftFrom_ge (shiftDemand μ Δ) 0 (k.val + 1)
    (Nat.zero_le _) k.isLt
  rw [rangeSum_zero_succ, rangeSum_zero_succ] at hge
  have h0N : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  have h0mem : (⟨0, h0N⟩ : Fin N) ∈ Finset.Iic k := by
    rw [Finset.mem_Iic]
    exact Nat.zero_le _
  have hsum : ∑ j ∈ Finset.Iic k, shiftDemand μ Δ j = Δ + ∑ j ∈ Finset.Iic k, μ j := by
    have hsplit : shiftDemand μ Δ = fun j ↦ μ j + if j = ⟨0, h0N⟩ then Δ else 0 := by
      ext j
      by_cases h : j = ⟨0, h0N⟩
      · subst h; simp [shiftDemand]
      · have hv : j.val ≠ 0 := fun hv ↦ h (Fin.ext hv)
        simp [shiftDemand, h, hv]
    rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', h0mem, ↓reduceIte]
    ring
  linarith

/-- `loadShift w 0 0` is feasible for demands `w` whenever `w ≥ 0`. -/
theorem loadShift_feasible {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 ≤ w k) :
    IsFeasibleOrder w (loadShift w 0 0) := by
  rw [isFeasibleOrder_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [loadShift_def, shiftDemand_zero_delta]
    exact le_loadShiftFrom_of_forall_le w 0 (fun i _ ↦ hw i) (Nat.zero_le _)
  · have h := loadShift_delta_prefix_ge w 0 k
    linarith

/-- If `c < w k` for all `k`, then `c < loadShift w 0 0 k` for all `k`. -/
theorem lt_loadShift_of_forall_lt {N : ℕ} {w : Fin N → ℝ} {c : ℝ} (hc : ∀ k, c < w k)
    (k : Fin N) : c < loadShift w 0 0 k := by
  rw [loadShift_def, shiftDemand_zero_delta]
  exact lt_loadShiftFrom_of_forall_lt w 0 (fun i _ ↦ hc i) (Nat.zero_le _)

/-- If `c < w k` for all `k` and `0 ≤ Δ`, then `c < loadShift w Δ 0 k` for all `k`. -/
theorem lt_loadShift_delta_of_forall_lt {N : ℕ} {w : Fin N → ℝ} {c Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hc : ∀ k, c < w k) (k : Fin N) : c < loadShift w Δ 0 k := by
  rw [loadShift_def]
  refine lt_loadShiftFrom_of_forall_lt (shiftDemand w Δ) 0 (fun i _ ↦ ?_) (Nat.zero_le _)
  by_cases hi : i.val = 0
  · simp only [shiftDemand_def, hi, ↓reduceIte]; linarith [hc i]
  · simp only [shiftDemand_def, hi, ↓reduceIte]; exact hc i

/-- If `w k ≤ C` for all `k` and `0 ≤ Δ`, then `loadShift w Δ 0 k ≤ C + Δ` for all `k`. -/
theorem loadShift_delta_le_of_forall_le {N : ℕ} {w : Fin N → ℝ} {C Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hC : ∀ k, w k ≤ C) (k : Fin N) : loadShift w Δ 0 k ≤ C + Δ := by
  rw [loadShift_def]
  refine loadShiftFrom_le_of_forall_le (shiftDemand w Δ) 0 (fun i _ ↦ ?_) (Nat.zero_le _)
  by_cases hi : i.val = 0
  · simp only [shiftDemand_def, hi, ↓reduceIte]; linarith [hC i]
  · simp only [shiftDemand_def, hi, ↓reduceIte]; linarith [hC i]

end Papers.arxiv_2510_03448
