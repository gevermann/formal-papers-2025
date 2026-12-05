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
public import Mathlib.Data.BitVec

import Mathlib.Tactic.Linarith

/-!
# Warp-Level Distance Computation and Primitives (`WARP_DISTANCE`, Algorithm 5)

This module formalizes the warp-level strided partitioning, butterfly `_shfl_down` reduction,
`_ballot` bitmask primitive, and Algorithm 5 (`\label{alg:warp_distance}`, `main.tex:421-441`)
from Section 3.4 of Xiang Li, Qiong Chang, Yun Li, and Jun Miyazaki, *"GRNND: A GPU-Parallel
Relative NN-Descent Algorithm for Efficient Approximate Nearest Neighbor Graph Construction"*
(`arXiv:2510.02774`).

## Main definitions

- `warpWidth`: the CUDA warp size `32`.
- `laneStrideList`: the strided index sequence `tid, tid + 32, tid + 64, ... < N` processed by
  warp lane `tid : Fin 32`.
- `warpSqDiffPartial`, `shflDownStep`, `warpReduceSumWith`, `warpReduceSum`, `warpDistance`:
  Algorithm 5 (`WARP_DISTANCE`, `main.tex:421-441`).
- `warpBallot`, `lowestSetLane`: the 32-bit CUDA `_ballot` bitmask primitive and lowest-set-bit
  leader election (`BitVec 32`).

## Main results

- `sum_warp_laneStrideList`, `sum_length_laneStrideList`, `length_laneStrideList_le`: exact
  partitioning, total work `N`, and per-lane load balance `≤ ⌈N / 32⌉`.
- `warpReduceSumWith_lane0_eq_sum`: exactness of the 5-step butterfly shuffle-down reduction
  independently of out-of-range lane behavior.
- `warpDistance_eq_dist`: exact correctness of Algorithm 5 — `warpDistance x y = dist x y` on
  `EuclideanSpace ℝ (Fin D)` for every dimension `D : ℕ`.
- `warpBallot_ne_zero_iff`, `lowestSetLane_spec`: exact semantics of `_ballot` and leader election.
-/

public section

namespace Papers.arxiv_2510_02774

/-! ### Strided 32-Lane Warp Indexing -/

section StridedPartition

/-- Warp width in the CUDA execution model (`32` threads per warp, `main.tex:431, 466, 485`). -/
def warpWidth : ℕ := 32

/-- Strided index sequence `tid, tid + 32, tid + 64, ... < N` processed by warp lane
`tid : Fin 32` (`for i = tid; i < N; i += 32` in Algorithms 5 and 6). -/
def laneStrideList (N : ℕ) (tid : Fin 32) : List (Fin N) :=
  (List.range ((N + 31) / 32)).filterMap fun s ↦
    if h : tid.1 + 32 * s < N then some ⟨tid.1 + 32 * s, h⟩ else none

/-- Membership in `laneStrideList N tid` is equivalent to `i.1 % 32 = tid.1`. -/
theorem mem_laneStrideList_iff (N : ℕ) (tid : Fin 32) (i : Fin N) :
    i ∈ laneStrideList N tid ↔ i.1 % 32 = tid.1 := by
  unfold laneStrideList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨s, _, hs⟩
    split_ifs at hs with hlt
    · have hEq : (⟨tid.1 + 32 * s, hlt⟩ : Fin N) = i := Option.some.inj hs
      rw [← hEq]
      dsimp only
      have ht : tid.1 < 32 := tid.2
      omega
  · intro hmod
    refine ⟨i.1 / 32, ?_, ?_⟩
    · rw [List.mem_range]
      have hi : i.1 < N := i.2
      omega
    · have hdecomp : tid.1 + 32 * (i.1 / 32) = i.1 := by omega
      have hlt : tid.1 + 32 * (i.1 / 32) < N := by rw [hdecomp]; exact i.2
      simp only [hlt, ↓reduceDIte]
      congr 1
      exact Fin.ext hdecomp

/-- Every lane's strided index list is duplicate-free. -/
theorem laneStrideList_nodup (N : ℕ) (tid : Fin 32) : (laneStrideList N tid).Nodup := by
  unfold laneStrideList
  refine (List.nodup_range).filterMap ?_
  intro s₁ s₂ i h₁ h₂
  split_ifs at h₁ with hlt₁
  · split_ifs at h₂ with hlt₂
    · have e₁ := Option.some.inj h₁
      have e₂ := Option.some.inj h₂
      have hval : tid.1 + 32 * s₁ = tid.1 + 32 * s₂ := by
        have := congrArg Fin.val (e₁.trans e₂.symm)
        simpa using this
      omega
    · simp at h₂
  · simp at h₁

/-- Each warp lane visits at most `(N + 31) / 32 = ⌈N / 32⌉` indices. -/
theorem length_laneStrideList_le (N : ℕ) (tid : Fin 32) :
    (laneStrideList N tid).length ≤ (N + 31) / 32 := by
  unfold laneStrideList
  calc ((List.range ((N + 31) / 32)).filterMap _).length
      ≤ (List.range ((N + 31) / 32)).length := List.length_filterMap_le _ _
    _ = (N + 31) / 32 := List.length_range

/-- Summing a function over `laneStrideList N tid` equals summing over the modular fiber
`{i : Fin N | i.1 % 32 = tid.1}`. -/
theorem sum_laneStrideList_eq_filter {M : Type*} [AddCommMonoid M] (N : ℕ) (tid : Fin 32)
    (f : Fin N → M) :
    ((laneStrideList N tid).map f).sum =
      ∑ i ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 % 32 = tid.1), f i := by
  have hnd : (laneStrideList N tid).Nodup := laneStrideList_nodup N tid
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext i
  simp [mem_laneStrideList_iff]

/-- Summing a function across all 32 lanes' strided index lists recovers the full sum over
`Fin N`. -/
theorem sum_warp_laneStrideList {M : Type*} [AddCommMonoid M] (N : ℕ) (f : Fin N → M) :
    ∑ tid : Fin 32, ((laneStrideList N tid).map f).sum = ∑ i : Fin N, f i := by
  have hrew : ∀ tid : Fin 32,
      ((laneStrideList N tid).map f).sum =
        ∑ i ∈ Finset.univ.filter (fun j : Fin N ↦
          (⟨j.1 % 32, Nat.mod_lt j.1 (by omega)⟩ : Fin 32) = tid), f i := by
    intro tid
    rw [sum_laneStrideList_eq_filter]
    congr 1
  simp_rw [hrew]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f

/-- Total per-lane work across all 32 warp lanes equals `N`. -/
theorem sum_length_laneStrideList (N : ℕ) :
    ∑ tid : Fin 32, (laneStrideList N tid).length = N := by
  have h := sum_warp_laneStrideList N (fun _ : Fin N ↦ (1 : ℕ))
  simpa using h

/-- When `N ≤ 32` and `tid < N`, lane `tid` visits the singleton index `[⟨tid, ht⟩]`. -/
theorem laneStrideList_eq_singleton_of_le {N : ℕ} (hN : N ≤ 32) {tid : Fin 32} (ht : tid.1 < N) :
    laneStrideList N tid = [⟨tid.1, ht⟩] := by
  have hdiv : (N + 31) / 32 = 1 := by omega
  unfold laneStrideList
  rw [hdiv]
  simp [ht]

/-- Concrete strided index list for lane `0` when `N = 33`: `[0, 32]`. -/
theorem laneStrideList_33_zero :
    laneStrideList 33 0 = [⟨0, by omega⟩, ⟨32, by omega⟩] := by
  unfold laneStrideList
  decide

end StridedPartition

/-! ### Algorithm 5: `WARP_DISTANCE` -/

section WarpDistance

/-- Per-lane strided squared-difference partial sum in Algorithm 5 lines 4–6 (`main.tex:431-433`).
Lane `tid : Fin 32` accumulates `(x[d] - y[d])^2` over `d = tid, tid + 32, ... < D`. -/
def warpSqDiffPartial {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) (tid : Fin 32) : ℝ :=
  ((laneStrideList D tid).map fun d ↦ (x d - y d) ^ 2).sum

/-- Single `_shfl_down` butterfly addition step (`main.tex:437`), parameterized by an arbitrary
out-of-range lane behavior `outOfRange` (CUDA `__shfl_down_sync` uses `fun _ a ↦ a`). -/
def shflDownStep (outOfRange : Fin 32 → ℝ → ℝ) (offset : ℕ) (v : Fin 32 → ℝ) (t : Fin 32) : ℝ :=
  if h : t.1 + offset < 32 then v t + v ⟨t.1 + offset, h⟩ else v t + outOfRange t (v t)

/-- Five-step butterfly shuffle-down reduction (`offset = 16, 8, 4, 2, 1`, `main.tex:436-438`)
with arbitrary out-of-range lane semantics. -/
def warpReduceSumWith (outOfRange : Fin 32 → ℝ → ℝ) (v : Fin 32 → ℝ) : Fin 32 → ℝ :=
  shflDownStep outOfRange 1
    (shflDownStep outOfRange 2
      (shflDownStep outOfRange 4
        (shflDownStep outOfRange 8
          (shflDownStep outOfRange 16 v))))

/-- Standard CUDA `__shfl_down` five-step butterfly sum reduction (`main.tex:436-438`). -/
def warpReduceSum (v : Fin 32 → ℝ) : Fin 32 → ℝ :=
  warpReduceSumWith (fun _ a ↦ a) v

/-- Algorithm 5 (`WARP_DISTANCE`, `main.tex:421-441`): lane 0's final output `√sum` after strided
squared-difference accumulation and butterfly warp reduction. -/
noncomputable def warpDistance {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Real.sqrt (warpReduceSum (warpSqDiffPartial x y) 0)

/-- Halving-prefix invariant for a single `shflDownStep`: for any `m` with `2 * m ≤ 32`, summing
`shflDownStep outOfRange m v` over lanes `< m` equals summing `v` over lanes `< 2 * m`,
independently of `outOfRange`. -/
theorem sum_shflDownStep_prefix (outOfRange : Fin 32 → ℝ → ℝ) {m : ℕ} (hm : 2 * m ≤ 32)
    (v : Fin 32 → ℝ) :
    ∑ t ∈ Finset.univ.filter (fun i : Fin 32 ↦ i.1 < m), shflDownStep outOfRange m v t =
      ∑ t ∈ Finset.univ.filter (fun i : Fin 32 ↦ i.1 < 2 * m), v t := by
  let g : Fin 32 → ℝ := fun t ↦ if h : t.1 + m < 32 then v ⟨t.1 + m, h⟩ else 0
  have hstep :
      ∑ t ∈ Finset.univ.filter (fun i : Fin 32 ↦ i.1 < m), shflDownStep outOfRange m v t =
        (∑ t ∈ Finset.univ.filter (fun i : Fin 32 ↦ i.1 < m), v t) +
        (∑ t ∈ Finset.univ.filter (fun i : Fin 32 ↦ i.1 < m), g t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hlt : t.1 < m := (Finset.mem_filter.mp ht).2
    have hsum : t.1 + m < 32 := by omega
    unfold shflDownStep
    simp only [g, hsum, ↓reduceDIte]
  have hshift :
      ∑ t ∈ Finset.univ.filter (fun i : Fin 32 ↦ i.1 < m), g t =
        ∑ t ∈ Finset.univ.filter (fun i : Fin 32 ↦ m ≤ i.1 ∧ i.1 < 2 * m), v t := by
    refine Finset.sum_nbij (fun t ↦ ⟨(t.1 + m) % 32, Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_ ?_
    · intro t ht
      have hlt : t.1 < m := (Finset.mem_filter.mp ht).2
      have hmod : (t.1 + m) % 32 = t.1 + m := Nat.mod_eq_of_lt (by omega)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmod]
      omega
    · intro a ha b hb hab
      have ha' : a.1 < m := (Finset.mem_filter.mp ha).2
      have hb' : b.1 < m := (Finset.mem_filter.mp hb).2
      have hval := congrArg Fin.val hab
      dsimp only at hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      exact Fin.ext (by omega)
    · intro y hy
      obtain ⟨hge, hlt⟩ := (Finset.mem_filter.mp hy).2
      refine ⟨⟨y.1 - m, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Fin.ext
        dsimp only
        have hadd : y.1 - m + m = y.1 := by omega
        rw [hadd, Nat.mod_eq_of_lt y.2]
    · intro t ht
      have hlt : t.1 < m := (Finset.mem_filter.mp ht).2
      have hsum : t.1 + m < 32 := by omega
      simp only [g, hsum, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only
      exact (Nat.mod_eq_of_lt hsum).symm
  rw [hstep, hshift]
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin 32 ↦ i.1 < m))
      (Finset.univ.filter (fun i : Fin 32 ↦ m ≤ i.1 ∧ i.1 < 2 * m)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  rw [← Finset.sum_union hdisj]
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Exact correctness of the 5-step butterfly shuffle-down reduction: lane `0` holds the exact sum
of all `32` lanes regardless of out-of-range lane behavior. -/
theorem warpReduceSumWith_lane0_eq_sum (outOfRange : Fin 32 → ℝ → ℝ) (v : Fin 32 → ℝ) :
    warpReduceSumWith outOfRange v 0 = ∑ t : Fin 32, v t := by
  have h0 :
      warpReduceSumWith outOfRange v 0 =
        ∑ t ∈ Finset.univ.filter (fun i : Fin 32 ↦ i.1 < 1),
          warpReduceSumWith outOfRange v t := by
    have hsing : Finset.univ.filter (fun i : Fin 32 ↦ i.1 < 1) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero]
      omega
    rw [hsing, Finset.sum_singleton]
  rw [h0]
  unfold warpReduceSumWith
  rw [sum_shflDownStep_prefix outOfRange (by omega),
      sum_shflDownStep_prefix outOfRange (by omega),
      sum_shflDownStep_prefix outOfRange (by omega),
      sum_shflDownStep_prefix outOfRange (by omega),
      sum_shflDownStep_prefix outOfRange (by omega)]
  have hall : Finset.univ.filter (fun i : Fin 32 ↦ i.1 < 2 * 16) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact i.2
  rw [hall]

/-- The sum of all 32 lanes' strided squared-difference partial sums equals `dist x y ^ 2` on
`EuclideanSpace ℝ (Fin D)`. -/
theorem sum_warpSqDiffPartial_eq_dist_sq {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) :
    ∑ tid : Fin 32, warpSqDiffPartial x y tid = dist x y ^ 2 := by
  unfold warpSqDiffPartial
  rw [sum_warp_laneStrideList, EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Real.dist_eq, sq_abs]

/-- **Main correctness theorem for Algorithm 5 (`WARP_DISTANCE`, `main.tex:421-441`)**: for every
dimension `D : ℕ` and vectors `x, y ∈ EuclideanSpace ℝ (Fin D)`, lane 0's output `warpDistance x y`
equals the exact Euclidean distance `dist x y`. -/
theorem warpDistance_eq_dist {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) :
    warpDistance x y = dist x y := by
  unfold warpDistance warpReduceSum
  rw [warpReduceSumWith_lane0_eq_sum, sum_warpSqDiffPartial_eq_dist_sq,
      Real.sqrt_sq dist_nonneg]

/-- Total squared-difference coordinate evaluations across all 32 warp lanes in Algorithm 5 equals
the vector dimension `D`. -/
theorem warpDistance_work_sum (D : ℕ) :
    ∑ tid : Fin 32, (laneStrideList D tid).length = D :=
  sum_length_laneStrideList D

/-- Per-lane coordinate load in Algorithm 5 is bounded by `⌈D / 32⌉ = (D + 31) / 32`. -/
theorem warpDistance_lane_load_le (D : ℕ) (tid : Fin 32) :
    (laneStrideList D tid).length ≤ (D + 31) / 32 :=
  length_laneStrideList_le D tid

end WarpDistance

/-! ### Warp Ballot Primitive (`_ballot`, `BitVec 32`) -/

section WarpBallot

/-- Warp-level `_ballot` primitive (`main.tex:456, 467`): returns the 32-bit `BitVec 32` mask
whose bit `tid` is set iff lane `tid`'s predicate `p tid` holds. -/
def warpBallot (p : Fin 32 → Bool) : BitVec 32 :=
  (List.finRange 32).foldl
    (fun acc t ↦ if p t then acc ||| (1#32 <<< t.1) else acc)
    0#32

private theorem bitvec_foldl_setBit_getElem (l : List (Fin 32)) (p : Fin 32 → Bool)
    (init : BitVec 32) (tid : Fin 32) :
    (l.foldl (fun acc t ↦ if p t then acc ||| (1#32 <<< t.1) else acc) init)[tid.1] =
      (init[tid.1] || (tid ∈ l && p tid)) := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    by_cases hpa : p a = true
    · simp only [hpa, ↓reduceIte, ih, BitVec.getElem_or]
      have hshift : ((1#32 : BitVec 32) <<< a.1)[tid.1] = decide (tid = a) := by
        rw [BitVec.getElem_shiftLeft]
        by_cases hta : tid = a
        · subst hta
          simp
        · by_cases hlt : tid.1 < a.1
          · simp [hlt, hta]
          · have hsub : tid.1 - a.1 ≠ 0 := by
              intro h0
              exact hta (Fin.ext (by omega))
            simp [hlt, hta, BitVec.getElem_one, hsub]
      rw [hshift]
      by_cases hta : tid = a
      · subst hta
        simp [hpa]
      · simp [hta]
    · have hpaf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpaf, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hta : tid = a
      · subst hta
        simp [hpaf]
      · simp [hta]

/-- Bit `tid` of `warpBallot p` equals `p tid`. -/
@[simp]
theorem warpBallot_getElem (p : Fin 32 → Bool) (tid : Fin 32) :
    (warpBallot p)[tid.1] = p tid := by
  unfold warpBallot
  rw [bitvec_foldl_setBit_getElem]
  simp [List.mem_finRange]

/-- `warpBallot p` is nonzero if and only if at least one warp lane evaluates `p` to `true`. -/
theorem warpBallot_ne_zero_iff (p : Fin 32 → Bool) :
    warpBallot p ≠ 0#32 ↔ ∃ tid : Fin 32, p tid = true := by
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hbi := warpBallot_getElem p ⟨i, hi⟩
    have hf : p ⟨i, hi⟩ = false := Bool.eq_false_iff.mpr (hall ⟨i, hi⟩)
    simpa [hf] using hbi
  · rintro ⟨tid, ht⟩ hzero
    have hbit := congrArg (fun b : BitVec 32 ↦ b[tid.1]) hzero
    simp [warpBallot_getElem, ht] at hbit

/-- Lowest set lane index in a 32-bit `BitVec 32` ballot mask (modeling CUDA `__ffs(mask) - 1`). -/
def lowestSetLane (mask : BitVec 32) : Option (Fin 32) :=
  (List.finRange 32).find? fun tid ↦ mask[tid.1]

/-- If `mask ≠ 0#32`, then `lowestSetLane mask` returns some lane `tid` whose bit is set in
`mask`. -/
theorem lowestSetLane_spec {mask : BitVec 32} (hne : mask ≠ 0#32) :
    ∃ tid : Fin 32, lowestSetLane mask = some tid ∧ mask[tid.1] = true := by
  have hex : ∃ tid : Fin 32, tid ∈ List.finRange 32 ∧ mask[tid.1] = true := by
    by_contra hall
    push Not at hall
    apply hne
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hf : mask[i] = false := Bool.eq_false_iff.mpr (hall ⟨i, hi⟩ (List.mem_finRange _))
    simpa using hf
  have hsome : (lowestSetLane mask).isSome := by
    unfold lowestSetLane
    rw [List.find?_isSome]
    exact hex
  cases hf : lowestSetLane mask with
  | none => simp [hf] at hsome
  | some tid =>
    have hf' : (List.finRange 32).find? (fun t ↦ mask[t.1]) = some tid := hf
    exact ⟨tid, rfl, List.find?_some (p := fun t : Fin 32 ↦ mask[t.1]) hf'⟩

end WarpBallot

end Papers.arxiv_2510_02774

end
