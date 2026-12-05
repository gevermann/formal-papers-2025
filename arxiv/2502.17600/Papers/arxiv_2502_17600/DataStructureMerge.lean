module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17600.DataStructureSlice

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bottom-Up Slice Closest Pair on the Real RAM (`arXiv:2502.17600`, Section 4)

Implements and verifies `mergeScanCode` and `sliceClosestPairCode` for **Theorem `thm:main2`**
(`main.tex:955-1053`), computing the closest pair on any sorted slice `[L, R)` in
`O_{d,ε}((R - L) * (log (R - L) + 1) * n^(ε/2))` Real-RAM steps via `packConst d`.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Helper lemmas on `pts` sorted by `firstCoord` -/

/-- A list of points strictly increasing in `firstCoord hd` is duplicate-free. -/
theorem nodup_of_pairwise_firstCoord_lt {d : ℕ} {hd : 0 < d} {pts : List (Point d)}
    (hSort : pts.Pairwise fun p q ↦ firstCoord hd p < firstCoord hd q) :
    pts.Nodup :=
  hSort.imp fun h heq ↦ ne_of_lt h (congrArg (firstCoord hd) heq)

/-- Monotonicity of `firstCoord` along a sorted point list. -/
theorem firstCoord_le_of_le {d : ℕ} {hd : 0 < d} {pts : List (Point d)}
    (hSort : pts.Pairwise fun p q ↦ firstCoord hd p < firstCoord hd q)
    {i j : ℕ} (hi : i < pts.length) (hj : j < pts.length) (hij : i ≤ j) :
    firstCoord hd (pts[i]'hi) ≤ firstCoord hd (pts[j]'hj) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (List.pairwise_iff_getElem.mp hSort i j hi hj hlt)

/-- Strict order equivalence for `firstCoord` along a sorted point list. -/
theorem firstCoord_le_iff_le {d : ℕ} {hd : 0 < d} {pts : List (Point d)}
    (hSort : pts.Pairwise fun p q ↦ firstCoord hd p < firstCoord hd q)
    {i j : ℕ} (hi : i < pts.length) (hj : j < pts.length) :
    firstCoord hd (pts[i]'hi) ≤ firstCoord hd (pts[j]'hj) ↔ i ≤ j := by
  constructor
  · intro hle
    by_contra hgt
    have hlt := List.pairwise_iff_getElem.mp hSort j i hj hi (by omega)
    linarith
  · exact firstCoord_le_of_le hSort hi hj

/-- Coordinate differences are bounded by Euclidean distance. -/
theorem abs_coord_sub_le_dist {d : ℕ} (p q : Point d) (c : Fin d) :
    |p c - q c| ≤ dist p q := by
  rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq (abs_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hterm : |p c - q c| ^ 2 = dist (p c) (q c) ^ 2 := by rw [Real.dist_eq, sq_abs]
  rw [hterm]
  exact Finset.single_le_sum (f := fun i : Fin d ↦ dist (p i) (q i) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)

/-- Single-query Real-RAM step budget for `queryBoxAndScanCode` + `dLinfDistCode` with output
bounded by `M`. -/
private theorem outerLoop_time_bound {m step Q len : ℕ} (hStepPos : 1 ≤ step)
    (hStepLt : step < len) (hm : m = (len + 2 * step - 1) / (2 * step)) :
    1 + (m * ((step * Q + 26) + 2) + 2) + 1 ≤ 2 * len * (Q + 30) + 8 := by
  have hdiv : m ≤ len / (2 * step) + 1 := by
    rw [hm]
    calc (len + 2 * step - 1) / (2 * step)
        ≤ (len + 2 * step) / (2 * step) := Nat.div_le_div_right (by omega)
      _ = len / (2 * step) + 1 := Nat.add_div_right len (by omega)
  have hmul1 : (len / (2 * step)) * (2 * step) ≤ len := Nat.div_mul_le_self _ _
  have hmul2 : (len / (2 * step)) * step ≤ len := by nlinarith
  have hm_step : m * step ≤ 2 * len := by nlinarith
  have hm_le : m ≤ len := by
    have : len / (2 * step) ≤ len / 2 := Nat.div_le_div_left (by omega) (by omega)
    omega
  have h1 : m * (step * Q) = (m * step) * Q := by ring
  have h2 : (m * step) * Q ≤ (2 * len) * Q := Nat.mul_le_mul_right Q hm_step
  nlinarith

/-- Per-point Real-RAM query step bound for an orthogonal box scan returning at most `M` points. -/
@[expose] noncomputable def qStepBound (d n h M : ℕ) : ℕ :=
  280 * (2 + 2 * rrBranch n h * h) ^ d + (10 * d + 94) * M + 28 * d + 90

theorem qStepBound_eq (d n h M : ℕ) :
    qStepBound d n h M =
      280 * (2 + 2 * rrBranch n h * h) ^ d + (10 * d + 94) * M + 28 * d + 90 := rfl

private theorem mergeScan_step_bound {d n h p r : ℕ} (hr : r ≤ p) :
    1 + (1 + (1 + (1 + (1 + (14 * d + 9 +
      (1 + (1 + (1 + (1 + (1 + (1 + (3 +
        (280 * (2 + 2 * rrBranch n h * h) ^ d + (10 * d + 94) * r + 14 * d + 50 +
          (1 + 1)))))))))))))) ≤ qStepBound d n h p - 2 := by
  dsimp only [qStepBound]
  have hmul : (10 * d + 94) * r ≤ (10 * d + 94) * p := Nat.mul_le_mul_left _ hr
  omega

private theorem innerLoop_step_bound {mid blkL step Q : ℕ} (h : mid - blkL = step) :
    1 + ((1 + (3 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
      ((mid - blkL) * Q + 5 + 1)))))))))))) + 1) ≤ step * Q + 26 := by
  rw [h]; omega

/-! ### Part 1: Block-pair merge scan `mergeScanCode` -/

/-- Structured Real-RAM loop scanning `pIdx ∈ [blkL, mid)` against `[mid, blkR)` where
`rXLoFix = inr (pts[mid] 0)` and `rBound = inr (pts[blkR - 1] 0)` (`31` registers). -/
@[expose] def mergeScanCode {r : ℕ} (d : ℕ)
    (rPtsBase rRRBase rBoxBase rOutBase rStackBase rBlkL rMid rXLoFix rBound
      rUBest rVBest rBestSq rPIdx rXLo rXHi rRad rOutLen
      rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13 : Fin r) : RCode r :=
  .seq (rCopy rPIdx rBlkL)
  (.loop (tNatLt rPIdx rMid)
    (.seq (rConstNat rS2 d)
    (.seq (rNatMul rS0 rS2 rUBest)
    (.seq (rNatAdd rS0 rPtsBase rS0)
    (.seq (rNatMul rS1 rS2 rVBest)
    (.seq (rNatAdd rS1 rPtsBase rS1)
    (.seq (dLinfDistCode d rS0 rS1 rRad rS2 rS3 rS4 rS5 rS6 rS7 rS8)
    (.seq (rCopy rXLo rXLoFix)
    (.seq (rConstNat rS2 d)
    (.seq (rNatMul rS0 rS2 rPIdx)
    (.seq (rNatAdd rS0 rPtsBase rS0)
    (.seq (rLoad rXHi rS0)
    (.seq (rRealAdd rXHi rXHi rRad)
    (.seq (.branch (tRealLt rBound rXHi) (rCopy rXHi rBound) .skip)
    (.seq (queryBoxAndScanCode d rPtsBase rRRBase rBoxBase rOutBase rStackBase
             rPIdx rXLo rXHi rRad rUBest rVBest rBestSq rOutLen
             rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13)
    (.seq (rConstNat rS0 1)
          (rNatAdd rPIdx rPIdx rS0)))))))))))))))))

theorem exec_mergeScanCode {r d : ℕ} (hd : 0 < d)
    {rPtsBase rRRBase rBoxBase rOutBase rStackBase rBlkL rMid rXLoFix rBound
      rUBest rVBest rBestSq rPIdx rXLo rXHi rRad rOutLen
      rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13 : Fin r}
    (hDistinct : ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rBlkL, rMid, rXLoFix, rBound,
      rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad, rOutLen,
      rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
        List (Fin r)).Nodup)
    {x : RData r} {ptsBase rrBase rrEnd boxBase outBase stackBase loS hiS blkL mid blkR u₀ v₀ : ℕ}
    {ε : ℝ} {pts : List (Point d)}
    (hSort : pts.Pairwise fun p q ↦ firstCoord hd p < firstCoord hd q)
    (hLoLe : loS ≤ blkL) (hBlkLe : blkL ≤ mid) (hMidLt : mid < blkR) (hBlkRLe : blkR ≤ hiS)
    (hHiLe : hiS ≤ pts.length)
    (hu₀ : loS ≤ u₀ ∧ u₀ < hiS) (hv₀ : loS ≤ v₀ ∧ v₀ < hiS) (huv₀ : u₀ ≠ v₀)
    (hSepR : ∀ i j, mid ≤ i → (hi : i < blkR) → mid ≤ j → (hj : j < blkR) → i ≠ j →
      dist (pts[u₀]'(by omega)) (pts[v₀]'(by omega)) ^ 2 ≤
        dist (pts[i]'(by omega)) (pts[j]'(by omega)) ^ 2)
    (hPtsReg : x.regs rPtsBase = .inl ptsBase)
    (hRRReg : x.regs rRRBase = .inl rrBase)
    (hBoxReg : x.regs rBoxBase = .inl boxBase)
    (hOutReg : x.regs rOutBase = .inl outBase)
    (hStkReg : x.regs rStackBase = .inl stackBase)
    (hBlkLReg : x.regs rBlkL = .inl blkL)
    (hMidReg : x.regs rMid = .inl mid)
    (hXLoFixReg : x.regs rXLoFix = .inr (firstCoord hd (pts[mid]'(by omega))))
    (hBoundReg : x.regs rBound = .inr (firstCoord hd (pts[blkR - 1]'(by omega))))
    (hUReg : x.regs rUBest = .inl u₀)
    (hVReg : x.regs rVBest = .inl v₀)
    (hBSqReg : x.regs rBestSq = .inr (dist (pts[u₀]'(by omega)) (pts[v₀]'(by omega)) ^ 2))
    (hPtsAt : PtsAt x.mem ptsBase pts)
    (hRRAt : RRLayoutAt x.mem rrBase rrEnd pts ε)
    (hDisj1 : ptsBase + d * pts.length ≤ boxBase)
    (hDisj2 : rrEnd ≤ boxBase)
    (hDisj3 : boxBase + 2 * d ≤ outBase)
    (hDisj4 : outBase + pts.length + 1 ≤ stackBase) :
    ∃ (y : RData r) (u₁ v₁ : ℕ) (hu₁ : loS ≤ u₁ ∧ u₁ < hiS) (hv₁ : loS ≤ v₁ ∧ v₁ < hiS),
      RExecWithin r
        (mergeScanCode d rPtsBase rRRBase rBoxBase rOutBase rStackBase rBlkL rMid rXLoFix rBound
          rUBest rVBest rBestSq rPIdx rXLo rXHi rRad rOutLen
          rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13)
        x y ((mid - blkL) * qStepBound d pts.length (rrHeight d ε) (packConst d) + 5) ∧
      (∀ reg, reg ∉ ([rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad, rOutLen,
          rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
            List (Fin r)) →
        y.regs reg = x.regs reg) ∧
      (∀ a, a < boxBase → y.mem a = x.mem a) ∧
      u₁ ≠ v₁ ∧
      y.regs rUBest = .inl u₁ ∧
      y.regs rVBest = .inl v₁ ∧
      y.regs rBestSq = .inr (dist (pts[u₁]'(by omega)) (pts[v₁]'(by omega)) ^ 2) ∧
      dist (pts[u₁]'(by omega)) (pts[v₁]'(by omega)) ^ 2 ≤
        dist (pts[u₀]'(by omega)) (pts[v₀]'(by omega)) ^ 2 ∧
      (∀ i j, blkL ≤ i → (hi : i < mid) → mid ≤ j → (hj : j < blkR) →
        dist (pts[u₁]'(by omega)) (pts[v₁]'(by omega)) ^ 2 ≤
          dist (pts[i]'(by omega)) (pts[j]'(by omega)) ^ 2) := by
  classical
  have hNd : pts.Nodup := nodup_of_pairwise_firstCoord_lt hSort
  have hLinfSub : ([rS0, rS1, rRad, rS2, rS3, rS4, rS5, rS6, rS7, rS8] : List (Fin r)).Nodup :=
    nodup_of_map_getElem hDistinct (n := 31) (by simp)
      ([17, 18, 15, 19, 20, 21, 22, 23, 24, 25] : List (Fin 31)) (by decide)
  have hQSub : ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rPIdx, rXLo, rXHi, rRad,
      rUBest, rVBest, rBestSq, rOutLen,
      rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
        List (Fin r)).Nodup :=
    nodup_of_map_getElem hDistinct (n := 31) (by simp)
      ([0, 1, 2, 3, 4, 12, 13, 14, 15, 9, 10, 11, 16,
        17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List (Fin 31)) (by decide)
  let S : List (Fin r) := [rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad, rOutLen,
    rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13]
  let LinfS : List (Fin r) := [rRad, rS2, rS3, rS4, rS5, rS6, rS7, rS8]
  let QS : List (Fin r) := [rUBest, rVBest, rBestSq, rOutLen,
    rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13]
  have hNotAll : ∀ (k : Fin 17),
      ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rBlkL, rMid, rXLoFix, rBound,
        rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad,
          rOutLen] : List (Fin r))[k.val]'(by simp) ∉
        ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rBlkL, rMid, rXLoFix, rBound,
          rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad, rOutLen,
          rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
            List (Fin r)).eraseIdx k.val := by
    intro k
    have hnot := nodup_not_mem_erase_idx hDistinct ⟨k.val, by simp; omega⟩ rfl
    have heq : ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rBlkL, rMid, rXLoFix, rBound,
        rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad, rOutLen,
        rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
          List (Fin r))[k.val]'(by simp; omega) =
        ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rBlkL, rMid, rXLoFix, rBound,
          rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad,
            rOutLen] : List (Fin r))[k.val]'(by simp) := by
      fin_cases k <;> rfl
    rwa [heq] at hnot
  have hPtsNot := hNotAll ⟨0, by omega⟩
  have hRRNot := hNotAll ⟨1, by omega⟩
  have hBoxNot := hNotAll ⟨2, by omega⟩
  have hOutNot := hNotAll ⟨3, by omega⟩
  have hStkNot := hNotAll ⟨4, by omega⟩
  have hMidNot := hNotAll ⟨6, by omega⟩
  have hXLoFixNot := hNotAll ⟨7, by omega⟩
  have hBoundNot := hNotAll ⟨8, by omega⟩
  have hUNot := hNotAll ⟨9, by omega⟩
  have hVNot := hNotAll ⟨10, by omega⟩
  have hBSqNot := hNotAll ⟨11, by omega⟩
  have hPNot := hNotAll ⟨12, by omega⟩
  have hXLoNot := hNotAll ⟨13, by omega⟩
  have hXHiNot := hNotAll ⟨14, by omega⟩
  have hRadNot := hNotAll ⟨15, by omega⟩
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hPtsNot hRRNot hBoxNot hOutNot hStkNot hMidNot hXLoFixNot
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hBoundNot hUNot hVNot hBSqNot hPNot hXLoNot hXHiNot hRadNot
  have hNotLinf : ∀ {reg : Fin r}, reg ∉ S → reg ∉ LinfS := fun hnot hm ↦ hnot (by
    simp only [S, LinfS, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [true_or, or_true])
  have hNotQ : ∀ {reg : Fin r}, reg ∉ S → reg ∉ QS := fun hnot hm ↦ hnot (by
    simp only [S, QS, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [true_or, or_true])
  have hDisjAS : ∀ a ∈ ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rBlkL, rMid,
      rXLoFix, rBound] : List (Fin r)), a ∉ S := by
    have hnd : (([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rBlkL, rMid,
        rXLoFix, rBound] : List (Fin r)) ++ S).Nodup := hDistinct
    intro a ha hs
    exact (List.nodup_append.mp hnd).2.2 a ha a hs rfl
  have hIn9NotS : ∀ (k : Fin 9),
      ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rBlkL, rMid, rXLoFix, rBound] :
        List (Fin r))[k.val]'(by simp) ∉ S :=
    fun k ↦ hDisjAS _ (List.getElem_mem _)
  let P (st : RData r) : Prop :=
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    (∀ a, a < boxBase → st.mem a = x.mem a) ∧
    ∃ (pIdx u v : ℕ) (hpIdx : blkL ≤ pIdx ∧ pIdx ≤ mid)
      (hu : loS ≤ u ∧ u < hiS) (hv : loS ≤ v ∧ v < hiS),
      u ≠ v ∧
      st.regs rPIdx = .inl pIdx ∧
      st.regs rUBest = .inl u ∧
      st.regs rVBest = .inl v ∧
      st.regs rBestSq = .inr (dist (pts[u]'(by omega)) (pts[v]'(by omega)) ^ 2) ∧
      dist (pts[u]'(by omega)) (pts[v]'(by omega)) ^ 2 ≤
        dist (pts[u₀]'(by omega)) (pts[v₀]'(by omega)) ^ 2 ∧
      (∀ i j, blkL ≤ i → (hi : i < pIdx) → mid ≤ j → (hj : j < blkR) →
        dist (pts[u]'(by omega)) (pts[v]'(by omega)) ^ 2 ≤
          dist (pts[i]'(by omega)) (pts[j]'(by omega)) ^ 2)
  let μ (st : RData r) : ℕ :=
    match st.regs rPIdx with
    | .inl pIdx => mid - pIdx
    | _ => 0
  let s1 := x.set rPIdx (.inl blkL)
  have e1 : RExecWithin r (rCopy rPIdx rBlkL) x s1 1 := by
    simpa [s1, hBlkLReg] using exec_rCopy rPIdx rBlkL x
  have hPs1 : P s1 := by
    refine ⟨fun reg hreg ↦ by dsimp [s1]; rw [rdata_set_regs_of_not_mem (by simp only [S,
      List.mem_cons, true_or, or_true]) hreg],
      fun _ _ ↦ rfl, blkL, u₀, v₀, ⟨le_rfl, hBlkLe⟩, hu₀, hv₀, huv₀,
      rdata_set_regs_self _ _ _,
      by dsimp [s1]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
        or_true]) hUNot, hUReg],
      by dsimp [s1]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
        or_true]) hVNot, hVReg],
      by dsimp [s1]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
        or_true]) hBSqNot, hBSqReg],
      le_rfl, fun _ _ h1 h2 _ _ ↦ by omega⟩
  have hμs1 : μ s1 = mid - blkL := by simp [μ, s1]
  have hbody : ∀ st, P st → (realRAMIS r).Holds (tNatLt rPIdx rMid) st →
      ∃ st', RExecWithin r
        (.seq (rConstNat rS2 d)
        (.seq (rNatMul rS0 rS2 rUBest)
        (.seq (rNatAdd rS0 rPtsBase rS0)
        (.seq (rNatMul rS1 rS2 rVBest)
        (.seq (rNatAdd rS1 rPtsBase rS1)
        (.seq (dLinfDistCode d rS0 rS1 rRad rS2 rS3 rS4 rS5 rS6 rS7 rS8)
        (.seq (rCopy rXLo rXLoFix)
        (.seq (rConstNat rS2 d)
        (.seq (rNatMul rS0 rS2 rPIdx)
        (.seq (rNatAdd rS0 rPtsBase rS0)
        (.seq (rLoad rXHi rS0)
        (.seq (rRealAdd rXHi rXHi rRad)
        (.seq (.branch (tRealLt rBound rXHi) (rCopy rXHi rBound) .skip)
        (.seq (queryBoxAndScanCode d rPtsBase rRRBase rBoxBase rOutBase rStackBase
                 rPIdx rXLo rXHi rRad rUBest rVBest rBestSq rOutLen
                 rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13)
        (.seq (rConstNat rS0 1)
              (rNatAdd rPIdx rPIdx rS0)))))))))))))))) st st'
          (qStepBound d pts.length (rrHeight d ε) (packConst d) - 2) ∧
        P st' ∧ μ st' < μ st := by
    intro st ⟨hFr, hMem, pIdx, u, v, hpIdx, hu, hv, huv,
      hP, hU, hV, hBSq, hble, hPrev⟩ hHold
    have ⟨hblkP, hpLe⟩ := hpIdx
    have ⟨hu1, hu2⟩ := hu
    have ⟨hv1, hv2⟩ := hv
    have hMidSt : st.regs rMid = .inl mid := (hFr rMid (hIn9NotS ⟨6, by omega⟩)).trans hMidReg
    have hpLt : pIdx < mid := (holds_tNatLt hP hMidSt).mp hHold
    have hpPts : pIdx < pts.length := by omega
    have huPts : u < pts.length := by omega
    have hvPts : v < pts.length := by omega
    have hPtsSt : st.regs rPtsBase = .inl ptsBase :=
      (hFr rPtsBase (hIn9NotS ⟨0, by omega⟩)).trans hPtsReg
    have hPtsAtSt : PtsAt st.mem ptsBase pts :=
      hPtsAt.agree fun a _ ha ↦ hMem a (by omega)
    let a1 := st.set rS2 (.inl d)
    let a2 := a1.set rS0 (.inl (d * u))
    let a3 := a2.set rS0 (.inl (ptsBase + d * u))
    let a4 := a3.set rS1 (.inl (d * v))
    let a5 := a4.set rS1 (.inl (ptsBase + d * v))
    have ea1 : RExecWithin r (rConstNat rS2 d) st a1 1 := exec_rConstNat rS2 d st
    have ea2 : RExecWithin r (rNatMul rS0 rS2 rUBest) a1 a2 1 :=
      exec_rNatMul (rdata_set_regs_self _ _ _)
        (by dsimp [a1]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hUNot, hU])
    have ea3 : RExecWithin r (rNatAdd rS0 rPtsBase rS0) a2 a3 1 :=
      exec_rNatAdd
        (by dsimp [a2, a1]
            repeat (first | rw [hPtsSt] | rw [rdata_set_regs_of_not_mem
              (by simp only [List.mem_cons, true_or, or_true]) hPtsNot]))
        (rdata_set_regs_self _ _ _)
    have ea4 : RExecWithin r (rNatMul rS1 rS2 rVBest) a3 a4 1 :=
      exec_rNatMul
        (by dsimp [a3, a2]; repeat (first
          | rw [rdata_set_regs_self]
              | rw [rdata_set_regs_of_ne _ (by
                have := nodup_not_mem_erase_idx hDistinct ⟨19, by simp⟩ rfl
                simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
                  List.getElem_cons_succ] at this
                intro heq; apply this; simp [heq])]))
        (by dsimp [a3, a2, a1]
            repeat (first | rw [hV] | rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons,
              true_or, or_true]) hVNot]))
    have ea5 : RExecWithin r (rNatAdd rS1 rPtsBase rS1) a4 a5 1 :=
      exec_rNatAdd
        (by dsimp [a4, a3, a2, a1]
            repeat (first | rw [hPtsSt] | rw [rdata_set_regs_of_not_mem
              (by simp only [List.mem_cons, true_or, or_true]) hPtsNot]))
        (rdata_set_regs_self _ _ _)
    have ha5S0 : a5.regs rS0 = .inl (ptsBase + d * u) := by
      dsimp [a5, a4]
      repeat (first
        | rw [rdata_set_regs_self]
        | rw [rdata_set_regs_of_ne _ (by
          have := nodup_not_mem_erase_idx hDistinct ⟨17, by simp⟩ rfl
          simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
            List.getElem_cons_succ] at this
          intro heq; apply this; simp [heq])])
    obtain ⟨a6, rad, ea6, ha6Mem, ha6Fr, ha6Rad, hDistLeRad, hRadLeDist⟩ :=
      exec_dLinfDistCode d hLinfSub ha5S0 (rdata_set_regs_self _ _ _)
        (fun c ↦ hPtsAtSt u huPts c) (fun c ↦ hPtsAtSt v hvPts c)
    have ha5Reg : ∀ reg, reg ∉ ([rS2, rS0, rS1] : List (Fin r)) → a5.regs reg = st.regs reg :=
      fun reg hreg ↦ by
        dsimp [a5, a4, a3, a2, a1]
        repeat rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or, or_true]) hreg]
    have ha6FrS : ∀ reg, reg ∉ S → a6.regs reg = x.regs reg := fun reg hreg ↦ by
      rw [ha6Fr reg (hNotLinf hreg), ha5Reg reg (fun hm ↦ hreg (by
        simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl <;> simp only [true_or, or_true])), hFr reg hreg]
    have ha6P : a6.regs rPIdx = .inl pIdx := by
      rw [ha6Fr rPIdx (fun hm ↦ hPNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [true_or, or_true]))]
      rw [ha5Reg rPIdx (fun hm ↦ hPNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl <;> simp only [true_or, or_true])), hP]
    have ha6U : a6.regs rUBest = .inl u := by
      rw [ha6Fr rUBest (fun hm ↦ hUNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [true_or, or_true]))]
      rw [ha5Reg rUBest (fun hm ↦ hUNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl <;> simp only [true_or, or_true])), hU]
    have ha6V : a6.regs rVBest = .inl v := by
      rw [ha6Fr rVBest (fun hm ↦ hVNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [true_or, or_true]))]
      rw [ha5Reg rVBest (fun hm ↦ hVNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl <;> simp only [true_or, or_true])), hV]
    have ha6BSq : a6.regs rBestSq = .inr (dist (pts[u]'huPts) (pts[v]'hvPts) ^ 2) := by
      rw [ha6Fr rBestSq (fun hm ↦ hBSqNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [true_or, or_true]))]
      rw [ha5Reg rBestSq (fun hm ↦ hBSqNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl <;> simp only [true_or, or_true])), hBSq]
    set xLo := firstCoord hd (pts[mid]'(by omega))
    set xBnd := firstCoord hd (pts[blkR - 1]'(by omega))
    set p0 := firstCoord hd (pts[pIdx]'hpPts)
    let b1 := a6.set rXLo (.inr xLo)
    let b2 := b1.set rS2 (.inl d)
    let b3 := b2.set rS0 (.inl (d * pIdx))
    let b4 := b3.set rS0 (.inl (ptsBase + d * pIdx))
    let b5 := b4.set rXHi (.inr p0)
    let b6 := b5.set rXHi (.inr (p0 + rad))
    have eb1 : RExecWithin r (rCopy rXLo rXLoFix) a6 b1 1 := by
      have hx : a6.regs rXLoFix = .inr xLo :=
        (ha6FrS rXLoFix (hIn9NotS ⟨7, by omega⟩)).trans hXLoFixReg
      simpa [b1, hx] using exec_rCopy rXLo rXLoFix a6
    have eb2 : RExecWithin r (rConstNat rS2 d) b1 b2 1 := exec_rConstNat rS2 d b1
    have eb3 : RExecWithin r (rNatMul rS0 rS2 rPIdx) b2 b3 1 :=
      exec_rNatMul (rdata_set_regs_self _ _ _)
        (by dsimp [b2,
          b1]; repeat (first | rw [ha6P] | rw [rdata_set_regs_of_not_mem
            (by simp only [List.mem_cons, true_or, or_true]) hPNot]))
    have eb4 : RExecWithin r (rNatAdd rS0 rPtsBase rS0) b3 b4 1 :=
      exec_rNatAdd
        (by dsimp [b3, b2, b1]
            repeat (first
              | rw [ha6FrS rPtsBase (hIn9NotS ⟨0, by omega⟩), hPtsReg]
              | rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
                or_true]) hPtsNot]))
        (rdata_set_regs_self _ _ _)
    have eb5 : RExecWithin r (rLoad rXHi rS0) b4 b5 1 := by
      have hm : b4.mem (ptsBase + d * pIdx) = .inr p0 := by
        dsimp [b4, b3, b2, b1]; rw [ha6Mem]; dsimp [a5, a4, a3, a2, a1]
        simpa [p0, firstCoord_eq_coord] using hPtsAtSt pIdx hpPts ⟨0, hd⟩
      simpa [b5, hm] using
        exec_rLoad (d := rXHi) (a := rS0) (x := b4) (rdata_set_regs_self _ _ _)
    have hb5Rad : b5.regs rRad = .inr rad := by
      dsimp [b5, b4, b3, b2, b1]
      repeat (first | rw [ha6Rad] | rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons,
        true_or, or_true]) hRadNot])
    have eb6 : RExecWithin r (rRealAdd rXHi rXHi rRad) b5 b6 1 :=
      exec_rRealAdd (rdata_set_regs_self _ _ _) hb5Rad
    set xHi := min xBnd (p0 + rad)
    let b7 := b6.set rXHi (.inr xHi)
    have hb6Bnd : b6.regs rBound = .inr xBnd := by
      dsimp [b6, b5, b4, b3, b2, b1]
      repeat (first
        | rw [ha6FrS rBound (hIn9NotS ⟨8, by omega⟩), hBoundReg]
        | rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or, or_true]) hBoundNot])
    have eb7 : RExecWithin r (.branch (tRealLt rBound rXHi) (rCopy rXHi rBound) .skip) b6 b7 3 := by
      by_cases hlt : xBnd < p0 + rad
      · have hH : (realRAMIS r).Holds (tRealLt rBound rXHi) b6 :=
          (holds_tRealLt hb6Bnd (rdata_set_regs_self _ _ _)).mpr hlt
        have hcp : RExecWithin r (rCopy rXHi rBound) b6 b7 1 := by
          simpa [b7, xHi, min_eq_left (le_of_lt hlt), hb6Bnd] using exec_rCopy rXHi rBound b6
        exact (Cslib.Program.ExecWithin.branch_pos hH hcp).mono (by omega)
      · have hH : ¬ (realRAMIS r).Holds (tRealLt rBound rXHi) b6 := by
          rw [holds_tRealLt hb6Bnd (rdata_set_regs_self _ _ _)]; exact hlt
        have heq : b6 = b7 := by
          ext j
          · by_cases hj : j = rXHi
            · subst hj; simp [b7, b6, xHi, min_eq_right (not_lt.mp hlt)]
            · simp [b7, hj]
          · rfl
        rw [← heq]
        exact (Cslib.Program.ExecWithin.branch_neg hH (.skip (T := 0))).mono (by omega)
    have hb7Reg : ∀ reg, reg ∉ ([rXLo, rS2, rS0, rXHi] : List (Fin r)) →
      b7.regs reg = a6.regs reg :=
      fun reg hreg ↦ by
        dsimp [b7, b6, b5, b4, b3, b2, b1]
        repeat rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or, or_true]) hreg]
    have hb7FrS : ∀ reg, reg ∉ S → b7.regs reg = x.regs reg := fun reg hreg ↦ by
      rw [hb7Reg reg (fun hm ↦ hreg (by
        simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl <;> simp only [true_or, or_true])), ha6FrS reg hreg]
    have hb7Mem : ∀ a, a < boxBase → b7.mem a = x.mem a := fun a ha ↦ by
      dsimp [b7, b6, b5, b4, b3, b2, b1]; rw [ha6Mem]; dsimp [a5, a4, a3, a2, a1]; exact hMem a ha
    have hb7P : b7.regs rPIdx = .inl pIdx := by
      rw [hb7Reg rPIdx (fun hm ↦ hPNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl <;> simp only [true_or, or_true])), ha6P]
    have hb7XLo : b7.regs rXLo = .inr xLo := by
      have hreg : ∀ reg, reg ∉ ([rS2, rS0, rXHi] : List (Fin r)) → b7.regs reg = b1.regs reg :=
        fun reg hreg ↦ by
          dsimp [b7, b6, b5, b4, b3, b2]
          repeat rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
            or_true]) hreg]
      rw [hreg rXLo (fun hm ↦ hXLoNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl <;> simp only [true_or, or_true]))]
      exact rdata_set_regs_self _ _ _
    have hb7XHi : b7.regs rXHi = .inr xHi := rdata_set_regs_self _ _ _
    have hb7Rad : b7.regs rRad = .inr rad := by
      rw [hb7Reg rRad (fun hm ↦ hRadNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl <;> simp only [true_or, or_true])), ha6Rad]
    have hb7U : b7.regs rUBest = .inl u := by
      rw [hb7Reg rUBest (fun hm ↦ hUNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl <;> simp only [true_or, or_true])), ha6U]
    have hb7V : b7.regs rVBest = .inl v := by
      rw [hb7Reg rVBest (fun hm ↦ hVNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl <;> simp only [true_or, or_true])), ha6V]
    have hb7BSq : b7.regs rBestSq = .inr (dist (pts[u]'huPts) (pts[v]'hvPts) ^ 2) := by
      rw [hb7Reg rBestSq (fun hm ↦ hBSqNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl <;> simp only [true_or, or_true])), ha6BSq]
    clear_value b7
    have hRRb7 : RRLayoutAt b7.mem rrBase rrEnd pts ε := by
      rcases hRRAt with ⟨h3, ⟨hnil, h0⟩ |
        ⟨hne, rIdx, nb, ab, fl, rT, h1, h2, h2', hnl, hal, hfl, hm, hwf, hperm⟩⟩
      · exact ⟨h3, Or.inl ⟨hnil, (hb7Mem rrBase (by omega)).trans h0⟩⟩
      · refine ⟨h3, Or.inr ⟨hne, rIdx, nb, ab, fl, rT,
          (hb7Mem rrBase (by omega)).trans h1, (hb7Mem (rrBase + 1) (by omega)).trans h2,
          (hb7Mem (rrBase + 2) (by omega)).trans h2',
          hnl, hal, hfl.agree hnl hal (fun a ha ↦ hb7Mem a (by omega)), hm, hwf, hperm⟩⟩
    obtain ⟨b8, reported, u', v', bsq', eb8, hb8Fr, hb8Mem, hb8U, hb8V, hb8BSq, hble',
      hrepNd, hrepMem, hAtt', hMin'⟩ :=
      exec_queryBoxAndScanCode hd hQSub hpPts
        ((hb7FrS rPtsBase (hIn9NotS ⟨0, by omega⟩)).trans hPtsReg)
        ((hb7FrS rRRBase (hIn9NotS ⟨1, by omega⟩)).trans hRRReg)
        ((hb7FrS rBoxBase (hIn9NotS ⟨2, by omega⟩)).trans hBoxReg)
        ((hb7FrS rOutBase (hIn9NotS ⟨3, by omega⟩)).trans hOutReg)
        ((hb7FrS rStackBase (hIn9NotS ⟨4, by omega⟩)).trans hStkReg)
        hb7P hb7XLo hb7XHi hb7Rad hb7U hb7V hb7BSq
        (hPtsAt.agree fun a _ ha ↦ hb7Mem a (by omega)) hRRb7 hDisj1 hDisj2 hDisj3 hDisj4
    have hrep_in_R : ∀ q ∈ reported, mid ≤ q ∧ q < blkR := by
      intro q hq
      rcases (hrepMem q).mp hq with ⟨hqLt, hbox⟩
      have h0 := hbox ⟨0, hd⟩
      simp only [queryBox_zero] at h0
      have h1 : mid ≤ q :=
        (firstCoord_le_iff_le hSort (by omega) hqLt).mp
          (by simpa [xLo, firstCoord_eq_coord] using h0.1)
      have h2 : q ≤ blkR - 1 := by
        have h02 : firstCoord hd (pts[q]'hqLt) ≤ xHi := h0.2
        exact (firstCoord_le_iff_le hSort hqLt (by omega)).mp (le_trans h02 (min_le_left _ _))
      omega
    have hrep_card_le : reported.length ≤ packConst d := by
      set δ := dist (pts[u]'huPts) (pts[v]'hvPts)
      have hδ_pos : 0 < δ := dist_pos.mpr fun heq ↦ huv (Fin.mk.inj
        (List.nodup_iff_injective_getElem.mp hNd (a₁ := ⟨u, huPts⟩) (a₂ := ⟨v, hvPts⟩) heq))
      have hsep_cur : ∀ i j, mid ≤ i → (hi : i < blkR) → mid ≤ j → (hj : j < blkR) → i ≠ j →
          δ ≤ dist (pts[i]'(by omega)) (pts[j]'(by omega)) := by
        intro i j hi1 hi2 hj1 hj2 hij
        have hsq := le_trans hble (hSepR i j hi1 hi2 hj1 hj2 hij)
        nlinarith [dist_nonneg (x := pts[i]'(by omega)) (y := pts[j]'(by omega))]
      have hp0_lt_xLo : p0 < xLo :=
        List.pairwise_iff_getElem.mp hSort pIdx mid hpPts (by omega) hpLt
      have hW0 : xHi - xLo ≤ (d : ℝ) * δ := by
        have h1 : xHi ≤ p0 + rad := min_le_right _ _
        linarith
      calc reported.length
          = reported.toFinset.card := (List.toFinset_card_of_nodup hrepNd).symm
        _ ≤ packConst d :=
            card_filter_box_le_packConst hd hNd (by omega) hδ_pos hsep_cur
              (B := queryBox (pts[pIdx]'hpPts) xLo xHi rad)
              (by simpa using hW0)
              (fun j hj ↦ by simp only [queryBox_of_ne_zero _ _ _ _ hj]; linarith)
              reported.toFinset (fun q hq ↦ by
                have hqM := List.mem_toFinset.mp hq
                have hR := hrep_in_R q hqM
                exact ⟨hR.1, hR.2, (hrepMem q).mp hqM⟩)
    have hu'v' : loS ≤ u' ∧ u' < hiS ∧ loS ≤ v' ∧ v' < hiS ∧ u' ≠ v' := by
      rcases hAtt' with ⟨rfl, rfl, _⟩ | ⟨_, hqRep, hne, rfl, rfl⟩
      · exact ⟨hu1, hu2, hv1, hv2, huv⟩
      · have ⟨hm1, hm2⟩ := hrep_in_R v' hqRep
        exact ⟨by omega, by omega, by omega, by omega, Ne.symm hne⟩
    rcases hu'v' with ⟨hu'1, hu'2, hv'1, hv'2, hu'v'ne⟩
    have hbsq'Eq : bsq' = dist (pts[u']'(by omega)) (pts[v']'(by omega)) ^ 2 := by
      rcases hAtt' with ⟨rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ <;> rfl
    let c1 := b8.set rS0 (.inl 1)
    let c2 := c1.set rPIdx (.inl (pIdx + 1))
    have ec1 := exec_rConstNat rS0 1 b8
    have hb8P : b8.regs rPIdx = .inl pIdx := by
      rw [hb8Fr rPIdx (fun hm ↦ hPNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [true_or, or_true]))]
      exact hb7P
    have ec2 : RExecWithin r (rNatAdd rPIdx rPIdx rS0) c1 c2 1 :=
      exec_rNatAdd (by dsimp [c1]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons,
        true_or, or_true]) hPNot, hb8P])
        (rdata_set_regs_self _ _ _)
    clear_value a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 b6
    have eTail := eb7.seq (eb8.seq (ec1.seq ec2))
    have eMid := eb1.seq (eb2.seq (eb3.seq (eb4.seq (eb5.seq (eb6.seq eTail)))))
    have eAll := ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq (ea6.seq eMid)))))
    have eStep : RExecWithin r _ st c2
        (qStepBound d pts.length (rrHeight d ε) (packConst d) - 2) :=
      eAll.mono (mergeScan_step_bound hrep_card_le)
    refine ⟨c2, eStep,
      ⟨fun reg hreg ↦ by
          dsimp [c2, c1]
          repeat (first
            | rw [hb8Fr reg (hNotQ hreg), hb7FrS reg hreg]
            | rw [rdata_set_regs_of_not_mem (by simp only [S, List.mem_cons, true_or,
              or_true]) hreg]),
        fun a ha ↦ (hb8Mem a ha).trans (hb7Mem a ha),
        pIdx + 1, u', v', ⟨by omega, hpLt⟩, ⟨hu'1, hu'2⟩, ⟨hv'1, hv'2⟩, hu'v'ne,
        rdata_set_regs_self _ _ _,
        by dsimp [c2, c1]
           repeat (first
             | rw [hb8U]
             | rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
                 or_true]) hUNot]),
        by dsimp [c2, c1]
           repeat (first
             | rw [hb8V]
             | rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
                 or_true]) hVNot]),
        by dsimp [c2, c1]
           repeat (first
             | rw [hb8BSq, hbsq'Eq]
             | rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
                 or_true]) hBSqNot]),
        by rw [← hbsq'Eq]; exact le_trans hble' hble, fun i j hi1 hi2 hj1 hj2 ↦ ?_⟩,
      by simp only [μ, hP, c2, rdata_set_regs_self]; omega⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi2) with hlt | hEq
    · rw [← hbsq'Eq]; exact le_trans hble' (hPrev i j hi1 hlt hj1 hj2)
    · subst i
      by_cases hclose : dist (pts[pIdx]'hpPts) (pts[j]'(by omega)) ≤
      dist (pts[u]'huPts) (pts[v]'hvPts)
      · rw [← hbsq'Eq]
        refine hMin' j (by omega) (fun c ↦ ?_) (by omega)
        by_cases hc0 : c.val = 0
        · have hcFin : c = ⟨0, hd⟩ := Fin.ext hc0
          subst hcFin
          simp only [queryBox_zero]
          have h1 : xLo ≤ firstCoord hd (pts[j]'(by omega)) :=
            firstCoord_le_of_le hSort (by omega) (by omega) hj1
          have h2 : firstCoord hd (pts[j]'(by omega)) ≤ xBnd :=
            firstCoord_le_of_le hSort (by omega) (by omega) (by omega)
          have h3 : firstCoord hd (pts[j]'(by omega)) ≤ p0 + rad := by
            have := abs_coord_sub_le_dist (pts[j]'(by omega)) (pts[pIdx]'hpPts) ⟨0, hd⟩
            rw [abs_le, dist_comm] at this
            simp only [p0, firstCoord_eq_coord] at this ⊢
            linarith
          exact ⟨by simpa [firstCoord_eq_coord] using h1, le_min h2 h3⟩
        · simp only [queryBox_of_ne_zero _ _ _ _ hc0]
          have := abs_coord_sub_le_dist (pts[j]'(by omega)) (pts[pIdx]'hpPts) c
          rw [abs_le, dist_comm] at this
          constructor <;> linarith
      · push Not at hclose
        have hsq : dist (pts[u]'huPts) (pts[v]'hvPts) ^ 2 ≤
            dist (pts[pIdx]'hpPts) (pts[j]'(by omega)) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg (le_of_lt hclose) 2
        rw [← hbsq'Eq]; exact le_trans hble' hsq
  obtain ⟨y, hloop, ⟨hFrY, hMemY, pIdx, u₁, v₁, hpIdxY, huY, hvY, huv,
    hPY, hUY, hVY, hBSqY, hbleY, hPrevY⟩, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS r) P μ hbody hPs1
  have ⟨_, hpLe⟩ := hpIdxY
  have ⟨hu1, hu2⟩ := huY
  have ⟨hv1, hv2⟩ := hvY
  have hMidY : y.regs rMid = .inl mid := (hFrY rMid (hIn9NotS ⟨6, by omega⟩)).trans hMidReg
  have hnotlt : ¬ pIdx < mid := fun h ↦ hExit ((holds_tNatLt hPY hMidY).mpr h)
  have hpeq : pIdx = mid := by omega
  subst hpeq
  refine ⟨y, u₁, v₁, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ?_, hFrY, hMemY, huv, hUY, hVY, hBSqY, hbleY, hPrevY⟩
  have hcomb : RExecWithin r
      (mergeScanCode d rPtsBase rRRBase rBoxBase rOutBase rStackBase rBlkL rMid rXLoFix rBound
        rUBest rVBest rBestSq rPIdx rXLo rXHi rRad rOutLen
        rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13)
      x y (1 + (μ s1 * ((qStepBound d pts.length (rrHeight d ε) (packConst d) - 2) + 2) + 2)) :=
    (e1.seq hloop).mono (by omega)
  rw [hμs1] at hcomb
  have hqge : 2 ≤ qStepBound d pts.length (rrHeight d ε) (packConst d) := by
    dsimp [qStepBound]; omega
  exact hcomb.mono (by rw [Nat.sub_add_cancel hqge]; omega)

/-! ### Part 2: Zero-recursion bottom-up closest pair `sliceClosestPairCode` -/

/-- Zero-recursion bottom-up power-of-2 closest-pair solver on a sorted slice `[L, R)` (`35`
registers). Maintains `(rUBest, rVBest, rBestSq)` as a valid pair in `[loS, hiS)` and guarantees on
exit that every distinct pair in `[L, R)` has squared distance `≥ bestSq`. -/
@[expose] def sliceClosestPairCode {r : ℕ} (d : ℕ)
    (rPtsBase rRRBase rBoxBase rOutBase rStackBase rL rR
      rUBest rVBest rBestSq
      rLen rStep rBlkL rMid rXLoFix rBound rPIdx rXLo rXHi rRad rOutLen
      rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13 : Fin r) : RCode r :=
  .seq (rNatSub rLen rR rL)
  (.seq (rConstNat rStep 1)
  (.loop (tNatLt rStep rLen)
    (.seq (rCopy rBlkL rL)
    (.seq (.loop (tNatLt rBlkL rR)
            (.seq (rNatAdd rMid rBlkL rStep)
              (.branch (tNatLt rMid rR)
                (.seq (rNatAdd rS0 rMid rStep)
                (.seq (.branch (tNatLt rR rS0) (rCopy rS0 rR) .skip)
                (.seq (rConstNat rS1 1)
                (.seq (rNatSub rS0 rS0 rS1)
                (.seq (rConstNat rS1 d)
                (.seq (rNatMul rS0 rS1 rS0)
                (.seq (rNatAdd rS0 rPtsBase rS0)
                (.seq (rLoad rBound rS0)
                (.seq (rNatMul rS0 rS1 rMid)
                (.seq (rNatAdd rS0 rPtsBase rS0)
                (.seq (rLoad rXLoFix rS0)
                (.seq (mergeScanCode d rPtsBase rRRBase rBoxBase rOutBase rStackBase
                         rBlkL rMid rXLoFix rBound rUBest rVBest rBestSq
                         rPIdx rXLo rXHi rRad rOutLen
                         rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13)
                  (rNatAdd rBlkL rMid rStep)))))))))))))
                (rCopy rBlkL rR))))
      (rNatAdd rStep rStep rStep)))))

private abbrev sliceInnerBody {r : ℕ} (d : ℕ)
    (rPtsBase rRRBase rBoxBase rOutBase rStackBase rR
      rUBest rVBest rBestSq
      rStep rBlkL rMid rXLoFix rBound rPIdx rXLo rXHi rRad rOutLen
      rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13 : Fin r) : RCode r :=
  .seq (rNatAdd rMid rBlkL rStep)
    (.branch (tNatLt rMid rR)
      (.seq (rNatAdd rS0 rMid rStep)
      (.seq (.branch (tNatLt rR rS0) (rCopy rS0 rR) .skip)
      (.seq (rConstNat rS1 1)
      (.seq (rNatSub rS0 rS0 rS1)
      (.seq (rConstNat rS1 d)
      (.seq (rNatMul rS0 rS1 rS0)
      (.seq (rNatAdd rS0 rPtsBase rS0)
      (.seq (rLoad rBound rS0)
      (.seq (rNatMul rS0 rS1 rMid)
      (.seq (rNatAdd rS0 rPtsBase rS0)
      (.seq (rLoad rXLoFix rS0)
      (.seq (mergeScanCode d rPtsBase rRRBase rBoxBase rOutBase rStackBase
               rBlkL rMid rXLoFix rBound rUBest rVBest rBestSq
               rPIdx rXLo rXHi rRad rOutLen
               rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13)
        (rNatAdd rBlkL rMid rStep)))))))))))))
      (rCopy rBlkL rR))

private abbrev sliceInnerInv {r d : ℕ} (S : List (Fin r))
    (rLen rStep rBlkL rUBest rVBest rBestSq : Fin r)
    (x : RData r) (boxBase loS hiS L R step u v : ℕ) (pts : List (Point d))
    (hRleHi : R ≤ hiS) (hHiLe : hiS ≤ pts.length)
    (hu : loS ≤ u ∧ u < hiS) (hv : loS ≤ v ∧ v < hiS) (stI : RData r) : Prop :=
  (∀ reg, reg ∉ S → stI.regs reg = x.regs reg) ∧
  (∀ a, a < boxBase → stI.mem a = x.mem a) ∧
  stI.regs rLen = .inl (R - L) ∧
  stI.regs rStep = .inl step ∧
  ∃ (blkIdx blkL u' v' : ℕ) (hu' : loS ≤ u' ∧ u' < hiS) (hv' : loS ≤ v' ∧ v' < hiS),
    (R ≤ blkL ∨ blkL = L + blkIdx * (2 * step)) ∧ u' ≠ v' ∧
    stI.regs rBlkL = .inl blkL ∧
    stI.regs rUBest = .inl u' ∧
    stI.regs rVBest = .inl v' ∧
    stI.regs rBestSq = .inr (dist (pts[u']'(by omega)) (pts[v']'(by omega)) ^ 2) ∧
    dist (pts[u']'(by omega)) (pts[v']'(by omega)) ^ 2 ≤
      dist (pts[u]'(by omega)) (pts[v]'(by omega)) ^ 2 ∧
    (∀ k i j, L + k * (2 * step) < min R blkL →
      L + k * (2 * step) ≤ i → (hi : i < min R (L + (k + 1) * (2 * step))) →
      L + k * (2 * step) ≤ j → (hj : j < min R (L + (k + 1) * (2 * step))) → i ≠ j →
      dist (pts[u']'(by omega)) (pts[v']'(by omega)) ^ 2 ≤
        dist (pts[i]'(by omega)) (pts[j]'(by omega)) ^ 2)

private theorem exec_sliceInnerStep {r d : ℕ} (hd : 0 < d)
    {rPtsBase rRRBase rBoxBase rOutBase rStackBase rL rR
      rUBest rVBest rBestSq
      rLen rStep rBlkL rMid rXLoFix rBound rPIdx rXLo rXHi rRad rOutLen
      rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13 : Fin r}
    (hMSub : ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rBlkL, rMid, rXLoFix, rBound,
      rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad, rOutLen,
      rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
        List (Fin r)).Nodup)
    {x stI : RData r} {ptsBase rrBase rrEnd boxBase outBase stackBase loS hiS L R step u v : ℕ}
    {ε : ℝ} {pts : List (Point d)}
    (hSort : pts.Pairwise fun p q ↦ firstCoord hd p < firstCoord hd q)
    (hLoLe : loS ≤ L) (hRleHi : R ≤ hiS) (hHiLe : hiS ≤ pts.length)
    (hu : loS ≤ u ∧ u < hiS) (hv : loS ≤ v ∧ v < hiS) (hStepPos : 1 ≤ step)
    (hPtsReg : x.regs rPtsBase = .inl ptsBase) (hRRReg : x.regs rRRBase = .inl rrBase)
    (hBoxReg : x.regs rBoxBase = .inl boxBase) (hOutReg : x.regs rOutBase = .inl outBase)
    (hStkReg : x.regs rStackBase = .inl stackBase) (hRReg : x.regs rR = .inl R)
    (hPtsAt : PtsAt x.mem ptsBase pts) (hRRAt : RRLayoutAt x.mem rrBase rrEnd pts ε)
    (hDisj1 : ptsBase + d * pts.length ≤ boxBase) (hDisj2 : rrEnd ≤ boxBase)
    (hDisj3 : boxBase + 2 * d ≤ outBase) (hDisj4 : outBase + pts.length + 1 ≤ stackBase)
    (hNotAll : ∀ (k : Fin 16),
      ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR,
        rUBest, rVBest, rBestSq, rLen, rStep, rBlkL, rMid, rXLoFix, rBound] :
          List (Fin r))[k.val]'(by simp) ∉
        ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR,
          rUBest, rVBest, rBestSq, rLen, rStep, rBlkL, rMid, rXLoFix, rBound,
          rPIdx, rXLo, rXHi, rRad, rOutLen,
          rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
            List (Fin r)).eraseIdx k.val)
    (hIn7NotS : ∀ (k : Fin 7),
      ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR] :
        List (Fin r))[k.val]'(by simp) ∉ ([rUBest, rVBest, rBestSq,
          rLen, rStep, rBlkL, rMid, rXLoFix, rBound, rPIdx, rXLo, rXHi, rRad, rOutLen,
          rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
            List (Fin r)))
    (hNotMS : ∀ {reg : Fin r},
      reg ∉ ([rUBest, rVBest, rBestSq,
        rLen, rStep, rBlkL, rMid, rXLoFix, rBound, rPIdx, rXLo, rXHi, rRad, rOutLen,
        rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] : List (Fin r)) →
      reg ∉ ([rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad, rOutLen,
        rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] : List (Fin r)))
    (hS0NotS1 : rS0 ≠ rS1)
    (hS1NotMS : rS1 ∉ ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR,
      rUBest, rVBest, rBestSq, rLen, rStep, rBlkL, rMid, rXLoFix, rBound] : List (Fin r)))
    (hBlkSep : ∀ k i j, L + k * step ≤ i → (hi : i < min R (L + (k + 1) * step)) →
      L + k * step ≤ j → (hj : j < min R (L + (k + 1) * step)) → i ≠ j →
      dist (pts[u]'(by omega)) (pts[v]'(by omega)) ^ 2 ≤
        dist (pts[i]'(by omega)) (pts[j]'(by omega)) ^ 2)
    (hPIn : sliceInnerInv [rUBest, rVBest, rBestSq,
        rLen, rStep, rBlkL, rMid, rXLoFix, rBound, rPIdx, rXLo, rXHi, rRad, rOutLen,
        rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13]
      rLen rStep rBlkL rUBest rVBest rBestSq x boxBase loS hiS L R step u v pts
      hRleHi hHiLe hu hv stI)
    (hHoldI : (realRAMIS r).Holds (tNatLt rBlkL rR) stI) :
    ∃ stI', RExecWithin r
        (sliceInnerBody d rPtsBase rRRBase rBoxBase rOutBase rStackBase rR
          rUBest rVBest rBestSq rStep rBlkL rMid rXLoFix rBound rPIdx rXLo rXHi rRad rOutLen
          rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13) stI stI'
        (step * qStepBound d pts.length (rrHeight d ε) (packConst d) + 26) ∧
      sliceInnerInv [rUBest, rVBest, rBestSq,
          rLen, rStep, rBlkL, rMid, rXLoFix, rBound, rPIdx, rXLo, rXHi, rRad, rOutLen,
          rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13]
        rLen rStep rBlkL rUBest rVBest rBestSq x boxBase loS hiS L R step u v pts
        hRleHi hHiLe hu hv stI' ∧
      (match stI'.regs rBlkL with
        | .inl blkL => (R - blkL + 2 * step - 1) / (2 * step)
        | _ => 0) <
      (match stI.regs rBlkL with
        | .inl blkL => (R - blkL + 2 * step - 1) / (2 * step)
        | _ => 0) := by
  have hPtsNot := hNotAll ⟨0, by omega⟩
  have hRNot := hNotAll ⟨6, by omega⟩
  have hUNot := hNotAll ⟨7, by omega⟩
  have hVNot := hNotAll ⟨8, by omega⟩
  have hBSqNot := hNotAll ⟨9, by omega⟩
  have hLenNot := hNotAll ⟨10, by omega⟩
  have hStepNot := hNotAll ⟨11, by omega⟩
  have hBlkLNot := hNotAll ⟨12, by omega⟩
  have hMidNot := hNotAll ⟨13, by omega⟩
  have hBndNot := hNotAll ⟨15, by omega⟩
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hPtsNot hRNot hUNot hVNot hBSqNot hLenNot hStepNot hBlkLNot
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hMidNot hBndNot
  let S : List (Fin r) := [rUBest, rVBest, rBestSq,
    rLen, rStep, rBlkL, rMid, rXLoFix, rBound, rPIdx, rXLo, rXHi, rRad, rOutLen,
    rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13]
  rcases hPIn with ⟨hFrI, hMemI, hLenI, hStepI, blkIdx, blkL, u', v', hu', hv',
    hblkEq, hu'v', hBlkLI, hUI, hVI, hBSqI, hbleI, hDoneI⟩
  have ⟨hu'1, hu'2⟩ := hu'
  have ⟨hv'1, hv'2⟩ := hv'
  have hRI : stI.regs rR = .inl R := (hFrI rR (hIn7NotS ⟨6, by omega⟩)).trans hRReg
  have hblkLtR : blkL < R := (holds_tNatLt hBlkLI hRI).mp hHoldI
  have hblkForm : blkL = L + blkIdx * (2 * step) := by
    rcases hblkEq with h | h
    · omega
    · exact h
  set mid := blkL + step
  let c1 := stI.set rMid (.inl mid)
  have ec1 : RExecWithin r (rNatAdd rMid rBlkL rStep) stI c1 1 := exec_rNatAdd hBlkLI hStepI
  have hc1R : c1.regs rR = .inl R := by
    dsimp [c1]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
      or_true]) hRNot, hRI]
  have hμ_pos : 0 < (R - blkL + 2 * step - 1) / (2 * step) := by
    have h1 : 2 * step ≤ R - blkL + 2 * step - 1 := by omega
    exact Nat.div_pos h1 (by omega)
  by_cases hmidLt : mid < R
  · have hMidH : (realRAMIS r).Holds (tNatLt rMid rR) c1 :=
      (holds_tNatLt (rdata_set_regs_self _ _ _) hc1R).mpr hmidLt
    set blkR := min R (mid + step)
    have hMidLtR : mid < blkR := by dsimp [blkR]; omega
    let c2 := c1.set rS0 (.inl (mid + step))
    have ec2 : RExecWithin r (rNatAdd rS0 rMid rStep) c1 c2 1 :=
      exec_rNatAdd (rdata_set_regs_self _ _ _)
        (by dsimp [c1]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hStepNot, hStepI])
    let c3 := c2.set rS0 (.inl blkR)
    have hc2R : c2.regs rR = .inl R := by
      dsimp [c2]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
        or_true]) hRNot, hc1R]
    have ec3 : RExecWithin r (.branch (tNatLt rR rS0) (rCopy rS0 rR) .skip) c2 c3 3 := by
      by_cases hlt : R < mid + step
      · have hH : (realRAMIS r).Holds (tNatLt rR rS0) c2 :=
          (holds_tNatLt hc2R (rdata_set_regs_self _ _ _)).mpr hlt
        have hcp : RExecWithin r (rCopy rS0 rR) c2 c3 1 := by
          simpa [c3, blkR, min_eq_left (le_of_lt hlt), hc2R] using exec_rCopy rS0 rR c2
        exact (Cslib.Program.ExecWithin.branch_pos hH hcp).mono (by omega)
      · have hH : ¬ (realRAMIS r).Holds (tNatLt rR rS0) c2 := by
          rw [holds_tNatLt hc2R (rdata_set_regs_self _ _ _)]; exact hlt
        have heq : c2 = c3 := by
          ext j
          · by_cases hj : j = rS0
            · subst hj; simp [c3, c2, blkR, min_eq_right (not_lt.mp hlt)]
            · simp [c3, hj]
          · rfl
        rw [← heq]
        exact (Cslib.Program.ExecWithin.branch_neg hH (.skip (T := 0))).mono (by omega)
    let c4 := c3.set rS1 (.inl 1)
    let c5 := c4.set rS0 (.inl (blkR - 1))
    let c6 := c5.set rS1 (.inl d)
    let c7 := c6.set rS0 (.inl (d * (blkR - 1)))
    let c8 := c7.set rS0 (.inl (ptsBase + d * (blkR - 1)))
    let c9 := c8.set rBound (.inr (firstCoord hd (pts[blkR - 1]'(by omega))))
    let c10 := c9.set rS0 (.inl (d * mid))
    let c11 := c10.set rS0 (.inl (ptsBase + d * mid))
    let c12 := c11.set rXLoFix (.inr (firstCoord hd (pts[mid]'(by omega))))
    have ec4 : RExecWithin r (rConstNat rS1 1) c3 c4 1 := exec_rConstNat rS1 1 c3
    have ec5 : RExecWithin r (rNatSub rS0 rS0 rS1) c4 c5 1 :=
      exec_rNatSub (by dsimp [c4]; rw [rdata_set_regs_of_ne _ hS0NotS1, rdata_set_regs_self])
        (rdata_set_regs_self _ _ _)
    have ec6 : RExecWithin r (rConstNat rS1 d) c5 c6 1 := exec_rConstNat rS1 d c5
    have ec7 : RExecWithin r (rNatMul rS0 rS1 rS0) c6 c7 1 :=
      exec_rNatMul (rdata_set_regs_self _ _ _)
        (by dsimp [c6]; rw [rdata_set_regs_of_ne _ hS0NotS1, rdata_set_regs_self])
    have hPtsI : stI.regs rPtsBase = .inl ptsBase :=
      (hFrI rPtsBase (hIn7NotS ⟨0, by omega⟩)).trans hPtsReg
    have ec8 : RExecWithin r (rNatAdd rS0 rPtsBase rS0) c7 c8 1 :=
      exec_rNatAdd
        (by dsimp [c7, c6, c5, c4, c3, c2, c1]
            repeat (first | rw [hPtsI] | rw [rdata_set_regs_of_not_mem
              (by simp only [List.mem_cons, true_or, or_true]) hPtsNot]))
        (rdata_set_regs_self _ _ _)
    have hPtsAtI : PtsAt stI.mem ptsBase pts := hPtsAt.agree fun a _ ha ↦ hMemI a (by omega)
    have ec9 : RExecWithin r (rLoad rBound rS0) c8 c9 1 := by
      have hm : c8.mem (ptsBase + d * (blkR - 1)) =
          .inr (firstCoord hd (pts[blkR - 1]'(by omega))) := by
        simpa [c8, c7, c6, c5, c4, c3, c2, c1, firstCoord_eq_coord] using
          hPtsAtI (blkR - 1) (by omega) ⟨0, hd⟩
      simpa [c9, hm] using
        exec_rLoad (d := rBound) (a := rS0) (x := c8) (rdata_set_regs_self _ _ _)
    have hc9S1 : c9.regs rS1 = .inl d := by
      dsimp [c9, c8, c7]
      repeat (first
        | rw [rdata_set_regs_self]
        | rw [rdata_set_regs_of_ne _ hS0NotS1.symm]
        | rw [rdata_set_regs_of_ne _ (fun h ↦ hS1NotMS (by simp [h]))])
    have hc9Mid : c9.regs rMid = .inl mid := by
      dsimp [c9, c8, c7, c6, c5, c4, c3, c2]
      repeat (first
        | rw [rdata_set_regs_self]
        | rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hMidNot])
    have ec10 : RExecWithin r (rNatMul rS0 rS1 rMid) c9 c10 1 := exec_rNatMul hc9S1 hc9Mid
    have ec11 : RExecWithin r (rNatAdd rS0 rPtsBase rS0) c10 c11 1 :=
      exec_rNatAdd
        (by dsimp [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
            repeat (first | rw [hPtsI] | rw [rdata_set_regs_of_not_mem
              (by simp only [List.mem_cons, true_or, or_true]) hPtsNot]))
        (rdata_set_regs_self _ _ _)
    have ec12 : RExecWithin r (rLoad rXLoFix rS0) c11 c12 1 := by
      have hm : c11.mem (ptsBase + d * mid) = .inr (firstCoord hd (pts[mid]'(by omega))) := by
        simpa [c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, firstCoord_eq_coord] using
          hPtsAtI mid (by omega) ⟨0, hd⟩
      simpa [c12, hm] using
        exec_rLoad (d := rXLoFix) (a := rS0) (x := c11) (rdata_set_regs_self _ _ _)
    have hc12Reg : ∀ reg, reg ∉ ([rMid, rS0, rS1, rBound, rXLoFix] : List (Fin r)) →
        c12.regs reg = stI.regs reg := fun reg hreg ↦ by
      dsimp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
      repeat rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or, or_true]) hreg]
    have hc12Keep : ∀ {reg : Fin r} {L' : List (Fin r)}, reg ∉ L' →
        ([rMid, rS0, rS1, rBound, rXLoFix] : List (Fin r)) ⊆ L' →
        c12.regs reg = stI.regs reg := fun hnot hsub ↦ hc12Reg _ fun hm ↦ hnot (hsub hm)
    have hc12_c9 : ∀ {reg : Fin r} {L' : List (Fin r)}, reg ∉ L' →
        ([rS0, rXLoFix] : List (Fin r)) ⊆ L' → c12.regs reg = c9.regs reg := fun hnot hsub ↦ by
      have hreg : _ ∉ ([rS0, rXLoFix] : List (Fin r)) := fun hm ↦ hnot (hsub hm)
      dsimp [c12, c11, c10]
      repeat rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or, or_true]) hreg]
    have hc12Fr : ∀ reg, reg ∉ S → c12.regs reg = x.regs reg := fun reg hreg ↦
      (hc12Keep hreg (by simp only [S, List.cons_subset, List.nil_subset, and_true, List.mem_cons,
        true_or, or_true])).trans (hFrI reg hreg)
    have hc12BlkL : c12.regs rBlkL = .inl blkL :=
      (hc12Keep hBlkLNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
        true_or, or_true])).trans hBlkLI
    have hc12Mid : c12.regs rMid = .inl mid :=
      (hc12_c9 hMidNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
        true_or, or_true])).trans hc9Mid
    have hc12Bnd : c12.regs rBound = .inr (firstCoord hd (pts[blkR - 1]'(by omega))) :=
      (hc12_c9 hBndNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
        true_or, or_true])).trans (rdata_set_regs_self _ _ _)
    have hc12U : c12.regs rUBest = .inl u' :=
      (hc12Keep hUNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
        true_or, or_true])).trans hUI
    have hc12V : c12.regs rVBest = .inl v' :=
      (hc12Keep hVNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
        true_or, or_true])).trans hVI
    have hc12BSq : c12.regs rBestSq =
        .inr (dist (pts[u']'(by omega)) (pts[v']'(by omega)) ^ 2) :=
      (hc12Keep hBSqNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
        true_or, or_true])).trans hBSqI
    have hc12Len : c12.regs rLen = .inl (R - L) :=
      (hc12Keep hLenNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
        true_or, or_true])).trans hLenI
    have hc12Step : c12.regs rStep = .inl step :=
      (hc12Keep hStepNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
        true_or, or_true])).trans hStepI
    have hc12XLoFix : c12.regs rXLoFix = .inr (firstCoord hd (pts[mid]'(by omega))) :=
      rdata_set_regs_self _ _ _
    have hc12MemEq : c12.mem = stI.mem := rfl
    clear_value c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
    have hRRc12 : RRLayoutAt c12.mem rrBase rrEnd pts ε := by
      rw [hc12MemEq]
      rcases hRRAt with ⟨h3, ⟨hnil, h0⟩ |
        ⟨hne, rIdx, nb, ab, fl, rT, h1, h2, h2', hnl, hal, hfl, hm, hwf, hperm⟩⟩
      · exact ⟨h3, Or.inl ⟨hnil, (hMemI rrBase (by omega)).trans h0⟩⟩
      · refine ⟨h3, Or.inr ⟨hne, rIdx, nb, ab, fl, rT,
          (hMemI rrBase (by omega)).trans h1, (hMemI (rrBase + 1) (by omega)).trans h2,
          (hMemI (rrBase + 2) (by omega)).trans h2',
          hnl, hal, hfl.agree hnl hal (fun a ha ↦ hMemI a (by omega)), hm, hwf, hperm⟩⟩
    have hSepR : ∀ i j, mid ≤ i → (hi : i < blkR) → mid ≤ j → (hj : j < blkR) → i ≠ j →
        dist (pts[u']'(by omega)) (pts[v']'(by omega)) ^ 2 ≤
          dist (pts[i]'(by omega)) (pts[j]'(by omega)) ^ 2 := by
      intro i j hi1 hi2 hj1 hj2 hij
      have h1 : L + (2 * blkIdx + 1) * step = mid := by dsimp only [mid]; rw [hblkForm]; ring
      have h2 : min R (L + (2 * blkIdx + 1 + 1) * step) = blkR := by
        dsimp only [blkR, mid]; rw [hblkForm]; congr 1; ring
      exact le_trans hbleI (hBlkSep (2 * blkIdx + 1) i j (h1.symm ▸ hi1) (h2.symm ▸ hi2)
        (h1.symm ▸ hj1) (h2.symm ▸ hj2) hij)
    obtain ⟨c13, u'', v'', hu'', hv'', ems, hc13Fr, hc13Mem, hu''v'',
      hc13U, hc13V, hc13BSq, hble'', hCross⟩ :=
      exec_mergeScanCode hd hMSub hSort (by omega) (by omega) hMidLtR (by omega) hHiLe
        ⟨hu'1, hu'2⟩ ⟨hv'1, hv'2⟩ hu'v' hSepR
        ((hc12Fr rPtsBase (hIn7NotS ⟨0, by omega⟩)).trans hPtsReg)
        ((hc12Fr rRRBase (hIn7NotS ⟨1, by omega⟩)).trans hRRReg)
        ((hc12Fr rBoxBase (hIn7NotS ⟨2, by omega⟩)).trans hBoxReg)
        ((hc12Fr rOutBase (hIn7NotS ⟨3, by omega⟩)).trans hOutReg)
        ((hc12Fr rStackBase (hIn7NotS ⟨4, by omega⟩)).trans hStkReg)
        hc12BlkL hc12Mid hc12XLoFix hc12Bnd hc12U hc12V hc12BSq
        (by rw [hc12MemEq]; exact hPtsAtI) hRRc12 hDisj1 hDisj2 hDisj3 hDisj4
    have ⟨hu''1, hu''2⟩ := hu''
    have ⟨hv''1, hv''2⟩ := hv''
    have hc13Keep : ∀ {reg : Fin r} {L' : List (Fin r)}, reg ∉ L' →
        ([rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad, rOutLen,
          rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
            List (Fin r)) ⊆ L' → c13.regs reg = c12.regs reg :=
      fun hnot hsub ↦ hc13Fr _ fun hm ↦ hnot (hsub hm)
    have hc13Mid : c13.regs rMid = .inl mid :=
      (hc13Keep hMidNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
        true_or, or_true])).trans hc12Mid
    have hc13Step : c13.regs rStep = .inl step :=
      (hc13Keep hStepNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
        true_or, or_true])).trans hc12Step
    have hc13Len : c13.regs rLen = .inl (R - L) :=
      (hc13Keep hLenNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
        true_or, or_true])).trans hc12Len
    let c14 := c13.set rBlkL (.inl (mid + step))
    have ec14 : RExecWithin r (rNatAdd rBlkL rMid rStep) c13 c14 1 := exec_rNatAdd hc13Mid hc13Step
    have hstep_sub : mid - blkL = step := by dsimp [mid]; omega
    have hnext_eq : mid + step = L + (blkIdx + 1) * (2 * step) := by
      dsimp only [mid]; rw [hblkForm]; ring
    have eB2 := ec8.seq (ec9.seq (ec10.seq (ec11.seq (ec12.seq (ems.seq ec14)))))
    have eB1 := ec2.seq (ec3.seq (ec4.seq (ec5.seq (ec6.seq (ec7.seq eB2)))))
    refine ⟨c14,
      (ec1.seq (Cslib.Program.ExecWithin.branch_pos hMidH eB1)).mono
        (innerLoop_step_bound hstep_sub),
      ⟨fun reg hreg ↦ by
          dsimp [c14]
          rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or, or_true]) hreg,
            hc13Fr reg (hNotMS hreg), hc12Fr reg hreg],
        fun a ha ↦ (hc13Mem a ha).trans (by rw [hc12MemEq]; exact hMemI a ha),
        by dsimp [c14]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hLenNot, hc13Len],
        by dsimp [c14]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hStepNot, hc13Step],
        blkIdx + 1, mid + step, u'', v'', ⟨hu''1, hu''2⟩, ⟨hv''1, hv''2⟩, Or.inr hnext_eq,
        hu''v'', rdata_set_regs_self _ _ _,
        by dsimp [c14]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hUNot, hc13U],
        by dsimp [c14]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hVNot, hc13V],
        by dsimp [c14]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hBSqNot, hc13BSq],
        le_trans hble'' hbleI, ?_⟩, ?_⟩
    · intro k i j hklt hi1 hi2 hj1 hj2 hij
      by_cases hk_lt : k < blkIdx
      · have hk_old : L + k * (2 * step) < min R blkL := by
          rw [hblkForm] at hblkLtR ⊢
          have : k * (2 * step) < blkIdx * (2 * step) :=
            Nat.mul_lt_mul_of_pos_right hk_lt (by omega)
          omega
        exact le_trans hble'' (hDoneI k i j hk_old hi1 hi2 hj1 hj2 hij)
      · have hk_eq : k = blkIdx := by
          have h1 : k * (2 * step) < (blkIdx + 1) * (2 * step) := by
            have hlt' : L + k * (2 * step) < L + (blkIdx + 1) * (2 * step) := by
              rw [← hnext_eq]; omega
            omega
          have h2 : k < blkIdx + 1 := Nat.lt_of_mul_lt_mul_right h1
          omega
        subst k
        have hiL : blkL ≤ i := by rw [hblkForm]; exact hi1
        have hjL : blkL ≤ j := by rw [hblkForm]; exact hj1
        have hiR : i < blkR := by dsimp only [blkR]; rw [hnext_eq]; exact hi2
        have hjR : j < blkR := by dsimp only [blkR]; rw [hnext_eq]; exact hj2
        by_cases hiM : i < mid <;> by_cases hjM : j < mid
        · have h1 : L + (2 * blkIdx) * step = blkL := by rw [hblkForm]; ring
          have h2 : min R (L + (2 * blkIdx + 1) * step) = mid := by
            dsimp only [mid]; rw [hblkForm]; have : L + (2 * blkIdx + 1) * step =
              L + blkIdx * (2 * step) + step := by ring
            omega
          exact le_trans (le_trans hble'' hbleI)
            (hBlkSep (2 * blkIdx) i j (h1.symm ▸ hiL) (h2.symm ▸ hiM)
              (h1.symm ▸ hjL) (h2.symm ▸ hjM) hij)
        · exact hCross i j hiL hiM (Nat.le_of_not_lt hjM) hjR
        · rw [dist_comm (pts[i]'(by omega)) (pts[j]'(by omega))]
          exact hCross j i hjL hjM (Nat.le_of_not_lt hiM) hiR
        · exact le_trans hble''
            (hSepR i j (Nat.le_of_not_lt hiM) hiR (Nat.le_of_not_lt hjM) hjR hij)
    · simp only [hBlkLI, c14, rdata_set_regs_self]
      by_cases hlt' : mid + step < R
      · have hsub_eq : R - blkL + 2 * step - 1 =
          (R - (mid + step) + 2 * step - 1) + 2 * step := by dsimp only [mid]; omega
        rw [hsub_eq, Nat.add_div_right _ (by omega)]; exact Nat.lt_succ_self _
      · have h0 : R - (mid + step) = 0 := by omega
        rw [h0, zero_add, Nat.div_eq_of_lt (by omega)]; exact hμ_pos
  · have hNMidH : ¬ (realRAMIS r).Holds (tNatLt rMid rR) c1 := by
      rw [holds_tNatLt (rdata_set_regs_self _ _ _) hc1R]; exact hmidLt
    let c2 := c1.set rBlkL (.inl R)
    have ec2 : RExecWithin r (rCopy rBlkL rR) c1 c2 1 := by
      simpa [c2, hc1R] using exec_rCopy rBlkL rR c1
    have hc2Reg : ∀ reg, reg ∉ ([rMid, rBlkL] : List (Fin r)) → c2.regs reg = stI.regs reg :=
      fun reg hreg ↦ by
        dsimp [c2, c1]
        repeat rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or, or_true]) hreg]
    have hc2Keep : ∀ {reg : Fin r} {L' : List (Fin r)}, reg ∉ L' →
        ([rMid, rBlkL] : List (Fin r)) ⊆ L' → c2.regs reg = stI.regs reg :=
      fun hnot hsub ↦ hc2Reg _ fun hm ↦ hnot (hsub hm)
    refine ⟨c2, (ec1.seq (Cslib.Program.ExecWithin.branch_neg hNMidH ec2)).mono (by omega),
      ⟨fun reg hreg ↦ (hc2Keep hreg (by simp only [List.cons_subset, List.nil_subset, and_true,
          List.mem_cons, true_or, or_true])).trans (hFrI reg hreg),
        hMemI,
        (hc2Keep hLenNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
          true_or, or_true])).trans hLenI,
        (hc2Keep hStepNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
          true_or, or_true])).trans hStepI,
        blkIdx, R, u', v', ⟨hu'1, hu'2⟩, ⟨hv'1, hv'2⟩, Or.inl le_rfl, hu'v',
        rdata_set_regs_self _ _ _,
        (hc2Keep hUNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
          true_or, or_true])).trans hUI,
        (hc2Keep hVNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
          true_or, or_true])).trans hVI,
        (hc2Keep hBSqNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
          true_or, or_true])).trans hBSqI,
        hbleI, ?_⟩, ?_⟩
    · intro k i j hklt hi1 hi2 hj1 hj2 hij
      by_cases hk_lt : k < blkIdx
      · have hk_old : L + k * (2 * step) < min R blkL := by
          rw [hblkForm] at hblkLtR ⊢
          have : k * (2 * step) < blkIdx * (2 * step) :=
            Nat.mul_lt_mul_of_pos_right hk_lt (by omega)
          omega
        exact hDoneI k i j hk_old hi1 hi2 hj1 hj2 hij
      · have hk_eq : k = blkIdx := by
          by_contra hne
          have hk_gt : blkIdx + 1 ≤ k := by omega
          have hge : mid ≤ L + k * (2 * step) := by
            dsimp only [mid]; rw [hblkForm]
            have h1 : (blkIdx + 1) * (2 * step) ≤ k * (2 * step) := Nat.mul_le_mul_right _ hk_gt
            have h2 : (blkIdx + 1) * (2 * step) = blkIdx * (2 * step) + 2 * step := by ring
            omega
          omega
        subst k
        have h1 : L + (2 * blkIdx) * step = blkL := by rw [hblkForm]; ring
        have h2 : min R (L + (2 * blkIdx + 1) * step) = R := by
          have : L + (2 * blkIdx + 1) * step = mid := by dsimp only [mid]; rw [hblkForm]; ring
          omega
        have hiL : L + (2 * blkIdx) * step ≤ i := by rw [h1, hblkForm]; exact hi1
        have hjL : L + (2 * blkIdx) * step ≤ j := by rw [h1, hblkForm]; exact hj1
        have hiR : i < min R (L + (2 * blkIdx + 1) * step) :=
          h2.symm ▸ lt_of_lt_of_le hi2 (min_le_left _ _)
        have hjR : j < min R (L + (2 * blkIdx + 1) * step) :=
          h2.symm ▸ lt_of_lt_of_le hj2 (min_le_left _ _)
        exact le_trans hbleI (hBlkSep (2 * blkIdx) i j hiL hiR hjL hjR hij)
    · simp only [hBlkLI, c2, rdata_set_regs_self, Nat.sub_self, zero_add]
      rw [Nat.div_eq_of_lt (by omega)]; exact hμ_pos

theorem exec_sliceClosestPairCode {r d : ℕ} (hd : 0 < d)
    {rPtsBase rRRBase rBoxBase rOutBase rStackBase rL rR
      rUBest rVBest rBestSq
      rLen rStep rBlkL rMid rXLoFix rBound rPIdx rXLo rXHi rRad rOutLen
      rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13 : Fin r}
    (hDistinct : ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR,
      rUBest, rVBest, rBestSq,
      rLen, rStep, rBlkL, rMid, rXLoFix, rBound, rPIdx, rXLo, rXHi, rRad, rOutLen,
      rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
        List (Fin r)).Nodup)
    {x : RData r} {ptsBase rrBase rrEnd boxBase outBase stackBase loS hiS L R u₀ v₀ : ℕ}
    {ε : ℝ} {pts : List (Point d)}
    (hSort : pts.Pairwise fun p q ↦ firstCoord hd p < firstCoord hd q)
    (hLoLe : loS ≤ L) (hLleR : L ≤ R) (hRleHi : R ≤ hiS) (hHiLe : hiS ≤ pts.length)
    (hu₀ : loS ≤ u₀ ∧ u₀ < hiS) (hv₀ : loS ≤ v₀ ∧ v₀ < hiS) (huv₀ : u₀ ≠ v₀)
    (hPtsReg : x.regs rPtsBase = .inl ptsBase)
    (hRRReg : x.regs rRRBase = .inl rrBase)
    (hBoxReg : x.regs rBoxBase = .inl boxBase)
    (hOutReg : x.regs rOutBase = .inl outBase)
    (hStkReg : x.regs rStackBase = .inl stackBase)
    (hLReg : x.regs rL = .inl L)
    (hRReg : x.regs rR = .inl R)
    (hUReg : x.regs rUBest = .inl u₀)
    (hVReg : x.regs rVBest = .inl v₀)
    (hBSqReg : x.regs rBestSq = .inr (dist (pts[u₀]'(by omega)) (pts[v₀]'(by omega)) ^ 2))
    (hPtsAt : PtsAt x.mem ptsBase pts)
    (hRRAt : RRLayoutAt x.mem rrBase rrEnd pts ε)
    (hDisj1 : ptsBase + d * pts.length ≤ boxBase)
    (hDisj2 : rrEnd ≤ boxBase)
    (hDisj3 : boxBase + 2 * d ≤ outBase)
    (hDisj4 : outBase + pts.length + 1 ≤ stackBase) :
    ∃ (y : RData r) (u₁ v₁ : ℕ) (hu₁ : loS ≤ u₁ ∧ u₁ < hiS) (hv₁ : loS ≤ v₁ ∧ v₁ < hiS),
      RExecWithin r
        (sliceClosestPairCode d rPtsBase rRRBase rBoxBase rOutBase rStackBase rL rR
          rUBest rVBest rBestSq
          rLen rStep rBlkL rMid rXLoFix rBound rPIdx rXLo rXHi rRad rOutLen
          rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13)
        x y
        ((Nat.log 2 (R - L) + 1) *
          (2 * (R - L) * (qStepBound d pts.length (rrHeight d ε) (packConst d) + 30) + 10) + 10) ∧
      (∀ reg, reg ∉ ([rUBest, rVBest, rBestSq,
          rLen, rStep, rBlkL, rMid, rXLoFix, rBound, rPIdx, rXLo, rXHi, rRad, rOutLen,
          rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
            List (Fin r)) →
        y.regs reg = x.regs reg) ∧
      (∀ a, a < boxBase → y.mem a = x.mem a) ∧
      u₁ ≠ v₁ ∧
      y.regs rUBest = .inl u₁ ∧
      y.regs rVBest = .inl v₁ ∧
      y.regs rBestSq = .inr (dist (pts[u₁]'(by omega)) (pts[v₁]'(by omega)) ^ 2) ∧
      dist (pts[u₁]'(by omega)) (pts[v₁]'(by omega)) ^ 2 ≤
        dist (pts[u₀]'(by omega)) (pts[v₀]'(by omega)) ^ 2 ∧
      (∀ i j, L ≤ i → (hi : i < R) → L ≤ j → (hj : j < R) → i ≠ j →
        dist (pts[u₁]'(by omega)) (pts[v₁]'(by omega)) ^ 2 ≤
          dist (pts[i]'(by omega)) (pts[j]'(by omega)) ^ 2) := by
  classical
  set Q := qStepBound d pts.length (rrHeight d ε) (packConst d)
  have hMSub : ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rBlkL, rMid, rXLoFix, rBound,
      rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad, rOutLen,
      rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
        List (Fin r)).Nodup :=
    nodup_of_map_getElem hDistinct (n := 35) (by simp)
      ([0, 1, 2, 3, 4, 12, 13, 14, 15, 7, 8, 9, 16, 17, 18, 19, 20,
        21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] : List (Fin 35)) (by decide)
  let S : List (Fin r) := [rUBest, rVBest, rBestSq,
    rLen, rStep, rBlkL, rMid, rXLoFix, rBound, rPIdx, rXLo, rXHi, rRad, rOutLen,
    rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13]
  let MS : List (Fin r) := [rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad, rOutLen,
    rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13]
  have hNotAll : ∀ (k : Fin 16),
      ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR,
        rUBest, rVBest, rBestSq, rLen, rStep, rBlkL, rMid, rXLoFix, rBound] :
          List (Fin r))[k.val]'(by simp) ∉
        ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR,
          rUBest, rVBest, rBestSq, rLen, rStep, rBlkL, rMid, rXLoFix, rBound,
          rPIdx, rXLo, rXHi, rRad, rOutLen,
          rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
            List (Fin r)).eraseIdx k.val := by
    intro k
    have hnot := nodup_not_mem_erase_idx hDistinct ⟨k.val, by simp; omega⟩ rfl
    have heq : ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR,
        rUBest, rVBest, rBestSq, rLen, rStep, rBlkL, rMid, rXLoFix, rBound,
        rPIdx, rXLo, rXHi, rRad, rOutLen,
        rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
          List (Fin r))[k.val]'(by simp; omega) =
        ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR,
          rUBest, rVBest, rBestSq, rLen, rStep, rBlkL, rMid, rXLoFix, rBound] :
            List (Fin r))[k.val]'(by simp) := by
      fin_cases k <;> rfl
    rwa [heq] at hnot
  have hPtsNot := hNotAll ⟨0, by omega⟩
  have hRNot := hNotAll ⟨6, by omega⟩
  have hUNot := hNotAll ⟨7, by omega⟩
  have hVNot := hNotAll ⟨8, by omega⟩
  have hBSqNot := hNotAll ⟨9, by omega⟩
  have hLenNot := hNotAll ⟨10, by omega⟩
  have hStepNot := hNotAll ⟨11, by omega⟩
  have hBlkLNot := hNotAll ⟨12, by omega⟩
  have hMidNot := hNotAll ⟨13, by omega⟩
  have hBndNot := hNotAll ⟨15, by omega⟩
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hPtsNot hRNot hUNot hVNot hBSqNot hLenNot hStepNot hBlkLNot
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hMidNot hBndNot
  have hIn7NotS : ∀ (k : Fin 7),
      ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR] :
        List (Fin r))[k.val]'(by simp) ∉ S := by
    have hnd : (([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR] :
        List (Fin r)) ++ S).Nodup := hDistinct
    intro k hs
    exact (List.nodup_append.mp hnd).2.2 _ (List.getElem_mem _) _ hs rfl
  have hNotMS : ∀ {reg : Fin r}, reg ∉ S → reg ∉ MS := fun hnot hm ↦ hnot (by
    simp only [S, MS, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [true_or, or_true])
  have hS0NotS1 : rS0 ≠ rS1 := by
    have hnot := nodup_not_mem_erase_idx hDistinct ⟨21, by simp⟩ rfl
    simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
      List.getElem_cons_succ] at hnot
    intro heq; apply hnot; simp [heq]
  have hS1NotMS : rS1 ∉ ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR,
      rUBest, rVBest, rBestSq, rLen, rStep, rBlkL, rMid, rXLoFix, rBound] : List (Fin r)) := by
    have hnot := nodup_not_mem_erase_idx hDistinct ⟨22, by simp⟩ rfl
    simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
      List.getElem_cons_succ] at hnot
    intro hm; apply hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> simp
  let BlockSep (step : ℕ) (bsq : ℝ) : Prop :=
    ∀ k i j, L + k * step ≤ i → (hi : i < min R (L + (k + 1) * step)) →
      L + k * step ≤ j → (hj : j < min R (L + (k + 1) * step)) → i ≠ j →
      bsq ≤ dist (pts[i]'(by omega)) (pts[j]'(by omega)) ^ 2
  let POut (st : RData r) : Prop :=
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    (∀ a, a < boxBase → st.mem a = x.mem a) ∧
    st.regs rLen = .inl (R - L) ∧
    ∃ (step u v : ℕ) (hu : loS ≤ u ∧ u < hiS) (hv : loS ≤ v ∧ v < hiS),
      1 ≤ step ∧ u ≠ v ∧
      st.regs rStep = .inl step ∧
      st.regs rUBest = .inl u ∧
      st.regs rVBest = .inl v ∧
      st.regs rBestSq = .inr (dist (pts[u]'(by omega)) (pts[v]'(by omega)) ^ 2) ∧
      dist (pts[u]'(by omega)) (pts[v]'(by omega)) ^ 2 ≤
        dist (pts[u₀]'(by omega)) (pts[v₀]'(by omega)) ^ 2 ∧
      BlockSep step (dist (pts[u]'(by omega)) (pts[v]'(by omega)) ^ 2)
  let μOut (st : RData r) : ℕ :=
    match st.regs rStep with
    | .inl step => if step < R - L then Nat.log 2 (R - L) + 1 - Nat.log 2 step else 0
    | _ => 0
  let s1 := x.set rLen (.inl (R - L))
  let s2 := s1.set rStep (.inl 1)
  have e1 : RExecWithin r (rNatSub rLen rR rL) x s1 1 := exec_rNatSub hRReg hLReg
  have e2 := exec_rConstNat rStep 1 s1
  have hPs2 : POut s2 := by
    refine ⟨fun reg hreg ↦ by
        dsimp [s2, s1]; repeat (first | rw [rdata_set_regs_of_not_mem (by simp only [S,
          List.mem_cons, true_or, or_true]) hreg]),
      fun _ _ ↦ rfl,
      by dsimp [s2]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
        or_true]) hLenNot, rdata_set_regs_self],
      1, u₀, v₀, hu₀, hv₀, le_rfl, huv₀, rdata_set_regs_self _ _ _,
      by dsimp [s2,
        s1]; repeat (first | rw [hUReg] | rw [rdata_set_regs_of_not_mem
          (by simp only [List.mem_cons, true_or, or_true]) hUNot]),
      by dsimp [s2,
        s1]; repeat (first | rw [hVReg] | rw [rdata_set_regs_of_not_mem
          (by simp only [List.mem_cons, true_or, or_true]) hVNot]),
      by dsimp [s2,
        s1]; repeat (first | rw [hBSqReg] | rw [rdata_set_regs_of_not_mem
          (by simp only [List.mem_cons, true_or, or_true]) hBSqNot]),
      le_rfl, fun k i j hi1 hi2 hj1 hj2 hij ↦ by omega⟩
  have hμs2 : μOut s2 ≤ Nat.log 2 (R - L) + 1 := by
    simp only [μOut, s2, rdata_set_regs_self]; split_ifs <;> omega
  have hOuterBody : ∀ st, POut st → (realRAMIS r).Holds (tNatLt rStep rLen) st →
      ∃ st', RExecWithin r
        (.seq (rCopy rBlkL rL)
        (.seq (.loop (tNatLt rBlkL rR)
                (sliceInnerBody d rPtsBase rRRBase rBoxBase rOutBase rStackBase rR
                  rUBest rVBest rBestSq rStep rBlkL rMid rXLoFix rBound rPIdx rXLo rXHi rRad rOutLen
                  rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13))
          (rNatAdd rStep rStep rStep))) st st'
          (2 * (R - L) * (Q + 30) + 8) ∧
        POut st' ∧ μOut st' < μOut st := by
    intro st ⟨hFr, hMem, hLen, step, u, v, hu, hv, hStepPos, huv,
      hStep, hU, hV, hBSq, hble, hBlkSep⟩ hHold
    have ⟨hu1, hu2⟩ := hu
    have ⟨hv1, hv2⟩ := hv
    have hStepLt : step < R - L := (holds_tNatLt hStep hLen).mp hHold
    have hLSt : st.regs rL = .inl L := (hFr rL (hIn7NotS ⟨5, by omega⟩)).trans hLReg
    have hRSt : st.regs rR = .inl R := (hFr rR (hIn7NotS ⟨6, by omega⟩)).trans hRReg
    let m1 := st.set rBlkL (.inl L)
    have em1 : RExecWithin r (rCopy rBlkL rL) st m1 1 := by
      simpa [m1, hLSt] using exec_rCopy rBlkL rL st
    let PIn : RData r → Prop :=
      sliceInnerInv S rLen rStep rBlkL rUBest rVBest rBestSq x boxBase loS hiS L R step u v pts
        hRleHi hHiLe ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    let μIn (stI : RData r) : ℕ :=
      match stI.regs rBlkL with
      | .inl blkL => (R - blkL + 2 * step - 1) / (2 * step)
      | _ => 0
    have hPm1 : PIn m1 := by
      refine ⟨fun reg hreg ↦ by dsimp [m1]; rw [rdata_set_regs_of_not_mem (by simp only [S,
        List.mem_cons, true_or, or_true]) hreg,
        hFr reg hreg],
        hMem,
        by dsimp [m1]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hLenNot, hLen],
        by dsimp [m1]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hStepNot, hStep],
        0, L, u, v, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, Or.inr (by simp), huv, rdata_set_regs_self _ _ _,
        by dsimp [m1]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hUNot, hU],
        by dsimp [m1]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hVNot, hV],
        by dsimp [m1]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hBSqNot, hBSq],
        le_rfl, fun _ _ _ hlt _ _ _ _ _ ↦ by omega⟩
    have hμm1 : μIn m1 = (R - L + 2 * step - 1) / (2 * step) := by simp [μIn, m1]
    have hInnerBody : ∀ stI, PIn stI → (realRAMIS r).Holds (tNatLt rBlkL rR) stI →
        ∃ stI', RExecWithin r
          (sliceInnerBody d rPtsBase rRRBase rBoxBase rOutBase rStackBase rR
            rUBest rVBest rBestSq rStep rBlkL rMid rXLoFix rBound rPIdx rXLo rXHi rRad rOutLen
            rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13)
          stI stI' (step * Q + 26) ∧
          PIn stI' ∧ μIn stI' < μIn stI :=
      fun _ hPIn hHoldI ↦ exec_sliceInnerStep hd hMSub hSort hLoLe hRleHi hHiLe ⟨hu1, hu2⟩
        ⟨hv1, hv2⟩ hStepPos hPtsReg hRRReg hBoxReg hOutReg hStkReg hRReg hPtsAt hRRAt
        hDisj1 hDisj2 hDisj3 hDisj4 hNotAll hIn7NotS hNotMS hS0NotS1 hS1NotMS hBlkSep hPIn hHoldI
    obtain ⟨mEnd, hInLoop, ⟨hFrE, hMemE, hLenE, hStepE, blkIdxE, blkLE, uE, vE, huE, hvE, _,
      huEvE, hBlkLE, hUE, hVE, hBSqE, hbleE, hDoneE⟩, hInExit⟩ :=
      Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS r) PIn μIn hInnerBody hPm1
    clear hInnerBody
    have ⟨huE1, huE2⟩ := huE
    have ⟨hvE1, hvE2⟩ := hvE
    have hRE : mEnd.regs rR = .inl R := (hFrE rR (hIn7NotS ⟨6, by omega⟩)).trans hRReg
    have hBlkGeR : R ≤ blkLE := by
      by_contra hlt; exact hInExit ((holds_tNatLt hBlkLE hRE).mpr (by omega))
    let mFin := mEnd.set rStep (.inl (step + step))
    have eDbl : RExecWithin r (rNatAdd rStep rStep rStep) mEnd mFin 1 := exec_rNatAdd hStepE hStepE
    have hTimeIn : 1 + (μIn m1 * ((step * Q + 26) + 2) + 2) + 1 ≤ 2 * (R - L) * (Q + 30) + 8 :=
      outerLoop_time_bound hStepPos hStepLt hμm1
    refine ⟨mFin, (em1.seq (hInLoop.seq eDbl)).mono (by rw [← Nat.add_assoc]; exact hTimeIn),
      ⟨fun reg hreg ↦ by dsimp [mFin]; rw [rdata_set_regs_of_not_mem (by simp only [S,
        List.mem_cons, true_or, or_true]) hreg,
        hFrE reg hreg],
        hMemE,
        by dsimp [mFin]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hLenNot, hLenE],
        step + step, uE, vE, ⟨huE1, huE2⟩, ⟨hvE1, hvE2⟩, Nat.le_add_right_of_le hStepPos, huEvE,
        rdata_set_regs_self _ _ _,
        by dsimp [mFin]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hUNot, hUE],
        by dsimp [mFin]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hVNot, hVE],
        by dsimp [mFin]; rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
          or_true]) hBSqNot, hBSqE],
        le_trans hbleE hble, fun k i j hi1 hi2 hj1 hj2 hij ↦ ?_⟩, ?_⟩
    · have h2s : step + step = 2 * step := by ring
      rw [h2s] at hi1 hi2 hj1 hj2
      have hmin_eq : min R blkLE = R := min_eq_left hBlkGeR
      have hklt' : L + k * (2 * step) < min R blkLE := by rw [hmin_eq]; omega
      exact hDoneE k i j hklt' hi1 hi2 hj1 hj2 hij
    · simp only [μOut, hStep, mFin, rdata_set_regs_self, ite_eq_left hStepLt]
      have hlog_step : Nat.log 2 step ≤ Nat.log 2 (R - L) := Nat.log_mono_right (le_of_lt hStepLt)
      by_cases hlt2 : step + step < R - L
      · rw [ite_eq_left hlt2]
        have hlog2 : Nat.log 2 (step + step) = Nat.log 2 step + 1 := by
          rw [show step + step = step * 2 by ring, Nat.log_mul_base (by norm_num) (by omega)]
        omega
      · rw [ite_eq_right hlt2]; omega
  obtain ⟨y, hOutLoop, ⟨hFrY, hMemY, hLenY, stepY, u₁, v₁, huY, hvY, _, huv,
    hStepY, hUY, hVY, hBSqY, hbleY, hBlkSepY⟩, hOutExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS r) POut μOut hOuterBody hPs2
  have ⟨hu1, hu2⟩ := huY
  have ⟨hv1, hv2⟩ := hvY
  have hStepGe : R - L ≤ stepY := by
    by_contra hlt; exact hOutExit ((holds_tNatLt hStepY hLenY).mpr (by omega))
  refine ⟨y, u₁, v₁, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ?_, hFrY, hMemY, huv, hUY, hVY, hBSqY, hbleY,
    fun i j hi1 hi2 hj1 hj2 hij ↦ ?_⟩
  · have hcomb : RExecWithin r
        (sliceClosestPairCode d rPtsBase rRRBase rBoxBase rOutBase rStackBase rL rR
          rUBest rVBest rBestSq
          rLen rStep rBlkL rMid rXLoFix rBound rPIdx rXLo rXHi rRad rOutLen
          rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13)
        x y (2 + (μOut s2 * (2 * (R - L) * (Q + 30) + 10) + 2)) := by
      have h0 := (e1.seq (e2.seq hOutLoop))
      have heq : (2 * (R - L) * (Q + 30) + 8) + 2 = 2 * (R - L) * (Q + 30) + 10 := by omega
      rw [heq] at h0
      exact h0.mono (by omega)
    have hmul : μOut s2 * (2 * (R - L) * (Q + 30) + 10) ≤
        (Nat.log 2 (R - L) + 1) * (2 * (R - L) * (Q + 30) + 10) :=
      Nat.mul_le_mul_right _ hμs2
    exact hcomb.mono (by omega)
  · have h1 : L + 0 * stepY = L := by simp
    have h2 : min R (L + (0 + 1) * stepY) = R := by omega
    exact hBlkSepY 0 i j (by omega) (by omega) (by omega) (by omega) hij

end Papers.arxiv_2502_17600
