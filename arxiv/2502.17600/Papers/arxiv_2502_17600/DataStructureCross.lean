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

public import Papers.arxiv_2502_17600.DataStructureMerge

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Cross-Part Box Scanner (`arXiv:2502.17600`, Section 4)

Implements and verifies `crossScanCode` / `exec_crossScanCode`, scanning `pIdx ∈ [L, R)` against
one-sided boxes `[p_1, min(b, p_1 + rad)]` (region `(A)`) or `[max(a, p_1 - rad), p_1]`
(region `(C)`) in `O_{d,ε}((R - L) * n^(ε/2))` Real-RAM steps via the `3 * packConst d` bound.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Part 3: Cross-part scanner `crossScanCode` -/

/-- One-sided box scanner over `[L, R)` (`30` registers):
- When `goRight = true` (region `(A)`), for each `pIdx ∈ [L, R)` queries
  `[p_1, min(bound, p_1 + rad)] × ∏_{c ≥ 1} [p_c - rad, p_c + rad]`.
- When `goRight = false` (region `(C)`), for each `pIdx ∈ [L, R)` queries
  `[max(bound, p_1 - rad), p_1] × ∏_{c ≥ 1} [p_c - rad, p_c + rad]`. -/
@[expose] def crossScanCode {r : ℕ} (goRight : Bool) (d : ℕ)
    (rPtsBase rRRBase rBoxBase rOutBase rStackBase rL rR rBound
      rUBest rVBest rBestSq rPIdx rXLo rXHi rRad rOutLen
      rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13 : Fin r) : RCode r :=
  .seq (rCopy rPIdx rL)
  (.loop (tNatLt rPIdx rR)
    (.seq (rConstNat rS2 d)
    (.seq (rNatMul rS0 rS2 rUBest)
    (.seq (rNatAdd rS0 rPtsBase rS0)
    (.seq (rNatMul rS1 rS2 rVBest)
    (.seq (rNatAdd rS1 rPtsBase rS1)
    (.seq (dLinfDistCode d rS0 rS1 rRad rS2 rS3 rS4 rS5 rS6 rS7 rS8)
    (.seq (rConstNat rS2 d)
    (.seq (rNatMul rS0 rS2 rPIdx)
    (.seq (rNatAdd rS0 rPtsBase rS0)
    (.seq (if goRight then
             .seq (rLoad rXLo rS0)
             (.seq (rRealAdd rXHi rXLo rRad)
               (.branch (tRealLt rBound rXHi) (rCopy rXHi rBound) .skip))
           else
             .seq (rLoad rXHi rS0)
             (.seq (rRealSub rXLo rXHi rRad)
               (.branch (tRealLt rXLo rBound) (rCopy rXLo rBound) .skip)))
    (.seq (queryBoxAndScanCode d rPtsBase rRRBase rBoxBase rOutBase rStackBase
             rPIdx rXLo rXHi rRad rUBest rVBest rBestSq rOutLen
             rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13)
    (.seq (rConstNat rS0 1)
          (rNatAdd rPIdx rPIdx rS0))))))))))))))

private theorem crossScan_step_bound {d n h p r : ℕ} (hr : r ≤ p) :
    1 + (1 + (1 + (1 + (1 + (14 * d + 9 +
      (1 + (1 + (1 + (5 +
        (280 * (2 + 2 * rrBranch n h * h) ^ d + (10 * d + 94) * r + 14 * d + 50 +
          (1 + 1))))))))))) ≤ qStepBound d n h p - 2 := by
  rw [qStepBound_eq]
  have hmul : (10 * d + 94) * r ≤ (10 * d + 94) * p := Nat.mul_le_mul_left _ hr
  omega

theorem exec_crossScanCode {r d : ℕ} (hd : 0 < d) (goRight : Bool)
    {rPtsBase rRRBase rBoxBase rOutBase rStackBase rL rR rBound
      rUBest rVBest rBestSq rPIdx rXLo rXHi rRad rOutLen
      rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13 : Fin r}
    (hDistinct : ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR, rBound,
      rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad, rOutLen,
      rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
        List (Fin r)).Nodup)
    {x : RData r} {ptsBase rrBase rrEnd boxBase outBase stackBase
      loS hiA loC hiS L R u₀ v₀ : ℕ}
    {a b bound ε : ℝ} {pts : List (Point d)}
    (hSort : pts.Pairwise fun p q ↦ firstCoord hd p < firstCoord hd q)
    (hPart : loS ≤ hiA ∧ hiA ≤ loC ∧ loC ≤ hiS ∧ hiS ≤ pts.length)
    (hLR : loS ≤ L ∧ L ≤ R ∧ R ≤ hiS)
    (hBndEq : bound = if goRight then b else a)
    (hSlabSlice : ∀ q (hq : q < pts.length),
      (a ≤ firstCoord hd (pts[q]'hq) ∧ firstCoord hd (pts[q]'hq) ≤ b) ↔ loS ≤ q ∧ q < hiS)
    (hu₀ : loS ≤ u₀ ∧ u₀ < hiS) (hv₀ : loS ≤ v₀ ∧ v₀ < hiS) (huv₀ : u₀ ≠ v₀)
    (hSepA : ∀ i j, loS ≤ i → (hi : i < hiA) → loS ≤ j → (hj : j < hiA) → i ≠ j →
      dist (pts[u₀]'(by omega)) (pts[v₀]'(by omega)) ^ 2 ≤
        dist (pts[i]'(by omega)) (pts[j]'(by omega)) ^ 2)
    (hSepB : ∀ i j, hiA ≤ i → (hi : i < loC) → hiA ≤ j → (hj : j < loC) → i ≠ j →
      dist (pts[u₀]'(by omega)) (pts[v₀]'(by omega)) ^ 2 ≤
        dist (pts[i]'(by omega)) (pts[j]'(by omega)) ^ 2)
    (hSepC : ∀ i j, loC ≤ i → (hi : i < hiS) → loC ≤ j → (hj : j < hiS) → i ≠ j →
      dist (pts[u₀]'(by omega)) (pts[v₀]'(by omega)) ^ 2 ≤
        dist (pts[i]'(by omega)) (pts[j]'(by omega)) ^ 2)
    (hPtsReg : x.regs rPtsBase = .inl ptsBase)
    (hRRReg : x.regs rRRBase = .inl rrBase)
    (hBoxReg : x.regs rBoxBase = .inl boxBase)
    (hOutReg : x.regs rOutBase = .inl outBase)
    (hStkReg : x.regs rStackBase = .inl stackBase)
    (hLReg : x.regs rL = .inl L)
    (hRReg : x.regs rR = .inl R)
    (hBndReg : x.regs rBound = .inr bound)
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
        (crossScanCode goRight d rPtsBase rRRBase rBoxBase rOutBase rStackBase rL rR rBound
          rUBest rVBest rBestSq rPIdx rXLo rXHi rRad rOutLen
          rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13)
        x y ((R - L) * qStepBound d pts.length (rrHeight d ε) (3 * packConst d) + 5) ∧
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
      (∀ i j, L ≤ i → (hi : i < R) → loS ≤ j → (hj : j < hiS) →
        (if goRight then i < j else j < i) →
        dist (pts[u₁]'(by omega)) (pts[v₁]'(by omega)) ^ 2 ≤
          dist (pts[i]'(by omega)) (pts[j]'(by omega)) ^ 2) := by
  classical
  have hNd : pts.Nodup := nodup_of_pairwise_firstCoord_lt hSort
  have hLinfSub : ([rS0, rS1, rRad, rS2, rS3, rS4, rS5, rS6, rS7, rS8] : List (Fin r)).Nodup :=
    nodup_of_map_getElem hDistinct (n := 30) (by simp)
      ([16, 17, 14, 18, 19, 20, 21, 22, 23, 24] : List (Fin 30)) (by decide)
  have hQSub : ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rPIdx, rXLo, rXHi, rRad,
      rUBest, rVBest, rBestSq, rOutLen,
      rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
        List (Fin r)).Nodup :=
    nodup_of_map_getElem hDistinct (n := 30) (by simp)
      ([0, 1, 2, 3, 4, 11, 12, 13, 14, 8, 9, 10, 15,
        16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] : List (Fin 30)) (by decide)
  let S : List (Fin r) := [rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad, rOutLen,
    rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13]
  let LinfS : List (Fin r) := [rRad, rS2, rS3, rS4, rS5, rS6, rS7, rS8]
  let QS : List (Fin r) := [rUBest, rVBest, rBestSq, rOutLen,
    rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13]
  have hNotAll : ∀ (k : Fin 16),
      ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR, rBound,
        rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad,
          rOutLen] : List (Fin r))[k.val]'(by simp) ∉
        ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR, rBound,
          rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad, rOutLen,
          rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
            List (Fin r)).eraseIdx k.val := by
    intro k
    have hnot := nodup_not_mem_erase_idx hDistinct ⟨k.val, by simp; omega⟩ rfl
    have heq : ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR, rBound,
        rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad, rOutLen,
        rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
          List (Fin r))[k.val]'(by simp; omega) =
        ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR, rBound,
          rUBest, rVBest, rBestSq, rPIdx, rXLo, rXHi, rRad, rOutLen] :
            List (Fin r))[k.val]'(by simp) := by
      fin_cases k <;> rfl
    rwa [heq] at hnot
  have hPtsNot := hNotAll ⟨0, by omega⟩
  have hBndNot := hNotAll ⟨7, by omega⟩
  have hUNot := hNotAll ⟨8, by omega⟩
  have hVNot := hNotAll ⟨9, by omega⟩
  have hBSqNot := hNotAll ⟨10, by omega⟩
  have hPNot := hNotAll ⟨11, by omega⟩
  have hXLoNot := hNotAll ⟨12, by omega⟩
  have hXHiNot := hNotAll ⟨13, by omega⟩
  have hRadNot := hNotAll ⟨14, by omega⟩
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hPtsNot hBndNot hUNot hVNot hBSqNot hPNot hXLoNot hXHiNot hRadNot
  have hIn8NotS : ∀ (k : Fin 8),
      ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR, rBound] :
        List (Fin r))[k.val]'(by simp) ∉ S := by
    have hnd : (([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rL, rR, rBound] :
        List (Fin r)) ++ S).Nodup := hDistinct
    intro k hs
    exact (List.nodup_append.mp hnd).2.2 _ (List.getElem_mem _) _ hs rfl
  have hNotLinf : ∀ {reg : Fin r}, reg ∉ S → reg ∉ LinfS := fun hnot hm ↦ hnot (by
    simp only [S, LinfS, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [true_or, or_true])
  have hNotQ : ∀ {reg : Fin r}, reg ∉ S → reg ∉ QS := fun hnot hm ↦ hnot (by
    simp only [S, QS, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [true_or, or_true])
  have ⟨hLoL, hLleR, hRleHi⟩ := hLR
  let P (st : RData r) : Prop :=
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    (∀ a, a < boxBase → st.mem a = x.mem a) ∧
    ∃ (pIdx u v : ℕ) (hu : loS ≤ u ∧ u < hiS) (hv : loS ≤ v ∧ v < hiS) (hpLe : pIdx ≤ R),
      L ≤ pIdx ∧ u ≠ v ∧
      st.regs rPIdx = .inl pIdx ∧
      st.regs rUBest = .inl u ∧
      st.regs rVBest = .inl v ∧
      st.regs rBestSq = .inr (dist (pts[u]'(by omega)) (pts[v]'(by omega)) ^ 2) ∧
      dist (pts[u]'(by omega)) (pts[v]'(by omega)) ^ 2 ≤
        dist (pts[u₀]'(by omega)) (pts[v₀]'(by omega)) ^ 2 ∧
      (∀ i j, L ≤ i → (hi : i < pIdx) → loS ≤ j → (hj : j < hiS) →
        (if goRight then i < j else j < i) →
        dist (pts[u]'(by omega)) (pts[v]'(by omega)) ^ 2 ≤
          dist (pts[i]'(by omega)) (pts[j]'(by omega)) ^ 2)
  let μ (st : RData r) : ℕ :=
    match st.regs rPIdx with
    | .inl pIdx => R - pIdx
    | _ => 0
  let s1 := x.set rPIdx (.inl L)
  have e1 : RExecWithin r (rCopy rPIdx rL) x s1 1 := by
    simpa [s1, hLReg] using exec_rCopy rPIdx rL x
  have hPs1 : P s1 := by
    refine ⟨fun reg hreg ↦ by dsimp [s1]; rw [rdata_set_regs_of_not_mem
      (by simp only [S, List.mem_cons, true_or, or_true]) hreg],
      fun _ _ ↦ rfl, L, u₀, v₀, hu₀, hv₀, hLR.2.1, le_rfl, huv₀,
      rdata_set_regs_self _ _ _,
      by dsimp [s1]; rw [rdata_set_regs_of_not_mem
        (by simp only [List.mem_cons, true_or, or_true]) hUNot, hUReg],
      by dsimp [s1]; rw [rdata_set_regs_of_not_mem
        (by simp only [List.mem_cons, true_or, or_true]) hVNot, hVReg],
      by dsimp [s1]; rw [rdata_set_regs_of_not_mem
        (by simp only [List.mem_cons, true_or, or_true]) hBSqNot, hBSqReg],
      le_rfl, fun _ _ h1 h2 _ _ _ ↦ by omega⟩
  have hμs1 : μ s1 = R - L := by simp [μ, s1]
  have hbody : ∀ st, P st → (realRAMIS r).Holds (tNatLt rPIdx rR) st →
      ∃ st', RExecWithin r
        (.seq (rConstNat rS2 d)
        (.seq (rNatMul rS0 rS2 rUBest)
        (.seq (rNatAdd rS0 rPtsBase rS0)
        (.seq (rNatMul rS1 rS2 rVBest)
        (.seq (rNatAdd rS1 rPtsBase rS1)
        (.seq (dLinfDistCode d rS0 rS1 rRad rS2 rS3 rS4 rS5 rS6 rS7 rS8)
        (.seq (rConstNat rS2 d)
        (.seq (rNatMul rS0 rS2 rPIdx)
        (.seq (rNatAdd rS0 rPtsBase rS0)
        (.seq (if goRight then
                 .seq (rLoad rXLo rS0)
                 (.seq (rRealAdd rXHi rXLo rRad)
                   (.branch (tRealLt rBound rXHi) (rCopy rXHi rBound) .skip))
               else
                 .seq (rLoad rXHi rS0)
                 (.seq (rRealSub rXLo rXHi rRad)
                   (.branch (tRealLt rXLo rBound) (rCopy rXLo rBound) .skip)))
        (.seq (queryBoxAndScanCode d rPtsBase rRRBase rBoxBase rOutBase rStackBase
                 rPIdx rXLo rXHi rRad rUBest rVBest rBestSq rOutLen
                 rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13)
        (.seq (rConstNat rS0 1)
              (rNatAdd rPIdx rPIdx rS0))))))))))))) st st'
          (qStepBound d pts.length (rrHeight d ε) (3 * packConst d) - 2) ∧
        P st' ∧ μ st' < μ st := by
    intro st hPSt hHold
    rcases hPSt with ⟨hFr, hMem, pIdx, u, v, hu, hv, hpLe, hLP, huv,
      hP, hU, hV, hBSq, hble, hPrev⟩
    have ⟨hu1, hu2⟩ := hu
    have ⟨hv1, hv2⟩ := hv
    have hRSt : st.regs rR = .inl R := (hFr rR (hIn8NotS ⟨6, by omega⟩)).trans hRReg
    have hpLt : pIdx < R := (holds_tNatLt hP hRSt).mp hHold
    have hpPts : pIdx < pts.length := by omega
    have huPts : u < pts.length := by omega
    have hvPts : v < pts.length := by omega
    have hPtsSt : st.regs rPtsBase = .inl ptsBase :=
      (hFr rPtsBase (hIn8NotS ⟨0, by omega⟩)).trans hPtsReg
    have hPtsAtSt : PtsAt st.mem ptsBase pts := hPtsAt.agree fun a _ ha ↦ hMem a (by omega)
    let a1 := st.set rS2 (.inl d)
    let a2 := a1.set rS0 (.inl (d * u))
    let a3 := a2.set rS0 (.inl (ptsBase + d * u))
    let a4 := a3.set rS1 (.inl (d * v))
    let a5 := a4.set rS1 (.inl (ptsBase + d * v))
    have ea1 : RExecWithin r (rConstNat rS2 d) st a1 1 := exec_rConstNat rS2 d st
    have ea2 : RExecWithin r (rNatMul rS0 rS2 rUBest) a1 a2 1 :=
      exec_rNatMul (rdata_set_regs_self _ _ _)
        (by dsimp [a1]; rw [rdata_set_regs_of_not_mem
          (by simp only [List.mem_cons, true_or, or_true]) hUNot, hU])
    have ea3 : RExecWithin r (rNatAdd rS0 rPtsBase rS0) a2 a3 1 :=
      exec_rNatAdd
        (by dsimp [a2,
          a1]; repeat (first | rw [hPtsSt] | rw [rdata_set_regs_of_not_mem
            (by simp only [List.mem_cons, true_or, or_true]) hPtsNot]))
        (rdata_set_regs_self _ _ _)
    have ea4 : RExecWithin r (rNatMul rS1 rS2 rVBest) a3 a4 1 :=
      exec_rNatMul
        (by dsimp [a3, a2]; repeat (first
              | rw [rdata_set_regs_self]
              | rw [rdata_set_regs_of_ne _ (by
                have := nodup_not_mem_erase_idx hDistinct ⟨18, by simp⟩ rfl
                simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
                  List.getElem_cons_succ] at this
                intro heq; apply this; simp [heq])]))
        (by dsimp [a3, a2,
          a1]; repeat (first | rw [hV] | rw [rdata_set_regs_of_not_mem
            (by simp only [List.mem_cons, true_or, or_true]) hVNot]))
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
          have := nodup_not_mem_erase_idx hDistinct ⟨16, by simp⟩ rfl
          simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
            List.getElem_cons_succ] at this
          intro heq; apply this; simp [heq])])
    obtain ⟨a6, rad, ea6, ha6Mem, ha6Fr, ha6Rad, hDistLeRad, hRadLeDist⟩ :=
      exec_dLinfDistCode d hLinfSub ha5S0 (rdata_set_regs_self _ _ _)
        (fun c ↦ hPtsAtSt u huPts c) (fun c ↦ hPtsAtSt v hvPts c)
    have ha6FrS : ∀ reg, reg ∉ S → a6.regs reg = x.regs reg := fun reg hreg ↦ by
      rw [ha6Fr reg (hNotLinf hreg)]
      dsimp [a5, a4, a3, a2, a1]
      repeat (first | rw [hFr reg hreg] | rw [rdata_set_regs_of_not_mem
        (by simp only [S, List.mem_cons, true_or, or_true]) hreg])
    have ha6P : a6.regs rPIdx = .inl pIdx := by
      rw [ha6Fr rPIdx (fun hm ↦ hPNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          <;> simp only [true_or, or_true]))]
      dsimp [a5, a4, a3, a2,
        a1]; repeat (first | rw [hP] | rw [rdata_set_regs_of_not_mem
          (by simp only [List.mem_cons, true_or, or_true]) hPNot])
    have ha6U : a6.regs rUBest = .inl u := by
      rw [ha6Fr rUBest (fun hm ↦ hUNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          <;> simp only [true_or, or_true]))]
      dsimp [a5, a4, a3, a2,
        a1]; repeat (first | rw [hU] | rw [rdata_set_regs_of_not_mem
          (by simp only [List.mem_cons, true_or, or_true]) hUNot])
    have ha6V : a6.regs rVBest = .inl v := by
      rw [ha6Fr rVBest (fun hm ↦ hVNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          <;> simp only [true_or, or_true]))]
      dsimp [a5, a4, a3, a2,
        a1]; repeat (first | rw [hV] | rw [rdata_set_regs_of_not_mem
          (by simp only [List.mem_cons, true_or, or_true]) hVNot])
    have ha6BSq : a6.regs rBestSq = .inr (dist (pts[u]'huPts) (pts[v]'hvPts) ^ 2) := by
      rw [ha6Fr rBestSq (fun hm ↦ hBSqNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          <;> simp only [true_or, or_true]))]
      dsimp [a5, a4, a3, a2, a1]
      repeat (first | rw [hBSq] | rw [rdata_set_regs_of_not_mem
        (by simp only [List.mem_cons, true_or, or_true]) hBSqNot])
    let b1 := a6.set rS2 (.inl d)
    let b2 := b1.set rS0 (.inl (d * pIdx))
    let b3 := b2.set rS0 (.inl (ptsBase + d * pIdx))
    have eb1 : RExecWithin r (rConstNat rS2 d) a6 b1 1 := exec_rConstNat rS2 d a6
    have eb2 : RExecWithin r (rNatMul rS0 rS2 rPIdx) b1 b2 1 :=
      exec_rNatMul (rdata_set_regs_self _ _ _)
        (by dsimp [b1]; rw [rdata_set_regs_of_not_mem
          (by simp only [List.mem_cons, true_or, or_true]) hPNot, ha6P])
    have eb3 : RExecWithin r (rNatAdd rS0 rPtsBase rS0) b2 b3 1 :=
      exec_rNatAdd
        (by dsimp [b2, b1]
            repeat (first
              | rw [ha6FrS rPtsBase (hIn8NotS ⟨0, by omega⟩), hPtsReg]
              | rw [rdata_set_regs_of_not_mem
                (by simp only [List.mem_cons, true_or, or_true]) hPtsNot]))
        (rdata_set_regs_self _ _ _)
    set p0 := firstCoord hd (pts[pIdx]'hpPts)
    set xLo := if goRight then p0 else max bound (p0 - rad)
    set xHi := if goRight then min bound (p0 + rad) else p0
    have hSetBoxEnds : ∃ bEnd : RData r,
        RExecWithin r
          (if goRight then
             .seq (rLoad rXLo rS0)
             (.seq (rRealAdd rXHi rXLo rRad)
               (.branch (tRealLt rBound rXHi) (rCopy rXHi rBound) .skip))
           else
             .seq (rLoad rXHi rS0)
             (.seq (rRealSub rXLo rXHi rRad)
               (.branch (tRealLt rXLo rBound) (rCopy rXLo rBound) .skip))) b3 bEnd 5 ∧
        bEnd.mem = a6.mem ∧
        (∀ reg, reg ∉ S → bEnd.regs reg = x.regs reg) ∧
        bEnd.regs rPIdx = .inl pIdx ∧
        bEnd.regs rXLo = .inr xLo ∧
        bEnd.regs rXHi = .inr xHi ∧
        bEnd.regs rRad = .inr rad ∧
        bEnd.regs rUBest = .inl u ∧
        bEnd.regs rVBest = .inl v ∧
        bEnd.regs rBestSq = .inr (dist (pts[u]'huPts) (pts[v]'hvPts) ^ 2) := by
      have hb3MemP : b3.mem (ptsBase + d * pIdx) = .inr p0 := by
        dsimp [b3, b2, b1]; rw [ha6Mem]; dsimp [a5, a4, a3, a2, a1]
        simpa [p0, firstCoord_eq_coord] using hPtsAtSt pIdx hpPts ⟨0, hd⟩
      have hb3Rad : b3.regs rRad = .inr rad := by
        dsimp [b3, b2,
          b1]; repeat (first | rw [ha6Rad] | rw [rdata_set_regs_of_not_mem
            (by simp only [List.mem_cons, true_or, or_true]) hRadNot])
      have hb3Bnd : b3.regs rBound = .inr bound := by
        dsimp [b3, b2, b1]
        repeat (first
          | rw [ha6FrS rBound (hIn8NotS ⟨7, by omega⟩), hBndReg]
          | rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or, or_true]) hBndNot])
      cases goRight with
      | true =>
        simp only [↓reduceIte] at xLo xHi ⊢
        let d1 := b3.set rXLo (.inr p0)
        let d2 := d1.set rXHi (.inr (p0 + rad))
        let d3 := d2.set rXHi (.inr (min bound (p0 + rad)))
        have ed1 : RExecWithin r (rLoad rXLo rS0) b3 d1 1 := by
          simpa [d1, hb3MemP] using
            exec_rLoad (d := rXLo) (a := rS0) (x := b3) (rdata_set_regs_self _ _ _)
        have ed2 : RExecWithin r (rRealAdd rXHi rXLo rRad) d1 d2 1 :=
          exec_rRealAdd (rdata_set_regs_self _ _ _)
            (by dsimp [d1]; rw [rdata_set_regs_of_not_mem
              (by simp only [List.mem_cons, true_or, or_true]) hRadNot, hb3Rad])
        have hd2Bnd : d2.regs rBound = .inr bound := by
          dsimp [d2, d1]
          repeat (first | rw [hb3Bnd] | rw [rdata_set_regs_of_not_mem
            (by simp only [List.mem_cons, true_or, or_true]) hBndNot])
        have ed3 : RExecWithin r
            (.branch (tRealLt rBound rXHi) (rCopy rXHi rBound) .skip) d2 d3 3 := by
          by_cases hlt : bound < p0 + rad
          · have hH : (realRAMIS r).Holds (tRealLt rBound rXHi) d2 :=
              (holds_tRealLt hd2Bnd (rdata_set_regs_self _ _ _)).mpr hlt
            have hcp : RExecWithin r (rCopy rXHi rBound) d2 d3 1 := by
              simpa [d3, min_eq_left (le_of_lt hlt), hd2Bnd] using exec_rCopy rXHi rBound d2
            exact (Cslib.Program.ExecWithin.branch_pos hH hcp).mono (by omega)
          · have hH : ¬ (realRAMIS r).Holds (tRealLt rBound rXHi) d2 := by
              rw [holds_tRealLt hd2Bnd (rdata_set_regs_self _ _ _)]; exact hlt
            have heq : d2 = d3 := by
              ext j
              · by_cases hj : j = rXHi
                · subst hj; simp [d3, d2, min_eq_right (not_lt.mp hlt)]
                · simp [d3, hj]
              · rfl
            rw [← heq]; exact (Cslib.Program.ExecWithin.branch_neg hH (.skip (T :=
              0))).mono (by omega)
        have hd3Reg : ∀ {reg : Fin r} {L' : List (Fin r)}, reg ∉ L' →
            ([rS2, rS0, rXLo, rXHi] : List (Fin r)) ⊆ L' → d3.regs reg = a6.regs reg :=
          fun hnot hsub ↦ by
            have hreg : _ ∉ ([rS2, rS0, rXLo, rXHi] : List (Fin r)) := fun hm ↦ hnot (hsub hm)
            dsimp [d3, d2, d1, b3, b2, b1]
            repeat rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
              or_true]) hreg]
        refine ⟨d3, (ed1.seq (ed2.seq ed3)).mono (by omega), rfl,
          fun reg hreg ↦ (hd3Reg hreg (by simp only [S, List.cons_subset, List.nil_subset,
            and_true, List.mem_cons, true_or, or_true])).trans (ha6FrS reg hreg),
          (hd3Reg hPNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
            true_or, or_true])).trans ha6P,
          by dsimp [d3, d2, xLo]
             repeat (first
               | rw [rdata_set_regs_self]
               | rw [rdata_set_regs_of_not_mem
                 (by simp only [List.mem_cons, true_or, or_true]) hXLoNot]),
          by dsimp [xHi]; exact rdata_set_regs_self _ _ _,
          (hd3Reg hRadNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
            true_or, or_true])).trans ha6Rad,
          (hd3Reg hUNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
            true_or, or_true])).trans ha6U,
          (hd3Reg hVNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
            true_or, or_true])).trans ha6V,
          (hd3Reg hBSqNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
            true_or, or_true])).trans ha6BSq⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at xLo xHi ⊢
        let d1 := b3.set rXHi (.inr p0)
        let d2 := d1.set rXLo (.inr (p0 - rad))
        let d3 := d2.set rXLo (.inr (max bound (p0 - rad)))
        have ed1 : RExecWithin r (rLoad rXHi rS0) b3 d1 1 := by
          simpa [d1, hb3MemP] using
            exec_rLoad (d := rXHi) (a := rS0) (x := b3) (rdata_set_regs_self _ _ _)
        have ed2 : RExecWithin r (rRealSub rXLo rXHi rRad) d1 d2 1 :=
          exec_rRealSub (rdata_set_regs_self _ _ _)
            (by dsimp [d1]; rw [rdata_set_regs_of_not_mem
              (by simp only [List.mem_cons, true_or, or_true]) hRadNot, hb3Rad])
        have hd2Bnd : d2.regs rBound = .inr bound := by
          dsimp [d2, d1]
          repeat (first | rw [hb3Bnd] | rw [rdata_set_regs_of_not_mem
            (by simp only [List.mem_cons, true_or, or_true]) hBndNot])
        have ed3 : RExecWithin r
            (.branch (tRealLt rXLo rBound) (rCopy rXLo rBound) .skip) d2 d3 3 := by
          by_cases hlt : p0 - rad < bound
          · have hH : (realRAMIS r).Holds (tRealLt rXLo rBound) d2 :=
              (holds_tRealLt (rdata_set_regs_self _ _ _) hd2Bnd).mpr hlt
            have hcp : RExecWithin r (rCopy rXLo rBound) d2 d3 1 := by
              simpa [d3, max_eq_left (le_of_lt hlt), hd2Bnd] using exec_rCopy rXLo rBound d2
            exact (Cslib.Program.ExecWithin.branch_pos hH hcp).mono (by omega)
          · have hH : ¬ (realRAMIS r).Holds (tRealLt rXLo rBound) d2 := by
              rw [holds_tRealLt (rdata_set_regs_self _ _ _) hd2Bnd]; exact hlt
            have heq : d2 = d3 := by
              ext j
              · by_cases hj : j = rXLo
                · subst hj; simp [d3, d2, max_eq_right (not_lt.mp hlt)]
                · simp [d3, hj]
              · rfl
            rw [← heq]; exact (Cslib.Program.ExecWithin.branch_neg hH (.skip (T :=
              0))).mono (by omega)
        have hd3Reg : ∀ {reg : Fin r} {L' : List (Fin r)}, reg ∉ L' →
            ([rS2, rS0, rXLo, rXHi] : List (Fin r)) ⊆ L' → d3.regs reg = a6.regs reg :=
          fun hnot hsub ↦ by
            have hreg : _ ∉ ([rS2, rS0, rXLo, rXHi] : List (Fin r)) := fun hm ↦ hnot (hsub hm)
            dsimp [d3, d2, d1, b3, b2, b1]
            repeat rw [rdata_set_regs_of_not_mem (by simp only [List.mem_cons, true_or,
              or_true]) hreg]
        refine ⟨d3, (ed1.seq (ed2.seq ed3)).mono (by omega), rfl,
          fun reg hreg ↦ (hd3Reg hreg (by simp only [S, List.cons_subset, List.nil_subset,
            and_true, List.mem_cons, true_or, or_true])).trans (ha6FrS reg hreg),
          (hd3Reg hPNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
            true_or, or_true])).trans ha6P,
          by dsimp [xLo]; exact rdata_set_regs_self _ _ _,
          by dsimp [d3, d2, xHi]
             repeat (first
               | rw [rdata_set_regs_self]
               | rw [rdata_set_regs_of_not_mem
                 (by simp only [List.mem_cons, true_or, or_true]) hXHiNot]),
          (hd3Reg hRadNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
            true_or, or_true])).trans ha6Rad,
          (hd3Reg hUNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
            true_or, or_true])).trans ha6U,
          (hd3Reg hVNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
            true_or, or_true])).trans ha6V,
          (hd3Reg hBSqNot (by simp only [List.cons_subset, List.nil_subset, and_true, List.mem_cons,
            true_or, or_true])).trans ha6BSq⟩
    rcases hSetBoxEnds with ⟨bEnd, ebEnd, hbEndMem, hbEndFr, hbEndP, hbEndLo, hbEndHi, hbEndRad,
      hbEndU, hbEndV, hbEndBSq⟩
    have hbEndMemOut : ∀ addr, addr < boxBase → bEnd.mem addr = x.mem addr := fun addr haddr ↦ by
      rw [hbEndMem, ha6Mem]; dsimp [a5, a4, a3, a2, a1]; exact hMem addr haddr
    clear_value a1 a2 a3 a4 a5 b1 b2 b3
    have hRRbEnd : RRLayoutAt bEnd.mem rrBase rrEnd pts ε := by
      rcases hRRAt with ⟨h3, ⟨hnil, h0⟩ |
        ⟨hne, rIdx, nb, ab, fl, rT, h1, h2, h2', hnl, hal, hfl, hm, hwf, hperm⟩⟩
      · exact ⟨h3, Or.inl ⟨hnil, (hbEndMemOut rrBase (by omega)).trans h0⟩⟩
      · refine ⟨h3, Or.inr ⟨hne, rIdx, nb, ab, fl, rT,
          (hbEndMemOut rrBase (by omega)).trans h1, (hbEndMemOut (rrBase + 1) (by omega)).trans h2,
          (hbEndMemOut (rrBase + 2) (by omega)).trans h2',
          hnl, hal, hfl.agree hnl hal (fun a ha ↦ hbEndMemOut a (by omega)), hm, hwf, hperm⟩⟩
    obtain ⟨b8, reported, u', v', bsq', eb8, hb8Fr, hb8Mem, hb8U, hb8V, hb8BSq, hble',
      hrepNd, hrepMem, hAtt', hMin'⟩ :=
      exec_queryBoxAndScanCode hd hQSub hpPts
        ((hbEndFr rPtsBase (hIn8NotS ⟨0, by omega⟩)).trans hPtsReg)
        ((hbEndFr rRRBase (hIn8NotS ⟨1, by omega⟩)).trans hRRReg)
        ((hbEndFr rBoxBase (hIn8NotS ⟨2, by omega⟩)).trans hBoxReg)
        ((hbEndFr rOutBase (hIn8NotS ⟨3, by omega⟩)).trans hOutReg)
        ((hbEndFr rStackBase (hIn8NotS ⟨4, by omega⟩)).trans hStkReg)
        hbEndP hbEndLo hbEndHi hbEndRad hbEndU hbEndV hbEndBSq
        (hPtsAt.agree fun addr _ haddr ↦ hbEndMemOut addr (by omega))
        hRRbEnd hDisj1 hDisj2 hDisj3 hDisj4
    have hp0_slab : a ≤ p0 ∧ p0 ≤ b := (hSlabSlice pIdx hpPts).mpr ⟨by omega, by omega⟩
    have hrep_in_slab : ∀ q ∈ reported, loS ≤ q ∧ q < hiS := by
      intro q hq
      rcases (hrepMem q).mp hq with ⟨hqLt, hbox⟩
      have h0 := hbox ⟨0, hd⟩
      simp only [queryBox_zero] at h0
      refine (hSlabSlice q hqLt).mp ?_
      cases goRight with
      | true =>
        dsimp only [xLo, xHi] at h0
        simp only [↓reduceIte] at hBndEq h0
        rw [hBndEq] at h0
        exact ⟨le_trans hp0_slab.1 h0.1, le_trans h0.2 (min_le_left _ _)⟩
      | false =>
        dsimp only [xLo, xHi] at h0
        simp only [Bool.false_eq_true, ↓reduceIte] at hBndEq h0
        rw [hBndEq] at h0
        exact ⟨le_trans (le_max_left _ _) h0.1, le_trans h0.2 hp0_slab.2⟩
    have hrep_card_le : reported.length ≤ 3 * packConst d := by
      set δ := dist (pts[u]'huPts) (pts[v]'hvPts)
      have hδ_pos : 0 < δ := dist_pos.mpr fun heq ↦ huv (Fin.mk.inj
        (List.nodup_iff_injective_getElem.mp hNd (a₁ := ⟨u, huPts⟩) (a₂ := ⟨v, hvPts⟩) heq))
      have hW0 : xHi - xLo ≤ (d : ℝ) * δ := by
        dsimp only [xLo, xHi]
        cases goRight with
        | true =>
          simp only [↓reduceIte]
          have : min bound (p0 + rad) ≤ p0 + rad := min_le_right _ _
          linarith
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have : p0 - rad ≤ max bound (p0 - rad) := le_max_right _ _
          linarith
      let Bq := queryBox (pts[pIdx]'hpPts) xLo xHi rad
      let fSet (A' B' : ℕ) := (Finset.Ico A' B').filter fun i ↦
        ∃ hi : i < pts.length, memBox Bq (pts[i]'hi)
      have hcov : reported.toFinset ⊆ fSet loS hiA ∪ fSet hiA loC ∪ fSet loC hiS := by
        intro q hq
        have hqM := List.mem_toFinset.mp hq
        have hqS := hrep_in_slab q hqM
        have hqB := (hrepMem q).mp hqM
        by_cases h1 : q < hiA
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hqS.1, h1⟩, hqB⟩))
        · by_cases h2 : q < loC
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, h2⟩, hqB⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hqS.2⟩, hqB⟩)
      have hMk : ∀ A' B', (hB' : B' ≤ pts.length) →
          (∀ i j, A' ≤ i → (hi2 : i < B') → A' ≤ j → (hj2 : j < B') → i ≠ j →
            dist (pts[u₀]'(by omega)) (pts[v₀]'(by omega)) ^ 2 ≤
              dist (pts[i]'(by omega)) (pts[j]'(by omega)) ^ 2) →
          (fSet A' B').card ≤ packConst d := fun A' B' hB' hSep' ↦
        card_filter_box_le_packConst hd hNd hB' hδ_pos (B := Bq)
          (fun i j hi1 hi2 hj1 hj2 hij ↦ by
            have hsq := le_trans hble (hSep' i j hi1 hi2 hj1 hj2 hij)
            nlinarith [dist_nonneg (x := pts[i]'(by omega)) (y := pts[j]'(by omega))])
          (by simpa [Bq] using hW0)
          (fun j hj ↦ by simp only [Bq, queryBox_of_ne_zero _ _ _ _ hj]; linarith)
          (fSet A' B') (fun i hi ↦ by
            have hf := Finset.mem_filter.mp hi
            have hI := Finset.mem_Ico.mp hf.1
            exact ⟨hI.1, hI.2, hf.2⟩)
      have hA := hMk loS hiA (by omega) hSepA
      have hB := hMk hiA loC (by omega) hSepB
      have hC := hMk loC hiS (by omega) hSepC
      calc reported.length
          = reported.toFinset.card := (List.toFinset_card_of_nodup hrepNd).symm
        _ ≤ (fSet loS hiA ∪ fSet hiA loC ∪ fSet loC hiS).card := Finset.card_le_card hcov
        _ ≤ (fSet loS hiA ∪ fSet hiA loC).card + (fSet loC hiS).card := Finset.card_union_le _ _
        _ ≤ (fSet loS hiA).card + (fSet hiA loC).card + (fSet loC hiS).card := by
            linarith [Finset.card_union_le (fSet loS hiA) (fSet hiA loC)]
        _ ≤ 3 * packConst d := by omega
    have hu'v' : ∃ (hu'1 : loS ≤ u') (hu'2 : u' < hiS) (hv'1 : loS ≤ v') (hv'2 : v' < hiS),
        u' ≠ v' ∧ bsq' = dist (pts[u']'(by omega)) (pts[v']'(by omega)) ^ 2 := by
      rcases hAtt' with ⟨rfl, rfl, rfl⟩ | ⟨hqLt, hqRep, hne, rfl, rfl⟩
      · exact ⟨hu1, hu2, hv1, hv2, huv, rfl⟩
      · have hqS := hrep_in_slab v' hqRep
        exact ⟨by omega, by omega, hqS.1, hqS.2, Ne.symm hne, rfl⟩
    rcases hu'v' with ⟨hu'1, hu'2, hv'1, hv'2, hu'v'ne, hbsq'Eq⟩
    let c1 := b8.set rS0 (.inl 1)
    let c2 := c1.set rPIdx (.inl (pIdx + 1))
    have ec1 := exec_rConstNat rS0 1 b8
    have hb8P : b8.regs rPIdx = .inl pIdx :=
      (hb8Fr rPIdx (fun hm ↦ hPNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [true_or, or_true]))).trans hbEndP
    have ec2 : RExecWithin r (rNatAdd rPIdx rPIdx rS0) c1 c2 1 :=
      exec_rNatAdd (by dsimp [c1]; rw [rdata_set_regs_of_not_mem
        (by simp only [List.mem_cons, true_or, or_true]) hPNot, hb8P])
        (rdata_set_regs_self _ _ _)
    refine ⟨c2,
      (ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq (ea6.seq (eb1.seq (eb2.seq (eb3.seq
        (ebEnd.seq (eb8.seq (ec1.seq ec2)))))))))))).mono (crossScan_step_bound hrep_card_le),
      ⟨fun reg hreg ↦ by
          dsimp [c2, c1]
          repeat (first
            | rw [hb8Fr reg (hNotQ hreg), hbEndFr reg hreg]
            | rw [rdata_set_regs_of_not_mem
              (by simp only [S, List.mem_cons, true_or, or_true]) hreg]),
        fun addr haddr ↦ (hb8Mem addr haddr).trans (hbEndMemOut addr haddr),
        pIdx + 1, u', v', ⟨hu'1, hu'2⟩, ⟨hv'1, hv'2⟩, hpLt, by omega, hu'v'ne,
        rdata_set_regs_self _ _ _,
        by dsimp [c2,
          c1]; repeat (first | rw [hb8U] | rw [rdata_set_regs_of_not_mem
            (by simp only [List.mem_cons, true_or, or_true]) hUNot]),
        by dsimp [c2,
          c1]; repeat (first | rw [hb8V] | rw [rdata_set_regs_of_not_mem
            (by simp only [List.mem_cons, true_or, or_true]) hVNot]),
        by dsimp [c2, c1]
           repeat (first | rw [hb8BSq, hbsq'Eq] | rw [rdata_set_regs_of_not_mem
             (by simp only [List.mem_cons, true_or, or_true]) hBSqNot]),
        by rw [← hbsq'Eq]; exact le_trans hble' hble, fun i j hi1 hi2 hj1 hj2 hord ↦ ?_⟩,
      by simp only [μ, hP, c2, rdata_set_regs_self]; omega⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi2) with hlt | heq
    · rw [← hbsq'Eq]; exact le_trans hble' (hPrev i j hi1 hlt hj1 hj2 hord)
    · subst i
      by_cases hclose : dist (pts[pIdx]'hpPts) (pts[j]'(by omega)) ≤
        dist (pts[u]'huPts) (pts[v]'hvPts)
      · rw [← hbsq'Eq]
        have hne : j ≠ pIdx := by cases goRight <;> simp at hord <;> omega
        refine hMin' j (by omega) (fun c ↦ ?_) hne
        have hj_slab : a ≤ firstCoord hd (pts[j]'(by omega)) ∧
          firstCoord hd (pts[j]'(by omega)) ≤ b :=
          (hSlabSlice j (by omega)).mpr ⟨hj1, hj2⟩
        by_cases hc0 : c.val = 0
        · have hcFin : c = ⟨0, hd⟩ := Fin.ext hc0
          subst hcFin
          simp only [queryBox_zero]
          have habs := abs_coord_sub_le_dist (pts[j]'(by omega)) (pts[pIdx]'hpPts) ⟨0, hd⟩
          rw [abs_le, dist_comm] at habs
          dsimp only [xLo, xHi]
          cases goRight with
          | true =>
            simp only [↓reduceIte] at hBndEq hord ⊢
            rw [hBndEq]
            have hle : p0 ≤ firstCoord hd (pts[j]'(by omega)) :=
              firstCoord_le_of_le hSort hpPts (by omega) (le_of_lt hord)
            exact ⟨by simpa [firstCoord_eq_coord] using hle,
              le_min (by simpa [firstCoord_eq_coord] using hj_slab.2)
                (by simp only [p0, firstCoord_eq_coord] at habs ⊢; linarith)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hBndEq hord ⊢
            rw [hBndEq]
            have hle : firstCoord hd (pts[j]'(by omega)) ≤ p0 :=
              firstCoord_le_of_le hSort (by omega) hpPts (le_of_lt hord)
            exact ⟨max_le (by simpa [firstCoord_eq_coord] using hj_slab.1)
                (by simp only [p0, firstCoord_eq_coord] at habs ⊢; linarith),
              by simpa [firstCoord_eq_coord] using hle⟩
        · simp only [queryBox_of_ne_zero _ _ _ _ hc0]
          have habs := abs_coord_sub_le_dist (pts[j]'(by omega)) (pts[pIdx]'hpPts) c
          rw [abs_le, dist_comm] at habs
          constructor <;> linarith
      · push Not at hclose
        have hsq : dist (pts[u]'huPts) (pts[v]'hvPts) ^ 2 ≤
            dist (pts[pIdx]'hpPts) (pts[j]'(by omega)) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg (le_of_lt hclose) 2
        rw [← hbsq'Eq]; exact le_trans hble' hsq
  obtain ⟨y, hloop, ⟨hFrY, hMemY, pIdx, u₁, v₁, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hpLe, _, huv,
    hPY, hUY, hVY, hBSqY, hbleY, hPrevY⟩, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS r) P μ hbody hPs1
  have hRY : y.regs rR = .inl R := (hFrY rR (hIn8NotS ⟨6, by omega⟩)).trans hRReg
  have hnotlt : ¬ pIdx < R := fun h ↦ hExit ((holds_tNatLt hPY hRY).mpr h)
  have hpeq : pIdx = R := by omega
  subst hpeq
  refine ⟨y, u₁, v₁, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ?_, hFrY, hMemY, huv, hUY, hVY, hBSqY, hbleY, hPrevY⟩
  have hcomb : RExecWithin r
      (crossScanCode goRight d rPtsBase rRRBase rBoxBase rOutBase rStackBase rL rR rBound
        rUBest rVBest rBestSq rPIdx rXLo rXHi rRad rOutLen
        rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13)
      x y (1 + (μ s1 * ((qStepBound d pts.length (rrHeight d ε) (3 * packConst d) - 2) + 2) + 2)) :=
    (e1.seq hloop).mono (by omega)
  rw [hμs1] at hcomb
  have hqge : 2 ≤ qStepBound d pts.length (rrHeight d ε) (3 * packConst d) := by
    rw [qStepBound_eq]; omega
  exact hcomb.mono (by rw [Nat.sub_add_cancel hqge]; omega)

end Papers.arxiv_2502_17600
