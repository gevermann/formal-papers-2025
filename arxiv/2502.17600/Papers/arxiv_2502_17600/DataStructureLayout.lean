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

public import Papers.arxiv_2502_17600.DataStructureCross
public import Papers.arxiv_2502_17600.ShortestSegment

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical Slab Closest-Pair Data Structure: Layout, Program & Time Bounds (`arXiv:2502.17600`)

Helper module for `DataStructure.lean` providing:
- `sortedPoints`: points of `S` strictly ordered by `firstCoord hd`.
- `dsQueryBCode` / `exec_dsQueryBCode`: read-only Real-RAM subroutine querying `shortestSegmentCode`
  on `(a_i, a_j)` and updating `(r12, r13, r14)` via `segEnds` + `sqDistCode`.
- `verticalSlabCPCode`: complete 40-register vertical-slab closest-pair query program.
- `qStepBound_le_mul_rpow`, `query_time_bound_le`: explicit closed-form `O_{d,ε}(n^(1+ε) / m)`
  time-bound inequalities.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Part 1: Sorted point array `sortedPoints` -/

/-- Points of `S` ordered strictly by `firstCoord hd`, aligned 1-to-1 with `sortedCoords hd S`. -/
noncomputable def sortedPoints {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) : List (Point d) := by
  classical
  exact (sortedCoords hd S).attach.map fun ⟨x, _⟩ ↦
    if h : ∃ p ∈ S, firstCoord hd p = x then h.choose else 0

theorem sortedPoints_length {d : ℕ} (hd : 0 < d) {S : Finset (Point d)}
    (hS : DistinctFirstCoord hd S) :
    (sortedPoints hd S).length = S.card := by
  classical
  simp [sortedPoints, sortedCoords_length hd hS]

theorem sortedPoints_getElem_mem {d : ℕ} (hd : 0 < d) {S : Finset (Point d)}
    {i : ℕ} (hi : i < (sortedPoints hd S).length) :
    (sortedPoints hd S)[i]'hi ∈ S := by
  classical
  have hi' : i < (sortedCoords hd S).length := by simpa [sortedPoints] using hi
  have hx : (sortedCoords hd S)[i]'hi' ∈ sortedCoords hd S := List.getElem_mem hi'
  have hex : ∃ p ∈ S, firstCoord hd p = (sortedCoords hd S)[i]'hi' :=
    (mem_sortedCoords hd).mp hx
  simp only [sortedPoints, List.getElem_map, List.getElem_attach]
  rw [dite_eq_left hex]
  exact hex.choose_spec.1

theorem sortedPoints_getElem_firstCoord {d : ℕ} (hd : 0 < d) {S : Finset (Point d)}
    {i : ℕ} (hi : i < (sortedPoints hd S).length) :
    firstCoord hd ((sortedPoints hd S)[i]'hi) =
      (sortedCoords hd S)[i]'(by simpa [sortedPoints] using hi) := by
  classical
  have hi' : i < (sortedCoords hd S).length := by simpa [sortedPoints] using hi
  have hx : (sortedCoords hd S)[i]'hi' ∈ sortedCoords hd S := List.getElem_mem hi'
  have hex : ∃ p ∈ S, firstCoord hd p = (sortedCoords hd S)[i]'hi' :=
    (mem_sortedCoords hd).mp hx
  simp only [sortedPoints, List.getElem_map, List.getElem_attach]
  rw [dite_eq_left hex]
  exact hex.choose_spec.2

theorem mem_sortedPoints {d : ℕ} (hd : 0 < d) {S : Finset (Point d)}
    (hS : DistinctFirstCoord hd S) {p : Point d} :
    p ∈ sortedPoints hd S ↔ p ∈ S := by
  constructor
  · intro hp
    rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
    exact sortedPoints_getElem_mem hd hi
  · intro hpS
    have hx : firstCoord hd p ∈ sortedCoords hd S := (mem_sortedCoords hd).mpr ⟨p, hpS, rfl⟩
    rcases List.getElem_of_mem hx with ⟨i, hi, hxi⟩
    have hi' : i < (sortedPoints hd S).length := by simpa [sortedPoints] using hi
    have hfc : firstCoord hd ((sortedPoints hd S)[i]'hi') = firstCoord hd p :=
      (sortedPoints_getElem_firstCoord hd hi').trans hxi
    have heq : (sortedPoints hd S)[i]'hi' = p :=
      hS.injOn (sortedPoints_getElem_mem hd hi') hpS hfc
    rw [← heq]
    exact List.getElem_mem hi'

theorem sortedPoints_pairwise_lt {d : ℕ} (hd : 0 < d) {S : Finset (Point d)} :
    (sortedPoints hd S).Pairwise fun p q ↦ firstCoord hd p < firstCoord hd q := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [sortedPoints_getElem_firstCoord hd hi, sortedPoints_getElem_firstCoord hd hj]
  exact sortedCoords_strictMono hd S i j (by simpa [sortedPoints] using hi)
    (by simpa [sortedPoints] using hj) hij

/-! ### Part 2: Read-only middle-slab query subroutine `dsQueryBCode` -/

/-- Read-only 40-register subroutine querying `shortestSegmentCode` on `(a_i, a_j)` (with `i` in
reg 18, `j` in reg 19), loading `hiA = off[i]` into reg 10 and `loC = off[j]` into reg 11, and
updating `(r12, r13, r14)` if `(B)` yields a strictly closer pair. -/
@[expose] def dsQueryBCode (d aBase offBase segEndsBase ssBase : ℕ) : RCode 40 :=
  .seq (rConstNat 15 offBase)
  (.seq (rNatAdd 20 15 18)
  (.seq (rLoad 10 20)
  (.seq (rNatAdd 20 15 19)
  (.seq (rLoad 11 20)
  (.seq (rConstNat 15 aBase)
  (.seq (rNatAdd 20 15 18)
  (.seq (rLoad 16 20)
  (.seq (rNatAdd 20 15 19)
  (.seq (rLoad 17 20)
  (.seq (rConstNat 15 ssBase)
  (.seq (shortestSegmentCode 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29)
  (.seq (rConstNat 15 1)
    (.branch (tNatEq 18 15)
      (.seq (rNatAdd 20 19 19)
      (.seq (rConstNat 15 segEndsBase)
      (.seq (rNatAdd 20 15 20)
      (.seq (rLoad 16 20)
      (.seq (rConstNat 15 1)
      (.seq (rNatAdd 20 20 15)
      (.seq (rLoad 17 20)
      (.seq (rConstNat 15 d)
      (.seq (rNatMul 20 15 16)
      (.seq (rNatMul 21 15 17)
      (.seq (sqDistCode d 20 21 22 23 24 25 26 27 28)
        (.branch (tRealLt 22 14)
          (.seq (rCopy 14 22)
          (.seq (rCopy 12 16)
                (rCopy 13 17)))
          .skip))))))))))))
      .skip)))))))))))))

theorem exec_dsQueryBCode {d m n aBase offBase segEndsBase ssBase iB jB loS hiS u₀ v₀ : ℕ}
    (hd : 0 < d) {x : RData 40} {S : Finset (Point d)} {pts : List (Point d)}
    {aArr : Fin (m + 1) → ℝ} {segs : List (Sym2 (Point d))} {segU segV : ℕ → ℕ}
    (hgp : InGeneralPosition hd S)
    (hpts_len : pts.length = n) (hpts_nd : pts.Nodup)
    (hpts_mem : ∀ p, p ∈ pts ↔ p ∈ S)
    (hsegs_mem : ∀ e, e ∈ segs ↔ e ∈ slabClosestPairsWith hd S m aArr)
    (hsegUV : ∀ idx (hidx : idx < segs.length),
      ∃ (hu : segU idx < pts.length) (hv : segV idx < pts.length),
        segU idx ≠ segV idx ∧ segs[idx]'hidx = s(pts[segU idx]'hu, pts[segV idx]'hv))
    (hiB : iB < jB) (hjB : jB ≤ m)
    (hSlice : loS ≤ (iB * n) / m ∧ (iB * n) / m ≤ (jB * n) / m ∧ (jB * n) / m ≤ hiS ∧ hiS ≤ n)
    (hB_eq : ∀ q (hq : q < pts.length),
      pts[q]'hq ∈ slabPoints hd S (aArr ⟨iB, by omega⟩) (aArr ⟨jB, by omega⟩) ↔
        (iB * n) / m ≤ q ∧ q < (jB * n) / m)
    (hu₀ : loS ≤ u₀ ∧ u₀ < hiS) (hv₀ : loS ≤ v₀ ∧ v₀ < hiS) (huv₀ : u₀ ≠ v₀)
    (hRegI : x.regs 18 = .inl iB) (hRegJ : x.regs 19 = .inl jB)
    (hRegU : x.regs 12 = .inl u₀) (hRegV : x.regs 13 = .inl v₀)
    (hRegBSq : x.regs 14 = .inr (dist (pts[u₀]'(by omega)) (pts[v₀]'(by omega)) ^ 2))
    (hPtsAt : PtsAt x.mem 0 pts)
    (hAMem : ∀ t (ht : t < m + 1), x.mem (aBase + t) = .inr (aArr ⟨t, ht⟩))
    (hOffMem : ∀ t < m + 1, x.mem (offBase + t) = .inl ((t * n) / m))
    (hSegEndMem : ∀ idx < segs.length,
      x.mem (segEndsBase + 2 * idx) = .inl (segU idx) ∧
      x.mem (segEndsBase + 2 * idx + 1) = .inl (segV idx))
    (hSS : SSLayoutAt hd x.mem ssBase segs) :
    ∃ (y : RData 40) (uB vB : ℕ) (huB : loS ≤ uB ∧ uB < hiS) (hvB : loS ≤ vB ∧ vB < hiS),
      RExecWithin 40 (dsQueryBCode d aBase offBase segEndsBase ssBase) x y
        (105 * Nat.log 2 (2 * segs.length + 1) + 10 * d + 205) ∧
      y.mem = x.mem ∧
      (∀ r' : Fin 40, r' ∈ ([0, 1, 3, 4, 5, 6, 7, 8, 9] : List (Fin 40)) →
        y.regs r' = x.regs r') ∧
      y.regs 10 = .inl ((iB * n) / m) ∧
      y.regs 11 = .inl ((jB * n) / m) ∧
      uB ≠ vB ∧
      y.regs 12 = .inl uB ∧
      y.regs 13 = .inl vB ∧
      y.regs 14 = .inr (dist (pts[uB]'(by omega)) (pts[vB]'(by omega)) ^ 2) ∧
      (∀ p' q', (iB * n) / m ≤ p' → (hp' : p' < (jB * n) / m) →
        (iB * n) / m ≤ q' → (hq' : q' < (jB * n) / m) → p' ≠ q' →
        dist (pts[uB]'(by omega)) (pts[vB]'(by omega)) ^ 2 ≤
          dist (pts[p']'(by omega)) (pts[q']'(by omega)) ^ 2) := by
  classical
  have ⟨hloS_hiA, hhiA_loC, hloC_hiS, hhiS_n⟩ := hSlice
  have hiFin : iB < m + 1 := by omega
  have hjFin : jB < m + 1 := by omega
  set hiA := (iB * n) / m
  set loC := (jB * n) / m
  let u1 := x.set 15 (.inl offBase)
  let u2 := u1.set 20 (.inl (offBase + iB))
  let u3 := u2.set 10 (.inl hiA)
  let u4 := u3.set 20 (.inl (offBase + jB))
  let u5 := u4.set 11 (.inl loC)
  let u6 := u5.set 15 (.inl aBase)
  let u7 := u6.set 20 (.inl (aBase + iB))
  let u8 := u7.set 16 (.inr (aArr ⟨iB, hiFin⟩))
  let u9 := u8.set 20 (.inl (aBase + jB))
  let u10 := u9.set 17 (.inr (aArr ⟨jB, hjFin⟩))
  let u11 := u10.set 15 (.inl ssBase)
  have eu1 : RExecWithin 40 (rConstNat 15 offBase) x u1 1 := exec_rConstNat 15 offBase x
  have eu2 : RExecWithin 40 (rNatAdd 20 15 18) u1 u2 1 :=
    exec_rNatAdd (rdata_set_regs_self _ _ _)
      (by dsimp [u1]; rw [rdata_set_regs_of_ne _ (by decide), hRegI])
  have eu3 : RExecWithin 40 (rLoad 10 20) u2 u3 1 := by
    have hm : u2.mem (offBase + iB) = .inl hiA := hOffMem iB hiFin
    simpa [u3, hm] using exec_rLoad (d := (10 : Fin 40)) (a := 20) (x := u2)
      (rdata_set_regs_self _ _ _)
  have eu4 : RExecWithin 40 (rNatAdd 20 15 19) u3 u4 1 :=
    exec_rNatAdd (by dsimp [u3, u2]; rw [rdata_set_regs_of_ne _ (by decide),
      rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
      (by dsimp [u3, u2, u1]; rw [rdata_set_regs_of_ne _ (by decide),
        rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide), hRegJ])
  have eu5 : RExecWithin 40 (rLoad 11 20) u4 u5 1 := by
    have hm : u4.mem (offBase + jB) = .inl loC := hOffMem jB hjFin
    simpa [u5, hm] using exec_rLoad (d := (11 : Fin 40)) (a := 20) (x := u4)
      (rdata_set_regs_self _ _ _)
  have eu6 : RExecWithin 40 (rConstNat 15 aBase) u5 u6 1 := exec_rConstNat 15 aBase u5
  have eu7 : RExecWithin 40 (rNatAdd 20 15 18) u6 u7 1 :=
    exec_rNatAdd (rdata_set_regs_self _ _ _)
      (by dsimp [u6, u5, u4, u3, u2, u1]; repeat (rw [rdata_set_regs_of_ne _ (by decide)])
          exact hRegI)
  have eu8 : RExecWithin 40 (rLoad 16 20) u7 u8 1 := by
    have hm : u7.mem (aBase + iB) = .inr (aArr ⟨iB, hiFin⟩) := hAMem iB hiFin
    simpa [u8, hm] using exec_rLoad (d := (16 : Fin 40)) (a := 20) (x := u7)
      (rdata_set_regs_self _ _ _)
  have eu9 : RExecWithin 40 (rNatAdd 20 15 19) u8 u9 1 :=
    exec_rNatAdd (by dsimp [u8, u7]; rw [rdata_set_regs_of_ne _ (by decide),
      rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
      (by dsimp [u8, u7, u6, u5, u4, u3, u2, u1]; repeat (rw [rdata_set_regs_of_ne _ (by decide)])
          exact hRegJ)
  have eu10 : RExecWithin 40 (rLoad 17 20) u9 u10 1 := by
    have hm : u9.mem (aBase + jB) = .inr (aArr ⟨jB, hjFin⟩) := hAMem jB hjFin
    simpa [u10, hm] using exec_rLoad (d := (17 : Fin 40)) (a := 20) (x := u9)
      (rdata_set_regs_self _ _ _)
  have eu11 : RExecWithin 40 (rConstNat 15 ssBase) u10 u11 1 := exec_rConstNat 15 ssBase u10
  obtain ⟨u12, eSS, hu12Mem, hu12Fr, hu12Res⟩ :=
    exec_shortestSegmentCode hd (r := 40)
      (rSSBase := 15) (rA := 16) (rB := 17) (rFound := 18) (rAns := 19)
      (rXsBase := 20) (rLen := 21) (rVer := 22) (rP := 23) (rPay := 24)
      (rNode := 25) (rMc := 26) (rTmp := 27) (rC := 28) (rIdx := 29)
      (by decide) (x := u11) (ssBase := ssBase)
      (a := aArr ⟨iB, hiFin⟩) (b := aArr ⟨jB, hjFin⟩) (segs := segs)
      (rdata_set_regs_self _ _ _)
      (by dsimp [u11, u10, u9]; repeat (rw [rdata_set_regs_of_ne _ (by decide)])
          exact rdata_set_regs_self _ _ _)
      (by dsimp [u11]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]) hSS
  have hu12Keep : ∀ r' : Fin 40,
      r' ∈ ([0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] : List (Fin 40)) →
      u12.regs r' =
        if r' = 10 then .inl hiA else if r' = 11 then .inl loC else x.regs r' := by
    intro r' hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
      · rw [hu12Fr _ (by decide)]
        dsimp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]
        repeat (first | rw [rdata_set_regs_self] | rw [rdata_set_regs_of_ne _ (by decide)])
  have hu12MemEq : u12.mem = x.mem := hu12Mem
  clear_value u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  let u13 := u12.set 15 (.inl 1)
  have eu13 : RExecWithin 40 (rConstNat 15 1) u12 u13 1 := exec_rConstNat 15 1 u12
  have mkPre : ∀ {tail y T}, RExecWithin 40 tail u13 y T →
      RExecWithin 40
        (.seq (rConstNat 15 offBase) (.seq (rNatAdd 20 15 18) (.seq (rLoad 10 20)
        (.seq (rNatAdd 20 15 19) (.seq (rLoad 11 20) (.seq (rConstNat 15 aBase)
        (.seq (rNatAdd 20 15 18) (.seq (rLoad 16 20) (.seq (rNatAdd 20 15 19)
        (.seq (rLoad 17 20) (.seq (rConstNat 15 ssBase)
        (.seq (shortestSegmentCode 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29)
        (.seq (rConstNat 15 1) tail))))))))))))) x y
        (105 * Nat.log 2 (2 * segs.length + 1) + 177 + T) := fun htail ↦
    (eu1.seq (eu2.seq (eu3.seq (eu4.seq (eu5.seq (eu6.seq (eu7.seq (eu8.seq (eu9.seq
      (eu10.seq (eu11.seq (eSS.seq (eu13.seq htail))))))))))))).mono (by omega)
  rcases hu12Res with ⟨hF0, hNone⟩ | ⟨hF1, segIdx, hsegIdx, hAns, hInSlab, hMinLen⟩
  · have hu13F : u13.regs 18 = .inl 0 := by
      dsimp [u13]; rw [rdata_set_regs_of_ne _ (by decide), hF0]
    have hNF : ¬ (realRAMIS 40).Holds (tNatEq 18 15) u13 := by
      rw [holds_tNatEq hu13F (rdata_set_regs_self _ _ _)]; omega
    refine ⟨u13, u₀, v₀, hu₀, hv₀,
      (mkPre (Cslib.Program.ExecWithin.branch_neg hNF (.skip (T := 0)))).mono (by omega),
      hu12MemEq,
      fun r' hr' ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          · dsimp [u13]; rw [rdata_set_regs_of_ne _ (by decide), hu12Keep _ (by decide)]; rfl,
      by dsimp [u13]; rw [rdata_set_regs_of_ne _ (by decide), hu12Keep 10 (by decide)]; rfl,
      by dsimp [u13]; rw [rdata_set_regs_of_ne _ (by decide), hu12Keep 11 (by decide)]; rfl,
      huv₀,
      by dsimp [u13]; rw [rdata_set_regs_of_ne _ (by decide), hu12Keep 12 (by decide)]; exact hRegU,
      by dsimp [u13]; rw [rdata_set_regs_of_ne _ (by decide), hu12Keep 13 (by decide)]; exact hRegV,
      by dsimp [u13]; rw [rdata_set_regs_of_ne _ (by decide), hu12Keep 14 (by decide)]
         exact hRegBSq,
      fun p' q' hp1 hp2 hq1 hq2 hpq ↦ ?_⟩
    exfalso
    have hcard2 : 2 ≤ (slabPoints hd S (aArr ⟨iB, hiFin⟩) (aArr ⟨jB, hjFin⟩)).card := by
      refine Finset.one_lt_card.mpr ⟨pts[p']'(by omega),
        (hB_eq p' (by omega)).mpr ⟨hp1, hp2⟩,
        pts[q']'(by omega), (hB_eq q' (by omega)).mpr ⟨hq1, hq2⟩, ?_⟩
      intro heq; exact hpq (Fin.mk.inj (List.nodup_iff_injective_getElem.mp hpts_nd
        (a₁ := ⟨p', by omega⟩) (a₂ := ⟨q', by omega⟩) heq))
    obtain ⟨eB, heB⟩ := exists_closestPair?_eq_some
      (hgp.2.subset (slabPoints_subset hd S _ _)) hcard2
    have heB_mem : eB ∈ segs := (hsegs_mem eB).mpr
      ((mem_slabClosestPairsWith hd).mpr ⟨⟨iB, hiFin⟩, ⟨jB, hjFin⟩, hiB,
        (slabClosestPair_eq_some_iff hd).mpr (closestPair?_eq_some_iff.mp heB)⟩)
    rcases closestPair?_eq_some_iff.mp heB with ⟨pB, hpB, qB, hqB, _, rfl, _⟩
    rcases (mem_slabPoints hd).mp hpB with ⟨_, hp1', hp2'⟩
    rcases (mem_slabPoints hd).mp hqB with ⟨_, hq1', hq2'⟩
    exact hNone s(pB, qB) heB_mem
      ⟨by simp [segLeft_mk, le_min_iff, hp1', hq1'],
       by simp [segRight_mk, max_le_iff, hp2', hq2']⟩
  · have hu13F : u13.regs 18 = .inl 1 := by
      dsimp [u13]; rw [rdata_set_regs_of_ne _ (by decide), hF1]
    have hEF : (realRAMIS 40).Holds (tNatEq 18 15) u13 :=
      (holds_tNatEq hu13F (rdata_set_regs_self _ _ _)).mpr rfl
    rcases hsegUV segIdx hsegIdx with ⟨huS, hvS, huvS, hsegEq⟩
    set uS := segU segIdx
    set vS := segV segIdx
    have huS_B : hiA ≤ uS ∧ uS < loC := by
      refine (hB_eq uS huS).mp ((mem_slabPoints hd).mpr
        ⟨(hpts_mem _).mp (List.getElem_mem huS), ?_, ?_⟩)
      · have h1 := hInSlab.1; rw [hsegEq] at h1
        simp only [segLeft_mk] at h1; exact le_trans h1 (min_le_left _ _)
      · have h2 := hInSlab.2; rw [hsegEq] at h2
        simp only [segRight_mk] at h2; exact le_trans (le_max_left _ _) h2
    have hvS_B : hiA ≤ vS ∧ vS < loC := by
      refine (hB_eq vS hvS).mp ((mem_slabPoints hd).mpr
        ⟨(hpts_mem _).mp (List.getElem_mem hvS), ?_, ?_⟩)
      · have h1 := hInSlab.1; rw [hsegEq] at h1
        simp only [segLeft_mk] at h1; exact le_trans h1 (min_le_right _ _)
      · have h2 := hInSlab.2; rw [hsegEq] at h2
        simp only [segRight_mk] at h2; exact le_trans (le_max_right _ _) h2
    have hSegMinB : ∀ p' q', hiA ≤ p' → (hp2 : p' < loC) → hiA ≤ q' → (hq2 : q' < loC) → p' ≠ q' →
        dist (pts[uS]'huS) (pts[vS]'hvS) ^ 2 ≤
          dist (pts[p']'(by omega)) (pts[q']'(by omega)) ^ 2 := by
      intro p' q' hp1 hp2 hq1 hq2 hpq
      have hcard2 : 2 ≤ (slabPoints hd S (aArr ⟨iB, hiFin⟩) (aArr ⟨jB, hjFin⟩)).card := by
        refine Finset.one_lt_card.mpr ⟨pts[p']'(by omega),
          (hB_eq p' (by omega)).mpr ⟨hp1, hp2⟩,
          pts[q']'(by omega), (hB_eq q' (by omega)).mpr ⟨hq1, hq2⟩, ?_⟩
        intro heq; exact hpq (Fin.mk.inj (List.nodup_iff_injective_getElem.mp hpts_nd
          (a₁ := ⟨p', by omega⟩) (a₂ := ⟨q', by omega⟩) heq))
      obtain ⟨eB, heB⟩ := exists_closestPair?_eq_some
        (hgp.2.subset (slabPoints_subset hd S _ _)) hcard2
      have heB_mem : eB ∈ segs := (hsegs_mem eB).mpr
        ((mem_slabClosestPairsWith hd).mpr ⟨⟨iB, hiFin⟩, ⟨jB, hjFin⟩, hiB,
          (slabClosestPair_eq_some_iff hd).mpr (closestPair?_eq_some_iff.mp heB)⟩)
      rcases closestPair?_eq_some_iff.mp heB with ⟨pB, hpB, qB, hqB, _, rfl, hminB⟩
      rcases (mem_slabPoints hd).mp hpB with ⟨_, hp1', hp2'⟩
      rcases (mem_slabPoints hd).mp hqB with ⟨_, hq1', hq2'⟩
      have heB_in : segInSlab hd s(pB, qB) (aArr ⟨iB, hiFin⟩) (aArr ⟨jB, hjFin⟩) :=
        ⟨by simp [segLeft_mk, le_min_iff, hp1', hq1'],
         by simp [segRight_mk, max_le_iff, hp2', hq2']⟩
      have hlen_le := hMinLen s(pB, qB) heB_mem heB_in
      rw [hsegEq] at hlen_le
      simp only [segLen_mk] at hlen_le
      have hle_pq : dist pB qB ≤ dist (pts[p']'(by omega)) (pts[q']'(by omega)) := by
        have hpB' := (hB_eq p' (by omega)).mpr ⟨hp1, hp2⟩
        have hqB' := (hB_eq q' (by omega)).mpr ⟨hq1, hq2⟩
        have hne_pts : pts[p']'(by omega) ≠ pts[q']'(by omega) := fun heq ↦ hpq (Fin.mk.inj
          (List.nodup_iff_injective_getElem.mp hpts_nd
            (a₁ := ⟨p', by omega⟩) (a₂ := ⟨q', by omega⟩) heq))
        by_cases hsame : s(pts[p']'(by omega), pts[q']'(by omega)) = s(pB, qB)
        · rw [Sym2.eq_iff] at hsame
          rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, dist_comm]
        · exact le_of_lt (hminB _ hpB' _ hqB' hne_pts hsame)
      exact pow_le_pow_left₀ dist_nonneg (le_trans hlen_le hle_pq) 2
    let w1 := u13.set 20 (.inl (segIdx + segIdx))
    let w2 := w1.set 15 (.inl segEndsBase)
    let w3 := w2.set 20 (.inl (segEndsBase + (segIdx + segIdx)))
    let w4 := w3.set 16 (.inl uS)
    let w5 := w4.set 15 (.inl 1)
    let w6 := w5.set 20 (.inl (segEndsBase + (segIdx + segIdx) + 1))
    let w7 := w6.set 17 (.inl vS)
    let w8 := w7.set 15 (.inl d)
    let w9 := w8.set 20 (.inl (d * uS))
    let w10 := w9.set 21 (.inl (d * vS))
    have hu13Ans : u13.regs 19 = .inl segIdx := by
      dsimp [u13]; rw [rdata_set_regs_of_ne _ (by decide), hAns]
    have ew1 : RExecWithin 40 (rNatAdd 20 19 19) u13 w1 1 := exec_rNatAdd hu13Ans hu13Ans
    have ew2 : RExecWithin 40 (rConstNat 15 segEndsBase) w1 w2 1 :=
      exec_rConstNat 15 segEndsBase w1
    have ew3 : RExecWithin 40 (rNatAdd 20 15 20) w2 w3 1 :=
      exec_rNatAdd (rdata_set_regs_self _ _ _)
        (by dsimp [w2]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
    have ew4 : RExecWithin 40 (rLoad 16 20) w3 w4 1 := by
      have hm : w3.mem (segEndsBase + (segIdx + segIdx)) = .inl uS := by
        dsimp [w3, w2, w1, u13]; rw [hu12MemEq, show segIdx + segIdx = 2 * segIdx by omega]
        exact (hSegEndMem segIdx hsegIdx).1
      simpa [w4, hm] using exec_rLoad (d := (16 : Fin 40)) (a := 20) (x := w3)
        (rdata_set_regs_self _ _ _)
    have ew5 : RExecWithin 40 (rConstNat 15 1) w4 w5 1 := exec_rConstNat 15 1 w4
    have ew6 : RExecWithin 40 (rNatAdd 20 20 15) w5 w6 1 :=
      exec_rNatAdd (by dsimp [w5, w4]; rw [rdata_set_regs_of_ne _ (by decide),
        rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
        (rdata_set_regs_self _ _ _)
    have ew7 : RExecWithin 40 (rLoad 17 20) w6 w7 1 := by
      have hm : w6.mem (segEndsBase + (segIdx + segIdx) + 1) = .inl vS := by
        dsimp [w6, w5, w4, w3, w2, w1, u13]
        rw [hu12MemEq, show segIdx + segIdx = 2 * segIdx by omega]
        exact (hSegEndMem segIdx hsegIdx).2
      simpa [w7, hm] using exec_rLoad (d := (17 : Fin 40)) (a := 20) (x := w6)
        (rdata_set_regs_self _ _ _)
    have ew8 : RExecWithin 40 (rConstNat 15 d) w7 w8 1 := exec_rConstNat 15 d w7
    have ew9 : RExecWithin 40 (rNatMul 20 15 16) w8 w9 1 :=
      exec_rNatMul (rdata_set_regs_self _ _ _)
        (by dsimp [w8, w7, w6, w5]; repeat (rw [rdata_set_regs_of_ne _ (by decide)])
            exact rdata_set_regs_self _ _ _)
    have ew10 : RExecWithin 40 (rNatMul 21 15 17) w9 w10 1 :=
      exec_rNatMul (by dsimp [w9]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
        (by dsimp [w9, w8]; rw [rdata_set_regs_of_ne _ (by decide),
          rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
    obtain ⟨w11, ew11, hw11Mem, hw11Fr, hw11Dist⟩ :=
      exec_sqDistCode d (r := 40)
        (rP := 20) (rQ := 21) (rAcc := 22) (rIdx := 23) (rLim := 24)
        (rOne := 25) (rA := 26) (rB := 27) (rT := 28) (by decide)
        (x := w10) (addrP := d * uS) (addrQ := d * vS) (p := pts[uS]'huS) (q := pts[vS]'hvS)
        (by dsimp [w10]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
        (rdata_set_regs_self _ _ _)
        (fun c ↦ by dsimp [w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, u13]
                    rw [hu12MemEq]; simpa [Nat.mul_comm] using hPtsAt uS huS c)
        (fun c ↦ by dsimp [w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, u13]
                    rw [hu12MemEq]; simpa [Nat.mul_comm] using hPtsAt vS hvS c)
    have hw11MemEq : w11.mem = x.mem := hw11Mem.trans hu12MemEq
    have hw11Keep : ∀ r' : Fin 40,
        r' ∈ ([0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] : List (Fin 40)) →
        w11.regs r' = u12.regs r' := by
      intro r' hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;>
        · rw [hw11Fr _ (by decide)]
          dsimp [w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, u13]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
    have hw11BSq : w11.regs 14 =
        .inr (dist (pts[u₀]'(by omega)) (pts[v₀]'(by omega)) ^ 2) := by
      rw [hw11Keep 14 (by decide), hu12Keep 14 (by decide)]; exact hRegBSq
    by_cases hltB : dist (pts[uS]'huS) (pts[vS]'hvS) ^ 2 <
        dist (pts[u₀]'(by omega)) (pts[v₀]'(by omega)) ^ 2
    · have hLtH : (realRAMIS 40).Holds (tRealLt 22 14) w11 :=
        (holds_tRealLt hw11Dist hw11BSq).mpr hltB
      let w12 := w11.set 14 (.inr (dist (pts[uS]'huS) (pts[vS]'hvS) ^ 2))
      let w13 := w12.set 12 (.inl uS)
      let w14 := w13.set 13 (.inl vS)
      have ew12 : RExecWithin 40 (rCopy 14 22) w11 w12 1 := by
        simpa [w12, hw11Dist] using exec_rCopy (r := 40) 14 22 w11
      have ew13 : RExecWithin 40 (rCopy 12 16) w12 w13 1 := by
        have h16 : w12.regs 16 = .inl uS := by
          dsimp [w12]; rw [rdata_set_regs_of_ne _ (by decide), hw11Fr 16 (by decide)]
          dsimp [w10, w9, w8, w7, w6, w5, w4]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact rdata_set_regs_self _ _ _
        simpa [w13, h16] using exec_rCopy (r := 40) 12 16 w12
      have ew14 : RExecWithin 40 (rCopy 13 17) w13 w14 1 := by
        have h17 : w13.regs 17 = .inl vS := by
          dsimp [w13, w12]; rw [rdata_set_regs_of_ne _ (by decide),
            rdata_set_regs_of_ne _ (by decide), hw11Fr 17 (by decide)]
          dsimp [w10, w9, w8, w7]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact rdata_set_regs_self _ _ _
        simpa [w14, h17] using exec_rCopy (r := 40) 13 17 w13
      refine ⟨w14, uS, vS, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        (mkPre (Cslib.Program.ExecWithin.branch_pos hEF
          (ew1.seq (ew2.seq (ew3.seq (ew4.seq (ew5.seq (ew6.seq (ew7.seq (ew8.seq (ew9.seq
            (ew10.seq (ew11.seq (Cslib.Program.ExecWithin.branch_pos hLtH
              (ew12.seq (ew13.seq ew14)))))))))))))))).mono (by omega),
        hw11MemEq,
        fun r' hr' ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            · dsimp [w14, w13, w12]; repeat (rw [rdata_set_regs_of_ne _ (by decide)])
              rw [hw11Keep _ (by decide), hu12Keep _ (by decide)]; rfl,
        by dsimp [w14, w13, w12]; repeat (rw [rdata_set_regs_of_ne _ (by decide)])
           rw [hw11Keep 10 (by decide), hu12Keep 10 (by decide)]; rfl,
        by dsimp [w14, w13, w12]; repeat (rw [rdata_set_regs_of_ne _ (by decide)])
           rw [hw11Keep 11 (by decide), hu12Keep 11 (by decide)]; rfl,
        huvS,
        by dsimp [w14]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self],
        rdata_set_regs_self _ _ _,
        by dsimp [w14, w13]; rw [rdata_set_regs_of_ne _ (by decide),
          rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self],
        hSegMinB⟩
    · have hNLtH : ¬ (realRAMIS 40).Holds (tRealLt 22 14) w11 := by
        rw [holds_tRealLt hw11Dist hw11BSq]; exact hltB
      refine ⟨w11, u₀, v₀, hu₀, hv₀,
        (mkPre (Cslib.Program.ExecWithin.branch_pos hEF
          (ew1.seq (ew2.seq (ew3.seq (ew4.seq (ew5.seq (ew6.seq (ew7.seq (ew8.seq (ew9.seq
            (ew10.seq (ew11.seq
              (Cslib.Program.ExecWithin.branch_neg hNLtH (.skip (T := 0)))))))))))))))).mono
          (by omega),
        hw11MemEq,
        fun r' hr' ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            · rw [hw11Keep _ (by decide), hu12Keep _ (by decide)]; rfl,
        by rw [hw11Keep 10 (by decide), hu12Keep 10 (by decide)]; rfl,
        by rw [hw11Keep 11 (by decide), hu12Keep 11 (by decide)]; rfl,
        huv₀,
        by rw [hw11Keep 12 (by decide), hu12Keep 12 (by decide)]; exact hRegU,
        by rw [hw11Keep 13 (by decide), hu12Keep 13 (by decide)]; exact hRegV,
        hw11BSq,
        fun p' q' hp1 hp2 hq1 hq2 hpq ↦
          le_trans (not_lt.mp hltB) (hSegMinB p' q' hp1 hp2 hq1 hq2 hpq)⟩

/-! ### Part 3: Complete 40-register vertical-slab closest-pair query program -/

/-- Complete 40-register Real-RAM program for vertical-slab closest-pair queries
(**Theorem `thm:main2`**, `main.tex:955-1053`). -/
@[expose] def verticalSlabCPCode (d n m x1Base aBase offBase segEndsBase rrBase ssBase
    ansBase boxBase outBase stackBase : ℕ) : RCode 40 :=
  .seq (rConstNat 3 0)
  (.seq (rConstNat 4 rrBase)
  (.seq (rConstNat 5 boxBase)
  (.seq (rConstNat 6 outBase)
  (.seq (rConstNat 7 stackBase)
  (.seq (rConstNat 15 x1Base)
  (.seq (rConstNat 16 n)
  (.seq (binSearchCode false 15 16 0 8 20 21 22 23)
  (.seq (binSearchCode true 15 16 1 9 20 21 22 23)
  (.seq (rNatSub 15 9 8)
  (.seq (rConstNat 16 2)
  (.branch (tNatLt 15 16)
    (rConstNat 2 0)
    (.seq (rCopy 12 8)
    (.seq (rConstNat 15 1)
    (.seq (rNatAdd 13 8 15)
    (.seq (rConstNat 15 d)
    (.seq (rNatMul 20 15 12)
    (.seq (rNatMul 21 15 13)
    (.seq (sqDistCode d 20 21 14 22 23 24 25 26 27)
    (.seq (rConstNat 15 aBase)
    (.seq (rConstNat 16 (m + 1))
    (.seq (binSearchCode false 15 16 0 18 20 21 22 23)
    (.seq (binSearchCode true 15 16 1 19 20 21 22 23)
    (.seq (rConstNat 15 1)
    (.seq (rNatSub 19 19 15)
    (.seq (.branch (tNatLt 18 19)
            (.seq (dsQueryBCode d aBase offBase segEndsBase ssBase)
            (.seq (sliceClosestPairCode d 3 4 5 6 7 8 10 12 13 14
                     15 16 17 18 19 20 21 22 23 24 25
                     26 27 28 29 30 31 32 33 34 35 36 37 38 39)
            (.seq (sliceClosestPairCode d 3 4 5 6 7 11 9 12 13 14
                     15 16 17 18 19 20 21 22 23 24 25
                     26 27 28 29 30 31 32 33 34 35 36 37 38 39)
            (.seq (crossScanCode true d 3 4 5 6 7 8 10 1 12 13 14
                     15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33)
                  (crossScanCode false d 3 4 5 6 7 11 9 0 12 13 14
                     15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33)))))
            (sliceClosestPairCode d 3 4 5 6 7 8 9 12 13 14
               15 16 17 18 19 20 21 22 23 24 25
               26 27 28 29 30 31 32 33 34 35 36 37 38 39))
    (.seq (rConstNat 15 ansBase)
    (.seq (rStore 15 12)
    (.seq (rConstNat 16 1)
    (.seq (rNatAdd 15 15 16)
    (.seq (rStore 15 13)
          (rConstNat 2 1)))))))))))))))))))))))))))))))

/-! ### Part 4: Closed-form query time bounds -/

/-- Upper bound on `qStepBound` at parameter `ε / 2` in terms of `n^(ε / 2)`. -/
theorem qStepBound_le_mul_rpow {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    {n M : ℕ} (hn : 1 ≤ n) :
    ((qStepBound d n (rrHeight d (ε / 2)) M + 30 : ℕ) : ℝ) ≤
      (((280 * (6 * rrHeight d (ε / 2)) ^ d + (10 * d + 94) * M + 28 * d + 120 : ℕ) : ℝ)) *
        (n : ℝ) ^ (ε / 2) := by
  set h := rrHeight d (ε / 2)
  set b := rrBranch n h
  have hh : 1 ≤ h := rrHeight_pos d (ε / 2)
  have hb : 2 ≤ b := rrBranch_ge_two n h
  have hε2 : 0 < ε / 2 := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 2) :=
    Real.one_le_rpow (by exact_mod_cast hn) (le_of_lt hε2)
  have hbase : 2 + 2 * b * h ≤ 3 * b * h := by nlinarith
  have hpow1 : (2 + 2 * b * h) ^ d ≤ (3 * h) ^ d * b ^ d := by
    calc (2 + 2 * b * h) ^ d ≤ (3 * b * h) ^ d := Nat.pow_le_pow_left hbase d
      _ = (3 * h * b) ^ d := by ring_nf
      _ = (3 * h) ^ d * b ^ d := Nat.mul_pow (3 * h) b d
  have hbdR : (b : ℝ) ^ d ≤ (2 : ℝ) ^ d * (n : ℝ) ^ (ε / 2) := rrBranch_pow_le hε2 hn
  have hpowR : ((2 + 2 * b * h : ℕ) : ℝ) ^ d ≤ ((6 * h : ℕ) : ℝ) ^ d * (n : ℝ) ^ (ε / 2) := by
    have h1 : ((2 + 2 * b * h : ℕ) : ℝ) ^ d ≤ ((3 * h : ℕ) : ℝ) ^ d * (b : ℝ) ^ d := by
      exact_mod_cast hpow1
    calc ((2 + 2 * b * h : ℕ) : ℝ) ^ d
        ≤ ((3 * h : ℕ) : ℝ) ^ d * (b : ℝ) ^ d := h1
      _ ≤ ((3 * h : ℕ) : ℝ) ^ d * ((2 : ℝ) ^ d * (n : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hbdR (by positivity)
      _ = (((3 * h : ℕ) : ℝ) * 2) ^ d * (n : ℝ) ^ (ε / 2) := by rw [mul_pow]; ring
      _ = ((6 * h : ℕ) : ℝ) ^ d * (n : ℝ) ^ (ε / 2) := by push_cast; ring_nf
  rw [qStepBound_eq]
  push_cast
  have h280 : (280 : ℝ) * ((2 + 2 * b * h : ℕ) : ℝ) ^ d ≤
      (280 : ℝ) * ((6 * h : ℕ) : ℝ) ^ d * (n : ℝ) ^ (ε / 2) := by
    have := mul_le_mul_of_nonneg_left hpowR (show (0 : ℝ) ≤ 280 by norm_num)
    linarith
  have hterm : ((10 * d + 94) * M + 28 * d + 120 : ℝ) ≤
      ((10 * d + 94) * M + 28 * d + 120 : ℝ) * (n : ℝ) ^ (ε / 2) :=
    le_mul_of_one_le_right (by positivity) hpow_ge1
  push_cast at h280
  linarith

/-- Concrete constant bounding the query step count of `verticalSlabCPCode` by
`C_time * (n^(1 + ε) / m)`. -/
theorem query_time_bound_le {d n m : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    let h := rrHeight d (ε / 2)
    let Q1 := qStepBound d n h (packConst d)
    let Q3 := qStepBound d n h (3 * packConst d)
    let Lc := Nat.ceil (1 / ((ε / 2) * Real.log 2)) + 2
    let Q1c := 280 * (6 * h) ^ d + (10 * d + 94) * packConst d + 28 * d + 120
    let Q3c := 280 * (6 * h) ^ d + (10 * d + 94) * (3 * packConst d) + 28 * d + 120
    let C_time := 32 * Lc * Q1c + 8 * Q3c + 400 * Lc + 20 * d + 600
    (((2 * ((Nat.log 2 (2 * (n / m) + 2) + 1) * (2 * (2 * (n / m) + 2) * (Q1 + 30) + 10)) +
        2 * ((n / m + 1) * Q3 + 5) +
        105 * Nat.log 2 (2 * (n * n) + 1) +
        40 * (Nat.log 2 (n + 2) + 1) + 20 * d + 300 : ℕ) : ℝ)) ≤
      (C_time : ℝ) * ((n : ℝ) ^ (1 + ε) / (m : ℝ)) := by
  intro h Q1 Q3 Lc Q1c Q3c C_time
  have hn1 : 1 ≤ n := le_trans hm1 hmn
  have hε2 : 0 < ε / 2 := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hdiv_ge1 : 1 ≤ n / m := Nat.div_pos hmn (by omega)
  have hdiv_leR : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    exact_mod_cast Nat.div_mul_le_self n m
  have hnm_ge1 : (1 : ℝ) ≤ (n : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr (by exact_mod_cast hmn)
  have hrpow_half_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 2) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (le_of_lt hε2)
  have hrpow_eps_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ε :=
    Real.one_le_rpow (by exact_mod_cast hn1) (le_of_lt hε)
  have hrpow_mul : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add hn_pos]; ring_nf
  have htarget_eq : (n : ℝ) ^ (1 + ε) / (m : ℝ) = ((n : ℝ) / (m : ℝ)) * (n : ℝ) ^ ε := by
    rw [Real.rpow_add hn_pos, Real.rpow_one, mul_div_right_comm]
  have htarget_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 + ε) / (m : ℝ) := by
    rw [htarget_eq]; nlinarith
  have hlog_n : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (Lc : ℝ) * (n : ℝ) ^ (ε / 2) :=
    natLog_add_one_le_mul_rpow hε hn1
  have h2nm2_le : 2 * (n / m) + 2 ≤ 4 * (n / m) := by omega
  have hlog_slice : Nat.log 2 (2 * (n / m) + 2) + 1 ≤ Nat.log 2 n + 3 := by
    have h1 : 2 * (n / m) + 2 ≤ 4 * n := by
      have : n / m ≤ n := Nat.div_le_self n m
      omega
    have h2 : Nat.log 2 (2 * (n / m) + 2) ≤ Nat.log 2 (4 * n) := Nat.log_mono_right h1
    have h3 : Nat.log 2 (4 * n) = Nat.log 2 n + 2 := by
      have h4 : 4 * n = n * 2 * 2 := by ring
      rw [h4, Nat.log_mul_base (by norm_num) (by omega),
        Nat.log_mul_base (by norm_num) (by omega)]
    omega
  have hlog_sliceR : ((Nat.log 2 (2 * (n / m) + 2) + 1 : ℕ) : ℝ) ≤
      (2 * Lc : ℝ) * (n : ℝ) ^ (ε / 2) := by
    have h1 : ((Nat.log 2 (2 * (n / m) + 2) + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 n + 3 : ℕ) : ℝ) := by
      exact_mod_cast hlog_slice
    have h2 : (2 : ℝ) ≤ (Lc : ℝ) * (n : ℝ) ^ (ε / 2) := by
      have hLc2 : (2 : ℝ) ≤ (Lc : ℝ) := by dsimp [Lc]; push_cast; linarith
      nlinarith
    push_cast at h1 hlog_n ⊢
    linarith
  have hQ1R : ((Q1 + 30 : ℕ) : ℝ) ≤ (Q1c : ℝ) * (n : ℝ) ^ (ε / 2) :=
    qStepBound_le_mul_rpow hd hε hn1
  have hQ3R : ((Q3 + 30 : ℕ) : ℝ) ≤ (Q3c : ℝ) * (n : ℝ) ^ (ε / 2) :=
    qStepBound_le_mul_rpow hd hε hn1
  have hslice_term :
      ((2 * ((Nat.log 2 (2 * (n / m) + 2) + 1) * (2 * (2 * (n / m) + 2) * (Q1 + 30) + 10)) : ℕ) :
        ℝ) ≤ (32 * Lc * Q1c + 40 * Lc : ℝ) * ((n : ℝ) ^ (1 + ε) / (m : ℝ)) := by
    have h4nm : ((2 * (n / m) + 2 : ℕ) : ℝ) ≤ 4 * ((n : ℝ) / (m : ℝ)) := by
      have : ((2 * (n / m) + 2 : ℕ) : ℝ) ≤ ((4 * (n / m) : ℕ) : ℝ) := by exact_mod_cast h2nm2_le
      push_cast at this ⊢; linarith
    have hinner : ((2 * (2 * (n / m) + 2) * (Q1 + 30) + 10 : ℕ) : ℝ) ≤
        (8 * Q1c + 10 : ℝ) * ((n : ℝ) / (m : ℝ)) * (n : ℝ) ^ (ε / 2) := by
      push_cast
      have hprod : 2 * ((2 * (n / m) + 2 : ℕ) : ℝ) * ((Q1 + 30 : ℕ) : ℝ) ≤
          2 * (4 * ((n : ℝ) / (m : ℝ))) * ((Q1c : ℝ) * (n : ℝ) ^ (ε / 2)) := by
        have h1 : 2 * ((2 * (n / m) + 2 : ℕ) : ℝ) ≤ 2 * (4 * ((n : ℝ) / (m : ℝ))) := by linarith
        exact mul_le_mul h1 hQ1R (by positivity) (by positivity)
      have h10 : (10 : ℝ) ≤ 10 * ((n : ℝ) / (m : ℝ)) * (n : ℝ) ^ (ε / 2) := by nlinarith
      push_cast at hprod
      linarith
    have hprod2 : ((Nat.log 2 (2 * (n / m) + 2) + 1 : ℕ) : ℝ) *
        ((2 * (2 * (n / m) + 2) * (Q1 + 30) + 10 : ℕ) : ℝ) ≤
        ((2 * Lc : ℝ) * (n : ℝ) ^ (ε / 2)) *
          ((8 * Q1c + 10 : ℝ) * ((n : ℝ) / (m : ℝ)) * (n : ℝ) ^ (ε / 2)) :=
      mul_le_mul hlog_sliceR hinner (by positivity) (by positivity)
    rw [htarget_eq]
    have hrw : ((2 * Lc : ℝ) * (n : ℝ) ^ (ε / 2)) *
        ((8 * Q1c + 10 : ℝ) * ((n : ℝ) / (m : ℝ)) * (n : ℝ) ^ (ε / 2)) =
        (16 * Lc * Q1c + 20 * Lc : ℝ) * (((n : ℝ) / (m : ℝ)) * (n : ℝ) ^ ε) := by
      rw [← hrpow_mul]; ring
    rw [hrw] at hprod2
    push_cast at hprod2 ⊢
    linarith
  have hcross_term :
      ((2 * ((n / m + 1) * Q3 + 5) : ℕ) : ℝ) ≤
        (4 * Q3c + 10 : ℝ) * ((n : ℝ) ^ (1 + ε) / (m : ℝ)) := by
    have hnm2 : ((n / m + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) / (m : ℝ)) := by
      push_cast; linarith
    have hQ3' : (Q3 : ℝ) ≤ (Q3c : ℝ) * (n : ℝ) ^ ε := by
      have h1 : (Q3 : ℝ) ≤ ((Q3 + 30 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : (n : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ ε := by
        rw [← hrpow_mul]; exact le_mul_of_one_le_right (by positivity) hrpow_half_ge1
      have h3 : (Q3c : ℝ) * (n : ℝ) ^ (ε / 2) ≤ (Q3c : ℝ) * (n : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    rw [htarget_eq]
    push_cast
    have hprod : (((n / m : ℕ) : ℝ) + 1) * (Q3 : ℝ) ≤
        (2 * ((n : ℝ) / (m : ℝ))) * ((Q3c : ℝ) * (n : ℝ) ^ ε) :=
      mul_le_mul (by push_cast at hnm2; exact hnm2) hQ3' (by positivity) (by positivity)
    have h10 : (10 : ℝ) ≤ 10 * (((n : ℝ) / (m : ℝ)) * (n : ℝ) ^ ε) := by nlinarith
    linarith
  have hlog_sq : Nat.log 2 (2 * (n * n) + 1) ≤ 2 * Nat.log 2 n + 3 := by
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hsq : n * n < 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) := Nat.mul_lt_mul'' hlt hlt
    have hpow : 2 * (n * n) + 1 < 2 ^ (2 * Nat.log 2 n + 4) := by
      have : 2 ^ (2 * Nat.log 2 n + 4) =
          4 * (2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1)) := by
        rw [← pow_add]; have : 4 = 2 ^ 2 := by norm_num
        rw [this, ← pow_add]; congr 1; omega
      omega
    have := Nat.log_lt_of_lt_pow (by omega) hpow
    omega
  have hlog_n2 : Nat.log 2 (n + 2) + 1 ≤ Nat.log 2 n + 3 := by
    have h1 : n + 2 ≤ 4 * n := by omega
    have h2 := Nat.log_mono_right (b := 2) h1
    have h3 : Nat.log 2 (4 * n) = Nat.log 2 n + 2 := by
      rw [show 4 * n = n * 2 * 2 by ring, Nat.log_mul_base (by norm_num) (by omega),
        Nat.log_mul_base (by norm_num) (by omega)]
    omega
  have hlog_rest :
      ((105 * Nat.log 2 (2 * (n * n) + 1) + 40 * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) ≤
        (360 * Lc + 100 : ℝ) * ((n : ℝ) ^ (1 + ε) / (m : ℝ)) := by
    have h1 : 105 * Nat.log 2 (2 * (n * n) + 1) + 40 * (Nat.log 2 (n + 2) + 1) ≤
        360 * (Nat.log 2 n + 1) + 100 := by omega
    have h1R : ((105 * Nat.log 2 (2 * (n * n) + 1) + 40 * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) ≤
        360 * ((Nat.log 2 n + 1 : ℕ) : ℝ) + 100 := by exact_mod_cast h1
    have hpow_le : (n : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ (1 + ε) / (m : ℝ) := by
      rw [htarget_eq]
      have h2 : (n : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ ε := by
        rw [← hrpow_mul]; exact le_mul_of_one_le_right (by positivity) hrpow_half_ge1
      have h3 : (n : ℝ) ^ ε ≤ ((n : ℝ) / (m : ℝ)) * (n : ℝ) ^ ε :=
        le_mul_of_one_le_left (by positivity) hnm_ge1
      linarith
    have hlog_mul : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (Lc : ℝ) * ((n : ℝ) ^ (1 + ε) / (m : ℝ)) :=
      le_trans hlog_n (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    have h100 : (100 : ℝ) ≤ 100 * ((n : ℝ) ^ (1 + ε) / (m : ℝ)) :=
      le_mul_of_one_le_right (by norm_num) htarget_ge1
    linarith
  have hconst_term : ((20 * d + 300 : ℕ) : ℝ) ≤
      (20 * (d : ℝ) + 300) * ((n : ℝ) ^ (1 + ε) / (m : ℝ)) := by
    push_cast
    exact le_mul_of_one_le_right (by positivity) htarget_ge1
  have hQ3_pos : (0 : ℝ) ≤ (Q3c : ℝ) * ((n : ℝ) ^ (1 + ε) / (m : ℝ)) := by positivity
  have h190 : (0 : ℝ) ≤ 190 * ((n : ℝ) ^ (1 + ε) / (m : ℝ)) := by positivity
  dsimp only [C_time]
  push_cast at hslice_term hcross_term hlog_rest hconst_term ⊢
  linarith

end Papers.arxiv_2502_17600
