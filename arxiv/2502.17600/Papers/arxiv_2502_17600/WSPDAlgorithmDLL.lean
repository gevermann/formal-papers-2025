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

public import Papers.arxiv_2502_17600.WSPDAlgorithmSort
public import Papers.arxiv_2502_17600.SplitTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Doubly-Linked Coordinate Lists and Lockstep Scan for Fair Split Trees (`arXiv:2502.17600`)

This module implements the doubly-linked-list primitives used in Stage 2 of the Callahan–Kosaraju
`O_d(n log n + s^d n)` WSPD algorithm (Lemma `callahan`, `main.tex:440-442`):

## Main definitions

- `OneDLLAt`: predicate asserting that `prev`, `next`, `head`, `tail` encode a nonempty duplicate-
  free list `L : List ℕ` of point indices `< n` along coordinate `j` (sentinel `n`).
- `wspdBuildDLLCode`: initializes `d` doubly-linked lists from a subproblem slice `ord[j*n+off..]`
  in `O(d * m)` steps.
- `wspdUnlinkPointCode`: unlinks a single point `p` from all `d` doubly-linked lists in `O(d)`.
## Main results

- `exec_wspdBuildDLLCode`, `exec_wspdUnlinkPointCode`.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Stage 2 register aliases (`22..43`) -/

/-- Register holding the current bucket index in Stage 2. -/
abbrev rtB : Fin rWSPD := 22
/-- Register holding the next-level bucket count in Stage 2. -/
abbrev rtNextK : Fin rWSPD := 23
/-- Register holding the write offset in Stage 2. -/
abbrev rtWriteOff : Fin rWSPD := 24
/-- Register holding the current split-tree node index in Stage 2. -/
abbrev rtCurNode : Fin rWSPD := 25
/-- Register holding the current bucket slice offset in Stage 2. -/
abbrev rtOff : Fin rWSPD := 26
/-- Register holding the current bucket size in Stage 2. -/
abbrev rtLen : Fin rWSPD := 27
/-- Register holding half of the current bucket size in Stage 2. -/
abbrev rtHalf : Fin rWSPD := 28
/-- Register holding the remaining step count in Stage 2. -/
abbrev rtRem : Fin rWSPD := 29
/-- Register holding the subproblem bucket count in Stage 2. -/
abbrev rtBktCnt : Fin rWSPD := 30
/-- Register holding the widest coordinate axis index in Stage 2. -/
abbrev rtBestJ : Fin rWSPD := 31
/-- Register holding the split midpoint along `rtBestJ` in Stage 2. -/
abbrev rtBestMid : Fin rWSPD := 32
/-- Register holding the smaller-half size in Stage 2. -/
abbrev rtSzSmall : Fin rWSPD := 33
/-- Register indicating whether the left side is the smaller half in Stage 2. -/
abbrev rtLeftSmall : Fin rWSPD := 34
/-- Register holding the current point index in Stage 2. -/
abbrev rtPt : Fin rWSPD := 35
/-- Register holding the coordinate loop index in Stage 2. -/
abbrev rtJ : Fin rWSPD := 36
/-- Register holding the primary loop index in Stage 2. -/
abbrev rtI : Fin rWSPD := 37
/-- Register holding the right-cursor or secondary index in Stage 2. -/
abbrev rtR : Fin rWSPD := 38
/-- Register holding the coordinate row base offset in Stage 2. -/
abbrev rtRow : Fin rWSPD := 39
/-- Register holding a computed memory address in Stage 2. -/
abbrev rtAddr : Fin rWSPD := 40
/-- Register holding a scratch natural/boolean temporary in Stage 2. -/
abbrev rtTmp : Fin rWSPD := 41
/-- Register holding the first real-valued scratch operand in Stage 2. -/
abbrev rtVal1 : Fin rWSPD := 42
/-- Register holding the second real-valued scratch operand in Stage 2. -/
abbrev rtVal2 : Fin rWSPD := 43

/-! ### Doubly-linked list memory predicate -/

/-- The doubly-linked list along coordinate `j` (`prev[j*n + ·]`, `next[j*n + ·]`, `head[j]`,
`tail[j]`) faithfully represents a nonempty duplicate-free list `L` of indices `< n`, using `n`
as the null sentinel. -/
@[expose] def OneDLLAt (mem : ℕ → realRAM.Value) (prevBase nextBase headBase tailBase n : ℕ)
    (j : ℕ) (L : List ℕ) : Prop :=
  ∃ hne : L ≠ [],
    L.Nodup ∧
    (∀ p ∈ L, p < n) ∧
    mem (headBase + j) = .inl (L.head hne) ∧
    mem (tailBase + j) = .inl (L.getLast hne) ∧
    (∀ (k : ℕ) (hk : k < L.length),
      mem (prevBase + j * n + L[k]'hk) =
        .inl (if hk0 : k = 0 then n else L[k - 1]'(by omega)) ∧
      mem (nextBase + j * n + L[k]'hk) =
        .inl (if hk1 : k + 1 = L.length then n else L[k + 1]'(by omega)))

theorem OneDLLAt.agree {m₁ m₂ : ℕ → realRAM.Value} {prevBase nextBase headBase tailBase n j : ℕ}
    {L : List ℕ} (h : OneDLLAt m₁ prevBase nextBase headBase tailBase n j L)
    (hPrev : ∀ a, prevBase + j * n ≤ a → a < prevBase + j * n + n → m₂ a = m₁ a)
    (hNext : ∀ a, nextBase + j * n ≤ a → a < nextBase + j * n + n → m₂ a = m₁ a)
    (hHead : m₂ (headBase + j) = m₁ (headBase + j))
    (hTail : m₂ (tailBase + j) = m₁ (tailBase + j)) :
    OneDLLAt m₂ prevBase nextBase headBase tailBase n j L := by
  rcases h with ⟨hne, hnd, hlt, hh, ht, hlinks⟩
  refine ⟨hne, hnd, hlt, hHead.trans hh, hTail.trans ht, fun k hk ↦ ?_⟩
  have hp : L[k]'hk < n := hlt _ (List.getElem_mem hk)
  exact ⟨(hPrev _ (by omega) (by omega)).trans (hlinks k hk).1,
    (hNext _ (by omega) (by omega)).trans (hlinks k hk).2⟩

/-- Point set represented by a list of indices into `pts`. -/
@[expose] noncomputable def idxPtsSet {d : ℕ} (pts : List (Point d)) (L : List ℕ) :
    Finset (Point d) := by
  classical
  exact L.attach.toFinset.image fun p ↦ if h : p.val < pts.length then pts[p.val]'h else 0

theorem mem_idxPtsSet_iff {d : ℕ} {pts : List (Point d)} {L : List ℕ}
    (hBound : ∀ idx ∈ L, idx < pts.length) (q : Point d) :
    q ∈ idxPtsSet pts L ↔ ∃ idx ∈ L, ∃ h : idx < pts.length, pts[idx]'h = q := by
  classical
  simp only [idxPtsSet, Finset.mem_image, List.mem_toFinset, List.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨idx, hidx, heq⟩
    have hlt := hBound idx hidx
    rw [dite_eq_left hlt] at heq
    exact ⟨idx, hidx, hlt, heq⟩
  · rintro ⟨idx, hidx, hlt, heq⟩
    exact ⟨idx, hidx, by rw [dite_eq_left hlt]; exact heq⟩

theorem bboxLo_eq_head {d : ℕ} {pts : List (Point d)} {L : List ℕ} (hne : L ≠ [])
    (hBound : ∀ idx ∈ L, idx < pts.length) (j : Fin d)
    (hSort : L.Pairwise fun a b ↦
      (if h : a < pts.length then (pts[a]'h) j else 0) ≤
      (if h : b < pts.length then (pts[b]'h) j else 0)) :
    have hP : (idxPtsSet pts L).Nonempty := by
      have h0 : L.head hne ∈ L := List.head_mem hne
      exact ⟨pts[L.head hne]'(hBound _ h0),
        (mem_idxPtsSet_iff hBound _).mpr ⟨L.head hne, h0, hBound _ h0, rfl⟩⟩
    bboxLo (idxPtsSet pts L) hP j = (pts[L.head hne]'(hBound _ (List.head_mem hne))) j := by
  have h0mem : L.head hne ∈ L := List.head_mem hne
  have h0lt : L.head hne < pts.length := hBound _ h0mem
  have hP : (idxPtsSet pts L).Nonempty :=
    ⟨pts[L.head hne]'h0lt, (mem_idxPtsSet_iff hBound _).mpr ⟨L.head hne, h0mem, h0lt, rfl⟩⟩
  apply le_antisymm
  · exact bboxLo_le hP ((mem_idxPtsSet_iff hBound _).mpr ⟨L.head hne, h0mem, h0lt, rfl⟩) j
  · obtain ⟨q, hqP, hqLo⟩ := exists_mem_eq_bboxLo hP j
    rw [← hqLo]
    rcases (mem_idxPtsSet_iff hBound q).mp hqP with ⟨idx, hidx, hidxLt, rfl⟩
    rcases List.getElem_of_mem hidx with ⟨i, hi, rfl⟩
    have hhead_eq : L.head hne = L[0]'(List.length_pos_of_ne_nil hne) := List.head_eq_getElem hne
    by_cases heq : i = 0
    · subst heq; simp [hhead_eq]
    · have hgt : 0 < i := by omega
      have hpw := List.pairwise_iff_getElem.mp hSort 0 i (List.length_pos_of_ne_nil hne) hi hgt
      have hlt0 : L[0]'(List.length_pos_of_ne_nil hne) < pts.length := hBound _ (List.getElem_mem _)
      simp only [dite_eq_left hlt0, dite_eq_left hidxLt] at hpw
      simpa [hhead_eq] using hpw

theorem bboxHi_eq_getLast {d : ℕ} {pts : List (Point d)} {L : List ℕ} (hne : L ≠ [])
    (hBound : ∀ idx ∈ L, idx < pts.length) (j : Fin d)
    (hSort : L.Pairwise fun a b ↦
      (if h : a < pts.length then (pts[a]'h) j else 0) ≤
      (if h : b < pts.length then (pts[b]'h) j else 0)) :
    have hP : (idxPtsSet pts L).Nonempty := by
      have h0 : L.getLast hne ∈ L := List.getLast_mem hne
      exact ⟨pts[L.getLast hne]'(hBound _ h0),
        (mem_idxPtsSet_iff hBound _).mpr ⟨L.getLast hne, h0, hBound _ h0, rfl⟩⟩
    bboxHi (idxPtsSet pts L) hP j = (pts[L.getLast hne]'(hBound _ (List.getLast_mem hne))) j := by
  have hlmem : L.getLast hne ∈ L := List.getLast_mem hne
  have hllt : L.getLast hne < pts.length := hBound _ hlmem
  have hP : (idxPtsSet pts L).Nonempty :=
    ⟨pts[L.getLast hne]'hllt, (mem_idxPtsSet_iff hBound _).mpr ⟨L.getLast hne, hlmem, hllt, rfl⟩⟩
  apply le_antisymm
  · obtain ⟨q, hqP, hqHi⟩ := exists_mem_eq_bboxHi hP j
    rw [← hqHi]
    rcases (mem_idxPtsSet_iff hBound q).mp hqP with ⟨idx, hidx, hidxLt, rfl⟩
    rcases List.getElem_of_mem hidx with ⟨i, hi, rfl⟩
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
    have hlast_eq : L.getLast hne = L[L.length - 1]'(by omega) := List.getLast_eq_getElem hne
    by_cases heq : i = L.length - 1
    · subst heq; simp [hlast_eq]
    · have hlt : i < L.length - 1 := by omega
      have hpw := List.pairwise_iff_getElem.mp hSort i (L.length - 1) hi (by omega) hlt
      have hlt2 : L[L.length - 1]'(by omega) < pts.length := hBound _ (List.getElem_mem _)
      simp only [dite_eq_left hidxLt, dite_eq_left hlt2] at hpw
      simpa [hlast_eq] using hpw
  · exact le_bboxHi hP ((mem_idxPtsSet_iff hBound _).mpr ⟨L.getLast hne, hlmem, hllt, rfl⟩) j

/-! ### Subroutine 1: `wspdBuildDLLCode` (`O(d * m)`) -/

/-- Build `d` doubly-linked lists in `(rwPrev, rwNext, rwHead, rwTail)` from the subproblem slices
`ord[j * n + rtOff .. j * n + rtOff + rtLen)` (`rtLen ≥ 1`). -/
def wspdBuildDLLCode : RCode rWSPD :=
  .seq (rConstNat rtJ 0)
  (.loop (tNatLt rtJ rwD)
    (.seq (rNatMul rtRow rtJ rwN)
    (.seq (rNatAdd rtAddr rwOrd rtRow)
    (.seq (rNatAdd rtAddr rtAddr rtOff)
    (.seq (rLoad rtI rtAddr)
    (.seq (rNatAdd rtTmp rwHead rtJ)
    (.seq (rStore rtTmp rtI)
    (.seq (rNatAdd rtTmp rwPrev rtRow)
    (.seq (rNatAdd rtTmp rtTmp rtI)
    (.seq (rStore rtTmp rwN)
    (.seq (rConstNat rtVal2 1)
    (.seq (rNatSub rtTmp rtLen rtVal2)
    (.seq (rNatAdd rtAddr rtAddr rtTmp)
    (.seq (rLoad rtR rtAddr)
    (.seq (rNatAdd rtTmp rwTail rtJ)
    (.seq (rStore rtTmp rtR)
    (.seq (rNatAdd rtTmp rwNext rtRow)
    (.seq (rNatAdd rtTmp rtTmp rtR)
    (.seq (rStore rtTmp rwN)
    (.seq (rConstNat rtI 0)
    (.seq (rNatSub rtR rtLen rtVal2)
    (.seq (.loop (tNatLt rtI rtR)
      (.seq (rNatAdd rtAddr rwOrd rtRow)
      (.seq (rNatAdd rtAddr rtAddr rtOff)
      (.seq (rNatAdd rtAddr rtAddr rtI)
      (.seq (rLoad rtVal1 rtAddr)
      (.seq (rNatAdd rtAddr rtAddr rtVal2)
      (.seq (rLoad rtTmp rtAddr)
      (.seq (rNatAdd rtAddr rwNext rtRow)
      (.seq (rNatAdd rtAddr rtAddr rtVal1)
      (.seq (rStore rtAddr rtTmp)
      (.seq (rNatAdd rtAddr rwPrev rtRow)
      (.seq (rNatAdd rtAddr rtAddr rtTmp)
      (.seq (rStore rtAddr rtVal1)
            (rNatAdd rtI rtI rtVal2))))))))))))))
          (rNatAdd rtJ rtJ rtVal2)))))))))))))))))))))))

theorem exec_wspdBuildDLLCode {d : ℕ} {x : RData rWSPD}
    {n ordBase prevBase nextBase headBase tailBase off m : ℕ}
    {lists : Fin d → List ℕ}
    (hN : x.regs rwN = .inl n) (hD : x.regs rwD = .inl d)
    (hOrd : x.regs rwOrd = .inl ordBase)
    (hPrev : x.regs rwPrev = .inl prevBase) (hNext : x.regs rwNext = .inl nextBase)
    (hHead : x.regs rwHead = .inl headBase) (hTail : x.regs rwTail = .inl tailBase)
    (hOff : x.regs rtOff = .inl off) (hLen : x.regs rtLen = .inl m)
    (hmPos : 1 ≤ m) (hOffLe : off + m ≤ n)
    (hSlice : ∀ j : Fin d, NatArrAt x.mem (ordBase + j.val * n + off) (lists j))
    (hLens : ∀ j : Fin d, (lists j).length = m)
    (hNds : ∀ j : Fin d, (lists j).Nodup)
    (hBnds : ∀ j : Fin d, ∀ p ∈ lists j, p < n)
    -- Memory region disjointness: `ord` is below `prev < next < head < tail`.
    (hDisjOP : ordBase + d * n ≤ prevBase)
    (hDisjPN : prevBase + d * n ≤ nextBase)
    (hDisjNH : nextBase + d * n ≤ headBase)
    (hDisjHT : headBase + d ≤ tailBase) :
    ∃ y : RData rWSPD,
      RExecWithin rWSPD wspdBuildDLLCode x y (d * (15 * m + 25) + 3) ∧
      (∀ reg, reg ∉ ([rtJ, rtI, rtR, rtRow, rtAddr, rtTmp, rtVal1, rtVal2] : List (Fin rWSPD)) →
        y.regs reg = x.regs reg) ∧
      (∀ a, a < prevBase ∨ tailBase + d ≤ a → y.mem a = x.mem a) ∧
      (∀ j : Fin d, OneDLLAt y.mem prevBase nextBase headBase tailBase n j.val (lists j)) := by
  let S : List (Fin rWSPD) := [rtJ, rtI, rtR, rtRow, rtAddr, rtTmp, rtVal1, rtVal2]
  let P : RData rWSPD → Prop := fun st ↦
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    (∀ a, a < prevBase ∨ tailBase + d ≤ a → st.mem a = x.mem a) ∧
    ∃ c ≤ d,
      st.regs rtJ = .inl c ∧
      (∀ (j : Fin d), j.val < c →
        OneDLLAt st.mem prevBase nextBase headBase tailBase n j.val (lists j))
  let μ : RData rWSPD → ℕ := fun st ↦
    match st.regs rtJ with
    | .inl c => d - c
    | _ => 0
  let x1 := x.set rtJ (.inl 0)
  have eInit : RExecWithin rWSPD (rConstNat rtJ 0) x x1 1 := exec_rConstNat rtJ 0 x
  have hPx1 : P x1 :=
    ⟨fun reg hreg ↦ by
        dsimp [x1]
        rw [rdata_set_of_not_mem hreg (by decide)],
      fun _ _ ↦ rfl, 0, Nat.zero_le d, rdata_set_regs_self _ _ _, fun _ h ↦ by omega⟩
  have hμx1 : μ x1 = d := by simp [μ, x1]
  have hbody : ∀ st, P st → (realRAMIS rWSPD).Holds (tNatLt rtJ rwD) st →
      ∃ st', RExecWithin rWSPD
        (.seq (rNatMul rtRow rtJ rwN)
        (.seq (rNatAdd rtAddr rwOrd rtRow)
        (.seq (rNatAdd rtAddr rtAddr rtOff)
        (.seq (rLoad rtI rtAddr)
        (.seq (rNatAdd rtTmp rwHead rtJ)
        (.seq (rStore rtTmp rtI)
        (.seq (rNatAdd rtTmp rwPrev rtRow)
        (.seq (rNatAdd rtTmp rtTmp rtI)
        (.seq (rStore rtTmp rwN)
        (.seq (rConstNat rtVal2 1)
        (.seq (rNatSub rtTmp rtLen rtVal2)
        (.seq (rNatAdd rtAddr rtAddr rtTmp)
        (.seq (rLoad rtR rtAddr)
        (.seq (rNatAdd rtTmp rwTail rtJ)
        (.seq (rStore rtTmp rtR)
        (.seq (rNatAdd rtTmp rwNext rtRow)
        (.seq (rNatAdd rtTmp rtTmp rtR)
        (.seq (rStore rtTmp rwN)
        (.seq (rConstNat rtI 0)
        (.seq (rNatSub rtR rtLen rtVal2)
        (.seq (.loop (tNatLt rtI rtR)
          (.seq (rNatAdd rtAddr rwOrd rtRow)
          (.seq (rNatAdd rtAddr rtAddr rtOff)
          (.seq (rNatAdd rtAddr rtAddr rtI)
          (.seq (rLoad rtVal1 rtAddr)
          (.seq (rNatAdd rtAddr rtAddr rtVal2)
          (.seq (rLoad rtTmp rtAddr)
          (.seq (rNatAdd rtAddr rwNext rtRow)
          (.seq (rNatAdd rtAddr rtAddr rtVal1)
          (.seq (rStore rtAddr rtTmp)
          (.seq (rNatAdd rtAddr rwPrev rtRow)
          (.seq (rNatAdd rtAddr rtAddr rtTmp)
          (.seq (rStore rtAddr rtVal1)
                (rNatAdd rtI rtI rtVal2))))))))))))))
              (rNatAdd rtJ rtJ rtVal2)))))))))))))))))))))) st st' (15 * m + 23) ∧
        P st' ∧ μ st' < μ st := by
    intro st ⟨hFr, hMemOut, c, hcLe, hJ_st, hDone⟩ hTest
    have hD_st : st.regs rwD = .inl d := (hFr rwD (by decide)).trans hD
    have hN_st : st.regs rwN = .inl n := (hFr rwN (by decide)).trans hN
    have hOrd_st : st.regs rwOrd = .inl ordBase := (hFr rwOrd (by decide)).trans hOrd
    have hPrev_st : st.regs rwPrev = .inl prevBase := (hFr rwPrev (by decide)).trans hPrev
    have hNext_st : st.regs rwNext = .inl nextBase := (hFr rwNext (by decide)).trans hNext
    have hHead_st : st.regs rwHead = .inl headBase := (hFr rwHead (by decide)).trans hHead
    have hTail_st : st.regs rwTail = .inl tailBase := (hFr rwTail (by decide)).trans hTail
    have hOff_st : st.regs rtOff = .inl off := (hFr rtOff (by decide)).trans hOff
    have hLen_st : st.regs rtLen = .inl m := (hFr rtLen (by decide)).trans hLen
    have hcLt : c < d := (holds_tNatLt hJ_st hD_st).mp hTest
    let jc : Fin d := ⟨c, hcLt⟩
    set L := lists jc
    have hLlen : L.length = m := hLens jc
    have hLne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hLnd : L.Nodup := hNds jc
    have hLbnd : ∀ p ∈ L, p < n := hBnds jc
    have hSliceSt : NatArrAt st.mem (ordBase + c * n + off) L :=
      (hSlice jc).agree fun a ha1 ha2 ↦ by
        have h1 : (c + 1) * n ≤ d * n := Nat.mul_le_mul_right n hcLt
        rw [Nat.add_mul, Nat.one_mul] at h1
        dsimp [jc] at ha2
        rw [hLlen] at ha2
        exact hMemOut a (Or.inl (by omega))
    have hHeadVal : L.head hLne = L[0]'(by omega) := List.head_eq_getElem hLne
    have hLastVal : L.getLast hLne = L[m - 1]'(by omega) := by
      rw [List.getLast_eq_getElem hLne]; congr 1; omega
    set p0 := L[0]'(by omega)
    set pLast := L[m - 1]'(by omega)
    have hp0Lt : p0 < n := hLbnd p0 (List.getElem_mem _)
    have hpLastLt : pLast < n := hLbnd pLast (List.getElem_mem _)
    have hcn1 : (c + 1) * n ≤ d * n := Nat.mul_le_mul_right n hcLt
    have hcn_le : c * n + n ≤ d * n := by rwa [Nat.add_mul, Nat.one_mul] at hcn1
    -- Execute the 20 setup instructions before the inner `k` loop.
    let a1 := st.set rtRow (.inl (c * n))
    let a2 := a1.set rtAddr (.inl (ordBase + c * n))
    let a3 := a2.set rtAddr (.inl (ordBase + c * n + off))
    let a4 := a3.set rtI (.inl p0)
    let a5 := a4.set rtTmp (.inl (headBase + c))
    let a6 := a5.write (headBase + c) (.inl p0)
    let a7 := a6.set rtTmp (.inl (prevBase + c * n))
    let a8 := a7.set rtTmp (.inl (prevBase + c * n + p0))
    let a9 := a8.write (prevBase + c * n + p0) (.inl n)
    let a10 := a9.set rtVal2 (.inl 1)
    let a11 := a10.set rtTmp (.inl (m - 1))
    let a12 := a11.set rtAddr (.inl (ordBase + c * n + off + (m - 1)))
    let a13 := a12.set rtR (.inl pLast)
    let a14 := a13.set rtTmp (.inl (tailBase + c))
    let a15 := a14.write (tailBase + c) (.inl pLast)
    let a16 := a15.set rtTmp (.inl (nextBase + c * n))
    let a17 := a16.set rtTmp (.inl (nextBase + c * n + pLast))
    let a18 := a17.write (nextBase + c * n + pLast) (.inl n)
    let a19 := a18.set rtI (.inl 0)
    let a20 := a19.set rtR (.inl (m - 1))
    have hPresS : ∀ (z : RData rWSPD), (∀ reg, reg ∉ S → z.regs reg = x.regs reg) →
        z.regs rwN = .inl n ∧ z.regs rwD = .inl d ∧ z.regs rwOrd = .inl ordBase ∧
        z.regs rwPrev = .inl prevBase ∧ z.regs rwNext = .inl nextBase ∧
        z.regs rwHead = .inl headBase ∧ z.regs rwTail = .inl tailBase ∧
        z.regs rtOff = .inl off ∧ z.regs rtLen = .inl m := fun z hz ↦
      ⟨(hz rwN (by decide)).trans hN, (hz rwD (by decide)).trans hD,
        (hz rwOrd (by decide)).trans hOrd, (hz rwPrev (by decide)).trans hPrev,
        (hz rwNext (by decide)).trans hNext, (hz rwHead (by decide)).trans hHead,
        (hz rwTail (by decide)).trans hTail, (hz rtOff (by decide)).trans hOff,
        (hz rtLen (by decide)).trans hLen⟩
    have ea1 : RExecWithin rWSPD (rNatMul rtRow rtJ rwN) st a1 1 := exec_rNatMul hJ_st hN_st
    have ea2 : RExecWithin rWSPD (rNatAdd rtAddr rwOrd rtRow) a1 a2 1 :=
      exec_rNatAdd (by dsimp [a1]; rw [rdata_set_regs_of_ne _ (by decide), hOrd_st])
        (rdata_set_regs_self _ _ _)
    have ea3 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtOff) a2 a3 1 :=
      exec_rNatAdd (rdata_set_regs_self _ _ _)
        (by dsimp [a2, a1]
            rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide), hOff_st])
    have ea4 : RExecWithin rWSPD (rLoad rtI rtAddr) a3 a4 1 := by
      have hm : a3.mem (ordBase + c * n + off) = .inl p0 := by
        simpa [a3, a2, a1, p0] using hSliceSt 0 (by omega)
      simpa [a4, hm] using exec_rLoad (d := rtI) (a := rtAddr) (x := a3) (rdata_set_regs_self _ _ _)
    have ea5 : RExecWithin rWSPD (rNatAdd rtTmp rwHead rtJ) a4 a5 1 :=
      exec_rNatAdd
        (by dsimp [a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hHead_st)
        (by dsimp [a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hJ_st)
    have ea6 : RExecWithin rWSPD (rStore rtTmp rtI) a5 a6 1 := by
      have hi : a5.regs rtI = .inl p0 := by
        dsimp [a5]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
      simpa [a6, hi] using exec_rStore (a := rtTmp) (s := rtI) (x := a5) (rdata_set_regs_self _ _ _)
    have ea7 : RExecWithin rWSPD (rNatAdd rtTmp rwPrev rtRow) a6 a7 1 :=
      exec_rNatAdd
        (by dsimp [a6, a5, a4, a3, a2, a1]
            repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact hPrev_st)
        (by dsimp [a6, a5, a4, a3, a2]
            repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact rdata_set_regs_self _ _ _)
    have ea8 : RExecWithin rWSPD (rNatAdd rtTmp rtTmp rtI) a7 a8 1 :=
      exec_rNatAdd (rdata_set_regs_self _ _ _)
        (by dsimp [a7, a6, a5]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
            exact rdata_set_regs_self _ _ _)
    have ea9 : RExecWithin rWSPD (rStore rtTmp rwN) a8 a9 1 := by
      have hn8 : a8.regs rwN = .inl n := by
        dsimp [a8, a7, a6, a5, a4, a3, a2, a1]
        repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
        exact hN_st
      simpa [a9, hn8] using exec_rStore (a := rtTmp) (s := rwN) (x :=
        a8) (rdata_set_regs_self _ _ _)
    have ha9Fr : ∀ reg, reg ∉ S → a9.regs reg = x.regs reg := fun reg hreg ↦ by
      dsimp [a9, a8, a7, a6, a5, a4, a3, a2, a1]
      repeat (first
        | rw [rdata_write_regs]
        | rw [rdata_set_of_not_mem hreg (by decide)])
      exact hFr reg hreg
    have ha9Row : a9.regs rtRow = .inl (c * n) := by
      dsimp [a9, a8, a7, a6, a5, a4, a3, a2]
      repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
      exact rdata_set_regs_self _ _ _
    have ha9Addr : a9.regs rtAddr = .inl (ordBase + c * n + off) := by
      dsimp [a9, a8, a7, a6, a5, a4]
      repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
      exact rdata_set_regs_self _ _ _
    have ha9J : a9.regs rtJ = .inl c := by
      dsimp [a9, a8, a7, a6, a5, a4, a3, a2, a1]
      repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
      exact hJ_st
    have ha9Mem : ∀ a, a ≠ headBase + c → a ≠ prevBase + c * n + p0 → a9.mem a = st.mem a := by
      intro a h1 h2
      dsimp [a9, a8, a7, a6, a5, a4, a3, a2, a1]
      repeat (first
        | rw [rdata_set_mem]
        | rw [rdata_write_mem_of_ne _ h2]
        | rw [rdata_write_mem_of_ne _ h1])
    have ha9Head : a9.mem (headBase + c) = .inl p0 := by
      dsimp [a9, a8, a7, a6]
      rw [rdata_write_mem_of_ne _ (by omega), rdata_set_mem, rdata_set_mem, rdata_write_mem_self]
    have ha9Prev0 : a9.mem (prevBase + c * n + p0) = .inl n := rdata_write_mem_self _ _ _
    clear_value a1 a2 a3 a4 a5 a6 a7 a8 a9
    have ea10 : RExecWithin rWSPD (rConstNat rtVal2 1) a9 a10 1 := exec_rConstNat rtVal2 1 a9
    have ea11 : RExecWithin rWSPD (rNatSub rtTmp rtLen rtVal2) a10 a11 1 :=
      exec_rNatSub
        (by dsimp [a10]; rw [rdata_set_regs_of_ne _ (by decide)]
            exact (hPresS a9 ha9Fr).2.2.2.2.2.2.2.2)
        (rdata_set_regs_self _ _ _)
    have ea12 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtTmp) a11 a12 1 :=
      exec_rNatAdd
        (by dsimp [a11, a10]
            rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide), ha9Addr])
        (rdata_set_regs_self _ _ _)
    have ea13 : RExecWithin rWSPD (rLoad rtR rtAddr) a12 a13 1 := by
      have hm : a12.mem (ordBase + c * n + off + (m - 1)) = .inl pLast := by
        rw [show a12.mem = a9.mem from rfl, ha9Mem _ (by omega) (by omega)]
        exact hSliceSt (m - 1) (by omega)
      simpa [a13, hm] using exec_rLoad (d := rtR) (a := rtAddr) (x :=
        a12) (rdata_set_regs_self _ _ _)
    have ea14 : RExecWithin rWSPD (rNatAdd rtTmp rwTail rtJ) a13 a14 1 :=
      exec_rNatAdd
        (by dsimp [a13, a12, a11, a10]
            repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact (hPresS a9 ha9Fr).2.2.2.2.2.2.1)
        (by dsimp [a13, a12, a11, a10]
            repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact ha9J)
    have ea15 : RExecWithin rWSPD (rStore rtTmp rtR) a14 a15 1 := by
      have hr : a14.regs rtR = .inl pLast := by
        dsimp [a14]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
      simpa [a15, hr] using exec_rStore (a := rtTmp) (s := rtR) (x :=
        a14) (rdata_set_regs_self _ _ _)
    have ea16 : RExecWithin rWSPD (rNatAdd rtTmp rwNext rtRow) a15 a16 1 :=
      exec_rNatAdd
        (by dsimp [a15, a14, a13, a12, a11, a10]
            repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact (hPresS a9 ha9Fr).2.2.2.2.1)
        (by dsimp [a15, a14, a13, a12, a11, a10]
            repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact ha9Row)
    have ea17 : RExecWithin rWSPD (rNatAdd rtTmp rtTmp rtR) a16 a17 1 :=
      exec_rNatAdd (rdata_set_regs_self _ _ _)
        (by dsimp [a16, a15, a14]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
            exact rdata_set_regs_self _ _ _)
    have ea18 : RExecWithin rWSPD (rStore rtTmp rwN) a17 a18 1 := by
      have hn : a17.regs rwN = .inl n := by
        dsimp [a17, a16, a15, a14, a13, a12, a11, a10]
        repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
        exact (hPresS a9 ha9Fr).1
      simpa [a18, hn] using exec_rStore (a := rtTmp) (s := rwN) (x :=
        a17) (rdata_set_regs_self _ _ _)
    have ea19 : RExecWithin rWSPD (rConstNat rtI 0) a18 a19 1 := exec_rConstNat rtI 0 a18
    have ea20 : RExecWithin rWSPD (rNatSub rtR rtLen rtVal2) a19 a20 1 :=
      exec_rNatSub
        (by dsimp [a19, a18, a17, a16, a15, a14, a13, a12, a11, a10]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
            exact (hPresS a9 ha9Fr).2.2.2.2.2.2.2.2)
        (by dsimp [a19, a18, a17, a16, a15, a14, a13, a12, a11]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
            exact rdata_set_regs_self _ _ _)
    have ha20Fr : ∀ reg, reg ∉ S → a20.regs reg = x.regs reg := fun reg hreg ↦ by
      dsimp [a20, a19, a18, a17, a16, a15, a14, a13, a12, a11, a10]
      repeat (first
        | rw [rdata_write_regs]
        | rw [rdata_set_of_not_mem hreg (by decide)])
      exact ha9Fr reg hreg
    have ha20J : a20.regs rtJ = .inl c := by
      dsimp [a20, a19, a18, a17, a16, a15, a14, a13, a12, a11, a10]
      repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
      exact ha9J
    have ha20Row : a20.regs rtRow = .inl (c * n) := by
      dsimp [a20, a19, a18, a17, a16, a15, a14, a13, a12, a11, a10]
      repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
      exact ha9Row
    have ha20Val2 : a20.regs rtVal2 = .inl 1 := by
      dsimp [a20, a19, a18, a17, a16, a15, a14, a13, a12, a11]
      repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
      exact rdata_set_regs_self _ _ _
    have ha20I : a20.regs rtI = .inl 0 := by
      dsimp [a20]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
    have ha20R : a20.regs rtR = .inl (m - 1) := rdata_set_regs_self _ _ _
    have ha20MemOther : ∀ a,
        (a < prevBase + c * n ∨ prevBase + c * n + n ≤ a) →
        (a < nextBase + c * n ∨ nextBase + c * n + n ≤ a) →
        a ≠ headBase + c → a ≠ tailBase + c → a20.mem a = st.mem a := by
      intro a hp hn hh ht
      dsimp [a20, a19, a18, a17, a16, a15, a14, a13, a12, a11, a10]
      repeat (first
        | rw [rdata_set_mem]
        | rw [rdata_write_mem_of_ne _ (by omega)])
      exact ha9Mem a hh (by omega)
    have ha20Head : a20.mem (headBase + c) = .inl p0 := by
      dsimp [a20, a19, a18, a17, a16, a15, a14, a13, a12, a11, a10]
      repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
      exact ha9Head
    have ha20Tail : a20.mem (tailBase + c) = .inl pLast := by
      dsimp [a20, a19, a18, a17, a16, a15]
      repeat (first
        | rw [rdata_set_mem]
        | rw [rdata_write_mem_of_ne _ (by omega)]
        | rw [rdata_write_mem_self])
    have ha20Prev0 : a20.mem (prevBase + c * n + p0) = .inl n := by
      dsimp [a20, a19, a18, a17, a16, a15, a14, a13, a12, a11, a10]
      repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
      exact ha9Prev0
    have ha20NextL : a20.mem (nextBase + c * n + pLast) = .inl n := by
      dsimp [a20, a19, a18]
      rw [rdata_write_mem_self]
    clear_value a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
    -- Inner loop linking `L[k]` and `L[k + 1]` for `k = 0 .. m - 2`.
    let Q : RData rWSPD → Prop := fun z ↦
      (∀ reg, reg ∉ S → z.regs reg = x.regs reg) ∧
      z.regs rtJ = .inl c ∧ z.regs rtRow = .inl (c * n) ∧
      z.regs rtVal2 = .inl 1 ∧ z.regs rtR = .inl (m - 1) ∧
      (∀ a, (a < prevBase + c * n ∨ prevBase + c * n + n ≤ a) →
        (a < nextBase + c * n ∨ nextBase + c * n + n ≤ a) →
        a ≠ headBase + c → a ≠ tailBase + c → z.mem a = st.mem a) ∧
      z.mem (headBase + c) = .inl p0 ∧
      z.mem (tailBase + c) = .inl pLast ∧
      z.mem (prevBase + c * n + p0) = .inl n ∧
      z.mem (nextBase + c * n + pLast) = .inl n ∧
      ∃ (k : ℕ) (hk : k ≤ m - 1),
        z.regs rtI = .inl k ∧
        (∀ t (ht : t < k),
          z.mem (nextBase + c * n + L[t]'(by omega)) = .inl (L[t + 1]'(by omega)) ∧
          z.mem (prevBase + c * n + L[t + 1]'(by omega)) = .inl (L[t]'(by omega)))
    let ν : RData rWSPD → ℕ := fun z ↦
      match z.regs rtI with
      | .inl k => (m - 1) - k
      | _ => 0
    have hQa20 : Q a20 :=
      ⟨ha20Fr, ha20J, ha20Row, ha20Val2, ha20R, ha20MemOther, ha20Head, ha20Tail,
        ha20Prev0, ha20NextL, 0, Nat.zero_le _, ha20I, fun _ h ↦ by omega⟩
    have hνa20 : ν a20 = m - 1 := by simp [ν, ha20I]
    have hInnerBody : ∀ z, Q z → (realRAMIS rWSPD).Holds (tNatLt rtI rtR) z →
        ∃ z', RExecWithin rWSPD
          (.seq (rNatAdd rtAddr rwOrd rtRow)
          (.seq (rNatAdd rtAddr rtAddr rtOff)
          (.seq (rNatAdd rtAddr rtAddr rtI)
          (.seq (rLoad rtVal1 rtAddr)
          (.seq (rNatAdd rtAddr rtAddr rtVal2)
          (.seq (rLoad rtTmp rtAddr)
          (.seq (rNatAdd rtAddr rwNext rtRow)
          (.seq (rNatAdd rtAddr rtAddr rtVal1)
          (.seq (rStore rtAddr rtTmp)
          (.seq (rNatAdd rtAddr rwPrev rtRow)
          (.seq (rNatAdd rtAddr rtAddr rtTmp)
          (.seq (rStore rtAddr rtVal1)
                (rNatAdd rtI rtI rtVal2))))))))))))) z z' 13 ∧ Q z' ∧ ν z' < ν z := by
      intro z hQ hInTest
      rcases hQ with ⟨hzFr, hzJ, hzRow, hzVal2, hzR, hzMemOther, hzHead, hzTail, hzPrev0, hzNextL,
        k, hkLe, hzI, hzLinks⟩
      have hkLt : k < m - 1 := (holds_tNatLt hzI hzR).mp hInTest
      have hpr := hPresS z hzFr
      set pk := L[k]'(by omega)
      set pk1 := L[k + 1]'(by omega)
      have hpkLt : pk < n := hLbnd pk (List.getElem_mem _)
      have hpk1Lt : pk1 < n := hLbnd pk1 (List.getElem_mem _)
      have hOrdZ : ∀ i (hi : i < m), z.mem (ordBase + c * n + off + i) =
        .inl (L[i]'(by omega)) := by
        intro i hi
        rw [hzMemOther _ (Or.inl (by omega)) (Or.inl (by omega)) (by omega) (by omega)]
        exact hSliceSt i (by omega)
      let b1 := z.set rtAddr (.inl (ordBase + c * n))
      let b2 := b1.set rtAddr (.inl (ordBase + c * n + off))
      let b3 := b2.set rtAddr (.inl (ordBase + c * n + off + k))
      let b4 := b3.set rtVal1 (.inl pk)
      let b5 := b4.set rtAddr (.inl (ordBase + c * n + off + k + 1))
      let b6 := b5.set rtTmp (.inl pk1)
      let b7 := b6.set rtAddr (.inl (nextBase + c * n))
      let b8 := b7.set rtAddr (.inl (nextBase + c * n + pk))
      let b9 := b8.write (nextBase + c * n + pk) (.inl pk1)
      let b10 := b9.set rtAddr (.inl (prevBase + c * n))
      let b11 := b10.set rtAddr (.inl (prevBase + c * n + pk1))
      let b12 := b11.write (prevBase + c * n + pk1) (.inl pk)
      let b13 := b12.set rtI (.inl (k + 1))
      have eb1 := exec_rNatAdd (d := rtAddr) hpr.2.2.1 hzRow
      have eb2 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtOff) b1 b2 1 :=
        exec_rNatAdd (rdata_set_regs_self _ _ _)
          (by dsimp [b1]; rw [rdata_set_regs_of_ne _ (by decide)]; exact hpr.2.2.2.2.2.2.2.1)
      have eb3 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtI) b2 b3 1 :=
        exec_rNatAdd (rdata_set_regs_self _ _ _)
          (by dsimp [b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hzI)
      have eb4 : RExecWithin rWSPD (rLoad rtVal1 rtAddr) b3 b4 1 := by
        have hm : b3.mem (ordBase + c * n + off + k) = .inl pk := hOrdZ k (by omega)
        simpa [b4, hm] using exec_rLoad (d := rtVal1) (a := rtAddr) (x :=
          b3) (rdata_set_regs_self _ _ _)
      have eb5 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtVal2) b4 b5 1 :=
        exec_rNatAdd
          (by dsimp [b4]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
          (by dsimp [b4, b3, b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hzVal2)
      have eb6 : RExecWithin rWSPD (rLoad rtTmp rtAddr) b5 b6 1 := by
        have hm : b5.mem (ordBase + c * n + off + k + 1) = .inl pk1 := by
          have ha : ordBase + c * n + off + k + 1 = ordBase + c * n + off + (k + 1) := by omega
          rw [ha]; exact hOrdZ (k + 1) (by omega)
        simpa [b6, hm] using exec_rLoad (d := rtTmp) (a := rtAddr) (x :=
          b5) (rdata_set_regs_self _ _ _)
      have eb7 : RExecWithin rWSPD (rNatAdd rtAddr rwNext rtRow) b6 b7 1 :=
        exec_rNatAdd
          (by dsimp [b6, b5, b4, b3, b2, b1]
              repeat rw [rdata_set_regs_of_ne _ (by decide)]
              exact hpr.2.2.2.2.1)
          (by dsimp [b6, b5, b4, b3, b2, b1]
              repeat rw [rdata_set_regs_of_ne _ (by decide)]
              exact hzRow)
      have eb8 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtVal1) b7 b8 1 :=
        exec_rNatAdd (rdata_set_regs_self _ _ _)
          (by dsimp [b7, b6, b5, b4]
              repeat rw [rdata_set_regs_of_ne _ (by decide)]
              exact rdata_set_regs_self _ _ _)
      have eb9 : RExecWithin rWSPD (rStore rtAddr rtTmp) b8 b9 1 := by
        have ht : b8.regs rtTmp = .inl pk1 := by
          dsimp [b8, b7]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact rdata_set_regs_self _ _ _
        simpa [b9, ht] using exec_rStore (a := rtAddr) (s := rtTmp) (x :=
          b8) (rdata_set_regs_self _ _ _)
      have eb10 : RExecWithin rWSPD (rNatAdd rtAddr rwPrev rtRow) b9 b10 1 :=
        exec_rNatAdd
          (by dsimp [b9, b8, b7, b6, b5, b4, b3, b2, b1]
              repeat rw [rdata_set_regs_of_ne _ (by decide)]
              exact hpr.2.2.2.1)
          (by dsimp [b9, b8, b7, b6, b5, b4, b3, b2, b1]
              repeat rw [rdata_set_regs_of_ne _ (by decide)]
              exact hzRow)
      have eb11 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtTmp) b10 b11 1 :=
        exec_rNatAdd (rdata_set_regs_self _ _ _)
          (by dsimp [b10, b9, b8, b7]
              repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
              exact rdata_set_regs_self _ _ _)
      have eb12 : RExecWithin rWSPD (rStore rtAddr rtVal1) b11 b12 1 := by
        have hv : b11.regs rtVal1 = .inl pk := by
          dsimp [b11, b10, b9, b8, b7, b6, b5]
          repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
          exact rdata_set_regs_self _ _ _
        simpa [b12, hv] using exec_rStore (a := rtAddr) (s := rtVal1) (x :=
          b11) (rdata_set_regs_self _ _ _)
      have eb13 : RExecWithin rWSPD (rNatAdd rtI rtI rtVal2) b12 b13 1 :=
        exec_rNatAdd
          (by dsimp [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
              repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
              exact hzI)
          (by dsimp [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
              repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
              exact hzVal2)
      have hInj := List.nodup_iff_injective_getElem.mp hLnd
      have hne_pk1_p0 : pk1 ≠ p0 := fun h ↦ by
        have := Fin.mk.inj (hInj (a₁ := ⟨k + 1, by omega⟩) (a₂ := ⟨0, by omega⟩) h)
        omega
      have hne_pk_pLast : pk ≠ pLast := fun h ↦ by
        have := Fin.mk.inj (hInj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨m - 1, by omega⟩) h)
        omega
      refine ⟨b13, (eb1.seq (eb2.seq (eb3.seq (eb4.seq (eb5.seq (eb6.seq (eb7.seq (eb8.seq
        (eb9.seq (eb10.seq (eb11.seq (eb12.seq eb13)))))))))))).mono (by linarith), ?_, ?_⟩
      · refine ⟨fun reg hreg ↦ by
            dsimp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
            repeat (first
              | rw [rdata_write_regs]
              | rw [rdata_set_of_not_mem hreg (by decide)])
            exact hzFr reg hreg,
          by dsimp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
             repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
             exact hzJ,
          by dsimp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
             repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
             exact hzRow,
          by dsimp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
             repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
             exact hzVal2,
          by dsimp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
             repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
             exact hzR,
          fun a hp hn hh ht ↦ by
            dsimp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
            repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
            exact hzMemOther a hp hn hh ht,
          by dsimp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
             repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
             exact hzHead,
          by dsimp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
             repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
             exact hzTail,
          by dsimp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
             repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
             exact hzPrev0,
          by dsimp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
             repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
             exact hzNextL,
          k + 1, hkLt, rdata_set_regs_self _ _ _, fun t ht ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | heq
        · have hne1 : L[t]'(by omega) ≠ pk := fun h ↦ by
            have := Fin.mk.inj (hInj (a₁ := ⟨t, by omega⟩) (a₂ := ⟨k, by omega⟩) h); omega
          have hne2 : L[t + 1]'(by omega) ≠ pk1 := fun h ↦ by
            have := Fin.mk.inj (hInj (a₁ := ⟨t + 1, by omega⟩) (a₂ := ⟨k + 1, by omega⟩) h); omega
          have hLt_lt : L[t]'(by omega) < n := hLbnd _ (List.getElem_mem _)
          have hLt1_lt : L[t + 1]'(by omega) < n := hLbnd _ (List.getElem_mem _)
          constructor
          · dsimp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
            repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
            exact (hzLinks t hlt).1
          · dsimp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
            repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
            exact (hzLinks t hlt).2
        · subst heq
          constructor
          · dsimp [b13, b12, b11, b10, b9]
            repeat (first
              | rw [rdata_set_mem]
              | rw [rdata_write_mem_of_ne _ (by omega)]
              | rw [rdata_write_mem_self])
          · dsimp [b13, b12]
            rw [rdata_write_mem_self]
      · simp only [ν, hzI, b13, rdata_set_regs_self]; omega
    obtain ⟨zEnd, eInLoop, ⟨hzeFr, hzeJ, _, hzeVal2, hzeR, hzeMemOther, hzeHead, hzeTail,
      hzePrev0, hzeNextL, kEnd, hkEndLe, hzeI, hzeLinks⟩, hInExit⟩ :=
      Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) Q ν hInnerBody hQa20
    have hkEndEq : kEnd = m - 1 := by
      have : ¬ kEnd < m - 1 := fun h ↦ hInExit ((holds_tNatLt hzeI hzeR).mpr h)
      omega
    subst hkEndEq
    let zNext := zEnd.set rtJ (.inl (c + 1))
    have eStepJ : RExecWithin rWSPD (rNatAdd rtJ rtJ rtVal2) zEnd zNext 1 :=
      exec_rNatAdd hzeJ hzeVal2
    refine ⟨zNext, ?_, ?_, ?_⟩
    · have eLoopStep := (eInLoop.seq eStepJ).mono (T₂ := (m - 1) * 15 + 3) (by rw [hνa20])
      have eTail1 := (ea10.seq (ea11.seq (ea12.seq (ea13.seq (ea14.seq (ea15.seq
          (ea16.seq (ea17.seq (ea18.seq (ea19.seq (ea20.seq eLoopStep))))))))))).mono
        (T₂ := (m - 1) * 15 + 14) (by omega)
      exact (ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq (ea6.seq
        (ea7.seq (ea8.seq (ea9.seq eTail1))))))))).mono (by omega)
    · refine ⟨fun reg hreg ↦ by
          dsimp [zNext]
          rw [rdata_set_of_not_mem hreg (by decide)]
          exact hzeFr reg hreg,
        fun a ha ↦ (hzeMemOther a (by omega) (by omega) (by omega) (by omega)).trans (hMemOut a ha),
        c + 1, hcLt, rdata_set_regs_self _ _ _, fun j' hj' ↦ ?_⟩
      by_cases hlt' : j'.val < c
      · have h1 : (j'.val + 1) * n ≤ c * n := Nat.mul_le_mul_right n hlt'
        rw [Nat.add_mul, Nat.one_mul] at h1
        exact (hDone j' hlt').agree
          (fun a ha1 ha2 ↦ hzeMemOther a (Or.inl (by omega)) (Or.inl (by omega)) (by omega)
            (by omega))
          (fun a ha1 ha2 ↦ hzeMemOther a (Or.inr (by omega)) (Or.inl (by omega)) (by omega)
            (by omega))
          (hzeMemOther _ (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega))
          (hzeMemOther _ (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega))
      · have heq : j' = jc := Fin.ext (by dsimp [jc]; omega)
        subst j'
        change OneDLLAt zEnd.mem prevBase nextBase headBase tailBase n c L
        refine ⟨hLne, hLnd, hLbnd, by simpa [p0, hHeadVal] using hzeHead,
          by simpa [pLast, hLastVal] using hzeTail, fun idx hidx ↦ ⟨?_, ?_⟩⟩
        · by_cases h0 : idx = 0
          · subst h0; simpa [p0] using hzePrev0
          · rw [dite_eq_right h0]
            have hidx1 : idx - 1 < m - 1 := by omega
            have heq1 : idx - 1 + 1 = idx := by omega
            simpa [heq1] using (hzeLinks (idx - 1) hidx1).2
        · by_cases hl : idx + 1 = L.length
          · rw [dite_eq_left hl]
            have heqL : idx = m - 1 := by omega
            subst heqL; exact hzeNextL
          · rw [dite_eq_right hl]
            exact (hzeLinks idx (by omega)).1
    · simp only [μ, hJ_st, zNext, rdata_set_regs_self]; omega
  obtain ⟨y, eLoop, ⟨hFrY, hMemY, c, hcLe, hJY, hDoneY⟩, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) P μ hbody hPx1
  have hDY : y.regs rwD = .inl d := (hFrY rwD (by decide)).trans hD
  have hcEq : c = d := by
    have : ¬ c < d := fun h ↦ hExit ((holds_tNatLt hJY hDY).mpr h)
    omega
  subst hcEq
  refine ⟨y, ?_, hFrY, hMemY, fun j ↦ hDoneY j j.isLt⟩
  have eAll : RExecWithin rWSPD wspdBuildDLLCode x y (1 + (μ x1 * (15 * m + 25) + 2)) := by
    have h0 := (eInit.seq eLoop)
    have heq : 15 * m + 23 + 2 = 15 * m + 25 := by omega
    rw [heq] at h0
    exact h0.mono (by omega)
  rw [hμx1] at eAll
  exact eAll.mono (by omega)

/-! ### Subroutine 2: `wspdUnlinkPointCode` (`O(d)`) -/

/-- Unlink point `rtPt` from all `d` doubly-linked lists in `O(d)` steps. -/
def wspdUnlinkPointCode : RCode rWSPD :=
  .seq (rConstNat rtJ 0)
  (.seq (rConstNat rtVal2 1)
  (.loop (tNatLt rtJ rwD)
    (.seq (rNatMul rtRow rtJ rwN)
    (.seq (rNatAdd rtAddr rwPrev rtRow)
    (.seq (rNatAdd rtAddr rtAddr rtPt)
    (.seq (rLoad rtI rtAddr)
    (.seq (rNatAdd rtAddr rwNext rtRow)
    (.seq (rNatAdd rtAddr rtAddr rtPt)
    (.seq (rLoad rtR rtAddr)
    (.seq (.branch (tNatEq rtI rwN)
            (.seq (rNatAdd rtAddr rwHead rtJ) (rStore rtAddr rtR))
            (.seq (rNatAdd rtAddr rwNext rtRow)
            (.seq (rNatAdd rtAddr rtAddr rtI) (rStore rtAddr rtR))))
    (.seq (.branch (tNatEq rtR rwN)
            (.seq (rNatAdd rtAddr rwTail rtJ) (rStore rtAddr rtI))
            (.seq (rNatAdd rtAddr rwPrev rtRow)
            (.seq (rNatAdd rtAddr rtAddr rtR) (rStore rtAddr rtI))))
          (rNatAdd rtJ rtJ rtVal2))))))))))))

theorem exec_wspdUnlinkPointCode {d : ℕ} {x : RData rWSPD}
    {n prevBase nextBase headBase tailBase p : ℕ}
    {lists : Fin d → List ℕ}
    (hN : x.regs rwN = .inl n) (hD : x.regs rwD = .inl d)
    (hPrev : x.regs rwPrev = .inl prevBase) (hNext : x.regs rwNext = .inl nextBase)
    (hHead : x.regs rwHead = .inl headBase) (hTail : x.regs rwTail = .inl tailBase)
    (hPt : x.regs rtPt = .inl p)
    (hDLL : ∀ j : Fin d, OneDLLAt x.mem prevBase nextBase headBase tailBase n j.val (lists j))
    (hMemP : ∀ j : Fin d, p ∈ lists j)
    (hLen2 : ∀ j : Fin d, 2 ≤ (lists j).length)
    (hDisjPN : prevBase + d * n ≤ nextBase)
    (hDisjNH : nextBase + d * n ≤ headBase)
    (hDisjHT : headBase + d ≤ tailBase) :
    ∃ y : RData rWSPD,
      RExecWithin rWSPD wspdUnlinkPointCode x y (22 * d + 4) ∧
      (∀ reg, reg ∉ ([rtJ, rtI, rtR, rtRow, rtAddr, rtVal2] : List (Fin rWSPD)) →
        y.regs reg = x.regs reg) ∧
      (∀ a, a < prevBase ∨ tailBase + d ≤ a → y.mem a = x.mem a) ∧
      (∀ j : Fin d,
        OneDLLAt y.mem prevBase nextBase headBase tailBase n j.val ((lists j).erase p)) := by
  let S : List (Fin rWSPD) := [rtJ, rtI, rtR, rtRow, rtAddr, rtVal2]
  let P : RData rWSPD → Prop := fun st ↦
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    st.regs rtVal2 = .inl 1 ∧
    (∀ a, a < prevBase ∨ tailBase + d ≤ a → st.mem a = x.mem a) ∧
    ∃ c ≤ d,
      st.regs rtJ = .inl c ∧
      (∀ j : Fin d, j.val < c →
        OneDLLAt st.mem prevBase nextBase headBase tailBase n j.val ((lists j).erase p)) ∧
      (∀ j : Fin d, c ≤ j.val →
        OneDLLAt st.mem prevBase nextBase headBase tailBase n j.val (lists j))
  let μ : RData rWSPD → ℕ := fun st ↦
    match st.regs rtJ with
    | .inl c => d - c
    | _ => 0
  let x1 := x.set rtJ (.inl 0)
  let x2 := x1.set rtVal2 (.inl 1)
  have e1 := exec_rConstNat rtJ 0 x
  have e2 := exec_rConstNat rtVal2 1 x1
  have hPx2 : P x2 :=
    ⟨fun reg hreg ↦ by
        dsimp [x2, x1]
        repeat rw [rdata_set_of_not_mem hreg (by decide)],
      rdata_set_regs_self _ _ _, fun _ _ ↦ rfl, 0, Nat.zero_le d,
      by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self],
      fun _ h ↦ by omega, fun j _ ↦ hDLL j⟩
  have hμx2 : μ x2 = d := by
    have hj : x2.regs rtJ = .inl 0 := by
      dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
    simp [μ, hj]
  have hbody : ∀ st, P st → (realRAMIS rWSPD).Holds (tNatLt rtJ rwD) st →
      ∃ st', RExecWithin rWSPD
        (.seq (rNatMul rtRow rtJ rwN)
        (.seq (rNatAdd rtAddr rwPrev rtRow)
        (.seq (rNatAdd rtAddr rtAddr rtPt)
        (.seq (rLoad rtI rtAddr)
        (.seq (rNatAdd rtAddr rwNext rtRow)
        (.seq (rNatAdd rtAddr rtAddr rtPt)
        (.seq (rLoad rtR rtAddr)
        (.seq (.branch (tNatEq rtI rwN)
                (.seq (rNatAdd rtAddr rwHead rtJ) (rStore rtAddr rtR))
                (.seq (rNatAdd rtAddr rwNext rtRow)
                (.seq (rNatAdd rtAddr rtAddr rtI) (rStore rtAddr rtR))))
        (.seq (.branch (tNatEq rtR rwN)
                (.seq (rNatAdd rtAddr rwTail rtJ) (rStore rtAddr rtI))
                (.seq (rNatAdd rtAddr rwPrev rtRow)
                (.seq (rNatAdd rtAddr rtAddr rtR) (rStore rtAddr rtI))))
              (rNatAdd rtJ rtJ rtVal2)))))))))) st st' 20 ∧ P st' ∧ μ st' < μ st := by
    intro st ⟨hFr, hV2, hMemOut, c, hcLe, hJ_st, hDone, hTodo⟩ hTest
    have hD_st : st.regs rwD = .inl d := (hFr rwD (by decide)).trans hD
    have hN_st : st.regs rwN = .inl n := (hFr rwN (by decide)).trans hN
    have hPrev_st : st.regs rwPrev = .inl prevBase := (hFr rwPrev (by decide)).trans hPrev
    have hNext_st : st.regs rwNext = .inl nextBase := (hFr rwNext (by decide)).trans hNext
    have hHead_st : st.regs rwHead = .inl headBase := (hFr rwHead (by decide)).trans hHead
    have hTail_st : st.regs rwTail = .inl tailBase := (hFr rwTail (by decide)).trans hTail
    have hPt_st : st.regs rtPt = .inl p := (hFr rtPt (by decide)).trans hPt
    have hcLt : c < d := (holds_tNatLt hJ_st hD_st).mp hTest
    let jc : Fin d := ⟨c, hcLt⟩
    let L : List ℕ := lists jc
    have hL2 : 2 ≤ L.length := hLen2 jc
    obtain ⟨hLne, hLnd, hLbnd, hLh, hLt, hLinks⟩ :
        OneDLLAt st.mem prevBase nextBase headBase tailBase n c L := hTodo jc le_rfl
    obtain ⟨idx, hidxLt, hpEq⟩ : ∃ (i : ℕ) (h : i < L.length), L[i]'h = p :=
      List.getElem_of_mem (hMemP jc)
    have hcn1 : (c + 1) * n ≤ d * n := Nat.mul_le_mul_right n hcLt
    have hcn_le : c * n + n ≤ d * n := by rwa [Nat.add_mul, Nat.one_mul] at hcn1
    set pv : ℕ := if h0 : idx = 0 then n else L[idx - 1]'(by omega)
    set nx : ℕ := if hl : idx + 1 = L.length then n else L[idx + 1]'(by omega)
    have hPvMem : st.mem (prevBase + c * n + p) = .inl pv := by
      simpa [hpEq, pv] using (hLinks idx hidxLt).1
    have hNxMem : st.mem (nextBase + c * n + p) = .inl nx := by
      simpa [hpEq, nx] using (hLinks idx hidxLt).2
    have hPvLt : idx ≠ 0 → pv < n := fun h0 ↦ by
      simp only [pv, dite_eq_right h0]; exact hLbnd _ (List.getElem_mem _)
    have hNxLt : idx + 1 ≠ L.length → nx < n := fun hl ↦ by
      simp only [nx, dite_eq_right hl]; exact hLbnd _ (List.getElem_mem _)
    let a1 := st.set rtRow (.inl (c * n))
    let a2 := a1.set rtAddr (.inl (prevBase + c * n))
    let a3 := a2.set rtAddr (.inl (prevBase + c * n + p))
    let a4 := a3.set rtI (.inl pv)
    let a5 := a4.set rtAddr (.inl (nextBase + c * n))
    let a6 := a5.set rtAddr (.inl (nextBase + c * n + p))
    let a7 := a6.set rtR (.inl nx)
    have ea1 := exec_rNatMul (d := rtRow) hJ_st hN_st
    have ea2 : RExecWithin rWSPD (rNatAdd rtAddr rwPrev rtRow) a1 a2 1 :=
      exec_rNatAdd (by dsimp [a1]; rw [rdata_set_regs_of_ne _ (by decide), hPrev_st])
        (rdata_set_regs_self _ _ _)
    have ea3 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtPt) a2 a3 1 :=
      exec_rNatAdd (rdata_set_regs_self _ _ _)
        (by dsimp [a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hPt_st)
    have ea4 : RExecWithin rWSPD (rLoad rtI rtAddr) a3 a4 1 := by
      have hm : a3.mem (prevBase + c * n + p) = .inl pv := hPvMem
      simpa [a4, hm] using exec_rLoad (d := rtI) (a := rtAddr) (x := a3) (rdata_set_regs_self _ _ _)
    have ea5 : RExecWithin rWSPD (rNatAdd rtAddr rwNext rtRow) a4 a5 1 :=
      exec_rNatAdd
        (by dsimp [a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hNext_st)
        (by dsimp [a4, a3, a2, a1]
            repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact rdata_set_regs_self _ _ _)
    have ea6 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtPt) a5 a6 1 :=
      exec_rNatAdd (rdata_set_regs_self _ _ _)
        (by dsimp [a5, a4, a3, a2,
          a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hPt_st)
    have ea7 : RExecWithin rWSPD (rLoad rtR rtAddr) a6 a7 1 := by
      have hm : a6.mem (nextBase + c * n + p) = .inl nx := hNxMem
      simpa [a7, hm] using exec_rLoad (d := rtR) (a := rtAddr) (x := a6) (rdata_set_regs_self _ _ _)
    have ha7Fr : ∀ reg, reg ∉ S → a7.regs reg = x.regs reg := fun reg hreg ↦ by
      dsimp [a7, a6, a5, a4, a3, a2, a1]
      repeat rw [rdata_set_of_not_mem hreg (by decide)]
      exact hFr reg hreg
    have ha7J : a7.regs rtJ = .inl c := by
      dsimp [a7, a6, a5, a4, a3, a2,
        a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hJ_st
    have ha7Row : a7.regs rtRow = .inl (c * n) := by
      dsimp [a7, a6, a5, a4, a3, a2]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    have ha7I : a7.regs rtI = .inl pv := by
      dsimp [a7, a6, a5]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    have ha7R : a7.regs rtR = .inl nx := rdata_set_regs_self _ _ _
    have ha7V2 : a7.regs rtVal2 = .inl 1 := by
      dsimp [a7, a6, a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hV2
    have ha7Mem : a7.mem = st.mem := rfl
    clear_value a7
    -- Branch 1: update `head[c]` (if `pv = n`) or `next[c*n + pv]` (otherwise) to `nx`.
    have hPvEqN : pv = n ↔ idx = 0 := by
      by_cases h0 : idx = 0
      · simp [pv, h0]
      · have hlt : L[idx - 1]'(by omega) < n := hLbnd _ (List.getElem_mem _)
        simp [pv, h0]; omega
    have hNxEqN : nx = n ↔ idx + 1 = L.length := by
      by_cases hl : idx + 1 = L.length
      · simp [nx, hl]
      · have hlt : L[idx + 1]'(by omega) < n := hLbnd _ (List.getElem_mem _)
        simp [nx, hl]; omega
    have hBr1 : ∃ b1 : RData rWSPD,
        RExecWithin rWSPD
          (.branch (tNatEq rtI rwN)
            (.seq (rNatAdd rtAddr rwHead rtJ) (rStore rtAddr rtR))
            (.seq (rNatAdd rtAddr rwNext rtRow)
            (.seq (rNatAdd rtAddr rtAddr rtI) (rStore rtAddr rtR)))) a7 b1 5 ∧
        (∀ reg, reg ≠ rtAddr → b1.regs reg = a7.regs reg) ∧
        b1.mem = Function.update st.mem
          (if idx = 0 then headBase + c else nextBase + c * n + pv) (.inl nx) := by
      have ha7N : a7.regs rwN = .inl n := (ha7Fr rwN (by decide)).trans hN
      by_cases h0 : idx = 0
      · have hHold : (realRAMIS rWSPD).Holds (tNatEq rtI rwN) a7 :=
          (holds_tNatEq ha7I ha7N).mpr (hPvEqN.mpr h0)
        let u1 := a7.set rtAddr (.inl (headBase + c))
        let u2 := u1.write (headBase + c) (.inl nx)
        have eu1 := exec_rNatAdd (d := rtAddr) ((ha7Fr rwHead (by decide)).trans hHead) ha7J
        have eu2 : RExecWithin rWSPD (rStore rtAddr rtR) u1 u2 1 := by
          have hr : u1.regs rtR = .inl nx := by
            dsimp [u1]; rw [rdata_set_regs_of_ne _ (by decide), ha7R]
          simpa [u2, hr] using exec_rStore (a := rtAddr) (s := rtR) (x :=
            u1) (rdata_set_regs_self _ _ _)
        refine ⟨u2, (Cslib.Program.ExecWithin.branch_pos hHold (eu1.seq eu2)).mono (by omega),
          fun reg hne ↦ by dsimp [u2, u1]; rw [rdata_set_regs_of_ne _ hne],
          by simp [u2, u1, h0, Cslib.GenericRAM.Data.write, ha7Mem]⟩
      · have hNHold : ¬ (realRAMIS rWSPD).Holds (tNatEq rtI rwN) a7 := by
          rw [holds_tNatEq ha7I ha7N]; exact mt hPvEqN.mp h0
        let u1 := a7.set rtAddr (.inl (nextBase + c * n))
        let u2 := u1.set rtAddr (.inl (nextBase + c * n + pv))
        let u3 := u2.write (nextBase + c * n + pv) (.inl nx)
        have eu1 := exec_rNatAdd (d := rtAddr) ((ha7Fr rwNext (by decide)).trans hNext) ha7Row
        have eu2 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtI) u1 u2 1 :=
          exec_rNatAdd (rdata_set_regs_self _ _ _)
            (by dsimp [u1]; rw [rdata_set_regs_of_ne _ (by decide), ha7I])
        have eu3 : RExecWithin rWSPD (rStore rtAddr rtR) u2 u3 1 := by
          have hr : u2.regs rtR = .inl nx := by
            dsimp [u2, u1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact ha7R
          simpa [u3, hr] using exec_rStore (a := rtAddr) (s := rtR) (x :=
            u2) (rdata_set_regs_self _ _ _)
        refine ⟨u3,
          (Cslib.Program.ExecWithin.branch_neg hNHold (eu1.seq (eu2.seq eu3))).mono (by omega),
          fun reg hne ↦ by
            dsimp [u3, u2, u1]
            rw [rdata_set_regs_of_ne _ hne, rdata_set_regs_of_ne _ hne],
          by simp [u3, u2, u1, h0, Cslib.GenericRAM.Data.write, ha7Mem]⟩
    obtain ⟨b1, eb1, hb1Regs, hb1Mem⟩ := hBr1
    -- Branch 2: update `tail[c]` (if `nx = n`) or `prev[c*n + nx]` (otherwise) to `pv`.
    have hBr2 : ∃ b2 : RData rWSPD,
        RExecWithin rWSPD
          (.branch (tNatEq rtR rwN)
            (.seq (rNatAdd rtAddr rwTail rtJ) (rStore rtAddr rtI))
            (.seq (rNatAdd rtAddr rwPrev rtRow)
            (.seq (rNatAdd rtAddr rtAddr rtR) (rStore rtAddr rtI)))) b1 b2 5 ∧
        (∀ reg, reg ≠ rtAddr → b2.regs reg = a7.regs reg) ∧
        b2.mem = Function.update b1.mem
          (if idx + 1 = L.length then tailBase + c else prevBase + c * n + nx) (.inl pv) := by
      have hb1N : b1.regs rwN = .inl n :=
        (hb1Regs rwN (by decide)).trans ((ha7Fr rwN (by decide)).trans hN)
      have hb1R : b1.regs rtR = .inl nx := (hb1Regs rtR (by decide)).trans ha7R
      have hb1I : b1.regs rtI = .inl pv := (hb1Regs rtI (by decide)).trans ha7I
      have hb1J : b1.regs rtJ = .inl c := (hb1Regs rtJ (by decide)).trans ha7J
      have hb1Row : b1.regs rtRow = .inl (c * n) := (hb1Regs rtRow (by decide)).trans ha7Row
      by_cases hl : idx + 1 = L.length
      · have hHold : (realRAMIS rWSPD).Holds (tNatEq rtR rwN) b1 :=
          (holds_tNatEq hb1R hb1N).mpr (hNxEqN.mpr hl)
        let u1 := b1.set rtAddr (.inl (tailBase + c))
        let u2 := u1.write (tailBase + c) (.inl pv)
        have eu1 := exec_rNatAdd (d := rtAddr)
          ((hb1Regs rwTail (by decide)).trans ((ha7Fr rwTail (by decide)).trans hTail)) hb1J
        have eu2 : RExecWithin rWSPD (rStore rtAddr rtI) u1 u2 1 := by
          have hi : u1.regs rtI = .inl pv := by
            dsimp [u1]; rw [rdata_set_regs_of_ne _ (by decide), hb1I]
          simpa [u2, hi] using exec_rStore (a := rtAddr) (s := rtI) (x :=
            u1) (rdata_set_regs_self _ _ _)
        refine ⟨u2, (Cslib.Program.ExecWithin.branch_pos hHold (eu1.seq eu2)).mono (by omega),
          fun reg hne ↦ by
            dsimp [u2, u1]; rw [rdata_set_regs_of_ne _ hne, hb1Regs reg hne],
          by simp [u2, u1, hl, Cslib.GenericRAM.Data.write]⟩
      · have hNHold : ¬ (realRAMIS rWSPD).Holds (tNatEq rtR rwN) b1 := by
          rw [holds_tNatEq hb1R hb1N]; exact mt hNxEqN.mp hl
        let u1 := b1.set rtAddr (.inl (prevBase + c * n))
        let u2 := u1.set rtAddr (.inl (prevBase + c * n + nx))
        let u3 := u2.write (prevBase + c * n + nx) (.inl pv)
        have eu1 := exec_rNatAdd (d := rtAddr)
          ((hb1Regs rwPrev (by decide)).trans ((ha7Fr rwPrev (by decide)).trans hPrev)) hb1Row
        have eu2 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtR) u1 u2 1 :=
          exec_rNatAdd (rdata_set_regs_self _ _ _)
            (by dsimp [u1]; rw [rdata_set_regs_of_ne _ (by decide), hb1R])
        have eu3 : RExecWithin rWSPD (rStore rtAddr rtI) u2 u3 1 := by
          have hi : u2.regs rtI = .inl pv := by
            dsimp [u2, u1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hb1I
          simpa [u3, hi] using exec_rStore (a := rtAddr) (s := rtI) (x :=
            u2) (rdata_set_regs_self _ _ _)
        refine ⟨u3,
          (Cslib.Program.ExecWithin.branch_neg hNHold (eu1.seq (eu2.seq eu3))).mono (by omega),
          fun reg hne ↦ by
            dsimp [u3, u2, u1]
            rw [rdata_set_regs_of_ne _ hne, rdata_set_regs_of_ne _ hne, hb1Regs reg hne],
          by simp [u3, u2, u1, hl, Cslib.GenericRAM.Data.write]⟩
    obtain ⟨b2, eb2, hb2Regs, hb2Mem⟩ := hBr2
    let b3 := b2.set rtJ (.inl (c + 1))
    have eb3 : RExecWithin rWSPD (rNatAdd rtJ rtJ rtVal2) b2 b3 1 :=
      exec_rNatAdd ((hb2Regs rtJ (by decide)).trans ha7J) ((hb2Regs rtVal2 (by decide)).trans ha7V2)
    -- Prove `b3.mem` agrees outside row `c` and satisfies `OneDLLAt` for `L.erase p`.
    have hAddr1In : (if idx = 0 then headBase + c else nextBase + c * n + pv) ∈
        Set.Ico prevBase (tailBase + d) := by
      split_ifs with h0
      · exact ⟨by omega, by omega⟩
      · have hpvLt : pv < n := hPvLt h0
        exact ⟨by omega, by omega⟩
    have hAddr2In : (if idx + 1 = L.length then tailBase + c else prevBase + c * n + nx) ∈
        Set.Ico prevBase (tailBase + d) := by
      split_ifs with hl
      · exact ⟨by omega, by omega⟩
      · have hnxLt : nx < n := hNxLt hl
        exact ⟨by omega, by omega⟩
    have hEraseEq : L.erase p = L.eraseIdx idx := by
      rw [← hpEq, List.Nodup.erase_getElem hLnd idx hidxLt]
    have hMemOtherC : ∀ a,
        (a < prevBase + c * n ∨ prevBase + c * n + n ≤ a) →
        (a < nextBase + c * n ∨ nextBase + c * n + n ≤ a) →
        a ≠ headBase + c → a ≠ tailBase + c → b3.mem a = st.mem a := by
      intro a hp hn hh ht
      change b2.mem a = st.mem a
      rw [hb2Mem, hb1Mem]
      have hne2 : a ≠ (if idx + 1 = L.length then tailBase + c else prevBase + c * n + nx) := by
        split_ifs with hl
        · exact ht
        · have hnxLt : nx < n := hNxLt hl
          omega
      have hne1 : a ≠ (if idx = 0 then headBase + c else nextBase + c * n + pv) := by
        split_ifs with h0
        · exact hh
        · have hpvLt : pv < n := hPvLt h0
          omega
      rw [Function.update_of_ne hne2, Function.update_of_ne hne1]
    have hOneErase : OneDLLAt b3.mem prevBase nextBase headBase tailBase n c (L.erase p) := by
      rw [hEraseEq]
      have hLenE : (L.eraseIdx idx).length = L.length - 1 := by
        rw [List.length_eraseIdx_of_lt hidxLt]
      have hEne : L.eraseIdx idx ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hEnd : (L.eraseIdx idx).Nodup := hLnd.eraseIdx idx
      have hEbnd : ∀ q ∈ L.eraseIdx idx, q < n := fun q hq ↦
        hLbnd q (List.mem_of_mem_eraseIdx hq)
      have hGetE : ∀ (k : ℕ) (hk : k < (L.eraseIdx idx).length),
          (L.eraseIdx idx)[k]'hk =
            if hlt : k < idx then L[k]'(by omega) else L[k + 1]'(by omega) := fun k hk ↦ by
        by_cases hlt : k < idx
        · rw [dite_eq_left hlt, List.getElem_eraseIdx_of_lt hk hlt]
        · rw [dite_eq_right hlt, List.getElem_eraseIdx_of_ge hk (by omega)]
      have hInj := List.nodup_iff_injective_getElem.mp hLnd
      have hAddr12Ne : (if idx + 1 = L.length then tailBase + c else prevBase + c * n + nx) ≠
          (if idx = 0 then headBase + c else nextBase + c * n + pv) := by
        split_ifs with hl h0 h0
        · omega
        · have hpvLt : pv < n := hPvLt h0
          omega
        · have hnxLt : nx < n := hNxLt hl
          omega
        · have hpvLt : pv < n := hPvLt h0
          have hnxLt : nx < n := hNxLt hl
          omega
      refine ⟨hEne, hEnd, hEbnd, ?_, ?_, fun k hk ↦ ⟨?_, ?_⟩⟩
      · -- Head of `L.eraseIdx idx`
        rw [List.head_eq_getElem hEne, hGetE 0 (by omega)]
        change b2.mem (headBase + c) = _
        rw [hb2Mem, hb1Mem]
        have hne2 : headBase + c ≠ (if idx + 1 =
          L.length then tailBase + c else prevBase + c * n + nx) := by
          split_ifs with hl
          · omega
          · have hnxLt : nx < n := hNxLt hl
            omega
        rw [Function.update_of_ne hne2]
        by_cases h0 : idx = 0
        · subst h0
          simp only [↓reduceIte, Function.update_self, Nat.not_lt_zero, ↓reduceDIte, zero_add]
          have hnl : ¬ (0 + 1 = L.length) := by omega
          simp [nx, hnl]
        · have hpos : 0 < idx := by omega
          have hne1 : headBase + c ≠ nextBase + c * n + pv := by
            have hpvLt : pv < n := hPvLt h0
            omega
          rw [ite_eq_right h0, dite_eq_left hpos, Function.update_of_ne hne1]
          simpa [List.head_eq_getElem hLne] using hLh
      · -- Tail of `L.eraseIdx idx`
        rw [List.getLast_eq_getElem hEne, hGetE _ (by omega)]
        change b2.mem (tailBase + c) = _
        rw [hb2Mem, hb1Mem]
        by_cases hl : idx + 1 = L.length
        · rw [ite_eq_left hl, Function.update_self, dite_eq_left (by omega)]
          have h0 : idx ≠ 0 := by omega
          simp only [pv, dite_eq_right h0]
          congr 2; omega
        · have hne2 : tailBase + c ≠ prevBase + c * n + nx := by
            have hnxLt : nx < n := hNxLt hl
            omega
          rw [ite_eq_right hl, Function.update_of_ne hne2]
          have hne1 : tailBase + c ≠ (if idx = 0 then headBase + c else nextBase + c * n + pv) := by
            split_ifs with h0
            · omega
            · have hpvLt : pv < n := hPvLt h0
              omega
          rw [Function.update_of_ne hne1, dite_eq_right (by omega)]
          have hlast := hLt
          rw [List.getLast_eq_getElem hLne] at hlast
          simpa [show (L.eraseIdx idx).length - 1 + 1 = L.length - 1 by omega] using hlast
      · -- `prev` of `(L.eraseIdx idx)[k]`
        change b2.mem _ = _
        rw [hb2Mem, hb1Mem]
        by_cases hlt : k < idx
        · rw [hGetE k hk, dite_eq_left hlt]
          have hne2 : prevBase + c * n + L[k]'(by omega) ≠
              (if idx + 1 = L.length then tailBase + c else prevBase + c * n + nx) := by
            split_ifs with hl
            · have hkl : L[k]'(by omega) < n := hLbnd _ (List.getElem_mem _)
              omega
            · intro heq
              have heq' : L[k]'(by omega) = L[idx + 1]'(by omega) := by
                simp only [nx, dite_eq_right hl] at heq; omega
              have := Fin.mk.inj (hInj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨idx + 1, by omega⟩) heq')
              omega
          have hne1 : prevBase + c * n + L[k]'(by omega) ≠
              (if idx = 0 then headBase + c else nextBase + c * n + pv) := by
            have hkl : L[k]'(by omega) < n := hLbnd _ (List.getElem_mem _)
            split_ifs with h0
            · omega
            · have hpvLt : pv < n := hPvLt h0
              omega
          rw [Function.update_of_ne hne2, Function.update_of_ne hne1]
          have hlk := (hLinks k (by omega)).1
          by_cases hk0 : k = 0
          · subst hk0; simpa using hlk
          · rw [dite_eq_right hk0, hGetE (k - 1) (by omega), dite_eq_left (by omega)]
            simpa [hk0] using hlk
        · rw [hGetE k hk, dite_eq_right hlt]
          by_cases hkeq : k = idx
          · subst hkeq
            have hnl : ¬ (k + 1 = L.length) := by omega
            have hnxEq : nx = L[k + 1]'(by omega) := by simp [nx, hnl]
            rw [ite_eq_right hnl, ← hnxEq, Function.update_self]
            by_cases hk0 : k = 0
            · subst hk0; simp [pv]
            · rw [dite_eq_right hk0, hGetE (k - 1) (by omega), dite_eq_left (by omega)]
              simp [pv, hk0]
          · have hne2 : prevBase + c * n + L[k + 1]'(by omega) ≠
                (if idx + 1 = L.length then tailBase + c else prevBase + c * n + nx) := by
              split_ifs with hl
              · have hkl : L[k + 1]'(by omega) < n := hLbnd _ (List.getElem_mem _)
                omega
              · intro heq
                have heq' : L[k + 1]'(by omega) = L[idx + 1]'(by omega) := by
                  simp only [nx, dite_eq_right hl] at heq; omega
                have := Fin.mk.inj (hInj (a₁ := ⟨k + 1, by omega⟩) (a₂ := ⟨idx + 1, by omega⟩) heq')
                omega
            have hne1 : prevBase + c * n + L[k + 1]'(by omega) ≠
                (if idx = 0 then headBase + c else nextBase + c * n + pv) := by
              have hkl : L[k + 1]'(by omega) < n := hLbnd _ (List.getElem_mem _)
              split_ifs with h0
              · omega
              · have hpvLt : pv < n := hPvLt h0
                omega
            rw [Function.update_of_ne hne2, Function.update_of_ne hne1]
            have hlk := (hLinks (k + 1) (by omega)).1
            have hk0 : k ≠ 0 := by omega
            rw [dite_eq_right hk0, hGetE (k - 1) (by omega), dite_eq_right (by omega)]
            have hsub : k - 1 + 1 = k := by omega
            simpa [hsub] using hlk
      · -- `next` of `(L.eraseIdx idx)[k]`
        change b2.mem _ = _
        rw [hb2Mem, hb1Mem]
        by_cases hlt : k < idx
        · rw [hGetE k hk, dite_eq_left hlt]
          have hkl : L[k]'(by omega) < n := hLbnd _ (List.getElem_mem _)
          have hne2 : nextBase + c * n + L[k]'(by omega) ≠
              (if idx + 1 = L.length then tailBase + c else prevBase + c * n + nx) := by
            split_ifs with hl
            · omega
            · have hnxLt : nx < n := hNxLt hl
              omega
          rw [Function.update_of_ne hne2]
          by_cases hpred : k + 1 = idx
          · have h0 : idx ≠ 0 := by omega
            have hpvEq : pv = L[k]'(by omega) := by
              simp only [pv, dite_eq_right h0]; congr 1; omega
            rw [ite_eq_right h0, ← hpvEq, Function.update_self]
            by_cases hklast : k + 1 = (L.eraseIdx idx).length
            · rw [dite_eq_left hklast]
              have hl : idx + 1 = L.length := by omega
              simp [nx, hl]
            · rw [dite_eq_right hklast, hGetE (k + 1) (by omega), dite_eq_right (by omega)]
              have hnl : ¬ (idx + 1 = L.length) := by omega
              simp only [nx, dite_eq_right hnl]; congr 2; omega
          · have hne1 : nextBase + c * n + L[k]'(by omega) ≠
                (if idx = 0 then headBase + c else nextBase + c * n + pv) := by
              split_ifs with h0
              · omega
              · intro heq
                have heq' : L[k]'(by omega) = L[idx - 1]'(by omega) := by
                  simp only [pv, dite_eq_right h0] at heq; omega
                have := Fin.mk.inj (hInj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨idx - 1, by omega⟩) heq')
                omega
            rw [Function.update_of_ne hne1]
            have hlk := (hLinks k (by omega)).2
            have hklast : k + 1 ≠ (L.eraseIdx idx).length := by omega
            rw [dite_eq_right hklast, hGetE (k + 1) (by omega), dite_eq_left (by omega)]
            have hkl2 : k + 1 ≠ L.length := by omega
            rw [dite_eq_right hkl2] at hlk
            exact hlk
        · rw [hGetE k hk, dite_eq_right hlt]
          have hkl : L[k + 1]'(by omega) < n := hLbnd _ (List.getElem_mem _)
          have hne2 : nextBase + c * n + L[k + 1]'(by omega) ≠
              (if idx + 1 = L.length then tailBase + c else prevBase + c * n + nx) := by
            split_ifs with hl
            · omega
            · have hnxLt : nx < n := hNxLt hl
              omega
          have hne1 : nextBase + c * n + L[k + 1]'(by omega) ≠
              (if idx = 0 then headBase + c else nextBase + c * n + pv) := by
            split_ifs with h0
            · omega
            · intro heq
              have heq' : L[k + 1]'(by omega) = L[idx - 1]'(by omega) := by
                simp only [pv, dite_eq_right h0] at heq; omega
              have := Fin.mk.inj (hInj (a₁ := ⟨k + 1, by omega⟩) (a₂ := ⟨idx - 1, by omega⟩) heq')
              omega
          rw [Function.update_of_ne hne2, Function.update_of_ne hne1]
          have hlk := (hLinks (k + 1) (by omega)).2
          by_cases hklast : k + 1 = (L.eraseIdx idx).length
          · rw [dite_eq_left hklast]
            have hl2 : k + 1 + 1 = L.length := by omega
            simpa [hl2] using hlk
          · rw [dite_eq_right hklast, hGetE (k + 1) (by omega), dite_eq_right (by omega)]
            have hl2 : k + 1 + 1 ≠ L.length := by omega
            simpa [hl2] using hlk
    refine ⟨b3,
      (ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq (ea6.seq (ea7.seq
        (eb1.seq (eb2.seq eb3))))))))).mono (by omega), ?_, ?_⟩
    · refine ⟨fun reg hreg ↦ by
          dsimp [b3]
          rw [rdata_set_of_not_mem hreg (by decide),
            hb2Regs reg (fun h ↦ hreg (by simp [S, h]))]
          exact ha7Fr reg hreg,
        by dsimp [b3]
           rw [rdata_set_regs_of_ne _ (by decide), hb2Regs rtVal2 (by decide), ha7V2],
        fun a ha ↦ (hMemOtherC a (by omega) (by omega) (by omega) (by omega)).trans (hMemOut a ha),
        c + 1, hcLt, rdata_set_regs_self _ _ _, fun j' hj' ↦ ?_, fun j' hj' ↦ ?_⟩
      · by_cases hlt' : j'.val < c
        · have h1 : (j'.val + 1) * n ≤ c * n := Nat.mul_le_mul_right n hlt'
          rw [Nat.add_mul, Nat.one_mul] at h1
          exact (hDone j' hlt').agree
            (fun a _ _ ↦ hMemOtherC a (Or.inl (by omega)) (Or.inl (by omega)) (by omega) (by omega))
            (fun a _ _ ↦ hMemOtherC a (Or.inr (by omega)) (Or.inl (by omega)) (by omega) (by omega))
            (hMemOtherC _ (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega))
            (hMemOtherC _ (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega))
        · have heq : j' = jc := Fin.ext (by dsimp [jc]; omega)
          subst j'; exact hOneErase
      · have h1 : (c + 1) * n ≤ j'.val * n := Nat.mul_le_mul_right n hj'
        have h2 : (j'.val + 1) * n ≤ d * n := Nat.mul_le_mul_right n j'.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1 h2
        exact (hTodo j' (by omega)).agree
          (fun a _ _ ↦ hMemOtherC a (Or.inr (by omega)) (Or.inl (by omega)) (by omega) (by omega))
          (fun a _ _ ↦ hMemOtherC a (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega))
          (hMemOtherC _ (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega))
          (hMemOtherC _ (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega))
    · simp only [μ, hJ_st, b3, rdata_set_regs_self]; omega
  obtain ⟨y, eLoop, ⟨hFrY, _, hMemY, c, hcLe, hJY, hDoneY, _⟩, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) P μ hbody hPx2
  have hDY : y.regs rwD = .inl d := (hFrY rwD (by decide)).trans hD
  have hcEq : c = d := by
    have : ¬ c < d := fun h ↦ hExit ((holds_tNatLt hJY hDY).mpr h)
    omega
  subst hcEq
  refine ⟨y, ?_, hFrY, hMemY, fun j ↦ hDoneY j j.isLt⟩
  have eAll : RExecWithin rWSPD wspdUnlinkPointCode x y (2 + (μ x2 * (20 + 2) + 2)) :=
    (e1.seq (e2.seq eLoop)).mono (by omega)
  rw [hμx2] at eAll
  exact eAll.mono (by omega)


end Papers.arxiv_2502_17600
