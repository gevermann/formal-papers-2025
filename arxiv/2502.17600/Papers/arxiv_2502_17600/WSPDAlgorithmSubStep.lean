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

public import Papers.arxiv_2502_17600.WSPDAlgorithmMeta

import Mathlib.Tactic.Linarith

/-!
# Partial-Split Iteration Step on the Real RAM (`arXiv:2502.17600`)

This module proves the single-iteration invariant preservation and `O(d * cnt)` step bound for
`wspdPartialSplitStepCode`, the body of the partial-split-tree `while rtHalf < rtRem` loop in
Stage 2 of the Callahan–Kosaraju WSPD construction (`main.tex:440-442`).

## Main results

- `exec_wspdPartialSplitStepCode`: one fair-split iteration preserves `SplitInv`, shrinks `rem`
  by `cnt ≥ 1`, and executes in `(50 * d + 150) * cnt - 2` steps.
-/

public section

namespace Papers.arxiv_2502_17600

private def erasePref (small : List ℕ) (i : ℕ) (L : List ℕ) : List ℕ :=
  (small.take i).foldl (fun acc p ↦ acc.erase p) L

private theorem erasePref_succ (small : List ℕ) {i : ℕ} (hi : i < small.length) (L : List ℕ) :
    erasePref small (i + 1) L = (erasePref small i L).erase (small[i]'hi) := by
  dsimp only [erasePref]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem erasePref_spec {small : List ℕ} (hSmallNd : small.Nodup)
    (i : ℕ) (hi : i ≤ small.length) (L : List ℕ)
    (hnd : L.Nodup) (hsub : ∀ p ∈ small, p ∈ L) :
    (erasePref small i L).Nodup ∧ (erasePref small i L).length + i = L.length ∧
    (∀ q, q ∈ erasePref small i L ↔ q ∈ L ∧ q ∉ small.take i) := by
  induction i with
  | zero => exact ⟨hnd, by simp [erasePref], by simp [erasePref]⟩
  | succ k ihk =>
    obtain ⟨hndK, hlenK, hmemK⟩ := ihk (by omega)
    rw [erasePref_succ small (by omega) L]
    have hpkIn : small[k]'(by omega) ∈ erasePref small k L := by
      rw [hmemK]
      refine ⟨hsub _ (List.getElem_mem _), fun hm ↦ ?_⟩
      rcases List.getElem_of_mem hm with ⟨t, ht, heq⟩
      rw [List.getElem_take] at heq
      have := Fin.mk.inj (List.nodup_iff_injective_getElem.mp hSmallNd
        (a₁ := ⟨t, by simp at ht; omega⟩) (a₂ := ⟨k, by omega⟩) heq)
      simp at ht; omega
    obtain ⟨hnd1, hlen1, hmem1⟩ := erase_list_props hndK hpkIn
    refine ⟨hnd1, by omega, fun q ↦ ?_⟩
    rw [hmem1, hmemK, List.take_add_one, List.getElem?_eq_getElem (by omega),
      Option.toList_some, List.mem_append, List.mem_singleton, not_or]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

private theorem erasePref_pairwise (small : List ℕ) (i : ℕ) {L : List ℕ} {R : ℕ → ℕ → Prop}
    (h : L.Pairwise R) : (erasePref small i L).Pairwise R := by
  induction i with
  | zero => exact h
  | succ k ihk =>
    dsimp only [erasePref]
    by_cases hk : k < small.length
    · rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact pairwise_erase ihk _
    · rw [List.take_add_one, List.getElem?_eq_none (by omega), Option.toList_none,
        List.append_nil]
      exact ihk

/-- Helper executing the unlink-and-tag loop over `smallBuf[0 .. cnt)`. -/
private theorem exec_wspdUnlinkSmallLoop {d : ℕ} {x c15 : RData rWSPD}
    {n prevBase nextBase headBase tailBase smallBufBase ptBktBase
      nn off m rem largeNode bktId cnt : ℕ}
    {lists : Fin d → List ℕ} {small : List ℕ}
    (hN : x.regs rwN = .inl n) (hD : x.regs rwD = .inl d)
    (hPrev : x.regs rwPrev = .inl prevBase) (hNext : x.regs rwNext = .inl nextBase)
    (hHead : x.regs rwHead = .inl headBase) (hTail : x.regs rwTail = .inl tailBase)
    (hSB : x.regs rwSmallBuf = .inl smallBufBase) (hPB : x.regs rwPtBkt = .inl ptBktBase)
    (hDisj1 : prevBase + d * n ≤ nextBase) (hDisj2 : nextBase + d * n ≤ headBase)
    (hDisj3 : headBase + d ≤ tailBase) (hDisj4 : tailBase + d ≤ smallBufBase)
    (hDisj5 : smallBufBase + n ≤ ptBktBase)
    (hSmallLen : small.length = cnt) (hSmallNd : small.Nodup)
    (hLLens : ∀ j : Fin d, (lists j).length = rem) (h2cnt : 2 * cnt ≤ rem) (hCntLeN : cnt ≤ n)
    (hSmallMemAll : ∀ j : Fin d, ∀ p ∈ small, p ∈ lists j)
    (hSmallBnd : ∀ p ∈ small, p < n)
    (hc15Fr : ∀ reg, reg ∉ splitScratchRegs → c15.regs reg = x.regs reg)
    (hc15NN : c15.regs rwNextNode = .inl (nn + 2))
    (hc15WO : c15.regs rtWriteOff = .inl (off + (m - rem) + cnt))
    (hc15Cur : c15.regs rtCurNode = .inl largeNode)
    (hc15Half : c15.regs rtHalf = .inl (m / 2))
    (hc15Rem : c15.regs rtRem = .inl rem)
    (hc15BC : c15.regs rtBktCnt = .inl bktId)
    (hc15Sz : c15.regs rtSzSmall = .inl cnt)
    (hc15BJ : c15.regs rtBestJ = .inl 0)
    (hc15DLL : ∀ j : Fin d, OneDLLAt c15.mem prevBase nextBase headBase tailBase n j.val (lists j))
    (hc15SB : ∀ k (hk : k < cnt), c15.mem (smallBufBase + k) = .inl (small[k]'(by omega))) :
    ∃ c16 : RData rWSPD,
      RExecWithin rWSPD
        (.loop (tNatLt rtBestJ rtSzSmall)
          (.seq (rNatAdd rtAddr rwSmallBuf rtBestJ)
          (.seq (rLoad rtPt rtAddr)
          (.seq (rNatAdd rtAddr rwPtBkt rtPt)
          (.seq (rStore rtAddr rtBktCnt)
          (.seq wspdUnlinkPointCode
          (.seq (rConstNat rtTmp 1)
                (rNatAdd rtBestJ rtBestJ rtTmp))))))))
        c15 c16 (cnt * (22 * d + 12) + 2) ∧
      (∀ reg, reg ∉ splitScratchRegs → c16.regs reg = x.regs reg) ∧
      c16.regs rwNextNode = .inl (nn + 2) ∧
      c16.regs rtWriteOff = .inl (off + (m - rem) + cnt) ∧
      c16.regs rtCurNode = .inl largeNode ∧
      c16.regs rtHalf = .inl (m / 2) ∧
      c16.regs rtRem = .inl rem ∧
      c16.regs rtBktCnt = .inl bktId ∧
      c16.regs rtSzSmall = .inl cnt ∧
      (∀ a, a < prevBase ∨ (tailBase + d ≤ a ∧ a < ptBktBase) ∨ ptBktBase + n ≤ a →
        c16.mem a = c15.mem a) ∧
      (∀ j : Fin d,
        OneDLLAt c16.mem prevBase nextBase headBase tailBase n j.val
          (erasePref small cnt (lists j))) ∧
      (∀ k (hk : k < cnt), c16.mem (ptBktBase + small[k]'(by omega)) = .inl bktId) ∧
      (∀ p, p < n → p ∉ small.take cnt → c16.mem (ptBktBase + p) = c15.mem (ptBktBase + p)) := by
  let Q : RData rWSPD → Prop := fun z ↦
    (∀ reg, reg ∉ splitScratchRegs → z.regs reg = x.regs reg) ∧
    z.regs rwNextNode = .inl (nn + 2) ∧
    z.regs rtWriteOff = .inl (off + (m - rem) + cnt) ∧
    z.regs rtCurNode = .inl largeNode ∧
    z.regs rtHalf = .inl (m / 2) ∧
    z.regs rtRem = .inl rem ∧
    z.regs rtBktCnt = .inl bktId ∧
    z.regs rtSzSmall = .inl cnt ∧
    (∀ a, a < prevBase ∨ (tailBase + d ≤ a ∧ a < ptBktBase) ∨ ptBktBase + n ≤ a →
      z.mem a = c15.mem a) ∧
    ∃ (i : ℕ) (hiLe : i ≤ cnt),
      z.regs rtBestJ = .inl i ∧
      (∀ j : Fin d, OneDLLAt z.mem prevBase nextBase headBase tailBase n j.val
        (erasePref small i (lists j))) ∧
      (∀ k (hk : k < i), z.mem (ptBktBase + small[k]'(by omega)) = .inl bktId) ∧
      (∀ p, p < n → p ∉ small.take i → z.mem (ptBktBase + p) = c15.mem (ptBktBase + p))
  let ν : RData rWSPD → ℕ := fun z ↦
    match z.regs rtBestJ with
    | .inl i => cnt - i
    | _ => 0
  have hQc15 : Q c15 :=
    ⟨hc15Fr, hc15NN, hc15WO, hc15Cur, hc15Half, hc15Rem, hc15BC, hc15Sz,
      fun _ _ ↦ rfl, 0, Nat.zero_le _, hc15BJ,
      hc15DLL, fun _ h ↦ by omega, fun _ _ _ ↦ rfl⟩
  have hνc15 : ν c15 = cnt := by simp [ν, hc15BJ]
  have hUnlinkBody : ∀ z, Q z → (realRAMIS rWSPD).Holds (tNatLt rtBestJ rtSzSmall) z →
      ∃ z', RExecWithin rWSPD
        (.seq (rNatAdd rtAddr rwSmallBuf rtBestJ)
        (.seq (rLoad rtPt rtAddr)
        (.seq (rNatAdd rtAddr rwPtBkt rtPt)
        (.seq (rStore rtAddr rtBktCnt)
        (.seq wspdUnlinkPointCode
        (.seq (rConstNat rtTmp 1)
              (rNatAdd rtBestJ rtBestJ rtTmp))))))) z z' (22 * d + 10) ∧ Q z' ∧ ν z' < ν z := by
    intro z hQ hT
    rcases hQ with ⟨hzFr, hzNN, hzWO, hzCur, hzHalf, hzRem, hzBC, hzSz, hzMemO,
      i, hiLe, hzBJ, hzDLL, hzTag, hzUntag⟩
    have hiLt : i < cnt := (holds_tNatLt hzBJ hzSz).mp hT
    set pi := small[i]'(by omega)
    have hpiLt : pi < n := hSmallBnd pi (List.getElem_mem _)
    have hSBz : z.mem (smallBufBase + i) = .inl pi := by
      rw [hzMemO _ (Or.inr (Or.inl (by omega)))]; exact hc15SB i hiLt
    let u1 := z.set rtAddr (.inl (smallBufBase + i))
    let u2 := u1.set rtPt (.inl pi)
    let u3 := u2.set rtAddr (.inl (ptBktBase + pi))
    let u4 := u3.write (ptBktBase + pi) (.inl bktId)
    have eu1 : RExecWithin rWSPD (rNatAdd rtAddr rwSmallBuf rtBestJ) z u1 1 :=
      exec_rNatAdd (d := rtAddr) ((hzFr rwSmallBuf (by decide)).trans hSB) hzBJ
    have eu2 : RExecWithin rWSPD (rLoad rtPt rtAddr) u1 u2 1 := by
      simpa [u2, u1, hSBz] using
        exec_rLoad (d := rtPt) (a := rtAddr) (x := u1) (rdata_set_regs_self _ _ _)
    have eu3 : RExecWithin rWSPD (rNatAdd rtAddr rwPtBkt rtPt) u2 u3 1 :=
      exec_rNatAdd
        (by dsimp [u2, u1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact (hzFr rwPtBkt (by decide)).trans hPB)
        (rdata_set_regs_self _ _ _)
    have eu4 : RExecWithin rWSPD (rStore rtAddr rtBktCnt) u3 u4 1 := by
      have hbc : u3.regs rtBktCnt = .inl bktId := by
        dsimp [u3, u2, u1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hzBC
      simpa [u4, hbc] using
        exec_rStore (a := rtAddr) (s := rtBktCnt) (x := u3) (rdata_set_regs_self _ _ _)
    have hu4Fr : ∀ reg, reg ∉ splitScratchRegs → u4.regs reg = x.regs reg := fun reg hreg ↦ by
      dsimp [u4, u3, u2, u1]
      repeat rw [rdata_set_of_not_mem hreg (by decide)]
      exact hzFr reg hreg
    have hu4DLL : ∀ j : Fin d,
        OneDLLAt u4.mem prevBase nextBase headBase tailBase n j.val (erasePref small i (lists j)) :=
      fun j ↦ (hzDLL j).agree
        (fun a _ _ ↦ by
          have h1 : (j.val + 1) * n ≤ d * n := Nat.mul_le_mul_right n j.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1
          dsimp [u4, u3, u2, u1]
          rw [rdata_write_mem_of_ne _ (by omega)]; repeat rw [rdata_set_mem])
        (fun a _ _ ↦ by
          have h1 : (j.val + 1) * n ≤ d * n := Nat.mul_le_mul_right n j.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1
          dsimp [u4, u3, u2, u1]
          rw [rdata_write_mem_of_ne _ (by omega)]; repeat rw [rdata_set_mem])
        (by dsimp [u4, u3, u2, u1]
            rw [rdata_write_mem_of_ne _ (by omega)]; repeat rw [rdata_set_mem])
        (by dsimp [u4, u3, u2, u1]
            rw [rdata_write_mem_of_ne _ (by omega)]; repeat rw [rdata_set_mem])
    have hPiIn : ∀ j : Fin d, pi ∈ erasePref small i (lists j) := fun j ↦ by
      have hspec :=
        erasePref_spec hSmallNd i (by omega) (lists j) (hc15DLL j).2.1 (hSmallMemAll j)
      rw [hspec.2.2]
      refine ⟨hSmallMemAll j pi (List.getElem_mem _), fun hm ↦ ?_⟩
      rcases List.getElem_of_mem hm with ⟨t, ht, heq⟩
      rw [List.getElem_take] at heq
      have := Fin.mk.inj (List.nodup_iff_injective_getElem.mp hSmallNd
        (a₁ := ⟨t, by simp at ht; omega⟩) (a₂ := ⟨i, by omega⟩) heq)
      simp at ht; omega
    have hLen2 : ∀ j : Fin d, 2 ≤ (erasePref small i (lists j)).length := fun j ↦ by
      have hspec :=
        erasePref_spec hSmallNd i (by omega) (lists j) (hc15DLL j).2.1 (hSmallMemAll j)
      have hl := hLLens j
      omega
    obtain ⟨u5, eu5, hu5Fr, hu5Mem, hu5DLL⟩ :=
      exec_wspdUnlinkPointCode
        ((hu4Fr rwN (by decide)).trans hN) ((hu4Fr rwD (by decide)).trans hD)
        ((hu4Fr rwPrev (by decide)).trans hPrev) ((hu4Fr rwNext (by decide)).trans hNext)
        ((hu4Fr rwHead (by decide)).trans hHead) ((hu4Fr rwTail (by decide)).trans hTail)
        (by dsimp [u4, u3]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
        hu4DLL hPiIn hLen2 hDisj1 hDisj2 hDisj3
    let u6 := u5.set rtTmp (.inl 1)
    let u7 := u6.set rtBestJ (.inl (i + 1))
    have eu6 : RExecWithin rWSPD (rConstNat rtTmp 1) u5 u6 1 := exec_rConstNat rtTmp 1 u5
    have eu7 : RExecWithin rWSPD (rNatAdd rtBestJ rtBestJ rtTmp) u6 u7 1 :=
      exec_rNatAdd
        (by dsimp [u6]; rw [rdata_set_regs_of_ne _ (by decide), hu5Fr rtBestJ (by decide)]
            dsimp [u4, u3, u2, u1]
            repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact hzBJ)
        (rdata_set_regs_self _ _ _)
    refine ⟨u7,
      (eu1.seq (eu2.seq (eu3.seq (eu4.seq (eu5.seq (eu6.seq eu7)))))).mono (by omega),
      ?_, ?_⟩
    · refine ⟨fun reg hreg ↦ by
          dsimp [u7, u6]
          repeat rw [rdata_set_of_not_mem hreg (by decide)]
          rw [hu5Fr reg (fun hm ↦ hreg (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))]
          exact hu4Fr reg hreg,
        by dsimp [u7, u6]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
           rw [hu5Fr rwNextNode (by decide)]; dsimp [u4, u3, u2, u1]
           repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hzNN,
        by dsimp [u7, u6]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
           rw [hu5Fr rtWriteOff (by decide)]; dsimp [u4, u3, u2, u1]
           repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hzWO,
        by dsimp [u7, u6]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
           rw [hu5Fr rtCurNode (by decide)]; dsimp [u4, u3, u2, u1]
           repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hzCur,
        by dsimp [u7, u6]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
           rw [hu5Fr rtHalf (by decide)]; dsimp [u4, u3, u2, u1]
           repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hzHalf,
        by dsimp [u7, u6]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
           rw [hu5Fr rtRem (by decide)]; dsimp [u4, u3, u2, u1]
           repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hzRem,
        by dsimp [u7, u6]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
           rw [hu5Fr rtBktCnt (by decide)]; dsimp [u4, u3, u2, u1]
           repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hzBC,
        by dsimp [u7, u6]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
           rw [hu5Fr rtSzSmall (by decide)]; dsimp [u4, u3, u2, u1]
           repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hzSz,
        fun a ha ↦ by
          dsimp [u7, u6]
          have h1 : u5.mem a = u4.mem a :=
            hu5Mem a (by rcases ha with h | ⟨h, _⟩ | h <;> omega)
          have h2 : u4.mem a = z.mem a := by
            dsimp [u4, u3, u2, u1]
            rw [rdata_write_mem_of_ne _ (by rcases ha with h | ⟨_, h⟩ | h <;> omega)]
            repeat rw [rdata_set_mem]
          exact (h1.trans h2).trans (hzMemO a ha),
        i + 1, hiLt, rdata_set_regs_self _ _ _,
        fun j ↦ by rw [erasePref_succ small (by omega) (lists j)]; exact hu5DLL j,
        fun k hk ↦ by
          dsimp [u7, u6]
          rw [hu5Mem _ (Or.inr (by omega))]
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
          · have hne : small[k]'(by omega) ≠ pi := fun h ↦ by
              have := Fin.mk.inj (List.nodup_iff_injective_getElem.mp hSmallNd
                (a₁ := ⟨k, by omega⟩) (a₂ := ⟨i, by omega⟩) h); omega
            dsimp [u4, u3, u2, u1]
            rw [rdata_write_mem_of_ne _ (by omega)]; repeat rw [rdata_set_mem]
            exact hzTag k hlt
          · dsimp [u4]; exact rdata_write_mem_self _ _ _,
        fun p hp hpNot ↦ by
          dsimp [u7, u6]
          rw [hu5Mem _ (Or.inr (by omega))]
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
            List.mem_append, List.mem_singleton, not_or] at hpNot
          dsimp [u4, u3, u2, u1]
          rw [rdata_write_mem_of_ne _ (by omega)]; repeat rw [rdata_set_mem]
          exact hzUntag p hp hpNot.1⟩
    · simp only [ν, hzBJ, u7, rdata_set_regs_self]; omega
  obtain ⟨c16, eUnlink, ⟨hc16Fr, hc16NN, hc16WO, hc16Cur, hc16Half, hc16Rem, hc16BC, hc16Sz,
    hc16MemO, iEnd, _, hc16BJ, hc16DLL, hc16Tag, hc16Untag⟩, hExitU⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) Q ν hUnlinkBody hQc15
  have hiEndEq : iEnd = cnt := by
    have : ¬ iEnd < cnt := fun h ↦ hExitU ((holds_tNatLt hc16BJ hc16Sz).mpr h)
    omega
  subst hiEndEq
  exact ⟨c16, eUnlink.mono (by rw [hνc15]),
    hc16Fr, hc16NN, hc16WO, hc16Cur, hc16Half, hc16Rem, hc16BC, hc16Sz,
    hc16MemO, hc16DLL, hc16Tag, hc16Untag⟩

/-- Step C helper: allocates children `nn, nn + 1`, writes internal node `curNode`, selects
`(smallNode, largeNode)`, and writes bucket `bktsLen`. Parameterized by any continuation `rest`. -/
private theorem exec_wspdPartialSplitStepCode_stepC {x st a2 : RData rWSPD}
    {bktArrBase treeNodeBase curNode off m nn rem bktsLen cnt : ℕ} {leftIsSmall : Bool}
    (hBA : x.regs rwBktArr = .inl bktArrBase)
    (hTN : x.regs rwTreeNode = .inl treeNodeBase)
    (hHalf : st.regs rtHalf = .inl (m / 2))
    (hRem : st.regs rtRem = .inl rem)
    (hCurSt : st.regs rtCurNode = .inl curNode)
    (hNNSt : st.regs rwNextNode = .inl nn)
    (hWOSt : st.regs rtWriteOff = .inl (off + (m - rem)))
    (hBCSt : st.regs rtBktCnt = .inl bktsLen)
    (ha2FrS : ∀ reg, reg ∉ splitScratchRegs → a2.regs reg = x.regs reg)
    (ha2Keep : ∀ reg ∈ ([rwNextNode, rtWriteOff, rtCurNode, rtHalf, rtRem, rtBktCnt] :
      List (Fin rWSPD)), a2.regs reg = st.regs reg)
    (ha2Sz : a2.regs rtSzSmall = .inl cnt)
    (ha2LS : a2.regs rtLeftSmall = .inl (if leftIsSmall then 1 else 0))
    (hBktLTN : bktArrBase + 4 * bktsLen + 4 ≤ treeNodeBase + 4 * curNode) :
    let smallNode : ℕ := if leftIsSmall then nn else nn + 1
    let largeNode : ℕ := if leftIsSmall then nn + 1 else nn
    ∃ c14 : RData rWSPD,
      (∀ (rest : RCode rWSPD) (cEnd : RData rWSPD) (T : ℕ),
        RExecWithin rWSPD rest c14 cEnd T →
        RExecWithin rWSPD
          (.seq (rCopy rtVal1 rwNextNode)
          (.seq (rConstNat rtTmp 1)
          (.seq (rNatAdd rtVal2 rtVal1 rtTmp)
          (.seq (rNatAdd rwNextNode rtVal2 rtTmp)
          (.seq (rConstNat rtI 4)
          (.seq (rNatMul rtAddr rtCurNode rtI)
          (.seq (rNatAdd rtAddr rwTreeNode rtAddr)
          (.seq (rStore rtAddr rtTmp)
          (.seq (rNatAdd rtAddr rtAddr rtTmp)
          (.seq (rStore rtAddr rtVal1)
          (.seq (rNatAdd rtAddr rtAddr rtTmp)
          (.seq (rStore rtAddr rtVal2)
          (.seq (.branch (tNatEq rtLeftSmall rtTmp)
                  (.seq (rCopy rtRow rtVal1) (rCopy rtCurNode rtVal2))
                  (.seq (rCopy rtRow rtVal2) (rCopy rtCurNode rtVal1)))
          (.seq (wspdWriteBucketCode rtRow rtSzSmall) rest))))))))))))))
          a2 cEnd (28 + T)) ∧
      (∀ reg, reg ∉ splitScratchRegs → c14.regs reg = x.regs reg) ∧
      c14.regs rwNextNode = .inl (nn + 2) ∧
      c14.regs rtWriteOff = .inl (off + (m - rem) + cnt) ∧
      c14.regs rtCurNode = .inl largeNode ∧
      c14.regs rtHalf = .inl (m / 2) ∧
      c14.regs rtRem = .inl rem ∧
      c14.regs rtBktCnt = .inl bktsLen ∧
      c14.regs rtSzSmall = .inl cnt ∧
      (∀ a, (a < bktArrBase + 4 * bktsLen ∨ bktArrBase + 4 * bktsLen + 4 ≤ a) →
        (a < treeNodeBase + 4 * curNode ∨ treeNodeBase + 4 * curNode + 3 ≤ a) →
        c14.mem a = a2.mem a) ∧
      c14.mem (treeNodeBase + 4 * curNode) = .inl 1 ∧
      c14.mem (treeNodeBase + 4 * curNode + 1) = .inl nn ∧
      c14.mem (treeNodeBase + 4 * curNode + 2) = .inl (nn + 1) ∧
      c14.mem (bktArrBase + 4 * bktsLen) = .inl smallNode ∧
      c14.mem (bktArrBase + 4 * bktsLen + 1) = .inl (off + (m - rem)) ∧
      c14.mem (bktArrBase + 4 * bktsLen + 2) = .inl cnt ∧
      c14.mem (bktArrBase + 4 * bktsLen + 3) = .inl (off + (m - rem)) := by
  set ul : ℕ := nn
  set ur : ℕ := nn + 1
  set smallNode : ℕ := if leftIsSmall then ul else ur
  set largeNode : ℕ := if leftIsSmall then ur else ul
  have h4cur : curNode * 4 = 4 * curNode := Nat.mul_comm _ _
  let c1 := a2.set rtVal1 (.inl ul)
  let c2 := c1.set rtTmp (.inl 1)
  let c3 := c2.set rtVal2 (.inl ur)
  let c4 := c3.set rwNextNode (.inl (nn + 2))
  let c5 := c4.set rtI (.inl 4)
  let c6 := c5.set rtAddr (.inl (4 * curNode))
  let c7 := c6.set rtAddr (.inl (treeNodeBase + 4 * curNode))
  let c8 := c7.write (treeNodeBase + 4 * curNode) (.inl 1)
  let c9 := c8.set rtAddr (.inl (treeNodeBase + 4 * curNode + 1))
  let c10 := c9.write (treeNodeBase + 4 * curNode + 1) (.inl ul)
  let c11 := c10.set rtAddr (.inl (treeNodeBase + 4 * curNode + 2))
  let c12 := c11.write (treeNodeBase + 4 * curNode + 2) (.inl ur)
  have ec1 : RExecWithin rWSPD (rCopy rtVal1 rwNextNode) a2 c1 1 := by
    have hnn2 : a2.regs rwNextNode = .inl ul := (ha2Keep rwNextNode (by decide)).trans hNNSt
    simpa [c1, hnn2] using exec_rCopy rtVal1 rwNextNode a2
  have ec2 : RExecWithin rWSPD (rConstNat rtTmp 1) c1 c2 1 := exec_rConstNat rtTmp 1 c1
  have ec3 : RExecWithin rWSPD (rNatAdd rtVal2 rtVal1 rtTmp) c2 c3 1 :=
    exec_rNatAdd (by dsimp [c2]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
      (rdata_set_regs_self _ _ _)
  have ec4 : RExecWithin rWSPD (rNatAdd rwNextNode rtVal2 rtTmp) c3 c4 1 := by
    have h1 : c3.regs rtTmp = .inl 1 := by
      dsimp [c3]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
    have heq : ur + 1 = nn + 2 := by omega
    simpa [c4, heq] using exec_rNatAdd (d := rwNextNode) (rdata_set_regs_self _ _ _) h1
  have ec5 : RExecWithin rWSPD (rConstNat rtI 4) c4 c5 1 := exec_rConstNat rtI 4 c4
  have ec6 : RExecWithin rWSPD (rNatMul rtAddr rtCurNode rtI) c5 c6 1 := by
    have hcu : c5.regs rtCurNode = .inl curNode := by
      dsimp [c5, c4, c3, c2, c1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact (ha2Keep rtCurNode (by decide)).trans hCurSt
    simpa [c6, h4cur] using exec_rNatMul (d := rtAddr) hcu (rdata_set_regs_self _ _ _)
  have ec7 : RExecWithin rWSPD (rNatAdd rtAddr rwTreeNode rtAddr) c6 c7 1 :=
    exec_rNatAdd
      (by dsimp [c6, c5, c4, c3, c2, c1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact (ha2FrS rwTreeNode (by decide)).trans hTN)
      (rdata_set_regs_self _ _ _)
  have ec8 : RExecWithin rWSPD (rStore rtAddr rtTmp) c7 c8 1 := by
    have h1 : c7.regs rtTmp = .inl 1 := by
      dsimp [c7, c6, c5, c4, c3]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    simpa [c8, h1] using
      exec_rStore (a := rtAddr) (s := rtTmp) (x := c7) (rdata_set_regs_self _ _ _)
  have ec9 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtTmp) c8 c9 1 :=
    exec_rNatAdd (by dsimp [c8]; exact rdata_set_regs_self _ _ _)
      (by dsimp [c8, c7, c6, c5, c4, c3]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact rdata_set_regs_self _ _ _)
  have ec10 : RExecWithin rWSPD (rStore rtAddr rtVal1) c9 c10 1 := by
    have hv : c9.regs rtVal1 = .inl ul := by
      dsimp [c9, c8, c7, c6, c5, c4, c3, c2, c1]
      repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
      exact rdata_set_regs_self _ _ _
    simpa [c10, hv] using
      exec_rStore (a := rtAddr) (s := rtVal1) (x := c9) (rdata_set_regs_self _ _ _)
  have ec11 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtTmp) c10 c11 1 := by
    have h1 : c10.regs rtTmp = .inl 1 := by
      dsimp [c10, c9, c8, c7, c6, c5, c4, c3, c2]
      repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
      exact rdata_set_regs_self _ _ _
    have ha : c10.regs rtAddr = .inl (treeNodeBase + 4 * curNode + 1) := by
      dsimp [c10]; exact rdata_set_regs_self _ _ _
    have heq : treeNodeBase + 4 * curNode + 1 + 1 = treeNodeBase + 4 * curNode + 2 := by omega
    simpa [c11, heq] using exec_rNatAdd (d := rtAddr) ha h1
  have ec12 : RExecWithin rWSPD (rStore rtAddr rtVal2) c11 c12 1 := by
    have hv : c11.regs rtVal2 = .inl ur := by
      dsimp [c11, c10, c9, c8, c7, c6, c5, c4, c3]
      repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
      exact rdata_set_regs_self _ _ _
    simpa [c12, hv] using
      exec_rStore (a := rtAddr) (s := rtVal2) (x := c11) (rdata_set_regs_self _ _ _)
  have hc12Fr : ∀ reg, reg ∉ splitScratchRegs → c12.regs reg = x.regs reg := fun reg hreg ↦ by
    dsimp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    repeat (first | rw [rdata_write_regs] | rw [rdata_set_of_not_mem hreg (by decide)])
    exact ha2FrS reg hreg
  have hc12V1 : c12.regs rtVal1 = .inl ul := by
    dsimp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
    exact rdata_set_regs_self _ _ _
  have hc12V2 : c12.regs rtVal2 = .inl ur := by
    dsimp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3]
    repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
    exact rdata_set_regs_self _ _ _
  have hc12Tmp : c12.regs rtTmp = .inl 1 := by
    dsimp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2]
    repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
    exact rdata_set_regs_self _ _ _
  have hc12LS : c12.regs rtLeftSmall = .inl (if leftIsSmall then 1 else 0) := by
    dsimp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
    exact ha2LS
  have hc12NN : c12.regs rwNextNode = .inl (nn + 2) := by
    dsimp [c12, c11, c10, c9, c8, c7, c6, c5, c4]
    repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
    exact rdata_set_regs_self _ _ _
  have hc12Sz : c12.regs rtSzSmall = .inl cnt := by
    dsimp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
    exact ha2Sz
  have hc12Keep : ∀ reg ∈ ([rtWriteOff, rtHalf, rtRem, rtBktCnt] : List (Fin rWSPD)),
      c12.regs reg = st.regs reg := fun reg hm ↦ by
    dsimp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;>
      · repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
        exact ha2Keep _ (by decide)
  have hc12MemOther : ∀ a, a < treeNodeBase + 4 * curNode ∨
      treeNodeBase + 4 * curNode + 3 ≤ a → c12.mem a = a2.mem a := fun a ha ↦ by
    dsimp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
  have hc12TN0 : c12.mem (treeNodeBase + 4 * curNode) = .inl 1 := by
    dsimp [c12, c11, c10, c9, c8]
    repeat (first
      | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)]
      | rw [rdata_write_mem_self])
  have hc12TN1 : c12.mem (treeNodeBase + 4 * curNode + 1) = .inl ul := by
    dsimp [c12, c11, c10]
    repeat (first
      | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)]
      | rw [rdata_write_mem_self])
  have hc12TN2 : c12.mem (treeNodeBase + 4 * curNode + 2) = .inl ur :=
    rdata_write_mem_self _ _ _
  clear_value c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  let c13 := (c12.set rtRow (.inl smallNode)).set rtCurNode (.inl largeNode)
  have ec13 : RExecWithin rWSPD
      (.branch (tNatEq rtLeftSmall rtTmp)
        (.seq (rCopy rtRow rtVal1) (rCopy rtCurNode rtVal2))
        (.seq (rCopy rtRow rtVal2) (rCopy rtCurNode rtVal1))) c12 c13 4 := by
    cases hLS : leftIsSmall
    · have hNH : ¬ (realRAMIS rWSPD).Holds (tNatEq rtLeftSmall rtTmp) c12 := by
        rw [holds_tNatEq hc12LS hc12Tmp]; simp [hLS]
      let u1 := c12.set rtRow (.inl ur)
      have eu1 : RExecWithin rWSPD (rCopy rtRow rtVal2) c12 u1 1 := by
        simpa [u1, hc12V2] using exec_rCopy rtRow rtVal2 c12
      have eu2 : RExecWithin rWSPD (rCopy rtCurNode rtVal1) u1 c13 1 := by
        have hv : u1.regs rtVal1 = .inl ul := by
          dsimp [u1]; rw [rdata_set_regs_of_ne _ (by decide), hc12V1]
        simpa [c13, u1, smallNode, largeNode, hLS, hv] using exec_rCopy rtCurNode rtVal1 u1
      exact (Cslib.Program.ExecWithin.branch_neg hNH (eu1.seq eu2)).mono (by omega)
    · have hH : (realRAMIS rWSPD).Holds (tNatEq rtLeftSmall rtTmp) c12 := by
        rw [holds_tNatEq hc12LS hc12Tmp]; simp [hLS]
      let u1 := c12.set rtRow (.inl ul)
      have eu1 : RExecWithin rWSPD (rCopy rtRow rtVal1) c12 u1 1 := by
        simpa [u1, hc12V1] using exec_rCopy rtRow rtVal1 c12
      have eu2 : RExecWithin rWSPD (rCopy rtCurNode rtVal2) u1 c13 1 := by
        have hv : u1.regs rtVal2 = .inl ur := by
          dsimp [u1]; rw [rdata_set_regs_of_ne _ (by decide), hc12V2]
        simpa [c13, u1, smallNode, largeNode, hLS, hv] using exec_rCopy rtCurNode rtVal2 u1
      exact (Cslib.Program.ExecWithin.branch_pos hH (eu1.seq eu2)).mono (by omega)
  obtain ⟨c14, ec14, hc14Fr, hc14WO, hc14MemO, hc14B0, hc14B1, hc14B2, hc14B3⟩ :=
    exec_wspdWriteBucketCode (x := c13) (rNode := rtRow) (rLen := rtSzSmall)
      (by decide) (by decide) (by decide) (by decide)
      (by dsimp [c13]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact (hc12Fr rwBktArr (by decide)).trans hBA)
      (by dsimp [c13]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact (hc12Keep rtBktCnt (by decide)).trans hBCSt)
      (by dsimp [c13]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact (hc12Keep rtWriteOff (by decide)).trans hWOSt)
      (by dsimp [c13]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
      (by dsimp [c13]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hc12Sz)
  refine ⟨c14, fun rest cEnd T hRest ↦
      (ec1.seq (ec2.seq (ec3.seq (ec4.seq (ec5.seq (ec6.seq (ec7.seq (ec8.seq
        (ec9.seq (ec10.seq (ec11.seq (ec12.seq (ec13.seq (ec14.seq hRest)))))))))))))).mono
        (by omega),
    fun reg hreg ↦ by
      rw [hc14Fr reg (fun hm ↦ hreg (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> decide))]
      dsimp [c13]
      repeat rw [rdata_set_of_not_mem hreg (by decide)]
      exact hc12Fr reg hreg,
    by rw [hc14Fr rwNextNode (by decide)]
       dsimp [c13]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hc12NN,
    hc14WO,
    by rw [hc14Fr rtCurNode (by decide)]; dsimp [c13]; exact rdata_set_regs_self _ _ _,
    by rw [hc14Fr rtHalf (by decide)]
       dsimp [c13]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
       exact (hc12Keep rtHalf (by decide)).trans hHalf,
    by rw [hc14Fr rtRem (by decide)]
       dsimp [c13]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
       exact (hc12Keep rtRem (by decide)).trans hRem,
    by rw [hc14Fr rtBktCnt (by decide)]
       dsimp [c13]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
       exact (hc12Keep rtBktCnt (by decide)).trans hBCSt,
    by rw [hc14Fr rtSzSmall (by decide)]
       dsimp [c13]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hc12Sz,
    fun a ha1 ha2 ↦ (hc14MemO a ha1).trans (hc12MemOther a ha2),
    (hc14MemO _ (Or.inr (by omega))).trans hc12TN0,
    (hc14MemO _ (Or.inr (by omega))).trans hc12TN1,
    (hc14MemO _ (Or.inr (by omega))).trans hc12TN2,
    hc14B0, hc14B1, hc14B2, hc14B3⟩

/-- Execution half of `exec_wspdPartialSplitStepCode`: runs Steps A–D and the 3 epilogue
instructions, returning the resulting state `c19` and all register/memory postconditions. -/
private theorem exec_wspdPartialSplitStepCode_exec {d : ℕ} (hd : 0 < d) {x st : RData rWSPD}
    {pts : List (Point d)}
    {prevBase nextBase headBase tailBase smallBufBase ptBktBase bktArrBase
      treeNodeBase treeCtrBase curNode off m nn rem bktsLen : ℕ}
    {lists : Fin d → List ℕ} {Pset : Finset (Point d)} (hPne : Pset.Nonempty)
    (hN : x.regs rwN = .inl pts.length) (hD : x.regs rwD = .inl d)
    (hPrev : x.regs rwPrev = .inl prevBase) (hNext : x.regs rwNext = .inl nextBase)
    (hHead : x.regs rwHead = .inl headBase) (hTail : x.regs rwTail = .inl tailBase)
    (hSB : x.regs rwSmallBuf = .inl smallBufBase)
    (hPB : x.regs rwPtBkt = .inl ptBktBase)
    (hBA : x.regs rwBktArr = .inl bktArrBase)
    (hTN : x.regs rwTreeNode = .inl treeNodeBase)
    (hTC : x.regs rwTreeCtr = .inl treeCtrBase)
    (hm2 : 2 ≤ m) (hOffLe : off + m ≤ pts.length)
    (hnnLt2n : nn + 2 ≤ 2 * pts.length) (hCurLtNN : curNode < nn)
    (hBktRemLe : bktsLen + rem ≤ m)
    (hPts : WSPDPtsAt x.mem 0 pts)
    (hDisj : pts.length * d ≤ prevBase ∧
      prevBase + d * pts.length ≤ nextBase ∧
      nextBase + d * pts.length ≤ headBase ∧
      headBase + d ≤ tailBase ∧
      tailBase + d ≤ smallBufBase ∧
      smallBufBase + pts.length ≤ ptBktBase ∧
      ptBktBase + pts.length ≤ bktArrBase ∧
      bktArrBase + 4 * pts.length ≤ treeNodeBase ∧
      treeNodeBase + 8 * pts.length ≤ treeCtrBase)
    (hFr : ∀ reg, reg ∉ splitScratchRegs → st.regs reg = x.regs reg)
    (hHalf : st.regs rtHalf = .inl (m / 2))
    (hRem : st.regs rtRem = .inl rem) (hRem2 : 2 ≤ rem) (hRemLe : rem ≤ m)
    (hMemOut : ∀ a, a < prevBase ∨
      (bktArrBase + 4 * pts.length ≤ a ∧ a < treeNodeBase) ∨
      treeCtrBase + 2 * d * pts.length ≤ a → st.mem a = x.mem a)
    (hCurSt : st.regs rtCurNode = .inl curNode)
    (hNNSt : st.regs rwNextNode = .inl nn)
    (hWOSt : st.regs rtWriteOff = .inl (off + (m - rem)))
    (hBCSt : st.regs rtBktCnt = .inl bktsLen)
    (hDLL : ∀ j : Fin d, OneDLLAt st.mem prevBase nextBase headBase tailBase pts.length j.val
      (lists j))
    (hLLens : ∀ j : Fin d, (lists j).length = rem)
    (hLSame : ∀ j : Fin d, (lists j).toFinset = (lists ⟨0, hd⟩).toFinset)
    (hLSorts : ∀ j : Fin d, (lists j).Pairwise fun a b ↦
      (if h : a < pts.length then (pts[a]'h) j else 0) ≤
      (if h : b < pts.length then (pts[b]'h) j else 0))
    (hMetaCurP : Pset = idxPtsSet pts (lists ⟨0, hd⟩))
    (hPcard : Pset.card = rem) :
    ∃ (c19 : RData rWSPD) (jBest : Fin d) (cnt : ℕ) (leftIsSmall : Bool) (small : List ℕ),
      1 ≤ cnt ∧ 2 * cnt ≤ rem ∧ small.length = cnt ∧ small.Nodup ∧
      RExecWithin rWSPD wspdPartialSplitStepCode st c19 ((50 * d + 150) * cnt - 2) ∧
      (∀ reg, reg ∉ splitScratchRegs → c19.regs reg = x.regs reg) ∧
      c19.regs rtHalf = .inl (m / 2) ∧
      c19.regs rtRem = .inl (rem - cnt) ∧
      c19.regs rtCurNode = .inl (if leftIsSmall then nn + 1 else nn) ∧
      c19.regs rwNextNode = .inl (nn + 2) ∧
      c19.regs rtWriteOff = .inl (off + (m - rem) + cnt) ∧
      c19.regs rtBktCnt = .inl (bktsLen + 1) ∧
      (∀ a, a < prevBase ∨
        (bktArrBase + 4 * pts.length ≤ a ∧ a < treeNodeBase) ∨
        treeCtrBase + 2 * d * pts.length ≤ a → c19.mem a = st.mem a) ∧
      (∀ u < nn, u ≠ curNode →
        (∀ (t : ℕ), t < 4 →
          c19.mem (treeNodeBase + 4 * u + t) = st.mem (treeNodeBase + 4 * u + t)) ∧
        (∀ j : Fin d,
          c19.mem (treeCtrBase + u * d + j.val) = st.mem (treeCtrBase + u * d + j.val))) ∧
      bboxSide Pset hPne jBest = bboxMaxSide hd Pset hPne ∧
      c19.mem (treeNodeBase + 4 * curNode) = .inl 1 ∧
      c19.mem (treeNodeBase + 4 * curNode + 1) = .inl nn ∧
      c19.mem (treeNodeBase + 4 * curNode + 2) = .inl (nn + 1) ∧
      c19.mem (treeNodeBase + 4 * curNode + 3) = .inr (bboxMaxSide hd Pset hPne) ∧
      (∀ j : Fin d,
        c19.mem (treeCtrBase + curNode * d + j.val) = .inr ((bboxCenter Pset hPne) j)) ∧
      (∀ k < bktsLen, ∀ (t : ℕ), t < 4 →
        c19.mem (bktArrBase + 4 * k + t) = st.mem (bktArrBase + 4 * k + t)) ∧
      c19.mem (bktArrBase + 4 * bktsLen) = .inl (if leftIsSmall then nn else nn + 1) ∧
      c19.mem (bktArrBase + 4 * bktsLen + 1) = .inl (off + (m - rem)) ∧
      c19.mem (bktArrBase + 4 * bktsLen + 2) = .inl cnt ∧
      c19.mem (bktArrBase + 4 * bktsLen + 3) = .inl (off + (m - rem)) ∧
      (∀ j : Fin d, OneDLLAt c19.mem prevBase nextBase headBase tailBase pts.length j.val
        (erasePref small cnt (lists j))) ∧
      (∀ (k : ℕ) (hk : k < small.length), c19.mem (ptBktBase + small[k]'hk) = .inl bktsLen) ∧
      (∀ p, p < pts.length → p ∉ small.take cnt →
        c19.mem (ptBktBase + p) = st.mem (ptBktBase + p)) ∧
      (∀ p ∈ small, p ∈ lists jBest) ∧
      (if leftIsSmall then
        ∀ p ∈ lists jBest, ∀ hp : p < pts.length,
          p ∈ small ↔ (pts[p]'hp) jBest < (bboxLo Pset hPne jBest + bboxHi Pset hPne jBest) / 2
      else
        ∀ p ∈ lists jBest, ∀ hp : p < pts.length,
          p ∈ small ↔
            (bboxLo Pset hPne jBest + bboxHi Pset hPne jBest) / 2 ≤ (pts[p]'hp) jBest) := by
  classical
  have hMulComm : pts.length * d = d * pts.length := Nat.mul_comm _ _
  have hDisj0 : pts.length * d ≤ prevBase := hDisj.1
  have hDisj0' : d * pts.length ≤ prevBase := by rw [← hMulComm]; exact hDisj.1
  have hDisj1 : prevBase + d * pts.length ≤ nextBase := hDisj.2.1
  have hDisj2 : nextBase + d * pts.length ≤ headBase := hDisj.2.2.1
  have hDisj3 : headBase + d ≤ tailBase := hDisj.2.2.2.1
  have hDisj4 : tailBase + d ≤ smallBufBase := hDisj.2.2.2.2.1
  have hDisj5 : smallBufBase + pts.length ≤ ptBktBase := hDisj.2.2.2.2.2.1
  have hDisj6 : ptBktBase + pts.length ≤ bktArrBase := hDisj.2.2.2.2.2.2.1
  have hDisj7 : bktArrBase + 4 * pts.length ≤ treeNodeBase := hDisj.2.2.2.2.2.2.2.1
  have hDisj8 : treeNodeBase + 8 * pts.length ≤ treeCtrBase := hDisj.2.2.2.2.2.2.2.2
  have hCurLt2n : curNode < 2 * pts.length := by omega
  have hPtsSt : WSPDPtsAt st.mem 0 pts :=
    hPts.agree fun a _ ha2 ↦ hMemOut a (Or.inl (by omega))
  -- Step A: Find longest axis `jBest` and write `center`, `maxSide` for `curNode`.
  have hHeadsSt : ∀ j : Fin d, ∃ hne : lists j ≠ [],
      st.mem (headBase + j.val) = .inl ((lists j).head hne) ∧
      st.mem (tailBase + j.val) = .inl ((lists j).getLast hne) ∧
      (∀ idx ∈ lists j, idx < pts.length) ∧
      idxPtsSet pts (lists j) = Pset ∧
      (lists j).Pairwise fun a b ↦
        (if h : a < pts.length then (pts[a]'h) j else 0) ≤
        (if h : b < pts.length then (pts[b]'h) j else 0) := fun j ↦ by
    rcases hDLL j with ⟨hne, _, hbnd, hh, ht, _⟩
    rcases hDLL ⟨0, hd⟩ with ⟨_, _, hbnd0, _⟩
    exact ⟨hne, hh, ht, hbnd,
      (idxPtsSet_eq_of_toFinset hbnd hbnd0 (hLSame j)).trans hMetaCurP.symm, hLSorts j⟩
  obtain ⟨a1, jBest, eAxis, ha1Fr, ha1Mem, ha1BJ, ha1BM, hjBestMax, ha1MS, ha1Ctr⟩ :=
    exec_wspdFindLongestAxisCode hd hPne
      ((hFr rwD (by decide)).trans hD) ((hFr rwHead (by decide)).trans hHead)
      ((hFr rwTail (by decide)).trans hTail) ((hFr rwTreeNode (by decide)).trans hTN)
      ((hFr rwTreeCtr (by decide)).trans hTC) hCurSt hPtsSt hHeadsSt
      (by omega) (by omega) (by omega) (by omega)
  set mid : ℝ := (bboxLo Pset hPne jBest + bboxHi Pset hPne jBest) / 2
  have ha1FrS : ∀ reg, reg ∉ splitScratchRegs → a1.regs reg = x.regs reg := fun reg hreg ↦
    (ha1Fr reg (fun hm ↦ hreg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide))).trans (hFr reg hreg)
  -- Step B: Lockstep scan on list `jBest` at threshold `mid`.
  have ha1Pts : WSPDPtsAt a1.mem 0 pts :=
    hPtsSt.agree fun a _ ha2 ↦ ha1Mem a (by omega) (Or.inl (by omega))
  have ha1DLL : ∀ j : Fin d,
      OneDLLAt a1.mem prevBase nextBase headBase tailBase pts.length j.val (lists j) := fun j ↦
    (hDLL j).agree
      (fun a _ _ ↦ by
        have h1 : (j.val + 1) * pts.length ≤ d * pts.length :=
          Nat.mul_le_mul_right pts.length j.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1
        exact ha1Mem a (by omega) (Or.inl (by omega)))
      (fun a _ _ ↦ by
        have h1 : (j.val + 1) * pts.length ≤ d * pts.length :=
          Nat.mul_le_mul_right pts.length j.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1
        exact ha1Mem a (by omega) (Or.inl (by omega)))
      (ha1Mem _ (by omega) (Or.inl (by omega)))
      (ha1Mem _ (by omega) (Or.inl (by omega)))
  have hBndJ : ∀ p ∈ lists jBest, p < pts.length := (hDLL jBest).2.2.1
  have hStrictLo : ∀ hne : lists jBest ≠ [],
      (pts[(lists jBest).head hne]'(hBndJ _ (List.head_mem hne))) jBest < mid := fun hne ↦ by
    have hlo := bboxLo_eq_head hne hBndJ jBest (hLSorts jBest)
    have hset := (hHeadsSt jBest).choose_spec.2.2.2.1
    have hpos : 0 < bboxSide Pset hPne jBest :=
      hjBestMax ▸ bboxMaxSide_pos_of_two_le hd hPne (by omega)
    rw [bboxSide_eq] at hpos
    have hloEq : (pts[(lists jBest).head hne]'(hBndJ _ (List.head_mem hne))) jBest =
        bboxLo Pset hPne jBest := by simpa [hset] using hlo.symm
    dsimp [mid]; linarith
  have hStrictHi : ∀ hne : lists jBest ≠ [],
      mid < (pts[(lists jBest).getLast hne]'(hBndJ _ (List.getLast_mem hne))) jBest :=
    fun hne ↦ by
      have hhi := bboxHi_eq_getLast hne hBndJ jBest (hLSorts jBest)
      have hset := (hHeadsSt jBest).choose_spec.2.2.2.1
      have hpos : 0 < bboxSide Pset hPne jBest :=
        hjBestMax ▸ bboxMaxSide_pos_of_two_le hd hPne (by omega)
      rw [bboxSide_eq] at hpos
      have hhiEq : (pts[(lists jBest).getLast hne]'(hBndJ _ (List.getLast_mem hne))) jBest =
          bboxHi Pset hPne jBest := by simpa [hset] using hhi.symm
      dsimp [mid]; linarith
  obtain ⟨a2, cnt, leftIsSmall, small, eScan, ha2Fr, ha2Mem, hcnt1, h2cnt, ha2Sz, ha2LS,
    ha2SB, hSmallLen, hSmallNd, hSmallSub, hSmallPart⟩ :=
    exec_wspdLockstepScanCode
      ((ha1FrS rwN (by decide)).trans hN) ((ha1FrS rwD (by decide)).trans hD)
      ((ha1FrS rwPrev (by decide)).trans hPrev) ((ha1FrS rwNext (by decide)).trans hNext)
      ((ha1FrS rwHead (by decide)).trans hHead) ((ha1FrS rwTail (by decide)).trans hTail)
      ((ha1FrS rwSmallBuf (by decide)).trans hSB) ha1BJ ha1BM ha1Pts (ha1DLL jBest)
      hBndJ (hLSorts jBest) hStrictLo hStrictHi
      ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hllJ := hLLens jBest
  have ha2FrS : ∀ reg, reg ∉ splitScratchRegs → a2.regs reg = x.regs reg := fun reg hreg ↦
    (ha2Fr reg (fun hm ↦ hreg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))).trans
      (ha1FrS reg hreg)
  have ha2Keep : ∀ reg ∈ ([rwNextNode, rtWriteOff, rtCurNode, rtHalf, rtRem, rtBktCnt] :
      List (Fin rWSPD)), a2.regs reg = st.regs reg := fun reg hm ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (ha2Fr _ (by decide)).trans (ha1Fr _ (by decide))
  -- Step C via helper `exec_wspdPartialSplitStepCode_stepC`.
  obtain ⟨c14, eStepC, hc14Fr, hc14NN, hc14WO, hc14Cur, hc14Half, hc14Rem, hc14BC, hc14Sz,
    hc14MemO, hc14TN0, hc14TN1, hc14TN2, hc14B0, hc14B1, hc14B2, hc14B3⟩ :=
    exec_wspdPartialSplitStepCode_stepC hBA hTN hHalf hRem hCurSt hNNSt hWOSt hBCSt
      ha2FrS ha2Keep ha2Sz ha2LS (by omega)
  -- Step D: Unlink all `cnt` points of `small` from all `d` DLLs and tag `ptBkt[p] = bktsLen`.
  have hSmallMemAll : ∀ j : Fin d, ∀ p ∈ small, p ∈ lists j := fun j p hp ↦ by
    have hpJ := hSmallSub p hp
    have hp0 := List.mem_toFinset.mp (hLSame jBest ▸ List.mem_toFinset.mpr hpJ)
    exact List.mem_toFinset.mp ((hLSame j).symm ▸ List.mem_toFinset.mpr hp0)
  have hc14MemPrev : ∀ a, a < ptBktBase → c14.mem a = a2.mem a := fun a ha ↦
    hc14MemO a (Or.inl (by omega)) (Or.inl (by omega))
  let c15 := c14.set rtBestJ (.inl 0)
  have ec15 : RExecWithin rWSPD (rConstNat rtBestJ 0) c14 c15 1 :=
    exec_rConstNat rtBestJ 0 c14
  obtain ⟨c16, eUnlink, hc16Fr, hc16NN, hc16WO, hc16Cur, hc16Half, hc16Rem, hc16BC, hc16Sz,
    hc16MemO, hc16DLL, hc16Tag, hc16Untag⟩ :=
    exec_wspdUnlinkSmallLoop hN hD hPrev hNext hHead hTail hSB hPB
      hDisj1 hDisj2 hDisj3 hDisj4 hDisj5 hSmallLen hSmallNd hLLens (by omega) (by omega)
      hSmallMemAll (fun p hp ↦ hBndJ p (hSmallSub p hp))
      (fun reg hreg ↦ by
        dsimp [c15]; rw [rdata_set_of_not_mem hreg (by decide)]; exact hc14Fr reg hreg)
      (by dsimp [c15]; rw [rdata_set_regs_of_ne _ (by decide)]; exact hc14NN)
      (by dsimp [c15]; rw [rdata_set_regs_of_ne _ (by decide)]; exact hc14WO)
      (by dsimp [c15]; rw [rdata_set_regs_of_ne _ (by decide)]; exact hc14Cur)
      (by dsimp [c15]; rw [rdata_set_regs_of_ne _ (by decide)]; exact hc14Half)
      (by dsimp [c15]; rw [rdata_set_regs_of_ne _ (by decide)]; exact hc14Rem)
      (by dsimp [c15]; rw [rdata_set_regs_of_ne _ (by decide)]; exact hc14BC)
      (by dsimp [c15]; rw [rdata_set_regs_of_ne _ (by decide)]; exact hc14Sz)
      (rdata_set_regs_self _ _ _)
      (fun j ↦ (ha1DLL j).agree
        (fun a _ _ ↦ by
          have h1 : (j.val + 1) * pts.length ≤ d * pts.length :=
            Nat.mul_le_mul_right pts.length j.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1
          exact (hc14MemPrev a (by omega)).trans (ha2Mem a (Or.inl (by omega))))
        (fun a _ _ ↦ by
          have h1 : (j.val + 1) * pts.length ≤ d * pts.length :=
            Nat.mul_le_mul_right pts.length j.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1
          exact (hc14MemPrev a (by omega)).trans (ha2Mem a (Or.inl (by omega))))
        ((hc14MemPrev _ (by omega)).trans (ha2Mem _ (Or.inl (by omega))))
        ((hc14MemPrev _ (by omega)).trans (ha2Mem _ (Or.inl (by omega)))))
      (fun k hk ↦ by
        rw [show c15.mem (smallBufBase + k) = c14.mem (smallBufBase + k) from rfl,
          hc14MemPrev _ (by omega)]
        exact ha2SB k (by omega))
  -- Final 3 instructions: `rtBktCnt += 1`, `rtRem -= cnt`.
  let c17 := c16.set rtTmp (.inl 1)
  let c18 := c17.set rtBktCnt (.inl (bktsLen + 1))
  let c19 := c18.set rtRem (.inl (rem - cnt))
  have ec17 : RExecWithin rWSPD (rConstNat rtTmp 1) c16 c17 1 := exec_rConstNat rtTmp 1 c16
  have ec18 : RExecWithin rWSPD (rNatAdd rtBktCnt rtBktCnt rtTmp) c17 c18 1 :=
    exec_rNatAdd (by dsimp [c17]; rw [rdata_set_regs_of_ne _ (by decide), hc16BC])
      (rdata_set_regs_self _ _ _)
  have ec19 : RExecWithin rWSPD (rNatSub rtRem rtRem rtSzSmall) c18 c19 1 :=
    exec_rNatSub
      (by dsimp [c18, c17]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hc16Rem)
      (by dsimp [c18, c17]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hc16Sz)
  have hc19MemEq16 : c19.mem = c16.mem := rfl
  have hc19TreeMem : ∀ a, treeNodeBase ≤ a → c19.mem a = c14.mem a := fun a ha ↦
    hc16MemO a (Or.inr (Or.inr (by omega)))
  have hCurMul : curNode * d + d ≤ 2 * d * pts.length := by
    have h1 : (curNode + 1) * d ≤ (2 * pts.length) * d := Nat.mul_le_mul_right d hCurLt2n
    have h2 : (2 * pts.length) * d = 2 * d * pts.length := Nat.mul_right_comm 2 pts.length d
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hTailD := (ec15.seq (eUnlink.seq (ec17.seq (ec18.seq ec19)))).mono
    (T₂ := 1 + (cnt * (22 * d + 12) + 2) + 3) (by omega)
  have eIter : RExecWithin rWSPD wspdPartialSplitStepCode st c19 ((50 * d + 150) * cnt - 2) :=
    (eAxis.seq (eScan.seq (eStepC _ _ _ hTailD))).mono (by
      have hStep2 : (23 * d + 18) + (30 * cnt + 45) +
          (28 + (1 + (cnt * (22 * d + 12) + 2) + 3)) + 2 ≤ (50 * d + 150) * cnt := by nlinarith
      omega)
  refine ⟨c19, jBest, cnt, leftIsSmall, small, hcnt1, by omega, hSmallLen, hSmallNd, eIter,
    fun reg hreg ↦ by
      dsimp [c19, c18, c17]
      repeat rw [rdata_set_of_not_mem hreg (by decide)]
      exact hc16Fr reg hreg,
    by dsimp [c19, c18, c17]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hc16Half,
    rdata_set_regs_self _ _ _,
    by dsimp [c19, c18, c17]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hc16Cur,
    by dsimp [c19, c18, c17]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hc16NN,
    by dsimp [c19, c18, c17]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hc16WO,
    by dsimp [c19]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self],
    fun a ha ↦ by
      rw [hc19MemEq16]
      have h1 : c16.mem a = c14.mem a := hc16MemO a (by rcases ha with h | ⟨h, _⟩ | h <;> omega)
      have h2 : c14.mem a = a2.mem a :=
        hc14MemO a (by rcases ha with h | ⟨h, _⟩ | h <;> omega)
          (by rcases ha with h | ⟨_, h⟩ | h <;> omega)
      have h3 : a2.mem a = a1.mem a := ha2Mem a (by rcases ha with h | ⟨h, _⟩ | h <;> omega)
      have h4 : a1.mem a = st.mem a := ha1Mem a (by rcases ha with h | ⟨_, h⟩ | h <;> omega)
        (by rcases ha with h | ⟨_, h⟩ | h <;> omega)
      exact h1.trans (h2.trans (h3.trans h4)),
    fun u hu hne ↦ ⟨fun t ht ↦ by
        rw [hc19TreeMem _ (by omega),
          hc14MemO _ (Or.inr (by omega)) (by
            by_cases hlt : u < curNode
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)),
          ha2Mem _ (Or.inr (by omega)), ha1Mem _ (by omega) (Or.inl (by omega))],
      fun j ↦ by
        rw [hc19TreeMem _ (by omega),
          hc14MemO _ (Or.inr (by omega)) (Or.inr (by omega)),
          ha2Mem _ (Or.inr (by omega)),
          ha1Mem _ (by omega) (by
            by_cases hlt : u < curNode
            · left; have : (u + 1) * d ≤ curNode * d := Nat.mul_le_mul_right d hlt
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            · right; have : (curNode + 1) * d ≤ u * d := Nat.mul_le_mul_right d (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; omega)]⟩,
    hjBestMax,
    by rw [hc19TreeMem _ (by omega)]; exact hc14TN0,
    by rw [hc19TreeMem _ (by omega)]; exact hc14TN1,
    by rw [hc19TreeMem _ (by omega)]; exact hc14TN2,
    by rw [hc19TreeMem _ (by omega), hc14MemO _ (Or.inr (by omega)) (Or.inr (by omega)),
         ha2Mem _ (Or.inr (by omega))]; exact ha1MS,
    fun j ↦ by
      rw [hc19TreeMem _ (by omega), hc14MemO _ (Or.inr (by omega)) (Or.inr (by omega)),
        ha2Mem _ (Or.inr (by omega))]; exact ha1Ctr j,
    fun k hk t ht ↦
      (hc16MemO _ (Or.inr (Or.inr (by omega)))).trans
      ((hc14MemO _ (Or.inl (by omega)) (Or.inl (by omega))).trans
      ((ha2Mem _ (Or.inr (by omega))).trans (ha1Mem _ (by omega) (Or.inl (by omega))))),
    (hc16MemO _ (Or.inr (Or.inr (by omega)))).trans hc14B0,
    (hc16MemO _ (Or.inr (Or.inr (by omega)))).trans hc14B1,
    (hc16MemO _ (Or.inr (Or.inr (by omega)))).trans hc14B2,
    (hc16MemO _ (Or.inr (Or.inr (by omega)))).trans hc14B3,
    hc16DLL, fun k hk ↦ hc16Tag k (by omega),
    fun p hp hpNot ↦ by
      rw [hc19MemEq16, hc16Untag p hp hpNot]
      rw [show c15.mem (ptBktBase + p) = c14.mem (ptBktBase + p) from rfl,
        hc14MemO _ (Or.inl (by omega)) (Or.inl (by omega)),
        ha2Mem _ (Or.inr (by omega)), ha1Mem _ (by omega) (Or.inl (by omega))],
    hSmallSub, hSmallPart⟩

/-- One iteration of the partial-split-tree `while rtHalf < rtRem` loop preserves `SplitInv`,
reduces the remaining point count by `cnt ≥ 1`, and completes in `(50 * d + 150) * cnt - 2`
Real-RAM steps. -/
theorem exec_wspdPartialSplitStepCode {d : ℕ} (hd : 0 < d) {x st : RData rWSPD}
    {pts : List (Point d)} (hPtsNd : pts.Nodup)
    {prevBase nextBase headBase tailBase smallBufBase ptBktBase bktArrBase
      treeNodeBase treeCtrBase curNode0 off m nextNode0 rem : ℕ}
    {lists0 : Fin d → List ℕ} {nmeta0 : ℕ → NodeMeta hd}
    (hN : x.regs rwN = .inl pts.length) (hD : x.regs rwD = .inl d)
    (hPrev : x.regs rwPrev = .inl prevBase) (hNext : x.regs rwNext = .inl nextBase)
    (hHead : x.regs rwHead = .inl headBase) (hTail : x.regs rwTail = .inl tailBase)
    (hSB : x.regs rwSmallBuf = .inl smallBufBase)
    (hPB : x.regs rwPtBkt = .inl ptBktBase)
    (hBA : x.regs rwBktArr = .inl bktArrBase)
    (hTN : x.regs rwTreeNode = .inl treeNodeBase)
    (hTC : x.regs rwTreeCtr = .inl treeCtrBase)
    (hm2 : 2 ≤ m)
    (hOffLe : off + m ≤ pts.length)
    (hCurLt : curNode0 < nextNode0)
    (hNNBound : nextNode0 + 2 * (m - 1) ≤ 2 * pts.length)
    (hPts : WSPDPtsAt x.mem 0 pts)
    (hDisj : pts.length * d ≤ prevBase ∧
      prevBase + d * pts.length ≤ nextBase ∧
      nextBase + d * pts.length ≤ headBase ∧
      headBase + d ≤ tailBase ∧
      tailBase + d ≤ smallBufBase ∧
      smallBufBase + pts.length ≤ ptBktBase ∧
      ptBktBase + pts.length ≤ bktArrBase ∧
      bktArrBase + 4 * pts.length ≤ treeNodeBase ∧
      treeNodeBase + 8 * pts.length ≤ treeCtrBase)
    (hInv : SplitInv hd x pts prevBase nextBase headBase tailBase ptBktBase bktArrBase
      treeNodeBase treeCtrBase curNode0 off m nextNode0 lists0 nmeta0 st rem)
    (hGt : m / 2 < rem) :
    ∃ (st' : RData rWSPD) (cnt : ℕ),
      1 ≤ cnt ∧ cnt < rem ∧
      RExecWithin rWSPD wspdPartialSplitStepCode st st' ((50 * d + 150) * cnt - 2) ∧
      SplitInv hd x pts prevBase nextBase headBase tailBase ptBktBase bktArrBase
        treeNodeBase treeCtrBase curNode0 off m nextNode0 lists0 nmeta0 st' (rem - cnt) := by
  classical
  rcases hInv with ⟨hFr, hHalf, hRem, hRem1, hRemLe, hMemOut,
    curNode, nn, nmeta, lists, bkts, newInt,
    hCurSt, hNNSt, hWOSt, hBCSt, hNNeq, hBktRemLe, hCurLtNN, hCurRange, hCurNotInt, hCur0In,
    hMetaEq0, hOldTreeMem, hDLL, hLLens, hLSame, hLSorts, hMetaCurP,
    hIntLen, hIntNd, hIntRange, hIntCard, hIntFin, hBktsAt, hBktSpec, hBktDisj, hBktOff,
    hBktDisjAct, hPart, hCovV, hChildDisj, hChildGe, hChildCov⟩
  have hRem2 : 2 ≤ rem := by omega
  have hnnLt2n : nn + 2 ≤ 2 * pts.length := by omega
  set Pset := (nmeta curNode).P
  have hPne : Pset.Nonempty := (nmeta curNode).hP
  have hPcard : Pset.card = rem := by
    rcases hDLL ⟨0, hd⟩ with ⟨_, hnd0, hbnd0, _⟩
    rw [show Pset = idxPtsSet pts (lists ⟨0, hd⟩) from hMetaCurP,
      card_idxPtsSet_of_nodup hPtsNd hnd0 hbnd0, hLLens ⟨0, hd⟩]
  obtain ⟨c19, jBest, cnt, leftIsSmall, small, hcnt1, h2cnt, hSmallLen, hSmallNd, eIter,
    hc19Fr, hc19Half, hc19Rem, hc19Cur, hc19NN, hc19WO, hc19BC, hc19MemOut, hc19OldTree,
    hjBestMax, hc19TN0, hc19TN1, hc19TN2, hc19MS, hc19Ctr, hc19BktOld,
    hc19B0, hc19B1, hc19B2, hc19B3, hc19DLL, hc19Tag, hc19Untag, hSmallSub, hSmallPart⟩ :=
    exec_wspdPartialSplitStepCode_exec hd hPne hN hD hPrev hNext hHead hTail hSB hPB hBA hTN hTC
      hm2 hOffLe hnnLt2n hCurLtNN hBktRemLe hPts hDisj hFr hHalf hRem hRem2 hRemLe hMemOut
      hCurSt hNNSt hWOSt hBCSt hDLL hLLens hLSame hLSorts hMetaCurP hPcard
  set ul : ℕ := nn
  set ur : ℕ := nn + 1
  set smallNode : ℕ := if leftIsSmall then ul else ur
  set largeNode : ℕ := if leftIsSmall then ur else ul
  have hBndJ : ∀ p ∈ lists jBest, p < pts.length := (hDLL jBest).2.2.1
  have hSmallMemAll : ∀ j : Fin d, ∀ p ∈ small, p ∈ lists j := fun j p hp ↦ by
    have hpJ := hSmallSub p hp
    have hp0 := List.mem_toFinset.mp (hLSame jBest ▸ List.mem_toFinset.mpr hpJ)
    exact List.mem_toFinset.mp ((hLSame j).symm ▸ List.mem_toFinset.mpr hp0)
  have hSetJ : idxPtsSet pts (lists jBest) = Pset :=
    (idxPtsSet_eq_of_toFinset hBndJ (hDLL ⟨0, hd⟩).2.2.1 (hLSame jBest)).trans hMetaCurP.symm
  -- Build updated `nmeta'`, `lists'`, `bkts'`, `newInt'` and verify `SplitInv c19 (rem - cnt)`.
  obtain ⟨mL, mR, hmLP, hmRP, _, _, hU, hDisjLR, hCardL, hCardR, hBL, hBR, hBDisj, hSL, hSR⟩ :=
    fairSplit_nodeMeta hd (nmeta curNode) (by change 2 ≤ Pset.card; omega) jBest hjBestMax
  let nmeta' : ℕ → NodeMeta hd := fun v ↦
    if v = ul then mL else if v = ur then mR else nmeta v
  have hMeta'Old : ∀ v < nn, nmeta' v = nmeta v := fun v hv ↦ by
    simp [nmeta', show v ≠ ul by omega, show v ≠ ur by omega]
  have hMeta'UL : nmeta' ul = mL := by simp [nmeta']
  have hMeta'UR : nmeta' ur = mR := by simp [nmeta', show ur ≠ ul by omega]
  let lists' : Fin d → List ℕ := fun j ↦ erasePref small cnt (lists j)
  let newBk : WSPDBucket := ⟨smallNode, off + (m - rem), cnt, small.toFinset⟩
  let bkts' := bkts ++ [newBk]
  let newInt' := curNode :: newInt
  have hSmallTakeAll : small.take cnt = small := List.take_of_length_le (by omega)
  have hMemP : ∀ q, q ∈ Pset ↔ ∃ idx ∈ lists jBest, ∃ h : idx < pts.length, pts[idx]'h = q := by
    intro q; rw [← hSetJ]; exact mem_idxPtsSet_iff hBndJ q
  have hSmallSet : ∀ (p : Point d),
      p ∈ idxPtsSet pts small.toFinset.toList ↔
        if leftIsSmall then p ∈ mL.P else p ∈ mR.P := by
    intro p
    have hBndS : ∀ q ∈ small.toFinset.toList, q < pts.length := fun q hq ↦
      hBndJ q (hSmallSub q (List.mem_toFinset.mp (Finset.mem_toList.mp hq)))
    rw [mem_idxPtsSet_iff hBndS]
    cases hLS : leftIsSmall
    · simp only [Bool.false_eq_true, ↓reduceIte, hmRP, Finset.mem_filter]
      rw [hLS] at hSmallPart; simp only [Bool.false_eq_true, ↓reduceIte] at hSmallPart
      constructor
      · rintro ⟨idx, hidx, hlt, rfl⟩
        have hS := List.mem_toFinset.mp (Finset.mem_toList.mp hidx)
        have hJ := hSmallSub idx hS
        exact ⟨(hMemP _).mpr ⟨idx, hJ, hlt, rfl⟩, (hSmallPart idx hJ hlt).mp hS⟩
      · rintro ⟨hpP, hge⟩
        rcases (hMemP p).mp hpP with ⟨idx, hJ, hlt, rfl⟩
        exact ⟨idx,
          Finset.mem_toList.mpr (List.mem_toFinset.mpr ((hSmallPart idx hJ hlt).mpr hge)),
          hlt, rfl⟩
    · simp only [↓reduceIte, hmLP, Finset.mem_filter]
      rw [hLS] at hSmallPart; simp only [↓reduceIte] at hSmallPart
      constructor
      · rintro ⟨idx, hidx, hlt, rfl⟩
        have hS := List.mem_toFinset.mp (Finset.mem_toList.mp hidx)
        have hJ := hSmallSub idx hS
        exact ⟨(hMemP _).mpr ⟨idx, hJ, hlt, rfl⟩, (hSmallPart idx hJ hlt).mp hS⟩
      · rintro ⟨hpP, hltP⟩
        rcases (hMemP p).mp hpP with ⟨idx, hJ, hlt, rfl⟩
        exact ⟨idx,
          Finset.mem_toList.mpr (List.mem_toFinset.mpr ((hSmallPart idx hJ hlt).mpr hltP)),
          hlt, rfl⟩
  have hLargeSet : ∀ (p : Point d),
      p ∈ idxPtsSet pts (lists' ⟨0, hd⟩) ↔
        if leftIsSmall then p ∈ mR.P else p ∈ mL.P := by
    intro p
    have hspec0 :=
      erasePref_spec hSmallNd cnt (by omega) (lists ⟨0, hd⟩) (hDLL ⟨0, hd⟩).2.1
        (hSmallMemAll ⟨0, hd⟩)
    have hBndL : ∀ q ∈ lists' ⟨0, hd⟩, q < pts.length := fun q hq ↦
      (hDLL ⟨0, hd⟩).2.2.1 q ((hspec0.2.2 q).mp hq).1
    rw [mem_idxPtsSet_iff hBndL]
    have hMem0J : ∀ idx, idx ∈ lists ⟨0, hd⟩ ↔ idx ∈ lists jBest := fun idx ↦ by
      rw [← List.mem_toFinset, ← List.mem_toFinset, hLSame jBest]
    cases hLS : leftIsSmall
    · simp only [Bool.false_eq_true, ↓reduceIte, hmLP, Finset.mem_filter]
      rw [hLS] at hSmallPart; simp only [Bool.false_eq_true, ↓reduceIte] at hSmallPart
      constructor
      · rintro ⟨idx, hidx, hlt, rfl⟩
        obtain ⟨h0, hNotS⟩ := (hspec0.2.2 idx).mp hidx
        rw [hSmallTakeAll] at hNotS
        have hJ := (hMem0J idx).mp h0
        exact ⟨(hMemP _).mpr ⟨idx, hJ, hlt, rfl⟩,
          not_le.mp (mt (hSmallPart idx hJ hlt).mpr hNotS)⟩
      · rintro ⟨hpP, hltP⟩
        rcases (hMemP p).mp hpP with ⟨idx, hJ, hlt, rfl⟩
        have hNotS : idx ∉ small := fun hs ↦ by
          have hge := (hSmallPart idx hJ hlt).mp hs
          linarith
        exact ⟨idx, (hspec0.2.2 idx).mpr ⟨(hMem0J idx).mpr hJ, by rwa [hSmallTakeAll]⟩, hlt, rfl⟩
    · simp only [↓reduceIte, hmRP, Finset.mem_filter]
      rw [hLS] at hSmallPart; simp only [↓reduceIte] at hSmallPart
      constructor
      · rintro ⟨idx, hidx, hlt, rfl⟩
        obtain ⟨h0, hNotS⟩ := (hspec0.2.2 idx).mp hidx
        rw [hSmallTakeAll] at hNotS
        have hJ := (hMem0J idx).mp h0
        exact ⟨(hMemP _).mpr ⟨idx, hJ, hlt, rfl⟩,
          not_lt.mp (mt (hSmallPart idx hJ hlt).mpr hNotS)⟩
      · rintro ⟨hpP, hge⟩
        rcases (hMemP p).mp hpP with ⟨idx, hJ, hlt, rfl⟩
        have hNotS : idx ∉ small := fun hs ↦ by
          have hltP := (hSmallPart idx hJ hlt).mp hs
          linarith
        exact ⟨idx, (hspec0.2.2 idx).mpr ⟨(hMem0J idx).mpr hJ, by rwa [hSmallTakeAll]⟩, hlt, rfl⟩
  refine ⟨c19, cnt, hcnt1, by omega, eIter, ?_⟩
  refine ⟨hc19Fr, hc19Half, hc19Rem, by omega, by omega,
    fun a ha ↦ (hc19MemOut a ha).trans (hMemOut a ha),
    largeNode, nn + 2, nmeta', lists', bkts', newInt',
    hc19Cur, hc19NN,
    by rw [hc19WO]; congr 1; omega,
    by simp [bkts', hc19BC],
    by simp [bkts']; omega, by simp [bkts']; omega,
    by cases leftIsSmall <;> simp [largeNode, ul, ur],
    Or.inr (by cases leftIsSmall <;> simp [largeNode, ul, ur] <;> omega),
    fun hm ↦ by
      simp only [newInt', List.mem_cons] at hm
      rcases hm with hEq | hIn
      · cases leftIsSmall <;> simp [largeNode, ul, ur] at hEq <;> omega
      · have hrg := hIntRange largeNode hIn
        cases leftIsSmall <;> simp [largeNode, ul, ur] at hrg <;> omega,
    Or.inr ⟨by simp [bkts'], by
      rcases hCur0In with ⟨_, hEq⟩ | ⟨_, hIn⟩
      · exact hEq ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ hIn⟩,
    fun u hu ↦ (hMeta'Old u (by omega)).trans (hMetaEq0 u hu),
    fun u hu hne ↦ by
      have hneu : u ≠ curNode := by rcases hCurRange with rfl | hge <;> omega
      have hP := hc19OldTree u (by omega) hneu
      exact ⟨fun t ht ↦ (hP.1 t ht).trans ((hOldTreeMem u hu hne).1 t ht),
        fun j ↦ (hP.2 j).trans ((hOldTreeMem u hu hne).2 j)⟩,
    hc19DLL,
    fun j ↦ by
      dsimp only [lists']
      have hs := erasePref_spec hSmallNd cnt (by omega) (lists j) (hDLL j).2.1 (hSmallMemAll j)
      have hl := hLLens j; omega,
    fun j ↦ by
      ext q
      have hsj := erasePref_spec hSmallNd cnt (by omega) (lists j) (hDLL j).2.1 (hSmallMemAll j)
      have hs0 := erasePref_spec hSmallNd cnt (by omega) (lists ⟨0, hd⟩) (hDLL ⟨0, hd⟩).2.1
        (hSmallMemAll ⟨0, hd⟩)
      simp only [List.mem_toFinset, lists', hsj.2.2, hs0.2.2]
      have hEq : q ∈ lists j ↔ q ∈ lists ⟨0, hd⟩ := by
        rw [← List.mem_toFinset, ← List.mem_toFinset, hLSame j]
      rw [hEq],
    fun j ↦ erasePref_pairwise small cnt (hLSorts j),
    by ext p; rw [hLargeSet p]
       cases hLS : leftIsSmall <;> simp [largeNode, hLS, hMeta'UL, hMeta'UR],
    by simp [newInt', bkts', hIntLen],
    List.nodup_cons.mpr ⟨hCurNotInt, hIntNd⟩,
    fun u hu ↦ by
      simp only [newInt', List.mem_cons] at hu
      rcases hu with rfl | hIn
      · rcases hCurRange with rfl | hge
        · exact Or.inl rfl
        · exact Or.inr ⟨hge, by omega⟩
      · rcases hIntRange u hIn with rfl | ⟨h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, by omega⟩,
    fun u hu ↦ by
      simp only [newInt', List.mem_cons] at hu
      rcases hu with rfl | hIn
      · rw [hMeta'Old u hCurLtNN]; change 2 ≤ Pset.card; omega
      · have huLt : u < nn := by rcases hIntRange u hIn with rfl | ⟨_, h2⟩ <;> omega
        rw [hMeta'Old u huLt]; exact hIntCard u hIn,
    fun u hu ↦ by
      simp only [newInt', List.mem_cons] at hu
      rcases hu with rfl | hIn
      · right
        dsimp only
        rw [hMeta'Old u hCurLtNN]
        refine ⟨by change 2 ≤ Pset.card; omega, ul, ur, by omega, by omega, by omega, by omega,
          by omega, hc19TN0, hc19TN1, hc19TN2, hc19MS, hc19Ctr, ?_⟩
        rw [hMeta'UL, hMeta'UR]
        exact ⟨hU, hDisjLR, hCardL, hCardR, hBL, hBR, hBDisj, hSL, hSR⟩
      · have huLt : u < nn := by rcases hIntRange u hIn with rfl | ⟨_, h2⟩ <;> omega
        have hne : u ≠ curNode := fun h ↦ hCurNotInt (h ▸ hIn)
        have hP := hc19OldTree u huLt hne
        exact (hIntFin u hIn).mono (by omega) hMeta'Old huLt hP.1 hP.2,
    fun k hk ↦ by
      simp only [bkts', List.length_append, List.length_singleton] at hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · rw [List.getElem_append_left hlt]
        have hprev := hBktsAt k hlt
        exact ⟨(hc19BktOld k hlt 0 (by omega)).trans hprev.1,
          (hc19BktOld k hlt 1 (by omega)).trans hprev.2.1,
          (hc19BktOld k hlt 2 (by omega)).trans hprev.2.2.1,
          (hc19BktOld k hlt 3 (by omega)).trans hprev.2.2.2⟩
      · rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton, newBk]
        exact ⟨hc19B0, hc19B1, hc19B2, hc19B3⟩,
    fun k hk ↦ by
      simp only [bkts', List.length_append, List.length_singleton] at hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · rw [List.getElem_append_left hlt]
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hBktSpec k hlt
        refine ⟨h1, h2, h3, by omega, h5,
          by cases leftIsSmall <;> simp [largeNode, ul, ur] <;> omega,
          fun hm ↦ by
            simp only [newInt', List.mem_cons] at hm
            rcases hm with rfl | hIn
            · exact h6 rfl
            · exact h7 hIn,
          by rw [hMeta'Old _ h4]; exact h8,
          fun p hp ↦ ⟨(h9 p hp).1, ?_⟩⟩
        have hpNotS : p ∉ small.take cnt := by
          rw [hSmallTakeAll]
          intro hs
          have h0 := List.mem_toFinset.mpr (hSmallMemAll ⟨0, hd⟩ p hs)
          exact Finset.disjoint_left.mp (hBktDisjAct k hlt) hp h0
        exact (hc19Untag p (h9 p hp).1 hpNotS).trans (h9 p hp).2
      · rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton, newBk]
        refine ⟨hcnt1, by omega, by rw [List.toFinset_card_of_nodup hSmallNd, hSmallLen],
          by cases leftIsSmall <;> simp [smallNode, ul, ur],
          by cases leftIsSmall <;> simp [smallNode, ul, ur] <;> omega,
          by cases leftIsSmall <;> simp [smallNode, largeNode, ul, ur],
          fun hm ↦ by
            simp only [newInt', List.mem_cons] at hm
            rcases hm with hEq | hIn
            · cases leftIsSmall <;> simp [smallNode, ul, ur] at hEq <;> omega
            · have hrg := hIntRange smallNode hIn
              cases leftIsSmall <;> simp [smallNode, ul, ur] at hrg <;> omega,
          by ext p; rw [hSmallSet p]
             cases hLS : leftIsSmall <;> simp [smallNode, hLS, hMeta'UL, hMeta'UR],
          fun p hp ↦ by
            have hpS := List.mem_toFinset.mp hp
            rcases List.getElem_of_mem hpS with ⟨t, ht, rfl⟩
            exact ⟨hBndJ _ (hSmallSub _ hpS), hc19Tag t ht⟩⟩,
    fun k₁ k₂ h1 h2 hne ↦ by
      simp only [bkts', List.length_append, List.length_singleton] at h1 h2
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h1lt | rfl <;>
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h2lt | rfl
      · rw [List.getElem_append_left h1lt, List.getElem_append_left h2lt]
        exact hBktDisj k₁ k₂ h1lt h2lt hne
      · rw [List.getElem_append_left h1lt, List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton, newBk]
        have hsp := hBktSpec k₁ h1lt
        have hoff := hBktOff k₁ h1lt
        refine ⟨by cases leftIsSmall <;> simp [smallNode, ul, ur] <;> omega,
          Finset.disjoint_left.mpr fun p hp1 hp2 ↦
            Finset.disjoint_left.mp (hBktDisjAct k₁ h1lt) hp1
              (List.mem_toFinset.mpr (hSmallMemAll ⟨0, hd⟩ p (List.mem_toFinset.mp hp2))),
          Or.inl hoff.2⟩
      · rw [List.getElem_append_right le_rfl, List.getElem_append_left h2lt]
        simp only [Nat.sub_self, List.getElem_singleton, newBk]
        have hsp := hBktSpec k₂ h2lt
        have hoff := hBktOff k₂ h2lt
        refine ⟨by cases leftIsSmall <;> simp [smallNode, ul, ur] <;> omega,
          Finset.disjoint_right.mpr fun p hp2 hp1 ↦
            Finset.disjoint_left.mp (hBktDisjAct k₂ h2lt) hp2
              (List.mem_toFinset.mpr (hSmallMemAll ⟨0, hd⟩ p (List.mem_toFinset.mp hp1))),
          Or.inr hoff.2⟩
      · exact absurd rfl hne,
    fun k hk ↦ by
      simp only [bkts', List.length_append, List.length_singleton] at hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · rw [List.getElem_append_left hlt]
        have := hBktOff k hlt; exact ⟨this.1, by omega⟩
      · rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton, newBk]; omega,
    fun k hk ↦ by
      simp only [bkts', List.length_append, List.length_singleton] at hk
      have hs0 := erasePref_spec hSmallNd cnt (by omega) (lists ⟨0, hd⟩) (hDLL ⟨0, hd⟩).2.1
        (hSmallMemAll ⟨0, hd⟩)
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · rw [List.getElem_append_left hlt]
        exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
          Finset.disjoint_left.mp (hBktDisjAct k hlt) hp1
            (List.mem_toFinset.mpr ((hs0.2.2 p).mp (List.mem_toFinset.mp hp2)).1)
      · rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton, newBk]
        exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
          ((hs0.2.2 p).mp (List.mem_toFinset.mp hp2)).2
            (by rw [hSmallTakeAll]; exact List.mem_toFinset.mp hp1),
    fun p ↦ by
      rw [hPart p]
      have hs0 := erasePref_spec hSmallNd cnt (by omega) (lists ⟨0, hd⟩) (hDLL ⟨0, hd⟩).2.1
        (hSmallMemAll ⟨0, hd⟩)
      constructor
      · rintro (hAct | ⟨k, hk, hBk⟩)
        · by_cases hpS : p ∈ small
          · right
            refine ⟨bkts.length, by simp [bkts'], ?_⟩
            rw [List.getElem_append_right le_rfl]
            simpa [newBk] using hpS
          · left; exact (hs0.2.2 p).mpr ⟨hAct, by rwa [hSmallTakeAll]⟩
        · right
          refine ⟨k, by simp [bkts']; omega, ?_⟩
          rw [List.getElem_append_left hk]; exact hBk
      · rintro (hAct' | ⟨k, hk, hBk⟩)
        · left; exact ((hs0.2.2 p).mp hAct').1
        · simp only [bkts', List.length_append, List.length_singleton] at hk
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
          · right; rw [List.getElem_append_left hlt] at hBk; exact ⟨k, hlt, hBk⟩
          · left; rw [List.getElem_append_right le_rfl] at hBk
            simp only [Nat.sub_self, List.getElem_singleton, newBk, List.mem_toFinset] at hBk
            exact hSmallMemAll ⟨0, hd⟩ p hBk,
    fun v hv1 hv2 ↦ by
      by_cases hlt : v < nn
      · rcases hCovV v hv1 hlt with rfl | hIn | ⟨k, hk, hEq⟩
        · exact Or.inr (Or.inl List.mem_cons_self)
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hIn))
        · right; right; refine ⟨k, by simp [bkts']; omega, ?_⟩
          rw [List.getElem_append_left hk]; exact hEq
      · by_cases hveq : v = largeNode
        · exact Or.inl hveq
        · right; right; refine ⟨bkts.length, by simp [bkts'], ?_⟩
          rw [List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_singleton, newBk]
          cases leftIsSmall <;> simp [smallNode, largeNode, ul, ur] at hveq ⊢ <;> omega,
    fun u₁ hu₁ u₂ hu₂ hne a b c e ha hb hc he ↦ by
      have hOldChild : ∀ u ∈ newInt, ∀ w₁ w₂,
          c19.mem (treeNodeBase + 4 * u + 1) = .inl w₁ →
          c19.mem (treeNodeBase + 4 * u + 2) = .inl w₂ →
          st.mem (treeNodeBase + 4 * u + 1) = .inl w₁ ∧
          st.mem (treeNodeBase + 4 * u + 2) = .inl w₂ ∧ w₁ < nn ∧ w₂ < nn := by
        intro u hu w₁ w₂ hw1 hw2
        have huLt : u < nn := by rcases hIntRange u hu with rfl | ⟨_, h2⟩ <;> omega
        have hneu : u ≠ curNode := fun h ↦ hCurNotInt (h ▸ hu)
        have hP := hc19OldTree u huLt hneu
        rw [hP.1 1 (by omega)] at hw1; rw [hP.1 2 (by omega)] at hw2
        rcases hIntFin u hu with ⟨hc1, _⟩ |
          ⟨_, ul', ur', _, _, _, hul', hur', _, hl', hr', _⟩
        · have h2 := hIntCard u hu; omega
        · exact ⟨hw1, hw2, by rw [hl'] at hw1; cases hw1; exact hul',
            by rw [hr'] at hw2; cases hw2; exact hur'⟩
      simp only [newInt', List.mem_cons] at hu₁ hu₂
      rcases hu₁ with rfl | h1In <;> rcases hu₂ with rfl | h2In
      · exact absurd rfl hne
      · rw [hc19TN1] at ha; rw [hc19TN2] at hb
        cases ha; cases hb
        obtain ⟨_, _, hcLt, heLt⟩ := hOldChild u₂ h2In c e hc he
        exact ⟨by omega, by omega, by omega, by omega⟩
      · rw [hc19TN1] at hc; rw [hc19TN2] at he
        cases hc; cases he
        obtain ⟨_, _, haLt, hbLt⟩ := hOldChild u₁ h1In a b ha hb
        exact ⟨by omega, by omega, by omega, by omega⟩
      · obtain ⟨ha', hb', _, _⟩ := hOldChild u₁ h1In a b ha hb
        obtain ⟨hc', he', _, _⟩ := hOldChild u₂ h2In c e hc he
        exact hChildDisj u₁ h1In u₂ h2In hne a b c e ha' hb' hc' he',
    fun u hu a b ha hb ↦ by
      simp only [newInt', List.mem_cons] at hu
      rcases hu with rfl | hIn
      · rw [hc19TN1] at ha; rw [hc19TN2] at hb
        cases ha; cases hb; exact ⟨by omega, by omega⟩
      · have huLt : u < nn := by rcases hIntRange u hIn with rfl | ⟨_, h2⟩ <;> omega
        have hneu : u ≠ curNode := fun h ↦ hCurNotInt (h ▸ hIn)
        have hP := hc19OldTree u huLt hneu
        rw [hP.1 1 (by omega)] at ha; rw [hP.1 2 (by omega)] at hb
        exact hChildGe u hIn a b ha hb,
    fun v hv1 hv2 ↦ by
      by_cases hlt : v < nn
      · obtain ⟨u, huIn, huCh⟩ := hChildCov v hv1 hlt
        have huLt : u < nn := by rcases hIntRange u huIn with rfl | ⟨_, h2⟩ <;> omega
        have hneu : u ≠ curNode := fun h ↦ hCurNotInt (h ▸ huIn)
        have hP := hc19OldTree u huLt hneu
        refine ⟨u, List.mem_cons_of_mem _ huIn, ?_⟩
        rcases huCh with h1 | h2
        · left; rw [hP.1 1 (by omega)]; exact h1
        · right; rw [hP.1 2 (by omega)]; exact h2
      · refine ⟨curNode, List.mem_cons_self, ?_⟩
        by_cases hveq : v = ul
        · left; subst hveq; exact hc19TN1
        · right; have : v = ur := by omega
          subst this; exact hc19TN2⟩

end Papers.arxiv_2502_17600
