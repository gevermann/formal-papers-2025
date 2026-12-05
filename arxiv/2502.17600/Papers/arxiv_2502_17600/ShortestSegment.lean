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

public import Papers.arxiv_2502_17600.PersArenaRAM
public import Papers.arxiv_2502_17600.ShortestSegmentSweep

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Shortest Segment in a Vertical Slab (`arXiv:2502.17600`, Section 4, Lemma `lemshortest`)

This module completes the Real-RAM proof of **Lemma `lemshortest`** (`main.tex:920-933`), combining
the dominance reduction and persistent sweep from `ShortestSegmentSweep` with the 48-word physical
arena query engine from `PersArenaRAM`:

- `SSLayoutAt`: composable static Real-RAM layout predicate for a length-sorted segment list `segs`
  placed at arbitrary base address `ssBase`.
- `exists_ssLayout`: `≤ 680 * segs.length + 8` words static placement preserving memory outside
  `[ssBase, ssBase + ssSize)`.
- `shortestSegmentCode` and `exec_shortestSegmentCode`: read-only Real-RAM query subroutine running
  in `≤ 105 * Nat.log 2 (2 * segs.length + 1) + 165` steps.
- `lemma_shortest_segment`: standalone **Lemma `lemshortest`** (`main.tex:920-933`) in
  `≤ d * n + 682 * k + 10` words (`O_d(n + k)`) and `≤ 210 * Nat.log 2 (n + 2) + 400` Real-RAM
  steps (`O(log n)`) via `Cslib.GenericRAM.Executes`.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Part 1: Composable Real-RAM layout `SSLayoutAt` -/

/-- Composable static Real-RAM layout predicate for shortest-segment queries on a length-sorted
segment list `segs` placed at base address `ssBase`. -/
@[expose] def SSLayoutAt {d : ℕ} (hd : 0 < d) (mem : ℕ → realRAM.Value) (ssBase : ℕ)
    (segs : List (Sym2 (Point d))) : Prop :=
  segs.Pairwise (fun e₁ e₂ ↦ segLen e₁ ≤ segLen e₂) ∧
  ∃ (xsBase snapBase arenaBase : ℕ) (xs : List ℝ) (aFinal : PersArena),
    xs.length ≤ 2 * segs.length ∧
    xs.Pairwise (· < ·) ∧
    mem ssBase = .inl xsBase ∧
    mem (ssBase + 1) = .inl xs.length ∧
    mem (ssBase + 2) = .inl snapBase ∧
    mem (ssBase + 3) = .inl arenaBase ∧
    (∀ i (hi : i < xs.length), mem (xsBase + i) = .inr (xs[i]'hi)) ∧
    ArenaAt mem arenaBase aFinal ∧
    ∀ t (ht : t ≤ xs.length),
      (mem (snapBase + 3 * t) = .inl 0 ∧
        ∀ (a : ℝ), (∀ j (hj : j < t), xs[j]'(lt_of_lt_of_le hj ht) < a) →
          (∀ j (hj : j < xs.length), t ≤ j → a ≤ xs[j]'hj) →
          ∀ e ∈ segs, ∀ b : ℝ, ¬ segInSlab hd e a b) ∨
      (∃ (rootP ver h : ℕ) (aSnap : PersArena) (phys : ℕ → Option ℕ) (tr : BTree),
        mem (snapBase + 3 * t) = .inl 1 ∧
        mem (snapBase + 3 * t + 1) = .inl rootP ∧
        mem (snapBase + 3 * t + 2) = .inl ver ∧
        aSnap.size ≤ aFinal.size ∧
        tr.WF h ⊥ ⊤ ∧
        h ≤ Nat.log 2 (2 * segs.length + 1) ∧
        SnapshotMatches aSnap phys ver tr ∧
        (∀ p < aSnap.size, (aFinal.node p).readPayload ver = (aSnap.node p).readPayload ver) ∧
        phys tr.rootId = some rootP ∧
        rootP < aSnap.size ∧
        ∀ (a b : ℝ), (∀ j (hj : j < t), xs[j]'(lt_of_lt_of_le hj ht) < a) →
          (∀ j (hj : j < xs.length), t ≤ j → a ≤ xs[j]'hj) →
          match searchArena aFinal rootP ver b (h + 1) with
          | none => ∀ e ∈ segs, ¬ segInSlab hd e a b
          | some (_, idx) =>
              ∃ (hidx : idx < segs.length),
                segInSlab hd (segs[idx]'hidx) a b ∧
                ∀ e ∈ segs, segInSlab hd e a b → segLen (segs[idx]'hidx) ≤ segLen e)

/-- **Composable placement theorem**: any length-sorted segment list `segs` admits a static
Real-RAM shortest-segment index placed at arbitrary `ssBase` using at most `680 * segs.length + 8`
words and leaving memory outside `[ssBase, ssBase + ssSize)` completely unchanged. -/
theorem exists_ssLayout {d : ℕ} (hd : 0 < d) (segs : List (Sym2 (Point d)))
    (hSorted : segs.Pairwise fun e₁ e₂ ↦ segLen e₁ ≤ segLen e₂)
    (ssBase : ℕ) (mem₀ : ℕ → realRAM.Value) :
    ∃ (mem : ℕ → realRAM.Value) (ssSize : ℕ),
      ssSize ≤ 680 * segs.length + 8 ∧
      (∀ addr, addr < ssBase ∨ ssBase + ssSize ≤ addr → mem addr = mem₀ addr) ∧
      SSLayoutAt hd mem ssBase segs := by
  classical
  set k := segs.length
  let l : Fin k → ℝ := fun i ↦ segLeft hd (segs[i.val]'i.isLt)
  let r : Fin k → ℝ := fun i ↦ segRight hd (segs[i.val]'i.isLt)
  set xs := sweepXs l r
  set m := xs.length
  set aFinal := (sweepState l r m).arena
  have hm_le : m ≤ 2 * k := sweepXs_length_le l r
  have ha_le : aFinal.size ≤ 14 * k := sweepFinal_arena_size_le l r
  let xsBase := ssBase + 4
  let snapBase := xsBase + m
  let arenaBase := snapBase + 3 * (m + 1)
  let ssSize := 4 + m + 3 * (m + 1) + 48 * aFinal.size
  let mem : ℕ → realRAM.Value := fun addr ↦
    if addr = ssBase then .inl xsBase
    else if addr = ssBase + 1 then .inl m
    else if addr = ssBase + 2 then .inl snapBase
    else if addr = ssBase + 3 then .inl arenaBase
    else if hxs : xsBase ≤ addr ∧ addr < xsBase + m then
      .inr (xs[addr - xsBase]'(by omega))
    else if hsn : snapBase ≤ addr ∧ addr < snapBase + 3 * (m + 1) then
      let t := (addr - snapBase) / 3
      let off := (addr - snapBase) % 3
      let st := sweepState l r t
      if off = 0 then .inl (if st.tree?.isSome then 1 else 0)
      else if off = 1 then .inl (st.rootPhys?.getD 0)
      else .inl st.curVer
    else if har : arenaBase ≤ addr ∧ addr < arenaBase + 48 * aFinal.size then
      let p := (addr - arenaBase) / 48
      let o := (addr - arenaBase) % 48
      encodePhysNode (aFinal.node p) o
    else mem₀ addr
  refine ⟨mem, ssSize, by dsimp only [ssSize]; omega, fun addr hout ↦ ?_, hSorted,
    xsBase, snapBase, arenaBase, xs, aFinal, hm_le, sweepXs_pairwise_lt l r, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · dsimp only [mem]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega)]
  · dsimp only [mem]; rw [ite_eq_left rfl]
  · dsimp only [mem]; rw [ite_eq_right (by omega), ite_eq_left rfl]
  · dsimp only [mem]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · dsimp only [mem]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · intro i hi
    dsimp only [mem]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩]
    simp
  · intro p hp o ho
    dsimp only [mem]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_left ⟨by omega, by omega⟩]
    have hsub : arenaBase + 48 * p + o - arenaBase = o + 48 * p := by omega
    rw [hsub]
    have hdiv : (o + 48 * p) / 48 = p := by omega
    have hmod : (o + 48 * p) % 48 = o := by omega
    rw [hdiv, hmod]
  · intro t ht
    have hst := sweepState_spec l r t ht
    have hagr := sweepState_agree_final l r t ht
    rcases hst with ⟨_, hwf_t, hlm_t⟩
    have hmem_snap : ∀ off < 3,
        mem (snapBase + 3 * t + off) =
          if off = 0 then .inl (if (sweepState l r t).tree?.isSome then 1 else 0)
          else if off = 1 then .inl ((sweepState l r t).rootPhys?.getD 0)
          else .inl (sweepState l r t).curVer := by
      intro off hoff
      dsimp only [mem]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩]
      have hsub : snapBase + 3 * t + off - snapBase = off + 3 * t := by omega
      have hdiv : (off + 3 * t) / 3 = t := by omega
      have hmod : (off + 3 * t) % 3 = off := by omega
      simp only [hsub, hdiv, hmod]
    cases htr : (sweepState l r t).tree? with
    | none =>
      left
      refine ⟨by simpa [htr] using hmem_snap 0 (by omega), fun a hleft hright e he b hseg ↦ ?_⟩
      rcases List.getElem_of_mem he with ⟨idx, hidx, rfl⟩
      rcases domActive_min_index l r ⟨⟨idx, hidx⟩, hseg.1, hseg.2⟩ with ⟨t₀, ht₀, _, _, _⟩
      have ht₀_rep : DomActive l r (repA l r t) t₀ :=
        (domActive_iff_repA l r ht hleft hright t₀).mp ht₀
      have hmem_lv := (hlm_t (r t₀) t₀.val).mpr ⟨t₀, (mem_activeSet l r).mpr ht₀_rep, rfl, rfl⟩
      rcases hmem_lv with ⟨lid, hlid⟩
      simp [htr] at hlid
    | some tr =>
      right
      have hwf_copy := hwf_t
      rcases hwf_copy with ⟨hwf_tr, _, hdom_t, hlive_t, _, _, hsync_t⟩
      rw [htr] at hwf_tr hsync_t
      rcases hwf_tr with ⟨h, htr_wf⟩
      rcases hlive_t tr.rootId (by simpa [htr] using tr.rootId_mem_idList) with
        ⟨rootP, hrootP⟩
      have hrootP_lt : rootP < (sweepState l r t).arena.size := (hdom_t _ _ hrootP).2
      have hroot_eq : (sweepState l r t).rootPhys? = some rootP := by
        simp [PersTreeState.rootPhys?_eq, htr, hrootP]
      have hlv_le_k : tr.leaves.length ≤ k := by
        have hinj_lv : Function.Injective (fun j : Fin tr.leaves.length ↦
            (tr.leaves[j.val]'j.isLt).2.1) := by
          have hpw_lv := List.pairwise_iff_getElem.mp htr_wf.leaves_pairwise_lt
          intro i₁ i₂ heq
          rcases lt_trichotomy i₁.val i₂.val with hlt | heq' | hgt
          · exact absurd heq (ne_of_lt (hpw_lv i₁.val i₂.val i₁.isLt i₂.isLt hlt))
          · exact Fin.ext heq'
          · exact absurd heq (ne_of_gt (hpw_lv i₂.val i₁.val i₂.isLt i₁.isLt hgt))
        have hmap : ∀ j : Fin tr.leaves.length,
            ∃ i : Fin k, r i = (tr.leaves[j.val]'j.isLt).2.1 := fun j ↦ by
          have hmem : tr.leaves[j.val]'j.isLt ∈ liveLeaves (sweepState l r t).tree? := by
            simp [htr]
          rcases (hlm_t _ _).mp ⟨_, hmem⟩ with ⟨i, _, hri, _⟩
          exact ⟨i, hri⟩
        choose f hf using hmap
        have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦
          hinj_lv ((hf j₁).symm.trans ((congrArg r heq).trans (hf j₂)))
        simpa using Fintype.card_le_of_injective f hf_inj
      have hh_le : h ≤ Nat.log 2 (2 * k + 1) := by
        have hpow := htr_wf.pow_two_le_leaves_length
        exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
      refine ⟨rootP, (sweepState l r t).curVer, h, (sweepState l r t).arena,
        (sweepState l r t).physOf, tr,
        by simpa [htr] using hmem_snap 0 (by omega),
        by simpa [hroot_eq] using hmem_snap 1 (by omega),
        by simpa using hmem_snap 2 (by omega),
        hagr.1, htr_wf, hh_le, hsync_t, hagr.2, hrootP, hrootP_lt, fun a b hleft hright ↦ ?_⟩
      have hsr := searchArena_spec b htr_wf hsync_t hagr.2 hrootP
      cases hres : searchArena aFinal rootP (sweepState l r t).curVer b (h + 1) with
      | none =>
        rw [hres] at hsr
        intro e he hseg
        rcases List.getElem_of_mem he with ⟨idx, hidx, rfl⟩
        rcases domActive_min_index l r ⟨⟨idx, hidx⟩, hseg.1, hseg.2⟩ with ⟨t₀, ht₀, hr₀, _, _⟩
        have ht₀_rep : DomActive l r (repA l r t) t₀ :=
          (domActive_iff_repA l r ht hleft hright t₀).mp ht₀
        rcases (hlm_t (r t₀) t₀.val).mpr ⟨t₀, (mem_activeSet l r).mpr ht₀_rep, rfl, rfl⟩ with
          ⟨lid, hlid⟩
        have hlid' : (lid, r t₀, t₀.val) ∈ tr.leaves := by simpa [htr] using hlid
        have hgt := hsr (lid, r t₀, t₀.val) hlid'
        linarith
      | some kv =>
        rcases kv with ⟨key, idx⟩
        rw [hres] at hsr
        rcases hsr with ⟨hkey_le, ⟨lid, hlid⟩, hmax_lv⟩
        have hlid' : (lid, key, idx) ∈ liveLeaves (sweepState l r t).tree? := by
          simp [htr, hlid]
        rcases (hlm_t key idx).mp ⟨lid, hlid'⟩ with ⟨i, hi_set, hri, hi_val⟩
        have hact_a : DomActive l r a i :=
          (domActive_iff_repA l r ht hleft hright i).mpr ((mem_activeSet l r).mp hi_set)
        have hmax_a : ∀ j : Fin k, DomActive l r a j → r j ≤ b → r j ≤ r i := by
          intro j hj hjb
          have hj_rep := (domActive_iff_repA l r ht hleft hright j).mp hj
          rcases (hlm_t (r j) j.val).mpr ⟨j, (mem_activeSet l r).mpr hj_rep, rfl, rfl⟩ with
            ⟨lidj, hlidj⟩
          have hlidj' : (lidj, r j, j.val) ∈ tr.leaves := by simpa [htr] using hlidj
          exact hri.symm ▸ hmax_lv (lidj, r j, j.val) hlidj' hjb
        rcases domActive_opt_of_pred l r hact_a (hri.symm ▸ hkey_le) hmax_a with
          ⟨hli_a, hri_b, hmin_idx⟩
        have hidx_lt : idx < segs.length := hi_val ▸ i.isLt
        refine ⟨hidx_lt, ?_, fun e he hseg ↦ ?_⟩
        · dsimp only [l, r] at hli_a hri_b
          exact ⟨by simpa [hi_val] using hli_a, by simpa [hi_val] using hri_b⟩
        · rcases List.getElem_of_mem he with ⟨u, hu, rfl⟩
          have hle_u : idx ≤ u := hi_val ▸ hmin_idx ⟨u, hu⟩ hseg.1 hseg.2
          rcases eq_or_lt_of_le hle_u with rfl | hlt_u
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hSorted) idx u hidx_lt hu hlt_u

/-! ### Part 2: Read-only Real-RAM query program `shortestSegmentCode` -/

private theorem vec15_inj_of_nodup {α : Type*}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : α}
    (h : [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14].Nodup) :
    Function.Injective
      (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14] : Fin 15 → α) := by
  intro i j hij
  have hinj := List.nodup_iff_injective_getElem.mp h
  have hget : ∀ k : Fin 15,
      ([a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14])[k.val]'(by simp) =
      (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14] : Fin 15 → α) k := by
    intro k; fin_cases k <;> rfl
  have h1 := hinj (a₁ := ⟨i.val, by simp⟩) (a₂ := ⟨j.val, by simp⟩)
    (by dsimp only; rw [hget i, hget j]; exact hij)
  exact Fin.ext (congrArg Fin.val h1)

/-- Read-only Real-RAM program answering shortest-segment-in-slab queries from an `SSLayoutAt`
structure at `rSSBase`.
Inputs: `rSSBase = inl ssBase`, `rA = inr a`, `rB = inr b`.
Outputs: `rFound = inl (0 | 1)`, `rAns = inl segIdx`.
Mutates only `[rFound, rAns, rXsBase, rLen, rVer, rP, rPay, rNode, rMc, rTmp, rC, rIdx]`. -/
def shortestSegmentCode {r : ℕ}
    (rSSBase rA rB rFound rAns rXsBase rLen rVer rP rPay rNode rMc rTmp rC rIdx : Fin r) :
    RCode r :=
  .seq (rLoad rXsBase rSSBase)
  (.seq (rConstNat rC 1)
  (.seq (rNatAdd rTmp rSSBase rC)
  (.seq (rLoad rLen rTmp)
  (.seq (binSearchCode false rXsBase rLen rA rIdx rTmp rC rPay rNode)
  (.seq (rConstNat rC 2)
  (.seq (rNatAdd rTmp rSSBase rC)
  (.seq (rLoad rPay rTmp)
  (.seq (rConstNat rC 3)
  (.seq (rNatMul rTmp rC rIdx)
  (.seq (rNatAdd rPay rPay rTmp)
  (.seq (rLoad rMc rPay)
  (.seq (rConstNat rC 1)
  (.branch (tNatEq rMc rC)
    (.seq (rNatAdd rTmp rPay rC)
    (.seq (rLoad rP rTmp)
    (.seq (rConstNat rC 2)
    (.seq (rNatAdd rTmp rPay rC)
    (.seq (rLoad rVer rTmp)
    (.seq (rConstNat rC 3)
    (.seq (rNatAdd rTmp rSSBase rC)
    (.seq (rLoad rXsBase rTmp)
          (persBTreeSearchCode rXsBase rVer rB rP rFound rAns rPay rNode rMc rTmp rC rIdx)))))))))
    (.seq (rConstNat rFound 0)
          (rConstNat rAns 0)))))))))))))))

/-- Exact specification and `O(log (k + 2))` read-only step bound for `shortestSegmentCode`. -/
theorem exec_shortestSegmentCode {r d : ℕ} (hd : 0 < d)
    {rSSBase rA rB rFound rAns rXsBase rLen rVer rP rPay rNode rMc rTmp rC rIdx : Fin r}
    (hDistinct :
      ([rSSBase, rA, rB, rFound, rAns, rXsBase, rLen, rVer, rP, rPay, rNode, rMc, rTmp,
        rC, rIdx] : List (Fin r)).Nodup)
    {x : RData r} {ssBase : ℕ} {a b : ℝ} {segs : List (Sym2 (Point d))}
    (hSS : x.regs rSSBase = .inl ssBase)
    (hA : x.regs rA = .inr a)
    (hB : x.regs rB = .inr b)
    (hLayout : SSLayoutAt hd x.mem ssBase segs) :
    ∃ y : RData r,
      RExecWithin r
        (shortestSegmentCode rSSBase rA rB rFound rAns rXsBase rLen rVer rP rPay rNode rMc
          rTmp rC rIdx)
        x y (105 * Nat.log 2 (2 * segs.length + 1) + 165) ∧
      y.mem = x.mem ∧
      (∀ reg : Fin r,
        reg ∉ ([rFound, rAns, rXsBase, rLen, rVer, rP, rPay, rNode, rMc, rTmp, rC, rIdx] :
          List (Fin r)) →
        y.regs reg = x.regs reg) ∧
      ((y.regs rFound = .inl 0 ∧ ∀ e ∈ segs, ¬ segInSlab hd e a b) ∨
       (y.regs rFound = .inl 1 ∧ ∃ (idx : ℕ) (hidx : idx < segs.length),
         y.regs rAns = .inl idx ∧
         segInSlab hd (segs[idx]'hidx) a b ∧
         ∀ e ∈ segs, segInSlab hd e a b → segLen (segs[idx]'hidx) ≤ segLen e)) := by
  classical
  have hf := vec15_inj_of_nodup hDistinct
  have hBinSub : ([rXsBase, rLen, rA, rIdx, rTmp, rC, rPay, rNode] : List (Fin r)).Nodup :=
    List.Nodup.map hf (l := ([5, 6, 1, 14, 12, 13, 9, 10] : List (Fin 15))) (by decide)
  have hPersSub :
      ([rXsBase, rVer, rB, rP, rFound, rAns, rPay, rNode, rMc, rTmp, rC, rIdx] :
        List (Fin r)).Nodup :=
    List.Nodup.map hf (l := ([5, 7, 2, 8, 3, 4, 9, 10, 11, 12, 13, 14] : List (Fin 15)))
      (by decide)
  let S : List (Fin r) :=
    [rFound, rAns, rXsBase, rLen, rVer, rP, rPay, rNode, rMc, rTmp, rC, rIdx]
  have hNotS : ∀ (i : Fin 15), i.val < 3 →
      (![rSSBase, rA, rB, rFound, rAns, rXsBase, rLen, rVer, rP, rPay, rNode, rMc, rTmp,
        rC, rIdx] : Fin 15 → Fin r) i ∉ S := fun i hi hm ↦ by
    have hS_eq : S = ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] : List (Fin 15)).map
        (![rSSBase, rA, rB, rFound, rAns, rXsBase, rLen, rVer, rP, rPay, rNode, rMc, rTmp,
          rC, rIdx] : Fin 15 → Fin r) := rfl
    rw [hS_eq, List.mem_map] at hm
    rcases hm with ⟨j, hj, hEq⟩
    have hij := hf hEq
    subst hij
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      omega
  have hSSNotS : rSSBase ∉ S := hNotS 0 (by omega)
  have hANotS : rA ∉ S := hNotS 1 (by omega)
  have hBNotS : rB ∉ S := hNotS 2 (by omega)
  have hnot_bin : ∀ {reg : Fin r}, reg ∉ S →
      reg ∉ ([rIdx, rTmp, rC, rPay, rNode] : List (Fin r)) := fun hnot hm ↦ hnot (by
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp)
  have hnot_pers : ∀ {reg : Fin r}, reg ∉ S →
      reg ∉ ([rP, rFound, rAns, rPay, rNode, rMc, rTmp, rC, rIdx] : List (Fin r)) :=
    fun hnot hm ↦ hnot (by
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hXsLen : rXsBase ≠ rLen := hf.ne (by decide : (5 : Fin 15) ≠ 6)
  have hXsTmp : rXsBase ≠ rTmp := hf.ne (by decide : (5 : Fin 15) ≠ 12)
  have hXsC : rXsBase ≠ rC := hf.ne (by decide : (5 : Fin 15) ≠ 13)
  have hIdxPay : rIdx ≠ rPay := hf.ne (by decide : (14 : Fin 15) ≠ 9)
  have hIdxTmp : rIdx ≠ rTmp := hf.ne (by decide : (14 : Fin 15) ≠ 12)
  have hIdxC : rIdx ≠ rC := hf.ne (by decide : (14 : Fin 15) ≠ 13)
  have hPayMc : rPay ≠ rMc := hf.ne (by decide : (9 : Fin 15) ≠ 11)
  have hPayTmp : rPay ≠ rTmp := hf.ne (by decide : (9 : Fin 15) ≠ 12)
  have hPayC : rPay ≠ rC := hf.ne (by decide : (9 : Fin 15) ≠ 13)
  have hPayP : rPay ≠ rP := hf.ne (by decide : (9 : Fin 15) ≠ 8)
  have hMcC : rMc ≠ rC := hf.ne (by decide : (11 : Fin 15) ≠ 13)
  have hPVer : rP ≠ rVer := hf.ne (by decide : (8 : Fin 15) ≠ 7)
  have hPTmp : rP ≠ rTmp := hf.ne (by decide : (8 : Fin 15) ≠ 12)
  have hPC : rP ≠ rC := hf.ne (by decide : (8 : Fin 15) ≠ 13)
  have hPXs : rP ≠ rXsBase := hf.ne (by decide : (8 : Fin 15) ≠ 5)
  have hVerTmp : rVer ≠ rTmp := hf.ne (by decide : (7 : Fin 15) ≠ 12)
  have hVerC : rVer ≠ rC := hf.ne (by decide : (7 : Fin 15) ≠ 13)
  have hVerXs : rVer ≠ rXsBase := hf.ne (by decide : (7 : Fin 15) ≠ 5)
  have hFndAns : rFound ≠ rAns := hf.ne (by decide : (3 : Fin 15) ≠ 4)
  rcases hLayout with ⟨_, xsBase, snapBase, arenaBase, xs, aFinal, hm_le, hxs_pw,
    hMem0, hMem1, hMem2, hMem3, hMemXs, hArena, hSnaps⟩
  -- Step 1: Load `xsBase` and `xs.length`.
  let s1 := x.set rXsBase (.inl xsBase)
  let s2 := s1.set rC (.inl 1)
  let s3 := s2.set rTmp (.inl (ssBase + 1))
  let s4 := s3.set rLen (.inl xs.length)
  have e1 : RExecWithin r (rLoad rXsBase rSSBase) x s1 1 := by
    simpa [s1, hMem0] using exec_rLoad (d := rXsBase) (a := rSSBase) hSS
  have e2 : RExecWithin r (rConstNat rC 1) s1 s2 1 := exec_rConstNat rC 1 s1
  have hs2SS : s2.regs rSSBase = .inl ssBase := by
    dsimp [s2, s1]
    rw [rdata_set_regs_of_not_mem (by simp [S]) hSSNotS,
      rdata_set_regs_of_not_mem (by simp [S]) hSSNotS, hSS]
  have e3 : RExecWithin r (rNatAdd rTmp rSSBase rC) s2 s3 1 :=
    exec_rNatAdd hs2SS (rdata_set_regs_self _ _ _)
  have e4 : RExecWithin r (rLoad rLen rTmp) s3 s4 1 := by
    have hm : s3.mem (ssBase + 1) = .inl xs.length := hMem1
    simpa [s4, hm] using exec_rLoad (d := rLen) (a := rTmp) (x := s3) (rdata_set_regs_self _ _ _)
  have hs4Xs : s4.regs rXsBase = .inl xsBase := by
    dsimp [s4, s3, s2, s1]
    rw [rdata_set_regs_of_ne _ hXsLen, rdata_set_regs_of_ne _ hXsTmp,
      rdata_set_regs_of_ne _ hXsC, rdata_set_regs_self]
  have hs4A : s4.regs rA = .inr a := by
    dsimp [s4, s3, s2, s1]
    repeat rw [rdata_set_regs_of_not_mem (by simp [S]) hANotS]
    exact hA
  -- Step 2: Binary search `a` in `xs`.
  let arr : ℕ → ℝ := fun i ↦ if hi : i < xs.length then xs[i]'hi else 0
  have hArrMem : ∀ i < xs.length, s4.mem (xsBase + i) = .inr (arr i) := fun i hi ↦ by
    dsimp only [arr]; rw [dite_eq_left hi]; exact hMemXs i hi
  have hArrMono : ∀ i j, i < j → j < xs.length → arr i ≤ arr j := fun i j hij hj ↦ by
    dsimp only [arr]
    rw [dite_eq_left (lt_trans hij hj), dite_eq_left hj]
    exact le_of_lt ((List.pairwise_iff_getElem.mp hxs_pw) i j (lt_trans hij hj) hj hij)
  obtain ⟨s5, t, e5, hs5_mem, hs5_fr, hs5_idx, ht_le, hleft_arr, hright_arr⟩ :=
    exec_binSearchCode false hBinSub hs4Xs (rdata_set_regs_self _ _ _) hs4A hArrMem hArrMono
  have hleft : ∀ j (hj : j < t), xs[j]'(lt_of_lt_of_le hj ht_le) < a := fun j hj ↦ by
    have h := hleft_arr j hj
    dsimp only [Bool.false_eq_true, ↓reduceIte, arr] at h
    rwa [dite_eq_left (lt_of_lt_of_le hj ht_le)] at h
  have hright : ∀ j (hj : j < xs.length), t ≤ j → a ≤ xs[j]'hj := fun j hj htj ↦ by
    have h := hright_arr j htj hj
    dsimp only [Bool.false_eq_true, ↓reduceIte, arr] at h
    rwa [dite_eq_left hj] at h
  have hs5_mem' : s5.mem = x.mem := hs5_mem
  have hs5SS : s5.regs rSSBase = .inl ssBase := by
    rw [hs5_fr rSSBase (hnot_bin hSSNotS)]
    dsimp [s4, s3, s2, s1]
    repeat rw [rdata_set_regs_of_not_mem (by simp [S]) hSSNotS]
    exact hSS
  have hs5B : s5.regs rB = .inr b := by
    rw [hs5_fr rB (hnot_bin hBNotS)]
    dsimp [s4, s3, s2, s1]
    repeat rw [rdata_set_regs_of_not_mem (by simp [S]) hBNotS]
    exact hB
  -- Step 3: Load snapshot header at `snapBase + 3 * t`.
  let s6 := s5.set rC (.inl 2)
  let s7 := s6.set rTmp (.inl (ssBase + 2))
  let s8 := s7.set rPay (.inl snapBase)
  let s9 := s8.set rC (.inl 3)
  let s10 := s9.set rTmp (.inl (3 * t))
  let s11 := s10.set rPay (.inl (snapBase + 3 * t))
  have e6 := exec_rConstNat rC 2 s5
  have hs6SS : s6.regs rSSBase = .inl ssBase := by
    dsimp [s6]; rw [rdata_set_regs_of_not_mem (by simp [S]) hSSNotS, hs5SS]
  have e7 : RExecWithin r (rNatAdd rTmp rSSBase rC) s6 s7 1 :=
    exec_rNatAdd hs6SS (rdata_set_regs_self _ _ _)
  have e8 : RExecWithin r (rLoad rPay rTmp) s7 s8 1 := by
    have hm : s7.mem (ssBase + 2) = .inl snapBase := by
      rw [show s7.mem = x.mem from hs5_mem']; exact hMem2
    simpa [s8, hm] using exec_rLoad (d := rPay) (a := rTmp) (x := s7) (rdata_set_regs_self _ _ _)
  have e9 := exec_rConstNat rC 3 s8
  have hs9Idx : s9.regs rIdx = .inl t := by
    dsimp [s9, s8, s7, s6]
    rw [rdata_set_regs_of_ne _ hIdxC, rdata_set_regs_of_ne _ hIdxPay,
      rdata_set_regs_of_ne _ hIdxTmp, rdata_set_regs_of_ne _ hIdxC, hs5_idx]
  have e10 : RExecWithin r (rNatMul rTmp rC rIdx) s9 s10 1 :=
    exec_rNatMul (rdata_set_regs_self _ _ _) hs9Idx
  have hs10Pay : s10.regs rPay = .inl snapBase := by
    dsimp [s10, s9]
    rw [rdata_set_regs_of_ne _ hPayTmp, rdata_set_regs_of_ne _ hPayC, rdata_set_regs_self]
  have e11 : RExecWithin r (rNatAdd rPay rPay rTmp) s10 s11 1 :=
    exec_rNatAdd hs10Pay (rdata_set_regs_self _ _ _)
  have hlog_m : Nat.log 2 (xs.length + 1) ≤ Nat.log 2 (2 * segs.length + 1) :=
    Nat.log_mono_right (by omega)
  -- Branch on snapshot `t`.
  rcases hSnaps t ht_le with ⟨hNoRoot, hEmpty⟩ |
      ⟨rootP, ver, h, aSnap, phys, tr, hHasRoot, hMemRP, hMemVer, haSz, htr_wf, hh_le,
       htr_sync, htr_agree, htr_root, htr_root_lt, htr_spec⟩
  · -- Empty snapshot: `hasRoot = 0`.
    let s12 := s11.set rMc (.inl 0)
    let s13 := s12.set rC (.inl 1)
    have e12 : RExecWithin r (rLoad rMc rPay) s11 s12 1 := by
      have hm : s11.mem (snapBase + 3 * t) = .inl 0 := by
        rw [show s11.mem = x.mem from hs5_mem']; exact hNoRoot
      simpa [s12, hm] using
        exec_rLoad (d := rMc) (a := rPay) (x := s11) (rdata_set_regs_self _ _ _)
    have e13 := exec_rConstNat rC 1 s12
    have hs13Mc : s13.regs rMc = .inl 0 := by
      dsimp [s13]; rw [rdata_set_regs_of_ne _ hMcC, rdata_set_regs_self]
    have hNotEq : ¬ (realRAMIS r).Holds (tNatEq rMc rC) s13 := by
      rw [holds_tNatEq hs13Mc (rdata_set_regs_self _ _ _)]; omega
    let s14 := s13.set rFound (.inl 0)
    let s15 := s14.set rAns (.inl 0)
    have e14 := exec_rConstNat rFound 0 s13
    have e15 := exec_rConstNat rAns 0 s14
    refine ⟨s15, ?_, hs5_mem', fun reg hreg ↦ ?_,
      Or.inl ⟨?_, fun e he ↦ hEmpty a hleft hright e he b⟩⟩
    · dsimp only [shortestSegmentCode]
      exact (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq
        (e9.seq (e10.seq (e11.seq (e12.seq (e13.seq
          (Cslib.Program.ExecWithin.branch_neg hNotEq (e14.seq e15))))))))))))))).mono (by omega)
    · dsimp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6]
      repeat rw [rdata_set_regs_of_not_mem (by simp) hreg]
      rw [hs5_fr reg (hnot_bin hreg)]
      dsimp [s4, s3, s2, s1]
      repeat rw [rdata_set_regs_of_not_mem (by simp) hreg]
    · dsimp [s15, s14]; rw [rdata_set_regs_of_ne _ hFndAns, rdata_set_regs_self]
  · -- Non-empty snapshot: `hasRoot = 1`.
    let s12 := s11.set rMc (.inl 1)
    let s13 := s12.set rC (.inl 1)
    have e12 : RExecWithin r (rLoad rMc rPay) s11 s12 1 := by
      have hm : s11.mem (snapBase + 3 * t) = .inl 1 := by
        rw [show s11.mem = x.mem from hs5_mem']; exact hHasRoot
      simpa [s12, hm] using
        exec_rLoad (d := rMc) (a := rPay) (x := s11) (rdata_set_regs_self _ _ _)
    have e13 := exec_rConstNat rC 1 s12
    have hs13Mc : s13.regs rMc = .inl 1 := by
      dsimp [s13]; rw [rdata_set_regs_of_ne _ hMcC, rdata_set_regs_self]
    have hEq1 : (realRAMIS r).Holds (tNatEq rMc rC) s13 :=
      (holds_tNatEq hs13Mc (rdata_set_regs_self _ _ _)).mpr rfl
    have hs13Pay : s13.regs rPay = .inl (snapBase + 3 * t) := by
      dsimp [s13, s12]
      rw [rdata_set_regs_of_ne _ hPayC, rdata_set_regs_of_ne _ hPayMc, rdata_set_regs_self]
    let p1 := s13.set rTmp (.inl (snapBase + 3 * t + 1))
    let p2 := p1.set rP (.inl rootP)
    let p3 := p2.set rC (.inl 2)
    let p4 := p3.set rTmp (.inl (snapBase + 3 * t + 2))
    let p5 := p4.set rVer (.inl ver)
    let p6 := p5.set rC (.inl 3)
    let p7 := p6.set rTmp (.inl (ssBase + 3))
    let p8 := p7.set rXsBase (.inl arenaBase)
    have ep1 : RExecWithin r (rNatAdd rTmp rPay rC) s13 p1 1 :=
      exec_rNatAdd hs13Pay (rdata_set_regs_self _ _ _)
    have ep2 : RExecWithin r (rLoad rP rTmp) p1 p2 1 := by
      have hm : p1.mem (snapBase + 3 * t + 1) = .inl rootP := by
        rw [show p1.mem = x.mem from hs5_mem']; exact hMemRP
      simpa [p2, hm] using exec_rLoad (d := rP) (a := rTmp) (x := p1) (rdata_set_regs_self _ _ _)
    have ep3 := exec_rConstNat rC 2 p2
    have hp3Pay : p3.regs rPay = .inl (snapBase + 3 * t) := by
      dsimp [p3, p2, p1]
      rw [rdata_set_regs_of_ne _ hPayC, rdata_set_regs_of_ne _ hPayP,
        rdata_set_regs_of_ne _ hPayTmp, hs13Pay]
    have ep4 : RExecWithin r (rNatAdd rTmp rPay rC) p3 p4 1 :=
      exec_rNatAdd hp3Pay (rdata_set_regs_self _ _ _)
    have ep5 : RExecWithin r (rLoad rVer rTmp) p4 p5 1 := by
      have hm : p4.mem (snapBase + 3 * t + 2) = .inl ver := by
        rw [show p4.mem = x.mem from hs5_mem']; exact hMemVer
      simpa [p5, hm] using
        exec_rLoad (d := rVer) (a := rTmp) (x := p4) (rdata_set_regs_self _ _ _)
    have ep6 := exec_rConstNat rC 3 p5
    have hp6SS : p6.regs rSSBase = .inl ssBase := by
      dsimp [p6, p5, p4, p3, p2, p1, s13, s12, s11, s10, s9, s8, s7, s6]
      repeat rw [rdata_set_regs_of_not_mem (by simp [S]) hSSNotS]
      exact hs5SS
    have ep7 : RExecWithin r (rNatAdd rTmp rSSBase rC) p6 p7 1 :=
      exec_rNatAdd hp6SS (rdata_set_regs_self _ _ _)
    have ep8 : RExecWithin r (rLoad rXsBase rTmp) p7 p8 1 := by
      have hm : p7.mem (ssBase + 3) = .inl arenaBase := by
        rw [show p7.mem = x.mem from hs5_mem']; exact hMem3
      simpa [p8, hm] using
        exec_rLoad (d := rXsBase) (a := rTmp) (x := p7) (rdata_set_regs_self _ _ _)
    have hp8Ver : p8.regs rVer = .inl ver := by
      dsimp [p8, p7, p6]
      rw [rdata_set_regs_of_ne _ hVerXs, rdata_set_regs_of_ne _ hVerTmp,
        rdata_set_regs_of_ne _ hVerC, rdata_set_regs_self]
    have hp8B : p8.regs rB = .inr b := by
      dsimp [p8, p7, p6, p5, p4, p3, p2, p1, s13, s12, s11, s10, s9, s8, s7, s6]
      repeat rw [rdata_set_regs_of_not_mem (by simp [S]) hBNotS]
      exact hs5B
    have hp8P : p8.regs rP = .inl rootP := by
      dsimp [p8, p7, p6, p5, p4, p3]
      rw [rdata_set_regs_of_ne _ hPXs, rdata_set_regs_of_ne _ hPTmp,
        rdata_set_regs_of_ne _ hPC, rdata_set_regs_of_ne _ hPVer,
        rdata_set_regs_of_ne _ hPTmp, rdata_set_regs_of_ne _ hPC, rdata_set_regs_self]
    obtain ⟨y, ey, hy_mem, hy_fr, hy_res⟩ :=
      exec_persBTreeSearchCode hPersSub (rdata_set_regs_self _ _ _) hp8Ver hp8B hp8P
        (by rw [show p8.mem = x.mem from hs5_mem']; exact hArena)
        haSz htr_wf htr_sync htr_agree htr_root htr_root_lt
    refine ⟨y, ?_, by rw [hy_mem]; exact hs5_mem', fun reg hreg ↦ ?_, ?_⟩
    · dsimp only [shortestSegmentCode]
      exact (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq
        (e9.seq (e10.seq (e11.seq (e12.seq (e13.seq
          (Cslib.Program.ExecWithin.branch_pos hEq1
            (ep1.seq (ep2.seq (ep3.seq (ep4.seq (ep5.seq
              (ep6.seq (ep7.seq (ep8.seq ey)))))))))))))))))))))).mono (by omega)
    · rw [hy_fr reg (hnot_pers hreg)]
      dsimp [p8, p7, p6, p5, p4, p3, p2, p1, s13, s12, s11, s10, s9, s8, s7, s6]
      repeat rw [rdata_set_regs_of_not_mem (by simp) hreg]
      rw [hs5_fr reg (hnot_bin hreg)]
      dsimp [s4, s3, s2, s1]
      repeat rw [rdata_set_regs_of_not_mem (by simp) hreg]
    · have hspec := htr_spec a b hleft hright
      cases hsr : searchArena aFinal rootP ver b (h + 1) with
      | none =>
        rw [hsr] at hy_res hspec
        exact Or.inl ⟨hy_res, hspec⟩
      | some kv =>
        rcases kv with ⟨_, idx⟩
        rw [hsr] at hy_res hspec
        rcases hspec with ⟨hidx, hseg_in, hmin⟩
        exact Or.inr ⟨hy_res.1, idx, hidx, hy_res.2, hseg_in, hmin⟩

/-! ### Part 3: Standalone Lemma `lemshortest` (`main.tex:920-933`) -/

/-- **Lemma `lemshortest`** (`main.tex:920-933`):
Let `S ⊆ ℝ^d` (`d ≥ 1`) be a set of `n` points and `L` be a set of `k` line segments whose
endpoints belong to `S`. There exists a Real-RAM data structure of static size
`≤ d * n + 682 * k + 10` words (`O_d(n + k)`) and a fixed 15-register Real-RAM program `prog` such
that for any `a < b`, `prog` halts in `≤ 210 * Nat.log 2 (n + 2) + 400` steps (`O(log n)`) and
reports `0` if no segment of `L` lies inside `⟦H_a, H_b⟧`, or `idx + 1` where `segs[idx]` is a
shortest segment in `L` completely inside `⟦H_a, H_b⟧`. -/
theorem lemma_shortest_segment {d : ℕ} (hd : 0 < d) (S : Finset (Point d))
    (L : Finset (Sym2 (Point d))) (hEnd : ∀ e ∈ L, segEndpointsIn e S) :
    ∃ (prog : Cslib.GenericRAM.Program realRAM 15)
      (mem : ℕ → realRAM.Value)
      (segs : List (Sym2 (Point d))),
      segs.length = L.card ∧
      (∀ e, e ∈ segs ↔ e ∈ L) ∧
      MemSupported mem (d * S.card + 682 * L.card + 10) ∧
      ∀ (a b : ℝ), a < b →
        let regs : Fin 15 → realRAM.Value := fun i ↦
          if i = 1 then .inr a else if i = 2 then .inr b else rZero
        ∃ (out : realRAM.Value) (steps : ℕ),
          steps ≤ 210 * Nat.log 2 (S.card + 2) + 400 ∧
          Cslib.GenericRAM.Executes () prog ⟨0, ⟨regs, mem⟩⟩ out steps ∧
          ((out = .inl 0 ∧ ∀ e ∈ L, ¬ segInSlab hd e a b) ∨
           (∃ (idx : ℕ) (hidx : idx < segs.length),
             out = .inl (idx + 1) ∧
             segs[idx]'hidx ∈ L ∧
             segInSlab hd (segs[idx]'hidx) a b ∧
             ∀ e ∈ L, segInSlab hd e a b → segLen (segs[idx]'hidx) ≤ segLen e)) := by
  classical
  let leSeg : Sym2 (Point d) → Sym2 (Point d) → Bool := fun e₁ e₂ ↦ decide (segLen e₁ ≤ segLen e₂)
  let segs := L.toList.mergeSort leSeg
  have hperm : segs.Perm L.toList := List.mergeSort_perm L.toList leSeg
  have hlen : segs.length = L.card := by rw [hperm.length_eq, Finset.length_toList]
  have hmem_segs : ∀ e, e ∈ segs ↔ e ∈ L := fun e ↦ by
    rw [hperm.mem_iff, Finset.mem_toList]
  have hSorted : segs.Pairwise fun e₁ e₂ ↦ segLen e₁ ≤ segLen e₂ := by
    have hpw : segs.Pairwise (fun e₁ e₂ ↦ leSeg e₁ e₂ = true) :=
      List.pairwise_mergeSort (le := leSeg)
        (fun _ _ _ h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
        (fun a b ↦ by
          rcases le_total (segLen a) (segLen b) with h | h
          · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
          · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h)))
        L.toList
    exact hpw.imp fun h ↦ of_decide_eq_true h
  have hk_le_sq : L.card ≤ S.card * S.card := by
    have hsub : L ⊆ (S ×ˢ S).image (fun pq : Point d × Point d ↦ s(pq.1, pq.2)) := by
      intro e he
      induction e using Sym2.ind with
      | _ p q =>
        have hp : p ∈ S := hEnd s(p, q) he p (Sym2.mem_mk_left p q)
        have hq : q ∈ S := hEnd s(p, q) he q (Sym2.mem_mk_right p q)
        exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩
    calc L.card ≤ ((S ×ˢ S).image fun pq : Point d × Point d ↦ s(pq.1, pq.2)).card :=
          Finset.card_le_card hsub
      _ ≤ (S ×ˢ S).card := Finset.card_image_le
      _ = S.card * S.card := Finset.card_product S S
  let pts := S.toList
  let ssBase := d * S.card + 2 * L.card
  let mem₀ : ℕ → realRAM.Value := fun addr ↦
    if hpt : addr < d * S.card then
      let pi := addr / d
      let ci := addr % d
      if hpi : pi < pts.length then .inr ((pts[pi]'hpi) ⟨ci, Nat.mod_lt addr hd⟩) else rZero
    else rZero
  obtain ⟨mem, ssSize, hss_le, hmem_out, hLayout⟩ :=
    exists_ssLayout hd segs hSorted ssBase mem₀
  have hSupp : MemSupported mem (d * S.card + 682 * L.card + 10) := by
    intro addr haddr
    have hout : addr < ssBase ∨ ssBase + ssSize ≤ addr := Or.inr (by omega)
    rw [hmem_out addr hout]
    dsimp only [mem₀]
    rw [dite_eq_right (by omega)]
  let r0 : Fin 15 := 0
  let r1 : Fin 15 := 1
  let r2 : Fin 15 := 2
  let r3 : Fin 15 := 3
  let r4 : Fin 15 := 4
  let r13 : Fin 15 := 13
  let code : RCode 15 :=
    .seq (rConstNat r0 ssBase)
    (.seq (shortestSegmentCode r0 r1 r2 r3 r4 5 6 7 8 9 10 11 12 r13 14)
    (.seq (rConstNat r13 1)
    (.branch (tNatEq r3 r13)
      (rNatAdd r4 r4 r13)
      (rConstNat r4 0))))
  refine ⟨compileRCode code r4, mem, segs, hlen, hmem_segs, hSupp, fun a b _ ↦ ?_⟩
  let regs : Fin 15 → realRAM.Value := fun i ↦
    if i = 1 then .inr a else if i = 2 then .inr b else rZero
  let x0 : RData 15 := ⟨regs, mem⟩
  let x1 := x0.set r0 (.inl ssBase)
  have e0 : RExecWithin 15 (rConstNat r0 ssBase) x0 x1 1 := exec_rConstNat r0 ssBase x0
  have hDist15 :
      ([r0, r1, r2, r3, r4, 5, 6, 7, 8, 9, 10, 11, 12, r13, 14] : List (Fin 15)).Nodup := by
    decide
  obtain ⟨x2, e2, hx2_mem, _, hx2_res⟩ :=
    exec_shortestSegmentCode hd hDist15 (x := x1) (a := a) (b := b)
      (rdata_set_regs_self _ _ _) (by simp [x1, x0, regs, r0, r1])
      (by simp [x1, x0, regs, r0, r2]) hLayout
  let x3 := x2.set r13 (.inl 1)
  have e3 : RExecWithin 15 (rConstNat r13 1) x2 x3 1 := exec_rConstNat r13 1 x2
  have hlog_bound : Nat.log 2 (2 * segs.length + 1) ≤ 2 * Nat.log 2 (S.card + 2) + 2 := by
    have hlt_n : S.card + 2 < 2 ^ (Nat.log 2 (S.card + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (S.card + 2)
    have hpow_lt : 2 * segs.length + 1 < 2 ^ (2 * Nat.log 2 (S.card + 2) + 3) := by
      have hsq : (S.card + 2) * (S.card + 2) <
          2 ^ (Nat.log 2 (S.card + 2) + 1) * 2 ^ (Nat.log 2 (S.card + 2) + 1) :=
        Nat.mul_lt_mul'' hlt_n hlt_n
      have hpow_eq : 2 ^ (2 * Nat.log 2 (S.card + 2) + 3) =
          2 * (2 ^ (Nat.log 2 (S.card + 2) + 1) * 2 ^ (Nat.log 2 (S.card + 2) + 1)) := by
        rw [← pow_add, ← pow_succ']
        congr 1; omega
      rw [hpow_eq, hlen]
      nlinarith
    have := Nat.log_lt_of_lt_pow (by omega) hpow_lt
    omega
  rcases hx2_res with ⟨hFnd0, hNone⟩ | ⟨hFnd1, idx, hidx, hAnsIdx, hInSlab, hMinLen⟩
  · have hx3Fnd : x3.regs r3 = .inl 0 := by
      dsimp [x3]; rw [rdata_set_regs_of_ne _ (by decide), hFnd0]
    have hNotEq : ¬ (realRAMIS 15).Holds (tNatEq r3 r13) x3 := by
      rw [holds_tNatEq hx3Fnd (rdata_set_regs_self _ _ _)]; omega
    let x4 := x3.set r4 (.inl 0)
    have e4 : RExecWithin 15 (rConstNat r4 0) x3 x4 1 := exec_rConstNat r4 0 x3
    have hex : RExecWithin 15 code x0 x4 (210 * Nat.log 2 (S.card + 2) + 390) :=
      (e0.seq (e2.seq (e3.seq (Cslib.Program.ExecWithin.branch_neg hNotEq e4)))).mono (by omega)
    rcases hex.toGenericRAM r4 with ⟨steps, hsteps, hrun⟩
    refine ⟨.inl 0, steps, by omega, by simpa [x4] using hrun,
      Or.inl ⟨rfl, fun e he ↦ hNone e ((hmem_segs e).mpr he)⟩⟩
  · have hx3Fnd : x3.regs r3 = .inl 1 := by
      dsimp [x3]; rw [rdata_set_regs_of_ne _ (by decide), hFnd1]
    have hEq1 : (realRAMIS 15).Holds (tNatEq r3 r13) x3 :=
      (holds_tNatEq hx3Fnd (rdata_set_regs_self _ _ _)).mpr rfl
    have hx3Ans : x3.regs r4 = .inl idx := by
      dsimp [x3]; rw [rdata_set_regs_of_ne _ (by decide), hAnsIdx]
    let x4 := x3.set r4 (.inl (idx + 1))
    have e4 : RExecWithin 15 (rNatAdd r4 r4 r13) x3 x4 1 :=
      exec_rNatAdd hx3Ans (rdata_set_regs_self _ _ _)
    have hex : RExecWithin 15 code x0 x4 (210 * Nat.log 2 (S.card + 2) + 390) :=
      (e0.seq (e2.seq (e3.seq (Cslib.Program.ExecWithin.branch_pos hEq1 e4)))).mono (by omega)
    rcases hex.toGenericRAM r4 with ⟨steps, hsteps, hrun⟩
    refine ⟨.inl (idx + 1), steps, by omega, by simpa [x4] using hrun,
      Or.inr ⟨idx, hidx, rfl, (hmem_segs _).mp (List.getElem_mem hidx), hInSlab,
        fun e he ↦ hMinLen e ((hmem_segs e).mpr he)⟩⟩

end Papers.arxiv_2502_17600
