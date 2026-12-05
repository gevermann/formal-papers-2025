module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Pål Grønås Drange, Erlend
   Haugen, "Overlapping Biclustering", arXiv:2505.05213, https://arxiv.org/abs/2505.05213.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05213.WordRAM.FptProg
public import Papers.arxiv_2505_05213.WordRAM.FptSearchSpec
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Stage-2 Quotient Table Construction Specifications (`arXiv:2505.05213`, Section 4)

This module proves the functional correctness and linear memory-cost bounds for the two Stage-2
preprocessing loops of `fptCore`:

* `keptClsList`, `length_keptClsList`, `mem_keptClsList_iff`: ordered list of surviving CIS classes.
* `buildCisTable_loop_spec`: compact quotient indices `newId`, sides `cisSide`, and truncated
  weights `cisWeight` within `≤ 7 * numCls` memory operations.
* `buildQAdj_loop_spec`: quotient adjacency matrix `qAdj` in `≤ 6 * numCls + 5 * twoM G` memory
  operations by scanning one representative per surviving CIS.
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Stage-2 Quotient Table Construction Specifications -/

/-- Ordered list of surviving CIS class indices (`keepCls[c] = 1`). -/
@[expose] def keptClsList {n₁ n₂ numCls : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (s : Memory.State) : List (Fin numCls) :=
  (List.finRange numCls).filter fun c => s.mem (keepClsBase (n₁ + n₂) (twoM G) + c.1) == 1

/-- Length of `keptClsList G s` equals `remCls` under `ReduceInv`. -/
theorem length_keptClsList {n₁ n₂ k kCap numCls remCls : ℕ}
    {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)} [DecidableRel G.Adj] {s : Memory.State}
    (hred : ReduceInv G k kCap numCls remCls s) :
    (keptClsList (numCls := numCls) G s).length = remCls := by
  have hnd : (keptClsList (numCls := numCls) G s).Nodup := (List.nodup_finRange numCls).filter _
  rw [← List.toFinset_card_of_nodup hnd, hred.remCls_eq]
  congr 1; ext c
  simp [keptClsList]

/-- Membership characterization of `keptClsList G s`. -/
theorem mem_keptClsList_iff {n₁ n₂ numCls : ℕ} {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)}
    [DecidableRel G.Adj] {s : Memory.State} (c : Fin numCls) :
    c ∈ keptClsList (numCls := numCls) G s ↔
      s.mem (keepClsBase (n₁ + n₂) (twoM G) + c.1) = 1 := by
  simp [keptClsList]

/-- Correctness and `7 * numCls` memory-cost bound for the `buildCisTableStep` loop. -/
theorem buildCisTable_loop_spec {n₁ n₂ k numCls remCls : ℕ}
    {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)} [DecidableRel G.Adj] {s : Memory.State}
    (hred : ReduceInv G k (min k (n₁ + n₂)) numCls remCls s) :
    let n := n₁ + n₂
    let tm := twoM G
    let fb := cisTop n tm
    let L := keptClsList (numCls := numCls) G s
    let s' := (Memory.spec 0).clientState s
      (iterate buildCisTableStep (((n₁, n₂), (tm, k)), remCls) numCls (0, 0))
    memoryCost (iterate buildCisTableStep (((n₁, n₂), (tm, k)), remCls) numCls (0, 0)) s ≤
      7 * numCls ∧
    (∀ a, (a < newIdBase n tm ∨ (newIdBase n tm + n ≤ a ∧ a < cisSideBase fb) ∨
        cisWeightBase fb remCls + remCls ≤ a) → s'.mem a = s.mem a) ∧
    (∀ (r : Fin remCls),
      let c := L[r.1]'(by rw [length_keptClsList hred]; exact r.2)
      let st := s.mem (startBase n tm + c.1)
      let en := s.mem (endBase n tm + c.1)
      s'.mem (newIdBase n tm + c.1) = r.1 ∧
      s'.mem (cisSideBase fb + r.1) = (if (repOfClass hred.part c.2).1 < n₁ then 1 else 0) ∧
      s'.mem (cisWeightBase fb remCls + r.1) = min (en - st) (k + 1)) := by
  intro n tm fb L s'
  have hlenL : L.length = remCls := length_keptClsList hred
  have hcost : memoryCost
      (iterate buildCisTableStep (((n₁, n₂), (tm, k)), remCls) numCls (0, 0)) s ≤ 7 * numCls := by
    have := memoryCost_iterate_le_of buildCisTableStep 7 (((n₁, n₂), (tm, k)), remCls)
      (memoryCost_buildCisTableStep_le n₁ n₂ tm k remCls) numCls (0, 0) s
    omega
  let pref (idx : ℕ) : List (Fin numCls) :=
    ((List.finRange numCls).take idx).filter fun c => s.mem (keepClsBase n tm + c.1) == 1
  have hinv := iterate_invariant_of buildCisTableStep (((n₁, n₂), (tm, k)), remCls)
    (fun rem (st : ℕ × ℕ) t =>
      st.1 + rem = numCls ∧
      st.2 = (pref st.1).length ∧
      (∀ a, (a < newIdBase n tm ∨ (newIdBase n tm + n ≤ a ∧ a < cisSideBase fb) ∨
          cisWeightBase fb remCls + remCls ≤ a) → t.mem a = s.mem a) ∧
      (∀ (r : ℕ) (hr : r < (pref st.1).length),
        let c := (pref st.1)[r]
        let stC := s.mem (startBase n tm + c.1)
        let enC := s.mem (endBase n tm + c.1)
        t.mem (newIdBase n tm + c.1) = r ∧
        t.mem (cisSideBase fb + r) = (if (repOfClass hred.part c.2).1 < n₁ then 1 else 0) ∧
        t.mem (cisWeightBase fb remCls + r) = min (enC - stC) (k + 1)))
    (fun rem ⟨idx, qCur⟩ t ⟨hsum, hqCur, hfr, htab⟩ => by
      dsimp only at hsum hqCur htab
      have hidx : idx < numCls := by omega
      have hidx_n : idx < n := lt_of_lt_of_le hidx hred.part.numCls_le
      let c0 : Fin numCls := ⟨idx, hidx⟩
      have hkc_eq : t.mem (keepClsBase n tm + idx) = s.mem (keepClsBase n tm + idx) :=
        hfr _ (Or.inl (by simp only [keepClsBase_offset, newIdBase_offset]; omega))
      have hpref_succ : pref (idx + 1) =
          pref idx ++ ([c0].filter fun c => s.mem (keepClsBase n tm + c.1) == 1) := by
        dsimp only [pref]
        have hlen : idx < (List.finRange numCls).length := by simp [hidx]
        rw [List.take_succ_eq_append_getElem hlen, List.filter_append]
        simp [c0]
      have hsub_len : (pref idx).length ≤ remCls := by
        rw [← hlenL]
        dsimp only [pref, L, keptClsList]
        have h1 : List.Sublist ((List.finRange numCls).take idx) (List.finRange numCls) :=
          List.take_sublist _ _
        exact (h1.filter _).length_le
      by_cases hkeep : s.mem (keepClsBase n tm + idx) = 1
      · have hqCur_lt : qCur < remCls := by
          have h1 : (pref (idx + 1)).length ≤ remCls := by
            rw [← hlenL]; dsimp only [pref, L, keptClsList]
            exact ((List.take_sublist _ _).filter _).length_le
          have htail : ([c0].filter fun c => s.mem (keepClsBase n tm + c.1) == 1) = [c0] := by
            simp [c0, hkeep]
          rw [hpref_succ, htail, List.length_append] at h1
          simp only [List.length_cons, List.length_nil] at h1; omega
        have hbd := hred.part.interval_bounds idx hidx
        have hst_eq : (Function.update t.mem (newIdBase n tm + idx) qCur) (startBase n tm + idx) =
            s.mem (startBase n tm + idx) := by
          rw [Function.update_of_ne (by simp only [startBase_offset, newIdBase_offset]; omega)]
          exact hfr _ (Or.inl (by simp only [startBase_offset, newIdBase_offset]; omega))
        have hen_eq : (Function.update t.mem (newIdBase n tm + idx) qCur) (endBase n tm + idx) =
            s.mem (endBase n tm + idx) := by
          rw [Function.update_of_ne (by simp only [endBase_offset, newIdBase_offset]; omega)]
          exact hfr _ (Or.inl (by simp only [endBase_offset, newIdBase_offset]; omega))
        have hrep_eq : (Function.update t.mem (newIdBase n tm + idx) qCur)
            (permBase n tm + s.mem (startBase n tm + idx)) = (repOfClass hred.part hidx).1 := by
          rw [Function.update_of_ne (by
            dsimp only [n, tm] at hbd ⊢; rw [permBase_offset, newIdBase_offset]; omega)]
          exact hfr _ (Or.inl (by
            dsimp only [n, tm] at hbd ⊢; rw [permBase_offset, newIdBase_offset]; omega))
        have hwt_min : (if k + 1 < s.mem (endBase n tm + idx) - s.mem (startBase n tm + idx) then
            k + 1 else s.mem (endBase n tm + idx) - s.mem (startBase n tm + idx)) =
            min (s.mem (endBase n tm + idx) - s.mem (startBase n tm + idx)) (k + 1) := by
          simp only [min_def]; split_ifs <;> omega
        have htail : ([c0].filter fun c => s.mem (keepClsBase n tm + c.1) == 1) = [c0] := by
          simp [c0, hkeep]
        obtain ⟨hstep_res, hstep_st⟩ := buildCisTableStep_eval_keep (hkc_eq.trans hkeep) hidx_n
          hqCur_lt hst_eq hen_eq hbd hrep_eq
        rw [hstep_res, hstep_st]
        dsimp only
        have hfr' : ∀ a, (a < newIdBase n tm ∨ (newIdBase n tm + n ≤ a ∧ a < cisSideBase fb) ∨
            cisWeightBase fb remCls + remCls ≤ a) →
            Function.update (Function.update (Function.update t.mem (newIdBase n tm + idx) qCur)
              (cisSideBase fb + qCur) (if (repOfClass hred.part hidx).1 < n₁ then 1 else 0))
              (cisWeightBase fb remCls + qCur)
              (if k + 1 < s.mem (endBase n tm + idx) - s.mem (startBase n tm + idx) then k + 1
                else s.mem (endBase n tm + idx) - s.mem (startBase n tm + idx)) a = s.mem a := by
          intro a ha
          have ha' := ha
          dsimp only [fb] at ha'
          rw [cisSideBase_offset, cisWeightBase_offset, newIdBase_offset, cisTop_offset] at ha'
          rw [Function.update_of_ne (by
              dsimp only [fb]; rw [cisWeightBase_offset, cisTop_offset]; omega),
            Function.update_of_ne (by
              dsimp only [fb]; rw [cisSideBase_offset, cisTop_offset]; omega),
            Function.update_of_ne (by rw [newIdBase_offset]; omega)]
          exact hfr a ha
        refine ⟨by omega, by rw [hpref_succ, htail, List.length_append]; simp [hqCur], hfr', ?_⟩
        intro r hr
        rw [hpref_succ, htail, List.length_append] at hr
        simp only [List.length_cons, List.length_nil] at hr
        by_cases hr' : r < (pref idx).length
        · have hget : (pref (idx +
          1))[r]'(by rw [hpref_succ, htail, List.length_append]; simp; omega) =
              (pref idx)[r]'hr' := by
            simp only [hpref_succ, htail]; exact List.getElem_append_left hr'
          have hc_lt : ((pref idx)[r]'hr').1 < idx := by
            have hmem : (pref idx)[r]'hr' ∈ (List.finRange numCls).take idx :=
              (List.mem_filter.mp (List.getElem_mem hr')).1
            obtain ⟨i', hi', hget'⟩ := List.getElem_of_mem hmem
            rw [List.getElem_take] at hget'
            rw [← hget']; simp only [List.getElem_finRange, Fin.val_cast]
            have hlen : ((List.finRange numCls).take idx).length ≤ idx := List.length_take_le _ _
            omega
          obtain ⟨h1, h2, h3⟩ := htab r hr'
          refine ⟨?_, ?_, ?_⟩
          · rw [hget,
              Function.update_of_ne (by
                dsimp only [n]; rw [newIdBase_offset, cisWeightBase_offset, cisTop_offset]; omega),
              Function.update_of_ne (by
                dsimp only [n]; rw [newIdBase_offset, cisSideBase_offset, cisTop_offset]; omega),
              Function.update_of_ne (by dsimp only [n]; omega)]
            exact h1
          · rw [hget,
              Function.update_of_ne (by
                dsimp only [fb, n]; rw [cisSideBase_offset, cisWeightBase_offset]; omega),
              Function.update_of_ne (by dsimp only [fb, n]; omega),
              Function.update_of_ne (by
                dsimp only [fb, n]; rw [cisSideBase_offset, newIdBase_offset, cisTop_offset]
                omega)]
            exact h2
          · rw [hget, Function.update_of_ne (by dsimp only [fb, n]; omega),
              Function.update_of_ne (by
                dsimp only [fb, n]; rw [cisWeightBase_offset, cisSideBase_offset]; omega),
              Function.update_of_ne (by
                dsimp only [fb, n]; rw [cisWeightBase_offset, newIdBase_offset, cisTop_offset]
                omega)]
            exact h3
        · have hreq : r = qCur := by omega
          have hget : (pref (idx +
            1))[r]'(by rw [hpref_succ, htail, List.length_append]; simp; omega) =
              c0 := by
            simp only [hpref_succ, htail]
            rw [List.getElem_append_right (by omega)]
            simp [show r - (pref idx).length = 0 by omega]
          refine ⟨?_, ?_, ?_⟩
          · rw [hget,
              Function.update_of_ne (by
                dsimp only [c0, n]; rw [newIdBase_offset, cisWeightBase_offset, cisTop_offset]
                omega),
              Function.update_of_ne (by
                dsimp only [c0, n]; rw [newIdBase_offset, cisSideBase_offset, cisTop_offset]
                omega),
              Function.update_self]
            exact hreq.symm
          · rw [hget, hreq,
              Function.update_of_ne (by
                dsimp only [fb, n]; rw [cisSideBase_offset, cisWeightBase_offset]; omega),
              Function.update_self]
          · rw [hget, hreq, Function.update_self, hwt_min]
      · obtain ⟨hstep_res, hstep_st⟩ :=
          buildCisTableStep_eval_skip (by rw [hkc_eq]; exact hkeep)
        rw [hstep_res, hstep_st]
        dsimp only
        have htail : ([c0].filter fun c => s.mem (keepClsBase n tm + c.1) == 1) = [] := by
          simp [c0, hkeep]
        have hpref_eq : pref (idx + 1) = pref idx := by
          rw [hpref_succ, htail, List.append_nil]
        refine ⟨by omega, by rw [hpref_eq]; exact hqCur, hfr, fun r hr => ?_⟩
        have hr' : r < (pref idx).length := by rwa [hpref_eq] at hr
        simpa [hpref_eq] using htab r hr')
    (n := numCls) (a := (0, 0)) (s := s)
    ⟨Nat.zero_add _, by simp [pref], fun _ _ => rfl, fun _ h => by simp [pref] at h⟩
  have hfst : ((Memory.spec 0).clientResult s
      (iterate buildCisTableStep (((n₁, n₂), (tm, k)), remCls) numCls (0, 0))).1 = numCls := by
    have := hinv.1; omega
  have hpref_all : pref numCls = L := by
    dsimp only [pref, L, keptClsList]
    rw [List.take_of_length_le (by simp)]
  refine ⟨hcost, hinv.2.2.1, fun r => ?_⟩
  have htab := hinv.2.2.2
  rw [hfst, hpref_all] at htab
  exact htab r.1 (by rw [hlenL]; exact r.2)

private theorem sum_deg_repOfClass_le_twoM {n₁ n₂ k numCls : ℕ}
    {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)} [DecidableRel G.Adj] {s : Memory.State}
    (hp : PartInv G k (n₁ + n₂) numCls s) :
    (∑ c : Fin numCls, (adjList G (repOfClass hp c.2)).length) ≤ twoM G := by
  have hinj : Function.Injective (fun c : Fin numCls => repOfClass hp c.2) := by
    intro c₁ c₂ heq
    dsimp only at heq
    have h1 := cls_repOfClass hp c₁.2
    have h2 := cls_repOfClass hp c₂.2
    rw [heq] at h1
    exact Fin.ext (h1.symm.trans h2)
  have hsub : Finset.univ.image (fun c : Fin numCls => repOfClass hp c.2) ⊆
      (Finset.univ : Finset (Fin (n₁ + n₂))) := Finset.subset_univ _
  have h1 : (∑ c : Fin numCls, (adjList G (repOfClass hp c.2)).length) =
      ∑ v ∈ Finset.univ.image (fun c : Fin numCls => repOfClass hp c.2), (adjList G v).length := by
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  have h2 : ∑ v : Fin (n₁ + n₂), (adjList G v).length = twoM G := (twoM_eq_sum_deg G).symm
  rw [h1, ← h2]
  exact Finset.sum_le_sum_of_subset hsub

/-- Correctness and `6 * numCls + 5 * twoM G` memory-cost bound for the `buildQAdjClassStep`
loop. -/
theorem buildQAdj_loop_spec {n₁ n₂ k numCls remCls : ℕ}
    {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)} [DecidableRel G.Adj] {sRed sFill : Memory.State}
    (hred : ReduceInv G k (min k (n₁ + n₂)) numCls remCls sRed)
    (hpre : ∀ a < newIdBase (n₁ + n₂) (twoM G), sFill.mem a = sRed.mem a)
    (hnew : ∀ (r : Fin remCls),
      let c := (keptClsList (numCls :=
        numCls) G sRed)[r.1]'(by rw [length_keptClsList hred]; exact r.2)
      sFill.mem (newIdBase (n₁ + n₂) (twoM G) + c.1) = r.1)
    (hzero : ∀ a, qAdjBase (cisTop (n₁ + n₂) (twoM G)) remCls k ≤ a →
      a < qAdjBase (cisTop (n₁ + n₂) (twoM G)) remCls k + remCls * remCls → sFill.mem a = 0) :
    let n := n₁ + n₂
    let tm := twoM G
    let fb := cisTop n tm
    let L := keptClsList (numCls := numCls) G sRed
    let s' := (Memory.spec 0).clientState sFill
      (iterate buildQAdjClassStep ((n, tm), (remCls, k)) numCls 0)
    memoryCost (iterate buildQAdjClassStep ((n, tm), (remCls, k)) numCls 0) sFill ≤
      6 * numCls + 5 * tm ∧
    (∀ a < qAdjBase fb remCls k, s'.mem a = sFill.mem a) ∧
    (∀ i p : Fin remCls,
      let ci := L[i.1]'(by rw [length_keptClsList hred]; exact i.2)
      let cp := L[p.1]'(by rw [length_keptClsList hred]; exact p.2)
      s'.mem (qAdjBase fb remCls k + (i.1 * remCls + p.1)) =
        if G.Adj (toSum (repOfClass hred.part ci.2)) (toSum (repOfClass hred.part cp.2)) then
          1
        else 0) := by
  intro n tm fb L s'
  have hlenL : L.length = remCls := length_keptClsList hred
  have hndL : L.Nodup := (List.nodup_finRange numCls).filter _
  have hp_fill : PartInv G k n numCls sFill :=
    partInv_of_agree hred.part fun a ha => hpre a (by
      simp only [touchedBase_offset, newIdBase_offset] at ha ⊢; omega)
  have hkc_fill : ∀ c < numCls, sFill.mem (keepClsBase n tm + c) =
      sRed.mem (keepClsBase n tm + c) := fun c hc =>
    hpre _ (by
      have := hred.part.numCls_le; dsimp only [n, tm]
      rw [keepClsBase_offset, newIdBase_offset]; omega)
  -- Inner neighbor scan specification for a surviving class `ci = L[i]`
  have hnbr_spec : ∀ (i : Fin remCls) (t : Memory.State),
      (∀ a < qAdjBase fb remCls k, t.mem a = sFill.mem a) →
      (∀ p : Fin remCls, t.mem (qAdjBase fb remCls k + (i.1 * remCls + p.1)) = 0) →
      let ci := L[i.1]'(by rw [hlenL]; exact i.2)
      let rep := repOfClass hred.part ci.2
      let prog := iterate buildQAdjNbrStep (((n, tm), (remCls, k)), (i.1, csrOff G rep.1))
        (adjList G rep).length 0
      let t' := (Memory.spec 0).clientState t prog
      memoryCost prog t ≤ 5 * (adjList G rep).length ∧
      (∀ a, (a < qAdjBase fb remCls k + i.1 * remCls ∨
          qAdjBase fb remCls k + (i.1 + 1) * remCls ≤ a) → t'.mem a = t.mem a) ∧
      (∀ p : Fin remCls,
        let cp := L[p.1]'(by rw [hlenL]; exact p.2)
        t'.mem (qAdjBase fb remCls k + (i.1 * remCls + p.1)) =
          if G.Adj (toSum rep) (toSum (repOfClass hred.part cp.2)) then 1 else 0) := by
    intro i t hlo hz ci rep prog t'
    have hc_nbr : memoryCost prog t ≤ 5 * (adjList G rep).length := by
      have h := memoryCost_iterate_le_of buildQAdjNbrStep 5
        (((n, tm), (remCls, k)), (i.1, csrOff G rep.1))
        (memoryCost_buildQAdjNbrStep_le n tm remCls k i.1 (csrOff G rep.1))
        (adjList G rep).length 0 t
      omega
    have hinv_n := iterate_invariant_of buildQAdjNbrStep
      (((n, tm), (remCls, k)), (i.1, csrOff G rep.1))
      (fun rem (j : ℕ) u =>
        j + rem = (adjList G rep).length ∧
        (∀ a, (a < qAdjBase fb remCls k + i.1 * remCls ∨
            qAdjBase fb remCls k + (i.1 + 1) * remCls ≤ a) → u.mem a = t.mem a) ∧
        (∀ p : Fin remCls,
          let cp := L[p.1]'(by rw [hlenL]; exact p.2)
          u.mem (qAdjBase fb remCls k + (i.1 * remCls + p.1)) =
            if ∃ (t0 : ℕ) (ht0 : t0 < j) (hlt : t0 < (adjList G rep).length),
                sRed.mem (clsBase n tm + ((adjList G rep)[t0]'hlt).1) = cp.1 then 1 else 0))
      (fun rem j u ⟨hsum, hfr, hq⟩ => by
        have hj : j < (adjList G rep).length := by omega
        let w : Fin n := (adjList G rep)[j]'hj
        have hlo_u : ∀ a < qAdjBase fb remCls k, u.mem a = sFill.mem a := fun a ha =>
          (hfr a (Or.inl (by omega))).trans (hlo a ha)
        have hedge : u.mem (edgeBase n + csrOff G rep.1 + j) = w.1 := by
          rw [hlo_u _ (by
            have h1 := csrOff_add_deg_le G rep
            dsimp only [fb]
            rw [edgeBase_offset, qAdjBase_offset, cisTop_offset, initFrontier_offset]; omega)]
          exact hp_fill.csr.2.2.2.2.2 rep j hj
        have hcu_eq : u.mem (clsBase n tm + w.1) = sRed.mem (clsBase n tm + w.1) := by
          rw [hlo_u _ (by
            have := w.2; dsimp only [fb]
            rw [clsBase_offset, qAdjBase_offset, cisTop_offset]; omega)]
          exact hpre _ (by
            have := w.2; dsimp only [n, tm]; rw [clsBase_offset, newIdBase_offset]; omega)
        set cu := sRed.mem (clsBase n tm + w.1)
        have hcu_lt : cu < numCls := (hred.part.pos_mem_interval w.1 w.2).1
        have hcu_n : cu < n := lt_of_lt_of_le hcu_lt hred.part.numCls_le
        have hku_eq : u.mem (keepClsBase n tm + cu) = sRed.mem (keepClsBase n tm + cu) := by
          rw [hlo_u _ (by
            dsimp only [fb]; rw [keepClsBase_offset, qAdjBase_offset, cisTop_offset]; omega)]
          exact hkc_fill cu hcu_lt
        by_cases hku1 : sRed.mem (keepClsBase n tm + cu) = 1
        · have hmemL : (⟨cu, hcu_lt⟩ : Fin numCls) ∈ L :=
            (mem_keptClsList_iff (numCls := numCls) ⟨cu, hcu_lt⟩).mpr hku1
          obtain ⟨qp, hqp_len, hget_qp⟩ := List.getElem_of_mem hmemL
          have hqp_lt : qp < remCls := by rwa [hlenL] at hqp_len
          have hnew_eq : u.mem (newIdBase n tm + cu) = qp := by
            rw [hlo_u _ (by
              dsimp only [fb]; rw [newIdBase_offset, qAdjBase_offset, cisTop_offset]; omega)]
            dsimp only [L] at hget_qp
            have := hnew ⟨qp, hqp_lt⟩
            simpa [n, tm, hget_qp] using this
          obtain ⟨hstep_res, hstep_st⟩ := buildQAdjNbrStep_eval_keep hedge w.2 hcu_eq hcu_n
            (hku_eq.trans hku1) hnew_eq i.2 hqp_lt
          rw [hstep_res, hstep_st]
          dsimp only
          refine ⟨by omega, fun a ha => by
            rw [Function.update_of_ne (by
              dsimp only [fb] at *
              rcases ha with ha | ha
              · omega
              · rw [Nat.succ_mul] at ha; omega)]
            exact hfr a ha, fun p => ?_⟩
          set cp := L[p.1]'(by rw [hlenL]; exact p.2)
          by_cases hpq : p.1 = qp
          · have hcp_eq : cp.1 = cu := by
              dsimp only [cp]; simp only [hpq]; exact congrArg Fin.val hget_qp
            have haddr : qAdjBase fb remCls k + (i.1 * remCls + p.1) =
                qAdjBase (cisTop n tm) remCls k + (i.1 * remCls + qp) := by
              dsimp only [fb]; omega
            rw [haddr, Function.update_self, ite_eq_left ⟨j, Nat.lt_succ_self _, hj, hcp_eq.symm⟩]
          · rw [Function.update_of_ne (by dsimp only [fb]; omega), hq p]
            have hcp_ne : cp.1 ≠ cu := fun heq => by
              have hfin : L[p.1]'(by rw [hlenL]; exact p.2) = L[qp]'hqp_len :=
                Fin.ext (heq.trans (congrArg Fin.val hget_qp).symm)
              exact hpq ((List.Nodup.getElem_inj_iff hndL).mp hfin)
            have hiff : (∃ (t0 : ℕ) (ht0 : t0 < j) (hlt : t0 < (adjList G rep).length),
                  sRed.mem (clsBase n tm + ((adjList G rep)[t0]'hlt).1) = cp.1) ↔
                (∃ (t0 : ℕ) (ht0 : t0 < j + 1) (hlt : t0 < (adjList G rep).length),
                  sRed.mem (clsBase n tm + ((adjList G rep)[t0]'hlt).1) = cp.1) := by
              constructor
              · rintro ⟨t0, ht0, hlt, heq⟩; exact ⟨t0, by omega, hlt, heq⟩
              · rintro ⟨t0, ht0, hlt, heq⟩
                by_cases hte : t0 = j
                · subst hte; exact absurd heq.symm hcp_ne
                · exact ⟨t0, by omega, hlt, heq⟩
            by_cases hc : ∃ (t0 : ℕ) (ht0 : t0 < j) (hlt : t0 < (adjList G rep).length),
                sRed.mem (clsBase n tm + ((adjList G rep)[t0]'hlt).1) = cp.1
            · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
            · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]
        · obtain ⟨hstep_res, hstep_st⟩ := buildQAdjNbrStep_eval_skip (q := remCls) (k := k)
            (qi := i.1) hedge w.2 hcu_eq hcu_n (by rw [hku_eq]; exact hku1)
          rw [hstep_res, hstep_st]
          dsimp only
          refine ⟨by omega, hfr, fun p => ?_⟩
          set cp := L[p.1]'(by rw [hlenL]; exact p.2)
          have hcp_keep : sRed.mem (keepClsBase n tm + cp.1) = 1 :=
            (mem_keptClsList_iff (numCls := numCls) cp).mp (List.getElem_mem _)
          have hcp_ne : cp.1 ≠ cu := fun h => hku1 (h ▸ hcp_keep)
          rw [hq p]
          have hiff : (∃ (t0 : ℕ) (ht0 : t0 < j) (hlt : t0 < (adjList G rep).length),
                sRed.mem (clsBase n tm + ((adjList G rep)[t0]'hlt).1) = cp.1) ↔
              (∃ (t0 : ℕ) (ht0 : t0 < j + 1) (hlt : t0 < (adjList G rep).length),
                sRed.mem (clsBase n tm + ((adjList G rep)[t0]'hlt).1) = cp.1) := by
            constructor
            · rintro ⟨t0, ht0, hlt, heq⟩; exact ⟨t0, by omega, hlt, heq⟩
            · rintro ⟨t0, ht0, hlt, heq⟩
              by_cases hte : t0 = j
              · subst hte; exact absurd heq.symm hcp_ne
              · exact ⟨t0, by omega, hlt, heq⟩
          by_cases hc : ∃ (t0 : ℕ) (ht0 : t0 < j) (hlt : t0 < (adjList G rep).length),
              sRed.mem (clsBase n tm + ((adjList G rep)[t0]'hlt).1) = cp.1
          · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
          · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)])
      (n := (adjList G rep).length) (a := 0) (s := t)
      ⟨Nat.zero_add _, fun _ _ => rfl, fun p => by rw [hz p]; simp⟩
    have hj_end : (Memory.spec 0).clientResult t prog = (adjList G rep).length := by
      have := hinv_n.1; omega
    refine ⟨hc_nbr, hinv_n.2.1, fun p => ?_⟩
    set cp := L[p.1]'(by rw [hlenL]; exact p.2)
    have hval := hinv_n.2.2 p
    rw [hj_end] at hval
    rw [hval]
    have hiff : (∃ (t0 : ℕ) (ht0 : t0 < (adjList G rep).length) (hlt : t0 < (adjList G rep).length),
          sRed.mem (clsBase n tm + ((adjList G rep)[t0]'hlt).1) = cp.1) ↔
        G.Adj (toSum rep) (toSum (repOfClass hred.part cp.2)) := by
      constructor
      · rintro ⟨t0, _, hlt, heq⟩
        let u := (adjList G rep)[t0]'hlt
        have hadj_u : G.Adj (toSum rep) (toSum u) :=
          (mem_adjList_iff G rep u).mp (List.getElem_mem _)
        have hcls_eq : sRed.mem (clsBase n tm + u.1) =
            sRed.mem (clsBase n tm + (repOfClass hred.part cp.2).1) :=
          heq.trans (cls_repOfClass hred.part cp.2).symm
        have hcis := (partInv_cls_eq_iff_toCIS hred.part u (repOfClass hred.part cp.2)).mp hcls_eq
        have hN : G.neighborSet (toSum u) = G.neighborSet (toSum (repOfClass hred.part cp.2)) :=
          (toCIS_eq_iff G _ _).mp hcis
        have hmem : toSum rep ∈ G.neighborSet (toSum u) := hadj_u.symm
        rw [hN] at hmem
        exact hmem.symm
      · intro hadj
        have hmem : repOfClass hred.part cp.2 ∈ adjList G rep :=
          (mem_adjList_iff G rep _).mpr hadj
        obtain ⟨t0, hlt, hget⟩ := List.getElem_of_mem hmem
        refine ⟨t0, hlt, hlt, ?_⟩
        rw [hget]; exact cls_repOfClass hred.part cp.2
    by_cases ha : G.Adj (toSum rep) (toSum (repOfClass hred.part cp.2))
    · dsimp only; rw [ite_eq_left (hiff.mpr ha), ite_eq_left ha]
    · dsimp only; rw [ite_eq_right (mt hiff.mp ha), ite_eq_right ha]
  -- Outer loop over classes `c = 0 .. numCls - 1`
  have houter : ∀ (m c : ℕ) (t : Memory.State) (hsum : c + m = numCls),
      (∀ a < qAdjBase fb remCls k, t.mem a = sFill.mem a) →
      (∀ i p : Fin remCls,
        let ci := L[i.1]'(by rw [hlenL]; exact i.2)
        let cp := L[p.1]'(by rw [hlenL]; exact p.2)
        t.mem (qAdjBase fb remCls k + (i.1 * remCls + p.1)) =
          if ci.1 < c ∧ G.Adj (toSum (repOfClass hred.part ci.2))
              (toSum (repOfClass hred.part cp.2)) then 1 else 0) →
      let t' := (Memory.spec 0).clientState t
        (iterate buildQAdjClassStep ((n, tm), (remCls, k)) m c)
      memoryCost (iterate buildQAdjClassStep ((n, tm), (remCls, k)) m c) t ≤
        6 * m + 5 * ∑ j : Fin m,
          (adjList G (repOfClass hred.part (show c + j.1 < numCls by omega))).length ∧
      (∀ a < qAdjBase fb remCls k, t'.mem a = sFill.mem a) ∧
      (∀ i p : Fin remCls,
        let ci := L[i.1]'(by rw [hlenL]; exact i.2)
        let cp := L[p.1]'(by rw [hlenL]; exact p.2)
        t'.mem (qAdjBase fb remCls k + (i.1 * remCls + p.1)) =
          if G.Adj (toSum (repOfClass hred.part ci.2)) (toSum (repOfClass hred.part cp.2)) then
            1
          else 0) := by
    intro m
    induction m with
    | zero =>
      intro c t hsum hlo hq
      dsimp only [iterate]
      refine ⟨by rw [memoryCost_pure]; exact Nat.zero_le _, by rw [clientState_pure]; exact hlo,
        fun i p => ?_⟩
      rw [clientState_pure]
      have hci : (L[i.1]'(by rw [hlenL]; exact i.2)).1 < c := by
        have := (L[i.1]'(by rw [hlenL]; exact i.2)).2; omega
      simpa [hci] using hq i p
    | succ m ih =>
      intro c t hsum hlo hq
      have hc : c < numCls := by omega
      have hc_n : c < n := lt_of_lt_of_le hc hred.part.numCls_le
      have hkc_eq : t.mem (keepClsBase n tm + c) = sRed.mem (keepClsBase n tm + c) :=
        (hlo _ (by
          dsimp only [fb]; rw [keepClsBase_offset, qAdjBase_offset, cisTop_offset]; omega)).trans
            (hkc_fill c hc)
      have hsum_split : (∑ j : Fin (m + 1),
            (adjList G (repOfClass hred.part (show c + j.1 < numCls by omega))).length) =
          (adjList G (repOfClass hred.part hc)).length +
          ∑ j : Fin m, (adjList G
            (repOfClass hred.part (show (c + 1) + j.1 < numCls by omega))).length := by
        rw [Fin.sum_univ_succ]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 2; exact Fin.ext (by
          rw [repOfClass_val, repOfClass_val]
          simp only [Fin.val_succ, show c + (j.1 + 1) = c + 1 + j.1 by omega])
      dsimp only [iterate]
      have hres_step : (Memory.spec 0).clientResult t
          (buildQAdjClassStep (((n, tm), (remCls, k)), c)) = c + 1 :=
        clientResult_buildQAdjClassStep _ t
      by_cases hkeep : sRed.mem (keepClsBase n tm + c) = 1
      · have hmemL : (⟨c, hc⟩ : Fin numCls) ∈ L :=
          (mem_keptClsList_iff (numCls := numCls) ⟨c, hc⟩).mpr hkeep
        obtain ⟨qi, hqi_len, hget_qi⟩ := List.getElem_of_mem hmemL
        have hqi_lt : qi < remCls := by rwa [hlenL] at hqi_len
        let i0 : Fin remCls := ⟨qi, hqi_lt⟩
        have hci0 : L[i0.1]'(by rw [hlenL]; exact i0.2) = ⟨c, hc⟩ := hget_qi
        have hnew_eq : t.mem (newIdBase n tm + c) = qi := by
          rw [hlo _ (by
            dsimp only [fb]; rw [newIdBase_offset, qAdjBase_offset, cisTop_offset]; omega)]
          have hci0' : (keptClsList (numCls := numCls) G sRed)[i0.1]'(by
              rw [length_keptClsList hred]; exact i0.2) = ⟨c, hc⟩ := hci0
          have := hnew i0; simpa [n, tm, hci0'] using this
        have hst_eq : t.mem (startBase n tm + c) = sRed.mem (startBase n tm + c) :=
          (hlo _ (by
            dsimp only [fb]; rw [startBase_offset, qAdjBase_offset, cisTop_offset]; omega)).trans
            (hpre _ (by dsimp only [n, tm]; rw [startBase_offset, newIdBase_offset]; omega))
        have hst_lt : sRed.mem (startBase n tm + c) < n :=
          lt_of_lt_of_le (hred.part.interval_bounds c hc).1 (hred.part.interval_bounds c hc).2
        let rep := repOfClass hred.part hc
        have hrep_eq : t.mem (permBase n tm + sRed.mem (startBase n tm + c)) = rep.1 :=
          (hlo _ (by
            dsimp only [fb]; rw [permBase_offset, qAdjBase_offset, cisTop_offset]; omega)).trans
            (hpre _ (by
              dsimp only [n, tm] at hst_lt ⊢; rw [permBase_offset, newIdBase_offset]; omega))
        have hoff0 : t.mem (offBase + rep.1) = csrOff G rep.1 :=
          (hlo _ (by
            have := rep.2; dsimp only [fb]
            rw [offBase_offset, qAdjBase_offset, cisTop_offset, initFrontier_offset]; omega)).trans
            (hp_fill.csr.2.2.2.2.1 rep.1 (Nat.le_of_lt rep.2))
        have hoff1 : t.mem (offBase + (rep.1 + 1)) = csrOff G rep.1 + (adjList G rep).length := by
          rw [hlo _ (by
            have := rep.2; dsimp only [fb]
            rw [offBase_offset, qAdjBase_offset, cisTop_offset, initFrontier_offset]; omega),
            hp_fill.csr.2.2.2.2.1 (rep.1 + 1) rep.2, csrOff_succ G rep.2]
        have hoff_ok : csrOff G rep.1 ≤ csrOff G rep.1 + (adjList G rep).length ∧
            csrOff G rep.1 + (adjList G rep).length ≤ tm :=
          ⟨Nat.le_add_right _ _, csrOff_add_deg_le G rep⟩
        have hz_i0 : ∀ p : Fin remCls, t.mem (qAdjBase fb remCls k + (i0.1 * remCls + p.1)) =
          0 := by
          intro p; have h1 := hq i0 p
          simp only [hci0, lt_self_iff_false, false_and, ↓reduceIte] at h1; exact h1
        obtain ⟨hcost_n, hfr_n, hq_n⟩ := hnbr_spec i0 t hlo hz_i0
        have hrep_i0 : repOfClass hred.part (L[i0.1]'(by rw [hlenL]; exact i0.2)).2 = rep := by
          apply Fin.ext; dsimp only [rep]; rw [repOfClass_val, repOfClass_val]; simp only [hci0]
        set t1 := (Memory.spec 0).clientState t (buildQAdjClassStep (((n, tm), (remCls, k)), c))
        obtain ⟨ht1_raw, hc_raw⟩ := buildQAdjClassStep_eval_keep (hkc_eq.trans hkeep) hc_n
          hnew_eq hst_eq hqi_lt hst_lt hrep_eq rep.2 hoff0 hoff1 hoff_ok
        rw [Nat.add_sub_cancel_left] at ht1_raw hc_raw
        have ht1_eq : t1 = (Memory.spec 0).clientState t
            (iterate buildQAdjNbrStep (((n, tm), (remCls, k)), (qi, csrOff G rep.1))
              (adjList G rep).length 0) := ht1_raw
        have hc_step : memoryCost (buildQAdjClassStep (((n, tm), (remCls, k)), c)) t ≤
            6 + 5 * (adjList G rep).length := by
          rw [hc_raw]
          dsimp only [i0] at hcost_n
          rw [hrep_i0] at hcost_n; omega
        have ht1_lo : ∀ a < qAdjBase fb remCls k, t1.mem a = sFill.mem a := fun a ha => by
          have hfr_n' := hfr_n a (Or.inl (by omega))
          dsimp only [i0] at hfr_n'
          rw [hrep_i0] at hfr_n'
          rw [ht1_eq, hfr_n']; exact hlo a ha
        have ht1_q : ∀ i p : Fin remCls,
            let ci := L[i.1]'(by rw [hlenL]; exact i.2)
            let cp := L[p.1]'(by rw [hlenL]; exact p.2)
            t1.mem (qAdjBase fb remCls k + (i.1 * remCls + p.1)) =
              if ci.1 < c + 1 ∧ G.Adj (toSum (repOfClass hred.part ci.2))
                  (toSum (repOfClass hred.part cp.2)) then 1 else 0 := by
          intro i p
          set ci := L[i.1]'(by rw [hlenL]; exact i.2)
          set cp := L[p.1]'(by rw [hlenL]; exact p.2)
          by_cases hi : i = i0
          · subst hi
            have hval := hq_n p
            dsimp only [i0] at hval
            rw [hrep_i0] at hval
            rw [ht1_eq, hval]
            have hlt : ci.1 < c + 1 := by
              have hci_val : ci.1 = c := congrArg Fin.val hci0
              omega
            simp only [hlt, true_and]
            congr 2; rw [hrep_i0]
          · have hne_i : i.1 ≠ qi := fun h => hi (Fin.ext h)
            have hne_c : ci.1 ≠ c := fun h => by
              have hfin : L[i.1]'(by rw [hlenL]; exact i.2) = L[i0.1]'(by rw [hlenL]; exact i0.2) :=
                Fin.ext (h.trans (congrArg Fin.val hci0).symm)
              exact hne_i ((List.Nodup.getElem_inj_iff hndL).mp hfin)
            have hout : qAdjBase fb remCls k + (i.1 * remCls + p.1) <
                  qAdjBase fb remCls k + i0.1 * remCls ∨
                qAdjBase fb remCls k + (i0.1 + 1) * remCls ≤
                  qAdjBase fb remCls k + (i.1 * remCls + p.1) := by
              rcases lt_or_gt_of_ne hne_i with hlt | hgt
              · left
                have : (i.1 + 1) * remCls ≤ i0.1 * remCls := Nat.mul_le_mul_right _ hlt
                rw [Nat.succ_mul] at this; have := p.2; omega
              · right
                have : (i0.1 + 1) * remCls ≤ i.1 * remCls := Nat.mul_le_mul_right _ hgt
                omega
            have hfr_n' := hfr_n _ hout
            dsimp only [i0] at hfr_n'
            rw [hrep_i0] at hfr_n'
            rw [ht1_eq, hfr_n', hq i p]
            have hiff : ci.1 < c ↔ ci.1 < c + 1 := by omega
            dsimp only [ci] at hiff ⊢
            simp only [hiff]
        obtain ⟨hc_ih, hlo_ih, hq_ih⟩ := ih (c + 1) t1 (by omega) ht1_lo ht1_q
        refine ⟨?_, ?_, ?_⟩
        · rw [memoryCost_bind', hres_step, hsum_split]
          change memoryCost (buildQAdjClassStep (((n, tm), (remCls, k)), c)) t +
            memoryCost (iterate buildQAdjClassStep ((n, tm), (remCls, k)) m (c + 1)) t1 ≤ _
          dsimp only [rep] at hc_step
          omega
        · intro a ha; rw [clientState_bind, hres_step]; exact hlo_ih a ha
        · intro i p; rw [clientState_bind, hres_step]; exact hq_ih i p
      · set t1 := (Memory.spec 0).clientState t (buildQAdjClassStep (((n, tm), (remCls, k)), c))
        obtain ⟨ht1_raw, hc_raw⟩ := buildQAdjClassStep_eval_skip (n := n) (tm := tm) (q := remCls)
          (k := k) (c := c) (by rw [hkc_eq]; exact hkeep)
        have ht1_eq : t1 = t := ht1_raw
        have hc_step : memoryCost (buildQAdjClassStep (((n, tm), (remCls, k)), c)) t ≤ 1 := by
          rw [hc_raw]
        have ht1_q : ∀ i p : Fin remCls,
            let ci := L[i.1]'(by rw [hlenL]; exact i.2)
            let cp := L[p.1]'(by rw [hlenL]; exact p.2)
            t1.mem (qAdjBase fb remCls k + (i.1 * remCls + p.1)) =
              if ci.1 < c + 1 ∧ G.Adj (toSum (repOfClass hred.part ci.2))
                  (toSum (repOfClass hred.part cp.2)) then 1 else 0 := by
          intro i p
          set ci := L[i.1]'(by rw [hlenL]; exact i.2)
          have hci_keep : sRed.mem (keepClsBase n tm + ci.1) = 1 :=
            (mem_keptClsList_iff (numCls := numCls) ci).mp (List.getElem_mem _)
          have hne_c : ci.1 ≠ c := fun h => hkeep (h ▸ hci_keep)
          rw [ht1_eq, hq i p]
          have hiff : ci.1 < c ↔ ci.1 < c + 1 := by omega
          dsimp only [ci] at hiff ⊢
          simp only [hiff]
        obtain ⟨hc_ih, hlo_ih, hq_ih⟩ := ih (c + 1) t1 (by omega) (ht1_eq ▸ hlo) ht1_q
        refine ⟨?_, ?_, ?_⟩
        · rw [memoryCost_bind', hres_step, hsum_split]
          change memoryCost (buildQAdjClassStep (((n, tm), (remCls, k)), c)) t +
            memoryCost (iterate buildQAdjClassStep ((n, tm), (remCls, k)) m (c + 1)) t1 ≤ _
          omega
        · intro a ha; rw [clientState_bind, hres_step]; exact hlo_ih a ha
        · intro i p; rw [clientState_bind, hres_step]; exact hq_ih i p
  obtain ⟨hc_out, hlo_out, hq_out⟩ := houter numCls 0 sFill (Nat.zero_add _) (fun _ _ => rfl)
    (fun i p => by
      simp only [Nat.not_lt_zero, false_and, ↓reduceIte]
      exact hzero _ (by dsimp only [fb, n, tm]; omega)
        (by dsimp only [fb, n, tm]; have := i.2; have := p.2; nlinarith))
  have hsum_deg : (∑ j : Fin numCls,
        (adjList G (repOfClass hred.part (show 0 + j.1 < numCls by omega))).length) ≤ tm := by
    have h1 := sum_deg_repOfClass_le_twoM hred.part
    have heq : (∑ j : Fin numCls,
          (adjList G (repOfClass hred.part (show 0 + j.1 < numCls by omega))).length) =
        ∑ j : Fin numCls, (adjList G (repOfClass hred.part j.2)).length :=
      Finset.sum_congr rfl fun j _ => by
        congr 2; exact Fin.ext (by rw [repOfClass_val, repOfClass_val]; simp)
    rw [heq]; exact h1
  exact ⟨by omega, hlo_out, hq_out⟩


end Papers.arxiv_2505_05213
