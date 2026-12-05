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

public import Papers.arxiv_2505_05213.WordRAM.PartitionRefineSteps
import Mathlib.Tactic.Linarith

/-!
# End-to-End Correctness and Linear Time Bound for CIS Partition Refinement (`arXiv:2505.05213`)

This module combines the Pass 1 and Pass 2 step theorems from `PartitionRefineSteps.lean` to prove
the end-to-end correctness and `O(n + m)` memory-cost bound of `partRefineProg`:

* `pivotStep_spec_and_cost`: advances `PartInv` by one pivot in at most `2 + 24 * deg(x)` queries.
* `partRefineProg_spec_and_cost`: establishes `PartInv G k n numCls s'` and memory cost
  `≤ 30 * (n + twoM G + 1)`.
* `partInv_cls_eq_iff_toCIS`: `cls[u] = cls[v] ↔ toCIS G (toSum u) = toCIS G (toSum v)`.
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

private theorem upd_ne' {f : ℕ → ℕ} {a b v : ℕ} (h : b ≠ a) : Function.update f a v b = f b :=
  Function.update_of_ne h v f

/-- One full pivot round (`pivotStep`) advances `PartInv` from `x` to `x + 1` and charges at most
`2 + 24 * (adjList G x).length` memory queries. -/
theorem pivotStep_spec_and_cost {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] {k : ℕ} (x : Fin (n₁ + n₂)) {numCls : ℕ} {s : Memory.State}
    (hinv : PartInv G k x.1 numCls s) :
    let res := (Memory.spec 0).clientResult s (pivotStep ((n₁ + n₂, twoM G), (x.1, numCls)))
    let s' := (Memory.spec 0).clientState s (pivotStep ((n₁ + n₂, twoM G), (x.1, numCls)))
    memoryCost (pivotStep ((n₁ + n₂, twoM G), (x.1, numCls))) s ≤ 2 + 24 * (adjList G x).length ∧
    res.1 = x.1 + 1 ∧
    PartInv G k (x.1 + 1) res.2 s' ∧
    (∀ a, (a < initFrontier (n₁ + n₂) (twoM G) ∨ cisTop (n₁ + n₂) (twoM G) ≤ a) →
      s'.mem a = s.mem a) := by
  intro res s'
  set deg := (adjList G x).length
  have hoffLo : s.mem (offBase + x.1) = csrOff G x.1 :=
    hinv.csr.2.2.2.2.1 x.1 (Nat.le_of_lt x.2)
  have hoffHi : s.mem (offBase + x.1 + 1) = csrOff G x.1 + deg := by
    rw [Nat.add_assoc, hinv.csr.2.2.2.2.1 (x.1 + 1) x.2, csrOff_succ G x.2]
  have hoff_le : csrOff G x.1 ≤ csrOff G x.1 + deg ∧ csrOff G x.1 + deg ≤ twoM G :=
    ⟨Nat.le_add_right _ _, csrOff_add_deg_le G x⟩
  have hdeg_eq : csrOff G x.1 + deg - csrOff G x.1 = deg := Nat.add_sub_cancel_left _ _
  have hmark0 : MarkInv G k x numCls 0 0 s :=
    { csr := hinv.csr
      numCls_pos := hinv.numCls_pos
      numCls_le := hinv.numCls_le
      perm_lt := hinv.perm_lt
      pos_lt := hinv.pos_lt
      pos_perm := hinv.pos_perm
      perm_pos := hinv.perm_pos
      interval_bounds := hinv.interval_bounds
      interval_sum := hinv.interval_sum
      split_bounds := fun c hc => by
        rw [hinv.split_eq_start c hc]; exact ⟨le_rfl, Nat.le_of_lt (hinv.interval_bounds c hc).1⟩
      pos_mem_interval := hinv.pos_mem_interval
      cls_of_interval := hinv.cls_of_interval
      refines_prev := hinv.refines
      marked_iff := fun v => by
        dsimp only
        have hv := hinv.pos_mem_interval v.1 v.2
        rw [hinv.split_eq_start _ hv.1]
        exact iff_of_false (by omega) (by rintro ⟨_, h, _⟩; omega)
      numT_le := Nat.zero_le _
      touched_lt := fun _ h => absurd h (Nat.not_lt_zero _)
      touched_inj := fun _ h => absurd h (Nat.not_lt_zero _)
      touched_iff := fun c hc => by
        rw [hinv.split_eq_start c hc]
        exact iff_of_false (by rintro ⟨_, h, _⟩; omega) (by omega)
      split_sum := by
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [hinv.split_eq_start c.1 c.2, Nat.sub_self] }
  have hpass1 : ∀ m tn t, tn.1 + m = deg → MarkInv G k x numCls tn.1 tn.2 t →
      (∀ a, (a < initFrontier (n₁ + n₂) (twoM G) ∨ cisTop (n₁ + n₂) (twoM G) ≤ a) →
        t.mem a = s.mem a) →
      let r1 := (Memory.spec 0).clientResult t
        (iterate markStep ((n₁ + n₂, twoM G), csrOff G x.1) m tn)
      let t1 := (Memory.spec 0).clientState t
        (iterate markStep ((n₁ + n₂, twoM G), csrOff G x.1) m tn)
      memoryCost (iterate markStep ((n₁ + n₂, twoM G), csrOff G x.1) m tn) t ≤ 12 * m ∧
      r1.1 = deg ∧
      MarkInv G k x numCls deg r1.2 t1 ∧
      (∀ a, (a < initFrontier (n₁ + n₂) (twoM G) ∨ cisTop (n₁ + n₂) (twoM G) ≤ a) →
        t1.mem a = s.mem a) := by
    intro m
    induction m with
    | zero =>
      intro tn t hsum hm hfr
      have htn : tn.1 = deg := by omega
      exact ⟨by simp [iterate], htn, htn ▸ hm, hfr⟩
    | succ m ih =>
      intro ⟨t0, numT⟩ t hsum hm hfr
      obtain ⟨hc1, hr1, hm1, hfr1⟩ := markStep_spec_and_cost G x (by omega) hm
      have hmark_step :
          MarkInv G k x numCls
            ((Memory.spec 0).clientResult t
              (markStep (((n₁ + n₂, twoM G), csrOff G x.1), (t0, numT)))).1
            ((Memory.spec 0).clientResult t
              (markStep (((n₁ + n₂, twoM G), csrOff G x.1), (t0, numT)))).2
            ((Memory.spec 0).clientState t
              (markStep (((n₁ + n₂, twoM G), csrOff G x.1), (t0, numT)))) := by
        rw [hr1]; exact hm1
      obtain ⟨hcm, hrm, hmm, hfrm⟩ :=
        ih _ _ (by rw [hr1]; omega) hmark_step (fun a ha => (hfr1 a ha).trans (hfr a ha))
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [iterate]; rw [memoryCost_bind', Nat.mul_succ]; dsimp only at hc1; omega
      · dsimp only [iterate]; rw [clientResult_bind]; exact hrm
      · dsimp only [iterate]; rw [clientResult_bind, clientState_bind]; exact hmm
      · dsimp only [iterate]; rw [clientState_bind]; exact hfrm
  obtain ⟨hcost1, _, hm_end, hfr1⟩ := hpass1 deg (0, 0) s (Nat.zero_add _) hmark0 (fun _ _ => rfl)
  set r1 := (Memory.spec 0).clientResult s
    (iterate markStep ((n₁ + n₂, twoM G), csrOff G x.1) deg (0, 0))
  set s1 := (Memory.spec 0).clientState s
    (iterate markStep ((n₁ + n₂, twoM G), csrOff G x.1) deg (0, 0))
  set numT := r1.2
  have hnumT_le_deg : numT ≤ deg := by
    let f : Fin numT → Fin numCls := fun i =>
      ⟨s1.mem (touchedBase (n₁ + n₂) (twoM G) + i.1), hm_end.touched_lt i.1 i.2⟩
    have hinj : Function.Injective f := fun i j hij =>
      Fin.ext (hm_end.touched_inj i.1 i.2 j.1 j.2 (congrArg Fin.val hij))
    have h1 : numT ≤ ∑ i : Fin numT,
        (s1.mem (splitBase (n₁ + n₂) (twoM G) + (f i).1) -
          s1.mem (startBase (n₁ + n₂) (twoM G) + (f i).1)) := by
      calc numT = ∑ _ : Fin numT, 1 := by simp
        _ ≤ ∑ i : Fin numT,
              (s1.mem (splitBase (n₁ + n₂) (twoM G) + (f i).1) -
                s1.mem (startBase (n₁ + n₂) (twoM G) + (f i).1)) :=
            Finset.sum_le_sum fun i _ => by
              have hlt := (hm_end.touched_iff (f i).1 (f i).2).mp ⟨i.1, i.2, rfl⟩
              omega
    have h2 : (∑ i : Fin numT,
        (s1.mem (splitBase (n₁ + n₂) (twoM G) + (f i).1) -
          s1.mem (startBase (n₁ + n₂) (twoM G) + (f i).1))) ≤ deg := by
      let g : Fin numCls → ℕ := fun c =>
        s1.mem (splitBase (n₁ + n₂) (twoM G) + c.1) - s1.mem (startBase (n₁ + n₂) (twoM G) + c.1)
      change (∑ i : Fin numT, g (f i)) ≤ deg
      rw [← Finset.sum_image (f := g) (g := f) (fun _ _ _ _ h => hinj h)]
      exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans hm_end.split_sum.le
    exact h1.trans h2
  have hnumT_le_n : numT ≤ n₁ + n₂ := hm_end.numT_le.trans hm_end.numCls_le
  have hsplit0 : SplitInv G k x numCls numT 0 numCls s1 :=
    { csr := hm_end.csr
      numCls₀_pos := hm_end.numCls_pos
      numCls₀_le := le_rfl
      curCls_le := hm_end.numCls_le
      perm_lt := hm_end.perm_lt
      pos_lt := hm_end.pos_lt
      pos_perm := hm_end.pos_perm
      perm_pos := hm_end.perm_pos
      interval_bounds := hm_end.interval_bounds
      interval_sum := hm_end.interval_sum
      pos_mem_interval := hm_end.pos_mem_interval
      cls_of_interval := hm_end.cls_of_interval
      touched_lt := hm_end.touched_lt
      touched_inj := hm_end.touched_inj
      split_pending := fun i _ hi => by
        dsimp only
        set ci := s1.mem (touchedBase (n₁ + n₂) (twoM G) + i)
        have hci : ci < numCls := hm_end.touched_lt i hi
        refine ⟨(hm_end.touched_iff ci hci).mp ⟨i, hi, rfl⟩, (hm_end.split_bounds ci hci).2,
          fun v hv => ?_⟩
        have hmv := hm_end.marked_iff v
        dsimp only at hmv
        rw [← hv, hmv]
        constructor
        · rintro ⟨j, _, hj', hget⟩
          exact (mem_adjList_iff G x v).mp (hget ▸ List.getElem_mem hj')
        · intro hadj
          obtain ⟨j, hj', hget⟩ := List.getElem_of_mem ((mem_adjList_iff G x v).mpr hadj)
          exact ⟨j, hj', hj', hget⟩
      split_done := fun c hc hnot => by
        have hbd := hm_end.split_bounds c hc
        have hnt : ¬(s1.mem (startBase (n₁ + n₂) (twoM G) + c) <
            s1.mem (splitBase (n₁ + n₂) (twoM G) + c)) := by
          rw [← hm_end.touched_iff c hc]
          rintro ⟨i, hi, heq⟩
          exact hnot i (Nat.zero_le _) hi heq
        omega
      refines_split := fun u v => by
        rw [hm_end.refines_prev u v]
        refine ⟨fun hp => ⟨hp, fun hnot => ?_⟩, fun h => h.1⟩
        have hcu_lt : s1.mem (clsBase (n₁ + n₂) (twoM G) + u.1) < numCls :=
          (hm_end.pos_mem_interval u.1 u.2).1
        have hceq : s1.mem (clsBase (n₁ + n₂) (twoM G) + u.1) =
            s1.mem (clsBase (n₁ + n₂) (twoM G) + v.1) :=
          (hm_end.refines_prev u v).mpr hp
        have hnot_lt : ¬(s1.mem (startBase (n₁ + n₂) (twoM G) +
            s1.mem (clsBase (n₁ + n₂) (twoM G) + u.1)) <
            s1.mem (splitBase (n₁ + n₂) (twoM G) +
              s1.mem (clsBase (n₁ + n₂) (twoM G) + u.1))) := by
          rw [← hm_end.touched_iff _ hcu_lt]
          rintro ⟨i, hi, heq⟩
          exact hnot i (Nat.zero_le _) hi heq
        have hsp_eq : s1.mem (splitBase (n₁ + n₂) (twoM G) +
            s1.mem (clsBase (n₁ + n₂) (twoM G) + u.1)) =
            s1.mem (startBase (n₁ + n₂) (twoM G) +
              s1.mem (clsBase (n₁ + n₂) (twoM G) + u.1)) := by
          have := hm_end.split_bounds _ hcu_lt; omega
        have hnu : ¬G.Adj (toSum x) (toSum u) := by
          intro hadj
          obtain ⟨j, hj', hget⟩ := List.getElem_of_mem ((mem_adjList_iff G x u).mpr hadj)
          have hlt := (hm_end.marked_iff u).mpr ⟨j, hj', hj', hget⟩
          have hu_int := hm_end.pos_mem_interval u.1 u.2
          dsimp only at hlt hu_int
          omega
        have hnv : ¬G.Adj (toSum x) (toSum v) := by
          intro hadj
          obtain ⟨j, hj', hget⟩ := List.getElem_of_mem ((mem_adjList_iff G x v).mpr hadj)
          have hlt := (hm_end.marked_iff v).mpr ⟨j, hj', hj', hget⟩
          have hv_int := hm_end.pos_mem_interval v.1 v.2
          dsimp only at hlt hv_int
          rw [← hceq] at hlt hv_int
          omega
        exact iff_of_false hnu hnv
      rem_work_le := by
        let f : Fin numT → Fin numCls := fun i =>
          ⟨s1.mem (touchedBase (n₁ + n₂) (twoM G) + i.1), hm_end.touched_lt i.1 i.2⟩
        have hinj : Function.Injective f := fun i j hij =>
          Fin.ext (hm_end.touched_inj i.1 i.2 j.1 j.2 (congrArg Fin.val hij))
        let g : Fin numCls → ℕ := fun c =>
          s1.mem (splitBase (n₁ + n₂) (twoM G) + c.1) - s1.mem (startBase (n₁ + n₂) (twoM G) + c.1)
        have hsimp : (∑ i : Fin numT, if 0 ≤ i.1 then
            let ci := s1.mem (touchedBase (n₁ + n₂) (twoM G) + i.1)
            s1.mem (splitBase (n₁ + n₂) (twoM G) + ci) -
              s1.mem (startBase (n₁ + n₂) (twoM G) + ci)
          else 0) = ∑ i : Fin numT, g (f i) :=
          Finset.sum_congr rfl fun i _ => by simp [g, f]
        rw [hsimp, ← Finset.sum_image (f := g) (g := f) (fun _ _ _ _ h => hinj h)]
        exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans
          hm_end.split_sum.le }
  have hpass2 : ∀ m ic t, ic.1 + m = numT → SplitInv G k x numCls numT ic.1 ic.2 t →
      (∀ a, (a < initFrontier (n₁ + n₂) (twoM G) ∨ cisTop (n₁ + n₂) (twoM G) ≤ a) →
        t.mem a = s.mem a) →
      let pot := ∑ i : Fin numT, if ic.1 ≤ i.1 then
        let ci := t.mem (touchedBase (n₁ + n₂) (twoM G) + i.1)
        t.mem (splitBase (n₁ + n₂) (twoM G) + ci) - t.mem (startBase (n₁ + n₂) (twoM G) + ci)
      else 0
      let r2 := (Memory.spec 0).clientResult t (iterate splitStep (n₁ + n₂, twoM G) m ic)
      let t2 := (Memory.spec 0).clientState t (iterate splitStep (n₁ + n₂, twoM G) m ic)
      memoryCost (iterate splitStep (n₁ + n₂, twoM G) m ic) t ≤ 10 * m + 2 * pot ∧
      SplitInv G k x numCls numT numT r2.2 t2 ∧
      (∀ a, (a < initFrontier (n₁ + n₂) (twoM G) ∨ cisTop (n₁ + n₂) (twoM G) ≤ a) →
        t2.mem a = s.mem a) := by
    intro m
    induction m with
    | zero =>
      intro ic t hsum hsp hfr
      have hic : ic.1 = numT := by omega
      exact ⟨by simp [iterate], hic ▸ hsp, hfr⟩
    | succ m ih =>
      intro ⟨idx, curCls⟩ t hsum hsp hfr
      obtain ⟨hc1, hr1, hsp1, hfr1, hpot_eq⟩ := splitStep_spec_and_cost G x (by omega) hsp
      have hsp_step :
          SplitInv G k x numCls numT
            ((Memory.spec 0).clientResult t (splitStep ((n₁ + n₂, twoM G), (idx, curCls)))).1
            ((Memory.spec 0).clientResult t (splitStep ((n₁ + n₂, twoM G), (idx, curCls)))).2
            ((Memory.spec 0).clientState t (splitStep ((n₁ + n₂, twoM G), (idx, curCls)))) := by
        rw [hr1]; exact hsp1
      obtain ⟨hcm, hspm, hfrm⟩ :=
        ih _ _ (by rw [hr1]; omega) hsp_step (fun a ha => (hfr1 a ha).trans (hfr a ha))
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [iterate]
        rw [memoryCost_bind']
        rw [hr1] at hcm
        dsimp only at hc1 hcm hpot_eq ⊢
        omega
      · dsimp only [iterate]; rw [clientResult_bind, clientState_bind]; exact hspm
      · dsimp only [iterate]; rw [clientState_bind]; exact hfrm
  obtain ⟨hcost2, hsp_end, hfr2⟩ :=
    hpass2 numT (0, numCls) s1 (Nat.zero_add _) hsplit0 hfr1
  set r2 := (Memory.spec 0).clientResult s1 (iterate splitStep (n₁ + n₂, twoM G) numT (0, numCls))
  set s2 := (Memory.spec 0).clientState s1 (iterate splitStep (n₁ + n₂, twoM G) numT (0, numCls))
  have hrun : res = (x.1 + 1, r2.2) ∧ s' = s2 ∧
      memoryCost (pivotStep ((n₁ + n₂, twoM G), (x.1, numCls))) s ≤ 2 + 24 * deg := by
    obtain ⟨h1, h2, h3⟩ := pivotStep_eval hoffLo hoffHi hoff_le hdeg_eq hnumT_le_n
    have hpot0 := hsplit0.rem_work_le
    dsimp only [s1, numT, r1] at *
    exact ⟨h1, h2, by rw [h3]; omega⟩
  obtain ⟨hres_eq, hs'_eq, hcost⟩ := hrun
  refine ⟨hcost, by rw [hres_eq], ?_, fun a ha => by rw [hs'_eq]; exact hfr2 a ha⟩
  rw [hres_eq, hs'_eq]
  refine
    { csr := hsp_end.csr
      numCls_pos := le_trans hsp_end.numCls₀_pos hsp_end.numCls₀_le
      numCls_le := hsp_end.curCls_le
      perm_lt := hsp_end.perm_lt
      pos_lt := hsp_end.pos_lt
      pos_perm := hsp_end.pos_perm
      perm_pos := hsp_end.perm_pos
      interval_bounds := hsp_end.interval_bounds
      interval_sum := hsp_end.interval_sum
      split_eq_start := fun c hc => hsp_end.split_done c hc fun _ h1 h2 => by omega
      pos_mem_interval := hsp_end.pos_mem_interval
      cls_of_interval := hsp_end.cls_of_interval
      refines := fun u v => by
        rw [hsp_end.refines_split u v]
        constructor
        · rintro ⟨hprev, hx_iff⟩ p hp
          by_cases hpx : p.1 = x.1
          · have hpeq : p = x := Fin.ext hpx
            subst hpeq
            exact hx_iff fun _ h1 h2 => by omega
          · exact hprev p (by omega)
        · intro hall
          exact ⟨fun p hp => hall p (by omega), fun _ => hall x (Nat.lt_succ_self _)⟩ }

/-- **Main Partition-Refinement Specification and Linear Cost Bound**: on any `CSRLoaded G k s`
state, `partRefineProg (n₁ + n₂, twoM G)` computes the exact CIS partition of `G` in at most
`30 * (n₁ + n₂ + twoM G + 1)` memory operations without modifying input memory or addresses
`≥ cisTop`. -/
theorem partRefineProg_spec_and_cost {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] {k : ℕ} {s : Memory.State} (hcsr : CSRLoaded G k s) :
    let numCls := (Memory.spec 0).clientResult s (partRefineProg (n₁ + n₂, twoM G))
    let s' := (Memory.spec 0).clientState s (partRefineProg (n₁ + n₂, twoM G))
    memoryCost (partRefineProg (n₁ + n₂, twoM G)) s ≤ 30 * (n₁ + n₂ + twoM G + 1) ∧
    (n₁ + n₂ = 0 → numCls = 0 ∧ s' = s) ∧
    (0 < n₁ + n₂ → PartInv G k (n₁ + n₂) numCls s') ∧
    (∀ a, (a < initFrontier (n₁ + n₂) (twoM G) ∨ cisTop (n₁ + n₂) (twoM G) ≤ a) →
      s'.mem a = s.mem a) := by
  intro numCls s'
  by_cases hn : n₁ + n₂ = 0
  · obtain ⟨h1, h2, h3⟩ := partRefineProg_zero_eval (twoM G) s
    refine ⟨?_, fun _ => ?_, fun h => by omega, fun _ _ => ?_⟩
    · rw [hn, h3]; omega
    · dsimp only [numCls, s']; rw [hn]; exact ⟨h1, h2⟩
    · dsimp only [s']; rw [hn, h2]
  · have hn_pos : 0 < n₁ + n₂ := Nat.pos_of_ne_zero hn
    set s1 := (Memory.spec 0).clientState s (iotaRange (permBase (n₁ + n₂) (twoM G), n₁ + n₂))
    have hs1 := iotaRange_spec (permBase (n₁ + n₂) (twoM G)) (n₁ + n₂) s
    set s2 := (Memory.spec 0).clientState s1 (iotaRange (posBase (n₁ + n₂) (twoM G), n₁ + n₂))
    have hs2 := iotaRange_spec (posBase (n₁ + n₂) (twoM G)) (n₁ + n₂) s1
    set s3 := (Memory.spec 0).clientState s2 (fillRange ((clsBase (n₁ + n₂) (twoM G), 0), n₁ + n₂))
    have hs3 := fillRange_spec (clsBase (n₁ + n₂) (twoM G)) 0 (n₁ + n₂) s2
    let m6 : ℕ → ℕ :=
      Function.update
        (Function.update
          (Function.update s3.mem (startBase (n₁ + n₂) (twoM G)) 0)
          (endBase (n₁ + n₂) (twoM G)) (n₁ + n₂))
        (splitBase (n₁ + n₂) (twoM G)) 0
    let s6 : Memory.State := ⟨m6, s3.frontier⟩
    have hs6_out : ∀ a, (a < initFrontier (n₁ + n₂) (twoM G) ∨ cisTop (n₁ + n₂) (twoM G) ≤ a) →
        s6.mem a = s.mem a := by
      intro a ha
      dsimp only [s6, m6]
      rw [upd_ne' (by simp only [cisTop_offset, splitBase_offset] at ha ⊢; omega),
        upd_ne' (by simp only [cisTop_offset, endBase_offset] at ha ⊢; omega),
        upd_ne' (by simp only [cisTop_offset, startBase_offset] at ha ⊢; omega),
        hs3.2 a (by simp only [cisTop_offset, clsBase_offset] at ha ⊢; omega),
        hs2.2 a (by simp only [cisTop_offset, posBase_offset] at ha ⊢; omega),
        hs1.2 a (by simp only [cisTop_offset, permBase_offset] at ha ⊢; omega)]
    have hs6_perm : ∀ i < n₁ + n₂, s6.mem (permBase (n₁ + n₂) (twoM G) + i) = i := fun i hi => by
      dsimp only [s6, m6]
      rw [upd_ne' (by simp only [permBase_offset, splitBase_offset]; omega),
        upd_ne' (by simp only [permBase_offset, endBase_offset]; omega),
        upd_ne' (by simp only [permBase_offset, startBase_offset]; omega),
        hs3.2 _ (Or.inl (by simp only [permBase_offset, clsBase_offset]; omega)),
        hs2.2 _ (Or.inl (by simp only [permBase_offset, posBase_offset]; omega)),
        hs1.1 i hi]
    have hs6_pos : ∀ i < n₁ + n₂, s6.mem (posBase (n₁ + n₂) (twoM G) + i) = i := fun i hi => by
      dsimp only [s6, m6]
      rw [upd_ne' (by simp only [posBase_offset, splitBase_offset]; omega),
        upd_ne' (by simp only [posBase_offset, endBase_offset]; omega),
        upd_ne' (by simp only [posBase_offset, startBase_offset]; omega),
        hs3.2 _ (Or.inl (by simp only [posBase_offset, clsBase_offset]; omega)),
        hs2.1 i hi]
    have hs6_cls : ∀ i < n₁ + n₂, s6.mem (clsBase (n₁ + n₂) (twoM G) + i) = 0 := fun i hi => by
      dsimp only [s6, m6]
      rw [upd_ne' (by simp only [clsBase_offset, splitBase_offset]; omega),
        upd_ne' (by simp only [clsBase_offset, endBase_offset]; omega),
        upd_ne' (by simp only [clsBase_offset, startBase_offset]; omega),
        hs3.1 i hi]
    have hs6_st0 : s6.mem (startBase (n₁ + n₂) (twoM G) + 0) = 0 := by
      dsimp only [s6, m6]
      rw [Nat.add_zero, upd_ne' (by simp only [startBase_offset, splitBase_offset]; omega),
        upd_ne' (by simp only [startBase_offset, endBase_offset]; omega)]; simp
    have hs6_en0 : s6.mem (endBase (n₁ + n₂) (twoM G) + 0) = n₁ + n₂ := by
      dsimp only [s6, m6]
      rw [Nat.add_zero, upd_ne' (by simp only [endBase_offset, splitBase_offset]; omega)]; simp
    have hs6_sp0 : s6.mem (splitBase (n₁ + n₂) (twoM G) + 0) = 0 := by
      dsimp only [s6, m6]; rw [Nat.add_zero]; simp
    have hpart0 : PartInv G k 0 1 s6 :=
      { csr := csrLoaded_of_agree hcsr fun a ha => hs6_out a (Or.inl ha)
        numCls_pos := le_rfl
        numCls_le := hn_pos
        perm_lt := fun i hi => by rw [hs6_perm i hi]; exact hi
        pos_lt := fun v hv => by rw [hs6_pos v hv]; exact hv
        pos_perm := fun i hi => by rw [hs6_perm i hi, hs6_pos i hi]
        perm_pos := fun v hv => by rw [hs6_pos v hv, hs6_perm v hv]
        interval_bounds := fun c hc => by
          have hc0 : c = 0 := by omega
          subst hc0; rw [hs6_st0, hs6_en0]; exact ⟨hn_pos, le_rfl⟩
        interval_sum := by
          simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
            Fin.val_zero]
          rw [hs6_en0, hs6_st0, Nat.sub_zero]
        split_eq_start := fun c hc => by
          have hc0 : c = 0 := by omega
          subst hc0; rw [hs6_sp0, hs6_st0]
        pos_mem_interval := fun v hv => by
          dsimp only
          rw [hs6_cls v hv, hs6_st0, hs6_en0, hs6_pos v hv]
          exact ⟨Nat.zero_lt_one, Nat.zero_le _, hv⟩
        cls_of_interval := fun c hc i _ hhi => by
          have hc0 : c = 0 := by omega
          subst hc0
          rw [hs6_en0] at hhi
          rw [hs6_perm i hhi, hs6_cls i hhi]
        refines := fun u v => by
          rw [hs6_cls u.1 u.2, hs6_cls v.1 v.2]
          exact iff_of_true rfl fun p hp => absurd hp (Nat.not_lt_zero _) }
    have hloop : ∀ m xc t, xc.1 + m = n₁ + n₂ → PartInv G k xc.1 xc.2 t →
        (∀ a, (a < initFrontier (n₁ + n₂) (twoM G) ∨ cisTop (n₁ + n₂) (twoM G) ≤ a) →
          t.mem a = s.mem a) →
        let r := (Memory.spec 0).clientResult t (iterate pivotStep (n₁ + n₂, twoM G) m xc)
        let t' := (Memory.spec 0).clientState t (iterate pivotStep (n₁ + n₂, twoM G) m xc)
        memoryCost (iterate pivotStep (n₁ + n₂, twoM G) m xc) t ≤
          2 * m + 24 * (twoM G - csrOff G xc.1) ∧
        PartInv G k (n₁ + n₂) r.2 t' ∧
        (∀ a, (a < initFrontier (n₁ + n₂) (twoM G) ∨ cisTop (n₁ + n₂) (twoM G) ≤ a) →
          t'.mem a = s.mem a) := by
      intro m
      induction m with
      | zero =>
        intro xc t hsum hp hfr
        have hxc : xc.1 = n₁ + n₂ := by omega
        exact ⟨by simp [iterate], hxc ▸ hp, hfr⟩
      | succ m ih =>
        intro ⟨x0, curCls⟩ t hsum hp hfr
        have hlt : x0 < n₁ + n₂ := by omega
        obtain ⟨hc1, hr1, hp1, hfr1⟩ := pivotStep_spec_and_cost G ⟨x0, hlt⟩ hp
        dsimp only at hc1 hr1 hp1 hfr1
        have hp_step :
            PartInv G k
              ((Memory.spec 0).clientResult t (pivotStep ((n₁ + n₂, twoM G), (x0, curCls)))).1
              ((Memory.spec 0).clientResult t (pivotStep ((n₁ + n₂, twoM G), (x0, curCls)))).2
              ((Memory.spec 0).clientState t (pivotStep ((n₁ + n₂, twoM G), (x0, curCls)))) := by
          rw [hr1]; exact hp1
        obtain ⟨hcm, hpm, hfrm⟩ :=
          ih _ _ (by rw [hr1]; omega) hp_step (fun a ha => (hfr1 a ha).trans (hfr a ha))
        have hoff_step : csrOff G (x0 + 1) = csrOff G x0 + (adjList G ⟨x0, hlt⟩).length :=
          csrOff_succ G hlt
        have hoff_le : csrOff G (x0 + 1) ≤ twoM G := by
          have := csrOff_mono G (show x0 + 1 ≤ n₁ + n₂ by omega); rwa [csrOff_end] at this
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [iterate]
          rw [memoryCost_bind']
          rw [hr1] at hcm
          omega
        · dsimp only [iterate]; rw [clientResult_bind, clientState_bind]; exact hpm
        · dsimp only [iterate]; rw [clientState_bind]; exact hfrm
    obtain ⟨hcost_loop, hpart_end, hfr_end⟩ :=
      hloop (n₁ + n₂) (0, 1) s6 (Nat.zero_add _) hpart0 hs6_out
    have hrun : numCls =
          ((Memory.spec 0).clientResult s6 (iterate pivotStep (n₁ + n₂, twoM G) (n₁ +
            n₂) (0, 1))).2 ∧
        s' = (Memory.spec 0).clientState s6
          (iterate pivotStep (n₁ + n₂, twoM G) (n₁ + n₂) (0, 1)) ∧
        memoryCost (partRefineProg (n₁ + n₂, twoM G)) s ≤ 30 * (n₁ + n₂ + twoM G + 1) := by
      obtain ⟨h1, h2, h3⟩ := partRefineProg_pos_eval hn s
      have hc1 := memoryCost_iotaRange_le (permBase (n₁ + n₂) (twoM G), n₁ + n₂) s
      have hc2 := memoryCost_iotaRange_le (posBase (n₁ + n₂) (twoM G), n₁ + n₂) s1
      have hc3 := memoryCost_fillRange_le ((clsBase (n₁ + n₂) (twoM G), 0), n₁ + n₂) s2
      have hcsr0 : csrOff G 0 = 0 := csrOff_zero G
      rw [hcsr0, Nat.sub_zero] at hcost_loop
      dsimp only [s1, s2, s3, s6, m6] at hc2 hc3 hcost_loop
      exact ⟨h1, h2, by rw [h3]; omega⟩
    obtain ⟨hnum_eq, hs'_eq, hcost⟩ := hrun
    refine ⟨hcost, fun h => absurd h hn, fun _ => by rw [hnum_eq, hs'_eq]; exact hpart_end,
      fun a ha => by rw [hs'_eq]; exact hfr_end a ha⟩

/-- Corollary: after `partRefineProg`, `cls[u] = cls[v]` iff
`toCIS G (toSum u) = toCIS G (toSum v)`. -/
theorem partInv_cls_eq_iff_toCIS {n₁ n₂ k numCls : ℕ} {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)}
    [DecidableRel G.Adj] {s : Memory.State} (hinv : PartInv G k (n₁ + n₂) numCls s)
    (u v : Fin (n₁ + n₂)) :
    s.mem (clsBase (n₁ + n₂) (twoM G) + u.1) = s.mem (clsBase (n₁ + n₂) (twoM G) + v.1) ↔
      toCIS G (toSum u) = toCIS G (toSum v) := by
  rw [hinv.refines u v, toCIS_eq_iff]
  constructor
  · intro h
    ext z
    simp only [SimpleGraph.mem_neighborSet]
    have hp := h (ofSum z) (ofSum z).2
    rw [toSum_ofSum, G.adj_comm, G.adj_comm (v := toSum v)] at hp
    exact hp
  · intro h p _
    have hz := Set.ext_iff.mp h (toSum p)
    simp only [SimpleGraph.mem_neighborSet] at hz
    rw [G.adj_comm, G.adj_comm (u := toSum p)]
    exact hz

end Papers.arxiv_2505_05213
