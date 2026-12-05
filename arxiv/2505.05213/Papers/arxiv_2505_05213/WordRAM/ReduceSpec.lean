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

public import Papers.arxiv_2505_05213.WordRAM.ReduceProg
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Correctness and Linear Cost Bound for `reduceProg` (`arXiv:2505.05213`)

This module proves `reduceProg_spec_and_cost`: on any `CSRLoaded G k s` state, `reduceProg`
establishes `ReduceInv G k kCap res.1 res.2 s'` (on nonempty graphs) in at most
`50 * (n₁ + n₂ + twoM G + 1)` memory queries without modifying input memory or addresses
`≥ cisTop`.
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-- Complete correctness and linear cost bound for `reduceProg`. -/
theorem reduceProg_spec_and_cost {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] {k kCap : ℕ} {s : Memory.State} (hcsr : CSRLoaded G k s) :
    let res := (Memory.spec 0).clientResult s (reduceProg ((n₁ + n₂, twoM G), kCap))
    let s' := (Memory.spec 0).clientState s (reduceProg ((n₁ + n₂, twoM G), kCap))
    memoryCost (reduceProg ((n₁ + n₂, twoM G), kCap)) s ≤ 50 * (n₁ + n₂ + twoM G + 1) ∧
    (n₁ + n₂ = 0 → res = (0, 0) ∧ s' = s) ∧
    (0 < n₁ + n₂ → ReduceInv G k kCap res.1 res.2 s') ∧
    (∀ a, (a < initFrontier (n₁ + n₂) (twoM G) ∨ cisTop (n₁ + n₂) (twoM G) ≤ a) →
      s'.mem a = s.mem a) := by
  intro res s'
  obtain ⟨hc0, hzero0, hpart0, hfr0⟩ := partRefineProg_spec_and_cost G hcsr
  set numCls := (Memory.spec 0).clientResult s (partRefineProg (n₁ + n₂, twoM G))
  set s0 := (Memory.spec 0).clientState s (partRefineProg (n₁ + n₂, twoM G))
  by_cases hn : n₁ + n₂ = 0
  · obtain ⟨hnum0, hs0_eq⟩ := hzero0 hn
    have hcond : n₁ + n₂ = 0 ∨ numCls > n₁ + n₂ := Or.inl hn
    obtain ⟨h1, h2, h3⟩ := reduceProg_skip_eval (kCap := kCap) hcond
    refine ⟨by rw [h3]; omega, fun _ => ⟨h1, h2.trans hs0_eq⟩, fun h => by omega,
      fun a _ => by dsimp only [s']; rw [h2]; exact congrArg (fun u => u.mem a) hs0_eq⟩
  · have hn_pos : 0 < n₁ + n₂ := Nat.pos_of_ne_zero hn
    have hp0 : PartInv G k (n₁ + n₂) numCls s0 := hpart0 hn_pos
    have hnot_skip : ¬(n₁ + n₂ = 0 ∨ numCls > n₁ + n₂) := by
      have := hp0.numCls_le; omega
    -- Phase 1: `qDegClassStep` loop computes `qDeg[c]` and `firstNbr[c]` for all `c < numCls`
    let QDegSpec (c : ℕ) (hc : c < numCls) (t : Memory.State) : Prop :=
      let rep := repOfClass hp0 hc
      t.mem (qDegBase (n₁ + n₂) (twoM G) + c) ≤ 2 ∧
      (t.mem (qDegBase (n₁ + n₂) (twoM G) + c) = 0 ↔
        isIsolatedCIS G (toCIS G (toSum rep))) ∧
      (t.mem (qDegBase (n₁ + n₂) (twoM G) + c) = 1 →
        let nb := t.mem (firstNbrBase (n₁ + n₂) (twoM G) + c)
        ∃ hnb : nb < numCls,
          (cisQuotient G).Adj (toCIS G (toSum rep)) (toCIS G (toSum (repOfClass hp0 hnb))) ∧
          ∀ d : CIS G, (cisQuotient G).Adj (toCIS G (toSum rep)) d →
            d = toCIS G (toSum (repOfClass hp0 hnb))) ∧
      (t.mem (qDegBase (n₁ + n₂) (twoM G) + c) = 2 →
        ∃ d₁ d₂ : CIS G, (cisQuotient G).Adj (toCIS G (toSum rep)) d₁ ∧
          (cisQuotient G).Adj (toCIS G (toSum rep)) d₂ ∧ d₁ ≠ d₂)
    have hqstep : ∀ (c : ℕ) (hc : c < numCls) (t : Memory.State),
        (∀ a < qDegBase (n₁ + n₂) (twoM G), t.mem a = s0.mem a) →
        (∀ a, cisTop (n₁ + n₂) (twoM G) ≤ a → t.mem a = s0.mem a) →
        let t' := (Memory.spec 0).clientState t (qDegClassStep ((n₁ + n₂, twoM G), c))
        let rep := repOfClass hp0 hc
        memoryCost (qDegClassStep ((n₁ + n₂, twoM G), c)) t ≤ 6 + 2 * (adjList G rep).length ∧
        (∀ a, a ≠ qDegBase (n₁ + n₂) (twoM G) + c → a ≠ firstNbrBase (n₁ + n₂) (twoM G) + c →
          t'.mem a = t.mem a) ∧
        QDegSpec c hc t' := by
      intro c hc t hlo hhi t' rep
      have hpt : PartInv G k (n₁ + n₂) numCls t :=
        partInv_of_agree hp0 fun a ha => hlo a (by
          simp only [touchedBase_offset, qDegBase_offset] at ha ⊢; omega)
      have hc_n : c < n₁ + n₂ := lt_of_lt_of_le hc hp0.numCls_le
      have hst_eq : t.mem (startBase (n₁ + n₂) (twoM G) + c) =
          s0.mem (startBase (n₁ + n₂) (twoM G) + c) :=
        hlo _ (by simp only [startBase_offset, qDegBase_offset]; omega)
      have hst_lt : s0.mem (startBase (n₁ + n₂) (twoM G) + c) < n₁ + n₂ :=
        lt_of_lt_of_le (hp0.interval_bounds c hc).1 (hp0.interval_bounds c hc).2
      have hrep_eq : t.mem (permBase (n₁ + n₂) (twoM G) +
          s0.mem (startBase (n₁ + n₂) (twoM G) + c)) = rep.1 :=
        hlo _ (by rw [permBase_offset, qDegBase_offset]; omega)
      have hoffLo : t.mem (offBase + rep.1) = csrOff G rep.1 :=
        hpt.csr.2.2.2.2.1 rep.1 (Nat.le_of_lt rep.2)
      have hoffHi : t.mem (offBase + rep.1 + 1) = csrOff G rep.1 + (adjList G rep).length := by
        rw [Nat.add_assoc, hpt.csr.2.2.2.2.1 (rep.1 + 1) rep.2, csrOff_succ G rep.2]
      have hoff_le : csrOff G rep.1 ≤ csrOff G rep.1 + (adjList G rep).length ∧
          csrOff G rep.1 + (adjList G rep).length ≤ twoM G :=
        ⟨Nat.le_add_right _ _, csrOff_add_deg_le G rep⟩
      have hdeg_eq : csrOff G rep.1 + (adjList G rep).length - csrOff G rep.1 =
          (adjList G rep).length := Nat.add_sub_cancel_left _ _
      obtain ⟨hscan_c, hscan_ro, hdeg_le, hfn_lt, h0, h1, h2⟩ := qDegScanLoop_spec hpt rep
      set sr := (Memory.spec 0).clientResult t
        (iterate qDegScanStep ((n₁ +
          n₂, twoM G), csrOff G rep.1) (adjList G rep).length (0, (0, 0)))
      have hrun : t'.mem = Function.update (Function.update t.mem
            (qDegBase (n₁ + n₂) (twoM G) + c) sr.2.1)
            (firstNbrBase (n₁ + n₂) (twoM G) + c) sr.2.2 ∧
          memoryCost (qDegClassStep ((n₁ + n₂, twoM G), c)) t ≤ 6 + 2 * (adjList G rep).length := by
        obtain ⟨hm, hc_eq⟩ := qDegClassStep_eval hst_eq hst_lt hrep_eq rep.2 hoffLo hoffHi
          hoff_le hdeg_eq hscan_ro hdeg_le hfn_lt
        exact ⟨hm, by rw [hc_eq]; omega⟩
      obtain ⟨hmem_eq, hcost⟩ := hrun
      have hqd_val : t'.mem (qDegBase (n₁ + n₂) (twoM G) + c) = sr.2.1 := by
        rw [hmem_eq, Function.update_of_ne (by
          simp only [qDegBase_offset, firstNbrBase_offset]; omega),
          Function.update_self]
      have hfn_val : t'.mem (firstNbrBase (n₁ + n₂) (twoM G) + c) = sr.2.2 := by
        rw [hmem_eq, Function.update_self]
      have hcls_t : ∀ u : Fin (n₁ + n₂),
          t.mem (clsBase (n₁ + n₂) (twoM G) + u.1) = s0.mem (clsBase (n₁ + n₂) (twoM G) + u.1) :=
        fun u => hlo _ (by simp only [clsBase_offset, qDegBase_offset]; omega)
      refine ⟨hcost, fun a h1' h2' => by
          rw [hmem_eq, Function.update_of_ne h2', Function.update_of_ne h1'],
        hqd_val ▸ hdeg_le, ?_, ?_, ?_⟩
      · rw [hqd_val, h0]
        constructor
        · intro hnone d hd
          obtain ⟨z, rfl⟩ := Quotient.exists_rep d
          have hadj : G.Adj (toSum rep) z := hd
          have hmem : ofSum z ∈ adjList G rep := (mem_adjList_iff G rep (ofSum z)).mpr (by
            rwa [toSum_ofSum])
          exact hnone (ofSum z) hmem
        · intro hiso u hu
          have hadj : G.Adj (toSum rep) (toSum u) := (mem_adjList_iff G rep u).mp hu
          exact hiso (toCIS G (toSum u)) hadj
      · intro hq1
        rw [hqd_val] at hq1
        obtain ⟨hf_lt, ⟨u₀, hu₀, hcls_u₀⟩, hall⟩ := h1 hq1
        dsimp only
        rw [hfn_val]
        refine ⟨hf_lt, ?_, ?_⟩
        · have hadj : G.Adj (toSum rep) (toSum u₀) := (mem_adjList_iff G rep u₀).mp hu₀
          have hcis : toCIS G (toSum u₀) = toCIS G (toSum (repOfClass hp0 hf_lt)) := by
            rw [← partInv_cls_eq_iff_toCIS hp0, ← hcls_t u₀, hcls_u₀, cls_repOfClass hp0 hf_lt]
          rw [← hcis]; exact hadj
        · intro d hd
          obtain ⟨z, rfl⟩ := Quotient.exists_rep d
          have hmem : ofSum z ∈ adjList G rep := (mem_adjList_iff G rep (ofSum z)).mpr (by
            rwa [toSum_ofSum])
          have hcls_z := hall (ofSum z) hmem
          have hcis : toCIS G (toSum (ofSum z)) = toCIS G (toSum (repOfClass hp0 hf_lt)) := by
            rw [← partInv_cls_eq_iff_toCIS hp0, ← hcls_t (ofSum z), hcls_z,
              cls_repOfClass hp0 hf_lt]
          rwa [toSum_ofSum] at hcis
      · intro hq2
        rw [hqd_val] at hq2
        obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := h2 hq2
        refine ⟨toCIS G (toSum u₁), toCIS G (toSum u₂),
          (mem_adjList_iff G rep u₁).mp hu₁, (mem_adjList_iff G rep u₂).mp hu₂, ?_⟩
        intro heq
        exact hne ((partInv_cls_eq_iff_toCIS hpt u₁ u₂).mpr heq)
    have hqloop : ∀ m c t (hsum : c + m = numCls),
        (∀ a < qDegBase (n₁ + n₂) (twoM G), t.mem a = s0.mem a) →
        (∀ a, cisTop (n₁ + n₂) (twoM G) ≤ a → t.mem a = s0.mem a) →
        (∀ c' < c, ∀ hc' : c' < numCls, QDegSpec c' hc' t) →
        let t1 := (Memory.spec 0).clientState t (iterate qDegClassStep (n₁ + n₂, twoM G) m c)
        memoryCost (iterate qDegClassStep (n₁ + n₂, twoM G) m c) t ≤
          6 * m + 2 * ∑ j : Fin m,
            (adjList G (repOfClass hp0 (show c + j.1 < numCls by omega))).length ∧
        (∀ a < qDegBase (n₁ + n₂) (twoM G), t1.mem a = s0.mem a) ∧
        (∀ a, cisTop (n₁ + n₂) (twoM G) ≤ a → t1.mem a = s0.mem a) ∧
        (∀ c' (hc' : c' < numCls), QDegSpec c' hc' t1) := by
      intro m
      induction m with
      | zero =>
        intro c t hsum hlo hhi hdone
        exact ⟨by simp [iterate], hlo, hhi, fun c' hc' => hdone c' (by omega) hc'⟩
      | succ m ih =>
        intro c t hsum hlo hhi hdone
        have hc : c < numCls := by omega
        obtain ⟨hc1, hfr1, hqs1⟩ := hqstep c hc t hlo hhi
        have hr1 := clientResult_qDegClassStep ((n₁ + n₂, twoM G), c) t
        dsimp only at hr1
        set t' := (Memory.spec 0).clientState t (qDegClassStep ((n₁ + n₂, twoM G), c))
        have hlo' : ∀ a < qDegBase (n₁ + n₂) (twoM G), t'.mem a = s0.mem a := fun a ha =>
          (hfr1 a (by omega) (by
            simp only [qDegBase_offset, firstNbrBase_offset] at ha ⊢; omega)).trans (hlo a ha)
        have hhi' : ∀ a, cisTop (n₁ + n₂) (twoM G) ≤ a → t'.mem a = s0.mem a := fun a ha =>
          (hfr1 a (by
            have := hp0.numCls_le; simp only [qDegBase_offset, cisTop_offset] at ha ⊢; omega)
            (by
              have := hp0.numCls_le; simp only [firstNbrBase_offset, cisTop_offset] at ha ⊢
              omega)).trans
            (hhi a ha)
        have hdone' : ∀ c' < c + 1, ∀ hc' : c' < numCls, QDegSpec c' hc' t' := fun c' hlt hc' => by
          by_cases heq : c' = c
          · subst heq; exact hqs1
          · have hqeq : t'.mem (qDegBase (n₁ + n₂) (twoM G) + c') =
                t.mem (qDegBase (n₁ + n₂) (twoM G) + c') :=
              hfr1 _ (by omega) (by have := hp0.numCls_le; simp only [qDegBase_offset,
                firstNbrBase_offset]; omega)
            have hfeq : t'.mem (firstNbrBase (n₁ + n₂) (twoM G) + c') =
                t.mem (firstNbrBase (n₁ + n₂) (twoM G) + c') :=
              hfr1 _ (by
                have := hp0.numCls_le; simp only [qDegBase_offset, firstNbrBase_offset]
                omega) (by omega)
            obtain ⟨a1, a2, a3, a4⟩ := hdone c' (by omega) hc'
            refine ⟨hqeq ▸ a1, hqeq ▸ a2, fun h => ?_, hqeq ▸ a4⟩
            dsimp only; rw [hfeq]; exact a3 (hqeq ▸ h)
        obtain ⟨hcm, hlo_e, hhi_e, hdone_e⟩ := ih (c + 1) t' (by omega) hlo' hhi' hdone'
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [iterate]
          rw [memoryCost_bind', hr1, Fin.sum_univ_succ]
          have hsum_eq : ∑ j : Fin m,
              (adjList G (repOfClass hp0 (show c + 1 + j.1 < numCls by omega))).length =
              ∑ j : Fin m,
                (adjList G (repOfClass hp0 (show c + j.succ.1 < numCls by omega))).length :=
            Finset.sum_congr rfl fun j _ => by
              congr 2; ext; simp only [repOfClass_val]; congr 3; simp [Fin.val_succ]; omega
          have hzero_eq : repOfClass hp0 (show c + (0 : Fin (m + 1)).1 < numCls by omega) =
              repOfClass hp0 hc := by ext; simp only [repOfClass_val]; congr 3
          rw [hzero_eq, ← hsum_eq]
          dsimp only [t'] at hcm
          omega
        · dsimp only [iterate]; rw [clientState_bind, hr1]; exact hlo_e
        · dsimp only [iterate]; rw [clientState_bind, hr1]; exact hhi_e
        · dsimp only [iterate]; rw [clientState_bind, hr1]; exact hdone_e
    obtain ⟨hcost1_raw, hs1_lo, hs1_hi, hqdeg⟩ :=
      hqloop numCls 0 s0 (Nat.zero_add _) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ h => absurd h (Nat.not_lt_zero _))
    set s1 := (Memory.spec 0).clientState s0 (iterate qDegClassStep (n₁ + n₂, twoM G) numCls 0)
    have hsum_deg_le : (∑ j : Fin numCls,
        (adjList G (repOfClass hp0 (show 0 + j.1 < numCls by omega))).length) ≤ twoM G := by
      let f : Fin numCls → Fin (n₁ + n₂) := fun j => repOfClass hp0 j.2
      have hinj : Function.Injective f := fun a b hab =>
        Fin.ext (repOfClass_inj hp0 a.2 b.2 hab)
      have hsimp : (∑ j : Fin numCls,
          (adjList G (repOfClass hp0 (show 0 + j.1 < numCls by omega))).length) =
          ∑ j : Fin numCls, (adjList G (f j)).length :=
        Finset.sum_congr rfl fun j _ => by
          congr 2; ext; dsimp only [f]; simp only [repOfClass_val]; congr 3; omega
      rw [hsimp, ← Finset.sum_image (f := fun v => (adjList G v).length) (g := f)
        (fun _ _ _ _ h => hinj h)]
      have htot : (∑ v : Fin (n₁ + n₂), (adjList G v).length) = twoM G :=
        (twoM_eq_sum_deg G).symm
      exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans htot.le
    have hcost1 : memoryCost (iterate qDegClassStep (n₁ + n₂, twoM G) numCls 0) s0 ≤
        6 * numCls + 2 * twoM G := by omega
    -- Phase 2: `rr1Step` marks `keepCls[c]` and counts `remCls`
    let KeepClsSpec (c : ℕ) (hc : c < numCls) (t : Memory.State) : Prop :=
      (t.mem (keepClsBase (n₁ + n₂) (twoM G) + c) = 0 ∨
        t.mem (keepClsBase (n₁ + n₂) (twoM G) + c) = 1) ∧
      (t.mem (keepClsBase (n₁ + n₂) (twoM G) + c) = 1 ↔
        survivesRule1 G (toCIS G (toSum (repOfClass hp0 hc))))
    have hrr1_loop : ∀ m cr t, cr.1 + m = numCls →
        (∀ a < keepClsBase (n₁ + n₂) (twoM G), t.mem a = s1.mem a) →
        (∀ a, cisTop (n₁ + n₂) (twoM G) ≤ a → t.mem a = s1.mem a) →
        (∀ c' < cr.1, ∀ hc' : c' < numCls, KeepClsSpec c' hc' t) →
        cr.2 = (Finset.univ.filter fun c' : Fin numCls =>
          c'.1 < cr.1 ∧ t.mem (keepClsBase (n₁ + n₂) (twoM G) + c'.1) = 1).card →
        let r2 := (Memory.spec 0).clientResult t (iterate rr1Step (n₁ + n₂, twoM G) m cr)
        let t2 := (Memory.spec 0).clientState t (iterate rr1Step (n₁ + n₂, twoM G) m cr)
        memoryCost (iterate rr1Step (n₁ + n₂, twoM G) m cr) t ≤ 4 * m ∧
        (∀ a < keepClsBase (n₁ + n₂) (twoM G), t2.mem a = s1.mem a) ∧
        (∀ a, cisTop (n₁ + n₂) (twoM G) ≤ a → t2.mem a = s1.mem a) ∧
        (∀ c' (hc' : c' < numCls), KeepClsSpec c' hc' t2) ∧
        r2.2 = (Finset.univ.filter fun c' : Fin numCls =>
          t2.mem (keepClsBase (n₁ + n₂) (twoM G) + c'.1) = 1).card := by
      intro m
      induction m with
      | zero =>
        intro cr t hsum hlo hhi hdone hcnt
        have hcr1 : cr.1 = numCls := by omega
        refine ⟨by simp [iterate], hlo, hhi, fun c' hc' => hdone c' (by omega) hc', ?_⟩
        change cr.2 = (Finset.univ.filter fun c' : Fin numCls =>
          t.mem (keepClsBase (n₁ + n₂) (twoM G) + c'.1) = 1).card
        rw [hcnt]; congr 1; ext c'; simp [hcr1]
      | succ m ih =>
        intro ⟨c, rem⟩ t hsum hlo hhi hdone hcnt
        have hc : c < numCls := by omega
        have hc_n : c < n₁ + n₂ := lt_of_lt_of_le hc hp0.numCls_le
        obtain ⟨hqd_le, hq0, hq1, hq2⟩ := hqdeg c hc
        have hqd_eq : t.mem (qDegBase (n₁ + n₂) (twoM G) + c) =
            s1.mem (qDegBase (n₁ + n₂) (twoM G) + c) :=
          hlo _ (by simp only [qDegBase_offset, keepClsBase_offset]; omega)
        set qd := s1.mem (qDegBase (n₁ + n₂) (twoM G) + c)
        set rep := repOfClass hp0 hc
        have hstep : ∃ bit : ℕ, (bit = 0 ∨ bit = 1) ∧
            (bit = 1 ↔ survivesRule1 G (toCIS G (toSum rep))) ∧
            memoryCost (rr1Step ((n₁ + n₂, twoM G), (c, rem))) t ≤ 4 ∧
            (Memory.spec 0).clientResult t (rr1Step ((n₁ + n₂, twoM G), (c, rem))) =
              (c + 1, rem + bit) ∧
            ((Memory.spec 0).clientState t (rr1Step ((n₁ + n₂, twoM G), (c, rem)))).mem =
              Function.update t.mem (keepClsBase (n₁ + n₂) (twoM G) + c) bit := by
          by_cases h0 : qd = 0
          · obtain ⟨hc0', hr0', hm0'⟩ := rr1Step_eval_zero (rem := rem) (hqd_eq.trans h0)
            exact ⟨0, Or.inl rfl, iff_of_false (by omega) (fun h => h.1 (hq0.mp h0)), hc0',
              by rwa [add_zero], hm0'⟩
          · by_cases h1 : qd = 1
            · obtain ⟨hnb_lt, hadj_nb, huniq_nb⟩ := hq1 h1
              set nb := s1.mem (firstNbrBase (n₁ + n₂) (twoM G) + c)
              have hnb_n : nb < n₁ + n₂ := lt_of_lt_of_le hnb_lt hp0.numCls_le
              have hnb_eq : t.mem (firstNbrBase (n₁ + n₂) (twoM G) + c) = nb :=
                hlo _ (by simp only [firstNbrBase_offset, keepClsBase_offset]; omega)
              have hnbd_eq : t.mem (qDegBase (n₁ + n₂) (twoM G) + nb) =
                  s1.mem (qDegBase (n₁ + n₂) (twoM G) + nb) :=
                hlo _ (by simp only [qDegBase_offset, keepClsBase_offset]; omega)
              obtain ⟨hnb_le, hnb0, hnb1, hnb2⟩ := hqdeg nb hnb_lt
              obtain ⟨hc1', hr1', hm1'⟩ := rr1Step_eval_one (rem := rem) (hqd_eq.trans h1)
                hnb_eq hnb_n
              by_cases hnb_d1 : s1.mem (qDegBase (n₁ + n₂) (twoM G) + nb) = 1
              · obtain ⟨hnb2_lt, hadj2, huniq2⟩ := hnb1 hnb_d1
                have hback : toCIS G (toSum (repOfClass hp0 hnb2_lt)) = toCIS G (toSum rep) :=
                  (huniq2 (toCIS G (toSum rep)) hadj_nb.symm).symm
                have hedge : isIsolatedEdgeCIS G (toCIS G (toSum rep)) :=
                  ⟨toCIS G (toSum (repOfClass hp0 hnb_lt)), hadj_nb, huniq_nb,
                    fun d hd => (huniq2 d hd).trans hback⟩
                have hbit0 : (if t.mem (qDegBase (n₁ + n₂) (twoM G) + nb) = 1 then 0 else 1) = 0 :=
                  ite_eq_left (hnbd_eq.trans hnb_d1)
                rw [hbit0] at hr1' hm1'
                exact ⟨0, Or.inl rfl, iff_of_false (by omega) (fun h => h.2 hedge),
                  hc1', hr1', hm1'⟩
              · have hnb_ne0 : s1.mem (qDegBase (n₁ + n₂) (twoM G) + nb) ≠ 0 := fun hz =>
                  hnb0.mp hz (toCIS G (toSum rep)) hadj_nb.symm
                have hnb_eq2 : s1.mem (qDegBase (n₁ + n₂) (twoM G) + nb) = 2 := by omega
                obtain ⟨d₁, d₂, hd₁, hd₂, hdne⟩ := hnb2 hnb_eq2
                have hsurv : survivesRule1 G (toCIS G (toSum rep)) := by
                  refine ⟨fun hiso => hiso _ hadj_nb, ?_⟩
                  rintro ⟨c', hcc', _, huniq2⟩
                  have heq := huniq_nb c' hcc'
                  subst heq
                  exact hdne ((huniq2 d₁ hd₁).trans (huniq2 d₂ hd₂).symm)
                have hbit1 : (if t.mem (qDegBase (n₁ + n₂) (twoM G) + nb) = 1 then 0 else 1) = 1 :=
                  ite_eq_right (by rw [hnbd_eq]; exact hnb_d1)
                rw [hbit1] at hr1' hm1'
                exact ⟨1, Or.inr rfl, iff_of_true rfl hsurv, hc1', hr1', hm1'⟩
            · have h2 : qd = 2 := by omega
              obtain ⟨d₁, d₂, hd₁, hd₂, hdne⟩ := hq2 h2
              have hsurv : survivesRule1 G (toCIS G (toSum rep)) :=
                ⟨fun hiso => hiso d₁ hd₁,
                  fun ⟨_, _, hu, _⟩ => hdne ((hu d₁ hd₁).trans (hu d₂ hd₂).symm)⟩
              obtain ⟨hc2', hr2', hm2'⟩ := rr1Step_eval_ge_two (rem := rem)
                (by rw [hqd_eq]; exact h0) (by rw [hqd_eq]; exact h1)
              exact ⟨1, Or.inr rfl, iff_of_true rfl hsurv, hc2', hr2', hm2'⟩
        obtain ⟨bit, hbit_val, hbit_iff, hc1, hr1, hmem1⟩ := hstep
        set t' := (Memory.spec 0).clientState t (rr1Step ((n₁ + n₂, twoM G), (c, rem)))
        have hlo' : ∀ a < keepClsBase (n₁ + n₂) (twoM G), t'.mem a = s1.mem a := fun a ha => by
          rw [hmem1, Function.update_of_ne (by omega)]; exact hlo a ha
        have hhi' : ∀ a, cisTop (n₁ + n₂) (twoM G) ≤ a → t'.mem a = s1.mem a := fun a ha => by
          rw [hmem1, Function.update_of_ne (by
            simp only [keepClsBase_offset, cisTop_offset] at ha ⊢; omega)]
          exact hhi a ha
        have hdone' : ∀ c' < c + 1, ∀ hc' : c' < numCls, KeepClsSpec c' hc' t' :=
          fun c' hlt hc' => by
            dsimp only [KeepClsSpec]
            by_cases heq : c' = c
            · subst heq; rw [hmem1, Function.update_self]; exact ⟨hbit_val, hbit_iff⟩
            · rw [hmem1, Function.update_of_ne (by omega)]; exact hdone c' (by omega) hc'
        have hcnt' : rem + bit = (Finset.univ.filter fun c' : Fin numCls =>
            c'.1 < c + 1 ∧ t'.mem (keepClsBase (n₁ + n₂) (twoM G) + c'.1) = 1).card := by
          have hsub : (Finset.univ.filter fun c' : Fin numCls =>
              c'.1 < c + 1 ∧ t'.mem (keepClsBase (n₁ + n₂) (twoM G) + c'.1) = 1) =
              (Finset.univ.filter fun c' : Fin numCls =>
                c'.1 < c ∧ t.mem (keepClsBase (n₁ + n₂) (twoM G) + c'.1) = 1) ∪
                (if bit = 1 then {⟨c, hc⟩} else ∅) := by
            ext c'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            by_cases hce : c'.1 = c
            · have hceq : c' = ⟨c, hc⟩ := Fin.ext hce
              subst hceq
              rw [hmem1, Function.update_self]
              rcases hbit_val with rfl | rfl <;> simp
            · have hcne : c' ≠ ⟨c, hc⟩ := fun h => hce (congrArg Fin.val h)
              rw [hmem1, Function.update_of_ne (by omega)]
              rcases hbit_val with rfl | rfl <;> simp [hcne] <;> omega
          rw [hsub, Finset.card_union_of_disjoint]
          · dsimp only at hcnt
            rw [hcnt]
            rcases hbit_val with rfl | rfl <;> simp
          · rcases hbit_val with rfl | rfl
            · simp
            · rw [ite_eq_left rfl, Finset.disjoint_singleton_right]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega
        obtain ⟨hcm, hlo_e, hhi_e, hdone_e, hcnt_e⟩ :=
          ih (c + 1, rem + bit) t' (by omega) hlo' hhi' hdone' hcnt'
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [iterate]; rw [memoryCost_bind', hr1, Nat.mul_succ]; dsimp only [t'] at hcm
          omega
        · dsimp only [iterate]; rw [clientState_bind, hr1]; exact hlo_e
        · dsimp only [iterate]; rw [clientState_bind, hr1]; exact hhi_e
        · dsimp only [iterate]; rw [clientState_bind, hr1]; exact hdone_e
        · dsimp only [iterate]
          have hst : (Memory.spec 0).clientState t (do
                let s' ← rr1Step ((n₁ + n₂, twoM G), c, rem)
                iterate rr1Step (n₁ + n₂, twoM G) m s') =
              (Memory.spec 0).clientState t'
                (iterate rr1Step (n₁ + n₂, twoM G) m (c + 1, rem + bit)) := by
            rw [clientState_bind, hr1]
          rw [clientResult_bind, hr1]
          exact hcnt_e.trans (congrArg Finset.card (by
            ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hst]))
    obtain ⟨hcost2, hs2_lo, hs2_hi, hkeepCls, hremCls⟩ :=
      hrr1_loop numCls (0, 0) s1 (Nat.zero_add _) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ h => absurd h (Nat.not_lt_zero _)) (by simp)
    set res1 := (Memory.spec 0).clientResult s1 (iterate rr1Step (n₁ + n₂, twoM G) numCls (0, 0))
    set s2 := (Memory.spec 0).clientState s1 (iterate rr1Step (n₁ + n₂, twoM G) numCls (0, 0))
    -- Phase 3: zero `keepVtx[0..n-1]`
    set s3 := (Memory.spec 0).clientState s2
      (fillRange ((keepVtxBase (n₁ + n₂) (twoM G), 0), n₁ + n₂))
    have hs3 := fillRange_spec (keepVtxBase (n₁ + n₂) (twoM G)) 0 (n₁ + n₂) s2
    have hcost3 := memoryCost_fillRange_le ((keepVtxBase (n₁ + n₂) (twoM G), 0), n₁ + n₂) s2
    -- Phase 4: `rr2Step` marks the first `min (en - st) (kCap + 1)` vertices of each kept class
    have hmark_loop : ∀ (st len : ℕ) (t : Memory.State), st + len ≤ n₁ + n₂ →
        (∀ a < keepVtxBase (n₁ + n₂) (twoM G), t.mem a = s2.mem a) →
        let t' := (Memory.spec 0).clientState t
          (iterate markKeepVtxStep ((n₁ + n₂, twoM G), st) len 0)
        memoryCost (iterate markKeepVtxStep ((n₁ + n₂, twoM G), st) len 0) t ≤ 2 * len ∧
        (∀ a, (a < keepVtxBase (n₁ + n₂) (twoM G) ∨
          keepVtxBase (n₁ + n₂) (twoM G) + (n₁ + n₂) ≤ a) → t'.mem a = t.mem a) ∧
        (∀ v < n₁ + n₂, t'.mem (keepVtxBase (n₁ + n₂) (twoM G) + v) =
          if st ≤ s0.mem (posBase (n₁ + n₂) (twoM G) + v) ∧
              s0.mem (posBase (n₁ + n₂) (twoM G) + v) < st + len then 1
          else t.mem (keepVtxBase (n₁ + n₂) (twoM G) + v)) := by
      intro st len t hlen ht_lo t'
      have hcost_m : memoryCost (iterate markKeepVtxStep ((n₁ + n₂, twoM G), st) len 0) t ≤
          2 * len :=
        memoryCost_iterate_le_of markKeepVtxStep 2 _
          (fun _ u => memoryCost_markKeepVtxStep_le _ u) len 0 t
      have hinv_m := iterate_invariant_of markKeepVtxStep ((n₁ + n₂, twoM G), st)
        (fun rem (j : ℕ) u => j + rem = len ∧
          (∀ a, (a < keepVtxBase (n₁ + n₂) (twoM G) ∨
            keepVtxBase (n₁ + n₂) (twoM G) + (n₁ + n₂) ≤ a) → u.mem a = t.mem a) ∧
          (∀ v < n₁ + n₂, u.mem (keepVtxBase (n₁ + n₂) (twoM G) + v) =
            if st ≤ s0.mem (posBase (n₁ + n₂) (twoM G) + v) ∧
                s0.mem (posBase (n₁ + n₂) (twoM G) + v) < st + j then 1
            else t.mem (keepVtxBase (n₁ + n₂) (twoM G) + v)))
        (fun rem j u ⟨hsum, hout, hkv⟩ => by
          have hstj : st + j < n₁ + n₂ := by omega
          have hperm_eq : u.mem (permBase (n₁ + n₂) (twoM G) + st + j) =
              s0.mem (permBase (n₁ + n₂) (twoM G) + (st + j)) := by
            rw [Nat.add_assoc, hout _ (Or.inl (by
              simp only [permBase_offset, keepVtxBase_offset]; omega)),
              ht_lo _ (by simp only [permBase_offset, keepVtxBase_offset]; omega),
              hs2_lo _ (by simp only [permBase_offset, keepClsBase_offset]; omega),
              hs1_lo _ (by simp only [permBase_offset, qDegBase_offset]; omega)]
          set v0 := s0.mem (permBase (n₁ + n₂) (twoM G) + (st + j))
          have hv0_lt : v0 < n₁ + n₂ := hp0.perm_lt (st + j) hstj
          have hpos_v0 : s0.mem (posBase (n₁ + n₂) (twoM G) + v0) = st + j :=
            hp0.pos_perm (st + j) hstj
          have hres_m : (Memory.spec 0).clientResult u
              (markKeepVtxStep (((n₁ + n₂, twoM G), st), j)) = j + 1 :=
            clientResult_markKeepVtxStep _ u
          have hst_m : ((Memory.spec 0).clientState u
              (markKeepVtxStep (((n₁ + n₂, twoM G), st), j))).mem =
              Function.update u.mem (keepVtxBase (n₁ + n₂) (twoM G) + v0) 1 :=
            clientState_markKeepVtxStep_lt hperm_eq hv0_lt
          rw [hres_m]
          refine ⟨by omega, fun a ha => by
              rw [hst_m, Function.update_of_ne (by omega)]; exact hout a ha, fun v hv => ?_⟩
          rw [hst_m]
          by_cases hvv : v = v0
          · subst hvv; rw [Function.update_self, hpos_v0, ite_eq_left (by omega)]
          · rw [Function.update_of_ne (by omega), hkv v hv]
            have hne_pos : s0.mem (posBase (n₁ + n₂) (twoM G) + v) ≠ st + j := fun h =>
              hvv (by rw [← hp0.perm_pos v hv, h])
            have hiff : (st ≤ s0.mem (posBase (n₁ + n₂) (twoM G) + v) ∧
                s0.mem (posBase (n₁ + n₂) (twoM G) + v) < st + j) ↔
                (st ≤ s0.mem (posBase (n₁ + n₂) (twoM G) + v) ∧
                s0.mem (posBase (n₁ + n₂) (twoM G) + v) < st + (j + 1)) := by omega
            by_cases hcond : st ≤ s0.mem (posBase (n₁ + n₂) (twoM G) + v) ∧
                s0.mem (posBase (n₁ + n₂) (twoM G) + v) < st + j
            · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
            · rw [ite_eq_right hcond, ite_eq_right (mt hiff.mpr hcond)])
        (n := len) (a := 0) (s := t)
        ⟨Nat.zero_add _, fun _ _ => rfl, fun v _ => by rw [ite_eq_right (by omega)]⟩
      exact ⟨hcost_m, hinv_m.2.1, fun v hv => by
        have h := hinv_m.2.2 v hv
        rwa [show (Memory.spec 0).clientResult t
          (iterate markKeepVtxStep ((n₁ + n₂, twoM G), st) len 0) = len by omega] at h⟩
    have hrr2_loop : ∀ m c t, c + m = numCls →
        (∀ a < keepVtxBase (n₁ + n₂) (twoM G), t.mem a = s2.mem a) →
        (∀ a, cisTop (n₁ + n₂) (twoM G) ≤ a → t.mem a = s2.mem a) →
        (∀ v < n₁ + n₂,
          let cv := s0.mem (clsBase (n₁ + n₂) (twoM G) + v)
          t.mem (keepVtxBase (n₁ + n₂) (twoM G) + v) =
            if cv < c ∧ s2.mem (keepClsBase (n₁ + n₂) (twoM G) + cv) = 1 ∧
                s0.mem (posBase (n₁ + n₂) (twoM G) + v) <
                  s0.mem (startBase (n₁ + n₂) (twoM G) + cv) +
                    min (s0.mem (endBase (n₁ + n₂) (twoM G) + cv) -
                      s0.mem (startBase (n₁ + n₂) (twoM G) + cv)) (kCap + 1)
            then 1 else 0) →
        let t4 := (Memory.spec 0).clientState t
          (iterate rr2Step ((n₁ + n₂, twoM G), kCap) m c)
        memoryCost (iterate rr2Step ((n₁ + n₂, twoM G), kCap) m c) t ≤
          3 * m + 2 * ∑ j : Fin m,
            (s0.mem (endBase (n₁ + n₂) (twoM G) + (c + j.1)) -
              s0.mem (startBase (n₁ + n₂) (twoM G) + (c + j.1))) ∧
        (∀ a < keepVtxBase (n₁ + n₂) (twoM G), t4.mem a = s2.mem a) ∧
        (∀ a, cisTop (n₁ + n₂) (twoM G) ≤ a → t4.mem a = s2.mem a) ∧
        (∀ v < n₁ + n₂,
          let cv := s0.mem (clsBase (n₁ + n₂) (twoM G) + v)
          t4.mem (keepVtxBase (n₁ + n₂) (twoM G) + v) =
            if s2.mem (keepClsBase (n₁ + n₂) (twoM G) + cv) = 1 ∧
                s0.mem (posBase (n₁ + n₂) (twoM G) + v) <
                  s0.mem (startBase (n₁ + n₂) (twoM G) + cv) +
                    min (s0.mem (endBase (n₁ + n₂) (twoM G) + cv) -
                      s0.mem (startBase (n₁ + n₂) (twoM G) + cv)) (kCap + 1)
            then 1 else 0) := by
      intro m
      induction m with
      | zero =>
        intro c t hsum hlo hhi hkv
        refine ⟨by simp [iterate], hlo, hhi, fun v hv => ?_⟩
        change t.mem (keepVtxBase (n₁ + n₂) (twoM G) + v) = _
        have hcv_lt : s0.mem (clsBase (n₁ + n₂) (twoM G) + v) < c := by
          have := (hp0.pos_mem_interval v hv).1; omega
        have h := hkv v hv
        dsimp only at h
        rw [h]
        by_cases hcond : s2.mem (keepClsBase (n₁ + n₂) (twoM G) +
            s0.mem (clsBase (n₁ + n₂) (twoM G) + v)) = 1 ∧
            s0.mem (posBase (n₁ + n₂) (twoM G) + v) <
              s0.mem (startBase (n₁ + n₂) (twoM G) + s0.mem (clsBase (n₁ + n₂) (twoM G) + v)) +
                min (s0.mem (endBase (n₁ + n₂) (twoM G) + s0.mem (clsBase (n₁ + n₂) (twoM G) + v)) -
                  s0.mem (startBase (n₁ + n₂) (twoM G) +
                    s0.mem (clsBase (n₁ + n₂) (twoM G) + v))) (kCap + 1)
        · rw [ite_eq_left ⟨hcv_lt, hcond⟩, ite_eq_left hcond]
        · rw [ite_eq_right (fun hc' => hcond hc'.2), ite_eq_right hcond]
      | succ m ih =>
        intro c t hsum hlo hhi hkv
        have hc : c < numCls := by omega
        have hc_n : c < n₁ + n₂ := lt_of_lt_of_le hc hp0.numCls_le
        have hkc_eq : t.mem (keepClsBase (n₁ + n₂) (twoM G) + c) =
            s2.mem (keepClsBase (n₁ + n₂) (twoM G) + c) :=
          hlo _ (by simp only [keepClsBase_offset, keepVtxBase_offset]; omega)
        have hst_eq : t.mem (startBase (n₁ + n₂) (twoM G) + c) =
            s0.mem (startBase (n₁ + n₂) (twoM G) + c) :=
          (hlo _ (by simp only [startBase_offset, keepVtxBase_offset]; omega)).trans
            ((hs2_lo _ (by simp only [startBase_offset, keepClsBase_offset]; omega)).trans
              (hs1_lo _ (by simp only [startBase_offset, qDegBase_offset]; omega)))
        have hen_eq : t.mem (endBase (n₁ + n₂) (twoM G) + c) =
            s0.mem (endBase (n₁ + n₂) (twoM G) + c) :=
          (hlo _ (by simp only [endBase_offset, keepVtxBase_offset]; omega)).trans
            ((hs2_lo _ (by simp only [endBase_offset, keepClsBase_offset]; omega)).trans
              (hs1_lo _ (by simp only [endBase_offset, qDegBase_offset]; omega)))
        have hbd := hp0.interval_bounds c hc
        set st := s0.mem (startBase (n₁ + n₂) (twoM G) + c)
        set en := s0.mem (endBase (n₁ + n₂) (twoM G) + c)
        have hr1 := clientResult_rr2Step (((n₁ + n₂, twoM G), kCap), c) t
        dsimp only at hr1
        set t' := (Memory.spec 0).clientState t (rr2Step (((n₁ + n₂, twoM G), kCap), c))
        have hstep : memoryCost (rr2Step (((n₁ + n₂, twoM G), kCap), c)) t ≤ 3 + 2 * (en - st) ∧
            (∀ a < keepVtxBase (n₁ + n₂) (twoM G), t'.mem a = s2.mem a) ∧
            (∀ a, cisTop (n₁ + n₂) (twoM G) ≤ a → t'.mem a = s2.mem a) ∧
            (∀ v < n₁ + n₂,
              let cv := s0.mem (clsBase (n₁ + n₂) (twoM G) + v)
              t'.mem (keepVtxBase (n₁ + n₂) (twoM G) + v) =
                if cv < c + 1 ∧ s2.mem (keepClsBase (n₁ + n₂) (twoM G) + cv) = 1 ∧
                    s0.mem (posBase (n₁ + n₂) (twoM G) + v) <
                      s0.mem (startBase (n₁ + n₂) (twoM G) + cv) +
                        min (s0.mem (endBase (n₁ + n₂) (twoM G) + cv) -
                          s0.mem (startBase (n₁ + n₂) (twoM G) + cv)) (kCap + 1)
                then 1 else 0) := by
          by_cases hkc : s2.mem (keepClsBase (n₁ + n₂) (twoM G) + c) = 1
          · set lim := min (en - st) (kCap + 1)
            obtain ⟨hmc, hm_out, hm_kv⟩ := hmark_loop st lim t (by omega) hlo
            obtain ⟨ht'_eq, hcost_eq⟩ := rr2Step_eval_keep (kCap := kCap) (hkc_eq.trans hkc)
              hst_eq hen_eq ⟨le_of_lt hbd.1, hbd.2⟩
            have hcost_s : memoryCost (rr2Step (((n₁ + n₂, twoM G), kCap), c)) t ≤
                3 + 2 * (en - st) := by dsimp only [lim] at hmc; rw [hcost_eq]; omega
            refine ⟨hcost_s,
              fun a ha => by dsimp only [t']; rw [ht'_eq, hm_out a (Or.inl ha)]; exact hlo a ha,
              fun a ha => by
                dsimp only [t']
                rw [ht'_eq, hm_out a (Or.inr (by
                  simp only [keepVtxBase_offset, cisTop_offset] at ha ⊢; omega))]
                exact hhi a ha,
              fun v hv => by
                dsimp only [t']
                rw [ht'_eq, hm_kv v hv]
                have hv_int := hp0.pos_mem_interval v hv
                by_cases hvc : s0.mem (clsBase (n₁ + n₂) (twoM G) + v) = c
                · rw [hvc] at hv_int ⊢
                  have hge : st ≤ s0.mem (posBase (n₁ + n₂) (twoM G) + v) := hv_int.2.1
                  by_cases hlt : s0.mem (posBase (n₁ + n₂) (twoM G) + v) <
                      st + min (en - st) (kCap + 1)
                  · rw [ite_eq_left ⟨hge, hlt⟩, ite_eq_left ⟨Nat.lt_succ_self _, hkc, hlt⟩]
                  · rw [ite_eq_right (fun h => hlt h.2), ite_eq_right (fun h => hlt h.2.2)]
                    have hprev := hkv v hv; dsimp only at hprev; rw [hvc] at hprev
                    rw [hprev, ite_eq_right (fun h => by omega)]
                · have hnot_in : ¬(st ≤ s0.mem (posBase (n₁ + n₂) (twoM G) + v) ∧
                      s0.mem (posBase (n₁ + n₂) (twoM G) + v) < st + lim) := by
                    rintro ⟨h1', h2'⟩
                    have hc_v := hp0.cls_of_interval c hc (s0.mem (posBase (n₁ + n₂) (twoM G) + v))
                      h1' (by omega)
                    rw [hp0.perm_pos v hv] at hc_v
                    exact hvc hc_v
                  rw [ite_eq_right hnot_in]
                  have hprev := hkv v hv; dsimp only at hprev; rw [hprev]
                  have hlt_iff : s0.mem (clsBase (n₁ + n₂) (twoM G) + v) < c ↔
                      s0.mem (clsBase (n₁ + n₂) (twoM G) + v) < c + 1 := by omega
                  by_cases hcond : s0.mem (clsBase (n₁ + n₂) (twoM G) + v) < c ∧
                      s2.mem (keepClsBase (n₁ + n₂) (twoM G) +
                        s0.mem (clsBase (n₁ + n₂) (twoM G) + v)) = 1 ∧
                      s0.mem (posBase (n₁ + n₂) (twoM G) + v) <
                        s0.mem (startBase (n₁ + n₂) (twoM G) +
                          s0.mem (clsBase (n₁ + n₂) (twoM G) + v)) +
                          min (s0.mem (endBase (n₁ + n₂) (twoM G) +
                            s0.mem (clsBase (n₁ + n₂) (twoM G) + v)) -
                            s0.mem (startBase (n₁ + n₂) (twoM G) +
                              s0.mem (clsBase (n₁ + n₂) (twoM G) + v))) (kCap + 1)
                  · rw [ite_eq_left hcond, ite_eq_left ⟨hlt_iff.mp hcond.1, hcond.2⟩]
                  · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond ⟨hlt_iff.mpr h.1, h.2⟩)]⟩
          · obtain ⟨ht'_eq, hcost_eq⟩ :=
              rr2Step_eval_drop (kCap := kCap) (by rw [hkc_eq]; exact hkc)
            have hcost_s : memoryCost (rr2Step (((n₁ + n₂, twoM G), kCap), c)) t ≤
                3 + 2 * (en - st) := by rw [hcost_eq]; omega
            refine ⟨hcost_s, fun a ha => by dsimp only [t']; rw [ht'_eq]; exact hlo a ha,
              fun a ha => by dsimp only [t']; rw [ht'_eq]; exact hhi a ha, fun v hv => by
                dsimp only [t']; rw [ht'_eq]
                have hprev := hkv v hv; dsimp only at hprev; rw [hprev]
                by_cases hvc : s0.mem (clsBase (n₁ + n₂) (twoM G) + v) = c
                · rw [hvc, ite_eq_right (fun h => hkc h.2.1), ite_eq_right (fun h => hkc h.2.1)]
                · have hlt_iff : s0.mem (clsBase (n₁ + n₂) (twoM G) + v) < c ↔
                      s0.mem (clsBase (n₁ + n₂) (twoM G) + v) < c + 1 := by omega
                  by_cases hcond : s0.mem (clsBase (n₁ + n₂) (twoM G) + v) < c ∧
                      s2.mem (keepClsBase (n₁ + n₂) (twoM G) +
                        s0.mem (clsBase (n₁ + n₂) (twoM G) + v)) = 1 ∧
                      s0.mem (posBase (n₁ + n₂) (twoM G) + v) <
                        s0.mem (startBase (n₁ + n₂) (twoM G) +
                          s0.mem (clsBase (n₁ + n₂) (twoM G) + v)) +
                          min (s0.mem (endBase (n₁ + n₂) (twoM G) +
                            s0.mem (clsBase (n₁ + n₂) (twoM G) + v)) -
                            s0.mem (startBase (n₁ + n₂) (twoM G) +
                              s0.mem (clsBase (n₁ + n₂) (twoM G) + v))) (kCap + 1)
                  · rw [ite_eq_left hcond, ite_eq_left ⟨hlt_iff.mp hcond.1, hcond.2⟩]
                  · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond ⟨hlt_iff.mpr h.1, h.2⟩)]⟩
        obtain ⟨hc1, hlo', hhi', hkv'⟩ := hstep
        obtain ⟨hcm, hlo_e, hhi_e, hkv_e⟩ := ih (c + 1) t' (by omega) hlo' hhi' hkv'
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [iterate]
          rw [memoryCost_bind', hr1, Fin.sum_univ_succ]
          have hsum_eq : ∑ j : Fin m,
              (s0.mem (endBase (n₁ + n₂) (twoM G) + (c + 1 + j.1)) -
                s0.mem (startBase (n₁ + n₂) (twoM G) + (c + 1 + j.1))) =
              ∑ j : Fin m,
                (s0.mem (endBase (n₁ + n₂) (twoM G) + (c + j.succ.1)) -
                  s0.mem (startBase (n₁ + n₂) (twoM G) + (c + j.succ.1))) :=
            Finset.sum_congr rfl fun j _ => by
              rw [show c + 1 + j.1 = c + j.succ.1 by dsimp; omega]
          dsimp only [Fin.val_zero, Nat.add_zero]
          rw [← hsum_eq]
          dsimp only [t'] at hcm
          omega
        · dsimp only [iterate]; rw [clientState_bind, hr1]; exact hlo_e
        · dsimp only [iterate]; rw [clientState_bind, hr1]; exact hhi_e
        · dsimp only [iterate]; rw [clientState_bind, hr1]; exact hkv_e
    obtain ⟨hcost4_raw, hs4_lo, hs4_hi, hkv_end⟩ :=
      hrr2_loop numCls 0 s3 (Nat.zero_add _)
        (fun a ha => hs3.2 a (Or.inl ha))
        (fun a ha => hs3.2 a (Or.inr (by
          simp only [keepVtxBase_offset, cisTop_offset] at ha ⊢; omega)))
        (fun v hv => by dsimp only; rw [hs3.1 v hv, ite_eq_right (by omega)])
    set s4 := (Memory.spec 0).clientState s3
      (iterate rr2Step ((n₁ + n₂, twoM G), kCap) numCls 0)
    have hsum_int : (∑ j : Fin numCls,
        (s0.mem (endBase (n₁ + n₂) (twoM G) + (0 + j.1)) -
          s0.mem (startBase (n₁ + n₂) (twoM G) + (0 + j.1)))) = n₁ + n₂ := by
      simpa using hp0.interval_sum
    have hcost4 : memoryCost (iterate rr2Step ((n₁ + n₂, twoM G), kCap) numCls 0) s3 ≤
        3 * numCls + 2 * (n₁ + n₂) := by rw [hsum_int] at hcost4_raw; exact hcost4_raw
    -- Combine all 4 phases
    have hrun : res = (numCls, res1.2) ∧ s' = s4 ∧
        memoryCost (reduceProg ((n₁ + n₂, twoM G), kCap)) s ≤ 50 * (n₁ + n₂ + twoM G + 1) := by
      obtain ⟨h1, h2, h3⟩ := reduceProg_run_eval (kCap := kCap) hnot_skip
      have hnc := hp0.numCls_le
      dsimp only [numCls, s0, s1, s2, s3] at hcost1 hcost2 hcost3 hcost4 hnc
      exact ⟨h1, h2, by rw [h3]; omega⟩
    obtain ⟨hres_eq, hs'_eq, hcost⟩ := hrun
    have hagree_s0 : ∀ a < touchedBase (n₁ + n₂) (twoM G), s4.mem a = s0.mem a := fun a ha =>
      (hs4_lo a (by simp only [touchedBase_offset, keepVtxBase_offset] at ha ⊢; omega)).trans
        ((hs2_lo a (by simp only [touchedBase_offset, keepClsBase_offset] at ha ⊢; omega)).trans
          (hs1_lo a (by simp only [touchedBase_offset, qDegBase_offset] at ha ⊢; omega)))
    have hagree_keepCls : ∀ c < numCls,
        s4.mem (keepClsBase (n₁ + n₂) (twoM G) + c) =
          s2.mem (keepClsBase (n₁ + n₂) (twoM G) + c) := fun c hc =>
      hs4_lo _ (by have := hp0.numCls_le; simp only [keepClsBase_offset, keepVtxBase_offset]; omega)
    have houtside : ∀ a, (a < initFrontier (n₁ + n₂) (twoM G) ∨ cisTop (n₁ + n₂) (twoM G) ≤ a) →
        s4.mem a = s.mem a := fun a ha => by
      rcases ha with h1 | h2
      · exact (hagree_s0 a (by simp only [touchedBase_offset] at h1 ⊢; omega)).trans
          (hfr0 a (Or.inl h1))
      · exact (hs4_hi a h2).trans ((hs2_hi a h2).trans ((hs1_hi a h2).trans (hfr0 a (Or.inr h2))))
    refine ⟨hcost, fun h => absurd h hn, fun _ => ?_,
      fun a ha => by rw [hs'_eq]; exact houtside a ha⟩
    rw [hres_eq, hs'_eq]
    dsimp only
    refine
      { part := partInv_of_agree hp0 hagree_s0
        keepCls_val := fun c hc => by rw [hagree_keepCls c hc]; exact (hkeepCls c hc).1
        keepCls_iff := fun v => by
          have hcls_eq : s4.mem (clsBase (n₁ + n₂) (twoM G) + v.1) =
              s0.mem (clsBase (n₁ + n₂) (twoM G) + v.1) :=
            hagree_s0 _ (by simp only [clsBase_offset, touchedBase_offset]; omega)
          have hcv_lt : s0.mem (clsBase (n₁ + n₂) (twoM G) + v.1) < numCls :=
            (hp0.pos_mem_interval v.1 v.2).1
          rw [hcls_eq, hagree_keepCls _ hcv_lt, (hkeepCls _ hcv_lt).2]
          have hcis_eq : toCIS G (toSum (repOfClass hp0 hcv_lt)) = toCIS G (toSum v) := by
            rw [← partInv_cls_eq_iff_toCIS hp0, cls_repOfClass hp0 hcv_lt]
          rw [hcis_eq]
        remCls_eq := by
          rw [hremCls]
          congr 1; ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hagree_keepCls c.1 c.2]
        keepVtx_val := fun v hv => by
          rw [hkv_end v hv]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
        keepVtx_iff := fun v hv => by
          have hcls_eq : s4.mem (clsBase (n₁ + n₂) (twoM G) + v) =
              s0.mem (clsBase (n₁ + n₂) (twoM G) + v) :=
            hagree_s0 _ (by simp only [clsBase_offset, touchedBase_offset]; omega)
          have hpos_eq : s4.mem (posBase (n₁ + n₂) (twoM G) + v) =
              s0.mem (posBase (n₁ + n₂) (twoM G) + v) :=
            hagree_s0 _ (by simp only [posBase_offset, touchedBase_offset]; omega)
          have hcv_lt : s0.mem (clsBase (n₁ + n₂) (twoM G) + v) < numCls :=
            (hp0.pos_mem_interval v hv).1
          have hst_eq : s4.mem (startBase (n₁ + n₂) (twoM G) +
              s0.mem (clsBase (n₁ + n₂) (twoM G) + v)) =
              s0.mem (startBase (n₁ + n₂) (twoM G) +
                s0.mem (clsBase (n₁ + n₂) (twoM G) + v)) :=
            hagree_s0 _ (by
              have := hp0.numCls_le; simp only [startBase_offset, touchedBase_offset]; omega)
          have hen_eq : s4.mem (endBase (n₁ + n₂) (twoM G) +
              s0.mem (clsBase (n₁ + n₂) (twoM G) + v)) =
              s0.mem (endBase (n₁ + n₂) (twoM G) +
                s0.mem (clsBase (n₁ + n₂) (twoM G) + v)) :=
            hagree_s0 _ (by
              have := hp0.numCls_le; simp only [endBase_offset, touchedBase_offset]; omega)
          rw [hcls_eq, hpos_eq, hst_eq, hen_eq, hagree_keepCls _ hcv_lt, hkv_end v hv]
          split_ifs with hcond
          · exact iff_of_true rfl hcond
          · exact iff_of_false (by decide) hcond }

end Papers.arxiv_2505_05213
