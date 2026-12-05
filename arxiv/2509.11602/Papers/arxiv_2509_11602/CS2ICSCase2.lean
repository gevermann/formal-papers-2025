module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11602.CS2ICSCase3

import Mathlib.Tactic.Linarith

/-!
# Case 2 Conversion Step Invariant Preservation (Section 3)

This module proves that `processCase2One` preserves `MidInv` (handling truncation rules spanning
at least three copies of `y` inside a repetition rule `x → y^r`) in Theorem `theo:cs2ics`
(`main.tex:295-365`).

## Main results

* `Papers.arxiv_2509_11602.processCase2One_inv`: invariant preservation for Case 2.
-/

public section

namespace Papers.arxiv_2509_11602

section Case2

variable {α : Type*}

/-! ### Case 2 unified finisher and single-rule proof -/

private theorem nonTruncChild_lt {G : CollageSystem α} {u v : Fin G.size}
    (h : G.NonTruncChild u v) : v.1 < u.1 := by
  have hac := G.acyclic u
  cases hr : G.rule u with
  | atomic _ => exact False.elim ((G.nonTruncChild_atomic_iff hr) h)
  | trunc _ _ _ => exact False.elim ((G.nonTruncChild_trunc_iff hr) h)
  | concat y z =>
    rw [hr] at hac
    rcases (G.nonTruncChild_concat_iff hr).mp h with h1 | h2
    · rw [h1]; exact hac.1
    · rw [h2]; exact hac.2
  | rep y r =>
    rw [hr] at hac
    rw [(G.nonTruncChild_rep_iff hr).mp h]; exact hac.1

private theorem nonTruncChild_trans_le {G : CollageSystem α} {u v : Fin G.size}
    (h : Relation.ReflTransGen G.NonTruncChild u v) : v.1 ≤ u.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans (le_of_lt (nonTruncChild_lt hstep)) ih

/-- Unified Case 2 invariant finisher: lifts the local structural/semantic/reachability facts of
`processCase2One` to `MidInv G x stOrig qs A st'`. -/
private theorem midInv_case2_finish {G : CollageSystem α} {x yF : Fin G.size}
    {stOrig st st' : ConvState α G.size} {q : ℕ} {qs : List ℕ} {A : List (ℕ × ℕ × ℕ)}
    (hinv : ConvInv G (x.1 + 1) stOrig) (hunreach : stOrig.reach x.1 = false)
    (hm : MidInv G x stOrig (q :: qs) A st) (hy_lt_x : yF.1 < x.1)
    (hnext_ge : st.nextId ≤ st'.nextId) (hnext_le : st'.nextId ≤ st.nextId + 4)
    (hbuck : st'.buckets = st.buckets)
    (hreach_eq : st'.reach = (markReachableAux G yF.1 st.reach st.steps).1)
    (hsteps_le : st'.steps ≤ (markReachableAux G yF.1 st.reach st.steps).2 + 11)
    (hagree_old : ∀ id < st.nextId,
      st'.rank id = st.rank id ∧ st'.len id = st.len id ∧ st'.alive id = st.alive id ∧
      (id ≠ q → st'.rule id = st.rule id))
    (hnew_alive : ∀ id, st.nextId ≤ id → id < st'.nextId → st'.alive id = true)
    (hnew_rank : ∀ id, st.nextId ≤ id → id < st'.nextId →
      4 * x.1 < st'.rank id ∧ st'.rank id < 4 * (x.1 + 1))
    (hnew_wf : ∀ id, st.nextId ≤ id → id < st'.nextId → NodeWF st' id)
    (hnew_not_trunc_unreach : ∀ id, st.nextId ≤ id → id < st'.nextId →
      ∀ w : Fin G.size, w.1 < x.1 → st'.reach w.1 = false →
        ∀ b e, st'.rule id ≠ .trunc w.1 b e)
    (hq_wf : NodeWF st' q)
    (hq_not_trunc : ∀ w b e, st'.rule q ≠ .trunc w b e)
    (hq_ch_lt : match st'.rule q with
      | .atomic _ => True
      | .concat u v => st'.rank u < 4 * (x.1 + 1) ∧ st'.rank v < 4 * (x.1 + 1)
      | .rep u _ => st'.rank u < 4 * (x.1 + 1)
      | .trunc u _ _ => st'.rank u < 4 * (x.1 + 1))
    (hq_eval : evalWithFuel st'.rule (4 * G.size) q = evalWithFuel stOrig.rule (4 * G.size) q)
    (hq_to_y : StateReach q st' yF.1)
    (hq_to_new : ∀ id, st.nextId ≤ id → id < st'.nextId → StateReach q st' id)
    (hnew_edges : ∀ u v, (u = q ∨ st.nextId ≤ u) → StateNonTruncEdge st' u v →
      v = yF.1 ∨ st.nextId ≤ v) :
    MidInv G x stOrig qs A st' := by
  have hnd := hm.pending_nodup
  simp only [List.cons_append, List.nodup_cons] at hnd
  have hqb : q ∈ stOrig.buckets x := hm.pending_sub q (by simp)
  have hbm := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach q).mp hqb
  obtain ⟨b0, e0, hr0⟩ := hbm.2.2.2
  have hq_lt_st : q < st.nextId := lt_of_lt_of_le hbm.1 hm.nextId_ge
  have hq_rk : 4 * (x.1 + 1) ≤ st.rank q := by
    rw [hm.rank_old q hbm.1]; exact hinv.proc_rank q hbm.1 hbm.2.1 hbm.2.2.1
  have hq_al : st.alive q = true := by
    rw [hm.alive_old q hbm.1]; have hne : q ≠ x.1 := by omega
    simp only [hne, ↓reduceIte]; exact hbm.2.1
  have hrq_st : st.rule q = .trunc x.1 b0 e0 := by
    rw [hm.rule_keep q hbm.1 (Or.inr (by simp)), hr0]
  obtain ⟨hrmono, hronly, hrself, hrcl, hrpot⟩ :=
    markReachableAux_spec G yF.1 st.reach st.steps hm.reach_closed
  have hrx_false : st'.reach x.1 = false := by
    rw [hreach_eq]
    by_contra h
    have htr : (markReachableAux G yF.1 st.reach st.steps).1 x.1 = true :=
      Bool.eq_true_of_not_eq_false h
    rcases hronly x.1 htr with h0 | ⟨_, _, hrt⟩
    · rw [hm.reach_x_false] at h0; exact Bool.false_ne_true h0
    · have := nonTruncChild_trans_le hrt; dsimp only at this; omega
  have hry_true : st'.reach yF.1 = true := by rw [hreach_eq]; exact hrself yF.2
  -- Monotonicity of `StateNonTruncEdge` from `st` to `st'`
  have hedge_mono : ∀ u v, StateNonTruncEdge st u v → StateNonTruncEdge st' u v := by
    intro u v huv
    rw [stateNonTruncEdge_iff] at huv ⊢
    have huq : u ≠ q := fun heq => by subst heq; rw [hrq_st] at huv; exact huv.2.2.2.2
    have hagu := hagree_old u huv.1
    have hagv := hagree_old v huv.2.1
    exact ⟨lt_of_lt_of_le huv.1 hnext_ge, lt_of_lt_of_le huv.2.1 hnext_ge,
      by rw [hagu.2.2.1]; exact huv.2.2.1, by rw [hagv.2.2.1]; exact huv.2.2.2.1,
      by rw [hagu.2.2.2 huq]; exact huv.2.2.2.2⟩
  have hq_reach' : StateReach G.start.1 st' q :=
    stateReach_mono hedge_mono (hm.reach_proc q hq_lt_st hq_al (by omega))
  -- Lift `G.NonTruncChild` on `< x` to `StateNonTruncEdge st'`
  have hlift_G : ∀ u v : Fin G.size, u.1 < x.1 → G.NonTruncChild u v →
      StateNonTruncEdge st' u.1 v.1 := by
    intro u v hu hnt
    have hv : v.1 < x.1 := lt_trans (nonTruncChild_lt hnt) hu
    have hu_lt0 : u.1 < stOrig.nextId := lt_of_lt_of_le u.2 hinv.nextId_ge
    have hv_lt0 : v.1 < stOrig.nextId := lt_of_lt_of_le v.2 hinv.nextId_ge
    have hu_lt : u.1 < st.nextId := lt_of_lt_of_le hu_lt0 hm.nextId_ge
    have hv_lt : v.1 < st.nextId := lt_of_lt_of_le hv_lt0 hm.nextId_ge
    have hu_ne_q : u.1 ≠ q := by omega
    have hu_notb : u.1 ∉ stOrig.buckets x := fun h => by
      have := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach u.1).mp h; omega
    have hru : st'.rule u.1 = G.rule u := by
      rw [(hagree_old u.1 hu_lt).2.2.2 hu_ne_q, hm.rule_keep u.1 hu_lt0 (Or.inl hu_notb),
        (hinv.orig_unproc u (by omega)).2]
    have halu : st'.alive u.1 = true := by
      rw [(hagree_old u.1 hu_lt).2.2.1, hm.alive_old u.1 hu_lt0]
      have hne : u.1 ≠ x.1 := by omega
      simp only [hne, ↓reduceIte]; exact (hinv.orig_unproc u (by omega)).1
    have halv : st'.alive v.1 = true := by
      rw [(hagree_old v.1 hv_lt).2.2.1, hm.alive_old v.1 hv_lt0]
      have hne : v.1 ≠ x.1 := by omega
      simp only [hne, ↓reduceIte]; exact (hinv.orig_unproc v (by omega)).1
    rw [stateNonTruncEdge_iff]
    refine ⟨lt_of_lt_of_le hu_lt hnext_ge, lt_of_lt_of_le hv_lt hnext_ge, halu, halv, ?_⟩
    rw [hru]
    cases hr : G.rule u with
    | atomic _ => exact (G.nonTruncChild_atomic_iff hr) hnt
    | trunc _ _ _ => exact (G.nonTruncChild_trunc_iff hr) hnt
    | concat a b => exact (G.nonTruncChild_concat_iff hr).mp hnt
    | rep a r => exact (G.nonTruncChild_rep_iff hr).mp hnt
  have hlift_G_trans : ∀ u : Fin G.size, Relation.ReflTransGen G.NonTruncChild yF u →
      StateReach yF.1 st' u.1 := by
    intro u hu
    induction hu with
    | refl => exact stateReach_refl
    | @tail a b ha hab ih =>
      have ha_lt : a.1 < x.1 := lt_of_le_of_lt (nonTruncChild_trans_le ha) hy_lt_x
      exact stateReach_tail ih (hlift_G a b ha_lt hab)
  -- Backward characterization of `StateReach G.start.1 st' v` for `v < st.nextId`
  have hreach_back : ∀ v, StateReach G.start.1 st' v →
      v < st.nextId →
        StateReach G.start.1 st v ∨
          ∃ hv : v < G.size, Relation.ReflTransGen G.NonTruncChild yF ⟨v, hv⟩ := by
    intro v hv
    refine stateReach_ind
      (P := fun w => w < st.nextId →
        StateReach G.start.1 st w ∨
          ∃ hw : w < G.size, Relation.ReflTransGen G.NonTruncChild yF ⟨w, hw⟩)
      (fun _ => Or.inl stateReach_refl) (fun {a b} _ hab ih hb_lt => ?_) hv
    by_cases ha_spec : a = q ∨ st.nextId ≤ a
    · rcases hnew_edges a b ha_spec hab with rfl | hge
      · exact Or.inr ⟨yF.2, .refl⟩
      · omega
    · push Not at ha_spec
      rcases ha_spec with ⟨haq, ha_lt⟩
      have haga := hagree_old a ha_lt
      have hagb := hagree_old b hb_lt
      have hab_st : StateNonTruncEdge st a b := by
        rw [stateNonTruncEdge_iff] at hab ⊢
        exact ⟨ha_lt, hb_lt, by rw [← haga.2.2.1]; exact hab.2.2.1,
          by rw [← hagb.2.2.1]; exact hab.2.2.2.1,
          by rw [← haga.2.2.2 haq]; exact hab.2.2.2.2⟩
      rcases ih ha_lt with hst_a | ⟨haG, hrt_a⟩
      · exact Or.inl (stateReach_tail hst_a hab_st)
      · have ha_lt_x : a < x.1 := lt_of_le_of_lt (nonTruncChild_trans_le hrt_a) hy_lt_x
        have ha_lt0 : a < stOrig.nextId := lt_of_lt_of_le haG hinv.nextId_ge
        have ha_notb : a ∉ stOrig.buckets x := fun h => by
          have := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach a).mp h; omega
        have hra : st.rule a = G.rule ⟨a, haG⟩ := by
          rw [hm.rule_keep a ha_lt0 (Or.inl ha_notb),
            (hinv.orig_unproc ⟨a, haG⟩ (by dsimp only; omega)).2]
        rw [stateNonTruncEdge_iff, hra] at hab_st
        have hac := G.acyclic ⟨a, haG⟩
        cases hr : G.rule ⟨a, haG⟩ with
        | atomic _ => rw [hr] at hab_st; exact False.elim hab_st.2.2.2.2
        | trunc _ _ _ => rw [hr] at hab_st; exact False.elim hab_st.2.2.2.2
        | concat c d =>
          rw [hr] at hac hab_st
          have hbG : b < G.size := by
            rcases hab_st.2.2.2.2 with rfl | rfl <;> omega
          have hnt : G.NonTruncChild ⟨a, haG⟩ ⟨b, hbG⟩ :=
            (G.nonTruncChild_concat_iff hr).mpr hab_st.2.2.2.2
          exact Or.inr ⟨hbG, .tail hrt_a hnt⟩
        | rep c r =>
          rw [hr] at hac hab_st
          have hbG : b < G.size := by rw [hab_st.2.2.2.2]; omega
          have hnt : G.NonTruncChild ⟨a, haG⟩ ⟨b, hbG⟩ :=
            (G.nonTruncChild_rep_iff hr).mpr hab_st.2.2.2.2
          exact Or.inr ⟨hbG, .tail hrt_a hnt⟩
  refine
    { nextId_ge := le_trans hm.nextId_ge hnext_ge
      pending_nodup := hnd.2
      pending_sub := fun id hid => hm.pending_sub id (List.mem_cons_of_mem _ hid)
      alive_old := fun id hid => by
        rw [(hagree_old id (lt_of_lt_of_le hid hm.nextId_ge)).2.2.1]; exact hm.alive_old id hid
      alive_new := fun id h1 h2 => by
        by_cases hold : id < st.nextId
        · rw [(hagree_old id hold).2.2.1]; exact hm.alive_new id h1 hold
        · exact hnew_alive id (by omega) h2
      rank_old := fun id hid => by
        rw [(hagree_old id (lt_of_lt_of_le hid hm.nextId_ge)).1]; exact hm.rank_old id hid
      rank_new := fun id h1 h2 => by
        by_cases hold : id < st.nextId
        · rw [(hagree_old id hold).1]; exact hm.rank_new id h1 hold
        · exact hnew_rank id (by omega) h2
      len_old := fun id hid => by
        rw [(hagree_old id (lt_of_lt_of_le hid hm.nextId_ge)).2.1]; exact hm.len_old id hid
      rule_keep := fun id hid hcond => by
        have hidq : id ≠ q := by
          intro heq; subst heq
          rcases hcond with hnot | hmem
          · exact hnot hqb
          · exact hnd.1 hmem
        rw [(hagree_old id (lt_of_lt_of_le hid hm.nextId_ge)).2.2.2 hidq]
        exact hm.rule_keep id hid (Or.imp_right (List.mem_cons_of_mem _) hcond)
      wf := fun id hid hal hnot => by
        by_cases hidq : id = q
        · exact hidq ▸ hq_wf
        · by_cases hold : id < st.nextId
          · have hnot' : id ∉ (q :: qs) ++ A.map Prod.fst := by
              simp only [List.cons_append, List.mem_cons, not_or]; exact ⟨hidq, hnot⟩
            have hag := hagree_old id hold
            have hwf0 := hm.wf id hold (by rw [← hag.2.2.1]; exact hal) hnot'
            have hru : st'.rule id = st.rule id := hag.2.2.2 hidq
            cases hr : st.rule id with
            | atomic a =>
              have h := (nodeWF_atomic_iff hr).mp hwf0
              exact (nodeWF_atomic_iff (hru.trans hr)).mpr (by rw [hag.2.1]; exact h)
            | concat a b =>
              have h := (nodeWF_concat_iff hr).mp hwf0
              have ha := hagree_old a h.1
              have hb := hagree_old b h.2.1
              exact (nodeWF_concat_iff (hru.trans hr)).mpr
                ⟨lt_of_lt_of_le h.1 hnext_ge, lt_of_lt_of_le h.2.1 hnext_ge,
                 by rw [ha.2.2.1]; exact h.2.2.1, by rw [hb.2.2.1]; exact h.2.2.2.1,
                 by rw [ha.1, hag.1]; exact h.2.2.2.2.1,
                 by rw [hb.1, hag.1]; exact h.2.2.2.2.2.1,
                 by rw [hag.2.1, ha.2.1, hb.2.1]; exact h.2.2.2.2.2.2⟩
            | rep a r =>
              have h := (nodeWF_rep_iff hr).mp hwf0
              have ha := hagree_old a h.1
              exact (nodeWF_rep_iff (hru.trans hr)).mpr
                ⟨lt_of_lt_of_le h.1 hnext_ge, by rw [ha.2.2.1]; exact h.2.1,
                 by rw [ha.1, hag.1]; exact h.2.2.1, h.2.2.2.1,
                 by rw [hag.2.1, ha.2.1]; exact h.2.2.2.2⟩
            | trunc a b e =>
              have h := (nodeWF_trunc_iff hr).mp hwf0
              have ha := hagree_old a h.1
              exact (nodeWF_trunc_iff (hru.trans hr)).mpr
                ⟨lt_of_lt_of_le h.1 hnext_ge, by rw [ha.2.2.1]; exact h.2.1,
                 by rw [ha.1, hag.1]; exact h.2.2.1, h.2.2.2.1,
                 by rw [ha.2.1]; exact h.2.2.2.2.1,
                 by rw [hag.2.1]; exact h.2.2.2.2.2⟩
          · exact hnew_wf id (by omega) hid
      eval_done := fun id hid hnot => by
        by_cases hidq : id = q
        · exact hidq ▸ hq_eval
        · have hnot' : id ∉ (q :: qs) ++ A.map Prod.fst := by
            simp only [List.cons_append, List.mem_cons, not_or]; exact ⟨hidq, hnot⟩
          have hbm' := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach id).mp hid
          refine mid_eval_done_step hinv hunreach hm.toMidCore ?_ hid hnot'
            ((hagree_old id (lt_of_lt_of_le hbm'.1 hm.nextId_ge)).2.2.2 hidq)
          intro u hu _ hrk
          have huq : u ≠ q := fun heq => by subst heq; omega
          exact (hagree_old u hu).2.2.2 huq
      done_children_lt := fun id hid hnot => by
        by_cases hidq : id = q
        · exact hidq ▸ hq_ch_lt
        · have hnot' : id ∉ (q :: qs) ++ A.map Prod.fst := by
            simp only [List.cons_append, List.mem_cons, not_or]; exact ⟨hidq, hnot⟩
          have hbm' := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach id).mp hid
          have hid_st : id < st.nextId := lt_of_lt_of_le hbm'.1 hm.nextId_ge
          have hid_ne : id ≠ x.1 := by omega
          have hid_al : st.alive id = true := by
            rw [hm.alive_old id hbm'.1]; simp only [hid_ne, ↓reduceIte]; exact hbm'.2.1
          have hwf_id := hm.wf id hid_st hid_al hnot'
          have hch := hm.done_children_lt id hid hnot'
          rw [(hagree_old id hid_st).2.2.2 hidq]
          cases hr : st.rule id with
          | atomic _ => trivial
          | concat u v =>
            dsimp only; rw [hr] at hch
            have h := (nodeWF_concat_iff hr).mp hwf_id
            rw [(hagree_old u h.1).1, (hagree_old v h.2.1).1]; exact hch
          | rep u r =>
            dsimp only; rw [hr] at hch
            have h := (nodeWF_rep_iff hr).mp hwf_id
            rw [(hagree_old u h.1).1]; exact hch
          | trunc u b e =>
            dsimp only; rw [hr] at hch
            have h := (nodeWF_trunc_iff hr).mp hwf_id
            rw [(hagree_old u h.1).1]; exact hch
      reach_closed := by rw [hreach_eq]; exact hrcl
      reach_x_false := hrx_false
      reach_mono := fun u hu => by rw [hreach_eq]; exact hrmono u (hm.reach_mono u hu)
      reach_iff_unproc := fun u hu => by
        constructor
        · intro hru
          rw [hreach_eq] at hru
          rcases hronly u.1 hru with h0 | ⟨_, _, hrt⟩
          · exact stateReach_mono hedge_mono ((hm.reach_iff_unproc u hu).mp h0)
          · exact stateReach_trans (stateReach_trans hq_reach' hq_to_y)
              (hlift_G_trans u hrt)
        · intro hsr
          have hu_lt : u.1 < st.nextId :=
            lt_of_lt_of_le (lt_of_lt_of_le u.2 hinv.nextId_ge) hm.nextId_ge
          rcases hreach_back u.1 hsr hu_lt with h0 | ⟨_, hrt⟩
          · rw [hreach_eq]; exact hrmono u.1 ((hm.reach_iff_unproc u hu).mpr h0)
          · exact isReachClosed_trans (by rw [hreach_eq]; exact hrcl) hry_true hrt
      reach_proc := fun id hid hal hge => by
        by_cases hold : id < st.nextId
        · exact stateReach_mono hedge_mono
            (hm.reach_proc id hold (by rw [← (hagree_old id hold).2.2.1]; exact hal) hge)
        · exact stateReach_trans hq_reach' (hq_to_new id (by omega) hid)
      bucket_nodup := fun w hw hwr => by
        have hwr0 : st.reach w.1 = false := by
          by_contra h
          have := hrmono w.1 (Bool.eq_true_of_not_eq_false h)
          rw [← hreach_eq, hwr] at this; exact Bool.false_ne_true this
        rw [hbuck]; exact hm.bucket_nodup w hw hwr0
      bucket_mem := fun w hw hwr id => by
        have hwr0 : st.reach w.1 = false := by
          by_contra h
          have := hrmono w.1 (Bool.eq_true_of_not_eq_false h)
          rw [← hreach_eq, hwr] at this; exact Bool.false_ne_true this
        rw [hbuck, hm.bucket_mem w hw hwr0 id]
        by_cases hidq : id = q
        · subst hidq
          have hwx : w.1 ≠ x.1 := by omega
          constructor
          · rintro ⟨_, _, _, b, e, hr⟩
            rw [hrq_st] at hr; injection hr with heq; exact absurd heq hwx.symm
          · rintro ⟨_, _, _, b, e, hr⟩; exact False.elim (hq_not_trunc w.1 b e hr)
        · by_cases hold : id < st.nextId
          · have hag := hagree_old id hold
            simp only [hold, lt_of_lt_of_le hold hnext_ge, true_and, hag.2.2.1, hag.2.2.2 hidq]
          · simp only [hold, false_and, false_iff, not_and]
            intro hlt _ _ ⟨b, e, hr⟩
            exact hnew_not_trunc_unreach id (by omega) hlt w hw hwr b e hr
      size_pot := by
        have hsp := hm.size_pot; simp only [List.length_cons] at hsp
        rw [hbuck]; omega
      time_pot := by
        have htp := hm.time_pot; simp only [List.length_cons] at htp
        rw [hbuck, hreach_eq]; nlinarith }

/-- Case 2 handler for a single rule `q → x[b..e)` spanning `≥ 3` copies of `y` in `x → y^r`.
Allocates at most 4 new nodes (`U, V, W, M`), rewrites `q`, and marks `y` and its non-truncation
descendants reachable. -/
def processCase2One (G : CollageSystem α) (y : Fin G.size) (L baseRank q b e : ℕ)
    (st : ConvState α G.size) : ConvState α G.size :=
  let rb := b % L
  let re := e % L
  let c₁ := if rb = 0 then b / L else b / L + 1
  let c₂ := e / L
  let r' := c₂ - c₁
  let (reach', steps') := markReachableAux G y.1 st.reach st.steps
  let st₀ : ConvState α G.size := { st with reach := reach', steps := steps' }
  if rb = 0 && re = 0 then
    { st₀ with
      rule := updateFn st₀.rule q (.rep y.1 r')
      steps := st₀.steps + 2 }
  else
    let (vId, st₁) :=
      if r' = 1 then (y.1, st₀)
      else
        let id := st₀.nextId
        let vRule := if r' = 2 then CollageRule.concat y.1 y.1 else CollageRule.rep y.1 r'
        (id, { st₀ with
          nextId := id + 1
          rule := updateFn st₀.rule id vRule
          rank := updateFn st₀.rank id (baseRank + 1)
          len := updateFn st₀.len id (r' * L)
          alive := updateFn st₀.alive id true
          steps := st₀.steps + 3 })
    if rb = 0 then
      let wId := st₁.nextId
      { st₁ with
        nextId := wId + 1
        rule := updateFn (updateFn st₁.rule wId (.trunc y.1 0 re)) q (.concat vId wId)
        rank := updateFn st₁.rank wId (baseRank + 1)
        len := updateFn st₁.len wId re
        alive := updateFn st₁.alive wId true
        steps := st₁.steps + 4 }
    else if re = 0 then
      let uId := st₁.nextId
      { st₁ with
        nextId := uId + 1
        rule := updateFn (updateFn st₁.rule uId (.trunc y.1 rb L)) q (.concat uId vId)
        rank := updateFn st₁.rank uId (baseRank + 1)
        len := updateFn st₁.len uId (L - rb)
        alive := updateFn st₁.alive uId true
        steps := st₁.steps + 4 }
    else
      let uId := st₁.nextId
      let wId := st₁.nextId + 1
      let mId := st₁.nextId + 2
      { st₁ with
        nextId := st₁.nextId + 3
        rule := updateFn (updateFn (updateFn (updateFn st₁.rule uId (.trunc y.1 rb L))
                  wId (.trunc y.1 0 re)) mId (.concat uId vId)) q (.concat mId wId)
        rank := updateFn (updateFn (updateFn st₁.rank uId (baseRank + 1))
                  wId (baseRank + 1)) mId (baseRank + 2)
        len := updateFn (updateFn (updateFn st₁.len uId (L - rb)) wId re) mId (L - rb + r' * L)
        alive := updateFn (updateFn (updateFn st₁.alive uId true) wId true) mId true
        steps := st₁.steps + 8 }

private theorem convState_ite_true {m : ℕ} {c : Prop} [Decidable c]
    {a b : ConvState α m} (h : c) : (if c then a else b) = a := by
  simp [h]

private theorem convState_ite_false {m : ℕ} {c : Prop} [Decidable c]
    {a b : ConvState α m} (h : ¬c) : (if c then a else b) = b := by
  simp [h]

/-- `processCase2One` preserves `MidInv` for Case-2 truncation rules. -/
theorem processCase2One_inv {G : CollageSystem α} {x yF : Fin G.size}
    {stOrig st : ConvState α G.size} {q b0 e0 r : ℕ} {qs : List ℕ}
    {A : List (ℕ × ℕ × ℕ)}
    (hinv : ConvInv G (x.1 + 1) stOrig) (hunreach : stOrig.reach x.1 = false)
    (hm : MidInv G x stOrig (q :: qs) A st)
    (hrx : G.rule x = .rep yF.1 r) (hy_lt_x : yF.1 < x.1)
    (hr0 : stOrig.rule q = .trunc x.1 b0 e0)
    (hspan : b0 / stOrig.len yF.1 + 2 ≤ (e0 - 1) / stOrig.len yF.1) :
    MidInv G x stOrig qs A (processCase2One G yF (stOrig.len yF.1) (4 * x.1) q b0 e0 st) := by
  set L := stOrig.len yF.1
  have hqb : q ∈ stOrig.buckets x := hm.pending_sub q (by simp)
  have hbm := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach q).mp hqb
  have hwf_q0 := (nodeWF_trunc_iff hr0).mp (hinv.wf q hbm.1 hbm.2.1)
  rcases hwf_q0 with ⟨_, _, _, hb0e0, he0x, hlenq0⟩
  have hrx0 : stOrig.rule x.1 = .rep yF.1 r := by
    rw [(hinv.orig_unproc x (Nat.lt_succ_self _)).2, hrx]
  have hwf_x0 := (nodeWF_rep_iff hrx0).mp
    (hinv.wf x.1 (lt_of_lt_of_le x.2 hinv.nextId_ge) (hinv.orig_unproc x (Nat.lt_succ_self _)).1)
  have hlenx0 : stOrig.len x.1 = r * L := hwf_x0.2.2.2.2
  have hL_pos : 0 < L := by
    rw [show L = G.expandLen yF from hinv.orig_len yF]; exact G.expandLen_pos yF
  have hlen_wy : (evalWithFuel stOrig.rule (4 * G.size) yF.1).length = L :=
    length_evalWithFuel hinv.wf (4 * G.size) yF.1
      (lt_of_lt_of_le yF.2 hinv.nextId_ge) (hinv.orig_unproc yF (by omega)).1
      (by rw [hinv.orig_rank yF]; have := x.2; omega)
  have hcase2 := slice_repeatStr_case2 (w := evalWithFuel stOrig.rule (4 * G.size) yF.1)
    (r := r) (b := b0) (e := e0) (by rw [hlen_wy]; exact hL_pos) hb0e0
    (by rw [hlen_wy]; omega) (by rw [hlen_wy]; exact hspan)
  dsimp only at hcase2
  rw [hlen_wy] at hcase2
  obtain ⟨hr'_ge1, hboth_ge3, hslice_eq⟩ := hcase2
  set rb := b0 % L
  set re := e0 % L
  set c₁ := if rb = 0 then b0 / L else b0 / L + 1
  set c₂ := e0 / L
  set r' := c₂ - c₁
  have hrb_lt : rb < L := Nat.mod_lt b0 hL_pos
  have hre_lt : re < L := Nat.mod_lt e0 hL_pos
  have hlen_decomp : e0 - b0 =
      (if rb = 0 then 0 else L - rb) + r' * L + (if re = 0 then 0 else re) := by
    have hlen := congrArg List.length hslice_eq
    rw [length_slice (by rw [length_repeatStr, hlen_wy]; omega),
      List.length_append, List.length_append, length_repeatStr, hlen_wy] at hlen
    rw [hlen]
    congr 1
    · congr 1
      by_cases hrb0 : rb = 0 <;> simp [hrb0, length_slice (by rw [hlen_wy])]
    · by_cases hre0 : re = 0
      · simp [hre0]
      · simp only [hre0, ↓reduceIte]
        rw [length_slice (by rw [hlen_wy]; omega)]; omega
  have hq_orig_eval : evalWithFuel stOrig.rule (4 * G.size) q =
      (if rb = 0 then [] else slice (evalWithFuel stOrig.rule (4 * G.size) yF.1) rb L) ++
      repeatStr (evalWithFuel stOrig.rule (4 * G.size) yF.1) r' ++
      (if re = 0 then [] else slice (evalWithFuel stOrig.rule (4 * G.size) yF.1) 0 re) := by
    have hF1 : 4 * G.size = (4 * G.size - 1) + 1 := by have := x.2; omega
    have hF2 : 4 * G.size - 1 = (4 * G.size - 2) + 1 := by have := x.2; omega
    rw [hF1, evalWithFuel_succ, hr0]; dsimp only
    rw [hF2, evalWithFuel_succ, hrx0]; dsimp only
    have hy_e := evalWithFuel_indep hinv.wf (4 * G.size - 2) (4 * G.size) yF.1
      (lt_of_lt_of_le yF.2 hinv.nextId_ge) (hinv.orig_unproc yF (by omega)).1
      (by rw [hinv.orig_rank yF]; have := x.2; omega)
      (by rw [hinv.orig_rank yF]; have := x.2; omega)
    rw [hy_e, hslice_eq, ← hF2, ← hF1]
  have hy_lt : yF.1 < st.nextId := lt_of_lt_of_le (lt_of_lt_of_le yF.2 hinv.nextId_ge) hm.nextId_ge
  have hy_al : st.alive yF.1 = true := by
    rw [hm.alive_old yF.1 (lt_of_lt_of_le yF.2 hinv.nextId_ge)]
    have hne : yF.1 ≠ x.1 := by omega
    simp only [hne, ↓reduceIte]; exact (hinv.orig_unproc yF (by omega)).1
  have hy_rk : st.rank yF.1 = 4 * yF.1 := by
    rw [hm.rank_old yF.1 (lt_of_lt_of_le yF.2 hinv.nextId_ge)]; exact hinv.orig_rank yF
  have hy_len : st.len yF.1 = L := hm.len_old yF.1 (lt_of_lt_of_le yF.2 hinv.nextId_ge)
  have hq_lt : q < st.nextId := lt_of_lt_of_le hbm.1 hm.nextId_ge
  have hq_al : st.alive q = true := by
    rw [hm.alive_old q hbm.1]; have hne : q ≠ x.1 := by omega
    simp only [hne, ↓reduceIte]; exact hbm.2.1
  have hq_rk : 4 * (x.1 + 1) ≤ st.rank q := by
    rw [hm.rank_old q hbm.1]; exact hinv.proc_rank q hbm.1 hbm.2.1 hbm.2.2.1
  have hq_len : st.len q = e0 - b0 := by rw [hm.len_old q hbm.1]; exact hlenq0
  have hq_ne_y : q ≠ yF.1 := by omega
  set mres := markReachableAux G yF.1 st.reach st.steps
  have hry_true : mres.1 yF.1 = true :=
    (markReachableAux_spec G yF.1 st.reach st.steps hm.reach_closed).2.2.1 yF.2
  set st₀ : ConvState α G.size := { st with reach := mres.1, steps := mres.2 }
  -- Helper for evaluating `yF` under any `st'` agreeing with `st` on `< st.nextId \ {q}`
  have eval_y_of_agree : ∀ (st' : ConvState α G.size) (f : ℕ), 4 * yF.1 < f →
      (∀ id < st.nextId, id ≠ q → st'.rule id = st.rule id) →
      evalWithFuel st'.rule f yF.1 = evalWithFuel stOrig.rule (4 * G.size) yF.1 := by
    intro st' f hf hag
    have h1 : evalWithFuel st'.rule f yF.1 = evalWithFuel stOrig.rule f yF.1 := by
      refine evalWithFuel_eq_of_agree_lt (R := 4 * x.1) (st₂ := st') hinv.wf ?_ f yF.1
        (lt_of_lt_of_le yF.2 hinv.nextId_ge) (hinv.orig_unproc yF (by omega)).1
        (by rw [hinv.orig_rank yF]; exact hf) (by rw [hinv.orig_rank yF]; omega)
      intro id hid _ hrk
      have hidq : id ≠ q := fun heq => by
        subst heq; rw [hm.rank_old id hbm.1] at hq_rk; omega
      rw [hag id (lt_of_lt_of_le hid hm.nextId_ge) hidq]
      apply hm.rule_keep id hid; left
      intro hmem
      have hbm' := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach id).mp hmem
      have := hinv.proc_rank id hbm'.1 hbm'.2.1 hbm'.2.2.1; omega
    rw [h1]
    exact evalWithFuel_indep hinv.wf f (4 * G.size) yF.1
      (lt_of_lt_of_le yF.2 hinv.nextId_ge) (hinv.orig_unproc yF (by omega)).1
      (by rw [hinv.orig_rank yF]; exact hf) (by rw [hinv.orig_rank yF]; have := x.2; omega)
  have hF1 : 4 * G.size = (4 * G.size - 1) + 1 := by have := x.2; omega
  have hF2 : 4 * G.size - 1 = (4 * G.size - 2) + 1 := by have := x.2; omega
  have hF3 : 4 * G.size - 2 = (4 * G.size - 3) + 1 := by have := x.2; omega
  unfold processCase2One
  dsimp only
  by_cases hboth : rb = 0 ∧ re = 0
  · -- Branch 1: `rb = 0 ∧ re = 0`, `q → y^{r'}` (`r' ≥ 3`)
    rcases hboth with ⟨hrb0, hre0⟩
    have hr'3 : 3 ≤ r' := hboth_ge3 hrb0 hre0
    have hcond : (decide (b0 % L = 0) && decide (e0 % L = 0)) = true := by
      simp [show b0 % L = 0 from hrb0, show e0 % L = 0 from hre0]
    simp only [hcond, ↓reduceIte]
    set stF : ConvState α G.size :=
      { st₀ with rule := updateFn st₀.rule q (.rep yF.1 r'), steps := st₀.steps + 2 }
    change MidInv G x stOrig qs A stF
    refine midInv_case2_finish hinv hunreach hm hy_lt_x le_rfl (by dsimp only [stF, st₀]; omega)
      rfl rfl (by dsimp only [stF, st₀, mres]; omega)
      (fun id _ => ⟨rfl, rfl, rfl, fun hne => by simp [stF, st₀, hne]⟩)
      (fun _ h1 h2 => by dsimp only [stF, st₀] at h2; omega)
      (fun _ h1 h2 => by dsimp only [stF, st₀] at h2; omega)
      (fun _ h1 h2 => by dsimp only [stF, st₀] at h2; omega)
      (fun _ h1 h2 => by dsimp only [stF, st₀] at h2; omega)
      ?_ (fun _ _ _ hr => by simp [stF] at hr) (by simp [stF, st₀, hy_rk]; omega) ?_ ?_
      (fun _ h1 h2 => by dsimp only [stF, st₀] at h2; omega) ?_
    · refine (nodeWF_rep_iff (y := yF.1) (r := r') (st := stF) (by simp [stF])).mpr
        ⟨hy_lt, hy_al, by dsimp only [stF, st₀]; omega, hr'3, by
          dsimp only [stF, st₀]
          rw [hq_len, hy_len]
          simp only [hrb0, hre0, ↓reduceIte, zero_add, add_zero] at hlen_decomp
          exact hlen_decomp⟩
    · rw [hq_orig_eval, hF1, evalWithFuel_succ]
      simp only [stF, st₀, updateFn_self, hrb0, hre0, ↓reduceIte, List.nil_append, List.append_nil]
      rw [eval_y_of_agree stF (4 * G.size - 1) (by have := x.2; omega)
        (fun id _ hne => by simp [stF, st₀, hne]), ← hF1]
    · refine stateReach_of_edge (stateNonTruncEdge_iff.mpr ?_)
      exact ⟨hq_lt, hy_lt, hq_al, hy_al, by simp [stF]⟩
    · intro u v hu huv
      rw [stateNonTruncEdge_iff] at huv
      rcases hu with rfl | hge
      · simp only [stF, updateFn_self] at huv; exact Or.inl huv.2.2.2.2
      · dsimp only [stF, st₀] at huv; omega
  · -- Branch 2: `¬ (rb = 0 ∧ re = 0)`
    have hcond : (decide (b0 % L = 0) && decide (e0 % L = 0)) = false := by
      by_cases h1 : b0 % L = 0 <;> by_cases h2 : e0 % L = 0
      · exact False.elim (hboth ⟨h1, h2⟩)
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    -- Package `vId, st₁`
    let stepV :=
      if r' = 1 then (yF.1, st₀)
      else
        let id := st₀.nextId
        let vRule := if r' = 2 then CollageRule.concat yF.1 yF.1 else CollageRule.rep yF.1 r'
        (id, { st₀ with
          nextId := id + 1
          rule := updateFn st₀.rule id vRule
          rank := updateFn st₀.rank id (4 * x.1 + 1)
          len := updateFn st₀.len id (r' * L)
          alive := updateFn st₀.alive id true
          steps := st₀.steps + 3 })
    set vId := stepV.1
    set st₁ := stepV.2
    have hst₁_next : st₁.nextId = st.nextId + (if r' = 1 then 0 else 1) := by
      dsimp only [st₁, stepV]; split_ifs <;> rfl
    have hst₁_ge : st.nextId ≤ st₁.nextId := by rw [hst₁_next]; split_ifs <;> omega
    have hst₁_le : st₁.nextId ≤ st.nextId + 1 := by rw [hst₁_next]; split_ifs <;> omega
    have hst₁_steps : st₁.steps ≤ mres.2 + 3 := by
      dsimp only [st₁, stepV, st₀]; split_ifs <;> dsimp only <;> omega
    have hst₁_buck : st₁.buckets = st.buckets := by
      dsimp only [st₁, stepV, st₀]; split_ifs <;> rfl
    have hst₁_reach : st₁.reach = mres.1 := by
      dsimp only [st₁, stepV, st₀]; split_ifs <;> rfl
    have hst₁_agree : ∀ id < st.nextId,
        st₁.rule id = st.rule id ∧ st₁.rank id = st.rank id ∧
        st₁.len id = st.len id ∧ st₁.alive id = st.alive id := by
      intro id hid
      dsimp only [st₁, stepV, st₀]
      by_cases hr1 : r' = 1
      · simp [hr1]
      · have hne : id ≠ st.nextId := by omega
        simp [hr1, hne]
    have hv_props : vId < st₁.nextId ∧ st₁.alive vId = true ∧ st₁.len vId = r' * L ∧
        st₁.rank vId ≤ 4 * x.1 + 1 ∧
        (r' = 1 → vId = yF.1) ∧
        (r' ≠ 1 → vId = st.nextId ∧ st₁.rank vId = 4 * x.1 + 1 ∧
          ((r' = 2 ∧ st₁.rule vId = .concat yF.1 yF.1) ∨
           (3 ≤ r' ∧ st₁.rule vId = .rep yF.1 r'))) := by
      by_cases hr1 : r' = 1
      · have hv_eq : vId = yF.1 := by dsimp only [vId, stepV]; simp only [hr1, ↓reduceIte]
        have hs_eq : st₁ = st₀ := by dsimp only [st₁, stepV]; simp only [hr1, ↓reduceIte]
        refine ⟨by rw [hv_eq, hs_eq]; exact hy_lt, by rw [hv_eq, hs_eq]; exact hy_al,
          by rw [hv_eq, hs_eq, hr1, one_mul]; exact hy_len,
          by rw [hv_eq, hs_eq]; dsimp only [st₀]; omega,
          fun _ => hv_eq, fun h => absurd hr1 h⟩
      · have hv_eq : vId = st.nextId := by
          dsimp only [vId, stepV, st₀]; simp only [hr1, ↓reduceIte]
        have hs_eq : st₁ = { st₀ with
          nextId := st.nextId + 1
          rule := updateFn st₀.rule st.nextId
            (if r' = 2 then .concat yF.1 yF.1 else .rep yF.1 r')
          rank := updateFn st₀.rank st.nextId (4 * x.1 + 1)
          len := updateFn st₀.len st.nextId (r' * L)
          alive := updateFn st₀.alive st.nextId true
          steps := st₀.steps + 3 } := by
          dsimp only [st₁, stepV, st₀]; simp only [hr1, ↓reduceIte]
        refine ⟨by rw [hv_eq, hs_eq]; dsimp only; omega, by simp [hv_eq, hs_eq],
          by simp [hv_eq, hs_eq], by simp [hv_eq, hs_eq],
          fun h => absurd h hr1, fun _ => ⟨hv_eq, by simp [hv_eq, hs_eq], ?_⟩⟩
        by_cases hr2 : r' = 2
        · left; exact ⟨hr2, by simp [hv_eq, hs_eq, hr2]⟩
        · right; exact ⟨by omega, by simp [hv_eq, hs_eq, hr2]⟩
    -- Helper: evaluate `vId` in any extension `stF` of `st₁` preserving `vId` and `< st.nextId`
    have heval_v : ∀ (stF : ConvState α G.size) (f : ℕ), 4 * x.1 + 1 < f →
        (∀ id < st.nextId, id ≠ q → stF.rule id = st.rule id) →
        (r' ≠ 1 → stF.rule vId = st₁.rule vId) →
        evalWithFuel stF.rule f vId =
          repeatStr (evalWithFuel stOrig.rule (4 * G.size) yF.1) r' := by
      intro stF f hf hag hagv
      by_cases hr1 : r' = 1
      · rw [hv_props.2.2.2.2.1 hr1, hr1, repeatStr_one]
        exact eval_y_of_agree stF f (by omega) hag
      · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        rw [evalWithFuel_succ, hagv hr1]
        rcases (hv_props.2.2.2.2.2 hr1).2.2 with ⟨hr2, hrv⟩ | ⟨_, hrv⟩
        · rw [hrv]; dsimp only
          rw [eval_y_of_agree stF f' (by omega) hag, hr2]
          exact (repeatStr_two _).symm
        · rw [hrv]; dsimp only
          rw [eval_y_of_agree stF f' (by omega) hag]
    -- Helper: `NodeWF stF vId` when `r' ≠ 1` and `stF` extends `st₁`
    have hwf_v : ∀ (stF : ConvState α G.size), st₁.nextId ≤ stF.nextId →
        (∀ id < st₁.nextId, id ≠ q →
          stF.rule id = st₁.rule id ∧ stF.rank id = st₁.rank id ∧
          stF.len id = st₁.len id ∧ stF.alive id = st₁.alive id) →
        r' ≠ 1 → NodeWF stF vId := by
      intro stF hge hag hr1
      have hv_ne_q : vId ≠ q := by rw [(hv_props.2.2.2.2.2 hr1).1]; omega
      have hgv := hag vId hv_props.1 hv_ne_q
      have hgy := hag yF.1 (by omega) hq_ne_y.symm
      have hy_al1 : st₁.alive yF.1 = true := by rw [(hst₁_agree yF.1 hy_lt).2.2.2]; exact hy_al
      have hy_rk1 : st₁.rank yF.1 = 4 * yF.1 := by rw [(hst₁_agree yF.1 hy_lt).2.1]; exact hy_rk
      have hy_len1 : st₁.len yF.1 = L := by rw [(hst₁_agree yF.1 hy_lt).2.2.1]; exact hy_len
      rcases (hv_props.2.2.2.2.2 hr1).2.2 with ⟨hr2, hrv⟩ | ⟨hr3', hrv⟩
      · refine (nodeWF_concat_iff (y := yF.1) (z := yF.1) (st := stF) (hgv.1.trans hrv)).mpr
          ⟨by omega, by omega, by rw [hgy.2.2.2, hy_al1], by rw [hgy.2.2.2, hy_al1],
           by rw [hgy.2.1, hy_rk1, hgv.2.1, (hv_props.2.2.2.2.2 hr1).2.1]; omega,
           by rw [hgy.2.1, hy_rk1, hgv.2.1, (hv_props.2.2.2.2.2 hr1).2.1]; omega,
           by rw [hgv.2.2.1, hv_props.2.2.1, hgy.2.2.1, hy_len1, hr2]; omega⟩
      · refine (nodeWF_rep_iff (y := yF.1) (r := r') (st := stF) (hgv.1.trans hrv)).mpr
          ⟨by omega, by rw [hgy.2.2.2, hy_al1],
           by rw [hgy.2.1, hy_rk1, hgv.2.1, (hv_props.2.2.2.2.2 hr1).2.1]; omega,
           hr3', by rw [hgv.2.2.1, hv_props.2.2.1, hgy.2.2.1, hy_len1]⟩
    -- Helper: `StateReach vId stF yF.1` in any extension `stF` of `st₁`
    have hv_to_y : ∀ (stF : ConvState α G.size), st₁.nextId ≤ stF.nextId →
        (∀ id < st₁.nextId, id ≠ q →
          stF.rule id = st₁.rule id ∧ stF.alive id = st₁.alive id) →
        StateReach vId stF yF.1 := by
      intro stF hge hag
      by_cases hr1 : r' = 1
      · rw [hv_props.2.2.2.2.1 hr1]; exact stateReach_refl
      · have hv_ne_q : vId ≠ q := by rw [(hv_props.2.2.2.2.2 hr1).1]; omega
        have hgv := hag vId hv_props.1 hv_ne_q
        have hgy := hag yF.1 (by omega) hq_ne_y.symm
        have hy_al1 : st₁.alive yF.1 = true := by
          rw [(hst₁_agree yF.1 hy_lt).2.2.2]; exact hy_al
        refine stateReach_of_edge (stateNonTruncEdge_iff.mpr
          ⟨lt_of_lt_of_le hv_props.1 hge, by omega,
           by rw [hgv.2, hv_props.2.1], by rw [hgy.2, hy_al1], ?_⟩)
        rw [hgv.1]
        rcases (hv_props.2.2.2.2.2 hr1).2.2 with ⟨_, hrv⟩ | ⟨_, hrv⟩
        · rw [hrv]; exact Or.inl rfl
        · rw [hrv]
    -- Now split on `rb = 0`, `re = 0`, or neither
    by_cases hrb0 : rb = 0
    · have hre_ne : re ≠ 0 := fun h => hboth ⟨hrb0, h⟩
      rw [convState_ite_true (c := b0 % L = 0) hrb0]
      set wId := st₁.nextId
      set stF : ConvState α G.size :=
        { st₁ with
          nextId := wId + 1
          rule := updateFn (updateFn st₁.rule wId (.trunc yF.1 0 re)) q (.concat vId wId)
          rank := updateFn st₁.rank wId (4 * x.1 + 1)
          len := updateFn st₁.len wId re
          alive := updateFn st₁.alive wId true
          steps := st₁.steps + 4 }
      change MidInv G x stOrig qs A stF
      have hw_ne_q : wId ≠ q := by omega
      have hag1 : ∀ id < st₁.nextId, id ≠ q →
          stF.rule id = st₁.rule id ∧ stF.rank id = st₁.rank id ∧
          stF.len id = st₁.len id ∧ stF.alive id = st₁.alive id := by
        intro id hid hne
        have hnw : id ≠ wId := by omega
        simp [stF, hne, hnw]
      have hwf_w : NodeWF stF wId := by
        have hgy := hag1 yF.1 (by omega) hq_ne_y.symm
        refine (nodeWF_trunc_iff (y := yF.1) (b := 0) (e := re) (st := stF)
          (by simp [stF, hw_ne_q])).mpr
          ⟨by dsimp only [stF]; omega, by rw [hgy.2.2.2, (hst₁_agree yF.1 hy_lt).2.2.2, hy_al],
           by rw [hgy.2.1, (hst₁_agree yF.1 hy_lt).2.1, hy_rk]; simp [stF]; omega,
           by omega, by rw [hgy.2.2.1, (hst₁_agree yF.1 hy_lt).2.2.1, hy_len]; omega,
           by simp [stF]⟩
      have hnew_c : ∀ id, st.nextId ≤ id → id < stF.nextId →
          (r' ≠ 1 ∧ id = vId) ∨ id = wId := by
        intro id h1 h2
        by_cases h : id = wId
        · exact Or.inr h
        · left
          have hlt1 : id < wId := by dsimp only [stF, wId] at h2 h ⊢; omega
          by_cases hr1 : r' = 1
          · rw [hst₁_next] at hlt1; simp only [hr1, ↓reduceIte] at hlt1; omega
          · refine ⟨hr1, ?_⟩
            rw [(hv_props.2.2.2.2.2 hr1).1]
            rw [hst₁_next] at hlt1; simp only [hr1, ↓reduceIte] at hlt1; omega
      have hv_alF : stF.alive vId = true := by
        have hvnw : vId ≠ wId := by omega
        simp [stF, hvnw, hv_props.2.1]
      have hq_to_v : StateReach q stF vId :=
        stateReach_of_edge (stateNonTruncEdge_iff.mpr
          ⟨by dsimp only [stF]; omega, by dsimp only [stF]; omega,
           by simp [stF, hw_ne_q.symm, (hst₁_agree q hq_lt).2.2.2, hq_al], hv_alF,
           by simp [stF]⟩)
      have hq_to_w : StateReach q stF wId :=
        stateReach_of_edge (stateNonTruncEdge_iff.mpr
          ⟨by dsimp only [stF]; omega, by dsimp only [stF]; omega,
           by simp [stF, hw_ne_q.symm, (hst₁_agree q hq_lt).2.2.2, hq_al],
           by simp [stF], by simp [stF]⟩)
      refine midInv_case2_finish hinv hunreach hm hy_lt_x
        (by dsimp only [stF]; omega) (by dsimp only [stF]; omega) hst₁_buck hst₁_reach
        (by dsimp only [stF, mres] at hst₁_steps ⊢; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro id hid
        have hnw : id ≠ wId := by omega
        have hag0 := hst₁_agree id hid
        exact ⟨by simp [stF, hnw, hag0.2.1], by simp [stF, hnw, hag0.2.2.1],
          by simp [stF, hnw, hag0.2.2.2], fun hne => by simp [stF, hne, hnw, hag0.1]⟩
      · intro id h1 h2
        rcases hnew_c id h1 h2 with ⟨_, rfl⟩ | rfl
        · exact hv_alF
        · simp [stF]
      · intro id h1 h2
        rcases hnew_c id h1 h2 with ⟨hr1, rfl⟩ | rfl
        · have hvnw : vId ≠ wId := by omega
          simp [stF, hvnw, (hv_props.2.2.2.2.2 hr1).2.1]; omega
        · simp [stF]; omega
      · intro id h1 h2
        rcases hnew_c id h1 h2 with ⟨hr1, rfl⟩ | rfl
        · exact hwf_v stF (by dsimp only [stF]; omega) hag1 hr1
        · exact hwf_w
      · intro id h1 h2 w _ hwr b e hr
        rcases hnew_c id h1 h2 with ⟨hr1, rfl⟩ | rfl
        · have hvnq : vId ≠ q := by rw [(hv_props.2.2.2.2.2 hr1).1]; omega
          rw [(hag1 vId hv_props.1 hvnq).1] at hr
          rcases (hv_props.2.2.2.2.2 hr1).2.2 with ⟨_, hrv⟩ | ⟨_, hrv⟩ <;>
            (rw [hrv] at hr; cases hr)
        · simp only [stF, updateFn_of_ne _ hw_ne_q, updateFn_self] at hr
          injection hr with heq; rw [← heq, hst₁_reach, hry_true] at hwr
          exact Bool.false_ne_true hwr.symm
      · have hvnw : vId ≠ wId := by omega
        have hqnw : q ≠ wId := hw_ne_q.symm
        refine (nodeWF_concat_iff (y := vId) (z := wId) (st := stF) (by simp [stF])).mpr
          ⟨by dsimp only [stF]; omega, by dsimp only [stF]; omega, hv_alF, by simp [stF],
           by simp only [stF, updateFn_of_ne _ hvnw, updateFn_of_ne _ hqnw,
                (hst₁_agree q hq_lt).2.1]; omega,
           by simp only [stF, updateFn_self, updateFn_of_ne _ hqnw,
                (hst₁_agree q hq_lt).2.1]; omega,
           by simp only [stF, updateFn_of_ne _ hvnw, updateFn_self, updateFn_of_ne _ hqnw,
                (hst₁_agree q hq_lt).2.2.1, hv_props.2.2.1, hq_len]
              simp only [hrb0, hre_ne, ↓reduceIte, zero_add] at hlen_decomp; omega⟩
      · intro _ _ _ hr; simp [stF] at hr
      · have hvnw : vId ≠ wId := by omega
        simp only [stF, updateFn_self, updateFn_of_ne _ hvnw]; omega
      · rw [hq_orig_eval, hF1, evalWithFuel_succ]
        simp only [stF, updateFn_self, hrb0, hre_ne, ↓reduceIte, List.nil_append]
        have hag_old : ∀ id < st.nextId, id ≠ q → stF.rule id = st.rule id :=
          fun id hid hne => by rw [(hag1 id (by omega) hne).1, (hst₁_agree id hid).1]
        have hv_e := heval_v stF (4 * G.size - 1) (by have := x.2; omega) hag_old
          (fun hr1 => (hag1 vId hv_props.1 (by rw [(hv_props.2.2.2.2.2 hr1).1]; omega)).1)
        have hw_e : evalWithFuel stF.rule (4 * G.size - 1) wId =
            slice (evalWithFuel stOrig.rule (4 * G.size) yF.1) 0 re := by
          rw [hF2, evalWithFuel_succ]; simp only [stF, updateFn_of_ne _ hw_ne_q, updateFn_self]
          rw [eval_y_of_agree stF (4 * G.size - 2) (by have := x.2; omega) hag_old]
        rw [hv_e, hw_e, ← hF1]
      · exact stateReach_trans hq_to_v (hv_to_y stF (by dsimp only [stF]; omega)
          (fun id hid hne => ⟨(hag1 id hid hne).1, (hag1 id hid hne).2.2.2⟩))
      · intro id h1 h2
        rcases hnew_c id h1 h2 with ⟨_, rfl⟩ | rfl
        · exact hq_to_v
        · exact hq_to_w
      · intro u v hu huv
        rw [stateNonTruncEdge_iff] at huv
        rcases hu with rfl | hge
        · simp only [stF, updateFn_self] at huv
          rcases huv.2.2.2.2 with rfl | rfl
          · by_cases hr1 : r' = 1
            · exact Or.inl (hv_props.2.2.2.2.1 hr1)
            · right; rw [(hv_props.2.2.2.2.2 hr1).1]
          · right; dsimp only [wId]; omega
        · rcases hnew_c u hge huv.1 with ⟨hr1, rfl⟩ | rfl
          · have hvnq : vId ≠ q := by rw [(hv_props.2.2.2.2.2 hr1).1]; omega
            rw [(hag1 vId hv_props.1 hvnq).1] at huv
            rcases (hv_props.2.2.2.2.2 hr1).2.2 with ⟨_, hrv⟩ | ⟨_, hrv⟩ <;> rw [hrv] at huv
            · rcases huv.2.2.2.2 with rfl | rfl <;> exact Or.inl rfl
            · exact Or.inl huv.2.2.2.2
          · simp only [stF, updateFn_of_ne _ hw_ne_q, updateFn_self] at huv
            exact False.elim huv.2.2.2.2
    · rw [convState_ite_false (c := b0 % L = 0) hrb0]
      by_cases hre0 : re = 0
      · -- Branch 2b: `rb ≠ 0 ∧ re = 0`
        rw [convState_ite_true (c := e0 % L = 0) hre0]
        set uId := st₁.nextId
        set stF : ConvState α G.size :=
          { st₁ with
            nextId := uId + 1
            rule := updateFn (updateFn st₁.rule uId (.trunc yF.1 rb L)) q (.concat uId vId)
            rank := updateFn st₁.rank uId (4 * x.1 + 1)
            len := updateFn st₁.len uId (L - rb)
            alive := updateFn st₁.alive uId true
            steps := st₁.steps + 4 }
        change MidInv G x stOrig qs A stF
        have hu_ne_q : uId ≠ q := by omega
        have hag1 : ∀ id < st₁.nextId, id ≠ q →
            stF.rule id = st₁.rule id ∧ stF.rank id = st₁.rank id ∧
            stF.len id = st₁.len id ∧ stF.alive id = st₁.alive id := by
          intro id hid hne
          have hnu : id ≠ uId := by omega
          simp [stF, hne, hnu]
        have hwf_u : NodeWF stF uId := by
          have hgy := hag1 yF.1 (by omega) hq_ne_y.symm
          refine (nodeWF_trunc_iff (y := yF.1) (b := rb) (e := L) (st := stF)
            (by simp [stF, hu_ne_q])).mpr
            ⟨by dsimp only [stF]; omega,
             by rw [hgy.2.2.2, (hst₁_agree yF.1 hy_lt).2.2.2, hy_al],
             by rw [hgy.2.1, (hst₁_agree yF.1 hy_lt).2.1, hy_rk]; simp [stF]; omega,
             hrb_lt, by rw [hgy.2.2.1, (hst₁_agree yF.1 hy_lt).2.2.1, hy_len], by simp [stF]⟩
        have hnew_c : ∀ id, st.nextId ≤ id → id < stF.nextId →
            (r' ≠ 1 ∧ id = vId) ∨ id = uId := by
          intro id h1 h2
          by_cases h : id = uId
          · exact Or.inr h
          · left
            have hlt1 : id < uId := by dsimp only [stF, uId] at h2 h ⊢; omega
            by_cases hr1 : r' = 1
            · rw [hst₁_next] at hlt1; simp only [hr1, ↓reduceIte] at hlt1; omega
            · refine ⟨hr1, ?_⟩
              rw [(hv_props.2.2.2.2.2 hr1).1]
              rw [hst₁_next] at hlt1; simp only [hr1, ↓reduceIte] at hlt1; omega
        have hv_alF : stF.alive vId = true := by
          have hvnu : vId ≠ uId := by omega
          simp [stF, hvnu, hv_props.2.1]
        have hq_to_v : StateReach q stF vId :=
          stateReach_of_edge (stateNonTruncEdge_iff.mpr
            ⟨by dsimp only [stF]; omega, by dsimp only [stF]; omega,
             by simp [stF, hu_ne_q.symm, (hst₁_agree q hq_lt).2.2.2, hq_al], hv_alF,
             by simp [stF]⟩)
        have hq_to_u : StateReach q stF uId :=
          stateReach_of_edge (stateNonTruncEdge_iff.mpr
            ⟨by dsimp only [stF]; omega, by dsimp only [stF]; omega,
             by simp [stF, hu_ne_q.symm, (hst₁_agree q hq_lt).2.2.2, hq_al],
             by simp [stF], by simp [stF]⟩)
        refine midInv_case2_finish hinv hunreach hm hy_lt_x
          (by dsimp only [stF]; omega) (by dsimp only [stF]; omega) hst₁_buck hst₁_reach
          (by dsimp only [stF, mres] at hst₁_steps ⊢; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro id hid
          have hnu : id ≠ uId := by omega
          have hag0 := hst₁_agree id hid
          exact ⟨by simp [stF, hnu, hag0.2.1], by simp [stF, hnu, hag0.2.2.1],
            by simp [stF, hnu, hag0.2.2.2], fun hne => by simp [stF, hne, hnu, hag0.1]⟩
        · intro id h1 h2
          rcases hnew_c id h1 h2 with ⟨_, rfl⟩ | rfl
          · exact hv_alF
          · simp [stF]
        · intro id h1 h2
          rcases hnew_c id h1 h2 with ⟨hr1, rfl⟩ | rfl
          · have hvnu : vId ≠ uId := by omega
            simp [stF, hvnu, (hv_props.2.2.2.2.2 hr1).2.1]; omega
          · simp [stF]; omega
        · intro id h1 h2
          rcases hnew_c id h1 h2 with ⟨hr1, rfl⟩ | rfl
          · exact hwf_v stF (by dsimp only [stF]; omega) hag1 hr1
          · exact hwf_u
        · intro id h1 h2 w _ hwr b e hr
          rcases hnew_c id h1 h2 with ⟨hr1, rfl⟩ | rfl
          · have hvnq : vId ≠ q := by rw [(hv_props.2.2.2.2.2 hr1).1]; omega
            rw [(hag1 vId hv_props.1 hvnq).1] at hr
            rcases (hv_props.2.2.2.2.2 hr1).2.2 with ⟨_, hrv⟩ | ⟨_, hrv⟩ <;>
              (rw [hrv] at hr; cases hr)
          · simp only [stF, updateFn_of_ne _ hu_ne_q, updateFn_self] at hr
            injection hr with heq; rw [← heq, hst₁_reach, hry_true] at hwr
            exact Bool.false_ne_true hwr.symm
        · have hvnu : vId ≠ uId := by omega
          have hqnu : q ≠ uId := hu_ne_q.symm
          refine (nodeWF_concat_iff (y := uId) (z := vId) (st := stF) (by simp [stF])).mpr
            ⟨by dsimp only [stF]; omega, by dsimp only [stF]; omega, by simp [stF], hv_alF,
             by simp only [stF, updateFn_self, updateFn_of_ne _ hqnu,
                  (hst₁_agree q hq_lt).2.1]; omega,
             by simp only [stF, updateFn_of_ne _ hvnu, updateFn_of_ne _ hqnu,
                  (hst₁_agree q hq_lt).2.1]; omega,
             by simp only [stF, updateFn_of_ne _ hvnu, updateFn_self, updateFn_of_ne _ hqnu,
                  (hst₁_agree q hq_lt).2.2.1, hv_props.2.2.1, hq_len]
                simp only [hrb0, hre0, ↓reduceIte, add_zero] at hlen_decomp; omega⟩
        · intro _ _ _ hr; simp [stF] at hr
        · have hvnu : vId ≠ uId := by omega
          simp only [stF, updateFn_self, updateFn_of_ne _ hvnu]; omega
        · rw [hq_orig_eval, hF1, evalWithFuel_succ]
          simp only [stF, updateFn_self, hrb0, hre0, ↓reduceIte, List.append_nil]
          have hag_old : ∀ id < st.nextId, id ≠ q → stF.rule id = st.rule id :=
            fun id hid hne => by rw [(hag1 id (by omega) hne).1, (hst₁_agree id hid).1]
          have hv_e := heval_v stF (4 * G.size - 1) (by have := x.2; omega) hag_old
            (fun hr1 => (hag1 vId hv_props.1 (by rw [(hv_props.2.2.2.2.2 hr1).1]; omega)).1)
          have hu_e : evalWithFuel stF.rule (4 * G.size - 1) uId =
              slice (evalWithFuel stOrig.rule (4 * G.size) yF.1) rb L := by
            rw [hF2, evalWithFuel_succ]; simp only [stF, updateFn_of_ne _ hu_ne_q, updateFn_self]
            rw [eval_y_of_agree stF (4 * G.size - 2) (by have := x.2; omega) hag_old]
          rw [hu_e, hv_e, ← hF1]
        · exact stateReach_trans hq_to_v (hv_to_y stF (by dsimp only [stF]; omega)
            (fun id hid hne => ⟨(hag1 id hid hne).1, (hag1 id hid hne).2.2.2⟩))
        · intro id h1 h2
          rcases hnew_c id h1 h2 with ⟨_, rfl⟩ | rfl
          · exact hq_to_v
          · exact hq_to_u
        · intro u v hu huv
          rw [stateNonTruncEdge_iff] at huv
          rcases hu with rfl | hge
          · simp only [stF, updateFn_self] at huv
            rcases huv.2.2.2.2 with rfl | rfl
            · right; dsimp only [uId]; omega
            · by_cases hr1 : r' = 1
              · exact Or.inl (hv_props.2.2.2.2.1 hr1)
              · right; rw [(hv_props.2.2.2.2.2 hr1).1]
          · rcases hnew_c u hge huv.1 with ⟨hr1, rfl⟩ | rfl
            · have hvnq : vId ≠ q := by rw [(hv_props.2.2.2.2.2 hr1).1]; omega
              rw [(hag1 vId hv_props.1 hvnq).1] at huv
              rcases (hv_props.2.2.2.2.2 hr1).2.2 with ⟨_, hrv⟩ | ⟨_, hrv⟩ <;> rw [hrv] at huv
              · rcases huv.2.2.2.2 with rfl | rfl <;> exact Or.inl rfl
              · exact Or.inl huv.2.2.2.2
            · simp only [stF, updateFn_of_ne _ hu_ne_q, updateFn_self] at huv
              exact False.elim huv.2.2.2.2
      · -- Branch 2c: `rb ≠ 0 ∧ re ≠ 0`
        rw [convState_ite_false (c := e0 % L = 0) hre0]
        set uId := st₁.nextId
        set wId := st₁.nextId + 1
        set mId := st₁.nextId + 2
        set stF : ConvState α G.size :=
          { st₁ with
            nextId := st₁.nextId + 3
            rule := updateFn (updateFn (updateFn (updateFn st₁.rule uId (.trunc yF.1 rb L))
                      wId (.trunc yF.1 0 re)) mId (.concat uId vId)) q (.concat mId wId)
            rank := updateFn (updateFn (updateFn st₁.rank uId (4 * x.1 + 1))
                      wId (4 * x.1 + 1)) mId (4 * x.1 + 2)
            len := updateFn (updateFn (updateFn st₁.len uId (L - rb)) wId re)
                      mId (L - rb + r' * L)
            alive := updateFn (updateFn (updateFn st₁.alive uId true) wId true) mId true
            steps := st₁.steps + 8 }
        change MidInv G x stOrig qs A stF
        have hu_ne_q : uId ≠ q := by omega
        have hw_ne_q : wId ≠ q := by omega
        have hm_ne_q : mId ≠ q := by omega
        have hag1 : ∀ id < st₁.nextId, id ≠ q →
            stF.rule id = st₁.rule id ∧ stF.rank id = st₁.rank id ∧
            stF.len id = st₁.len id ∧ stF.alive id = st₁.alive id := by
          intro id hid hne
          have h1 : id ≠ uId := by omega
          have h2 : id ≠ wId := by omega
          have h3 : id ≠ mId := by omega
          simp [stF, hne, h1, h2, h3]
        have hnew_c : ∀ id, st.nextId ≤ id → id < stF.nextId →
            (r' ≠ 1 ∧ id = vId) ∨ id = uId ∨ id = wId ∨ id = mId := by
          intro id h1 h2
          by_cases hm_eq : id = mId
          · exact Or.inr (Or.inr (Or.inr hm_eq))
          · by_cases hw_eq : id = wId
            · exact Or.inr (Or.inr (Or.inl hw_eq))
            · by_cases hu_eq : id = uId
              · exact Or.inr (Or.inl hu_eq)
              · left
                have hlt1 : id < uId := by
                  dsimp only [stF, uId, wId, mId] at h2 hu_eq hw_eq hm_eq ⊢; omega
                by_cases hr1 : r' = 1
                · rw [hst₁_next] at hlt1; simp only [hr1, ↓reduceIte] at hlt1; omega
                · refine ⟨hr1, ?_⟩
                  rw [(hv_props.2.2.2.2.2 hr1).1]
                  rw [hst₁_next] at hlt1; simp only [hr1, ↓reduceIte] at hlt1; omega
        have hu_ne_w : uId ≠ wId := by omega
        have hu_ne_m : uId ≠ mId := by omega
        have hw_ne_m : wId ≠ mId := by omega
        have hv_alF : stF.alive vId = true := by
          have h1 : vId ≠ uId := by omega
          have h2 : vId ≠ wId := by omega
          have h3 : vId ≠ mId := by omega
          simp [stF, h1, h2, h3, hv_props.2.1]
        have hu_alF : stF.alive uId = true := by simp [stF, hu_ne_w, hu_ne_m]
        have hw_alF : stF.alive wId = true := by simp [stF, hw_ne_m]
        have hm_alF : stF.alive mId = true := by simp [stF]
        have hq_alF : stF.alive q = true := by
          simp [stF, hu_ne_q.symm, hw_ne_q.symm, hm_ne_q.symm, (hst₁_agree q hq_lt).2.2.2, hq_al]
        have hq_to_m : StateReach q stF mId :=
          stateReach_of_edge (stateNonTruncEdge_iff.mpr
            ⟨by dsimp only [stF]; omega, by dsimp only [stF]; omega, hq_alF, hm_alF,
             by simp [stF]⟩)
        have hq_to_w : StateReach q stF wId :=
          stateReach_of_edge (stateNonTruncEdge_iff.mpr
            ⟨by dsimp only [stF]; omega, by dsimp only [stF]; omega, hq_alF, hw_alF,
             by simp [stF]⟩)
        have hm_to_u : StateReach mId stF uId :=
          stateReach_of_edge (stateNonTruncEdge_iff.mpr
            ⟨by dsimp only [stF]; omega, by dsimp only [stF]; omega, hm_alF, hu_alF,
             by simp [stF, hm_ne_q]⟩)
        have hm_to_v : StateReach mId stF vId :=
          stateReach_of_edge (stateNonTruncEdge_iff.mpr
            ⟨by dsimp only [stF]; omega, by dsimp only [stF]; omega, hm_alF, hv_alF,
             by simp [stF, hm_ne_q]⟩)
        have hwf_u : NodeWF stF uId := by
          have hgy := hag1 yF.1 (by omega) hq_ne_y.symm
          refine (nodeWF_trunc_iff (y := yF.1) (b := rb) (e := L) (st := stF)
            (by simp [stF, hu_ne_q, hu_ne_w, hu_ne_m])).mpr
            ⟨by dsimp only [stF]; omega,
             by rw [hgy.2.2.2, (hst₁_agree yF.1 hy_lt).2.2.2, hy_al],
             by rw [hgy.2.1, (hst₁_agree yF.1 hy_lt).2.1, hy_rk]
                simp [stF, hu_ne_w, hu_ne_m]; omega,
             hrb_lt, by rw [hgy.2.2.1, (hst₁_agree yF.1 hy_lt).2.2.1, hy_len],
             by simp [stF, hu_ne_w, hu_ne_m]⟩
        have hwf_w : NodeWF stF wId := by
          have hgy := hag1 yF.1 (by omega) hq_ne_y.symm
          refine (nodeWF_trunc_iff (y := yF.1) (b := 0) (e := re) (st := stF)
            (by simp [stF, hw_ne_q, hw_ne_m])).mpr
            ⟨by dsimp only [stF]; omega,
             by rw [hgy.2.2.2, (hst₁_agree yF.1 hy_lt).2.2.2, hy_al],
             by rw [hgy.2.1, (hst₁_agree yF.1 hy_lt).2.1, hy_rk]
                simp [stF, hw_ne_m]; omega,
             by omega, by rw [hgy.2.2.1, (hst₁_agree yF.1 hy_lt).2.2.1, hy_len]; omega,
             by simp [stF, hw_ne_m]⟩
        have hwf_m : NodeWF stF mId := by
          have h1 : vId ≠ uId := by omega
          have h2 : vId ≠ wId := by omega
          have h3 : vId ≠ mId := by omega
          refine (nodeWF_concat_iff (y := uId) (z := vId) (st := stF)
            (by simp [stF, hm_ne_q])).mpr
            ⟨by dsimp only [stF]; omega, by dsimp only [stF]; omega, hu_alF, hv_alF,
             by simp [stF, hu_ne_w, hu_ne_m],
             by simp only [stF, updateFn_self, updateFn_of_ne _ h1, updateFn_of_ne _ h2,
                  updateFn_of_ne _ h3]; omega,
             by simp [stF, hu_ne_w, hu_ne_m, h1, h2, h3, hv_props.2.2.1]⟩
        refine midInv_case2_finish hinv hunreach hm hy_lt_x
          (by dsimp only [stF]; omega) (by dsimp only [stF]; omega) hst₁_buck hst₁_reach
          (by dsimp only [stF, mres] at hst₁_steps ⊢; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro id hid
          have h1 : id ≠ uId := by omega
          have h2 : id ≠ wId := by omega
          have h3 : id ≠ mId := by omega
          have hag0 := hst₁_agree id hid
          exact ⟨by simp [stF, h1, h2, h3, hag0.2.1], by simp [stF, h1, h2, h3, hag0.2.2.1],
            by simp [stF, h1, h2, h3, hag0.2.2.2],
            fun hne => by simp [stF, hne, h1, h2, h3, hag0.1]⟩
        · intro id h1 h2
          rcases hnew_c id h1 h2 with ⟨_, rfl⟩ | rfl | rfl | rfl
          · exact hv_alF
          · exact hu_alF
          · exact hw_alF
          · exact hm_alF
        · intro id h1 h2
          rcases hnew_c id h1 h2 with ⟨hr1, rfl⟩ | rfl | rfl | rfl
          · have h1' : vId ≠ uId := by omega
            have h2' : vId ≠ wId := by omega
            have h3' : vId ≠ mId := by omega
            simp [stF, h1', h2', h3', (hv_props.2.2.2.2.2 hr1).2.1]; omega
          · simp [stF, hu_ne_w, hu_ne_m]; omega
          · simp [stF, hw_ne_m]; omega
          · simp [stF]; omega
        · intro id h1 h2
          rcases hnew_c id h1 h2 with ⟨hr1, rfl⟩ | rfl | rfl | rfl
          · exact hwf_v stF (by dsimp only [stF]; omega) hag1 hr1
          · exact hwf_u
          · exact hwf_w
          · exact hwf_m
        · intro id h1 h2 w _ hwr b e hr
          rcases hnew_c id h1 h2 with ⟨hr1, rfl⟩ | rfl | rfl | rfl
          · have hvnq : vId ≠ q := by rw [(hv_props.2.2.2.2.2 hr1).1]; omega
            rw [(hag1 vId hv_props.1 hvnq).1] at hr
            rcases (hv_props.2.2.2.2.2 hr1).2.2 with ⟨_, hrv⟩ | ⟨_, hrv⟩ <;>
              (rw [hrv] at hr; cases hr)
          · simp only [stF, updateFn_of_ne _ hu_ne_q, updateFn_of_ne _ hu_ne_m,
              updateFn_of_ne _ hu_ne_w, updateFn_self] at hr
            injection hr with heq; rw [← heq, hst₁_reach, hry_true] at hwr
            exact Bool.false_ne_true hwr.symm
          · simp only [stF, updateFn_of_ne _ hw_ne_q, updateFn_of_ne _ hw_ne_m,
              updateFn_self] at hr
            injection hr with heq; rw [← heq, hst₁_reach, hry_true] at hwr
            exact Bool.false_ne_true hwr.symm
          · simp only [stF, updateFn_of_ne _ hm_ne_q, updateFn_self] at hr
            cases hr
        · refine (nodeWF_concat_iff (y := mId) (z := wId) (st := stF) (by simp [stF])).mpr
            ⟨by dsimp only [stF]; omega, by dsimp only [stF]; omega, hm_alF, hw_alF,
             by simp only [stF, updateFn_self, updateFn_of_ne _ hm_ne_q.symm,
                  updateFn_of_ne _ hw_ne_q.symm, updateFn_of_ne _ hu_ne_q.symm,
                  (hst₁_agree q hq_lt).2.1]; omega,
             by simp only [stF, updateFn_of_ne _ hw_ne_m, updateFn_self,
                  updateFn_of_ne _ hm_ne_q.symm, updateFn_of_ne _ hw_ne_q.symm,
                  updateFn_of_ne _ hu_ne_q.symm, (hst₁_agree q hq_lt).2.1]; omega,
             by simp only [stF, updateFn_self, updateFn_of_ne _ hw_ne_m,
                  updateFn_of_ne _ hm_ne_q.symm, updateFn_of_ne _ hw_ne_q.symm,
                  updateFn_of_ne _ hu_ne_q.symm, (hst₁_agree q hq_lt).2.2.1, hq_len]
                simp only [hrb0, hre0, ↓reduceIte] at hlen_decomp; omega⟩
        · intro _ _ _ hr; simp [stF] at hr
        · simp only [stF, updateFn_self, updateFn_of_ne _ hw_ne_m]; omega
        · rw [hq_orig_eval, hF1, evalWithFuel_succ]
          simp only [stF, updateFn_self, hrb0, hre0, ↓reduceIte]
          have hag_old : ∀ id < st.nextId, id ≠ q → stF.rule id = st.rule id :=
            fun id hid hne => by rw [(hag1 id (by omega) hne).1, (hst₁_agree id hid).1]
          have hv_e := heval_v stF (4 * G.size - 2) (by have := x.2; omega) hag_old
            (fun hr1 => (hag1 vId hv_props.1 (by rw [(hv_props.2.2.2.2.2 hr1).1]; omega)).1)
          have hu_e : evalWithFuel stF.rule (4 * G.size - 2) uId =
              slice (evalWithFuel stOrig.rule (4 * G.size) yF.1) rb L := by
            rw [hF3, evalWithFuel_succ]
            simp only [stF, updateFn_of_ne _ hu_ne_q, updateFn_of_ne _ hu_ne_m,
              updateFn_of_ne _ hu_ne_w, updateFn_self]
            rw [eval_y_of_agree stF (4 * G.size - 3) (by have := x.2; omega) hag_old]
          have hm_e : evalWithFuel stF.rule (4 * G.size - 1) mId =
              slice (evalWithFuel stOrig.rule (4 * G.size) yF.1) rb L ++
              repeatStr (evalWithFuel stOrig.rule (4 * G.size) yF.1) r' := by
            rw [hF2, evalWithFuel_succ]
            simp only [stF, updateFn_of_ne _ hm_ne_q, updateFn_self]
            rw [hu_e, hv_e]
          have hw_e : evalWithFuel stF.rule (4 * G.size - 1) wId =
              slice (evalWithFuel stOrig.rule (4 * G.size) yF.1) 0 re := by
            rw [hF2, evalWithFuel_succ]
            simp only [stF, updateFn_of_ne _ hw_ne_q, updateFn_of_ne _ hw_ne_m, updateFn_self]
            rw [eval_y_of_agree stF (4 * G.size - 2) (by have := x.2; omega) hag_old]
          rw [hm_e, hw_e, ← hF1]
        · exact stateReach_trans (stateReach_trans hq_to_m hm_to_v)
            (hv_to_y stF (by dsimp only [stF]; omega)
              (fun id hid hne => ⟨(hag1 id hid hne).1, (hag1 id hid hne).2.2.2⟩))
        · intro id h1 h2
          rcases hnew_c id h1 h2 with ⟨_, rfl⟩ | rfl | rfl | rfl
          · exact stateReach_trans hq_to_m hm_to_v
          · exact stateReach_trans hq_to_m hm_to_u
          · exact hq_to_w
          · exact hq_to_m
        · intro u v hu huv
          rw [stateNonTruncEdge_iff] at huv
          rcases hu with rfl | hge
          · simp only [stF, updateFn_self] at huv
            rcases huv.2.2.2.2 with rfl | rfl <;> [right; right] <;>
              dsimp only [mId, wId] <;> omega
          · rcases hnew_c u hge huv.1 with ⟨hr1, rfl⟩ | rfl | rfl | rfl
            · have hvnq : vId ≠ q := by rw [(hv_props.2.2.2.2.2 hr1).1]; omega
              rw [(hag1 vId hv_props.1 hvnq).1] at huv
              rcases (hv_props.2.2.2.2.2 hr1).2.2 with ⟨_, hrv⟩ | ⟨_, hrv⟩ <;> rw [hrv] at huv
              · rcases huv.2.2.2.2 with rfl | rfl <;> exact Or.inl rfl
              · exact Or.inl huv.2.2.2.2
            · simp only [stF, updateFn_of_ne _ hu_ne_q, updateFn_of_ne _ hu_ne_m,
                updateFn_of_ne _ hu_ne_w, updateFn_self] at huv
              exact False.elim huv.2.2.2.2
            · simp only [stF, updateFn_of_ne _ hw_ne_q, updateFn_of_ne _ hw_ne_m,
                updateFn_self] at huv
              exact False.elim huv.2.2.2.2
            · simp only [stF, updateFn_of_ne _ hm_ne_q, updateFn_self] at huv
              rcases huv.2.2.2.2 with rfl | rfl
              · right; dsimp only [uId]; omega
              · by_cases hr1 : r' = 1
                · exact Or.inl (hv_props.2.2.2.2.1 hr1)
                · right; rw [(hv_props.2.2.2.2.2 hr1).1]


end Case2

end Papers.arxiv_2509_11602
