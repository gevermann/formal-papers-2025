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

public import Papers.arxiv_2509_11602.CS2ICSCase2

import Mathlib.Tactic.Linarith

/-!
# Concatenation, Repetition, and Single-Node Step Proofs (Section 3)

This module proves invariant preservation for `processConcatLoop` and `processRepLoop`, defines
`processNode`, and proves `processNode_inv` for Theorem `theo:cs2ics` (`main.tex:295-365`).

## Main definitions

* `Papers.arxiv_2509_11602.processNode`: processes one original nonterminal `x` in the
  top-down sweep (`t = x + 1 → x`).

## Main results

* `Papers.arxiv_2509_11602.processNode_inv`: `processNode` preserves `ConvInv` from `x + 1`
  to `x`.
-/

public section

namespace Papers.arxiv_2509_11602

section LoopsAndNode

variable {α : Type*}

/-- Concatenation pass: handle Case-1 rules immediately and collect Case-3 rules into `A`. -/
def processConcatLoop {m : ℕ} (y z : Fin m) (Ly : ℕ) :
    List ℕ → List (ℕ × ℕ × ℕ) → ConvState α m → List (ℕ × ℕ × ℕ) × ConvState α m
  | [], acc, st => (acc, st)
  | q :: qs, acc, st =>
      let (b, e) := match st.rule q with | .trunc _ b e => (b, e) | _ => (0, 1)
      if e ≤ Ly then
        let st' : ConvState α m :=
          { st with
            rule := updateFn st.rule q (.trunc y.1 b e)
            buckets := pushBucket st.buckets y q
            steps := st.steps + 3 }
        processConcatLoop y z Ly qs acc st'
      else if Ly ≤ b then
        let st' : ConvState α m :=
          { st with
            rule := updateFn st.rule q (.trunc z.1 (b - Ly) (e - Ly))
            buckets := pushBucket st.buckets z q
            steps := st.steps + 3 }
        processConcatLoop y z Ly qs acc st'
      else
        processConcatLoop y z Ly qs ((q, Ly - b, e - Ly) :: acc)
          { st with steps := st.steps + 1 }

/-- Repetition pass: handle Case-1 and Case-2 rules and collect Case-3 rules into `A`. -/
def processRepLoop (G : CollageSystem α) (y : Fin G.size) (L baseRank : ℕ) :
    List ℕ → List (ℕ × ℕ × ℕ) → ConvState α G.size → List (ℕ × ℕ × ℕ) × ConvState α G.size
  | [], acc, st => (acc, st)
  | q :: qs, acc, st =>
      let (b, e) := match st.rule q with | .trunc _ b e => (b, e) | _ => (0, 1)
      let qb := b / L
      let qe := (e - 1) / L
      if qb = qe then
        let st' : ConvState α G.size :=
          { st with
            rule := updateFn st.rule q (.trunc y.1 (b - qb * L) (e - qb * L))
            buckets := pushBucket st.buckets y q
            steps := st.steps + 3 }
        processRepLoop G y L baseRank qs acc st'
      else if qe = qb + 1 then
        processRepLoop G y L baseRank qs
          ((q, (qb + 1) * L - b, e - (qb + 1) * L) :: acc)
          { st with steps := st.steps + 1 }
      else
        let st' := processCase2One G y L baseRank q b e st
        processRepLoop G y L baseRank qs acc st'

/-- Process one original nonterminal `x` in the top-down pass (`t = x + 1 → x`). -/
def processNode (G : CollageSystem α) (x : Fin G.size)
    (st : ConvState α G.size) : ConvState α G.size :=
  if st.reach x.1 then
    match hr : G.rule x with
    | .trunc y _ _ =>
        have hy : y < G.size := lt_trans (by have h := G.acyclic x; rw [hr] at h; exact h) x.2
        { st with
          buckets := pushBucket st.buckets ⟨y, hy⟩ x.1
          steps := st.steps + 2 }
    | _ => { st with steps := st.steps + 1 }
  else
    let qs := st.buckets x
    let st₀ : ConvState α G.size :=
      { st with
        alive := updateFn st.alive x.1 false
        buckets := clearBucket st.buckets x
        steps := st.steps + 1 }
    match hr : G.rule x with
    | .atomic a => processCase0Loop a qs st₀
    | .trunc y b' _ =>
        have hy : y < G.size := lt_trans (by have h := G.acyclic x; rw [hr] at h; exact h) x.2
        processCase1TruncLoop ⟨y, hy⟩ b' qs st₀
    | .concat y z =>
        have hac : y < x.1 ∧ z < x.1 := by have h := G.acyclic x; rw [hr] at h; exact h
        let yF : Fin G.size := ⟨y, lt_trans hac.1 x.2⟩
        let zF : Fin G.size := ⟨z, lt_trans hac.2 x.2⟩
        let Ly := st.len y
        let (A, st₁) := processConcatLoop yF zF Ly qs [] st₀
        processCase3 yF zF Ly (4 * x.1) A st₁
    | .rep y _ =>
        have hac : y < x.1 ∧ 3 ≤ _ := by have h := G.acyclic x; rw [hr] at h; exact h
        let yF : Fin G.size := ⟨y, lt_trans hac.1 x.2⟩
        let L := st.len y
        let (A, st₁) := processRepLoop G yF L (4 * x.1) qs [] st₀
        processCase3 yF yF L (4 * x.1) A st₁

/-! ### Helper: moving `q` from `todo` to `A` -/

private theorem midInv_move_to_A {G : CollageSystem α} {x : Fin G.size}
    {stOrig st : ConvState α G.size} {q s p : ℕ} {qs : List ℕ} {A : List (ℕ × ℕ × ℕ)}
    (hm : MidInv G x stOrig (q :: qs) A st) :
    MidInv G x stOrig qs ((q, s, p) :: A) { st with steps := st.steps + 1 } := by
  have hmem_iff : ∀ id, id ∈ qs ++ ((q, s, p) :: A).map Prod.fst ↔
      id ∈ (q :: qs) ++ A.map Prod.fst := by
    intro id; simp only [List.mem_append, List.map_cons, List.mem_cons]; tauto
  have hnd : (qs ++ ((q, s, p) :: A).map Prod.fst).Nodup := by
    have h0 := hm.pending_nodup
    simp only [List.cons_append, List.nodup_cons, List.mem_append] at h0
    rw [List.nodup_append] at h0 ⊢
    obtain ⟨hnot, hnd_qs, hnd_A, hdisj⟩ := h0
    refine ⟨hnd_qs, List.nodup_cons.mpr ⟨fun h => hnot (Or.inr h), hnd_A⟩, ?_⟩
    intro a ha b hb heq
    subst heq
    simp only [List.map_cons, List.mem_cons] at hb
    rcases hb with rfl | hb'
    · exact hnot (Or.inl ha)
    · exact hdisj a ha a hb' rfl
  set st' : ConvState α G.size := { st with steps := st.steps + 1 }
  have hwf' : ∀ id < st'.nextId, st'.alive id = true →
      id ∉ qs ++ ((q, s, p) :: A).map Prod.fst → NodeWF st' id := by
    intro id hid hal hnot
    have h0 := hm.wf id hid hal (by rwa [← hmem_iff])
    cases hr : st.rule id with
    | atomic a =>
      exact (nodeWF_atomic_iff (a := a) (st := st') hr).mpr ((nodeWF_atomic_iff hr).mp h0)
    | concat a b =>
      exact (nodeWF_concat_iff (y := a) (z := b) (st := st') hr).mpr ((nodeWF_concat_iff hr).mp h0)
    | rep a r =>
      exact (nodeWF_rep_iff (y := a) (r := r) (st := st') hr).mpr ((nodeWF_rep_iff hr).mp h0)
    | trunc a b e =>
      exact (nodeWF_trunc_iff (y := a) (b := b) (e := e) (st := st') hr).mpr
        ((nodeWF_trunc_iff hr).mp h0)
  have hsr' : ∀ u, StateReach G.start.1 st' u ↔ StateReach G.start.1 st u := fun u =>
    ⟨stateReach_mono (fun _ _ h =>
        (stateNonTruncEdge_iff (st := st)).mpr ((stateNonTruncEdge_iff (st := st')).mp h)),
     stateReach_mono (fun _ _ h =>
        (stateNonTruncEdge_iff (st := st')).mpr ((stateNonTruncEdge_iff (st := st)).mp h))⟩
  refine
    { nextId_ge := hm.nextId_ge
      pending_nodup := hnd
      pending_sub := fun id hid => hm.pending_sub id ((hmem_iff id).mp hid)
      alive_old := hm.alive_old
      alive_new := hm.alive_new
      rank_old := hm.rank_old
      rank_new := hm.rank_new
      len_old := hm.len_old
      rule_keep := fun id hid hcond => hm.rule_keep id hid (Or.imp_right (hmem_iff id).mp hcond)
      wf := hwf'
      eval_done := fun id hid hnot => hm.eval_done id hid (by rwa [← hmem_iff])
      done_children_lt := fun id hid hnot => hm.done_children_lt id hid (by rwa [← hmem_iff])
      reach_closed := hm.reach_closed
      reach_x_false := hm.reach_x_false
      reach_mono := hm.reach_mono
      reach_iff_unproc := fun u hu => by rw [hsr' u.1]; exact hm.reach_iff_unproc u hu
      reach_proc := fun id hid hal hge => (hsr' id).mpr (hm.reach_proc id hid hal hge)
      bucket_nodup := hm.bucket_nodup
      bucket_mem := hm.bucket_mem
      size_pot := by
        have := hm.size_pot; simp only [List.length_cons, st'] at this ⊢; omega
      time_pot := by
        have := hm.time_pot
        simp only [List.length_cons, st', Nat.mul_add, mul_one] at this ⊢
        omega }

/-! ### Helper: `evalWithFuel` on `< x` nodes after rewriting `q` -/

private theorem eval_lt_after_q_update {G : CollageSystem α} {x w : Fin G.size}
    {stOrig st : ConvState α G.size} {todo A} {q : ℕ}
    (hinv : ConvInv G (x.1 + 1) stOrig) (hunreach : stOrig.reach x.1 = false)
    (hm : MidCore G x stOrig todo A st) (hw : w.1 < x.1)
    (hqb : q ∈ stOrig.buckets x) (newRule : CollageRule α) (f : ℕ) (hf : 4 * w.1 < f) :
    evalWithFuel (updateFn st.rule q newRule) f w.1 =
      evalWithFuel stOrig.rule (4 * G.size) w.1 := by
  have hbm := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach q).mp hqb
  have hq_rk : 4 * (x.1 + 1) ≤ stOrig.rank q := hinv.proc_rank q hbm.1 hbm.2.1 hbm.2.2.1
  have hw_lt : w.1 < stOrig.nextId := lt_of_lt_of_le w.2 hinv.nextId_ge
  have hw_al : stOrig.alive w.1 = true := (hinv.orig_unproc w (by omega)).1
  have hw_rk : stOrig.rank w.1 = 4 * w.1 := hinv.orig_rank w
  have h1 : evalWithFuel (updateFn st.rule q newRule) f w.1 =
      evalWithFuel stOrig.rule f w.1 := by
    refine evalWithFuel_eq_of_agree_lt (R := 4 * x.1)
      (st₂ := { st with rule := updateFn st.rule q newRule })
      hinv.wf ?_ f w.1 hw_lt hw_al (by omega) (by omega)
    intro id hid _ hrk
    have hidq : id ≠ q := fun heq => by subst heq; omega
    dsimp only
    rw [updateFn_of_ne _ hidq]
    apply hm.rule_keep id hid; left
    intro hmem
    have hbm' := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach id).mp hmem
    have := hinv.proc_rank id hbm'.1 hbm'.2.1 hbm'.2.2.1; omega
  rw [h1]
  exact evalWithFuel_indep hinv.wf f (4 * G.size) w.1 hw_lt hw_al
    (by omega) (by have := x.2; omega)

/-! ### Concatenation loop invariant -/

private theorem processConcatLoop_inv (G : CollageSystem α) (x : Fin G.size)
    (stOrig : ConvState α G.size) (hinv : ConvInv G (x.1 + 1) stOrig)
    (hunreach : stOrig.reach x.1 = false) {y z : ℕ} (hrx : G.rule x = .concat y z)
    (hy_lt_x : y < x.1) (hz_lt_x : z < x.1) :
    let yF : Fin G.size := ⟨y, lt_trans hy_lt_x x.2⟩
    let zF : Fin G.size := ⟨z, lt_trans hz_lt_x x.2⟩
    ∀ (qs : List ℕ) (A : List (ℕ × ℕ × ℕ)) (st : ConvState α G.size),
      MidInv G x stOrig qs A st →
      Case3ListInv G yF zF stOrig A →
      let (A', st') := processConcatLoop yF zF (stOrig.len y) qs A st
      MidInv G x stOrig [] A' st' ∧ Case3ListInv G yF zF stOrig A' := by
  dsimp only
  set yF : Fin G.size := ⟨y, lt_trans hy_lt_x x.2⟩
  set zF : Fin G.size := ⟨z, lt_trans hz_lt_x x.2⟩
  set Ly := stOrig.len y
  have hrx0 : stOrig.rule x.1 = .concat y z := by
    rw [(hinv.orig_unproc x (Nat.lt_succ_self _)).2, hrx]
  have hwf_x0 := (nodeWF_concat_iff hrx0).mp
    (hinv.wf x.1 (lt_of_lt_of_le x.2 hinv.nextId_ge) (hinv.orig_unproc x (Nat.lt_succ_self _)).1)
  have hlen_wy : (evalWithFuel stOrig.rule (4 * G.size) y).length = Ly := by
    have := length_evalWithFuel hinv.wf (4 * G.size) y
      (lt_of_lt_of_le yF.2 hinv.nextId_ge)
      (hinv.orig_unproc yF (by dsimp only [yF]; omega)).1
      (by have := hinv.orig_rank yF; dsimp only [yF] at this; have := x.2; omega)
    exact this
  have hx_eval : evalWithFuel stOrig.rule (4 * G.size - 1) x.1 =
      evalWithFuel stOrig.rule (4 * G.size) y ++ evalWithFuel stOrig.rule (4 * G.size) z := by
    have hF1 : 4 * G.size - 1 = (4 * G.size - 2) + 1 := by have := x.2; omega
    rw [hF1, evalWithFuel_succ, hrx0]; dsimp only
    have hy_e := evalWithFuel_indep hinv.wf (4 * G.size - 2) (4 * G.size) y
      (lt_of_lt_of_le yF.2 hinv.nextId_ge)
      (hinv.orig_unproc yF (by dsimp only [yF]; omega)).1
      (by have := hinv.orig_rank yF; dsimp only [yF] at this; have := x.2; omega)
      (by have := hinv.orig_rank yF; dsimp only [yF] at this; have := x.2; omega)
    have hz_e := evalWithFuel_indep hinv.wf (4 * G.size - 2) (4 * G.size) z
      (lt_of_lt_of_le zF.2 hinv.nextId_ge)
      (hinv.orig_unproc zF (by dsimp only [zF]; omega)).1
      (by have := hinv.orig_rank zF; dsimp only [zF] at this; have := x.2; omega)
      (by have := hinv.orig_rank zF; dsimp only [zF] at this; have := x.2; omega)
    rw [hy_e, hz_e]
  intro qs
  induction qs with
  | nil => intro A st hm hc3; exact ⟨hm, hc3⟩
  | cons q qs ih =>
    intro A st hm hc3
    have hqb : q ∈ stOrig.buckets x := hm.pending_sub q (by simp)
    have hbm := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach q).mp hqb
    obtain ⟨b0, e0, hr0⟩ := hbm.2.2.2
    have hrst : st.rule q = .trunc x.1 b0 e0 := by
      rw [hm.rule_keep q hbm.1 (Or.inr (by simp)), hr0]
    have hwf_q0 := (nodeWF_trunc_iff hr0).mp (hinv.wf q hbm.1 hbm.2.1)
    rcases hwf_q0 with ⟨_, _, _, hb0e0, he0x, hlenq0⟩
    have hlenx0 : stOrig.len x.1 = Ly + stOrig.len z := hwf_x0.2.2.2.2.2.2
    have hq_rk : 4 * (x.1 + 1) ≤ st.rank q := by
      rw [hm.rank_old q hbm.1]; exact hinv.proc_rank q hbm.1 hbm.2.1 hbm.2.2.1
    have hq_al : st.alive q = true := by
      rw [hm.alive_old q hbm.1]; have hne : q ≠ x.1 := by omega
      simp only [hne, ↓reduceIte]; exact hbm.2.1
    have hq_len : st.len q = e0 - b0 := by rw [hm.len_old q hbm.1]; exact hlenq0
    have hq_orig_eval : evalWithFuel stOrig.rule (4 * G.size) q =
        slice (evalWithFuel stOrig.rule (4 * G.size) y ++
          evalWithFuel stOrig.rule (4 * G.size) z) b0 e0 := by
      have hF : 4 * G.size = (4 * G.size - 1) + 1 := by have := x.2; omega
      rw [hF, evalWithFuel_succ, hr0]; dsimp only; rw [hx_eval, ← hF]
    simp only [processConcatLoop, hrst]
    by_cases heLy : e0 ≤ Ly
    · -- Case 1a: `q → y[b0..e0)`
      have hy_lt : y < st.nextId := lt_of_lt_of_le (lt_of_lt_of_le yF.2 hinv.nextId_ge) hm.nextId_ge
      have hy_al : st.alive y = true := by
        rw [hm.alive_old y (lt_of_lt_of_le yF.2 hinv.nextId_ge)]
        have hne : y ≠ x.1 := by omega
        simp only [hne, ↓reduceIte]; exact (hinv.orig_unproc yF (by dsimp only [yF]; omega)).1
      have hy_rk : st.rank y = 4 * y := by
        rw [hm.rank_old y (lt_of_lt_of_le yF.2 hinv.nextId_ge)]
        simpa [yF] using hinv.orig_rank yF
      have hy_len : st.len y = Ly := hm.len_old y (lt_of_lt_of_le yF.2 hinv.nextId_ge)
      have hwf_new : NodeWF { st with rule := updateFn st.rule q (.trunc y b0 e0) } q :=
        (nodeWF_trunc_iff (y := y) (b := b0) (e := e0)
          (st := { st with rule := updateFn st.rule q (.trunc y b0 e0) }) (by simp)).mpr
          ⟨hy_lt, hy_al, by dsimp only; omega, hb0e0, by dsimp only; omega, by dsimp only; omega⟩
      have heval_q : evalWithFuel (updateFn st.rule q (.trunc y b0 e0)) (4 * G.size) q =
          evalWithFuel stOrig.rule (4 * G.size) q := by
        have hF : 4 * G.size = (4 * G.size - 1) + 1 := by have := x.2; omega
        rw [hq_orig_eval, hF, evalWithFuel_succ, updateFn_self]; dsimp only
        rw [eval_lt_after_q_update (w := yF) hinv hunreach hm.toMidCore hy_lt_x hqb _ _
          (by dsimp only [yF]; have := x.2; omega)]
        rw [← hF, slice_append_left (by rw [hlen_wy]; exact heLy)]
      have hst' : MidInv G x stOrig qs A
          { st with
            rule := updateFn st.rule q (.trunc y b0 e0)
            buckets := pushBucket st.buckets yF q
            steps := st.steps + 3 } := by
        refine midInv_rewrite_sink hinv hunreach hm (.trunc y b0 e0)
          (pushBucket st.buckets yF q) 3 hwf_new (by omega) heval_q ?_ ?_ ?_ ?_
        · intro w hw hwr
          by_cases hwy : w = yF
          · subst hwy
            rw [pushBucket_self, List.nodup_cons]
            refine ⟨fun hmem => ?_, hm.bucket_nodup yF hw hwr⟩
            have hbm' := (hm.bucket_mem yF hw hwr q).mp hmem
            obtain ⟨b1, e1, hr1⟩ := hbm'.2.2.2
            rw [hrst] at hr1; injection hr1 with heq; dsimp only [yF] at heq; omega
          · rw [pushBucket_of_ne _ hwy]; exact hm.bucket_nodup w hw hwr
        · intro w hw hwr id
          by_cases hwy : w = yF
          · subst hwy
            rw [pushBucket_self, List.mem_cons, hm.bucket_mem yF hw hwr id]
            by_cases hidq : id = q
            · subst hidq
              simp only [true_or, true_iff, updateFn_self]
              exact ⟨lt_of_lt_of_le hbm.1 hm.nextId_ge, hq_al, by omega, b0, e0, rfl⟩
            · simp [hidq]
          · rw [pushBucket_of_ne _ hwy, hm.bucket_mem w hw hwr id]
            by_cases hidq : id = q
            · subst hidq
              have hwx : w.1 ≠ x.1 := by omega
              have hwy' : w.1 ≠ y := fun h => hwy (Fin.ext h)
              simp [hrst, hwx.symm, hwy'.symm]
            · simp [hidq]
        · have hpush := activeCount_push (t := x.1) (y := yF) hy_lt_x st.buckets q
          have hsp := hm.size_pot; simp only [List.length_cons] at hsp; rw [hpush]; omega
        · have hpush := distPot_push (t := x.1) (y := yF) hy_lt_x st.buckets q
          have htp := hm.time_pot
          simp only [List.length_cons] at htp
          have hqm : 20 * (x.1 + 1) * (qs.length + 1) =
              20 * (x.1 + 1) * qs.length + 20 * (x.1 + 1) := by rw [Nat.mul_add, mul_one]
          rw [hpush]; dsimp only [yF] at *; omega
      simp only [heLy, ↓reduceIte]
      exact ih A _ hst' hc3
    · by_cases hLyb : Ly ≤ b0
      · -- Case 1b: `q → z[b0 - Ly .. e0 - Ly)`
        have hz_lt : z < st.nextId :=
          lt_of_lt_of_le (lt_of_lt_of_le zF.2 hinv.nextId_ge) hm.nextId_ge
        have hz_al : st.alive z = true := by
          rw [hm.alive_old z (lt_of_lt_of_le zF.2 hinv.nextId_ge)]
          have hne : z ≠ x.1 := by omega
          simp only [hne, ↓reduceIte]; exact (hinv.orig_unproc zF (by dsimp only [zF]; omega)).1
        have hz_rk : st.rank z = 4 * z := by
          rw [hm.rank_old z (lt_of_lt_of_le zF.2 hinv.nextId_ge)]
          simpa [zF] using hinv.orig_rank zF
        have hz_len : st.len z = stOrig.len z := hm.len_old z (lt_of_lt_of_le zF.2 hinv.nextId_ge)
        have hwf_new : NodeWF
            { st with rule := updateFn st.rule q (.trunc z (b0 - Ly) (e0 - Ly)) } q :=
          (nodeWF_trunc_iff (y := z) (b := b0 - Ly) (e := e0 - Ly)
            (st := { st with rule := updateFn st.rule q (.trunc z (b0 - Ly) (e0 - Ly)) })
            (by simp)).mpr
            ⟨hz_lt, hz_al, by dsimp only; omega, by omega, by dsimp only; omega,
              by dsimp only; omega⟩
        have heval_q :
            evalWithFuel (updateFn st.rule q (.trunc z (b0 - Ly) (e0 - Ly))) (4 * G.size) q =
              evalWithFuel stOrig.rule (4 * G.size) q := by
          have hF : 4 * G.size = (4 * G.size - 1) + 1 := by have := x.2; omega
          rw [hq_orig_eval, hF, evalWithFuel_succ, updateFn_self]; dsimp only
          rw [eval_lt_after_q_update (w := zF) hinv hunreach hm.toMidCore hz_lt_x hqb _ _
            (by dsimp only [zF]; have := x.2; omega)]
          rw [← hF, slice_append_right (by rw [hlen_wy]; exact hLyb), hlen_wy]
        have hst' : MidInv G x stOrig qs A
            { st with
              rule := updateFn st.rule q (.trunc z (b0 - Ly) (e0 - Ly))
              buckets := pushBucket st.buckets zF q
              steps := st.steps + 3 } := by
          refine midInv_rewrite_sink hinv hunreach hm (.trunc z (b0 - Ly) (e0 - Ly))
            (pushBucket st.buckets zF q) 3 hwf_new (by omega) heval_q ?_ ?_ ?_ ?_
          · intro w hw hwr
            by_cases hwz : w = zF
            · subst hwz
              rw [pushBucket_self, List.nodup_cons]
              refine ⟨fun hmem => ?_, hm.bucket_nodup zF hw hwr⟩
              have hbm' := (hm.bucket_mem zF hw hwr q).mp hmem
              obtain ⟨b1, e1, hr1⟩ := hbm'.2.2.2
              rw [hrst] at hr1; injection hr1 with heq; dsimp only [zF] at heq; omega
            · rw [pushBucket_of_ne _ hwz]; exact hm.bucket_nodup w hw hwr
          · intro w hw hwr id
            by_cases hwz : w = zF
            · subst hwz
              rw [pushBucket_self, List.mem_cons, hm.bucket_mem zF hw hwr id]
              by_cases hidq : id = q
              · subst hidq
                simp only [true_or, true_iff, updateFn_self]
                exact ⟨lt_of_lt_of_le hbm.1 hm.nextId_ge, hq_al, by omega,
                  b0 - Ly, e0 - Ly, rfl⟩
              · simp [hidq]
            · rw [pushBucket_of_ne _ hwz, hm.bucket_mem w hw hwr id]
              by_cases hidq : id = q
              · subst hidq
                have hwx : w.1 ≠ x.1 := by omega
                have hwz' : w.1 ≠ z := fun h => hwz (Fin.ext h)
                simp [hrst, hwx.symm, hwz'.symm]
              · simp [hidq]
          · have hpush := activeCount_push (t := x.1) (y := zF) hz_lt_x st.buckets q
            have hsp := hm.size_pot; simp only [List.length_cons] at hsp; rw [hpush]; omega
          · have hpush := distPot_push (t := x.1) (y := zF) hz_lt_x st.buckets q
            have htp := hm.time_pot
            simp only [List.length_cons] at htp
            have hqm : 20 * (x.1 + 1) * (qs.length + 1) =
                20 * (x.1 + 1) * qs.length + 20 * (x.1 + 1) := by rw [Nat.mul_add, mul_one]
            rw [hpush]; dsimp only [zF] at *; omega
        simp only [heLy, hLyb, ↓reduceIte]
        exact ih A _ hst' hc3
      · -- Case 3: crossing boundary `b0 < Ly < e0`
        simp only [heLy, hLyb, ↓reduceIte]
        have hcr : evalWithFuel stOrig.rule (4 * G.size) q =
            slice (evalWithFuel stOrig.rule (4 * G.size) y) (Ly - (Ly - b0)) Ly ++
            slice (evalWithFuel stOrig.rule (4 * G.size) z) 0 (e0 - Ly) := by
          rw [hq_orig_eval, ← slice_append_slice (b := Ly) (by omega) (by omega),
            slice_append_left (by rw [hlen_wy]),
            slice_append_right (by rw [hlen_wy]), hlen_wy,
            Nat.sub_self, Nat.sub_sub_self (by omega)]
        exact ih ((q, Ly - b0, e0 - Ly) :: A) _ (midInv_move_to_A hm)
          (case3ListInv_cons (by omega) (by dsimp only [yF]; omega) (by omega)
            (by dsimp only [zF]; omega) (by omega) hcr hc3)

/-! ### Repetition loop invariant -/

private theorem processRepLoop_inv (G : CollageSystem α) (x : Fin G.size)
    (stOrig : ConvState α G.size) (hinv : ConvInv G (x.1 + 1) stOrig)
    (hunreach : stOrig.reach x.1 = false) {y r : ℕ} (hrx : G.rule x = .rep y r)
    (hy_lt_x : y < x.1) :
    let yF : Fin G.size := ⟨y, lt_trans hy_lt_x x.2⟩
    ∀ (qs : List ℕ) (A : List (ℕ × ℕ × ℕ)) (st : ConvState α G.size),
      MidInv G x stOrig qs A st →
      Case3ListInv G yF yF stOrig A →
      let (A', st') := processRepLoop G yF (stOrig.len y) (4 * x.1) qs A st
      MidInv G x stOrig [] A' st' ∧ Case3ListInv G yF yF stOrig A' := by
  dsimp only
  set yF : Fin G.size := ⟨y, lt_trans hy_lt_x x.2⟩
  set L := stOrig.len y
  have hrx0 : stOrig.rule x.1 = .rep y r := by
    rw [(hinv.orig_unproc x (Nat.lt_succ_self _)).2, hrx]
  have hwf_x0 := (nodeWF_rep_iff hrx0).mp
    (hinv.wf x.1 (lt_of_lt_of_le x.2 hinv.nextId_ge) (hinv.orig_unproc x (Nat.lt_succ_self _)).1)
  have hlenx0 : stOrig.len x.1 = r * L := hwf_x0.2.2.2.2
  have hL_pos : 0 < L := by
    rw [show L = G.expandLen yF from hinv.orig_len yF]; exact G.expandLen_pos yF
  have hlen_wy : (evalWithFuel stOrig.rule (4 * G.size) y).length = L :=
    length_evalWithFuel hinv.wf (4 * G.size) y
      (lt_of_lt_of_le yF.2 hinv.nextId_ge) (hinv.orig_unproc yF (by dsimp only [yF]; omega)).1
      (by have := hinv.orig_rank yF; dsimp only [yF] at this; have := x.2; omega)
  have hx_eval : evalWithFuel stOrig.rule (4 * G.size - 1) x.1 =
      repeatStr (evalWithFuel stOrig.rule (4 * G.size) y) r := by
    have hF1 : 4 * G.size - 1 = (4 * G.size - 2) + 1 := by have := x.2; omega
    rw [hF1, evalWithFuel_succ, hrx0]; dsimp only
    rw [evalWithFuel_indep hinv.wf (4 * G.size - 2) (4 * G.size) y
      (lt_of_lt_of_le yF.2 hinv.nextId_ge) (hinv.orig_unproc yF (by dsimp only [yF]; omega)).1
      (by have := hinv.orig_rank yF; dsimp only [yF] at this; have := x.2; omega)
      (by have := hinv.orig_rank yF; dsimp only [yF] at this; have := x.2; omega)]
  intro qs
  induction qs with
  | nil => intro A st hm hc3; exact ⟨hm, hc3⟩
  | cons q qs ih =>
    intro A st hm hc3
    have hqb : q ∈ stOrig.buckets x := hm.pending_sub q (by simp)
    have hbm := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach q).mp hqb
    obtain ⟨b0, e0, hr0⟩ := hbm.2.2.2
    have hrst : st.rule q = .trunc x.1 b0 e0 := by
      rw [hm.rule_keep q hbm.1 (Or.inr (by simp)), hr0]
    have hwf_q0 := (nodeWF_trunc_iff hr0).mp (hinv.wf q hbm.1 hbm.2.1)
    rcases hwf_q0 with ⟨_, _, _, hb0e0, he0x, hlenq0⟩
    have hq_rk : 4 * (x.1 + 1) ≤ st.rank q := by
      rw [hm.rank_old q hbm.1]; exact hinv.proc_rank q hbm.1 hbm.2.1 hbm.2.2.1
    have hq_al : st.alive q = true := by
      rw [hm.alive_old q hbm.1]; have hne : q ≠ x.1 := by omega
      simp only [hne, ↓reduceIte]; exact hbm.2.1
    have hq_len : st.len q = e0 - b0 := by rw [hm.len_old q hbm.1]; exact hlenq0
    have hq_orig_eval : evalWithFuel stOrig.rule (4 * G.size) q =
        slice (repeatStr (evalWithFuel stOrig.rule (4 * G.size) y) r) b0 e0 := by
      have hF : 4 * G.size = (4 * G.size - 1) + 1 := by have := x.2; omega
      rw [hF, evalWithFuel_succ, hr0]; dsimp only; rw [hx_eval, ← hF]
    set qb := b0 / L
    set qe := (e0 - 1) / L
    have hqb_le_qe : qb ≤ qe := Nat.div_le_div_right (by omega)
    have hqbL_le : qb * L ≤ b0 := Nat.div_mul_le_self b0 L
    have hb0_lt : b0 < (qb + 1) * L := by
      have hdiv := Nat.div_add_mod b0 L
      have hmod := Nat.mod_lt b0 hL_pos
      dsimp only [qb]
      rw [Nat.add_mul, one_mul, Nat.mul_comm (b0 / L) L]
      omega
    simp only [processRepLoop, hrst]
    by_cases h1 : qb = qe
    · -- Case 1: within a single copy `qb`
      have he0_le : e0 ≤ (qb + 1) * L := by
        have hdiv := Nat.div_add_mod (e0 - 1) L
        have hmod := Nat.mod_lt (e0 - 1) hL_pos
        have hmul : (qb + 1) * L = L * qe + L := by
          rw [h1, Nat.add_mul, one_mul, Nat.mul_comm qe L]
        dsimp only [qe] at hmul
        omega
      have hqb_lt_r : qb < r := by
        by_contra h
        push Not at h
        have hle : r * L ≤ qb * L := Nat.mul_le_mul_right L h
        omega
      have hy_lt : y < st.nextId := lt_of_lt_of_le (lt_of_lt_of_le yF.2 hinv.nextId_ge) hm.nextId_ge
      have hy_al : st.alive y = true := by
        rw [hm.alive_old y (lt_of_lt_of_le yF.2 hinv.nextId_ge)]
        have hne : y ≠ x.1 := by omega
        simp only [hne, ↓reduceIte]; exact (hinv.orig_unproc yF (by dsimp only [yF]; omega)).1
      have hy_rk : st.rank y = 4 * y := by
        rw [hm.rank_old y (lt_of_lt_of_le yF.2 hinv.nextId_ge)]
        simpa [yF] using hinv.orig_rank yF
      have hy_len : st.len y = L := hm.len_old y (lt_of_lt_of_le yF.2 hinv.nextId_ge)
      have hwf_new : NodeWF
          { st with rule := updateFn st.rule q (.trunc y (b0 - qb * L) (e0 - qb * L)) } q :=
        (nodeWF_trunc_iff (y := y) (b := b0 - qb * L) (e := e0 - qb * L)
          (st := { st with rule := updateFn st.rule q (.trunc y (b0 - qb * L) (e0 - qb * L)) })
          (by simp)).mpr
          ⟨hy_lt, hy_al, by dsimp only; omega, by omega,
            by dsimp only; rw [Nat.add_mul, one_mul] at he0_le; omega,
            by dsimp only; omega⟩
      have heval_q :
          evalWithFuel (updateFn st.rule q (.trunc y (b0 - qb * L) (e0 - qb * L))) (4 * G.size) q =
            evalWithFuel stOrig.rule (4 * G.size) q := by
        have hF : 4 * G.size = (4 * G.size - 1) + 1 := by have := x.2; omega
        rw [hq_orig_eval, hF, evalWithFuel_succ, updateFn_self]; dsimp only
        rw [eval_lt_after_q_update (w := yF) hinv hunreach hm.toMidCore hy_lt_x hqb _ _
          (by dsimp only [yF]; have := x.2; omega), ← hF]
        have h := slice_repeatStr_single (b := b0) (e := e0) hqb_lt_r
          (by rw [hlen_wy]; exact hqbL_le) (by rw [hlen_wy]; exact he0_le)
        rw [hlen_wy] at h
        exact h.symm
      have hst' : MidInv G x stOrig qs A
          { st with
            rule := updateFn st.rule q (.trunc y (b0 - qb * L) (e0 - qb * L))
            buckets := pushBucket st.buckets yF q
            steps := st.steps + 3 } := by
        refine midInv_rewrite_sink hinv hunreach hm (.trunc y (b0 - qb * L) (e0 - qb * L))
          (pushBucket st.buckets yF q) 3 hwf_new (by omega) heval_q ?_ ?_ ?_ ?_
        · intro w hw hwr
          by_cases hwy : w = yF
          · subst hwy
            rw [pushBucket_self, List.nodup_cons]
            refine ⟨fun hmem => ?_, hm.bucket_nodup yF hw hwr⟩
            have hbm' := (hm.bucket_mem yF hw hwr q).mp hmem
            obtain ⟨b1, e1, hr1⟩ := hbm'.2.2.2
            rw [hrst] at hr1; injection hr1 with heq; dsimp only [yF] at heq; omega
          · rw [pushBucket_of_ne _ hwy]; exact hm.bucket_nodup w hw hwr
        · intro w hw hwr id
          by_cases hwy : w = yF
          · subst hwy
            rw [pushBucket_self, List.mem_cons, hm.bucket_mem yF hw hwr id]
            by_cases hidq : id = q
            · subst hidq
              simp only [true_or, true_iff, updateFn_self]
              exact ⟨lt_of_lt_of_le hbm.1 hm.nextId_ge, hq_al, by omega,
                b0 - qb * L, e0 - qb * L, rfl⟩
            · simp [hidq]
          · rw [pushBucket_of_ne _ hwy, hm.bucket_mem w hw hwr id]
            by_cases hidq : id = q
            · subst hidq
              have hwx : w.1 ≠ x.1 := by omega
              have hwy' : w.1 ≠ y := fun h => hwy (Fin.ext h)
              simp [hrst, hwx.symm, hwy'.symm]
            · simp [hidq]
        · have hpush := activeCount_push (t := x.1) (y := yF) hy_lt_x st.buckets q
          have hsp := hm.size_pot; simp only [List.length_cons] at hsp; rw [hpush]; omega
        · have hpush := distPot_push (t := x.1) (y := yF) hy_lt_x st.buckets q
          have htp := hm.time_pot
          simp only [List.length_cons] at htp
          have hqm : 20 * (x.1 + 1) * (qs.length + 1) =
              20 * (x.1 + 1) * qs.length + 20 * (x.1 + 1) := by rw [Nat.mul_add, mul_one]
          rw [hpush]; dsimp only [yF] at *; omega
      have hcond1 : (b0 / L = (e0 - 1) / L) ↔ True := iff_true_intro h1
      simp only [hcond1, ↓reduceIte]
      exact ih A _ hst' hc3
    · by_cases h2 : qe = qb + 1
      · -- Case 3: spans two consecutive copies
        have h3 : (qb + 1) * L < e0 := by
          have hle : (qb + 1) * L ≤ e0 - 1 := by rw [← h2]; exact Nat.div_mul_le_self (e0 - 1) L
          omega
        have h4 : e0 ≤ (qb + 2) * L := by
          have hdiv := Nat.div_add_mod (e0 - 1) L
          have hmod := Nat.mod_lt (e0 - 1) hL_pos
          have hmul : (qb + 2) * L = L * qe + L := by
            rw [h2, Nat.mul_comm L (qb + 1)]
            simp only [Nat.add_mul, one_mul]
            omega
          dsimp only [qe] at hmul
          omega
        have htwo := slice_repeatStr_two_blocks
          (w := evalWithFuel stOrig.rule (4 * G.size) y) (r := r) (qb := qb) (b := b0) (e := e0)
          (by rw [hlen_wy]; exact hL_pos) (by rw [hlen_wy]) (by rw [hlen_wy]; exact h2)
          hb0e0 (by rw [hlen_wy]; omega)
        dsimp only at htwo; rw [hlen_wy] at htwo
        have hqb1 : (qb + 1) * L = qb * L + L := by rw [Nat.add_mul, one_mul]
        have hqb2 : (qb + 2) * L = (qb + 1) * L + L := by
          simp only [Nat.add_mul, one_mul]; omega
        have hsub : L - ((qb + 1) * L - b0) = b0 - qb * L := by omega
        have hcr : evalWithFuel stOrig.rule (4 * G.size) q =
            slice (evalWithFuel stOrig.rule (4 * G.size) y) (L - ((qb + 1) * L - b0)) L ++
            slice (evalWithFuel stOrig.rule (4 * G.size) y) 0 (e0 - (qb + 1) * L) := by
          rw [hq_orig_eval, htwo, hsub]
        have hcond1 : (b0 / L = (e0 - 1) / L) ↔ False := iff_false_intro h1
        have hcond2 : ((e0 - 1) / L = b0 / L + 1) ↔ True := iff_true_intro h2
        simp only [hcond1, hcond2, ↓reduceIte]
        exact ih ((q, (qb + 1) * L - b0, e0 - (qb + 1) * L) :: A) _ (midInv_move_to_A hm)
          (case3ListInv_cons (by omega) (by dsimp only [yF]; omega) (by omega)
            (by dsimp only [yF]; omega) (by omega) hcr hc3)
      · -- Case 2: spans ≥ 3 copies
        have hspan : b0 / L + 2 ≤ (e0 - 1) / L := by omega
        simp only [qb, qe] at h1 h2
        simp only [h1, h2, ↓reduceIte]
        exact ih A _ (processCase2One_inv hinv hunreach hm hrx hy_lt_x hr0 hspan) hc3

/-! ### Master single-node step invariant `processNode_inv` -/

/-- `processNode` preserves `ConvInv` from `x + 1` down to `x`. -/
theorem processNode_inv (G : CollageSystem α) (x : Fin G.size) (st : ConvState α G.size)
    (hinv : ConvInv G (x.1 + 1) st) :
    ConvInv G x.1 (processNode G x st) := by
  unfold processNode
  by_cases hreach : st.reach x.1 = true
  · -- Reachable `x`: keep `x` alive!
    simp only [hreach, ↓reduceIte]
    have hsr_x : StateReach G.start.1 st x.1 :=
      (hinv.reach_iff_unproc x (Nat.lt_succ_self _)).mp hreach
    have hx_lt : x.1 < st.nextId := lt_of_lt_of_le x.2 hinv.nextId_ge
    have hx_al : st.alive x.1 = true := (hinv.orig_unproc x (Nat.lt_succ_self _)).1
    have hx_rk : st.rank x.1 = 4 * x.1 := hinv.orig_rank x
    have hact_le : activeCount x.1 st.buckets ≤ activeCount (x.1 + 1) st.buckets := by
      have := activeCount_succ x.2 st.buckets; omega
    have hdp_le : distPot x.1 st.buckets ≤ distPot (x.1 + 1) st.buckets := by
      have := distPot_succ x.2 st.buckets; omega
    split
    · rename_i y b e hr
      have hy_lt_x : y < x.1 := by have h := G.acyclic x; rw [hr] at h; exact h
      set yF : Fin G.size := ⟨y, lt_trans hy_lt_x x.2⟩
      have hrem := remTrunc_succ_of_trunc G x.2 (by rw [hr]; rfl)
      set st' : ConvState α G.size :=
        { st with buckets := pushBucket st.buckets yF x.1, steps := st.steps + 2 }
      have hwf' : ∀ id < st'.nextId, st'.alive id = true → NodeWF st' id := by
        intro id hid hal
        have h0 := hinv.wf id hid hal
        cases hrid : st.rule id with
        | atomic a =>
          exact (nodeWF_atomic_iff (a := a) (st := st') hrid).mpr ((nodeWF_atomic_iff hrid).mp h0)
        | concat a b =>
          exact (nodeWF_concat_iff (y := a) (z := b) (st := st') hrid).mpr
            ((nodeWF_concat_iff hrid).mp h0)
        | rep a r =>
          exact (nodeWF_rep_iff (y := a) (r := r) (st := st') hrid).mpr
            ((nodeWF_rep_iff hrid).mp h0)
        | trunc a b' e' =>
          exact (nodeWF_trunc_iff (y := a) (b := b') (e := e') (st := st') hrid).mpr
            ((nodeWF_trunc_iff hrid).mp h0)
      have hsr' : ∀ u, StateReach G.start.1 st' u ↔ StateReach G.start.1 st u := fun u =>
        ⟨stateReach_mono (fun _ _ h =>
            (stateNonTruncEdge_iff (st := st)).mpr ((stateNonTruncEdge_iff (st := st')).mp h)),
         stateReach_mono (fun _ _ h =>
            (stateNonTruncEdge_iff (st := st')).mpr ((stateNonTruncEdge_iff (st := st)).mp h))⟩
      have hrx_st : st.rule x.1 = .trunc y b e := by
        rw [(hinv.orig_unproc x (Nat.lt_succ_self _)).2, hr]
      refine
        { t_le := le_of_lt x.2
          nextId_ge := hinv.nextId_ge
          start_alive := hinv.start_alive
          orig_rank := hinv.orig_rank
          orig_len := hinv.orig_len
          orig_unproc := fun u hu => hinv.orig_unproc u (by omega)
          rank_lt := hinv.rank_lt
          proc_rank := fun id hid hal hge => by
            by_cases heq : id = x.1
            · rw [heq, hx_rk]
            · have := hinv.proc_rank id hid hal (by omega); dsimp only [st']; omega
          wf := hwf'
          eval_start := hinv.eval_start
          reach_closed := hinv.reach_closed
          reach_iff_unproc := fun u hu => by
            rw [hsr' u.1]; exact hinv.reach_iff_unproc u (by omega)
          reach_proc := fun id hid hal hge => by
            rw [hsr' id]
            by_cases heq : id = x.1
            · exact heq ▸ hsr_x
            · exact hinv.reach_proc id hid hal (by omega)
          bucket_nodup := fun w hw hwr => by
            by_cases hwy : w = yF
            · subst hwy
              simp only [st', pushBucket_self, List.nodup_cons]
              refine ⟨fun hmem => ?_, hinv.bucket_nodup yF (by omega) hwr⟩
              have := (hinv.bucket_mem yF (by omega) hwr x.1).mp hmem; omega
            · simp only [st', pushBucket_of_ne _ hwy]
              exact hinv.bucket_nodup w (by omega) hwr
          bucket_mem := fun w hw hwr q => by
            by_cases hwy : w = yF
            · subst hwy
              simp only [st', pushBucket_self, List.mem_cons]
              rw [hinv.bucket_mem yF (by omega) hwr q]
              constructor
              · rintro (rfl | ⟨h1, h2, h3, h4⟩)
                · exact ⟨hx_lt, hx_al, le_rfl, b, e, hrx_st⟩
                · exact ⟨h1, h2, by omega, h4⟩
              · rintro ⟨h1, h2, h3, h4⟩
                by_cases hqx : q = x.1
                · exact Or.inl hqx
                · exact Or.inr ⟨h1, h2, by omega, h4⟩
            · simp only [st', pushBucket_of_ne _ hwy]
              rw [hinv.bucket_mem w (by omega) hwr q]
              constructor
              · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by omega, h4⟩
              · rintro ⟨h1, h2, h3, b', e', hrq⟩
                have hqx : q ≠ x.1 := by
                  intro heq; subst heq; rw [hrx_st] at hrq
                  injection hrq with heq'; exact hwy (Fin.ext heq'.symm)
                exact ⟨h1, h2, by omega, b', e', hrq⟩
          size_pot := by
            have hpush := activeCount_push (t := x.1) (y := yF) hy_lt_x st.buckets x.1
            have hsp := hinv.size_pot
            dsimp only [st']; rw [hpush]; omega
          time_pot := by
            have hpush := distPot_push (t := x.1) (y := yF) hy_lt_x st.buckets x.1
            have htp := hinv.time_pot; have hxlt := x.2
            have hmul : 44 * (x.1 + 1) * (G.size + 1) =
                44 * x.1 * (G.size + 1) + 44 * (G.size + 1) := by
              simp only [Nat.mul_add, Nat.add_mul, mul_one]; omega
            dsimp only [st']; rw [hpush]; dsimp only [yF] at *; omega }
    · rename_i hnot
      have hnt : (G.rule x).isTrunc = false := by
        cases hr : G.rule x with
        | atomic _ => rfl
        | concat _ _ => rfl
        | rep _ _ => rfl
        | trunc y b e => exact False.elim (hnot y b e hr)
      have hrem := remTrunc_succ_of_not_trunc G x.2 hnt
      have hrx_st : st.rule x.1 = G.rule x := (hinv.orig_unproc x (Nat.lt_succ_self _)).2
      set st' : ConvState α G.size := { st with steps := st.steps + 1 }
      have hwf' : ∀ id < st'.nextId, st'.alive id = true → NodeWF st' id := by
        intro id hid hal
        have h0 := hinv.wf id hid hal
        cases hrid : st.rule id with
        | atomic a =>
          exact (nodeWF_atomic_iff (a := a) (st := st') hrid).mpr ((nodeWF_atomic_iff hrid).mp h0)
        | concat a b =>
          exact (nodeWF_concat_iff (y := a) (z := b) (st := st') hrid).mpr
            ((nodeWF_concat_iff hrid).mp h0)
        | rep a r =>
          exact (nodeWF_rep_iff (y := a) (r := r) (st := st') hrid).mpr
            ((nodeWF_rep_iff hrid).mp h0)
        | trunc a b' e' =>
          exact (nodeWF_trunc_iff (y := a) (b := b') (e := e') (st := st') hrid).mpr
            ((nodeWF_trunc_iff hrid).mp h0)
      have hsr' : ∀ u, StateReach G.start.1 st' u ↔ StateReach G.start.1 st u := fun u =>
        ⟨stateReach_mono (fun _ _ h =>
            (stateNonTruncEdge_iff (st := st)).mpr ((stateNonTruncEdge_iff (st := st')).mp h)),
         stateReach_mono (fun _ _ h =>
            (stateNonTruncEdge_iff (st := st')).mpr ((stateNonTruncEdge_iff (st := st)).mp h))⟩
      refine
        { t_le := le_of_lt x.2
          nextId_ge := hinv.nextId_ge
          start_alive := hinv.start_alive
          orig_rank := hinv.orig_rank
          orig_len := hinv.orig_len
          orig_unproc := fun u hu => hinv.orig_unproc u (by omega)
          rank_lt := hinv.rank_lt
          proc_rank := fun id hid hal hge => by
            by_cases heq : id = x.1
            · rw [heq, hx_rk]
            · have := hinv.proc_rank id hid hal (by omega); dsimp only [st']; omega
          wf := hwf'
          eval_start := hinv.eval_start
          reach_closed := hinv.reach_closed
          reach_iff_unproc := fun u hu => by
            rw [hsr' u.1]; exact hinv.reach_iff_unproc u (by omega)
          reach_proc := fun id hid hal hge => by
            rw [hsr' id]
            by_cases heq : id = x.1
            · exact heq ▸ hsr_x
            · exact hinv.reach_proc id hid hal (by omega)
          bucket_nodup := fun w hw hwr => hinv.bucket_nodup w (by omega) hwr
          bucket_mem := fun w hw hwr q => by
            rw [hinv.bucket_mem w (by omega) hwr q]
            constructor
            · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by omega, h4⟩
            · rintro ⟨h1, h2, h3, b', e', hrq⟩
              have hqx : q ≠ x.1 := fun heq => by
                subst heq; exact hnot w.1 b' e' (hrx_st.symm.trans hrq)
              exact ⟨h1, h2, by omega, b', e', hrq⟩
          size_pot := by have hsp := hinv.size_pot; dsimp only [st']; omega
          time_pot := by
            have htp := hinv.time_pot
            have hmul : 44 * (x.1 + 1) * (G.size + 1) =
                44 * x.1 * (G.size + 1) + 44 * (G.size + 1) := by
              simp only [Nat.mul_add, Nat.add_mul, mul_one]; omega
            dsimp only [st']; omega }
  · -- Unreachable `x`: kill `x` and rewrite `st.buckets x`
    have hunreach : st.reach x.1 = false := Bool.eq_false_iff.mpr hreach
    simp only [hunreach, Bool.false_eq_true, ↓reduceIte]
    have hm0 := midInv_init G x st hinv hunreach
    dsimp only at hm0
    set st₀ : ConvState α G.size :=
      { st with
        alive := updateFn st.alive x.1 false
        buckets := clearBucket st.buckets x
        steps := st.steps + 1 }
    split
    · rename_i a hr
      have hmEnd := processCase0Loop_inv G x st hinv hunreach hr (st.buckets x) st₀ hm0
      have hrem := remTrunc_succ_of_not_trunc G x.2 (by rw [hr]; rfl)
      have hsp := hmEnd.size_pot; have htp := hmEnd.time_pot
      simp only [List.length_nil, add_zero, mul_zero] at hsp htp
      exact midInv_to_convInv G x st _ hinv hunreach hmEnd.toMidCore (by omega) (by omega)
    · rename_i y b' e' hr
      have hy_lt_x : y < x.1 := by have h := G.acyclic x; rw [hr] at h; exact h
      have hmEnd := processCase1TruncLoop_inv G x st hinv hunreach hr hy_lt_x (st.buckets x) st₀ hm0
      have hrem := remTrunc_succ_of_trunc G x.2 (by rw [hr]; rfl)
      have hsp := hmEnd.size_pot; have htp := hmEnd.time_pot
      simp only [List.length_nil, add_zero, mul_zero] at hsp htp
      exact midInv_to_convInv G x st _ hinv hunreach hmEnd.toMidCore (by omega) (by omega)
    · rename_i y z hr
      have hac : y < x.1 ∧ z < x.1 := by have h := G.acyclic x; rw [hr] at h; exact h
      set yF : Fin G.size := ⟨y, lt_trans hac.1 x.2⟩
      set zF : Fin G.size := ⟨z, lt_trans hac.2 x.2⟩
      have hloop := processConcatLoop_inv G x st hinv hunreach hr hac.1 hac.2
        (st.buckets x) [] st₀ hm0 (case3ListInv_nil G yF zF st)
      dsimp only at hloop
      exact processCase3_to_convInv G x yF zF hac.1 hac.2 (by rw [hr]; rfl)
        st _ _ hinv hunreach hloop.1 hloop.2
    · rename_i y r hr
      have hac : y < x.1 ∧ 3 ≤ r := by have h := G.acyclic x; rw [hr] at h; exact h
      set yF : Fin G.size := ⟨y, lt_trans hac.1 x.2⟩
      have hloop := processRepLoop_inv G x st hinv hunreach hr hac.1
        (st.buckets x) [] st₀ hm0 (case3ListInv_nil G yF yF st)
      dsimp only at hloop
      exact processCase3_to_convInv G x yF yF hac.1 hac.1 (by rw [hr]; rfl)
        st _ _ hinv hunreach hloop.1 hloop.2

end LoopsAndNode

end Papers.arxiv_2509_11602
