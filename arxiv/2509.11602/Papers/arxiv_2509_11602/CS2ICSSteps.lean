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

public import Papers.arxiv_2509_11602.CS2ICSState

import Mathlib.Tactic.Linarith

/-!
# Top-Down Conversion Step Transitions and Cases 0–1 (Section 3)

This module implements the Case 0 and Case 1 loop transitions of Theorem `theo:cs2ics`
(`main.tex:295-365`), defines the mid-step invariant `MidInv`, and proves invariant preservation
for Cases 0 and 1.

## Main definitions

* `Papers.arxiv_2509_11602.MidCore` and `Papers.arxiv_2509_11602.MidInv`: mid-step loop
  invariant while processing `buckets x`.
* `Papers.arxiv_2509_11602.processCase0Loop` and
  `Papers.arxiv_2509_11602.processCase1TruncLoop`.

## Main results

* `Papers.arxiv_2509_11602.midInv_init` and `Papers.arxiv_2509_11602.midInv_to_convInv`:
  entering and exiting the mid-step invariant.
* `Papers.arxiv_2509_11602.processCase0Loop_inv` and
  `Papers.arxiv_2509_11602.processCase1TruncLoop_inv`: invariant preservation for Cases 0–1.
-/

public section

namespace Papers.arxiv_2509_11602

section StepFunctions

variable {α : Type*}

/-- Case 0 loop: replace every truncation rule `q ∈ qs` targeting `x → a` with `.atomic a`. -/
def processCase0Loop {m : ℕ} (a : α) : List ℕ → ConvState α m → ConvState α m
  | [], st => st
  | q :: qs, st =>
      let st' : ConvState α m :=
        { st with
          rule := updateFn st.rule q (.atomic a)
          steps := st.steps + 2 }
      processCase0Loop a qs st'

/-- Case 1 loop for `x → y[b'..e')`: retarget every `q ∈ qs` to truncate `y` directly. -/
def processCase1TruncLoop {m : ℕ} (y : Fin m) (b' : ℕ) : List ℕ → ConvState α m → ConvState α m
  | [], st => st
  | q :: qs, st =>
      let (b, e) := match st.rule q with | .trunc _ b e => (b, e) | _ => (0, 1)
      let st' : ConvState α m :=
        { st with
          rule := updateFn st.rule q (.trunc y.1 (b' + b) (b' + e))
          buckets := pushBucket st.buckets y q
          steps := st.steps + 3 }
      processCase1TruncLoop y b' qs st'

end StepFunctions

section InvariantProofs

variable {α : Type*}

/-- Core structural, semantic, reachability, and bucket invariants maintained during one
unreachable-node step `processNode G x`. -/
structure MidCore (G : CollageSystem α) (x : Fin G.size)
    (stOrig : ConvState α G.size) (todo : List ℕ) (A : List (ℕ × ℕ × ℕ))
    (st : ConvState α G.size) : Prop where
  /-- Fresh node counter does not decrease. -/
  nextId_ge : stOrig.nextId ≤ st.nextId
  /-- Remaining unprocessed bucket entries have no duplicates. -/
  pending_nodup : (todo ++ A.map Prod.fst).Nodup
  /-- Remaining unprocessed bucket entries come from `stOrig.buckets x`. -/
  pending_sub : ∀ q ∈ todo ++ A.map Prod.fst, q ∈ stOrig.buckets x
  /-- Liveness on pre-step nodes agrees with `stOrig` except that `x` is dead. -/
  alive_old : ∀ id < stOrig.nextId,
    st.alive id = (if id = x.1 then false else stOrig.alive id)
  /-- Newly allocated nodes are alive. -/
  alive_new : ∀ id, stOrig.nextId ≤ id → id < st.nextId → st.alive id = true
  /-- Ranks on pre-step nodes are unchanged. -/
  rank_old : ∀ id < stOrig.nextId, st.rank id = stOrig.rank id
  /-- Newly allocated nodes lie strictly in `(4 * x, 4 * (x + 1))`. -/
  rank_new : ∀ id, stOrig.nextId ≤ id → id < st.nextId →
    4 * x.1 < st.rank id ∧ st.rank id < 4 * (x.1 + 1)
  /-- Expansion lengths on pre-step nodes are unchanged. -/
  len_old : ∀ id < stOrig.nextId, st.len id = stOrig.len id
  /-- Non-bucket and still-pending pre-step nodes retain their original rules. -/
  rule_keep : ∀ id < stOrig.nextId,
    id ∉ stOrig.buckets x ∨ id ∈ todo ++ A.map Prod.fst → st.rule id = stOrig.rule id
  /-- Every alive non-pending node is well-formed. -/
  wf : ∀ id < st.nextId, st.alive id = true → id ∉ todo ++ A.map Prod.fst → NodeWF st id
  /-- Rewritten bucket entries preserve their expansion string. -/
  eval_done : ∀ q ∈ stOrig.buckets x, q ∉ todo ++ A.map Prod.fst →
    evalWithFuel st.rule (4 * G.size) q = evalWithFuel stOrig.rule (4 * G.size) q
  /-- Rewritten bucket entries only reference children of rank `< 4 * (x + 1)`. -/
  done_children_lt : ∀ q ∈ stOrig.buckets x, q ∉ todo ++ A.map Prod.fst →
    match st.rule q with
    | .atomic _ => True
    | .concat u v => st.rank u < 4 * (x.1 + 1) ∧ st.rank v < 4 * (x.1 + 1)
    | .rep u _ => st.rank u < 4 * (x.1 + 1)
    | .trunc u _ _ => st.rank u < 4 * (x.1 + 1)
  /-- Reachability array remains closed under `G.NonTruncChild`. -/
  reach_closed : IsReachClosed G st.reach
  /-- Node `x` remains unreachable. -/
  reach_x_false : st.reach x.1 = false
  /-- Reachability flags are monotone. -/
  reach_mono : ∀ u, stOrig.reach u = true → st.reach u = true
  /-- Reachability on `< x` matches `StateReach`. -/
  reach_iff_unproc : ∀ u : Fin G.size, u.1 < x.1 →
    (st.reach u.1 = true ↔ StateReach G.start.1 st u.1)
  /-- Every alive node `≥ x` is reachable without truncation. -/
  reach_proc : ∀ id < st.nextId, st.alive id = true → x.1 ≤ id → StateReach G.start.1 st id
  /-- Bucket lists for unreachable `< x` remain duplicate-free. -/
  bucket_nodup : ∀ y : Fin G.size, y.1 < x.1 → st.reach y.1 = false → (st.buckets y).Nodup
  /-- Exact bucket membership characterization for unreachable `< x`. -/
  bucket_mem : ∀ (y : Fin G.size) (_ : y.1 < x.1), st.reach y.1 = false → ∀ (q : ℕ),
    q ∈ st.buckets y ↔
      q < st.nextId ∧ st.alive q = true ∧ x.1 ≤ q ∧ ∃ b e, st.rule q = .trunc y.1 b e

/-- Full mid-step invariant extending `MidCore` with the size and time potentials. -/
structure MidInv (G : CollageSystem α) (x : Fin G.size)
    (stOrig : ConvState α G.size) (todo : List ℕ) (A : List (ℕ × ℕ × ℕ))
    (st : ConvState α G.size) : Prop extends MidCore G x stOrig todo A st where
  /-- Mid-step size potential. -/
  size_pot :
    st.nextId + 4 * activeCount x.1 st.buckets + 4 * (todo.length + A.length) +
      8 * remNonTrunc G (x.1 + 1) + 4 * remTrunc G (x.1 + 1) ≤
      9 * G.size - 4 * G.numTrunc
  /-- Mid-step quadratic time potential with `40 * x + 7` reserved for Case 3. -/
  time_pot :
    st.steps + 20 * distPot x.1 st.buckets + 20 * (x.1 + 1) * todo.length +
      10 * A.length + 5 * unreachCount G.size st.reach +
      44 * x.1 * (G.size + 1) + 40 * x.1 + 7 ≤
      44 * G.size * (G.size + 1) + 5 * G.size + 1

private theorem mid_rank_lt {G : CollageSystem α} {x : Fin G.size}
    {stOrig st : ConvState α G.size} {todo A}
    (hinv : ConvInv G (x.1 + 1) stOrig) (hm : MidCore G x stOrig todo A st)
    {id : ℕ} (hid : id < st.nextId) (hal : st.alive id = true) :
    st.rank id < 4 * G.size := by
  by_cases hold : id < stOrig.nextId
  · rw [hm.rank_old id hold]
    have hal0 : stOrig.alive id = true := by
      have := hm.alive_old id hold; split_ifs at this with heq
      · rw [hal] at this; exact absurd this (by decide)
      · rwa [← this]
    exact hinv.rank_lt id hold hal0
  · have := (hm.rank_new id (by omega) hid).2
    have := x.2; omega

theorem mid_wf_lt_rank {G : CollageSystem α} {x : Fin G.size}
    {stOrig st : ConvState α G.size} {todo A}
    (hinv : ConvInv G (x.1 + 1) stOrig) (hunreach : stOrig.reach x.1 = false)
    (hm : MidCore G x stOrig todo A st)
    {id : ℕ} (hid : id < st.nextId) (hal : st.alive id = true)
    (hrk : st.rank id < 4 * (x.1 + 1)) : NodeWF st id := by
  apply hm.wf id hid hal
  intro hmem
  have hbq := hm.pending_sub id hmem
  have hbm := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach id).mp hbq
  have hrk0 := hinv.proc_rank id hbm.1 hbm.2.1 hbm.2.2.1
  rw [hm.rank_old id hbm.1] at hrk
  omega

theorem mid_eval_done_step {G : CollageSystem α} {x : Fin G.size}
    {stOrig st st' : ConvState α G.size} {todo A}
    (hinv : ConvInv G (x.1 + 1) stOrig) (hunreach : stOrig.reach x.1 = false)
    (hm : MidCore G x stOrig todo A st)
    (hagree_lt : ∀ id < st.nextId, st.alive id = true → st.rank id < 4 * (x.1 + 1) →
      st'.rule id = st.rule id)
    {q : ℕ} (hqb : q ∈ stOrig.buckets x) (hqnd : q ∉ todo ++ A.map Prod.fst)
    (hrule_q : st'.rule q = st.rule q) :
    evalWithFuel st'.rule (4 * G.size) q = evalWithFuel stOrig.rule (4 * G.size) q := by
  have hbm := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach q).mp hqb
  have hq_lt : q < st.nextId := lt_of_lt_of_le hbm.1 hm.nextId_ge
  have hq_ne : q ≠ x.1 := by omega
  have hq_al : st.alive q = true := by
    rw [hm.alive_old q hbm.1]; simp only [hq_ne, ↓reduceIte]; exact hbm.2.1
  have hq_rk_lt : st.rank q < 4 * G.size := mid_rank_lt hinv hm hq_lt hq_al
  have hwf_q := hm.wf q hq_lt hq_al hqnd
  have hch := hm.done_children_lt q hqb hqnd
  rw [← hm.eval_done q hqb hqnd]
  have hF : 4 * G.size = (4 * G.size - 1) + 1 := by have := x.2; omega
  have hwf_lt : ∀ id < st.nextId, st.alive id = true → st.rank id < 4 * (x.1 + 1) →
      NodeWF st id := fun id hid hal hrk => mid_wf_lt_rank hinv hunreach hm hid hal hrk
  have heval_lt : ∀ u < st.nextId, st.alive u = true →
      st.rank u < st.rank q → st.rank u < 4 * (x.1 + 1) →
      evalWithFuel st'.rule (4 * G.size - 1) u = evalWithFuel st.rule (4 * G.size - 1) u := by
    intro u hu hal hrq hrk
    have hrF : st.rank u < 4 * G.size - 1 := by omega
    have haux : ∀ f id, id < st.nextId → st.alive id = true →
        st.rank id < f → st.rank id < 4 * (x.1 + 1) →
        evalWithFuel st'.rule f id = evalWithFuel st.rule f id := by
      intro f
      induction f with
      | zero => intro _ _ _ h _; omega
      | succ f ih =>
        intro id hid hal' hrf hrk'
        have hn := hwf_lt id hid hal' hrk'
        rw [evalWithFuel_succ, evalWithFuel_succ, hagree_lt id hid hal' hrk']
        cases hr : st.rule id with
        | atomic a => rfl
        | concat y z =>
          dsimp only
          have hnc := (nodeWF_concat_iff hr).mp hn
          rw [ih y hnc.1 hnc.2.2.1 (by omega) (by omega),
              ih z hnc.2.1 hnc.2.2.2.1 (by omega) (by omega)]
        | rep y r =>
          dsimp only
          have hnr := (nodeWF_rep_iff hr).mp hn
          rw [ih y hnr.1 hnr.2.1 (by omega) (by omega)]
        | trunc y b e =>
          dsimp only
          have hnt := (nodeWF_trunc_iff hr).mp hn
          rw [ih y hnt.1 hnt.2.1 (by omega) (by omega)]
    exact haux (4 * G.size - 1) u hu hal hrF hrk
  rw [hF, evalWithFuel_succ, evalWithFuel_succ, hrule_q]
  cases hr : st.rule q with
  | atomic a => rfl
  | concat u v =>
    dsimp only; rw [hr] at hch
    have hnc := (nodeWF_concat_iff hr).mp hwf_q
    rw [heval_lt u hnc.1 hnc.2.2.1 hnc.2.2.2.2.1 hch.1,
        heval_lt v hnc.2.1 hnc.2.2.2.1 hnc.2.2.2.2.2.1 hch.2]
  | rep u r =>
    dsimp only; rw [hr] at hch
    have hnr := (nodeWF_rep_iff hr).mp hwf_q
    rw [heval_lt u hnr.1 hnr.2.1 hnr.2.2.1 hch]
  | trunc u b e =>
    dsimp only; rw [hr] at hch
    have hnt := (nodeWF_trunc_iff hr).mp hwf_q
    rw [heval_lt u hnt.1 hnt.2.1 hnt.2.2.1 hch]

theorem midInv_init (G : CollageSystem α) (x : Fin G.size) (stOrig : ConvState α G.size)
    (hinv : ConvInv G (x.1 + 1) stOrig) (hunreach : stOrig.reach x.1 = false) :
    let st₀ : ConvState α G.size :=
      { stOrig with
        alive := updateFn stOrig.alive x.1 false
        buckets := clearBucket stOrig.buckets x
        steps := stOrig.steps + 1 }
    MidInv G x stOrig (stOrig.buckets x) [] st₀ := by
  dsimp only
  set st₀ : ConvState α G.size :=
    { stOrig with
      alive := updateFn stOrig.alive x.1 false
      buckets := clearBucket stOrig.buckets x
      steps := stOrig.steps + 1 }
  have hnotreach : ¬ StateReach G.start.1 stOrig x.1 := by
    intro hr
    have := (hinv.reach_iff_unproc x (Nat.lt_succ_self _)).mpr hr
    rw [hunreach] at this; exact Bool.false_ne_true this
  have hsr_iff : ∀ u, u ≠ x.1 →
      (StateReach G.start.1 st₀ u ↔ StateReach G.start.1 stOrig u) := by
    intro u hux
    constructor
    · intro h
      refine stateReach_mono (fun a b hab => ?_) h
      rw [stateNonTruncEdge_iff] at hab ⊢
      refine ⟨hab.1, hab.2.1, ?_, ?_, hab.2.2.2.2⟩
      · by_cases hax : a = x.1
        · subst hax; simp [st₀] at hab
        · simpa [st₀, hax] using hab.2.2.1
      · by_cases hbx : b = x.1
        · subst hbx; simp [st₀] at hab
        · simpa [st₀, hbx] using hab.2.2.2.1
    · intro h
      refine stateReach_ind (P := fun v => v ≠ x.1 → StateReach G.start.1 st₀ v)
        (fun _ => stateReach_refl) (fun {a b} ha hab ih _ => ?_) h hux
      have hax : a ≠ x.1 := fun heq => hnotreach (heq ▸ ha)
      have hbx : b ≠ x.1 := fun heq => hnotreach (heq ▸ stateReach_tail ha hab)
      refine stateReach_tail (ih hax) ?_
      rw [stateNonTruncEdge_iff] at hab ⊢
      exact ⟨hab.1, hab.2.1, by simp [st₀, hax, hab.2.2.1],
        by simp [st₀, hbx, hab.2.2.2.1], hab.2.2.2.2⟩
  refine
    { nextId_ge := le_rfl
      pending_nodup := by simpa using hinv.bucket_nodup x (Nat.lt_succ_self _) hunreach
      pending_sub := fun q hq => by simpa using hq
      alive_old := fun id _ => by by_cases h : id = x.1 <;> simp [st₀, h]
      alive_new := fun _ h1 h2 => by dsimp only [st₀] at h2; omega
      rank_old := fun _ _ => rfl
      rank_new := fun _ h1 h2 => by dsimp only [st₀] at h2; omega
      len_old := fun _ _ => rfl
      rule_keep := fun _ _ _ => rfl
      wf := fun id hid hal hnot => by
        simp only [List.map_nil, List.append_nil] at hnot
        have hne : id ≠ x.1 := by
          intro heq; subst heq; simp [st₀] at hal
        have hal0 : stOrig.alive id = true := by simpa [st₀, hne] using hal
        have hwf0 := hinv.wf id hid hal0
        have hnr := no_non_bucket_ref_to_unreach hinv hunreach hid hal0 hnot
        cases hr : stOrig.rule id with
        | atomic a =>
          have hr' : st₀.rule id = .atomic a := hr
          exact (nodeWF_atomic_iff hr').mpr ((nodeWF_atomic_iff hr).mp hwf0)
        | concat y z =>
          rw [hr] at hnr
          have h := (nodeWF_concat_iff hr).mp hwf0
          have hr' : st₀.rule id = .concat y z := hr
          exact (nodeWF_concat_iff hr').mpr
            ⟨h.1, h.2.1, by simp [st₀, hnr.1, h.2.2.1],
             by simp [st₀, hnr.2, h.2.2.2.1], h.2.2.2.2⟩
        | rep y r =>
          rw [hr] at hnr
          have h := (nodeWF_rep_iff hr).mp hwf0
          have hr' : st₀.rule id = .rep y r := hr
          exact (nodeWF_rep_iff hr').mpr
            ⟨h.1, by simp [st₀, hnr, h.2.1], h.2.2⟩
        | trunc y b e =>
          rw [hr] at hnr
          have h := (nodeWF_trunc_iff hr).mp hwf0
          have hr' : st₀.rule id = .trunc y b e := hr
          exact (nodeWF_trunc_iff hr').mpr
            ⟨h.1, by simp [st₀, hnr, h.2.1], h.2.2⟩
      eval_done := fun q hq hnot => by
        simp only [List.map_nil, List.append_nil] at hnot; exact absurd hq hnot
      done_children_lt := fun q hq hnot => by
        simp only [List.map_nil, List.append_nil] at hnot; exact absurd hq hnot
      reach_closed := hinv.reach_closed
      reach_x_false := hunreach
      reach_mono := fun _ h => h
      reach_iff_unproc := fun u hu => by
        have hux : u.1 ≠ x.1 := by omega
        rw [hsr_iff u.1 hux]
        exact hinv.reach_iff_unproc u (by omega)
      reach_proc := fun id hid hal hge => by
        have hne : id ≠ x.1 := by intro heq; subst heq; simp [st₀] at hal
        have hal0 : stOrig.alive id = true := by simpa [st₀, hne] using hal
        exact (hsr_iff id hne).mpr (hinv.reach_proc id hid hal0 (by omega))
      bucket_nodup := fun y hy hyr => by
        have hyx : y ≠ x := fun h => by subst h; omega
        simpa [st₀, hyx] using hinv.bucket_nodup y (by omega) hyr
      bucket_mem := fun y hy hyr q => by
        have hyx : y ≠ x := fun h => by subst h; omega
        simp only [st₀, clearBucket_of_ne _ hyx]
        rw [hinv.bucket_mem y (by omega) hyr q]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          have hqx : q ≠ x.1 := by omega
          exact ⟨h1, by simp [hqx, h2], by omega, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          have hqx : q ≠ x.1 := by intro heq; subst heq; simp at h2
          simp only [updateFn_of_ne _ hqx] at h2
          exact ⟨h1, h2, by omega, h4⟩
      size_pot := by
        have hact := activeCount_succ x.2 stOrig.buckets
        have hclr := activeCount_clear_self x.2 stOrig.buckets
        have hsp := hinv.size_pot
        have hbx : stOrig.buckets ⟨x.1, x.2⟩ = stOrig.buckets x := rfl
        simp only [st₀, List.length_nil, add_zero, hclr, hbx] at hact ⊢
        omega
      time_pot := by
        have hdp := distPot_succ x.2 stOrig.buckets
        have hclr := distPot_clear_self x.2 stOrig.buckets
        have htp := hinv.time_pot
        have hbx : stOrig.buckets ⟨x.1, x.2⟩ = stOrig.buckets x := rfl
        have hxlt := x.2
        simp only [st₀, List.length_nil, mul_zero, add_zero, hclr, hbx] at hdp ⊢
        nlinarith }

theorem midInv_to_convInv (G : CollageSystem α) (x : Fin G.size)
    (stOrig st : ConvState α G.size) (hinv : ConvInv G (x.1 + 1) stOrig)
    (hunreach : stOrig.reach x.1 = false) (hm : MidCore G x stOrig [] [] st)
    (hsize : st.nextId + 4 * activeCount x.1 st.buckets +
        8 * remNonTrunc G x.1 + 4 * remTrunc G x.1 ≤ 9 * G.size - 4 * G.numTrunc)
    (htime : st.steps + 20 * distPot x.1 st.buckets + 5 * unreachCount G.size st.reach +
        44 * x.1 * (G.size + 1) ≤ 44 * G.size * (G.size + 1) + 5 * G.size + 1) :
    ConvInv G x.1 st := by
  have hstart_ne : G.start.1 ≠ x.1 := by
    intro heq
    have hsr : StateReach G.start.1 stOrig x.1 := heq ▸ stateReach_refl
    have := (hinv.reach_iff_unproc x (Nat.lt_succ_self _)).mpr hsr
    rw [hunreach] at this; exact Bool.false_ne_true this
  have hstart_al : st.alive G.start.1 = true := by
    rw [hm.alive_old G.start.1 (lt_of_lt_of_le G.start.2 hinv.nextId_ge)]
    simp only [hstart_ne, ↓reduceIte]
    exact hinv.start_alive
  have hwf_all : ∀ id < st.nextId, st.alive id = true → NodeWF st id :=
    fun id hid hal => hm.wf id hid hal (by simp)
  have heval_start : evalWithFuel st.rule (4 * G.size) G.start.1 = G.expand G.start := by
    rw [← hinv.eval_start]
    refine evalWithFuel_preserve_on_rewrite hinv.wf hwf_all hinv.rank_lt
      (fun id hid hal => mid_rank_lt hinv hm hid hal) hm.nextId_ge ?_
      G.start.1 (lt_of_lt_of_le G.start.2 hinv.nextId_ge) hinv.start_alive hstart_al
    intro id hid hal₁ _
    by_cases hmem : id ∈ stOrig.buckets x
    · exact Or.inl (hm.eval_done id hmem (by simp))
    · right
      refine ⟨hm.rule_keep id hid (Or.inl hmem), ?_⟩
      have hnr := no_non_bucket_ref_to_unreach hinv hunreach hid hal₁ hmem
      have hwf0 := hinv.wf id hid hal₁
      cases hr : stOrig.rule id with
      | atomic _ => trivial
      | concat y z =>
        dsimp only; rw [hr] at hnr
        have h := (nodeWF_concat_iff hr).mp hwf0
        exact ⟨by rw [hm.alive_old y h.1]; simp only [hnr.1, ↓reduceIte]; exact h.2.2.1,
               by rw [hm.alive_old z h.2.1]; simp only [hnr.2, ↓reduceIte]; exact h.2.2.2.1⟩
      | rep y r =>
        dsimp only; rw [hr] at hnr
        have h := (nodeWF_rep_iff hr).mp hwf0
        rw [hm.alive_old y h.1]; simp only [hnr, ↓reduceIte]; exact h.2.1
      | trunc y b e =>
        dsimp only; rw [hr] at hnr
        have h := (nodeWF_trunc_iff hr).mp hwf0
        rw [hm.alive_old y h.1]; simp only [hnr, ↓reduceIte]; exact h.2.1
  refine
    { t_le := le_of_lt x.2
      nextId_ge := le_trans hinv.nextId_ge hm.nextId_ge
      start_alive := hstart_al
      orig_rank := fun u => by
        rw [hm.rank_old u.1 (lt_of_lt_of_le u.2 hinv.nextId_ge)]; exact hinv.orig_rank u
      orig_len := fun u => by
        rw [hm.len_old u.1 (lt_of_lt_of_le u.2 hinv.nextId_ge)]; exact hinv.orig_len u
      orig_unproc := fun u hu => by
        have hult : u.1 < stOrig.nextId := lt_of_lt_of_le u.2 hinv.nextId_ge
        have hun : u.1 ≠ x.1 := by omega
        have hnotb : u.1 ∉ stOrig.buckets x := by
          intro hmem
          have := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach u.1).mp hmem
          omega
        exact ⟨by rw [hm.alive_old u.1 hult]; simp only [hun, ↓reduceIte]
                  exact (hinv.orig_unproc u (by omega)).1,
               by rw [hm.rule_keep u.1 hult (Or.inl hnotb)]
                  exact (hinv.orig_unproc u (by omega)).2⟩
      rank_lt := fun id hid hal => mid_rank_lt hinv hm hid hal
      proc_rank := fun id hid hal hge => by
        by_cases hold : id < stOrig.nextId
        · have hne : id ≠ x.1 := by
            intro heq; subst heq; have := hm.alive_old x.1 hold
            simp [hal] at this
          have hal0 : stOrig.alive id = true := by
            have := hm.alive_old id hold
            simp only [hne, ↓reduceIte, hal] at this
            exact this.symm
          rw [hm.rank_old id hold]
          have := hinv.proc_rank id hold hal0 (by omega); omega
        · have := (hm.rank_new id (by omega) hid).1; omega
      wf := hwf_all
      eval_start := heval_start
      reach_closed := hm.reach_closed
      reach_iff_unproc := hm.reach_iff_unproc
      reach_proc := hm.reach_proc
      bucket_nodup := hm.bucket_nodup
      bucket_mem := hm.bucket_mem
      size_pot := hsize
      time_pot := htime }

/-! ### Reusable single-rule rewrite helpers for Cases 0 and 1 -/

/-- Shared step for updating `q ∈ todo` to a new rule `.atomic` or `.trunc y` (no new non-trunc
edges, no new nodes). -/
theorem midInv_rewrite_sink {G : CollageSystem α} {x : Fin G.size}
    {stOrig st : ConvState α G.size} {q : ℕ} {qs : List ℕ} {A : List (ℕ × ℕ × ℕ)}
    (hinv : ConvInv G (x.1 + 1) stOrig) (hunreach : stOrig.reach x.1 = false)
    (hm : MidInv G x stOrig (q :: qs) A st)
    (newRule : CollageRule α) (newBuckets : Fin G.size → List ℕ) (deltaSteps : ℕ)
    (hwf_q : NodeWF { st with rule := updateFn st.rule q newRule } q)
    (hch_q : match newRule with
      | .atomic _ => True
      | .trunc u _ _ => st.rank u < 4 * (x.1 + 1)
      | _ => False)
    (heval_q : evalWithFuel (updateFn st.rule q newRule) (4 * G.size) q =
      evalWithFuel stOrig.rule (4 * G.size) q)
    (hbnodup : ∀ y : Fin G.size, y.1 < x.1 → st.reach y.1 = false → (newBuckets y).Nodup)
    (hbmem : ∀ (y : Fin G.size) (_ : y.1 < x.1), st.reach y.1 = false → ∀ (id : ℕ),
      id ∈ newBuckets y ↔
        id < st.nextId ∧ st.alive id = true ∧ x.1 ≤ id ∧
          ∃ b e, updateFn st.rule q newRule id = .trunc y.1 b e)
    (hsize : st.nextId + 4 * activeCount x.1 newBuckets + 4 * (qs.length + A.length) +
        8 * remNonTrunc G (x.1 + 1) + 4 * remTrunc G (x.1 + 1) ≤ 9 * G.size - 4 * G.numTrunc)
    (htime : st.steps + deltaSteps + 20 * distPot x.1 newBuckets +
        20 * (x.1 + 1) * qs.length + 10 * A.length + 5 * unreachCount G.size st.reach +
        44 * x.1 * (G.size + 1) + 40 * x.1 + 7 ≤
        44 * G.size * (G.size + 1) + 5 * G.size + 1) :
    MidInv G x stOrig qs A
      { st with
        rule := updateFn st.rule q newRule
        buckets := newBuckets
        steps := st.steps + deltaSteps } := by
  set st' : ConvState α G.size :=
    { st with
      rule := updateFn st.rule q newRule
      buckets := newBuckets
      steps := st.steps + deltaSteps }
  have hnd := hm.pending_nodup
  simp only [List.cons_append, List.nodup_cons] at hnd
  have hqb : q ∈ stOrig.buckets x := hm.pending_sub q (by simp)
  have hbm := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach q).mp hqb
  obtain ⟨b0, e0, hr0⟩ := hbm.2.2.2
  have hq_rk : 4 * (x.1 + 1) ≤ st.rank q := by
    rw [hm.rank_old q hbm.1]; exact hinv.proc_rank q hbm.1 hbm.2.1 hbm.2.2.1
  have hrq_st : st.rule q = .trunc x.1 b0 e0 := by
    rw [hm.rule_keep q hbm.1 (Or.inr (by simp)), hr0]
  have hedge_eq : ∀ u v, StateNonTruncEdge st' u v ↔ StateNonTruncEdge st u v := by
    intro u v
    rw [stateNonTruncEdge_iff, stateNonTruncEdge_iff]
    by_cases huq : u = q
    · subst huq
      simp only [st', updateFn_self, hrq_st]
      cases newRule with
      | atomic _ => simp
      | trunc _ _ _ => simp
      | concat _ _ => simp at hch_q
      | rep _ _ => simp at hch_q
    · simp [st', huq]
  have hreach_eq : ∀ u, StateReach G.start.1 st' u ↔ StateReach G.start.1 st u := fun u =>
    ⟨stateReach_mono (fun a b h => (hedge_eq a b).mp h),
     stateReach_mono (fun a b h => (hedge_eq a b).mpr h)⟩
  refine
    { nextId_ge := hm.nextId_ge
      pending_nodup := hnd.2
      pending_sub := fun id hid => hm.pending_sub id (List.mem_cons_of_mem _ hid)
      alive_old := hm.alive_old
      alive_new := hm.alive_new
      rank_old := hm.rank_old
      rank_new := hm.rank_new
      len_old := hm.len_old
      rule_keep := fun id hid hcond => by
        have hne : id ≠ q := by
          intro heq; subst heq
          rcases hcond with hnot | hmem
          · exact hnot hqb
          · exact hnd.1 hmem
        simp only [st', updateFn_of_ne _ hne]
        exact hm.rule_keep id hid (Or.imp_right (List.mem_cons_of_mem _) hcond)
      wf := fun id hid hal hnot => by
        by_cases hidq : id = q
        · subst hidq
          cases newRule with
          | atomic a =>
            have h := (nodeWF_atomic_iff (a := a)
              (st := { st with rule := updateFn st.rule id (.atomic a) }) (by simp)).mp hwf_q
            exact (nodeWF_atomic_iff (a := a) (st := st') (by simp [st'])).mpr h
          | trunc u b e =>
            have h := (nodeWF_trunc_iff (y := u) (b := b) (e := e)
              (st := { st with rule := updateFn st.rule id (.trunc u b e) }) (by simp)).mp hwf_q
            exact (nodeWF_trunc_iff (y := u) (b := b) (e := e) (st := st') (by simp [st'])).mpr h
          | concat _ _ => exact False.elim hch_q
          | rep _ _ => exact False.elim hch_q
        · have hnot' : id ∉ (q :: qs) ++ A.map Prod.fst := by
            simp only [List.cons_append, List.mem_cons, not_or]; exact ⟨hidq, hnot⟩
          have hwf0 := hm.wf id hid hal hnot'
          cases hr : st.rule id with
          | atomic a =>
            exact (nodeWF_atomic_iff (a := a) (st := st') (by simp [st', hidq, hr])).mpr
              ((nodeWF_atomic_iff hr).mp hwf0)
          | concat y z =>
            exact (nodeWF_concat_iff (y := y) (z := z) (st := st') (by simp [st', hidq, hr])).mpr
              ((nodeWF_concat_iff hr).mp hwf0)
          | rep y r =>
            exact (nodeWF_rep_iff (y := y) (r := r) (st := st') (by simp [st', hidq, hr])).mpr
              ((nodeWF_rep_iff hr).mp hwf0)
          | trunc y b e =>
            exact (nodeWF_trunc_iff (y := y) (b := b) (e := e) (st := st')
              (by simp [st', hidq, hr])).mpr ((nodeWF_trunc_iff hr).mp hwf0)
      eval_done := fun id hid hnot => by
        by_cases hidq : id = q
        · subst hidq; exact heval_q
        · have hnot' : id ∉ (q :: qs) ++ A.map Prod.fst := by
            simp only [List.cons_append, List.mem_cons, not_or]; exact ⟨hidq, hnot⟩
          refine mid_eval_done_step hinv hunreach hm.toMidCore ?_ hid hnot' (by simp [st', hidq])
          intro u _ _ hrk
          have huq : u ≠ q := fun heq => by subst heq; omega
          simp [st', huq]
      done_children_lt := fun id hid hnot => by
        by_cases hidq : id = q
        · subst hidq; simp only [st', updateFn_self]
          cases newRule with
          | atomic _ => trivial
          | trunc u b e => exact hch_q
          | concat _ _ => exact False.elim hch_q
          | rep _ _ => exact False.elim hch_q
        · have hnot' : id ∉ (q :: qs) ++ A.map Prod.fst := by
            simp only [List.cons_append, List.mem_cons, not_or]; exact ⟨hidq, hnot⟩
          simpa [st', hidq] using hm.done_children_lt id hid hnot'
      reach_closed := hm.reach_closed
      reach_x_false := hm.reach_x_false
      reach_mono := hm.reach_mono
      reach_iff_unproc := fun u hu => by rw [hreach_eq u.1]; exact hm.reach_iff_unproc u hu
      reach_proc := fun id hid hal hge => (hreach_eq id).mpr (hm.reach_proc id hid hal hge)
      bucket_nodup := hbnodup
      bucket_mem := hbmem
      size_pot := hsize
      time_pot := htime }

/-! ### Case 0: `G.rule x = .atomic a` -/

theorem processCase0Loop_inv (G : CollageSystem α) (x : Fin G.size)
    (stOrig : ConvState α G.size) (hinv : ConvInv G (x.1 + 1) stOrig)
    (hunreach : stOrig.reach x.1 = false) {a : α} (hrx : G.rule x = .atomic a) :
    ∀ (qs : List ℕ) (st : ConvState α G.size),
      MidInv G x stOrig qs [] st →
      MidInv G x stOrig [] [] (processCase0Loop a qs st) := by
  intro qs
  induction qs with
  | nil => intro st hm; exact hm
  | cons q qs ih =>
    intro st hm
    have hqb : q ∈ stOrig.buckets x := hm.pending_sub q (by simp)
    have hbm := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach q).mp hqb
    obtain ⟨b0, e0, hr0⟩ := hbm.2.2.2
    have hwf_q0 := (nodeWF_trunc_iff hr0).mp (hinv.wf q hbm.1 hbm.2.1)
    have hlenx : stOrig.len x.1 = 1 := by
      rw [hinv.orig_len x, G.expandLen_atomic hrx]
    have hb0 : b0 = 0 := by omega
    have he0 : e0 = 1 := by omega
    have hlenq : st.len q = 1 := by
      rw [hm.len_old q hbm.1]; omega
    have hx_eval : evalWithFuel stOrig.rule (4 * G.size - 1) x.1 = [a] := by
      have hF : 4 * G.size - 1 = (4 * G.size - 2) + 1 := by have := x.2; omega
      rw [hF, evalWithFuel_succ, (hinv.orig_unproc x (Nat.lt_succ_self _)).2, hrx]
    have heval_q : evalWithFuel (updateFn st.rule q (.atomic a)) (4 * G.size) q =
        evalWithFuel stOrig.rule (4 * G.size) q := by
      have hF : 4 * G.size = (4 * G.size - 1) + 1 := by have := x.2; omega
      rw [hF, evalWithFuel_succ, evalWithFuel_succ, updateFn_self, hr0]
      dsimp only
      rw [hx_eval, hb0, he0]
      exact (slice_zero_length [a]).symm
    have hst' : MidInv G x stOrig qs []
        { st with rule := updateFn st.rule q (.atomic a), steps := st.steps + 2 } := by
      refine midInv_rewrite_sink hinv hunreach hm (.atomic a) st.buckets 2 ?_ trivial heval_q
        hm.bucket_nodup ?_ ?_ ?_
      · exact (nodeWF_atomic_iff (a := a)
          (st := { st with rule := updateFn st.rule q (.atomic a) }) (by simp)).mpr hlenq
      · intro y hy hyr id
        rw [hm.bucket_mem y hy hyr id]
        by_cases hidq : id = q
        · subst hidq
          have hrst : st.rule id = .trunc x.1 b0 e0 := by
            rw [hm.rule_keep id hbm.1 (Or.inr (by simp)), hr0]
          simp [hrst, Nat.ne_of_gt hy]
        · simp [hidq]
      · have := hm.size_pot; simp only [List.length_cons] at this; omega
      · have := hm.time_pot; simp only [List.length_cons] at this; nlinarith
    exact ih _ hst'

/-! ### Case 1: `G.rule x = .trunc y b' e'` -/

theorem processCase1TruncLoop_inv (G : CollageSystem α) (x : Fin G.size)
    (stOrig : ConvState α G.size) (hinv : ConvInv G (x.1 + 1) stOrig)
    (hunreach : stOrig.reach x.1 = false) {y b' e' : ℕ} (hrx : G.rule x = .trunc y b' e')
    (hy_lt_x : y < x.1) :
    let yF : Fin G.size := ⟨y, lt_trans hy_lt_x x.2⟩
    ∀ (qs : List ℕ) (st : ConvState α G.size),
      MidInv G x stOrig qs [] st →
      MidInv G x stOrig [] [] (processCase1TruncLoop yF b' qs st) := by
  dsimp only
  set yF : Fin G.size := ⟨y, lt_trans hy_lt_x x.2⟩
  intro qs
  induction qs with
  | nil => intro st hm; exact hm
  | cons q qs ih =>
    intro st hm
    have hqb : q ∈ stOrig.buckets x := hm.pending_sub q (by simp)
    have hbm := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach q).mp hqb
    obtain ⟨b0, e0, hr0⟩ := hbm.2.2.2
    have hrst : st.rule q = .trunc x.1 b0 e0 := by
      rw [hm.rule_keep q hbm.1 (Or.inr (by simp)), hr0]
    have hwf_q0 := (nodeWF_trunc_iff hr0).mp (hinv.wf q hbm.1 hbm.2.1)
    have hrx0 : stOrig.rule x.1 = .trunc y b' e' := by
      rw [(hinv.orig_unproc x (Nat.lt_succ_self _)).2, hrx]
    have hwf_x0 := (nodeWF_trunc_iff hrx0).mp
      (hinv.wf x.1 (lt_of_lt_of_le x.2 hinv.nextId_ge) (hinv.orig_unproc x (Nat.lt_succ_self _)).1)
    have hy_lt_next : y < st.nextId :=
      lt_of_lt_of_le (lt_of_lt_of_le yF.2 hinv.nextId_ge) hm.nextId_ge
    have hy_al : st.alive y = true := by
      rw [hm.alive_old y (lt_of_lt_of_le yF.2 hinv.nextId_ge)]
      have hne : y ≠ x.1 := by omega
      simp only [hne, ↓reduceIte]
      exact (hinv.orig_unproc yF (by dsimp only [yF]; omega)).1
    have hy_rk : st.rank y = 4 * y := by
      rw [hm.rank_old y (lt_of_lt_of_le yF.2 hinv.nextId_ge)]
      simpa [yF] using hinv.orig_rank yF
    have hq_rk : 4 * (x.1 + 1) ≤ st.rank q := by
      rw [hm.rank_old q hbm.1]; exact hinv.proc_rank q hbm.1 hbm.2.1 hbm.2.2.1
    have hy_len : st.len y = stOrig.len y := hm.len_old y (lt_of_lt_of_le yF.2 hinv.nextId_ge)
    have hq_len : st.len q = e0 - b0 := by rw [hm.len_old q hbm.1]; exact hwf_q0.2.2.2.2.2
    have hq_al : st.alive q = true := by
      rw [hm.alive_old q hbm.1]
      have hne : q ≠ x.1 := by omega
      simp only [hne, ↓reduceIte]
      exact hbm.2.1
    have hwf_new :
        NodeWF { st with rule := updateFn st.rule q (.trunc y (b' + b0) (b' + e0)) } q := by
      rcases hwf_q0 with ⟨_, _, _, hb0e0, he0x, _⟩
      rcases hwf_x0 with ⟨_, _, _, hb'e', he'y, hlenx0⟩
      refine (nodeWF_trunc_iff (y := y) (b := b' + b0) (e := b' + e0)
        (st := { st with rule := updateFn st.rule q (.trunc y (b' + b0) (b' + e0)) })
        (by simp)).mpr ⟨hy_lt_next, hy_al, by dsimp only; omega, by omega,
          by dsimp only; omega, by dsimp only; omega⟩
    have heval_q :
        evalWithFuel (updateFn st.rule q (.trunc y (b' + b0) (b' + e0))) (4 * G.size) q =
          evalWithFuel stOrig.rule (4 * G.size) q := by
      have hF : 4 * G.size = (4 * G.size - 1) + 1 := by have := x.2; omega
      have hF1 : 4 * G.size - 1 = (4 * G.size - 2) + 1 := by have := x.2; omega
      have hy_al0 : stOrig.alive y = true :=
        (hinv.orig_unproc yF (by dsimp only [yF]; omega)).1
      have hy_rk0 : stOrig.rank y = 4 * y := by simpa [yF] using hinv.orig_rank yF
      have hagree_y : evalWithFuel (updateFn st.rule q (.trunc y (b' + b0) (b' + e0)))
          (4 * G.size - 1) y = evalWithFuel stOrig.rule (4 * G.size - 2) y := by
        have h1 : evalWithFuel (updateFn st.rule q (.trunc y (b' + b0) (b' + e0)))
            (4 * G.size - 1) y = evalWithFuel stOrig.rule (4 * G.size - 1) y := by
          refine evalWithFuel_eq_of_agree_lt (R := 4 * x.1)
            (st₂ := { st with rule := updateFn st.rule q (.trunc y (b' + b0) (b' + e0)) })
            hinv.wf ?_ (4 * G.size - 1) y
            (lt_of_lt_of_le yF.2 hinv.nextId_ge) hy_al0
            (by rw [hy_rk0]; have := x.2; omega) (by rw [hy_rk0]; omega)
          intro id hid hal hrk
          have hidq : id ≠ q := by intro heq; subst heq; rw [hm.rank_old id hbm.1] at hq_rk; omega
          dsimp only
          rw [updateFn_of_ne _ hidq]
          apply hm.rule_keep id hid; left
          intro hmem
          have hbm' := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach id).mp hmem
          have := hinv.proc_rank id hbm'.1 hbm'.2.1 hbm'.2.2.1; omega
        rw [h1]
        exact evalWithFuel_indep hinv.wf (4 * G.size - 1) (4 * G.size - 2) y
          (lt_of_lt_of_le yF.2 hinv.nextId_ge) hy_al0
          (by rw [hy_rk0]; have := x.2; omega) (by rw [hy_rk0]; have := x.2; omega)
      rw [hF, evalWithFuel_succ, evalWithFuel_succ, updateFn_self, hr0]
      dsimp only
      rw [hagree_y, hF1, evalWithFuel_succ, hrx0]
      dsimp only
      rcases hwf_q0 with ⟨_, _, _, _, he0x, _⟩
      rcases hwf_x0 with ⟨_, _, _, _, _, hlenx0⟩
      rw [slice_slice (by omega)]
    have hst' : MidInv G x stOrig qs []
        { st with
          rule := updateFn st.rule q (.trunc y (b' + b0) (b' + e0))
          buckets := pushBucket st.buckets yF q
          steps := st.steps + 3 } := by
      refine midInv_rewrite_sink hinv hunreach hm (.trunc y (b' + b0) (b' + e0))
        (pushBucket st.buckets yF q) 3 hwf_new (by omega) heval_q ?_ ?_ ?_ ?_
      · intro z hz hzr
        by_cases hzy : z = yF
        · subst hzy
          rw [pushBucket_self, List.nodup_cons]
          refine ⟨fun hmem => ?_, hm.bucket_nodup yF hz hzr⟩
          have hbm' := (hm.bucket_mem yF hz hzr q).mp hmem
          obtain ⟨b1, e1, hr1⟩ := hbm'.2.2.2
          rw [hrst] at hr1; injection hr1 with heq; dsimp only [yF] at heq; omega
        · rw [pushBucket_of_ne _ hzy]; exact hm.bucket_nodup z hz hzr
      · intro z hz hzr id
        by_cases hzy : z = yF
        · subst hzy
          rw [pushBucket_self, List.mem_cons, hm.bucket_mem yF hz hzr id]
          by_cases hidq : id = q
          · subst hidq
            simp only [true_or, true_iff, updateFn_self]
            exact ⟨lt_of_lt_of_le hbm.1 hm.nextId_ge, hq_al, by omega,
              b' + b0, b' + e0, rfl⟩
          · simp [hidq]
        · rw [pushBucket_of_ne _ hzy, hm.bucket_mem z hz hzr id]
          by_cases hidq : id = q
          · subst hidq
            have hzx : z.1 ≠ x.1 := by omega
            have hzy' : z.1 ≠ y := fun h => hzy (Fin.ext h)
            simp [hrst, hzx.symm, hzy'.symm]
          · simp [hidq]
      · have hpush := activeCount_push (t := x.1) (y := yF) hy_lt_x st.buckets q
        have hsp := hm.size_pot
        simp only [List.length_cons] at hsp
        rw [hpush]; omega
      · have hpush := distPot_push (t := x.1) (y := yF) hy_lt_x st.buckets q
        have htp := hm.time_pot
        simp only [List.length_cons] at htp
        rw [hpush]; dsimp only [yF] at *; nlinarith
    simp only [processCase1TruncLoop, hrst]
    exact ih _ hst'

end InvariantProofs

end Papers.arxiv_2509_11602
