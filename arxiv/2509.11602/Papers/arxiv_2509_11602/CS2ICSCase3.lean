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

public import Papers.arxiv_2509_11602.CS2ICSSteps

import Mathlib.Tactic.Linarith

/-!
# Case 3 Conversion Step and Invariant Preservation (Section 3)

This module implements `maxSP`, `processCase3Assign`, and `processCase3` for Case 3 of
Theorem `theo:cs2ics` (`main.tex:295-365`) and proves that `processCase3` completes the
mid-step invariant `MidInv` into `ConvInv G x.1`.

## Main definitions

* `Papers.arxiv_2509_11602.processCase3`: shared Case 3 handler for concatenation and
  repetition rules.
* `Papers.arxiv_2509_11602.Case3ListInv`: semantic invariant on accumulated Case 3 triples.

## Main results

* `Papers.arxiv_2509_11602.processCase3_to_convInv`: invariant completion for Case 3.
-/

public section

namespace Papers.arxiv_2509_11602

section Case3

variable {α : Type*}

/-- Compute maximum suffix and prefix lengths `(maxS, maxP, scanSteps)` over a Case 3 list. -/
def maxSP : List (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | (_, s, p) :: rest =>
      let (ms, mp, c) := maxSP rest
      (max s ms, max p mp, c + 1)

private theorem maxSP_spec (A : List (ℕ × ℕ × ℕ)) :
    let res := maxSP A
    res.2.2 = A.length ∧
    (∀ t ∈ A, t.2.1 ≤ res.1 ∧ t.2.2 ≤ res.2.1) ∧
    (A ≠ [] → (∃ t ∈ A, t.2.1 = res.1) ∧ (∃ t ∈ A, t.2.2 = res.2.1)) := by
  induction A with
  | nil => simp [maxSP]
  | cons hd tl ih =>
    rcases hd with ⟨q, s, p⟩
    rcases ih with ⟨hlen, hle, hne⟩
    simp only [maxSP]
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | htl
      · exact ⟨le_max_left _ _, le_max_left _ _⟩
      · exact ⟨le_trans (hle t htl).1 (le_max_right _ _),
               le_trans (hle t htl).2 (le_max_right _ _)⟩
    · intro _
      cases tl with
      | nil =>
        simp only [maxSP, Nat.max_zero]
        exact ⟨⟨(q, s, p), List.mem_cons_self, rfl⟩,
          ⟨(q, s, p), List.mem_cons_self, rfl⟩⟩
      | cons hd₂ tl₂ =>
        obtain ⟨⟨tS, htS, heqS⟩, ⟨tP, htP, heqP⟩⟩ := hne (List.cons_ne_nil _ _)
        constructor
        · by_cases h : (maxSP (hd₂ :: tl₂)).1 ≤ s
          · exact ⟨(q, s, p), List.mem_cons_self, (Nat.max_eq_left h).symm⟩
          · exact ⟨tS, List.mem_cons_of_mem _ htS,
              heqS.trans (Nat.max_eq_right (by omega)).symm⟩
        · by_cases h : (maxSP (hd₂ :: tl₂)).2.1 ≤ p
          · exact ⟨(q, s, p), List.mem_cons_self, (Nat.max_eq_left h).symm⟩
          · exact ⟨tP, List.mem_cons_of_mem _ htP,
              heqP.trans (Nat.max_eq_right (by omega)).symm⟩

/-- Case 3 inner loop: rewrite each `(q, s, p) ∈ A` to `.concat lhs rhs` using `idS, idP`. -/
def processCase3Assign {m : ℕ} (idS idP maxS maxP rank2 : ℕ) :
    List (ℕ × ℕ × ℕ) → ConvState α m → ConvState α m
  | [], st => st
  | (q, s, p) :: rest, st =>
      let (lhs, st₁) :=
        if s = maxS then (idS, st)
        else
          let id := st.nextId
          (id, { st with
            nextId := id + 1
            rule := updateFn st.rule id (.trunc idS (maxS - s) maxS)
            rank := updateFn st.rank id rank2
            len := updateFn st.len id s
            alive := updateFn st.alive id true
            steps := st.steps + 3 })
      let (rhs, st₂) :=
        if p = maxP then (idP, st₁)
        else
          let id := st₁.nextId
          (id, { st₁ with
            nextId := id + 1
            rule := updateFn st₁.rule id (.trunc idP 0 p)
            rank := updateFn st₁.rank id rank2
            len := updateFn st₁.len id p
            alive := updateFn st₁.alive id true
            steps := st₁.steps + 3 })
      let st₃ : ConvState α m :=
        { st₂ with
          rule := updateFn st₂.rule q (.concat lhs rhs)
          steps := st₂.steps + 2 }
      processCase3Assign idS idP maxS maxP rank2 rest st₃

/-- Case 3 handler shared by `concat y z` and `rep y r` (with `z = y`): creates `S` and `P`
for the maximum suffix/prefix across `A`, pushes `S, P` into `buckets y, buckets z`, and rewrites
all rules in `A`. -/
def processCase3 {m : ℕ} (y z : Fin m) (Ly baseRank : ℕ)
    (A : List (ℕ × ℕ × ℕ)) (st : ConvState α m) : ConvState α m :=
  match A with
  | [] => { st with steps := st.steps + 1 }
  | _ :: _ =>
      let (maxS, maxP, scanSteps) := maxSP A
      let idS := st.nextId
      let idP := st.nextId + 1
      let st₁ : ConvState α m :=
        { st with
          nextId := st.nextId + 2
          rule := updateFn (updateFn st.rule idS (.trunc y.1 (Ly - maxS) Ly))
                    idP (.trunc z.1 0 maxP)
          rank := updateFn (updateFn st.rank idS (baseRank + 1)) idP (baseRank + 1)
          len := updateFn (updateFn st.len idS maxS) idP maxP
          alive := updateFn (updateFn st.alive idS true) idP true
          buckets := pushBucket (pushBucket st.buckets y idS) z idP
          steps := st.steps + scanSteps + 6 }
      processCase3Assign idS idP maxS maxP (baseRank + 2) A st₁


/-! ### Case 3 shared invariant and handler -/

/-- Semantic invariant on the accumulated Case-3 triples `(q, s, p)` for a concatenation or
repetition node with child nonterminals `y, z`. -/
def Case3ListInv (G : CollageSystem α) (y z : Fin G.size)
    (stOrig : ConvState α G.size) (A : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ t ∈ A,
    0 < t.2.1 ∧ t.2.1 ≤ stOrig.len y.1 ∧
    0 < t.2.2 ∧ t.2.2 ≤ stOrig.len z.1 ∧
    stOrig.len t.1 = t.2.1 + t.2.2 ∧
    evalWithFuel stOrig.rule (4 * G.size) t.1 =
      slice (evalWithFuel stOrig.rule (4 * G.size) y.1)
        (stOrig.len y.1 - t.2.1) (stOrig.len y.1) ++
      slice (evalWithFuel stOrig.rule (4 * G.size) z.1) 0 t.2.2

theorem case3ListInv_nil (G : CollageSystem α) (y z : Fin G.size)
    (stOrig : ConvState α G.size) : Case3ListInv G y z stOrig [] := by
  intro _ h; simp at h

theorem case3ListInv_cons {G : CollageSystem α} {y z : Fin G.size}
    {stOrig : ConvState α G.size} {q s p : ℕ} {A : List (ℕ × ℕ × ℕ)}
    (hs1 : 0 < s) (hs2 : s ≤ stOrig.len y.1)
    (hp1 : 0 < p) (hp2 : p ≤ stOrig.len z.1)
    (hlen : stOrig.len q = s + p)
    (heval : evalWithFuel stOrig.rule (4 * G.size) q =
      slice (evalWithFuel stOrig.rule (4 * G.size) y.1) (stOrig.len y.1 - s) (stOrig.len y.1) ++
      slice (evalWithFuel stOrig.rule (4 * G.size) z.1) 0 p)
    (hA : Case3ListInv G y z stOrig A) :
    Case3ListInv G y z stOrig ((q, s, p) :: A) := by
  intro t ht
  simp only [List.mem_cons] at ht
  rcases ht with rfl | htl
  · exact ⟨hs1, hs2, hp1, hp2, hlen, heval⟩
  · exact hA t htl

private def case3NewNodes (maxS maxP : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (_, s, p) :: rest =>
      (if s = maxS then 0 else 1) + (if p = maxP then 0 else 1) + case3NewNodes maxS maxP rest

private theorem case3NewNodes_le (maxS maxP : ℕ) (A : List (ℕ × ℕ × ℕ)) :
    case3NewNodes maxS maxP A ≤ 2 * A.length := by
  induction A with
  | nil => simp [case3NewNodes]
  | cons hd tl ih =>
    rcases hd with ⟨_, s, p⟩
    simp only [case3NewNodes, List.length_cons]
    split_ifs <;> omega

private theorem case3NewNodes_attained_S {maxS maxP : ℕ} {A : List (ℕ × ℕ × ℕ)}
    (hS : ∃ t ∈ A, t.2.1 = maxS) :
    case3NewNodes maxS maxP A + 1 ≤ 2 * A.length := by
  induction A with
  | nil => rcases hS with ⟨_, h, _⟩; simp at h
  | cons hd tl ih =>
    rcases hd with ⟨q, s, p⟩
    simp only [case3NewNodes, List.length_cons]
    rcases hS with ⟨t, ht, hts⟩
    simp only [List.mem_cons] at ht
    rcases ht with rfl | htl
    · dsimp only at hts
      have hle := case3NewNodes_le maxS maxP tl
      simp only [hts, ↓reduceIte]; split_ifs <;> omega
    · have := ih ⟨t, htl, hts⟩
      split_ifs <;> omega

private theorem case3NewNodes_attained_P {maxS maxP : ℕ} {A : List (ℕ × ℕ × ℕ)}
    (hP : ∃ t ∈ A, t.2.2 = maxP) :
    case3NewNodes maxS maxP A + 1 ≤ 2 * A.length := by
  induction A with
  | nil => rcases hP with ⟨_, h, _⟩; simp at h
  | cons hd tl ih =>
    rcases hd with ⟨q, s, p⟩
    simp only [case3NewNodes, List.length_cons]
    rcases hP with ⟨t, ht, htp⟩
    simp only [List.mem_cons] at ht
    rcases ht with rfl | htl
    · dsimp only at htp
      have hle := case3NewNodes_le maxS maxP tl
      simp only [htp, ↓reduceIte]; split_ifs <;> omega
    · have := ih ⟨t, htl, htp⟩
      split_ifs <;> omega

private theorem case3NewNodes_attained_both {maxS maxP : ℕ} {A : List (ℕ × ℕ × ℕ)}
    (hS : ∃ t ∈ A, t.2.1 = maxS) (hP : ∃ t ∈ A, t.2.2 = maxP) :
    case3NewNodes maxS maxP A + 2 ≤ 2 * A.length := by
  induction A with
  | nil => rcases hS with ⟨_, h, _⟩; simp at h
  | cons hd tl ih =>
    rcases hd with ⟨q, s, p⟩
    simp only [case3NewNodes, List.length_cons]
    rcases hS with ⟨tS, htS, hts⟩
    rcases hP with ⟨tP, htP, htp⟩
    simp only [List.mem_cons] at htS htP
    rcases htS with rfl | htSl <;> rcases htP with rfl | htPl
    · dsimp only at hts htp
      have hle := case3NewNodes_le maxS maxP tl
      simp only [hts, htp, ↓reduceIte]; omega
    · dsimp only at hts
      have h1 := case3NewNodes_attained_P (maxS := maxS) ⟨tP, htPl, htp⟩
      simp only [hts, ↓reduceIte]; split_ifs <;> omega
    · dsimp only at htp
      have h1 := case3NewNodes_attained_S (maxP := maxP) ⟨tS, htSl, hts⟩
      simp only [htp, ↓reduceIte]; split_ifs <;> omega
    · have := ih ⟨tS, htSl, hts⟩ ⟨tP, htPl, htp⟩
      split_ifs <;> omega

/-- Loop invariant for `processCase3Assign`, allowing `idS` and `idP` to become reachable once
their max-attaining rules in `A` are rewritten. -/
private structure Case3AssignInv (G : CollageSystem α) (x y z : Fin G.size)
    (stOrig : ConvState α G.size) (idS idP maxS maxP : ℕ)
    (rest : List (ℕ × ℕ × ℕ)) (st : ConvState α G.size) : Prop where
  nextId_ge : idP + 1 ≤ st.nextId
  rest_nodup : (rest.map Prod.fst).Nodup
  rest_sub : ∀ t ∈ rest, t.1 ∈ stOrig.buckets x
  alive_old : ∀ id < stOrig.nextId,
    st.alive id = (if id = x.1 then false else stOrig.alive id)
  alive_new : ∀ id, stOrig.nextId ≤ id → id < st.nextId → st.alive id = true
  rank_old : ∀ id < stOrig.nextId, st.rank id = stOrig.rank id
  rank_new : ∀ id, stOrig.nextId ≤ id → id < st.nextId →
    4 * x.1 < st.rank id ∧ st.rank id < 4 * (x.1 + 1)
  len_old : ∀ id < stOrig.nextId, st.len id = stOrig.len id
  rule_keep : ∀ id < stOrig.nextId,
    id ∉ stOrig.buckets x ∨ id ∈ rest.map Prod.fst → st.rule id = stOrig.rule id
  idS_spec : st.rule idS = .trunc y.1 (stOrig.len y.1 - maxS) (stOrig.len y.1) ∧
    st.rank idS = 4 * x.1 + 1 ∧ st.len idS = maxS
  idP_spec : st.rule idP = .trunc z.1 0 maxP ∧
    st.rank idP = 4 * x.1 + 1 ∧ st.len idP = maxP
  wf : ∀ id < st.nextId, st.alive id = true → id ∉ rest.map Prod.fst → NodeWF st id
  eval_done : ∀ q ∈ stOrig.buckets x, q ∉ rest.map Prod.fst →
    evalWithFuel st.rule (4 * G.size) q = evalWithFuel stOrig.rule (4 * G.size) q
  done_children_lt : ∀ q ∈ stOrig.buckets x, q ∉ rest.map Prod.fst →
    match st.rule q with
    | .atomic _ => True
    | .concat u v => st.rank u < 4 * (x.1 + 1) ∧ st.rank v < 4 * (x.1 + 1)
    | .rep u _ => st.rank u < 4 * (x.1 + 1)
    | .trunc u _ _ => st.rank u < 4 * (x.1 + 1)
  reach_closed : IsReachClosed G st.reach
  reach_x_false : st.reach x.1 = false
  reach_mono : ∀ u, stOrig.reach u = true → st.reach u = true
  reach_iff_unproc : ∀ u : Fin G.size, u.1 < x.1 →
    (st.reach u.1 = true ↔ StateReach G.start.1 st u.1)
  reach_proc_ex : ∀ id < st.nextId, st.alive id = true → x.1 ≤ id →
    id ≠ idS → id ≠ idP → StateReach G.start.1 st id
  reach_S_or : StateReach G.start.1 st idS ∨ ∃ t ∈ rest, t.2.1 = maxS
  reach_P_or : StateReach G.start.1 st idP ∨ ∃ t ∈ rest, t.2.2 = maxP
  bucket_nodup : ∀ w : Fin G.size, w.1 < x.1 → st.reach w.1 = false → (st.buckets w).Nodup
  bucket_mem : ∀ (w : Fin G.size) (_ : w.1 < x.1), st.reach w.1 = false → ∀ (q : ℕ),
    q ∈ st.buckets w ↔
      q < st.nextId ∧ st.alive q = true ∧ x.1 ≤ q ∧ ∃ b e, st.rule q = .trunc w.1 b e
  new_gt_idP_trunc_SP : ∀ id, idP < id → id < st.nextId →
    ∃ b e, st.rule id = .trunc idS b e ∨ st.rule id = .trunc idP b e
  nextId_eq : st.nextId + case3NewNodes maxS maxP rest ≤
    st.nextId + case3NewNodes maxS maxP rest -- tracked externally

private theorem processCase3Assign_inv (G : CollageSystem α) (x y z : Fin G.size)
    (hy : y.1 < x.1) (hz : z.1 < x.1) (stOrig : ConvState α G.size)
    (hinv : ConvInv G (x.1 + 1) stOrig) (hunreach : stOrig.reach x.1 = false)
    (idS idP maxS maxP : ℕ) (hidS_ge : stOrig.nextId ≤ idS) (hidP : idP = idS + 1)
    (hmaxS_pos : 0 < maxS) (hmaxS_le : maxS ≤ stOrig.len y.1)
    (hmaxP_pos : 0 < maxP) (_hmaxP_le : maxP ≤ stOrig.len z.1) :
    ∀ (rest : List (ℕ × ℕ × ℕ)) (st : ConvState α G.size),
      Case3ListInv G y z stOrig rest →
      Case3AssignInv G x y z stOrig idS idP maxS maxP rest st →
      (∀ t ∈ rest, t.2.1 ≤ maxS ∧ t.2.2 ≤ maxP) →
      let st' := processCase3Assign idS idP maxS maxP (4 * x.1 + 2) rest st
      Case3AssignInv G x y z stOrig idS idP maxS maxP [] st' ∧
      st'.nextId = st.nextId + case3NewNodes maxS maxP rest ∧
      st'.steps ≤ st.steps + 8 * rest.length ∧
      st'.buckets = st.buckets ∧
      st'.reach = st.reach := by
  intro rest
  induction rest with
  | nil =>
    intro st _ hci _
    exact ⟨hci, by simp [processCase3Assign, case3NewNodes],
      by simp [processCase3Assign], rfl, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨q, s, p⟩
    intro st hc3 hci hmax
    have ht_c3 := hc3 (q, s, p) List.mem_cons_self
    have ht_max := hmax (q, s, p) List.mem_cons_self
    dsimp only at ht_c3 ht_max
    have hqb : q ∈ stOrig.buckets x := hci.rest_sub (q, s, p) List.mem_cons_self
    have hbm := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach q).mp hqb
    obtain ⟨b0, e0, hr0⟩ := hbm.2.2.2
    have hnd := hci.rest_nodup
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnge := hci.nextId_ge
    have hq_lt_st : q < st.nextId := by omega
    have hq_ne_x : q ≠ x.1 := by omega
    have hq_ne_S : q ≠ idS := by omega
    have hq_ne_P : q ≠ idP := by omega
    have hq_al : st.alive q = true := by
      rw [hci.alive_old q hbm.1]; simp only [hq_ne_x, ↓reduceIte]; exact hbm.2.1
    have hq_rk : 4 * (x.1 + 1) ≤ st.rank q := by
      rw [hci.rank_old q hbm.1]; exact hinv.proc_rank q hbm.1 hbm.2.1 hbm.2.2.1
    have hq_reach : StateReach G.start.1 st q :=
      hci.reach_proc_ex q hq_lt_st hq_al (by omega) hq_ne_S hq_ne_P
    have hrq_st : st.rule q = .trunc x.1 b0 e0 := by
      rw [hci.rule_keep q hbm.1 (Or.inr (by simp)), hr0]
    -- One-step state construction matching `processCase3Assign`
    let step1 :=
      if s = maxS then (idS, st)
      else
        let id := st.nextId
        (id, { st with
          nextId := id + 1
          rule := updateFn st.rule id (.trunc idS (maxS - s) maxS)
          rank := updateFn st.rank id (4 * x.1 + 2)
          len := updateFn st.len id s
          alive := updateFn st.alive id true
          steps := st.steps + 3 })
    set lhs := step1.1
    set st₁ := step1.2
    let step2 :=
      if p = maxP then (idP, st₁)
      else
        let id := st₁.nextId
        (id, { st₁ with
          nextId := id + 1
          rule := updateFn st₁.rule id (.trunc idP 0 p)
          rank := updateFn st₁.rank id (4 * x.1 + 2)
          len := updateFn st₁.len id p
          alive := updateFn st₁.alive id true
          steps := st₁.steps + 3 })
    set rhs := step2.1
    set st₂ := step2.2
    set st₃ : ConvState α G.size :=
      { st₂ with rule := updateFn st₂.rule q (.concat lhs rhs), steps := st₂.steps + 2 }
    -- Elementary facts about `st₁, st₂, st₃`
    have hst₁_next : st₁.nextId = st.nextId + (if s = maxS then 0 else 1) := by
      dsimp only [st₁, step1]; split_ifs <;> rfl
    have hst₂_next : st₂.nextId = st₁.nextId + (if p = maxP then 0 else 1) := by
      dsimp only [st₂, step2]; split_ifs <;> rfl
    have hst₁_steps : st₁.steps ≤ st.steps + 3 := by
      dsimp only [st₁, step1]; split_ifs <;> dsimp only <;> omega
    have hst₂_steps : st₂.steps ≤ st₁.steps + 3 := by
      dsimp only [st₂, step2]; split_ifs <;> dsimp only <;> omega
    have hst₁_buckets : st₁.buckets = st.buckets := by
      dsimp only [st₁, step1]; split_ifs <;> rfl
    have hst₂_buckets : st₂.buckets = st₁.buckets := by
      dsimp only [st₂, step2]; split_ifs <;> rfl
    have hst₁_reach : st₁.reach = st.reach := by
      dsimp only [st₁, step1]; split_ifs <;> rfl
    have hst₂_reach : st₂.reach = st₁.reach := by
      dsimp only [st₂, step2]; split_ifs <;> rfl
    have hlhs_lt : lhs < st₂.nextId := by
      dsimp only [lhs, st₁, st₂, step1, step2]; split_ifs <;> dsimp only <;> omega
    have hrhs_lt : rhs < st₂.nextId := by
      dsimp only [rhs, st₁, st₂, step1, step2]; split_ifs <;> dsimp only <;> omega
    have hlhs_ge : idS ≤ lhs := by
      dsimp only [lhs, step1]; split_ifs <;> dsimp only <;> omega
    have hrhs_ge : idP ≤ rhs := by
      dsimp only [rhs, st₁, step1, step2]; split_ifs <;> dsimp only <;> omega
    have hst₂_agree : ∀ id < st.nextId,
        st₂.rule id = st.rule id ∧ st₂.rank id = st.rank id ∧
        st₂.len id = st.len id ∧ st₂.alive id = st.alive id := by
      intro id hid
      have h1 : st₁.rule id = st.rule id ∧ st₁.rank id = st.rank id ∧
          st₁.len id = st.len id ∧ st₁.alive id = st.alive id := by
        dsimp only [st₁, step1]; split_ifs
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · have hne : id ≠ st.nextId := by omega
          simp [hne]
      have h2 : st₂.rule id = st₁.rule id ∧ st₂.rank id = st₁.rank id ∧
          st₂.len id = st₁.len id ∧ st₂.alive id = st₁.alive id := by
        dsimp only [st₂, step2]; split_ifs
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · have hne : id ≠ st₁.nextId := by omega
          simp [hne]
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
        h2.2.2.2.trans h1.2.2.2⟩
    have hlhs_props : st₃.alive lhs = true ∧ st₃.len lhs = s ∧
        (s = maxS → lhs = idS) ∧
        (s ≠ maxS → lhs = st.nextId ∧ st₃.rule lhs = .trunc idS (maxS - s) maxS ∧
          st₃.rank lhs = 4 * x.1 + 2) ∧
        4 * x.1 < st₃.rank lhs ∧ st₃.rank lhs < 4 * (x.1 + 1) := by
      by_cases hs : s = maxS
      · have hlhs_eq : lhs = idS := by dsimp only [lhs, step1]; simp only [hs, ↓reduceIte]
        have hag := hst₂_agree idS (by omega)
        have hne : idS ≠ q := by omega
        refine ⟨?_, ?_, fun _ => hlhs_eq, fun h => absurd hs h, ?_, ?_⟩
        · simp only [st₃, hlhs_eq, hag.2.2.2]; exact hci.alive_new idS hidS_ge (by omega)
        · simp only [st₃, hlhs_eq, hag.2.2.1, hci.idS_spec.2.2, hs]
        · simp only [st₃, hlhs_eq, hag.2.1, hci.idS_spec.2.1]; omega
        · simp only [st₃, hlhs_eq, hag.2.1, hci.idS_spec.2.1]; omega
      · have hlhs_eq : lhs = st.nextId := by dsimp only [lhs, step1]; simp only [hs, ↓reduceIte]
        have hst1_eq : st₁ = { st with
          nextId := st.nextId + 1
          rule := updateFn st.rule st.nextId (.trunc idS (maxS - s) maxS)
          rank := updateFn st.rank st.nextId (4 * x.1 + 2)
          len := updateFn st.len st.nextId s
          alive := updateFn st.alive st.nextId true
          steps := st.steps + 3 } := by dsimp only [st₁, step1]; simp only [hs, ↓reduceIte]
        have hne_q : st.nextId ≠ q := by omega
        have hst2_lhs : st₂.rule st.nextId = st₁.rule st.nextId ∧
            st₂.rank st.nextId = st₁.rank st.nextId ∧
            st₂.len st.nextId = st₁.len st.nextId ∧
            st₂.alive st.nextId = st₁.alive st.nextId := by
          dsimp only [st₂, step2]; split_ifs
          · exact ⟨rfl, rfl, rfl, rfl⟩
          · have hne1 : st.nextId ≠ st₁.nextId := by rw [hst1_eq]; dsimp only; omega
            simp [hne1]
        refine ⟨?_, ?_, fun h => absurd h hs, fun _ => ⟨hlhs_eq, ?_, ?_⟩, ?_, ?_⟩
        · simp [st₃, hlhs_eq, hst2_lhs.2.2.2, hst1_eq]
        · simp [st₃, hlhs_eq, hst2_lhs.2.2.1, hst1_eq]
        · simp [st₃, hlhs_eq, hne_q, hst2_lhs.1, hst1_eq]
        · simp [st₃, hlhs_eq, hst2_lhs.2.1, hst1_eq]
        · simp [st₃, hlhs_eq, hst2_lhs.2.1, hst1_eq]
        · simp only [st₃, hlhs_eq, hst2_lhs.2.1, hst1_eq, updateFn_self]; omega
    have hrhs_props : st₃.alive rhs = true ∧ st₃.len rhs = p ∧
        (p = maxP → rhs = idP) ∧
        (p ≠ maxP → rhs = st₁.nextId ∧ st₃.rule rhs = .trunc idP 0 p ∧
          st₃.rank rhs = 4 * x.1 + 2) ∧
        4 * x.1 < st₃.rank rhs ∧ st₃.rank rhs < 4 * (x.1 + 1) := by
      by_cases hp : p = maxP
      · have hrhs_eq : rhs = idP := by dsimp only [rhs, step2]; simp only [hp, ↓reduceIte]
        have hag := hst₂_agree idP (by omega)
        refine ⟨?_, ?_, fun _ => hrhs_eq, fun h => absurd hp h, ?_, ?_⟩
        · simp only [st₃, hrhs_eq, hag.2.2.2]; exact hci.alive_new idP (by omega) (by omega)
        · simp only [st₃, hrhs_eq, hag.2.2.1, hci.idP_spec.2.2, hp]
        · simp only [st₃, hrhs_eq, hag.2.1, hci.idP_spec.2.1]; omega
        · simp only [st₃, hrhs_eq, hag.2.1, hci.idP_spec.2.1]; omega
      · have hrhs_eq : rhs = st₁.nextId := by
          dsimp only [rhs, step2]; simp only [hp, ↓reduceIte]
        have hst2_eq : st₂ = { st₁ with
          nextId := st₁.nextId + 1
          rule := updateFn st₁.rule st₁.nextId (.trunc idP 0 p)
          rank := updateFn st₁.rank st₁.nextId (4 * x.1 + 2)
          len := updateFn st₁.len st₁.nextId p
          alive := updateFn st₁.alive st₁.nextId true
          steps := st₁.steps + 3 } := by dsimp only [st₂, step2]; simp only [hp, ↓reduceIte]
        have hne_q : st₁.nextId ≠ q := by omega
        refine ⟨?_, ?_, fun h => absurd h hp, fun _ => ⟨hrhs_eq, ?_, ?_⟩, ?_, ?_⟩
        · simp [st₃, hrhs_eq, hst2_eq]
        · simp [st₃, hrhs_eq, hst2_eq]
        · simp [st₃, hrhs_eq, hne_q, hst2_eq]
        · simp [st₃, hrhs_eq, hst2_eq]
        · simp [st₃, hrhs_eq, hst2_eq]
        · simp only [st₃, hrhs_eq, hst2_eq, updateFn_self]; omega
    -- Every new node in `[st.nextId, st₃.nextId)` is either `lhs` or `rhs`
    have hst3_ge : st.nextId ≤ st₃.nextId := by dsimp only [st₃]; omega
    have hnew_cases : ∀ id, st.nextId ≤ id → id < st₃.nextId →
        (s ≠ maxS ∧ id = lhs) ∨ (p ≠ maxP ∧ id = rhs) := by
      intro id h1 h2
      by_cases hs : s = maxS
      · by_cases hp : p = maxP
        · simp only [st₃, hst₂_next, hst₁_next, hs, hp, ↓reduceIte] at h2; omega
        · right; refine ⟨hp, ?_⟩
          have : st₁.nextId = st.nextId := by simp [hst₁_next, hs]
          have : st₃.nextId = st.nextId + 1 := by simp [st₃, hst₂_next, this, hp]
          have : rhs = st₁.nextId := (hrhs_props.2.2.2.1 hp).1
          omega
      · by_cases hid1 : id = st.nextId
        · left; exact ⟨hs, hid1.trans (hlhs_props.2.2.2.1 hs).1.symm⟩
        · by_cases hp : p = maxP
          · simp only [st₃, hst₂_next, hst₁_next, hs, hp, ↓reduceIte] at h2; omega
          · right; refine ⟨hp, ?_⟩
            have h1' : st₁.nextId = st.nextId + 1 := by simp [hst₁_next, hs]
            have h2' : st₃.nextId = st.nextId + 2 := by simp [st₃, hst₂_next, h1', hp]
            have hr' : rhs = st₁.nextId := (hrhs_props.2.2.2.1 hp).1
            omega
    -- Reachability: every old edge persists; new edges are only `q → lhs` and `q → rhs`
    have hedge_mono : ∀ u v, StateNonTruncEdge st u v → StateNonTruncEdge st₃ u v := by
      intro u v huv
      rw [stateNonTruncEdge_iff] at huv ⊢
      have hag_u := hst₂_agree u huv.1
      have hag_v := hst₂_agree v huv.2.1
      have huq : u ≠ q := by
        intro heq; subst heq; rw [hrq_st] at huv; exact huv.2.2.2.2
      exact ⟨by omega, by omega, by simp [st₃, hag_u.2.2.2, huv.2.2.1],
        by simp [st₃, hag_v.2.2.2, huv.2.2.2.1],
        by simpa [st₃, huq, hag_u.1] using huv.2.2.2.2⟩
    have hedge_back : ∀ u v, StateNonTruncEdge st₃ u v →
        StateNonTruncEdge st u v ∨ (u = q ∧ (v = lhs ∨ v = rhs)) := by
      intro u v huv
      rw [stateNonTruncEdge_iff] at huv
      by_cases huq : u = q
      · subst huq
        simp only [st₃, updateFn_self] at huv
        exact Or.inr ⟨rfl, huv.2.2.2.2⟩
      · by_cases hu_old : u < st.nextId
        · have hag_u := hst₂_agree u hu_old
          have hv_old : v < st.nextId := by
            have hru : st₃.rule u = st.rule u := by simp [st₃, huq, hag_u.1]
            rw [hru] at huv
            by_cases hnot : u ∉ ((q, s, p) :: tl).map Prod.fst
            · have hwf_u := hci.wf u hu_old (by simpa [st₃, hag_u.2.2.2] using huv.2.2.1) hnot
              cases hr : st.rule u with
              | concat a b =>
                rw [hr] at huv
                have h := (nodeWF_concat_iff hr).mp hwf_u
                rcases huv.2.2.2.2 with rfl | rfl <;> [exact h.1; exact h.2.1]
              | rep a r =>
                rw [hr] at huv
                have h := (nodeWF_rep_iff hr).mp hwf_u
                rcases huv.2.2.2.2 with rfl; exact h.1
              | atomic _ => rw [hr] at huv; exact False.elim huv.2.2.2.2
              | trunc _ _ _ => rw [hr] at huv; exact False.elim huv.2.2.2.2
            · simp only [List.map_cons, List.mem_cons, not_or, not_and_or, not_not] at hnot
              have hmem : u ∈ ((q, s, p) :: tl).map Prod.fst := by
                rcases hnot with rfl | hmem'
                · exact absurd rfl huq
                · exact List.mem_cons_of_mem _ hmem'
              have hub : u ∈ stOrig.buckets x := by
                rcases List.mem_map.mp hmem with ⟨t, ht, rfl⟩; exact hci.rest_sub t ht
              have hbm' := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach u).mp hub
              obtain ⟨b', e', hr'⟩ := hbm'.2.2.2
              have hru' : st.rule u = .trunc x.1 b' e' := by
                rw [hci.rule_keep u hbm'.1 (Or.inr hmem), hr']
              rw [hru'] at huv; exact False.elim huv.2.2.2.2
          have hag_v := hst₂_agree v hv_old
          left
          rw [stateNonTruncEdge_iff]
          exact ⟨hu_old, hv_old, by simpa [st₃, hag_u.2.2.2] using huv.2.2.1,
            by simpa [st₃, hag_v.2.2.2] using huv.2.2.2.1,
            by simpa [st₃, huq, hag_u.1] using huv.2.2.2.2⟩
        · -- `u ≥ st.nextId`, so `u` is a new trunc node → no outgoing non-trunc edges!
          rcases hnew_cases u (by omega) huv.1 with ⟨hs, rfl⟩ | ⟨hp, rfl⟩
          · rw [(hlhs_props.2.2.2.1 hs).2.1] at huv; exact False.elim huv.2.2.2.2
          · rw [(hrhs_props.2.2.2.1 hp).2.1] at huv; exact False.elim huv.2.2.2.2
    have hreach_old_iff : ∀ u < stOrig.nextId,
        StateReach G.start.1 st₃ u ↔ StateReach G.start.1 st u := by
      intro u hu
      constructor
      · intro h
        -- Show no step in `st₃` enters `lhs` or `rhs` and then leaves them
        have haux : ∀ v, StateReach G.start.1 st₃ v →
            StateReach G.start.1 st v ∨ v = lhs ∨ v = rhs := by
          intro v hv
          refine stateReach_ind (P := fun w => StateReach G.start.1 st w ∨ w = lhs ∨ w = rhs)
            (Or.inl stateReach_refl) (fun {a b} _ hab ih => ?_) hv
          rcases hedge_back a b hab with hold | ⟨rfl, hbr⟩
          · rcases ih with hst_a | rfl | rfl
            · exact Or.inl (stateReach_tail hst_a hold)
            · rw [stateNonTruncEdge_iff] at hold
              by_cases hs : s = maxS
              · rw [hlhs_props.2.2.1 hs, hci.idS_spec.1] at hold; exact False.elim hold.2.2.2.2
              · rw [(hlhs_props.2.2.2.1 hs).1] at hold; omega
            · rw [stateNonTruncEdge_iff] at hold
              by_cases hp : p = maxP
              · rw [hrhs_props.2.2.1 hp, hci.idP_spec.1] at hold; exact False.elim hold.2.2.2.2
              · rw [(hrhs_props.2.2.2.1 hp).1] at hold; omega
          · exact Or.inr hbr
        rcases haux u h with hst_u | rfl | rfl
        · exact hst_u
        · omega
        · omega
      · exact stateReach_mono hedge_mono
    have hq_reach3 : StateReach G.start.1 st₃ q := stateReach_mono hedge_mono hq_reach
    have hlhs_reach3 : StateReach G.start.1 st₃ lhs := by
      refine stateReach_tail hq_reach3 ?_
      rw [stateNonTruncEdge_iff]
      exact ⟨by omega, hlhs_lt, by simpa [st₃, (hst₂_agree q hq_lt_st).2.2.2] using hq_al,
        hlhs_props.1, by simp [st₃]⟩
    have hrhs_reach3 : StateReach G.start.1 st₃ rhs := by
      refine stateReach_tail hq_reach3 ?_
      rw [stateNonTruncEdge_iff]
      exact ⟨by omega, hrhs_lt, by simpa [st₃, (hst₂_agree q hq_lt_st).2.2.2] using hq_al,
        hrhs_props.1, by simp [st₃]⟩
    -- Semantic preservation for `q`
    have hagree_3_orig : ∀ id < stOrig.nextId, stOrig.alive id = true →
        stOrig.rank id < 4 * x.1 → st₃.rule id = stOrig.rule id := by
      intro id hid _ hrk
      have hid_st : id < st.nextId := lt_of_lt_of_le hid (by omega)
      have hidq : id ≠ q := by intro heq; subst heq; rw [hci.rank_old id hbm.1] at hq_rk; omega
      rw [show st₃.rule id = st.rule id by simp [st₃, hidq, (hst₂_agree id hid_st).1]]
      apply hci.rule_keep id hid; left
      intro hmem
      have hbm' := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach id).mp hmem
      have := hinv.proc_rank id hbm'.1 hbm'.2.1 hbm'.2.2.1; omega
    have heval_lt_orig_3 : ∀ w : Fin G.size, w.1 < x.1 →
        ∀ f, 4 * w.1 < f →
        evalWithFuel st₃.rule f w.1 = evalWithFuel stOrig.rule (4 * G.size) w.1 := by
      intro w hw f hf
      have hw_lt : w.1 < stOrig.nextId := lt_of_lt_of_le w.2 hinv.nextId_ge
      have hw_al : stOrig.alive w.1 = true := (hinv.orig_unproc w (by omega)).1
      have hw_rk : stOrig.rank w.1 = 4 * w.1 := hinv.orig_rank w
      rw [evalWithFuel_eq_of_agree_lt (R := 4 * x.1) (st₂ := st₃) hinv.wf hagree_3_orig f w.1
        hw_lt hw_al (by omega) (by omega)]
      exact evalWithFuel_indep hinv.wf f (4 * G.size) w.1 hw_lt hw_al
        (by omega) (by have := x.2; omega)
    have hF1 : 4 * G.size = (4 * G.size - 1) + 1 := by have := x.2; omega
    have hF2 : 4 * G.size - 1 = (4 * G.size - 2) + 1 := by have := x.2; omega
    have hF3 : 4 * G.size - 2 = (4 * G.size - 3) + 1 := by have := x.2; omega
    have heval_idS : ∀ f, f = 4 * G.size - 1 ∨ f = 4 * G.size - 2 →
        evalWithFuel st₃.rule f idS =
          slice (evalWithFuel stOrig.rule (4 * G.size) y.1)
            (stOrig.len y.1 - maxS) (stOrig.len y.1) := by
      intro f hf
      have hrS : st₃.rule idS = .trunc y.1 (stOrig.len y.1 - maxS) (stOrig.len y.1) := by
        simp only [st₃, updateFn_of_ne _ hq_ne_S.symm, (hst₂_agree idS (by omega)).1,
          hci.idS_spec.1]
      rcases hf with rfl | rfl
      · rw [hF2, evalWithFuel_succ, hrS]; dsimp only
        rw [heval_lt_orig_3 y hy _ (by have := x.2; omega)]
      · rw [hF3, evalWithFuel_succ, hrS]; dsimp only
        rw [heval_lt_orig_3 y hy _ (by have := x.2; omega)]
    have heval_idP : ∀ f, f = 4 * G.size - 1 ∨ f = 4 * G.size - 2 →
        evalWithFuel st₃.rule f idP =
          slice (evalWithFuel stOrig.rule (4 * G.size) z.1) 0 maxP := by
      intro f hf
      have hrP : st₃.rule idP = .trunc z.1 0 maxP := by
        simp only [st₃, updateFn_of_ne _ hq_ne_P.symm, (hst₂_agree idP (by omega)).1,
          hci.idP_spec.1]
      rcases hf with rfl | rfl
      · rw [hF2, evalWithFuel_succ, hrP]; dsimp only
        rw [heval_lt_orig_3 z hz _ (by have := x.2; omega)]
      · rw [hF3, evalWithFuel_succ, hrP]; dsimp only
        rw [heval_lt_orig_3 z hz _ (by have := x.2; omega)]
    have heval_q :
        evalWithFuel st₃.rule (4 * G.size) q = evalWithFuel stOrig.rule (4 * G.size) q := by
      rw [ht_c3.2.2.2.2.2, hF1, evalWithFuel_succ]
      simp only [st₃, updateFn_self]
      have hl : evalWithFuel st₃.rule (4 * G.size - 1) lhs =
          slice (evalWithFuel stOrig.rule (4 * G.size) y.1)
            (stOrig.len y.1 - s) (stOrig.len y.1) := by
        by_cases hs : s = maxS
        · rw [hlhs_props.2.2.1 hs, heval_idS _ (Or.inl rfl), hs]
        · rw [hF2, evalWithFuel_succ, (hlhs_props.2.2.2.1 hs).2.1]
          dsimp only
          rw [heval_idS _ (Or.inr rfl), slice_slice (by omega)]
          have h1 : stOrig.len y.1 - maxS + (maxS - s) = stOrig.len y.1 - s := by omega
          have h2 : stOrig.len y.1 - maxS + maxS = stOrig.len y.1 := by omega
          rw [h1, h2]
      have hr : evalWithFuel st₃.rule (4 * G.size - 1) rhs =
          slice (evalWithFuel stOrig.rule (4 * G.size) z.1) 0 p := by
        by_cases hp : p = maxP
        · rw [hrhs_props.2.2.1 hp, heval_idP _ (Or.inl rfl), hp]
        · rw [hF2, evalWithFuel_succ, (hrhs_props.2.2.2.1 hp).2.1]
          dsimp only
          rw [heval_idP _ (Or.inr rfl), slice_slice (by omega)]
          simp
      rw [hl, hr, ← hF1]
    -- Establish `Case3AssignInv` for `st₃` and `tl`
    have hci3 : Case3AssignInv G x y z stOrig idS idP maxS maxP tl st₃ := by
      refine
        { nextId_ge := by have := hci.nextId_ge; omega
          rest_nodup := hnd.2
          rest_sub := fun t ht => hci.rest_sub t (List.mem_cons_of_mem _ ht)
          alive_old := fun id hid => by
            have hag := hst₂_agree id (lt_of_lt_of_le hid (by have := hci.nextId_ge; omega))
            simp only [st₃, hag.2.2.2]; exact hci.alive_old id hid
          alive_new := fun id h1 h2 => by
            by_cases hold : id < st.nextId
            · simp only [st₃, (hst₂_agree id hold).2.2.2]; exact hci.alive_new id h1 hold
            · rcases hnew_cases id (by omega) h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact hlhs_props.1
              · exact hrhs_props.1
          rank_old := fun id hid => by
            have hag := hst₂_agree id (lt_of_lt_of_le hid (by have := hci.nextId_ge; omega))
            simp only [st₃, hag.2.1]; exact hci.rank_old id hid
          rank_new := fun id h1 h2 => by
            by_cases hold : id < st.nextId
            · simp only [st₃, (hst₂_agree id hold).2.1]; exact hci.rank_new id h1 hold
            · rcases hnew_cases id (by omega) h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact ⟨hlhs_props.2.2.2.2.1, hlhs_props.2.2.2.2.2⟩
              · exact ⟨hrhs_props.2.2.2.2.1, hrhs_props.2.2.2.2.2⟩
          len_old := fun id hid => by
            have hag := hst₂_agree id (lt_of_lt_of_le hid (by have := hci.nextId_ge; omega))
            simp only [st₃, hag.2.2.1]; exact hci.len_old id hid
          rule_keep := fun id hid hcond => by
            have hid_st : id < st.nextId := lt_of_lt_of_le hid (by have := hci.nextId_ge; omega)
            have hidq : id ≠ q := by
              intro heq; subst heq
              rcases hcond with hnot | hmem
              · exact hnot hqb
              · exact hnd.1 hmem
            simp only [st₃, updateFn_of_ne _ hidq, (hst₂_agree id hid_st).1]
            exact hci.rule_keep id hid (Or.imp_right (List.mem_cons_of_mem _) hcond)
          idS_spec := by
            have hag := hst₂_agree idS (by omega)
            exact ⟨by simp [st₃, hq_ne_S.symm, hag.1, hci.idS_spec.1],
              by simp [st₃, hag.2.1, hci.idS_spec.2.1],
              by simp [st₃, hag.2.2.1, hci.idS_spec.2.2]⟩
          idP_spec := by
            have hag := hst₂_agree idP (by omega)
            exact ⟨by simp [st₃, hq_ne_P.symm, hag.1, hci.idP_spec.1],
              by simp [st₃, hag.2.1, hci.idP_spec.2.1],
              by simp [st₃, hag.2.2.1, hci.idP_spec.2.2]⟩
          wf := fun id hid hal hnot => by
            by_cases hidq : id = q
            · subst hidq
              have hlen_q : st₃.len id = s + p := by
                simp only [st₃, (hst₂_agree id hq_lt_st).2.2.1, hci.len_old id hbm.1]
                exact ht_c3.2.2.2.2.1
              have hrk_q : st₃.rank id = st.rank id := (hst₂_agree id hq_lt_st).2.1
              refine (nodeWF_concat_iff (y := lhs) (z := rhs) (st := st₃) (by simp [st₃])).mpr
                ⟨hlhs_lt, hrhs_lt, hlhs_props.1, hrhs_props.1,
                 by omega, by omega, by rw [hlen_q, hlhs_props.2.1, hrhs_props.2.1]⟩
            · by_cases hold : id < st.nextId
              · have hag := hst₂_agree id hold
                have hnot' : id ∉ ((q, s, p) :: tl).map Prod.fst := by
                  simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hidq, hnot⟩
                have hwf0 := hci.wf id hold (by simpa [st₃, hag.2.2.2] using hal) hnot'
                have hru : st₃.rule id = st.rule id := by simp [st₃, hidq, hag.1]
                have hlt3 : st.nextId ≤ st₃.nextId := by dsimp only [st₃]; omega
                cases hr : st.rule id with
                | atomic a =>
                  have h := (nodeWF_atomic_iff hr).mp hwf0
                  exact (nodeWF_atomic_iff (hru.trans hr)).mpr (by simpa [st₃, hag.2.2.1] using h)
                | concat a b =>
                  have h := (nodeWF_concat_iff hr).mp hwf0
                  have ha := hst₂_agree a h.1
                  have hb := hst₂_agree b h.2.1
                  exact (nodeWF_concat_iff (hru.trans hr)).mpr
                    ⟨by omega, by omega, by simpa [st₃, ha.2.2.2] using h.2.2.1,
                     by simpa [st₃, hb.2.2.2] using h.2.2.2.1,
                     by simpa [st₃, ha.2.1, hag.2.1] using h.2.2.2.2.1,
                     by simpa [st₃, hb.2.1, hag.2.1] using h.2.2.2.2.2.1,
                     by simpa [st₃, hag.2.2.1, ha.2.2.1, hb.2.2.1] using h.2.2.2.2.2.2⟩
                | rep a r =>
                  have h := (nodeWF_rep_iff hr).mp hwf0
                  have ha := hst₂_agree a h.1
                  exact (nodeWF_rep_iff (hru.trans hr)).mpr
                    ⟨by omega, by simpa [st₃, ha.2.2.2] using h.2.1,
                     by simpa [st₃, ha.2.1, hag.2.1] using h.2.2.1, h.2.2.2.1,
                     by simpa [st₃, hag.2.2.1, ha.2.2.1] using h.2.2.2.2⟩
                | trunc a b e =>
                  have h := (nodeWF_trunc_iff hr).mp hwf0
                  have ha := hst₂_agree a h.1
                  exact (nodeWF_trunc_iff (hru.trans hr)).mpr
                    ⟨by omega, by simpa [st₃, ha.2.2.2] using h.2.1,
                     by simpa [st₃, ha.2.1, hag.2.1] using h.2.2.1, h.2.2.2.1,
                     by simpa [st₃, ha.2.2.1] using h.2.2.2.2.1,
                     by simpa [st₃, hag.2.2.1] using h.2.2.2.2.2⟩
              · rcases hnew_cases id (by omega) hid with ⟨hs, rfl⟩ | ⟨hp, rfl⟩
                · have hagS := hst₂_agree idS (by omega)
                  have hrS3 : st₃.rank idS = 4 * x.1 + 1 := by
                    simp [st₃, hagS.2.1, hci.idS_spec.2.1]
                  have hlS3 : st₃.len idS = maxS := by
                    simp [st₃, hagS.2.2.1, hci.idS_spec.2.2]
                  refine (nodeWF_trunc_iff (hlhs_props.2.2.2.1 hs).2.1).mpr
                    ⟨by omega,
                     by simp [st₃, hagS.2.2.2, hci.alive_new idS hidS_ge (by omega)],
                     by rw [hrS3, (hlhs_props.2.2.2.1 hs).2.2]; omega,
                     by omega,
                     by rw [hlS3],
                     by rw [hlhs_props.2.1]; omega⟩
                · have hagP := hst₂_agree idP (by omega)
                  have hrP3 : st₃.rank idP = 4 * x.1 + 1 := by
                    simp [st₃, hagP.2.1, hci.idP_spec.2.1]
                  have hlP3 : st₃.len idP = maxP := by
                    simp [st₃, hagP.2.2.1, hci.idP_spec.2.2]
                  refine (nodeWF_trunc_iff (hrhs_props.2.2.2.1 hp).2.1).mpr
                    ⟨by omega,
                     by simp [st₃, hagP.2.2.2, hci.alive_new idP (by omega) (by omega)],
                     by rw [hrP3, (hrhs_props.2.2.2.1 hp).2.2]; omega,
                     ht_c3.2.2.1,
                     by rw [hlP3]; exact ht_max.2,
                     by rw [hrhs_props.2.1]; omega⟩
          eval_done := fun id hid hnot => by
            by_cases hidq : id = q
            · subst hidq; exact heval_q
            · have hnot' : id ∉ ((q, s, p) :: tl).map Prod.fst := by
                simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hidq, hnot⟩
              have hbm' := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach id).mp hid
              have hid_st : id < st.nextId := lt_of_lt_of_le hbm'.1 (by omega)
              have hid_ne : id ≠ x.1 := by omega
              have hid_al : st.alive id = true := by
                rw [hci.alive_old id hbm'.1]; simp only [hid_ne, ↓reduceIte]; exact hbm'.2.1
              have hid_rk_lt : st.rank id < 4 * G.size := by
                rw [hci.rank_old id hbm'.1]; exact hinv.rank_lt id hbm'.1 hbm'.2.1
              have hwf_id := hci.wf id hid_st hid_al hnot'
              have hch := hci.done_children_lt id hid hnot'
              rw [← hci.eval_done id hid hnot']
              have hwf_lt : ∀ u < st.nextId, st.alive u = true → st.rank u < 4 * (x.1 + 1) →
                  NodeWF st u := fun u hu hal hrk => by
                apply hci.wf u hu hal
                intro hmem
                rcases List.mem_map.mp hmem with ⟨t, ht, rfl⟩
                have hbmt := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach t.1).mp
                  (hci.rest_sub t ht)
                have := hinv.proc_rank t.1 hbmt.1 hbmt.2.1 hbmt.2.2.1
                rw [hci.rank_old t.1 hbmt.1] at hrk; omega
              have hagree_lt : ∀ u < st.nextId, st.alive u = true →
                  st.rank u < 4 * (x.1 + 1) → st₃.rule u = st.rule u := fun u hu _ hrk => by
                have huq : u ≠ q := fun heq => by subst heq; omega
                simp [st₃, huq, (hst₂_agree u hu).1]
              have heval_lt : ∀ u < st.nextId, st.alive u = true →
                  st.rank u < st.rank id → st.rank u < 4 * (x.1 + 1) →
                  evalWithFuel st₃.rule (4 * G.size - 1) u =
                    evalWithFuel st.rule (4 * G.size - 1) u := by
                intro u hu hal hrid hrk
                have haux : ∀ f v, v < st.nextId → st.alive v = true →
                    st.rank v < f → st.rank v < 4 * (x.1 + 1) →
                    evalWithFuel st₃.rule f v = evalWithFuel st.rule f v := by
                  intro f
                  induction f with
                  | zero => intro _ _ _ h _; omega
                  | succ f ihf =>
                    intro v hv halv hrf hrkv
                    have hn := hwf_lt v hv halv hrkv
                    rw [evalWithFuel_succ, evalWithFuel_succ, hagree_lt v hv halv hrkv]
                    cases hr : st.rule v with
                    | atomic _ => rfl
                    | concat a b =>
                      dsimp only
                      have h := (nodeWF_concat_iff hr).mp hn
                      rw [ihf a h.1 h.2.2.1 (by omega) (by omega),
                          ihf b h.2.1 h.2.2.2.1 (by omega) (by omega)]
                    | rep a r =>
                      dsimp only
                      have h := (nodeWF_rep_iff hr).mp hn
                      rw [ihf a h.1 h.2.1 (by omega) (by omega)]
                    | trunc a b e =>
                      dsimp only
                      have h := (nodeWF_trunc_iff hr).mp hn
                      rw [ihf a h.1 h.2.1 (by omega) (by omega)]
                exact haux (4 * G.size - 1) u hu hal (by omega) hrk
              rw [hF1, evalWithFuel_succ, evalWithFuel_succ,
                show st₃.rule id = st.rule id by simp [st₃, hidq, (hst₂_agree id hid_st).1]]
              cases hr : st.rule id with
              | atomic _ => rfl
              | concat u v =>
                dsimp only; rw [hr] at hch
                have h := (nodeWF_concat_iff hr).mp hwf_id
                rw [heval_lt u h.1 h.2.2.1 h.2.2.2.2.1 hch.1,
                    heval_lt v h.2.1 h.2.2.2.1 h.2.2.2.2.2.1 hch.2]
              | rep u r =>
                dsimp only; rw [hr] at hch
                have h := (nodeWF_rep_iff hr).mp hwf_id
                rw [heval_lt u h.1 h.2.1 h.2.2.1 hch]
              | trunc u b e =>
                dsimp only; rw [hr] at hch
                have h := (nodeWF_trunc_iff hr).mp hwf_id
                rw [heval_lt u h.1 h.2.1 h.2.2.1 hch]
          done_children_lt := fun id hid hnot => by
            by_cases hidq : id = q
            · subst hidq
              simp only [st₃, updateFn_self]
              exact ⟨hlhs_props.2.2.2.2.2, hrhs_props.2.2.2.2.2⟩
            · have hnot' : id ∉ ((q, s, p) :: tl).map Prod.fst := by
                simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hidq, hnot⟩
              have hbm' := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach id).mp hid
              have hid_st : id < st.nextId := lt_of_lt_of_le hbm'.1 (by omega)
              have hid_ne : id ≠ x.1 := by omega
              have hid_al : st.alive id = true := by
                rw [hci.alive_old id hbm'.1]; simp only [hid_ne, ↓reduceIte]; exact hbm'.2.1
              have hwf_id := hci.wf id hid_st hid_al hnot'
              have hch := hci.done_children_lt id hid hnot'
              have hru : st₃.rule id = st.rule id := by
                simp [st₃, hidq, (hst₂_agree id hid_st).1]
              rw [hru]
              cases hr : st.rule id with
              | atomic _ => trivial
              | concat u v =>
                dsimp only; rw [hr] at hch
                have h := (nodeWF_concat_iff hr).mp hwf_id
                rw [show st₃.rank u = st.rank u from (hst₂_agree u h.1).2.1,
                    show st₃.rank v = st.rank v from (hst₂_agree v h.2.1).2.1]
                exact hch
              | rep u r =>
                dsimp only; rw [hr] at hch
                have h := (nodeWF_rep_iff hr).mp hwf_id
                rw [show st₃.rank u = st.rank u from (hst₂_agree u h.1).2.1]
                exact hch
              | trunc u b e =>
                dsimp only; rw [hr] at hch
                have h := (nodeWF_trunc_iff hr).mp hwf_id
                rw [show st₃.rank u = st.rank u from (hst₂_agree u h.1).2.1]
                exact hch
          reach_closed := by simpa [st₃, hst₂_reach, hst₁_reach] using hci.reach_closed
          reach_x_false := by simpa [st₃, hst₂_reach, hst₁_reach] using hci.reach_x_false
          reach_mono := by simpa [st₃, hst₂_reach, hst₁_reach] using hci.reach_mono
          reach_iff_unproc := fun u hu => by
            rw [show st₃.reach u.1 = st.reach u.1 by simp [st₃, hst₂_reach, hst₁_reach],
              hreach_old_iff u.1 (lt_of_lt_of_le u.2 hinv.nextId_ge)]
            exact hci.reach_iff_unproc u hu
          reach_proc_ex := fun id hid hal hge hneS hneP => by
            by_cases hold : id < st.nextId
            · exact stateReach_mono hedge_mono
                (hci.reach_proc_ex id hold
                  (by simpa [st₃, (hst₂_agree id hold).2.2.2] using hal) hge hneS hneP)
            · rcases hnew_cases id (by omega) hid with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact hlhs_reach3
              · exact hrhs_reach3
          reach_S_or := by
            rcases hci.reach_S_or with hrS | ⟨t, ht, hts⟩
            · exact Or.inl (stateReach_mono hedge_mono hrS)
            · simp only [List.mem_cons] at ht
              rcases ht with rfl | htl
              · exact Or.inl (hlhs_props.2.2.1 hts ▸ hlhs_reach3)
              · exact Or.inr ⟨t, htl, hts⟩
          reach_P_or := by
            rcases hci.reach_P_or with hrP | ⟨t, ht, htp⟩
            · exact Or.inl (stateReach_mono hedge_mono hrP)
            · simp only [List.mem_cons] at ht
              rcases ht with rfl | htl
              · exact Or.inl (hrhs_props.2.2.1 htp ▸ hrhs_reach3)
              · exact Or.inr ⟨t, htl, htp⟩
          bucket_nodup := fun w hw hwr => by
            rw [show st₃.buckets w = st.buckets w by simp [st₃, hst₂_buckets, hst₁_buckets]]
            exact hci.bucket_nodup w hw (by simpa [st₃, hst₂_reach, hst₁_reach] using hwr)
          bucket_mem := fun w hw hwr id => by
            rw [show st₃.buckets w = st.buckets w by simp [st₃, hst₂_buckets, hst₁_buckets]]
            rw [hci.bucket_mem w hw (by simpa [st₃, hst₂_reach, hst₁_reach] using hwr) id]
            by_cases hidq : id = q
            · subst hidq
              simp only [st₃, updateFn_self, hrq_st]
              have hwx : w.1 ≠ x.1 := by omega
              simp [hwx.symm]
            · by_cases hold : id < st.nextId
              · have hag := hst₂_agree id hold
                simp [st₃, hidq, hag.1, hag.2.2.2, hold, show id < st₂.nextId by omega]
              · simp only [hold, false_and, false_iff, not_and]
                intro hlt _ _ ⟨b, e, hr⟩
                rcases hnew_cases id (by omega) hlt with ⟨hs, rfl⟩ | ⟨hp, rfl⟩
                · rw [(hlhs_props.2.2.2.1 hs).2.1] at hr; injection hr with heq
                  have := hinv.nextId_ge; have := w.2; omega
                · rw [(hrhs_props.2.2.2.1 hp).2.1] at hr; injection hr with heq
                  have := hinv.nextId_ge; have := w.2; omega
          new_gt_idP_trunc_SP := fun id h1 h2 => by
            by_cases hold : id < st.nextId
            · have hidq : id ≠ q := by omega
              simpa [st₃, hidq, (hst₂_agree id hold).1] using hci.new_gt_idP_trunc_SP id h1 hold
            · rcases hnew_cases id (by omega) h2 with ⟨hs, rfl⟩ | ⟨hp, rfl⟩
              · exact ⟨maxS - s, maxS, Or.inl (hlhs_props.2.2.2.1 hs).2.1⟩
              · exact ⟨0, p, Or.inr (hrhs_props.2.2.2.1 hp).2.1⟩
          nextId_eq := le_rfl }
    have hres := ih st₃ (fun t ht => hc3 t (List.mem_cons_of_mem _ ht)) hci3
      (fun t ht => hmax t (List.mem_cons_of_mem _ ht))
    rcases hres with ⟨hinv_end, hnext_end, hsteps_end, hbuck_end, hreach_end⟩
    have hstep_eq : processCase3Assign idS idP maxS maxP (4 * x.1 + 2) ((q, s, p) :: tl) st =
        processCase3Assign idS idP maxS maxP (4 * x.1 + 2) tl st₃ := rfl
    rw [hstep_eq]
    refine ⟨hinv_end, ?_, ?_, hbuck_end.trans (hst₂_buckets.trans hst₁_buckets),
      hreach_end.trans (hst₂_reach.trans hst₁_reach)⟩
    · simp only [case3NewNodes, st₃] at hnext_end ⊢; omega
    · simp only [List.length_cons, st₃] at hsteps_end ⊢; omega

theorem processCase3_to_convInv (G : CollageSystem α) (x y z : Fin G.size)
    (hy : y.1 < x.1) (hz : z.1 < x.1) (hntx : (G.rule x).isTrunc = false)
    (stOrig st : ConvState α G.size) (A : List (ℕ × ℕ × ℕ))
    (hinv : ConvInv G (x.1 + 1) stOrig) (hunreach : stOrig.reach x.1 = false)
    (hm : MidInv G x stOrig [] A st) (hc3 : Case3ListInv G y z stOrig A) :
    ConvInv G x.1 (processCase3 y z (stOrig.len y.1) (4 * x.1) A st) := by
  have hrem := remTrunc_succ_of_not_trunc G x.2 hntx
  cases A with
  | nil =>
    simp only [processCase3]
    have hsp := hm.size_pot
    have htp := hm.time_pot
    simp only [List.length_nil, add_zero, mul_zero] at hsp htp
    have hbase := midInv_to_convInv G x stOrig st hinv hunreach hm.toMidCore
      (by omega) (by omega)
    set st' : ConvState α G.size := { st with steps := st.steps + 1 }
    have hwf' : ∀ id < st'.nextId, st'.alive id = true → NodeWF st' id := by
      intro id hid hal
      have h0 := hbase.wf id hid hal
      cases hr : st.rule id with
      | atomic a =>
        exact (nodeWF_atomic_iff (a := a) (st := st') hr).mpr ((nodeWF_atomic_iff hr).mp h0)
      | concat a b =>
        exact (nodeWF_concat_iff (y := a) (z := b) (st := st') hr).mpr
          ((nodeWF_concat_iff hr).mp h0)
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
    exact
      { t_le := hbase.t_le
        nextId_ge := hbase.nextId_ge
        start_alive := hbase.start_alive
        orig_rank := hbase.orig_rank
        orig_len := hbase.orig_len
        orig_unproc := hbase.orig_unproc
        rank_lt := hbase.rank_lt
        proc_rank := hbase.proc_rank
        wf := hwf'
        eval_start := hbase.eval_start
        reach_closed := hbase.reach_closed
        reach_iff_unproc := fun u hu => by rw [hsr' u.1]; exact hbase.reach_iff_unproc u hu
        reach_proc := fun id hid hal hge => (hsr' id).mpr (hbase.reach_proc id hid hal hge)
        bucket_nodup := hbase.bucket_nodup
        bucket_mem := hbase.bucket_mem
        size_pot := hbase.size_pot
        time_pot := by dsimp only [st']; omega }
  | cons hd tl =>
    set A' := hd :: tl
    have hneA : A' ≠ [] := List.cons_ne_nil _ _
    obtain ⟨hscan, hle_max, hne_max⟩ := maxSP_spec A'
    obtain ⟨⟨tS, htS, htS_eq⟩, ⟨tP, htP, htP_eq⟩⟩ := hne_max hneA
    set maxS := (maxSP A').1
    set maxP := (maxSP A').2.1
    set scanSteps := (maxSP A').2.2
    have hmaxS_pos : 0 < maxS := by rw [← htS_eq]; exact (hc3 tS htS).1
    have hmaxS_le : maxS ≤ stOrig.len y.1 := by rw [← htS_eq]; exact (hc3 tS htS).2.1
    have hmaxP_pos : 0 < maxP := by rw [← htP_eq]; exact (hc3 tP htP).2.2.1
    have hmaxP_le : maxP ≤ stOrig.len z.1 := by rw [← htP_eq]; exact (hc3 tP htP).2.2.2.1
    set idS := st.nextId
    set idP := st.nextId + 1
    set st₁ : ConvState α G.size :=
      { st with
        nextId := st.nextId + 2
        rule := updateFn (updateFn st.rule idS
                  (.trunc y.1 (stOrig.len y.1 - maxS) (stOrig.len y.1)))
                  idP (.trunc z.1 0 maxP)
        rank := updateFn (updateFn st.rank idS (4 * x.1 + 1)) idP (4 * x.1 + 1)
        len := updateFn (updateFn st.len idS maxS) idP maxP
        alive := updateFn (updateFn st.alive idS true) idP true
        buckets := pushBucket (pushBucket st.buckets y idS) z idP
        steps := st.steps + scanSteps + 6 }
    have hst₁_agree : ∀ id < st.nextId,
        st₁.rule id = st.rule id ∧ st₁.rank id = st.rank id ∧
        st₁.len id = st.len id ∧ st₁.alive id = st.alive id := by
      intro id hid
      have h1 : id ≠ idS := by omega
      have h2 : id ≠ idP := by omega
      simp [st₁, h1, h2]
    have hneSP : idS ≠ idP := by omega
    have hnext_ge_m : G.size ≤ st.nextId := le_trans hinv.nextId_ge hm.nextId_ge
    have hy_lt : y.1 < st.nextId := lt_of_lt_of_le (lt_of_lt_of_le y.2 hinv.nextId_ge) hm.nextId_ge
    have hz_lt : z.1 < st.nextId := lt_of_lt_of_le (lt_of_lt_of_le z.2 hinv.nextId_ge) hm.nextId_ge
    have hy_al : st.alive y.1 = true := by
      rw [hm.alive_old y.1 (lt_of_lt_of_le y.2 hinv.nextId_ge)]
      have hne : y.1 ≠ x.1 := by omega
      simp only [hne, ↓reduceIte]; exact (hinv.orig_unproc y (by omega)).1
    have hz_al : st.alive z.1 = true := by
      rw [hm.alive_old z.1 (lt_of_lt_of_le z.2 hinv.nextId_ge)]
      have hne : z.1 ≠ x.1 := by omega
      simp only [hne, ↓reduceIte]; exact (hinv.orig_unproc z (by omega)).1
    have hy_rk : st.rank y.1 = 4 * y.1 := by
      rw [hm.rank_old y.1 (lt_of_lt_of_le y.2 hinv.nextId_ge)]; exact hinv.orig_rank y
    have hz_rk : st.rank z.1 = 4 * z.1 := by
      rw [hm.rank_old z.1 (lt_of_lt_of_le z.2 hinv.nextId_ge)]; exact hinv.orig_rank z
    have hy_len : st.len y.1 = stOrig.len y.1 := hm.len_old y.1 (lt_of_lt_of_le y.2 hinv.nextId_ge)
    have hz_len : st.len z.1 = stOrig.len z.1 := hm.len_old z.1 (lt_of_lt_of_le z.2 hinv.nextId_ge)
    have hedge_eq : ∀ u v, StateNonTruncEdge st₁ u v ↔ StateNonTruncEdge st u v := by
      intro u v
      rw [stateNonTruncEdge_iff, stateNonTruncEdge_iff]
      by_cases hu_old : u < st.nextId
      · have hagu := hst₁_agree u hu_old
        by_cases hv_old : v < st.nextId
        · have hagv := hst₁_agree v hv_old
          rw [hagu.1, hagu.2.2.2, hagv.2.2.2]
          simp [st₁, hu_old, hv_old, show u < st.nextId + 2 by omega,
            show v < st.nextId + 2 by omega]
        · simp only [hv_old, false_and, and_false, iff_false]
          rintro ⟨_, _, halu, _, hru⟩
          rw [hagu.1] at hru
          by_cases hmem : u ∈ A'.map Prod.fst
          · have hub : u ∈ stOrig.buckets x := hm.pending_sub u (by simpa using hmem)
            have hbm' := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach u).mp hub
            obtain ⟨b, e, hr⟩ := hbm'.2.2.2
            rw [hm.rule_keep u hbm'.1 (Or.inr (by simpa using hmem)), hr] at hru
            exact hru
          · have hwf_u := hm.wf u hu_old (by simpa [hagu.2.2.2] using halu) (by simpa using hmem)
            cases hr : st.rule u with
            | concat a b =>
              rw [hr] at hru
              have h := (nodeWF_concat_iff hr).mp hwf_u
              rcases hru with rfl | rfl <;> [exact hv_old h.1; exact hv_old h.2.1]
            | rep a r =>
              rw [hr] at hru
              have h := (nodeWF_rep_iff hr).mp hwf_u
              rcases hru with rfl; exact hv_old h.1
            | atomic _ => rw [hr] at hru; exact hru
            | trunc _ _ _ => rw [hr] at hru; exact hru
      · simp only [hu_old, false_and, iff_false]
        rintro ⟨hlt, _, _, _, hru⟩
        have : u = idS ∨ u = idP := by dsimp only [st₁] at hlt; omega
        rcases this with rfl | rfl
        · simp [st₁, hneSP] at hru
        · simp [st₁] at hru
    have hreach_eq : ∀ u, StateReach G.start.1 st₁ u ↔ StateReach G.start.1 st u := fun u =>
      ⟨stateReach_mono (fun a b h => (hedge_eq a b).mp h),
       stateReach_mono (fun a b h => (hedge_eq a b).mpr h)⟩
    have hci1 : Case3AssignInv G x y z stOrig idS idP maxS maxP A' st₁ := by
      refine
        { nextId_ge := le_rfl
          rest_nodup := by simpa using hm.pending_nodup
          rest_sub := fun t ht =>
            hm.pending_sub t.1 (List.mem_append_right [] (List.mem_map.mpr ⟨t, ht, rfl⟩))
          alive_old := fun id hid => by
            rw [(hst₁_agree id (lt_of_lt_of_le hid hm.nextId_ge)).2.2.2]
            exact hm.alive_old id hid
          alive_new := fun id h1 h2 => by
            by_cases hold : id < st.nextId
            · rw [(hst₁_agree id hold).2.2.2]; exact hm.alive_new id h1 hold
            · have : id = idS ∨ id = idP := by simp only [st₁] at h2; omega
              rcases this with rfl | rfl <;> simp [st₁, hneSP]
          rank_old := fun id hid => by
            rw [(hst₁_agree id (lt_of_lt_of_le hid hm.nextId_ge)).2.1]; exact hm.rank_old id hid
          rank_new := fun id h1 h2 => by
            by_cases hold : id < st.nextId
            · rw [(hst₁_agree id hold).2.1]; exact hm.rank_new id h1 hold
            · have : id = idS ∨ id = idP := by simp only [st₁] at h2; omega
              rcases this with rfl | rfl <;> simp [st₁, hneSP] <;> omega
          len_old := fun id hid => by
            rw [(hst₁_agree id (lt_of_lt_of_le hid hm.nextId_ge)).2.2.1]; exact hm.len_old id hid
          rule_keep := fun id hid hcond => by
            rw [(hst₁_agree id (lt_of_lt_of_le hid hm.nextId_ge)).1]
            exact hm.rule_keep id hid (by simpa using hcond)
          idS_spec := ⟨by simp [st₁, hneSP], by simp [st₁, hneSP], by simp [st₁, hneSP]⟩
          idP_spec := ⟨by simp [st₁], by simp [st₁], by simp [st₁]⟩
          wf := fun id hid hal hnot => by
            by_cases hold : id < st.nextId
            · have hag := hst₁_agree id hold
              have hwf0 := hm.wf id hold (by simpa [hag.2.2.2] using hal) (by simpa using hnot)
              cases hr : st.rule id with
              | atomic a =>
                exact (nodeWF_atomic_iff (hag.1.trans hr)).mpr
                  (by simpa [hag.2.2.1] using (nodeWF_atomic_iff hr).mp hwf0)
              | concat a b =>
                have h := (nodeWF_concat_iff hr).mp hwf0
                have ha := hst₁_agree a h.1
                have hb := hst₁_agree b h.2.1
                exact (nodeWF_concat_iff (hag.1.trans hr)).mpr
                  ⟨by simp only [st₁]; omega, by simp only [st₁]; omega,
                   by simpa [ha.2.2.2] using h.2.2.1, by simpa [hb.2.2.2] using h.2.2.2.1,
                   by simpa [ha.2.1, hag.2.1] using h.2.2.2.2.1,
                   by simpa [hb.2.1, hag.2.1] using h.2.2.2.2.2.1,
                   by simpa [hag.2.2.1, ha.2.2.1, hb.2.2.1] using h.2.2.2.2.2.2⟩
              | rep a r =>
                have h := (nodeWF_rep_iff hr).mp hwf0
                have ha := hst₁_agree a h.1
                exact (nodeWF_rep_iff (hag.1.trans hr)).mpr
                  ⟨by simp only [st₁]; omega, by simpa [ha.2.2.2] using h.2.1,
                   by simpa [ha.2.1, hag.2.1] using h.2.2.1, h.2.2.2.1,
                   by simpa [hag.2.2.1, ha.2.2.1] using h.2.2.2.2⟩
              | trunc a b e =>
                have h := (nodeWF_trunc_iff hr).mp hwf0
                have ha := hst₁_agree a h.1
                exact (nodeWF_trunc_iff (hag.1.trans hr)).mpr
                  ⟨by simp only [st₁]; omega, by simpa [ha.2.2.2] using h.2.1,
                   by simpa [ha.2.1, hag.2.1] using h.2.2.1, h.2.2.2.1,
                   by simpa [ha.2.2.1] using h.2.2.2.2.1,
                   by simpa [hag.2.2.1] using h.2.2.2.2.2⟩
            · have : id = idS ∨ id = idP := by simp only [st₁] at hid; omega
              rcases this with rfl | rfl
              · have haly : st₁.alive y.1 = true := by
                  rw [(hst₁_agree y.1 hy_lt).2.2.2]; exact hy_al
                have hrky : st₁.rank y.1 = 4 * y.1 := by
                  rw [(hst₁_agree y.1 hy_lt).2.1]; exact hy_rk
                have hleny : st₁.len y.1 = stOrig.len y.1 := by
                  rw [(hst₁_agree y.1 hy_lt).2.2.1]; exact hy_len
                refine (nodeWF_trunc_iff (st := st₁) (y := y.1)
                  (b := stOrig.len y.1 - maxS) (e := stOrig.len y.1)
                  (by simp [st₁, hneSP])).mpr
                  ⟨by dsimp only [st₁]; omega, haly,
                   by rw [hrky]; simp only [st₁, updateFn_of_ne _ hneSP, updateFn_self]; omega,
                   by omega, by rw [hleny],
                   by simp only [st₁, updateFn_of_ne _ hneSP, updateFn_self]; omega⟩
              · have halz : st₁.alive z.1 = true := by
                  rw [(hst₁_agree z.1 hz_lt).2.2.2]; exact hz_al
                have hrkz : st₁.rank z.1 = 4 * z.1 := by
                  rw [(hst₁_agree z.1 hz_lt).2.1]; exact hz_rk
                have hlenz : st₁.len z.1 = stOrig.len z.1 := by
                  rw [(hst₁_agree z.1 hz_lt).2.2.1]; exact hz_len
                refine (nodeWF_trunc_iff (st := st₁) (y := z.1) (b := 0) (e := maxP)
                  (by simp [st₁])).mpr
                  ⟨by dsimp only [st₁]; omega, halz,
                   by rw [hrkz]; simp only [st₁, updateFn_self]; omega,
                   hmaxP_pos, by rw [hlenz]; exact hmaxP_le,
                   by simp only [st₁, updateFn_self]; omega⟩
          eval_done := fun id hid hnot =>
            mid_eval_done_step hinv hunreach hm.toMidCore
              (fun u hu _ _ => (hst₁_agree u hu).1) hid (by simpa using hnot)
              (hst₁_agree id (lt_of_lt_of_le
                ((hinv.bucket_mem x (Nat.lt_succ_self _) hunreach id).mp hid).1 hm.nextId_ge)).1
          done_children_lt := fun id hid hnot => by
            have hbm' := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach id).mp hid
            have hid_st : id < st.nextId := lt_of_lt_of_le hbm'.1 hm.nextId_ge
            have hid_ne : id ≠ x.1 := by omega
            have hid_al : st.alive id = true := by
              rw [hm.alive_old id hbm'.1]; simp only [hid_ne, ↓reduceIte]; exact hbm'.2.1
            have hwf_id := hm.wf id hid_st hid_al (by simpa using hnot)
            have hch := hm.done_children_lt id hid (by simpa using hnot)
            rw [(hst₁_agree id hid_st).1]
            cases hr : st.rule id with
            | atomic _ => trivial
            | concat u v =>
              dsimp only; rw [hr] at hch
              have h := (nodeWF_concat_iff hr).mp hwf_id
              rw [(hst₁_agree u h.1).2.1, (hst₁_agree v h.2.1).2.1]; exact hch
            | rep u r =>
              dsimp only; rw [hr] at hch
              have h := (nodeWF_rep_iff hr).mp hwf_id
              rw [(hst₁_agree u h.1).2.1]; exact hch
            | trunc u b e =>
              dsimp only; rw [hr] at hch
              have h := (nodeWF_trunc_iff hr).mp hwf_id
              rw [(hst₁_agree u h.1).2.1]; exact hch
          reach_closed := hm.reach_closed
          reach_x_false := hm.reach_x_false
          reach_mono := hm.reach_mono
          reach_iff_unproc := fun u hu => by rw [hreach_eq u.1]; exact hm.reach_iff_unproc u hu
          reach_proc_ex := fun id hid hal hge hneS hneP => by
            have hold : id < st.nextId := by simp only [st₁] at hid; omega
            exact (hreach_eq id).mpr
              (hm.reach_proc id hold (by simpa [(hst₁_agree id hold).2.2.2] using hal) hge)
          reach_S_or := Or.inr ⟨tS, htS, htS_eq⟩
          reach_P_or := Or.inr ⟨tP, htP, htP_eq⟩
          bucket_nodup := fun w hw hwr => by
            have hnotS : idS ∉ st.buckets w := fun h => by
              have := (hm.bucket_mem w hw hwr idS).mp h; omega
            have hnotP : idP ∉ st.buckets w := fun h => by
              have := (hm.bucket_mem w hw hwr idP).mp h; omega
            by_cases hwz : w = z <;> by_cases hwy : w = y
            · subst hwz; subst hwy
              simp only [st₁, pushBucket_self, List.nodup_cons, List.mem_cons]
              exact ⟨not_or.mpr ⟨hneSP.symm, hnotP⟩, hnotS, hm.bucket_nodup w hw hwr⟩
            · subst hwz
              simp only [st₁, pushBucket_self, pushBucket_of_ne _ hwy, List.nodup_cons]
              exact ⟨hnotP, hm.bucket_nodup w hw hwr⟩
            · subst hwy
              simp only [st₁, pushBucket_of_ne _ hwz, pushBucket_self, List.nodup_cons]
              exact ⟨hnotS, hm.bucket_nodup w hw hwr⟩
            · simp only [st₁, pushBucket_of_ne _ hwz, pushBucket_of_ne _ hwy]
              exact hm.bucket_nodup w hw hwr
          bucket_mem := fun w hw hwr id => by
            by_cases hold : id < st.nextId
            · have hneS : id ≠ idS := by omega
              have hneP : id ≠ idP := by omega
              have hag := hst₁_agree id hold
              have hb_eq : id ∈ st₁.buckets w ↔ id ∈ st.buckets w := by
                by_cases hwz : w = z
                · subst hwz
                  by_cases hwy : w = y
                  · subst hwy; simp [st₁, hneS, hneP]
                  · simp [st₁, hwy, hneP]
                · by_cases hwy : w = y
                  · subst hwy; simp [st₁, hwz, hneS]
                  · simp [st₁, hwz, hwy]
              rw [hb_eq, hm.bucket_mem w hw hwr id, hag.1, hag.2.2.2]
              simp [st₁, hold, show id < st.nextId + 2 by omega]
            · by_cases hidS : id = idS
              · subst hidS
                have hneP : idS ≠ idP := hneSP
                have hnotS : idS ∉ st.buckets w := fun h => by
                  have := (hm.bucket_mem w hw hwr idS).mp h; omega
                have hge : x.1 ≤ idS := by have := x.2; omega
                have hrS1 : st₁.rule idS =
                    .trunc y.1 (stOrig.len y.1 - maxS) (stOrig.len y.1) := by
                  simp [st₁, hneP]
                have halS1 : st₁.alive idS = true := by simp [st₁, hneP]
                have hltS1 : idS < st₁.nextId := by dsimp only [st₁]; omega
                by_cases hwy : w = y
                · subst hwy
                  have hmemS : idS ∈ st₁.buckets w := by
                    by_cases hwz : w = z
                    · subst hwz; simp [st₁]
                    · simp [st₁, hwz]
                  simp only [hmemS, true_iff]
                  exact ⟨hltS1, halS1, hge, _, _, hrS1⟩
                · have hmemS : idS ∉ st₁.buckets w := by
                    by_cases hwz : w = z
                    · subst hwz; simp [st₁, hwy, hneP, hnotS]
                    · simp [st₁, hwz, hwy, hnotS]
                  have hwy' : y.1 ≠ w.1 := fun h => hwy (Fin.ext h.symm)
                  simp only [hmemS, false_iff, not_and, hrS1]
                  intro _ _ _ ⟨b, e, hr⟩; injection hr with heq; exact hwy' heq
              · by_cases hidP : id = idP
                · subst hidP
                  have hnotP : idP ∉ st.buckets w := fun h => by
                    have := (hm.bucket_mem w hw hwr idP).mp h; omega
                  have hge : x.1 ≤ idP := by have := x.2; omega
                  have hrP1 : st₁.rule idP = .trunc z.1 0 maxP := by simp [st₁]
                  have halP1 : st₁.alive idP = true := by simp [st₁]
                  have hltP1 : idP < st₁.nextId := by dsimp only [st₁]; omega
                  by_cases hwz : w = z
                  · subst hwz
                    have hmemP : idP ∈ st₁.buckets w := by simp [st₁]
                    simp only [hmemP, true_iff]
                    exact ⟨hltP1, halP1, hge, _, _, hrP1⟩
                  · have hmemP : idP ∉ st₁.buckets w := by
                      by_cases hwy : w = y
                      · subst hwy; simp [st₁, hwz, hneSP.symm, hnotP]
                      · simp [st₁, hwz, hwy, hnotP]
                    have hwz' : z.1 ≠ w.1 := fun h => hwz (Fin.ext h.symm)
                    simp only [hmemP, false_iff, not_and, hrP1]
                    intro _ _ _ ⟨b, e, hr⟩; injection hr with heq; exact hwz' heq
                · have hge2 : ¬ id < st₁.nextId := by dsimp only [st₁]; omega
                  have hnot : id ∉ st.buckets w := fun h => by
                    have := (hm.bucket_mem w hw hwr id).mp h; omega
                  have hmem_f : id ∉ st₁.buckets w := by
                    by_cases hwz : w = z
                    · subst hwz
                      by_cases hwy : w = y
                      · subst hwy; simp [st₁, hidS, hidP, hnot]
                      · simp [st₁, hwy, hidP, hnot]
                    · by_cases hwy : w = y
                      · subst hwy; simp [st₁, hwz, hidS, hnot]
                      · simp [st₁, hwz, hwy, hnot]
                  simp [hmem_f, hge2]
          new_gt_idP_trunc_SP := fun _ h1 h2 => by simp only [st₁] at h2; omega
          nextId_eq := le_rfl }
    have hassign := processCase3Assign_inv G x y z hy hz stOrig hinv hunreach
      idS idP maxS maxP hm.nextId_ge rfl hmaxS_pos hmaxS_le hmaxP_pos hmaxP_le
      A' st₁ hc3 hci1 hle_max
    rcases hassign with ⟨hci_end, hnext_end, hsteps_end, hbuck_end, hreach_end⟩
    set stEnd := processCase3Assign idS idP maxS maxP (4 * x.1 + 2) A' st₁
    have hnew_le := case3NewNodes_attained_both ⟨tS, htS, htS_eq⟩ ⟨tP, htP, htP_eq⟩
    have hrS : StateReach G.start.1 stEnd idS := by
      rcases hci_end.reach_S_or with h | ⟨_, h, _⟩
      · exact h
      · simp at h
    have hrP : StateReach G.start.1 stEnd idP := by
      rcases hci_end.reach_P_or with h | ⟨_, h, _⟩
      · exact h
      · simp at h
    have hact1 : activeCount x.1 st₁.buckets = activeCount x.1 st.buckets + 2 := by
      simp only [st₁, activeCount_push hz, activeCount_push hy]
    have hdp1 : distPot x.1 st₁.buckets = distPot x.1 st.buckets + (y.1 + 1) + (z.1 + 1) := by
      simp only [st₁, distPot_push hz, distPot_push hy]
    have hsp := hm.size_pot
    have htp := hm.time_pot
    simp only [List.length_nil, zero_add, mul_zero] at hsp htp
    have hsize_end : stEnd.nextId + 4 * activeCount x.1 stEnd.buckets +
        8 * remNonTrunc G x.1 + 4 * remTrunc G x.1 ≤ 9 * G.size - 4 * G.numTrunc := by
      rw [hbuck_end, hact1, hnext_end]
      change st.nextId + 2 + case3NewNodes maxS maxP A' + 4 * (activeCount x.1 st.buckets + 2) +
        8 * remNonTrunc G x.1 + 4 * remTrunc G x.1 ≤ 9 * G.size - 4 * G.numTrunc
      omega
    have htime_end : stEnd.steps + 20 * distPot x.1 stEnd.buckets +
        5 * unreachCount G.size stEnd.reach + 44 * x.1 * (G.size + 1) ≤
        44 * G.size * (G.size + 1) + 5 * G.size + 1 := by
      rw [hbuck_end, hdp1, hreach_end]
      have hst1s : st₁.steps = st.steps + A'.length + 6 := by simp [st₁, scanSteps, hscan]
      have hst1r : st₁.reach = st.reach := rfl
      rw [hst1r]
      omega
    have hmid_end : MidCore G x stOrig [] [] stEnd :=
      { nextId_ge := le_trans hm.nextId_ge (by have := hci_end.nextId_ge; omega)
        pending_nodup := List.nodup_nil
        pending_sub := fun _ h => by simp at h
        alive_old := hci_end.alive_old
        alive_new := hci_end.alive_new
        rank_old := hci_end.rank_old
        rank_new := hci_end.rank_new
        len_old := hci_end.len_old
        rule_keep := hci_end.rule_keep
        wf := hci_end.wf
        eval_done := hci_end.eval_done
        done_children_lt := hci_end.done_children_lt
        reach_closed := hci_end.reach_closed
        reach_x_false := hci_end.reach_x_false
        reach_mono := hci_end.reach_mono
        reach_iff_unproc := hci_end.reach_iff_unproc
        reach_proc := fun id hid hal hge => by
          by_cases h1 : id = idS
          · exact h1 ▸ hrS
          · by_cases h2 : id = idP
            · exact h2 ▸ hrP
            · exact hci_end.reach_proc_ex id hid hal hge h1 h2
        bucket_nodup := hci_end.bucket_nodup
        bucket_mem := hci_end.bucket_mem }
    exact midInv_to_convInv G x stOrig stEnd hinv hunreach hmid_end hsize_end htime_end

end Case3

end Papers.arxiv_2509_11602
