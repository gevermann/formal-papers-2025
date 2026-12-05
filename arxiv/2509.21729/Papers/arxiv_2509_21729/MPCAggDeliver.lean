module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, Mahdi
   Qaempanah, Mohammad Amin Raeisi, "New Parallel and Streaming Algorithms for Directed Densest
   Subgraph", arXiv:2509.21729, https://arxiv.org/abs/2509.21729. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2509_21729.MPCSegmented
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MPC Sparse/Dense Segmented Key-Aggregate Delivery

Implements `mpcKeyAggregateDeliver`, a `(2 H + 1)`-round sparse/dense segmented monoid
reduction and direct delivery protocol sending each uniquely sentineled key's exact
aggregate to its destination machine without `R_cap * W` blowup.

## Main definitions

* `Papers.arxiv_2509_21729.mpcKeyAggregateDeliver`: sparse/dense segmented delivery.

## Main results

* `Papers.arxiv_2509_21729.mpcKeyAggregateDeliver_spec`: strict `ValidOn` and exact
  per-key monoid aggregate delivery.
-/

public section

namespace Papers.arxiv_2509_21729

section KeyAggregateDeliver

/-- Codec for sparse/dense key-aggregate delivery messages (`Sum.inl agg` for cross-boundary or
heavy keys; `Sum.inr rawPayloads` for light internal keys). -/
def aggDeliverMsgCodec {M : Type*} {W : ℕ} (mon : MPCMonoid M W) :
    WordCodec (M ⊕ List (List ℕ)) where
  encode
    | .inl v => 0 :: mon.codec.encode v
    | .inr raws => 1 :: encWordLists raws
  decode
    | 0 :: rest => .inl (mon.codec.decode rest)
    | 1 :: rest => .inr (decWordLists rest)
    | _ => .inl mon.one
  left_inv x := by
    cases x with
    | inl v => simp [mon.codec.left_inv]
    | inr raws => simp [decWordLists_encWordLists]

/-- Local streaming fold emitting at most one sparse or dense message per completed sentinel key
`(2 * k + 1, _)`. -/
def aggDeliverFold {N W : ℕ} {M : Type*} (mon : MPCMonoid M W)
    (mkVal : List ℕ → M) (dst : ℕ → Fin N)
    (init : Option (ℕ × M)) (recs : List (ℕ × List ℕ)) :
    List (Fin N × (M ⊕ List (List ℕ))) :=
  let initSt : Option (ℕ × M × Bool × List (List ℕ)) :=
    init.map fun kv ↦ (kv.1, kv.2, true, [])
  (recs.foldl
    (fun (st : Option (ℕ × M × Bool × List (List ℕ)) × List (Fin N × (M ⊕ List (List ℕ)))) r ↦
      let k := r.1 / 2
      if r.1 % 2 = 0 then
        let v := mkVal r.2
        let cur' : Option (ℕ × M × Bool × List (List ℕ)) :=
          match st.1 with
          | some (k', v', fromExcl, raws) =>
            if k' = k then
              if fromExcl || decide (W ≤ raws.length) then
                some (k, mon.op v' v, true, [])
              else
                some (k, mon.op v' v, false, raws ++ [r.2])
            else
              some (k, v, false, [r.2])
          | none => some (k, v, false, [r.2])
        (cur', st.2)
      else
        match st.1 with
        | some (k', v', fromExcl, raws) =>
          if k' = k then
            let msg : M ⊕ List (List ℕ) :=
              if fromExcl || decide (W ≤ raws.length) then .inl v' else .inr raws
            (none, st.2 ++ [(dst k, msg)])
          else
            (none, st.2)
        | none => (none, st.2))
    (initSt, [])).2

/-- Decode a sparse or dense aggregate delivery message back into `M`. -/
def decodeAggMsg {M : Type*} {W : ℕ} (mon : MPCMonoid M W) (mkVal : List ℕ → M) :
    M ⊕ List (List ℕ) → M
  | .inl v => v
  | .inr raws => (raws.map mkVal).foldl mon.op mon.one

/-- `(2 H + 1)`-round sparse/dense segmented reduction and direct delivery to destination machines
`dst k` over globally sorted records `(2 * k, pay)` (data) and `(2 * k + 1, [])` (unique
trailing sentinel). -/
def mpcKeyAggregateDeliver {N S W : ℕ} {M : Type*} (mon : MPCMonoid M W)
    (H B : ℕ) (mkVal : List ℕ → M) (dst : ℕ → Fin N) :
    MPCProtocol N S (H + H + 1) (Fin N → List ℕ) :=
  let smon := segMonoid mon
  let prepP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let pair := carryRecsCodec.decode raw
      let agg := pair.2.foldl (fun acc r ↦
        if r.1 % 2 = 0 then segOp mon acc (.single (r.1 / 2) (mkVal r.2)) else acc) .empty
      encPair raw (smon.codec.encode agg)
  let treeP := mpcTreeAllReduce (N := N) (S := S) smon H B
  let cId : WordCodec (List ℕ) := ⟨id, id, fun _ ↦ rfl⟩
  let cMsg := aggDeliverMsgCodec mon
  let deliverP : MPCProtocol N S 1 (Fin N → List ℕ) :=
    typedRound cId cMsg
      (fun _ raw ↦
        let xs := decWordLists raw
        let pair := carryRecsCodec.decode (xs.getD 0 [])
        let excl := smon.codec.decode (xs.getD 2 [])
        (pair.1, aggDeliverFold mon mkVal dst excl.lastPair pair.2))
      (fun _ carry inbox ↦
        let ans := match inbox with
          | [] => mon.one
          | (_, msg) :: _ => decodeAggMsg mon mkVal msg
        encPair carry (mon.codec.encode ans))
  ((prepP.seq treeP).seq deliverP).castRounds (by omega)

private theorem aggDeliverFold_send_words_le {N W W_pay : ℕ} {M : Type*}
    (mon : MPCMonoid M W) (hW : 1 ≤ W) (mkVal : List ℕ → M) (dst : ℕ → Fin N)
    (init : Option (ℕ × M)) (recs : List (ℕ × List ℕ))
    (hpay : ∀ r ∈ recs, r.2.length ≤ W_pay) :
    let cMsg := aggDeliverMsgCodec mon
    let msgs := aggDeliverFold mon mkVal dst init recs
    (msgs.map fun m ↦ (cMsg.encode m.2).length + 1).sum ≤
      W + 2 + recs.length * (W_pay + 3) ∧
    ∀ m ∈ msgs, (cMsg.encode m.2).length + 1 ≤ max (W + 2) (W * (W_pay + 1) + 2) := by
  intro cMsg msgs
  let stepFn := fun
      (st : Option (ℕ × M × Bool × List (List ℕ)) × List (Fin N × (M ⊕ List (List ℕ))))
      (r : ℕ × List ℕ) ↦
    let k := r.1 / 2
    if r.1 % 2 = 0 then
      let v := mkVal r.2
      let cur' : Option (ℕ × M × Bool × List (List ℕ)) :=
        match st.1 with
        | some (k', v', fromExcl, raws) =>
          if k' = k then
            if fromExcl || decide (W ≤ raws.length) then some (k, mon.op v' v, true, [])
            else some (k, mon.op v' v, false, raws ++ [r.2])
          else some (k, v, false, [r.2])
        | none => some (k, v, false, [r.2])
      (cur', st.2)
    else
      match st.1 with
      | some (k', v', fromExcl, raws) =>
        if k' = k then
          let msg : M ⊕ List (List ℕ) :=
            if fromExcl || decide (W ≤ raws.length) then .inl v' else .inr raws
          (none, st.2 ++ [(dst k, msg)])
        else (none, st.2)
      | none => (none, st.2)
  let credit : Option (ℕ × M × Bool × List (List ℕ)) → ℕ
    | none => 0
    | some (_, _, true, _) => W + 2
    | some (_, _, false, raws) => raws.length * (W_pay + 3)
  let okCur : Option (ℕ × M × Bool × List (List ℕ)) → Prop
    | none => True
    | some (_, _, true, _) => True
    | some (_, _, false, raws) => raws.length ≤ W ∧ ∀ l ∈ raws, l.length ≤ W_pay
  have hraws_len : ∀ raws : List (List ℕ), (∀ l ∈ raws, l.length ≤ W_pay) →
      (encWordLists raws).length ≤ raws.length * (W_pay + 1) := by
    intro raws hr
    rw [encWordLists_length]
    induction raws with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hr a (List.mem_cons_self ..)
      have h2 := ih fun x hx ↦ hr x (List.mem_cons_of_mem a hx)
      omega
  have hgen : ∀ (l : List (ℕ × List ℕ))
      (cur : Option (ℕ × M × Bool × List (List ℕ))) (acc : List (Fin N × (M ⊕ List (List ℕ)))),
      (∀ r ∈ l, r.2.length ≤ W_pay) → okCur cur →
      (∀ m ∈ acc, (cMsg.encode m.2).length + 1 ≤ max (W + 2) (W * (W_pay + 1) + 2)) →
      let res := l.foldl stepFn (cur, acc)
      (res.2.map fun m ↦ (cMsg.encode m.2).length + 1).sum + credit res.1 ≤
        (acc.map fun m ↦ (cMsg.encode m.2).length + 1).sum + credit cur +
          l.length * (W_pay + 3) ∧
      ∀ m ∈ res.2, (cMsg.encode m.2).length + 1 ≤ max (W + 2) (W * (W_pay + 1) + 2) := by
    intro l
    induction l with
    | nil =>
      intro cur acc _ _ hacc
      exact ⟨by simp, hacc⟩
    | cons r rs ih =>
      intro cur acc hl hcur hacc
      have hrp := hl r (List.mem_cons_self ..)
      have hrs := fun x hx ↦ hl x (List.mem_cons_of_mem r hx)
      dsimp only [List.foldl_cons]
      have hstep_ok : okCur (stepFn (cur, acc) r).1 := by
        dsimp only [stepFn]
        split_ifs
        · cases cur with
          | none => exact ⟨hW, fun x hx ↦ by simpa using (List.mem_singleton.mp hx) ▸ hrp⟩
          | some x =>
            rcases x with ⟨k', v', fe, raws⟩
            dsimp only
            split_ifs with hk hbig
            · trivial
            · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbig
              have hfe : fe = false := Bool.eq_false_iff.mpr hbig.1
              subst hfe
              refine ⟨by simp; omega, fun x hx ↦ ?_⟩
              rcases List.mem_append.mp hx with h1 | h2
              · exact hcur.2 x h1
              · simpa using (List.mem_singleton.mp h2) ▸ hrp
            · exact ⟨hW, fun x hx ↦ by simpa using (List.mem_singleton.mp hx) ▸ hrp⟩
        · cases cur with
          | none => trivial
          | some x => rcases x with ⟨k', v', fe, raws⟩; dsimp only; split_ifs <;> trivial
      have hstep_msg : ∀ m ∈ (stepFn (cur, acc) r).2,
          (cMsg.encode m.2).length + 1 ≤ max (W + 2) (W * (W_pay + 1) + 2) := by
        dsimp only [stepFn]
        split_ifs
        · exact hacc
        · cases cur with
          | none => exact hacc
          | some x =>
            rcases x with ⟨k', v', fe, raws⟩
            dsimp only
            by_cases hk : k' = r.1 / 2
            · rw [ite_eq_left hk]
              intro m hm
              rcases List.mem_append.mp hm with h1 | h2
              · exact hacc m h1
              · rw [List.mem_singleton.mp h2]
                dsimp only
                by_cases hbig : fe || decide (W ≤ raws.length)
                · rw [ite_eq_left hbig]
                  simp only [cMsg, aggDeliverMsgCodec, List.length_cons]
                  have := mon.width_le v'; omega
                · rw [ite_eq_right hbig]
                  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbig
                  have hfe : fe = false := Bool.eq_false_iff.mpr hbig.1
                  subst hfe
                  simp only [cMsg, aggDeliverMsgCodec, List.length_cons]
                  have hrl := hraws_len raws hcur.2
                  have hmul : raws.length * (W_pay + 1) ≤ W * (W_pay + 1) :=
                    Nat.mul_le_mul_right _ hcur.1
                  omega
            · rw [ite_eq_right hk]; exact hacc
      have hstep_pot :
          ((stepFn (cur, acc) r).2.map fun m ↦ (cMsg.encode m.2).length + 1).sum +
            credit (stepFn (cur, acc) r).1 ≤
          (acc.map fun m ↦ (cMsg.encode m.2).length + 1).sum + credit cur + (W_pay + 3) := by
        dsimp only [stepFn]
        split_ifs
        · cases cur with
          | none => simp [credit]
          | some x =>
            rcases x with ⟨k', v', fe, raws⟩
            dsimp only
            split_ifs with hk hbig
            · cases fe with
              | true => simp [credit]
              | false =>
                simp only [Bool.false_or, decide_eq_true_eq] at hbig
                simp only [credit]
                have h1 : W * 3 ≤ raws.length * (W_pay + 3) :=
                  Nat.mul_le_mul hbig (by omega)
                omega
            · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbig
              have hfe : fe = false := Bool.eq_false_iff.mpr hbig.1
              subst hfe
              simp only [credit, List.length_append, List.length_singleton, Nat.add_mul, one_mul]
              omega
            · simp only [credit, List.length_singleton, one_mul]; omega
        · cases cur with
          | none => simp [credit]
          | some x =>
            rcases x with ⟨k', v', fe, raws⟩
            dsimp only
            by_cases hk : k' = r.1 / 2
            · rw [ite_eq_left hk]
              dsimp only
              rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
              simp only [credit, add_zero]
              by_cases hbig : fe || decide (W ≤ raws.length)
              · rw [ite_eq_left hbig]
                simp only [cMsg, aggDeliverMsgCodec, List.length_cons]
                have hmv := mon.width_le v'
                cases fe with
                | true => dsimp only; omega
                | false =>
                  dsimp only
                  simp only [Bool.false_or, decide_eq_true_eq] at hbig
                  have h1 : W * 3 ≤ raws.length * (W_pay + 3) :=
                    Nat.mul_le_mul hbig (by omega)
                  omega
              · rw [ite_eq_right hbig]
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbig
                have hfe : fe = false := Bool.eq_false_iff.mpr hbig.1
                subst hfe
                simp only [cMsg, aggDeliverMsgCodec, List.length_cons]
                have hrl := hraws_len raws hcur.2
                have hmul : raws.length * (W_pay + 1) ≤ raws.length * (W_pay + 3) :=
                  Nat.mul_le_mul_left _ (by omega)
                omega
            · rw [ite_eq_right hk]; simp only [credit]; omega
      obtain ⟨hih1, hih2⟩ := ih (stepFn (cur, acc) r).1 (stepFn (cur, acc) r).2 hrs hstep_ok
        hstep_msg
      refine ⟨?_, hih2⟩
      change (((r :: rs).foldl stepFn (cur, acc)).2.map fun m ↦ (cMsg.encode m.2).length + 1).sum +
        credit ((r :: rs).foldl stepFn (cur, acc)).1 ≤ _
      rw [List.foldl_cons,
        show stepFn (cur, acc) r = ((stepFn (cur, acc) r).1, (stepFn (cur, acc) r).2) from rfl]
      simp only [List.length_cons, Nat.succ_mul]
      omega
  have hinit_ok : okCur (init.map fun kv ↦ (kv.1, kv.2, true, [])) := by
    cases init <;> trivial
  have hinit_cr : credit (init.map fun kv ↦ (kv.1, kv.2, true, [])) ≤ W + 2 := by
    cases init <;> simp [credit]
  obtain ⟨h1, h2⟩ := hgen recs (init.map fun kv ↦ (kv.1, kv.2, true, [])) [] hpay hinit_ok
    (by simp)
  simp only [List.map_nil, List.sum_nil, zero_add] at h1
  refine ⟨?_, h2⟩
  change ((recs.foldl stepFn (init.map fun kv ↦ (kv.1, kv.2, true, []), [])).2.map
    fun m ↦ (cMsg.encode m.2).length + 1).sum ≤ _
  omega

private theorem aggDeliverFold_exact_spec {N W : ℕ} {M : Type*}
    (mon : MPCMonoid M W) (mkVal : List ℕ → M) (dst : ℕ → Fin N)
    (init : Option (ℕ × M)) (recs : List (ℕ × List ℕ)) :
    let stepOpt (cur : Option (ℕ × M)) (r : ℕ × List ℕ) : Option (ℕ × M) :=
      if r.1 % 2 = 0 then
        let k := r.1 / 2
        let v := mkVal r.2
        match cur with
        | some (k', v') => if k' = k then some (k, mon.op v' v) else some (k, v)
        | none => some (k, v)
      else none
    (∀ m ∈ aggDeliverFold mon mkVal dst init recs,
      ∃ (j : ℕ) (hj : j < recs.length), (recs[j]'hj).1 % 2 = 1 ∧
        let k := (recs[j]'hj).1 / 2
        m.1 = dst k ∧
        ∃ v₀ : M, (recs.take j).foldl stepOpt init = some (k, v₀) ∧
          decodeAggMsg mon mkVal m.2 = v₀) ∧
    (∀ (j : ℕ) (hj : j < recs.length) (_hodd : (recs[j]'hj).1 % 2 = 1) (v₀ : M),
      (recs.take j).foldl stepOpt init = some ((recs[j]'hj).1 / 2, v₀) →
      ∃ msg, (dst ((recs[j]'hj).1 / 2), msg) ∈ aggDeliverFold mon mkVal dst init recs ∧
        decodeAggMsg mon mkVal msg = v₀) ∧
    ∀ j₁ j₂ (hj₁ : j₁ < recs.length) (hj₂ : j₂ < recs.length),
      (recs[j₁]'hj₁).1 % 2 = 1 → (recs[j₂]'hj₂).1 % 2 = 1 →
      (∀ a b (ha : a < recs.length) (hb : b < recs.length),
        (recs[a]'ha).1 % 2 = 1 → (recs[b]'hb).1 % 2 = 1 →
        dst ((recs[a]'ha).1 / 2) = dst ((recs[b]'hb).1 / 2) → a = b) →
      ((aggDeliverFold mon mkVal dst init recs).filter
        fun m ↦ m.1 == dst ((recs[j₁]'hj₁).1 / 2)).length ≤ 1 := by
  intro stepOpt
  let stepFn := fun
      (st : Option (ℕ × M × Bool × List (List ℕ)) × List (Fin N × (M ⊕ List (List ℕ))))
      (r : ℕ × List ℕ) ↦
    let k := r.1 / 2
    if r.1 % 2 = 0 then
      let v := mkVal r.2
      let cur' : Option (ℕ × M × Bool × List (List ℕ)) :=
        match st.1 with
        | some (k', v', fromExcl, raws) =>
          if k' = k then
            if fromExcl || decide (W ≤ raws.length) then some (k, mon.op v' v, true, [])
            else some (k, mon.op v' v, false, raws ++ [r.2])
          else some (k, v, false, [r.2])
        | none => some (k, v, false, [r.2])
      (cur', st.2)
    else
      match st.1 with
      | some (k', v', fromExcl, raws) =>
        if k' = k then
          let msg : M ⊕ List (List ℕ) :=
            if fromExcl || decide (W ≤ raws.length) then .inl v' else .inr raws
          (none, st.2 ++ [(dst k, msg)])
        else (none, st.2)
      | none => (none, st.2)
  let proj : Option (ℕ × M × Bool × List (List ℕ)) → Option (ℕ × M)
    | none => none
    | some (k, v, _, _) => some (k, v)
  let wfCur : Option (ℕ × M × Bool × List (List ℕ)) → Prop
    | none => True
    | some (_, _, true, _) => True
    | some (_, v, false, raws) => v = (raws.map mkVal).foldl mon.op mon.one
  have hstep_proj : ∀ cur acc r,
      proj (stepFn (cur, acc) r).1 = stepOpt (proj cur) r := by
    intro cur acc r
    dsimp only [stepFn, stepOpt]
    split_ifs with hev
    · cases cur with
      | none => rfl
      | some x =>
        rcases x with ⟨k', v', fe, raws⟩
        dsimp only [proj]
        split_ifs <;> rfl
    · cases cur with
      | none => rfl
      | some x => rcases x with ⟨k', v', fe, raws⟩; dsimp only; split_ifs <;> rfl
  have hstep_wf : ∀ cur acc r, wfCur cur → wfCur (stepFn (cur, acc) r).1 := by
    intro cur acc r hwf
    dsimp only [stepFn]
    split_ifs
    · cases cur with
      | none => simp [wfCur, mon.one_op]
      | some x =>
        rcases x with ⟨k', v', fe, raws⟩
        dsimp only
        split_ifs with hk hbig
        · trivial
        · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbig
          have hfe : fe = false := Bool.eq_false_iff.mpr hbig.1
          subst hfe
          dsimp only [wfCur] at hwf ⊢
          rw [List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons,
            List.foldl_nil, hwf]
        · simp [wfCur, mon.one_op]
    · cases cur with
      | none => trivial
      | some x => rcases x with ⟨k', v', fe, raws⟩; dsimp only; split_ifs <;> trivial
  -- Track emitted messages tagged with their exact index in `l`
  have hgen : ∀ (l : List (ℕ × List ℕ)) (cur : Option (ℕ × M × Bool × List (List ℕ))),
      wfCur cur →
      let out := (l.foldl stepFn (cur, [])).2
      ∃ (idxs : List ℕ) (hlen : idxs.length = out.length),
        idxs.Pairwise (· < ·) ∧
        ∀ i (hi : i < out.length),
          ∃ hj : idxs[i]'(hlen ▸ hi) < l.length,
            (l[idxs[i]'(hlen ▸ hi)]'hj).1 % 2 = 1 ∧
            (out[i]'hi).1 = dst ((l[idxs[i]'(hlen ▸ hi)]'hj).1 / 2) ∧
            ∃ v₀ : M, (l.take (idxs[i]'(hlen ▸ hi))).foldl stepOpt (proj cur) =
                some ((l[idxs[i]'(hlen ▸ hi)]'hj).1 / 2, v₀) ∧
              decodeAggMsg mon mkVal (out[i]'hi).2 = v₀ ∧
      True := by
    -- Prove by appending to `acc`
    have hacc_shift : ∀ (l : List (ℕ × List ℕ)) (cur : Option (ℕ × M × Bool × List (List ℕ)))
        (acc : List (Fin N × (M ⊕ List (List ℕ)))),
        (l.foldl stepFn (cur, acc)).2 = acc ++ (l.foldl stepFn (cur, [])).2 := by
      intro l
      induction l with
      | nil => intro cur acc; simp
      | cons r rs ih =>
        intro cur acc
        simp only [List.foldl_cons]
        have heq1 : (stepFn (cur, acc) r).1 = (stepFn (cur, []) r).1 := by
          dsimp only [stepFn]; split_ifs
          · rfl
          · cases cur with
            | none => rfl
            | some x => rcases x with ⟨k', v', fe, raws⟩; dsimp only; split_ifs <;> rfl
        have heq2 : (stepFn (cur, acc) r).2 = acc ++ (stepFn (cur, []) r).2 := by
          dsimp only [stepFn]; split_ifs
          · simp
          · cases cur with
            | none => simp
            | some x => rcases x with ⟨k', v', fe, raws⟩; dsimp only; split_ifs <;> simp
        rw [show stepFn (cur, acc) r =
              ((stepFn (cur, []) r).1, acc ++ (stepFn (cur, []) r).2) from Prod.ext heq1 heq2,
            show stepFn (cur, []) r =
              ((stepFn (cur, []) r).1, (stepFn (cur, []) r).2) from rfl,
            ih (stepFn (cur, []) r).1 (acc ++ (stepFn (cur, []) r).2),
            ih (stepFn (cur, []) r).1 (stepFn (cur, []) r).2, List.append_assoc]
    intro l
    induction l with
    | nil =>
      intro cur _
      exact ⟨[], rfl, List.Pairwise.nil, fun i hi ↦ by simp at hi⟩
    | cons r rs ih =>
      intro cur hwf
      have hst_wf := hstep_wf cur [] r hwf
      obtain ⟨idxs', hlen', hpw', hprop'⟩ := ih (stepFn (cur, []) r).1 hst_wf
      have hout_eq : ((r :: rs).foldl stepFn (cur, [])).2 =
          (stepFn (cur, []) r).2 ++ (rs.foldl stepFn ((stepFn (cur, []) r).1, [])).2 := by
        simp only [List.foldl_cons]
        exact hacc_shift rs (stepFn (cur, []) r).1 (stepFn (cur, []) r).2
      have hstep_cases : (stepFn (cur, []) r).2 = [] ∨
          (r.1 % 2 = 1 ∧ ∃ v₀ msg, proj cur = some (r.1 / 2, v₀) ∧
            (stepFn (cur, []) r).2 = [(dst (r.1 / 2), msg)] ∧
            decodeAggMsg mon mkVal msg = v₀) := by
        dsimp only [stepFn]
        split_ifs with hev
        · exact Or.inl rfl
        · cases cur with
          | none => exact Or.inl rfl
          | some x =>
            rcases x with ⟨k', v', fe, raws⟩
            dsimp only
            by_cases hk : k' = r.1 / 2
            · rw [ite_eq_left hk]
              refine Or.inr ⟨by omega, v', _, ?_, rfl, ?_⟩
              · simp [proj, hk]
              · by_cases hbig : fe || decide (W ≤ raws.length)
                · rw [ite_eq_left hbig]; rfl
                · rw [ite_eq_right hbig]
                  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbig
                  have hfe : fe = false := Bool.eq_false_iff.mpr hbig.1
                  subst hfe
                  exact hwf.symm
            · rw [ite_eq_right hk]; exact Or.inl rfl
      rcases hstep_cases with hnil | ⟨hodd, v₀, msg, hproj, hsingle, hdec⟩
      · have hlen_new :
            (idxs'.map (· + 1)).length = ((r :: rs).foldl stepFn (cur, [])).2.length := by
          rw [hout_eq, hnil, List.nil_append, List.length_map, hlen']
        refine ⟨idxs'.map (· + 1), hlen_new, ?_, ?_⟩
        · rw [List.pairwise_map]
          exact hpw'.imp fun h ↦ by omega
        · intro i hi
          have hi' : i < (rs.foldl stepFn ((stepFn (cur, []) r).1, [])).2.length := by
            rw [hout_eq, hnil, List.nil_append] at hi; exact hi
          obtain ⟨hj', hodd', hdst', v₁, hfold', hdec', _⟩ := hprop' i hi'
          have hget_out : (((r :: rs).foldl stepFn (cur, [])).2)[i]'hi =
              ((rs.foldl stepFn ((stepFn (cur, []) r).1, [])).2)[i]'hi' :=
            List.getElem_of_eq (by rw [hout_eq, hnil]; rfl) hi
          refine ⟨by simp; omega, ?_, ?_, v₁, ?_, ?_, trivial⟩
          · simpa using hodd'
          · rw [hget_out]; simpa using hdst'
          · simpa [List.take_succ_cons, List.foldl_cons, ← hstep_proj cur [] r] using hfold'
          · rw [hget_out]; exact hdec'
      · have hlen_new : (0 :: idxs'.map (· + 1)).length =
            ((r :: rs).foldl stepFn (cur, [])).2.length := by
          rw [hout_eq, hsingle, List.singleton_append, List.length_cons, List.length_cons,
            List.length_map, hlen']
        refine ⟨0 :: idxs'.map (· + 1), hlen_new, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun x hx ↦ ?_, (List.pairwise_map.mpr (hpw'.imp fun h ↦ by omega))⟩
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; omega
        · intro i hi
          have heq' : ((r :: rs).foldl stepFn (cur, [])).2 =
              (dst (r.1 / 2), msg) :: (rs.foldl stepFn ((stepFn (cur, []) r).1, [])).2 := by
            rw [hout_eq, hsingle, List.singleton_append]
          cases i with
          | zero =>
            have hget0 : (((r :: rs).foldl stepFn (cur, [])).2)[0]'hi = (dst (r.1 / 2), msg) :=
              List.getElem_of_eq heq' hi
            refine ⟨by simp, by simpa using hodd, by rw [hget0]; rfl, v₀, ?_, ?_, trivial⟩
            · simpa using hproj
            · rw [hget0]; exact hdec
          | succ i =>
            have hi' : i < (rs.foldl stepFn ((stepFn (cur, []) r).1, [])).2.length := by
              rw [heq', List.length_cons] at hi; exact Nat.lt_of_succ_lt_succ hi
            have hget_s : (((r :: rs).foldl stepFn (cur, [])).2)[i + 1]'hi =
                ((rs.foldl stepFn ((stepFn (cur, []) r).1, [])).2)[i]'hi' :=
              List.getElem_of_eq heq' hi
            obtain ⟨hj', hodd', hdst', v₁, hfold', hdec', _⟩ := hprop' i hi'
            refine ⟨by simp; omega, ?_, ?_, v₁, ?_, ?_, trivial⟩
            · simpa using hodd'
            · rw [hget_s]; simpa using hdst'
            · simpa [List.take_succ_cons, List.foldl_cons, ← hstep_proj cur [] r] using hfold'
            · rw [hget_s]; exact hdec'
  have hcomplete : ∀ (l : List (ℕ × List ℕ)) (cur : Option (ℕ × M × Bool × List (List ℕ)))
      (acc : List (Fin N × (M ⊕ List (List ℕ)))),
      wfCur cur →
      ∀ (j : ℕ) (hj : j < l.length) (_hodd : (l[j]'hj).1 % 2 = 1) (v₀ : M),
        (l.take j).foldl stepOpt (proj cur) = some ((l[j]'hj).1 / 2, v₀) →
        ∃ msg, (dst ((l[j]'hj).1 / 2), msg) ∈ (l.foldl stepFn (cur, acc)).2 ∧
          decodeAggMsg mon mkVal msg = v₀ := by
    have hmono : ∀ (l : List (ℕ × List ℕ)) (cur : Option (ℕ × M × Bool × List (List ℕ)))
        (acc : List (Fin N × (M ⊕ List (List ℕ)))) x,
        x ∈ acc → x ∈ (l.foldl stepFn (cur, acc)).2 := by
      intro l
      induction l with
      | nil => intro _ _ _ hx; exact hx
      | cons r rs ih =>
        intro cur acc x hx
        simp only [List.foldl_cons]
        apply ih
        change x ∈ (stepFn (cur, acc) r).2
        dsimp only [stepFn]
        split_ifs
        · exact hx
        · cases cur with
          | none => exact hx
          | some y =>
            rcases y with ⟨k', v', fe, raws⟩; dsimp only
            by_cases hk : k' = r.1 / 2
            · rw [ite_eq_left hk]; exact List.mem_append_left _ hx
            · rw [ite_eq_right hk]; exact hx
    intro l
    induction l with
    | nil => intro _ _ _ _ hj; simp at hj
    | cons r rs ih =>
      intro cur acc hwf j hj hodd v₀ hfold
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hodd hfold ⊢
        simp only [List.take_zero, List.foldl_nil] at hfold
        cases cur with
        | none => simp [proj] at hfold
        | some x =>
          rcases x with ⟨k', v', fe, raws⟩
          simp only [proj, Option.some.injEq, Prod.mk.injEq] at hfold
          rcases hfold with ⟨hk', hv'⟩
          subst hv'
          let msg : M ⊕ List (List ℕ) :=
            if fe || decide (W ≤ raws.length) then .inl v' else .inr raws
          refine ⟨msg, ?_, ?_⟩
          · simp only [List.foldl_cons]
            apply hmono rs
            change (dst (r.1 / 2), msg) ∈ (stepFn (some (k', v', fe, raws), acc) r).2
            dsimp only [stepFn]
            rw [ite_eq_right (by omega : r.1 % 2 ≠ 0)]
            simp [hk', msg]
          · dsimp only [msg]
            split_ifs with hbig
            · rfl
            · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbig
              have hfe : fe = false := Bool.eq_false_iff.mpr hbig.1
              subst hfe
              exact hwf.symm
      | succ j =>
        have hj' : j < rs.length := Nat.lt_of_succ_lt_succ hj
        simp only [List.getElem_cons_succ] at hodd hfold ⊢
        simp only [List.take_succ_cons, List.foldl_cons, ← hstep_proj cur acc r] at hfold
        exact ih _ _ (hstep_wf cur acc r hwf) j hj' hodd v₀ hfold
  have hinit_wf : wfCur (init.map fun kv ↦ (kv.1, kv.2, true, [])) := by
    cases init <;> trivial
  have hinit_proj : proj (init.map fun kv ↦ (kv.1, kv.2, true, [])) = init := by
    cases init <;> rfl
  obtain ⟨idxs, hlen_idx, hpw_idx, hprop_idx⟩ := hgen recs _ hinit_wf
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    obtain ⟨hj, hodd, hdst, v₀, hfold, hdec, _⟩ := hprop_idx i hi
    rw [hinit_proj] at hfold
    exact ⟨idxs[i]'(hlen_idx ▸ hi), hj, hodd, hdst, v₀, hfold, hdec⟩
  · intro j hj hodd v₀ hfold
    rw [← hinit_proj] at hfold
    exact hcomplete recs _ [] hinit_wf j hj hodd v₀ hfold
  · intro j₁ _ hj₁ _ _ _ hinj
    set out := aggDeliverFold mon mkVal dst init recs
    set target := dst ((recs[j₁]'hj₁).1 / 2)
    by_contra hgt
    have hge2 : 2 ≤ (out.filter fun m ↦ m.1 == target).length := by omega
    have hnodup_idx : ∀ a b (ha : a < out.length) (hb : b < out.length),
        (out[a]'ha).1 = target → (out[b]'hb).1 = target → a = b := by
      intro a b ha hb ha_eq hb_eq
      obtain ⟨hja, hodda, hdsta, _⟩ := hprop_idx a ha
      obtain ⟨hjb, hoddb, hdstb, _⟩ := hprop_idx b hb
      have heq_idx : idxs[a]'(hlen_idx ▸ ha) = idxs[b]'(hlen_idx ▸ hb) :=
        hinj _ _ hja hjb hodda hoddb (hdsta.symm.trans (ha_eq.trans (hb_eq.symm.trans hdstb)))
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · have := List.pairwise_iff_getElem.mp hpw_idx a b (hlen_idx ▸ ha) (hlen_idx ▸ hb) hlt; omega
      · have := List.pairwise_iff_getElem.mp hpw_idx b a (hlen_idx ▸ hb) (hlen_idx ▸ ha) hgt'; omega
    -- If at most one index of `out` matches `target`, then filter length ≤ 1
    have hfilt_le : ∀ (l : List (Fin N × (M ⊕ List (List ℕ)))),
        (∀ a b (ha : a < l.length) (hb : b < l.length),
          (l[a]'ha).1 = target → (l[b]'hb).1 = target → a = b) →
        (l.filter fun m ↦ m.1 == target).length ≤ 1 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro huniq
        rw [List.filter_cons]
        by_cases hx : (x.1 == target) = true
        · rw [ite_eq_left hx]
          have hxs_nil : xs.filter (fun m ↦ m.1 == target) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy hbeq
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
            have h0 := huniq 0 (i + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi)
              (beq_iff_eq.mp hx) (by simpa using beq_iff_eq.mp hbeq)
            omega
          simp [hxs_nil]
        · rw [ite_eq_right hx]
          apply ih
          intro a b ha hb ha' hb'
          have := huniq (a + 1) (b + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb)
            (by simpa using ha') (by simpa using hb')
          omega
    have := hfilt_le out hnodup_idx
    omega

/-- Full specification of `mpcKeyAggregateDeliver`: strict `ValidOn` (with zero `R_cap * W`
blowup!) and exact per-key monoid aggregate delivery to `dst k` for every uniquely sentineled
key `k` in a globally key-sorted dataset. -/
theorem mpcKeyAggregateDeliver_spec {N S H B W R_cap W_carry W_pay : ℕ} {M : Type*}
    (mon : MPCMonoid M W) (hW : 1 ≤ W) (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H)
    (mkVal : List ℕ → M) (dst : ℕ → Fin N)
    (carry : Fin N → List ℕ) (recs : Fin N → List (ℕ × List ℕ))
    (hcarry : ∀ p, (carry p).length ≤ W_carry)
    (hrecs : ∀ p, (recs p).length ≤ R_cap)
    (hpay : ∀ p, ∀ r ∈ recs p, r.2.length ≤ W_pay)
    (hsort : (((List.finRange N).flatMap recs).map Prod.fst).Pairwise (· ≤ ·))
    (huniq_sent : ∀ p₁ p₂ i₁ i₂ (hi₁ : i₁ < (recs p₁).length) (hi₂ : i₂ < (recs p₂).length),
      ((recs p₁)[i₁]'hi₁).1 % 2 = 1 → ((recs p₂)[i₂]'hi₂).1 % 2 = 1 →
      dst (((recs p₁)[i₁]'hi₁).1 / 2) = dst (((recs p₂)[i₂]'hi₂).1 / 2) →
      p₁ = p₂ ∧ i₁ = i₂)
    (hS1 : W_carry + 2 + R_cap * (W_pay + 2) + (3 + H * B) * (2 * W + 5) ≤ S)
    (hS2 : B * (2 * (2 * W + 4) + 2) ≤ S)
    (hS3 : W + 2 + R_cap * (W_pay + 3) ≤ S)
    (hS4 : max (W + 2) (W * (W_pay + 1) + 2) ≤ S) :
    let input := fun p ↦ carryRecsCodec.encode (carry p, recs p)
    let P := mpcKeyAggregateDeliver (N := N) (S := S) mon H B mkVal dst
    let flat := (List.finRange N).flatMap recs
    P.ValidOn input ∧
    ∀ q : Fin N,
      (∀ k pay, (2 * k + 1, pay) ∈ flat → dst k ≠ q →
        True) ∧
      (∀ k pay, (2 * k + 1, pay) ∈ flat → dst k = q →
        P.finalState input q =
          encPair (carry q) (mon.codec.encode
            (((flat.filter fun r ↦ r.1 == 2 * k).map fun r ↦ mkVal r.2).foldl mon.op mon.one))) ∧
      ((∀ k pay, (2 * k + 1, pay) ∈ flat → dst k ≠ q) →
        P.finalState input q = encPair (carry q) (mon.codec.encode mon.one)) := by
  intro input P flat
  set smon := segMonoid mon
  set W_in := W_carry + 1 + R_cap * (W_pay + 2)
  have hin_le : ∀ p, (input p).length ≤ W_in := fun p ↦
    carryRecsCodec_length_le (carry p) (recs p) W_carry R_cap W_pay (hcarry p) (hrecs p) (hpay p)
  set localAgg : Fin N → SegVal M := fun p ↦
    (recs p).foldl (fun acc r ↦
      if r.1 % 2 = 0 then segOp mon acc (.single (r.1 / 2) (mkVal r.2)) else acc) .empty
  set excl : Fin N → SegVal M := fun p ↦ blockFold smon localAgg 0 p.val
  let prepP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let pair := carryRecsCodec.decode raw
      let agg := pair.2.foldl (fun acc r ↦
        if r.1 % 2 = 0 then segOp mon acc (.single (r.1 / 2) (mkVal r.2)) else acc) .empty
      encPair raw (smon.codec.encode agg)
  have hprep_st : prepP.finalState input = fun p ↦
      encPair (input p) (smon.codec.encode (localAgg p)) := by
    funext p
    simp [prepP, MPCProtocol.localStep_finalState, input, carryRecsCodec.left_inv, localAgg]
  have hprep_valid : prepP.ValidOn input := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ (hin_le p).trans (by omega))
    intro p
    have heq := congrFun hprep_st p
    rw [MPCProtocol.localStep_finalState] at heq; dsimp only at heq
    rw [heq, encPair_length]
    have h1 := hin_le p; have h2 := smon.width_le (localAgg p)
    have h3 : 2 * W + 5 ≤ (3 + H * B) * (2 * W + 5) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  let treeP := mpcTreeAllReduce (N := N) (S := S) smon H B
  have htree_S1 : W_in + 1 + (3 + H * B) * ((2 * W + 4) + 1) ≤ S := by
    change W_in + 1 + (3 + H * B) * (2 * W + 5) ≤ S; omega
  have htree := mpcTreeAllReduce_correct_and_valid (N := N) (S := S) smon hH hB hN input
    localAgg hin_le htree_S1 hS2
  set midState : Fin N → List ℕ := fun p ↦
    encWordLists [input p, smon.codec.encode (blockFold smon localAgg 0 N),
      smon.codec.encode (excl p)]
  have htree_fin : treeP.finalState (prepP.finalState input) = midState := by
    funext p; rw [hprep_st]; exact htree.2 p
  let cId : WordCodec (List ℕ) := ⟨id, id, fun _ ↦ rfl⟩
  let cMsg := aggDeliverMsgCodec mon
  let sendFn : Fin N → List ℕ → List ℕ × List (Fin N × (M ⊕ List (List ℕ))) := fun _ raw ↦
    let xs := decWordLists raw
    let pair := carryRecsCodec.decode (xs.getD 0 [])
    let e := smon.codec.decode (xs.getD 2 [])
    (pair.1, aggDeliverFold mon mkVal dst e.lastPair pair.2)
  let recvFn : Fin N → List ℕ → List (Fin N × (M ⊕ List (List ℕ))) → List ℕ := fun _ car inb ↦
    let ans := match inb with
      | [] => mon.one
      | (_, msg) :: _ => decodeAggMsg mon mkVal msg
    encPair car (mon.codec.encode ans)
  let deliverP : MPCProtocol N S 1 (Fin N → List ℕ) := typedRound cId cMsg sendFn recvFn
  have hsend_eq : ∀ p, sendFn p (midState p) =
      (carry p, aggDeliverFold mon mkVal dst (excl p).lastPair (recs p)) := fun p ↦ by
    simp [sendFn, midState, decWordLists_encWordLists, input, carryRecsCodec.left_inv,
      smon.codec.left_inv]
  -- Characterize inbox at `q`
  let inQ (q : Fin N) : List (Fin N × (M ⊕ List (List ℕ))) :=
    (List.finRange N).flatMap fun p ↦
      (sendFn p (midState p)).2.filterMap fun msg ↦ if msg.1 = q then some (p, msg.2) else none
  have hinQ_le1 : ∀ q, (inQ q).length ≤ 1 ∧
      ∀ m ∈ inQ q, (cMsg.encode m.2).length + 1 ≤ max (W + 2) (W * (W_pay + 1) + 2) := by
    intro q
    have hmem_info : ∀ p msg, (p, msg) ∈ inQ q →
        (q, msg) ∈ aggDeliverFold mon mkVal dst (excl p).lastPair (recs p) := by
      intro p msg hmem
      dsimp only [inQ] at hmem
      rw [List.mem_flatMap] at hmem
      obtain ⟨p', _, hp'⟩ := hmem
      rw [hsend_eq p', List.mem_filterMap] at hp'
      obtain ⟨m, hm, hif⟩ := hp'
      split_ifs at hif with hmq
      · simp only [Option.some.injEq, Prod.mk.injEq] at hif
        rcases hif with ⟨rfl, rfl⟩
        rcases m with ⟨d, pay⟩
        dsimp only at hmq; subst hmq; exact hm
    have hbound : ∀ m ∈ inQ q,
        (cMsg.encode m.2).length + 1 ≤ max (W + 2) (W * (W_pay + 1) + 2) := by
      intro m hm
      have h1 := hmem_info m.1 m.2 hm
      exact (aggDeliverFold_send_words_le mon hW mkVal dst (excl m.1).lastPair (recs m.1)
        (hpay m.1)).2 (q, m.2) h1
    refine ⟨?_, hbound⟩
    -- At most one `(p, i)` across the entire cluster has an odd key with `dst (key / 2) = q`
    have hpiece_le : ∀ p : Fin N,
        ((sendFn p (midState p)).2.filterMap fun msg ↦
          if msg.1 = q then some (p, msg.2) else none).length ≤ 1 := by
      intro p
      rw [hsend_eq p]
      set out := aggDeliverFold mon mkVal dst (excl p).lastPair (recs p)
      have hfm : (out.filterMap fun msg ↦ if msg.1 = q then some (p, msg.2) else none).length =
          (out.filter fun msg ↦ msg.1 == q).length := by
        induction out with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          by_cases hx : x.1 = q
          · simp [hx, ih]
          · simp [hx, beq_eq_false_iff_ne.mpr hx, ih]
      rw [hfm]
      by_cases hex : ∃ m ∈ out, m.1 = q
      · obtain ⟨m, hm, hmq⟩ := hex
        obtain ⟨j, hj, hodd, hdst, _⟩ := (aggDeliverFold_exact_spec mon mkVal dst
          (excl p).lastPair (recs p)).1 m hm
        have hq_eq : q = dst (((recs p)[j]'hj).1 / 2) := hmq.symm.trans hdst
        rw [hq_eq]
        exact (aggDeliverFold_exact_spec mon mkVal dst (excl p).lastPair (recs p)).2.2 j j hj hj
          hodd hodd (fun a b ha hb hoa hob hd ↦ (huniq_sent p p a b ha hb hoa hob hd).2)
      · have hnil : out.filter (fun msg ↦ msg.1 == q) = [] := by
          rw [List.filter_eq_nil_iff]
          intro m hm hbeq; exact hex ⟨m, hm, beq_iff_eq.mp hbeq⟩
        simp [hnil]
    have hdisj : ∀ p₁ p₂ : Fin N,
        ((sendFn p₁ (midState p₁)).2.filterMap fun msg ↦
          if msg.1 = q then some (p₁, msg.2) else none) ≠ [] →
        ((sendFn p₂ (midState p₂)).2.filterMap fun msg ↦
          if msg.1 = q then some (p₂, msg.2) else none) ≠ [] →
        p₁ = p₂ := by
      intro p₁ p₂ h1 h2
      obtain ⟨m₁, hm₁⟩ := List.exists_mem_of_ne_nil _ h1
      obtain ⟨m₂, hm₂⟩ := List.exists_mem_of_ne_nil _ h2
      rw [hsend_eq p₁, List.mem_filterMap] at hm₁
      rw [hsend_eq p₂, List.mem_filterMap] at hm₂
      obtain ⟨x₁, hx₁, hif₁⟩ := hm₁
      obtain ⟨x₂, hx₂, hif₂⟩ := hm₂
      split_ifs at hif₁ with hq₁
      split_ifs at hif₂ with hq₂
      obtain ⟨j₁, hj₁, hodd₁, hdst₁, _⟩ := (aggDeliverFold_exact_spec mon mkVal dst
        (excl p₁).lastPair (recs p₁)).1 x₁ hx₁
      obtain ⟨j₂, hj₂, hodd₂, hdst₂, _⟩ := (aggDeliverFold_exact_spec mon mkVal dst
        (excl p₂).lastPair (recs p₂)).1 x₂ hx₂
      exact (huniq_sent p₁ p₂ j₁ j₂ hj₁ hj₂ hodd₁ hodd₂
        (hdst₁.symm.trans (hq₁.trans (hq₂.symm.trans hdst₂)))).1
    -- Sum of lengths of pairwise-disjointly-nonempty `≤ 1` lists over Nodup `finRange N` is ≤ 1
    have hsum_le1 : ∀ (ps : List (Fin N)) (f : Fin N → List (Fin N × (M ⊕ List (List ℕ)))),
        ps.Nodup → (∀ p ∈ ps, (f p).length ≤ 1) →
        (∀ p₁ ∈ ps, ∀ p₂ ∈ ps, f p₁ ≠ [] → f p₂ ≠ [] → p₁ = p₂) →
        (ps.flatMap f).length ≤ 1 := by
      intro ps f
      induction ps with
      | nil => intro _ _ _; simp
      | cons p ps ih =>
        intro hnd hle hdj
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.length_append]
        by_cases hp : f p = []
        · rw [hp, List.length_nil, zero_add]
          exact ih hnd.2 (fun q hq ↦ hle q (List.mem_cons_of_mem p hq))
            (fun q₁ hq₁ q₂ hq₂ ↦ hdj q₁ (List.mem_cons_of_mem p hq₁) q₂
              (List.mem_cons_of_mem p hq₂))
        · have hrest : ps.flatMap f = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro q hq
            by_contra hne
            have hpq := hdj p (List.mem_cons_self ..) q (List.mem_cons_of_mem p hq) hp hne
            exact hnd.1 (hpq ▸ hq)
          rw [hrest, List.length_nil, add_zero]
          exact hle p (List.mem_cons_self ..)
    exact hsum_le1 (List.finRange N) _ (List.nodup_finRange N) (fun p _ ↦ hpiece_le p)
      (fun p₁ _ p₂ _ ↦ hdisj p₁ p₂)
  have hdel_valid : deliverP.ValidOn midState := by
    apply typedRound_validOn cId cMsg sendFn recvFn midState
    · intro p
      change (midState p).length ≤ S
      dsimp only [midState]
      rw [encWordLists_length]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h1 := hin_le p; have h2 := smon.width_le (blockFold smon localAgg 0 N)
      have h3 := smon.width_le (excl p)
      have h4 : 2 * (2 * W + 5) ≤ (3 + H * B) * (2 * W + 5) := Nat.mul_le_mul_right _ (by omega)
      omega
    · intro p
      rw [hsend_eq p]
      have h1 := (aggDeliverFold_send_words_le mon hW mkVal dst (excl p).lastPair (recs p)
        (hpay p)).1
      have h2 : (recs p).length * (W_pay + 3) ≤ R_cap * (W_pay + 3) :=
        Nat.mul_le_mul_right _ (hrecs p)
      change ((aggDeliverFold mon mkVal dst (excl p).lastPair (recs p)).map
        fun m ↦ ((aggDeliverMsgCodec mon).encode m.2).length + 1).sum ≤ S
      omega
    · intro q
      change ((inQ q).map fun m ↦ (cMsg.encode m.2).length + 1).sum ≤ S
      obtain ⟨hlen, hbd⟩ := hinQ_le1 q
      cases hq : inQ q with
      | nil => simp
      | cons m ms =>
        rw [hq, List.length_cons] at hlen
        have hms : ms = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hms
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact (hbd m (by rw [hq]; simp)).trans hS4
    · intro q
      change (recvFn q (sendFn q (midState q)).1 (inQ q)).length ≤ S
      rw [hsend_eq q]
      dsimp only [recvFn]
      rw [encPair_length]
      have h1 := hcarry q
      have h2 := mon.width_le
        (match inQ q with | [] => mon.one | (_, msg) :: _ => decodeAggMsg mon mkVal msg)
      have h3 : W + 1 ≤ (3 + H * B) * (2 * W + 5) := by
        have : 2 * W + 5 ≤ (3 + H * B) * (2 * W + 5) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      omega
  have hP_eq : P = ((prepP.seq treeP).seq deliverP).castRounds (by omega) := rfl
  have hfin_q : ∀ q, P.finalState input q =
      encPair (carry q) (mon.codec.encode
        (match inQ q with | [] => mon.one | (_, msg) :: _ => decodeAggMsg mon mkVal msg)) := by
    intro q
    rw [hP_eq, MPCProtocol.castRounds_finalState, MPCProtocol.seq_finalState,
      MPCProtocol.seq_finalState, htree_fin]
    have := typedRound_finalState (S := S) cId cMsg sendFn recvFn midState q
    simpa [deliverP, cId, recvFn, hsend_eq q, inQ] using this
  -- Relate `stepOpt` fold to `segOp` fold (just like `segReduce_sentinel_exact`!)
  let stepSeg (acc : SegVal M) (r : ℕ × List ℕ) : SegVal M :=
    if r.1 % 2 = 0 then segOp mon acc (.single (r.1 / 2) (mkVal r.2)) else acc
  let stepOpt (cur : Option (ℕ × M)) (r : ℕ × List ℕ) : Option (ℕ × M) :=
    if r.1 % 2 = 0 then
      let k := r.1 / 2
      let v := mkVal r.2
      match cur with
      | some (k', v') => if k' = k then some (k, mon.op v' v) else some (k, v)
      | none => some (k, v)
    else none
  have hseg_one_op : ∀ x : SegVal M, segOp mon .empty x = x := fun x ↦ by
    rw [← segMonoid_op, ← segMonoid_one]; exact smon.one_op x
  have hseg_op_one : ∀ x : SegVal M, segOp mon x .empty = x := fun x ↦ by
    rw [← segMonoid_op, ← segMonoid_one]; exact smon.op_one x
  have hseg_op_assoc : ∀ a b c : SegVal M,
      segOp mon (segOp mon a b) c = segOp mon a (segOp mon b c) := fun a b c ↦ by
    simp only [← segMonoid_op]; exact smon.op_assoc a b c
  have hfold_seg_append : ∀ l₁ l₂ : List (ℕ × List ℕ),
      (l₁ ++ l₂).foldl stepSeg .empty =
        segOp mon (l₁.foldl stepSeg .empty) (l₂.foldl stepSeg .empty) := by
    have hsh : ∀ (l : List (ℕ × List ℕ)) (a : SegVal M),
        l.foldl stepSeg a = segOp mon a (l.foldl stepSeg .empty) := by
      intro l
      induction l with
      | nil => intro a; exact (hseg_op_one a).symm
      | cons r rs ih =>
        intro a
        simp only [List.foldl_cons]
        dsimp only [stepSeg]
        split_ifs
        · rw [ih (segOp mon a _), ih (segOp mon .empty _), hseg_one_op, hseg_op_assoc]
        · exact ih a
    intro l₁ l₂; rw [List.foldl_append]; exact hsh l₂ _
  have hpref_exact : ∀ (p : Fin N) (i : ℕ) (hi : i < (recs p).length) (k : ℕ) (pay : List ℕ),
      (recs p)[i]'hi = (2 * k + 1, pay) →
      let dataAgg := ((flat.filter fun r ↦ r.1 == 2 * k).map fun r ↦ mkVal r.2).foldl mon.op mon.one
      (((recs p).take i).foldl stepOpt (excl p).lastPair = some (k, dataAgg) ∧
        (flat.filter fun r ↦ r.1 == 2 * k) ≠ []) ∨
      ((flat.filter fun r ↦ r.1 == 2 * k) = [] ∧
        ∀ v₀, ((recs p).take i).foldl stepOpt (excl p).lastPair ≠ some (k, v₀)) := by
    intro p i hi k pay hrec dataAgg
    -- Compute `excl p` via `prefList`
    set prefList : List (ℕ × List ℕ) :=
      ((List.finRange N).filter fun q ↦ decide (q.val < p.val)).flatMap recs
    have hexcl_eq : excl p = prefList.foldl stepSeg .empty := by
      dsimp only [excl]
      rw [blockFold_eq_foldl_filter]
      have hfilt : (List.finRange N).filter (fun q ↦ decide (0 ≤ q.val ∧ q.val < p.val)) =
          (List.finRange N).filter (fun q ↦ decide (q.val < p.val)) :=
        List.filter_congr fun q _ ↦ by simp
      rw [hfilt]
      dsimp only [prefList]
      have hgen : ∀ (qs : List (Fin N)) (acc : SegVal M),
          qs.foldl (fun a q ↦ smon.op a (localAgg q)) acc =
          segOp mon acc ((qs.flatMap recs).foldl stepSeg .empty) := by
        intro qs
        induction qs with
        | nil => intro a; exact (hseg_op_one a).symm
        | cons q qs ih =>
          intro a
          simp only [List.foldl_cons, List.flatMap_cons, hfold_seg_append, ih]
          rw [show smon.op a (localAgg q) = segOp mon a (localAgg q) from segMonoid_op mon _ _]
          exact hseg_op_assoc a (localAgg q) _
      rw [hgen ((List.finRange N).filter fun q ↦ decide (q.val < p.val)) smon.one, segMonoid_one]
      exact hseg_one_op _
    set fullPref : List (ℕ × List ℕ) := prefList ++ (recs p).take i
    -- Split `flat` around `(2 * k + 1, pay)`
    have hsplit_fin : List.finRange N =
        ((List.finRange N).filter fun q ↦ decide (q.val < p.val)) ++
        p :: ((List.finRange N).filter fun q ↦ decide (p.val < q.val)) := by
      have haux : ∀ (n : ℕ) (x : Fin n),
          List.finRange n =
            ((List.finRange n).filter fun q ↦ decide (q.val < x.val)) ++
            x :: ((List.finRange n).filter fun q ↦ decide (x.val < q.val)) := by
        intro n
        induction n with
        | zero => intro x; exact Fin.elim0 x
        | succ n ihn =>
          refine Fin.cases ?_ ?_
          · have h1 : (List.finRange (n + 1)).filter
                (fun q ↦ decide (q.val < (0 : Fin (n + 1)).val)) = [] := by
              rw [List.filter_eq_nil_iff]; intro q _; simp
            have h2 : (List.finRange (n + 1)).filter
                (fun q ↦ decide ((0 : Fin (n + 1)).val < q.val)) =
                (List.finRange n).map Fin.succ := by
              rw [List.finRange_succ, List.filter_cons]
              simp only [Fin.val_zero, lt_self_iff_false, decide_false, Bool.false_eq_true,
                ↓reduceIte, List.filter_map]
              have ht : (List.finRange n).filter (fun q ↦ decide (0 < q.succ.val)) =
                  List.finRange n := by rw [List.filter_eq_self]; intro q _; simp
              exact congrArg (List.map Fin.succ) ht
            rw [h1, h2, List.nil_append, List.finRange_succ]
          · intro p'
            rw [List.finRange_succ, List.filter_cons, List.filter_cons]
            simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, decide_true, ↓reduceIte,
              Nat.not_lt_zero, decide_false, Bool.false_eq_true, List.filter_map, List.cons_append]
            congr 1
            have hrec' := congrArg (List.map Fin.succ) (ihn p')
            rw [List.map_append, List.map_cons] at hrec'
            simpa [Function.comp_def] using hrec'
      exact haux N p
    set suff : List (ℕ × List ℕ) := (recs p).drop (i + 1) ++
      ((List.finRange N).filter fun q ↦ decide (p.val < q.val)).flatMap recs
    have hflat_eq : flat = fullPref ++ (2 * k + 1, pay) :: suff := by
      dsimp only [flat]
      conv_lhs => rw [hsplit_fin]
      rw [List.flatMap_append, List.flatMap_cons]
      have hrec_split : recs p = (recs p).take i ++ (2 * k + 1, pay) :: (recs p).drop (i + 1) := by
        conv_lhs => rw [← List.take_append_drop i (recs p)]
        rw [← List.cons_getElem_drop_succ (h := hi), hrec]
      conv_lhs => rw [hrec_split]
      simp [fullPref, prefList, suff, List.append_assoc]
    have hsort' := hsort
    rw [show (List.finRange N).flatMap recs = flat from rfl, hflat_eq, List.map_append,
      List.map_cons, List.pairwise_append] at hsort'
    obtain ⟨hsort_pref, hsort_tail, hcross⟩ := hsort'
    have hpref_le : ∀ r ∈ fullPref, r.1 ≤ 2 * k + 1 := fun r hr ↦
      hcross r.1 (List.mem_map_of_mem hr) (2 * k + 1) (List.mem_cons_self ..)
    have hsuff_ge : ∀ r ∈ suff, 2 * k + 1 ≤ r.1 := fun r hr ↦ by
      rw [List.pairwise_cons] at hsort_tail
      exact hsort_tail.1 r.1 (List.mem_map_of_mem hr)
    -- No odd sentinel `(2 * k + 1, _)` can appear in `fullPref` by uniqueness of sentinels
    have hpref_lt : ∀ r ∈ fullPref, r.1 < 2 * k + 1 := by
      intro r hr
      have hle := hpref_le r hr
      by_contra hge
      have hreq : r.1 = 2 * k + 1 := by omega
      -- Locate `r` in either `prefList` or `(recs p).take i`
      rcases List.mem_append.mp hr with h1 | h2
      · rw [List.mem_flatMap] at h1
        obtain ⟨q, hq, hrq⟩ := h1
        rw [List.mem_filter] at hq
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrq
        have hpq := (huniq_sent q p j i hj hi (by omega) (by rw [hrec]; omega)
          (by rw [hrec, hreq])).1
        have hltq : q.val < p.val := of_decide_eq_true hq.2
        rw [hpq] at hltq; omega
      · obtain ⟨j, hj, hrj⟩ := List.getElem_of_mem h2
        have hji : j < i := by have := List.length_take_le i (recs p); omega
        have hj_len : j < (recs p).length := lt_trans hji hi
        have hr_eq : (recs p)[j]'hj_len = r := by simpa [List.getElem_take] using hrj
        have heqi := (huniq_sent p p j i hj_len hi (by rw [hr_eq]; omega) (by rw [hrec]; omega)
          (by rw [hrec, hr_eq, hreq])).2
        omega
    have hfilt_eq : flat.filter (fun r ↦ r.1 == 2 * k) =
        fullPref.filter (fun r ↦ r.1 == 2 * k) := by
      rw [hflat_eq, List.filter_append, List.filter_cons]
      have hne : (2 * k + 1 == 2 * k) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hnil : suff.filter (fun r ↦ r.1 == 2 * k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr hbeq
        have := hsuff_ge r hr; have := beq_iff_eq.mp hbeq; omega
      simp [hne, hnil]
    -- Evaluate `((recs p).take i).foldl stepOpt (excl p).lastPair` directly!
    have hfull_step : ∀ (l : List (ℕ × List ℕ)) (cur : Option (ℕ × M)),
        (l.map Prod.fst).Pairwise (· ≤ ·) → (∀ r ∈ l, r.1 ≤ 2 * k) →
        (∀ k' v', cur = some (k', v') → ∀ r ∈ l, 2 * k' ≤ r.1) →
        (∀ v₀, cur = some (k, v₀) →
          l.foldl stepOpt cur =
            some (k, ((l.filter fun r ↦ r.1 == 2 * k).map fun r ↦ mkVal r.2).foldl mon.op v₀)) ∧
        ((∀ v₀, cur ≠ some (k, v₀)) →
          ((l.filter fun r ↦ r.1 == 2 * k) = [] ∧ ∀ v₀, l.foldl stepOpt cur ≠ some (k, v₀)) ∨
          ((l.filter fun r ↦ r.1 == 2 * k) ≠ [] ∧
            l.foldl stepOpt cur =
              some (k, ((l.filter fun r ↦ r.1 == 2 * k).map fun r ↦ mkVal r.2).foldl
                mon.op mon.one))) := by
      intro l
      induction l with
      | nil =>
        intro cur _ _ _
        exact ⟨fun v₀ h ↦ by simpa using h, fun hne ↦ Or.inl ⟨rfl, hne⟩⟩
      | cons r rs ih =>
        intro cur hpw hle hge_cur
        rw [List.map_cons, List.pairwise_cons] at hpw
        have hrs_le : ∀ x ∈ rs, x.1 ≤ 2 * k := fun x hx ↦ hle x (List.mem_cons_of_mem r hx)
        have hr_le : r.1 ≤ 2 * k := hle r (List.mem_cons_self ..)
        have hge_next : ∀ k' v', stepOpt cur r = some (k', v') → ∀ x ∈ rs, 2 * k' ≤ x.1 := by
          intro k' v' hst x hx
          have hrx : r.1 ≤ x.1 := hpw.1 x.1 (List.mem_map_of_mem hx)
          dsimp only [stepOpt] at hst
          split_ifs at hst with hev
          · cases cur with
            | none =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hst; omega
            | some kv =>
              dsimp only at hst
              split_ifs at hst <;> (simp only [Option.some.injEq, Prod.mk.injEq] at hst; omega)
        obtain ⟨ih_eq, ih_ne⟩ := ih (stepOpt cur r) hpw.2 hrs_le hge_next
        rw [List.foldl_cons, List.filter_cons]
        by_cases hr2k : r.1 = 2 * k
        · have hrev : r.1 % 2 = 0 := by omega
          have hdiv : r.1 / 2 = k := by omega
          have hbeq : (r.1 == 2 * k) = true := beq_iff_eq.mpr hr2k
          rw [ite_eq_left hbeq, List.map_cons, List.foldl_cons]
          refine ⟨fun v₀ hcur ↦ ?_, fun hne ↦ Or.inr ⟨List.cons_ne_nil _ _, ?_⟩⟩
          · exact ih_eq (mon.op v₀ (mkVal r.2)) (by simp [stepOpt, hrev, hdiv, hcur])
          · have hst : stepOpt cur r = some (k, mon.op mon.one (mkVal r.2)) := by
              rw [mon.one_op]; dsimp only [stepOpt]; rw [ite_eq_left hrev, hdiv]
              cases cur with
              | none => rfl
              | some kv =>
                dsimp only
                have hne' : kv.1 ≠ k := fun h ↦ hne kv.2 (by rw [← h])
                rw [ite_eq_right hne']
            exact ih_eq _ hst
        · have hbeq : (r.1 == 2 * k) = false := beq_eq_false_iff_ne.mpr hr2k
          rw [ite_eq_right (by simp [hbeq])]
          refine ⟨fun v₀ hcur ↦ ?_, fun hne ↦ ?_⟩
          · have := hge_cur k v₀ hcur r (List.mem_cons_self ..); omega
          · exact ih_ne fun v₀ hst ↦ by
              dsimp only [stepOpt] at hst
              split_ifs at hst with hev
              · cases cur with
                | none => simp only [Option.some.injEq, Prod.mk.injEq] at hst; omega
                | some kv =>
                  dsimp only at hst
                  split_ifs at hst <;> (simp only [Option.some.injEq, Prod.mk.injEq] at hst; omega)
    -- Characterize `(excl p).lastPair` from `prefList`
    have hseg_eval : ∀ (l : List (ℕ × List ℕ)),
        (l.map Prod.fst).Pairwise (· ≤ ·) → (∀ r ∈ l, r.1 ≤ 2 * k) →
        (∀ k' v', (l.foldl stepSeg .empty).lastPair = some (k', v') →
          ∃ r ∈ l, r.1 = 2 * k') ∧
        (((l.filter fun r ↦ r.1 == 2 * k) = [] ∧
            ∀ v₀, (l.foldl stepSeg .empty).lastPair ≠ some (k, v₀)) ∨
          ((l.filter fun r ↦ r.1 == 2 * k) ≠ [] ∧
            (l.foldl stepSeg .empty).lastPair =
              some (k, ((l.filter fun r ↦ r.1 == 2 * k).map fun r ↦ mkVal r.2).foldl
                mon.op mon.one))) := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
        intro _ _
        exact ⟨fun _ _ h ↦ by simp [SegVal.lastPair_empty] at h,
          Or.inl ⟨rfl, fun _ h ↦ by simp [SegVal.lastPair_empty] at h⟩⟩
      | append_singleton xs r ih =>
        intro hpw hle
        rw [List.map_append, List.pairwise_append] at hpw
        obtain ⟨ih_ex, ih_st⟩ := ih hpw.1 fun x hx ↦ hle x (List.mem_append_left _ hx)
        have hr_le : r.1 ≤ 2 * k := hle r (by simp)
        rw [hfold_seg_append, List.filter_append]
        by_cases hrev : r.1 % 2 = 0
        · have hr_seg : [r].foldl stepSeg .empty = .single (r.1 / 2) (mkVal r.2) := by
            dsimp only [stepSeg]
            rw [List.foldl_cons, List.foldl_nil, ite_eq_left hrev, hseg_one_op]
          rw [hr_seg, segOp_lastPair]
          constructor
          · intro k' v' hlp
            cases hxs : (xs.foldl stepSeg .empty).lastPair with
            | none =>
              simp only [hxs, Option.some.injEq, Prod.mk.injEq] at hlp
              exact ⟨r, by simp, by omega⟩
            | some kv =>
              simp only [hxs] at hlp
              split_ifs at hlp <;>
                (simp only [Option.some.injEq, Prod.mk.injEq] at hlp; exact ⟨r, by simp, by omega⟩)
          · by_cases hr2k : r.1 = 2 * k
            · have hdiv : r.1 / 2 = k := by omega
              have hfr : [r].filter (fun x ↦ x.1 == 2 * k) = [r] := by simp [hr2k]
              rw [hfr, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons,
                List.foldl_nil]
              refine Or.inr ⟨by simp, ?_⟩
              rcases ih_st with ⟨hxs_nil, hxs_ne⟩ | ⟨_, hxs_eq⟩
              · rw [hxs_nil, List.map_nil, List.foldl_nil, mon.one_op, hdiv]
                cases hxs : (xs.foldl stepSeg .empty).lastPair with
                | none => rfl
                | some kv =>
                  have hne' : kv.1 ≠ k := fun h ↦ hxs_ne kv.2 (by rw [hxs, ← h])
                  simp [hne']
              · rw [hxs_eq, hdiv]; simp
            · have hfr : [r].filter (fun x ↦ x.1 == 2 * k) = [] := by
                simp [beq_eq_false_iff_ne.mpr hr2k]
              have hxs_nil : xs.filter (fun x ↦ x.1 == 2 * k) = [] := by
                rw [List.filter_eq_nil_iff]
                intro x hx hbeq
                have := hpw.2.2 x.1 (List.mem_map_of_mem hx) r.1 (by simp)
                have := beq_iff_eq.mp hbeq; omega
              rw [hfr, hxs_nil, List.nil_append]
              refine Or.inl ⟨rfl, fun v₀ hlp ↦ ?_⟩
              cases hxs : (xs.foldl stepSeg .empty).lastPair with
              | none => simp only [hxs, Option.some.injEq, Prod.mk.injEq] at hlp; omega
              | some kv =>
                simp only [hxs] at hlp
                split_ifs at hlp <;> (simp only [Option.some.injEq, Prod.mk.injEq] at hlp; omega)
        · have hr_seg : [r].foldl stepSeg .empty = .empty := by dsimp only [stepSeg]; simp [hrev]
          have hfr : [r].filter (fun x ↦ x.1 == 2 * k) = [] := by
            simp [beq_eq_false_iff_ne.mpr (by omega : r.1 ≠ 2 * k)]
          rw [hr_seg, hseg_op_one, hfr, List.append_nil]
          exact ⟨fun k' v' h ↦
              let ⟨x, hx, hxk⟩ := ih_ex k' v' h
              ⟨x, List.mem_append_left _ hx, hxk⟩,
            ih_st⟩
    rw [List.map_append, List.pairwise_append] at hsort_pref
    have hpref_le2k : ∀ r ∈ prefList, r.1 ≤ 2 * k := fun r hr ↦ by
      have := hpref_lt r (List.mem_append_left _ hr); omega
    have htake_le2k : ∀ r ∈ (recs p).take i, r.1 ≤ 2 * k := fun r hr ↦ by
      have := hpref_lt r (List.mem_append_right _ hr); omega
    obtain ⟨hseg_ex, hseg_st⟩ := hseg_eval prefList hsort_pref.1 hpref_le2k
    have hge_excl : ∀ k' v', (excl p).lastPair = some (k', v') →
        ∀ r ∈ (recs p).take i, 2 * k' ≤ r.1 := by
      intro k' v' hex r hr
      rw [hexcl_eq] at hex
      obtain ⟨x, hx, hxk⟩ := hseg_ex k' v' hex
      rw [← hxk]
      exact hsort_pref.2.2 x.1 (List.mem_map_of_mem hx) r.1 (List.mem_map_of_mem hr)
    obtain ⟨htake_eq, htake_ne⟩ := hfull_step ((recs p).take i) (excl p).lastPair
      hsort_pref.2.1 htake_le2k hge_excl
    rw [hexcl_eq] at htake_eq htake_ne
    rw [hfilt_eq]
    dsimp only [dataAgg]
    rw [hfilt_eq, List.filter_append]
    rcases hseg_st with ⟨h1_nil, h1_ne⟩ | ⟨h1_ne, h1_eq⟩
    · rw [h1_nil, List.nil_append]
      rcases htake_ne h1_ne with ⟨h2_nil, h2_ne⟩ | ⟨h2_ne, h2_eq⟩
      · exact Or.inr ⟨h2_nil, by rw [hexcl_eq]; exact h2_ne⟩
      · exact Or.inl ⟨by rw [hexcl_eq]; exact h2_eq, h2_ne⟩
    · refine Or.inl ⟨?_, by simp [h1_ne]⟩
      rw [hexcl_eq, htake_eq _ h1_eq, List.map_append, List.foldl_append]
  -- Assemble the full theorem!
  refine ⟨?_, fun q ↦ ⟨fun _ _ _ _ ↦ trivial, ?_, ?_⟩⟩
  · rw [hP_eq]
    apply MPCProtocol.castRounds_validOn
    apply MPCProtocol.seq_validOn
    · apply MPCProtocol.seq_validOn hprep_valid
      rw [hprep_st]; exact htree.1
    · rw [MPCProtocol.seq_finalState, htree_fin]; exact hdel_valid
  · intro k pay hmem hdst
    rw [hfin_q q]
    -- Locate `(2 * k + 1, pay)` at `(p, i)`
    have hmem' : (2 * k + 1, pay) ∈ (List.finRange N).flatMap recs := hmem
    rw [List.mem_flatMap] at hmem'
    obtain ⟨p, _, hrp⟩ := hmem'
    obtain ⟨i, hi, hrec⟩ := List.getElem_of_mem hrp
    rcases hpref_exact p i hi k pay hrec with ⟨hfold_eq, _⟩ | ⟨hnil, hfold_ne⟩
    · -- A message with value `dataAgg` IS emitted by machine `p` to `q`!
      have hdiv : ((recs p)[i]'hi).1 / 2 = k := by rw [hrec]; omega
      have hodd : ((recs p)[i]'hi).1 % 2 = 1 := by rw [hrec]; omega
      obtain ⟨msg, hmsg_mem, hmsg_dec⟩ :=
        (aggDeliverFold_exact_spec mon mkVal dst (excl p).lastPair (recs p)).2.1
          i hi hodd _ (by simpa [hdiv] using hfold_eq)
      have hinQ_mem : (p, msg) ∈ inQ q := by
        dsimp only [inQ]
        rw [List.mem_flatMap]
        refine ⟨p, List.mem_finRange p, ?_⟩
        rw [hsend_eq p, List.mem_filterMap]
        exact ⟨(dst k, msg), by simpa [hdiv] using hmsg_mem, by simp [hdst]⟩
      have hlen1 := (hinQ_le1 q).1
      cases hq_eq : inQ q with
      | nil => rw [hq_eq] at hinQ_mem; simp at hinQ_mem
      | cons m ms =>
        rw [hq_eq, List.length_cons] at hlen1
        have hms : ms = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hms
        rw [hq_eq, List.mem_singleton] at hinQ_mem
        simp only [← hinQ_mem, hmsg_dec]
    · -- Zero data records for key `k`: inbox of `q` must be empty!
      have hinQ_nil : inQ q = [] := by
        by_contra hne
        obtain ⟨⟨p', msg⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
        dsimp only [inQ] at hm
        rw [List.mem_flatMap] at hm
        obtain ⟨p'', _, hp''⟩ := hm
        rw [hsend_eq p'', List.mem_filterMap] at hp''
        obtain ⟨x, hx, hif⟩ := hp''
        split_ifs at hif with hxq
        simp only [Option.some.injEq, Prod.mk.injEq] at hif
        rcases hif with ⟨rfl, rfl⟩
        obtain ⟨j, hj, hoddj, hdstj, v₀, hfoldj, _⟩ :=
          (aggDeliverFold_exact_spec mon mkVal dst (excl p'').lastPair (recs p'')).1 x hx
        have heq_pi := huniq_sent p'' p j i hj hi hoddj (by rw [hrec]; omega)
          (hdstj.symm.trans (hxq.trans (hdst.symm.trans (by rw [hrec]; congr 1; omega))))
        rcases heq_pi with ⟨rfl, rfl⟩
        rw [hrec] at hfoldj
        exact hfold_ne v₀ (by simpa [show (2 * k + 1) / 2 = k by omega] using hfoldj)
      rw [hinQ_nil, hnil, List.map_nil, List.foldl_nil]
  · intro hnone
    rw [hfin_q q]
    have hinQ_nil : inQ q = [] := by
      by_contra hne
      obtain ⟨⟨p', msg⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
      dsimp only [inQ] at hm
      rw [List.mem_flatMap] at hm
      obtain ⟨p'', _, hp''⟩ := hm
      rw [hsend_eq p'', List.mem_filterMap] at hp''
      obtain ⟨x, hx, hif⟩ := hp''
      split_ifs at hif with hxq
      obtain ⟨j, hj, hoddj, hdstj, _⟩ :=
        (aggDeliverFold_exact_spec mon mkVal dst (excl p'').lastPair (recs p'')).1 x hx
      set r := (recs p'')[j]'hj
      have hr_mem : r ∈ flat :=
        List.mem_flatMap.mpr ⟨p'', List.mem_finRange p'', List.getElem_mem hj⟩
      have hr_eq : r = (2 * (r.1 / 2) + 1, r.2) := Prod.ext (by omega) rfl
      exact hnone (r.1 / 2) r.2 (hr_eq ▸ hr_mem) (hdstj.symm.trans hxq)
    rw [hinQ_nil]

end KeyAggregateDeliver

end Papers.arxiv_2509_21729

end
