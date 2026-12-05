module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Maximal Palindromes in
   MPC: Simple and Optimal", arXiv:2511.13014, https://arxiv.org/abs/2511.13014. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2511_13014.ParallelModels
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.FinRange

/-!
# Three-Round MPC Data Replication (Section 3, Fig. 2)

Implements and verifies the 3-round MPC data-replication primitive of Solon P. Pissis,
*Maximal Palindromes in MPC: Simple and Optimal* (`arXiv:2511.13014`, Section 3, Fig. 2).

## Main definitions

* `Papers.arxiv_2511_13014.chunkSlice`: even partitioning of an array into `r` chunks.
* `Papers.arxiv_2511_13014.mpcDataReplication`: the 3-round MPC protocol for all-to-all array
  lookup along an arbitrary request map `q : Fin M → Fin M`.

## Main results

* `Papers.arxiv_2511_13014.mpcDataReplication_correct`: exact reconstruction `D (q x)` on every
  machine `x : Fin M`.
* `Papers.arxiv_2511_13014.mpcDataReplication_resources`: exact `3`-round count, `O(S_max)`
  per-machine local memory, and `O(M * S_max)` total memory and work when `M ≤ S_max`.
-/

public section

namespace Papers.arxiv_2511_13014

/-! ### Part 3: Three-Round MPC Data Replication (Section 3, Fig. 2) -/

/-- Evenly partition a list `xs` into `r` chunks of size `c = ⌈|xs| / r⌉`: chunk `k` is
`xs.extract (k * c) ((k + 1) * c)`. -/
def chunkSlice {Val : Type*} (xs : List Val) (r k : ℕ) : List Val :=
  let c := (xs.length + r - 1) / r
  xs.extract (k * c) ((k + 1) * c)

/-- Each chunk has length at most `⌈|xs| / r⌉`. -/
theorem length_chunkSlice_le {Val : Type*} (xs : List Val) (r k : ℕ) :
    (chunkSlice xs r k).length ≤ (xs.length + r - 1) / r := by
  unfold chunkSlice
  simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
  have : (k + 1) * ((xs.length + r - 1) / r) - k * ((xs.length + r - 1) / r) =
      (xs.length + r - 1) / r := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
  omega

/-- Concatenating all `r` chunks (`r ≥ 1`) reconstructs `xs` identically. -/
theorem flatMap_chunkSlice {Val : Type*} (xs : List Val) {r : ℕ} (hr : 1 ≤ r) :
    (List.range r).flatMap (chunkSlice xs r) = xs := by
  set c := (xs.length + r - 1) / r with hc_def
  have hprefix : ∀ t : ℕ, (List.range t).flatMap (chunkSlice xs r) = xs.take (t * c) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
      unfold chunkSlice
      rw [← hc_def, List.extract_eq_take_drop]
      have hlen : (t + 1) * c - t * c = c := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      rw [hlen]
      conv_rhs =>
        rw [Nat.add_mul, Nat.one_mul, ← List.take_append_drop (t * c) (xs.take (t * c + c)),
          List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take,
          Nat.add_sub_cancel_left]
  rw [hprefix r, List.take_of_length_le]
  have hmul : xs.length ≤ r * c := by
    rw [hc_def]
    have hdiv := Nat.div_add_mod (xs.length + r - 1) r
    have hmod : (xs.length + r - 1) % r < r := Nat.mod_lt _ (by omega)
    omega
  exact hmul

/-- Total length of all `r` chunks (`r ≥ 1`) equals `xs.length`. -/
theorem sum_length_chunkSlice {Val : Type*} (xs : List Val) {r : ℕ} (hr : 1 ≤ r) :
    ((List.range r).map fun k => (chunkSlice xs r k).length).sum = xs.length := by
  have h := congrArg List.length (flatMap_chunkSlice xs hr)
  rwa [List.length_flatMap] at h

/-- Product bound `r * |chunkSlice xs r k| ≤ |xs| + r` for `r ≥ 1`. -/
theorem mul_length_chunkSlice_le {Val : Type*} (xs : List Val) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    r * (chunkSlice xs r k).length ≤ xs.length + r := by
  have h1 := length_chunkSlice_le xs r k
  have h2 : r * ((xs.length + r - 1) / r) ≤ xs.length + r - 1 := Nat.mul_div_le _ _
  exact (Nat.mul_le_mul_left r h1).trans (by omega)

/-- Requesters targeting machine `y` under request map `req : Fin M → Fin M`. -/
def repRequesters {M : ℕ} (req : Fin M → Fin M) (y : Fin M) : List (Fin M) :=
  (List.finRange M).filter fun x => req x == y

/-- Number of machines requesting `D y`. -/
def repReqCount {M : ℕ} (req : Fin M → Fin M) (y : Fin M) : ℕ :=
  (repRequesters req y).length

/-- Prefix-sum offset assigning a disjoint contiguous block of `repReqCount req y` helper
machines to each source `y : Fin M`. -/
def repHelperOffset {M : ℕ} (req : Fin M → Fin M) (y : Fin M) : ℕ :=
  ∑ z : Fin M with z.val < y.val, repReqCount req z

/-- Total request counts sum to `M`. -/
theorem sum_repReqCount {M : ℕ} (req : Fin M → Fin M) :
    ∑ y : Fin M, repReqCount req y = M := by
  have h1 : ∀ y : Fin M,
      repReqCount req y = (Finset.univ.filter fun x : Fin M => req x = y).card := by
    intro y
    unfold repReqCount repRequesters
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
    congr 1
    ext x
    simp
  simp_rw [h1]
  have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin M)))
    (t := (Finset.univ : Finset (Fin M))) (f := req) (fun x _ => Finset.mem_univ _)
  simpa using hpart.symm

/-- Every helper slot `repHelperOffset req y + k` (`k < repReqCount req y`) lies in `[0, M)`. -/
theorem repHelperOffset_add_lt {M : ℕ} (req : Fin M → Fin M) (y : Fin M) {k : ℕ}
    (hk : k < repReqCount req y) :
    repHelperOffset req y + k < M := by
  have hle : repHelperOffset req y + repReqCount req y ≤ ∑ z : Fin M, repReqCount req z := by
    unfold repHelperOffset
    have hsub : insert y (Finset.univ.filter fun z : Fin M => z.val < y.val) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hnot : y ∉ Finset.univ.filter fun z : Fin M => z.val < y.val := by simp
    have hsum := Finset.sum_le_sum_of_subset (f := repReqCount req) hsub
    rw [Finset.sum_insert hnot, add_comm] at hsum
    exact hsum
  rw [sum_repReqCount] at hle
  omega

/-- Injectivity of the helper allocation `(y, k) ↦ repHelperOffset req y + k`. -/
theorem repHelper_injective {M : ℕ} (req : Fin M → Fin M)
    {y₁ y₂ : Fin M} {k₁ k₂ : ℕ} (hk₁ : k₁ < repReqCount req y₁) (hk₂ : k₂ < repReqCount req y₂)
    (heq : repHelperOffset req y₁ + k₁ = repHelperOffset req y₂ + k₂) :
    y₁ = y₂ ∧ k₁ = k₂ := by
  have hmon : ∀ a b : Fin M, a.val < b.val →
      repHelperOffset req a + repReqCount req a ≤ repHelperOffset req b := by
    intro a b hab
    unfold repHelperOffset
    have hsub : insert a (Finset.univ.filter fun z : Fin M => z.val < a.val) ⊆
        Finset.univ.filter fun z : Fin M => z.val < b.val := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rcases hz with rfl | hlt
      · exact hab
      · exact lt_trans hlt hab
    have hnot : a ∉ Finset.univ.filter fun z : Fin M => z.val < a.val := by simp
    have hsum := Finset.sum_le_sum_of_subset (f := repReqCount req) hsub
    rw [Finset.sum_insert hnot, add_comm] at hsum
    exact hsum
  rcases lt_trichotomy y₁.val y₂.val with hlt | heqv | hgt
  · have := hmon y₁ y₂ hlt; omega
  · have hy : y₁ = y₂ := Fin.ext heqv
    subst hy
    exact ⟨rfl, by omega⟩
  · have := hmon y₂ y₁ hgt; omega

/-- Local state for the 3-round MPC data-replication protocol. -/
structure RepState (M : ℕ) (Val : Type*) where
  /-- Source array held by this machine. -/
  data : List Val
  /-- Target machine requested by this machine. -/
  target : Fin M
  /-- Broadcast table of all `M` requests (populated after Round 1). -/
  reqTable : List (Fin M × Fin M)
  /-- Helper chunk held after Round 2: `(sourceId, chunkIndex, chunkData)`. -/
  heldChunk : Option (Fin M × ℕ × List Val)
  /-- Reconstructed array `D (q x)` (populated after Round 3). -/
  result : List Val

/-- Message payloads exchanged during the 3 rounds of data replication. -/
inductive RepMsg (M : ℕ) (Val : Type*) where
  /-- Round 1: machine `x` announces `(x, q x)`. -/
  | announce (src tgt : Fin M) : RepMsg M Val
  /-- Round 2: machine `y` scatters chunk `k` to helper `h`. -/
  | scatter (src : Fin M) (chunkIdx : ℕ) (chunk : List Val) : RepMsg M Val
  /-- Round 3: helper broadcasts chunk `k` to each requester of `y`. -/
  | deliver (chunkIdx : ℕ) (chunk : List Val) : RepMsg M Val

/-- Word size of a `RepState`: size of stored data, request table, held chunk, and result. -/
@[expose] def repStateWords {M : ℕ} {Val : Type*} (s : RepState M Val) : ℕ :=
  s.data.length + 2 * s.reqTable.length +
    (match s.heldChunk with | none => 0 | some (_, _, ch) => 2 + ch.length) +
    s.result.length + 2

/-- Word-size formula for a `RepState`. -/
theorem repStateWords_eq {M : ℕ} {Val : Type*} (s : RepState M Val) :
    repStateWords s =
      s.data.length + 2 * s.reqTable.length +
        (match s.heldChunk with | none => 0 | some (_, _, ch) => 2 + ch.length) +
        s.result.length + 2 := rfl

/-- Word size of an initialized `RepState` with empty table, chunk, and result. -/
@[simp] theorem repStateWords_mk_init {M : ℕ} {Val : Type*} (d : List Val) (t : Fin M) :
    repStateWords (⟨d, t, [], none, []⟩ : RepState M Val) = d.length + 2 := by
  simp [repStateWords]

/-- Word size of a `RepMsg`. -/
@[expose] def repMsgWords {M : ℕ} {Val : Type*} : RepMsg M Val → ℕ
  | .announce _ _ => 2
  | .scatter _ _ ch => 2 + ch.length
  | .deliver _ ch => 1 + ch.length

/-- Lookup helper reading `req x` from the Round-1 broadcast table. -/
private def lookupReq {M : ℕ} (tbl : List (Fin M × Fin M)) (x : Fin M) : Fin M :=
  match tbl.find? fun p => p.1 == x with
  | some p => p.2
  | none => x

/-- Round 1 of `mpcDataReplication`: every machine broadcasts `(x, target)` to all `M` machines. -/
def repRound1 (M : ℕ) (Val : Type*) : MPCRound M (RepState M Val) (RepMsg M Val) where
  localStep x st :=
    (st, (List.finRange M).map fun y => (y, RepMsg.announce x st.target), M + 1)
  recvStep _ st msgs :=
    let tbl := msgs.filterMap fun p =>
      match p.2 with
      | RepMsg.announce src tgt => some (src, tgt)
      | _ => none
    ({ st with reqTable := tbl }, msgs.length + 1)

/-- Round 2 of `mpcDataReplication`: each source `y` splits `D y` into `r_y` chunks and sends
chunk `k` to helper `repHelperOffset req y + k`. -/
def repRound2 (M : ℕ) (Val : Type*) : MPCRound M (RepState M Val) (RepMsg M Val) where
  localStep y st :=
    let req := lookupReq st.reqTable
    let r := repReqCount req y
    let off := repHelperOffset req y
    let out : List (Fin M × RepMsg M Val) :=
      (List.finRange r).map fun k =>
        let h : Fin M := ⟨off + k.val, repHelperOffset_add_lt req y k.isLt⟩
        (h, RepMsg.scatter y k.val (chunkSlice st.data r k.val))
    (st, out, st.data.length + r + M + 1)
  recvStep _ st msgs :=
    let chunk := msgs.findSome? fun p =>
      match p.2 with
      | RepMsg.scatter src k ch => some (src, k, ch)
      | _ => none
    ({ st with heldChunk := chunk }, msgs.length + 1)

/-- Round 3 of `mpcDataReplication`: each helper holding `(y, k, chunk)` broadcasts `(k, chunk)`
to every requester in `repRequesters req y`, and each requester reassembles `D (q x)`. -/
def repRound3 (M : ℕ) (Val : Type*) : MPCRound M (RepState M Val) (RepMsg M Val) where
  localStep _ st :=
    let req := lookupReq st.reqTable
    let outSteps : List (Fin M × RepMsg M Val) × ℕ :=
      match st.heldChunk with
      | none => ([], 1)
      | some (y, k, ch) =>
        let reqs := repRequesters req y
        (reqs.map fun x => (x, RepMsg.deliver k ch), reqs.length * (ch.length + 1) + 1)
    (st, outSteps.1, outSteps.2)
  recvStep _ st msgs :=
    let req := lookupReq st.reqTable
    let r := repReqCount req st.target
    let pairs := msgs.filterMap fun p =>
      match p.2 with
      | RepMsg.deliver k ch => some (k, ch)
      | _ => none
    let assembled := (List.range r).flatMap fun k =>
      match pairs.find? fun pk => pk.1 == k with
      | some (_, ch) => ch
      | none => []
    ({ st with result := assembled }, assembled.length + r + msgs.length + 1)

/-- The complete 3-round **Data Replication** MPC protocol (`main.tex:222–238`, Fig. 2).
Input: `(D, q)` where machine `x` holds `D x` and requests `D (q x)`.
Output: machine `x` holds `D (q x)` for every `x : Fin M`. -/
@[expose] def mpcDataReplication (M : ℕ) (Val : Type*) :
    MPCProtocol M ((Fin M → List Val) × (Fin M → Fin M)) (Fin M → List Val)
      (RepState M Val) (RepMsg M Val) where
  stateWords := repStateWords
  msgWords := repMsgWords
  init inp x := ⟨inp.1 x, inp.2 x, [], none, []⟩
  rounds := [repRound1 M Val, repRound2 M Val, repRound3 M Val]
  collect st x := (st x).result

/-- State-words field of `mpcDataReplication`. -/
@[simp] theorem mpcDataReplication_stateWords (M : ℕ) (Val : Type*) :
    (mpcDataReplication M Val).stateWords = repStateWords := rfl

/-- Message-words field of `mpcDataReplication`. -/
@[simp] theorem mpcDataReplication_msgWords (M : ℕ) (Val : Type*) :
    (mpcDataReplication M Val).msgWords = repMsgWords := rfl

/-- Initial state of `mpcDataReplication`. -/
@[simp] theorem mpcDataReplication_init (M : ℕ) (Val : Type*)
    (inp : (Fin M → List Val) × (Fin M → Fin M)) (x : Fin M) :
    (mpcDataReplication M Val).init inp x = ⟨inp.1 x, inp.2 x, [], none, []⟩ := rfl

/-- Rounds list of `mpcDataReplication`. -/
@[simp] theorem mpcDataReplication_rounds (M : ℕ) (Val : Type*) :
    (mpcDataReplication M Val).rounds =
      [repRound1 M Val, repRound2 M Val, repRound3 M Val] := rfl

/-- Output collector of `mpcDataReplication`. -/
@[simp] theorem mpcDataReplication_collect (M : ℕ) (Val : Type*)
    (st : Fin M → RepState M Val) (x : Fin M) :
    (mpcDataReplication M Val).collect st x = (st x).result := rfl

/-- Helper: congruence for `repRound2.outgoing` avoiding dependent-motive issues on `Fin`. -/
private theorem repRound2_outgoing_congr {M : ℕ} {Val : Type*}
    (y : Fin M) {d₁ d₂ : List Val} {q₁ q₂ : Fin M → Fin M} (hd : d₁ = d₂) (hq : q₁ = q₂) :
    ((List.finRange (repReqCount q₁ y)).map fun k =>
      ((⟨repHelperOffset q₁ y + k.val, repHelperOffset_add_lt q₁ y k.isLt⟩ : Fin M),
        RepMsg.scatter y k.val (chunkSlice d₁ (repReqCount q₁ y) k.val))) =
    ((List.finRange (repReqCount q₂ y)).map fun k =>
      ((⟨repHelperOffset q₂ y + k.val, repHelperOffset_add_lt q₂ y k.isLt⟩ : Fin M),
        RepMsg.scatter y k.val (chunkSlice d₂ (repReqCount q₂ y) k.val))) := by
  subst hd; subst hq; rfl

/-- Helper: rewrite `repRound2.outgoing` without dependent-motive issues on `Fin (repReqCount)`. -/
private theorem repRound2_outgoing_eq {M : ℕ} {Val : Type*}
    (st : Fin M → RepState M Val) (y : Fin M) (d : List Val) (q : Fin M → Fin M)
    (hd : (st y).data = d) (hq : lookupReq (st y).reqTable = q) :
    (repRound2 M Val).outgoing st y =
      (List.finRange (repReqCount q y)).map fun k =>
        (⟨repHelperOffset q y + k.val, repHelperOffset_add_lt q y k.isLt⟩,
          RepMsg.scatter y k.val (chunkSlice d (repReqCount q y) k.val)) :=
  repRound2_outgoing_congr y hd hq

/-- Helper: Round 1 delivers exact request table `lookupReq = q` to every machine. -/
private theorem repRound1_lookupReq {M : ℕ} {Val : Type*}
    (D : Fin M → List Val) (q : Fin M → Fin M) (y : Fin M) :
    let st0 : Fin M → RepState M Val := fun x => ⟨D x, q x, [], none, []⟩
    let st1 := (repRound1 M Val).step st0
    (st1 y).data = D y ∧ (st1 y).target = q y ∧
      (st1 y).reqTable.length = M ∧
      lookupReq (st1 y).reqTable = q := by
  intro st0 st1
  have hinbox : (repRound1 M Val).inbox st0 y =
      (List.finRange M).map fun x => (x, RepMsg.announce x (q x)) := by
    rw [MPCRound.inbox_eq_flatMap]
    simp_rw [MPCRound.outgoing_eq]
    unfold repRound1
    dsimp only
    have hfilt : ∀ x : Fin M,
        (((List.finRange M).map fun z => (z, (RepMsg.announce x (q x) : RepMsg M Val))).filter
          fun m => m.1 == y) = [(y, RepMsg.announce x (q x))] := by
      intro x
      rw [List.filter_map]
      have hsub : (List.finRange M).filter (fun z => z == y) = [y] := by
        have hnd := (List.nodup_finRange M).filter (fun z => z == y)
        have hmem : ∀ z, z ∈ (List.finRange M).filter (fun z => z == y) ↔ z = y := by
          intro z; simp
        cases h : (List.finRange M).filter (fun z => z == y) with
        | nil =>
          have := (hmem y).mpr rfl
          rw [h] at this; simp at this
        | cons a tl =>
          have ha : a = y := (hmem a).mp (h ▸ List.mem_cons_self)
          subst ha
          cases tl with
          | nil => rfl
          | cons b tl' =>
            have hb : b = a := (hmem b).mp (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            rw [h, List.nodup_cons] at hnd
            exact absurd (hb ▸ List.mem_cons_self) hnd.1
      change (((List.finRange M).filter fun z => z == y).map
        fun z => (z, (RepMsg.announce x (q x) : RepMsg M Val))) = [(y, RepMsg.announce x (q x))]
      rw [hsub]
      rfl
    have hcongr : ((List.finRange M).flatMap fun x =>
        (((List.finRange M).map fun z => (z, (RepMsg.announce x (q x) : RepMsg M Val))).filter
          fun m => m.1 == y).map fun m => (x, m.2)) =
        (List.finRange M).flatMap fun x => [(x, RepMsg.announce x (q x))] :=
      List.flatMap_congr fun x _ => by rw [hfilt x]; rfl
    change ((List.finRange M).flatMap fun x =>
        (((List.finRange M).map fun z => (z, (RepMsg.announce x (q x) : RepMsg M Val))).filter
          fun m => m.1 == y).map fun m => (x, m.2)) = _
    rw [hcongr]
    have hflat : ∀ (l : List (Fin M)),
        (l.flatMap fun x => [(x, (RepMsg.announce x (q x) : RepMsg M Val))]) =
          l.map fun x => (x, RepMsg.announce x (q x)) := by
      intro l
      induction l with
      | nil => rfl
      | cons a tl ih => rw [List.flatMap_cons, List.singleton_append, List.map_cons, ih]
    exact hflat (List.finRange M)
  have htbl : (st1 y).reqTable = (List.finRange M).map fun x => (x, q x) := by
    change ((repRound1 M Val).inbox st0 y).filterMap _ = _
    rw [hinbox, List.filterMap_map]
    have hfm : ∀ l : List (Fin M),
        l.filterMap (fun x => some (x, q x)) = l.map fun x => (x, q x) := by
      intro l
      induction l with
      | nil => rfl
      | cons a tl ih => simp [ih]
    exact hfm (List.finRange M)
  refine ⟨rfl, rfl, by rw [htbl, List.length_map, List.length_finRange], ?_⟩
  funext x
  unfold lookupReq
  rw [htbl]
  have hfind : (((List.finRange M).map fun z => (z, q z)).find? fun p => p.1 == x) =
      some (x, q x) := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨by simp, ?_⟩
    have hmem : x ∈ List.finRange M := List.mem_finRange x
    obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hmem
    have hnd : (l₁ ++ x :: l₂).Nodup := heq ▸ List.nodup_finRange M
    have hxnot : x ∉ l₁ := by
      rw [List.nodup_append] at hnd
      intro hx1
      exact hnd.2.2 x hx1 x List.mem_cons_self rfl
    refine ⟨l₁.map fun z => (z, q z), l₂.map fun z => (z, q z), ?_, ?_⟩
    · rw [heq, List.map_append, List.map_cons]
    · intro p hp
      rw [List.mem_map] at hp
      obtain ⟨z, hz, rfl⟩ := hp
      dsimp only
      rw [Bool.not_eq_true', beq_eq_false_iff_ne]
      intro hzx
      exact hxnot (hzx ▸ hz)
  rw [hfind]

/-- **Correctness of 3-round MPC Data Replication (`main.tex:222–238`, Fig. 2)**:
For any arrays `D : Fin M → List Val` and any request map `q : Fin M → Fin M`,
after 3 rounds every machine `x` holds `D (q x)`. -/
theorem mpcDataReplication_correct {M : ℕ} {Val : Type*}
    (D : Fin M → List Val) (q : Fin M → Fin M) :
    (mpcDataReplication M Val).eval (D, q) = fun x => D (q x) := by
  funext x
  rw [MPCProtocol.eval_eq]
  simp only [mpcDataReplication_collect, mpcDataReplication_rounds, runMPCRounds_cons,
    runMPCRounds_nil]
  set st0 : Fin M → RepState M Val := fun z => ⟨D z, q z, [], none, []⟩
  have hinit_eq : (mpcDataReplication M Val).init (D, q) = st0 := rfl
  rw [hinit_eq]
  set st1 := (repRound1 M Val).step st0
  set st2 := (repRound2 M Val).step st1
  set st3 := (repRound3 M Val).step st2
  have h1 : ∀ z, (st1 z).data = D z ∧ (st1 z).target = q z ∧
      (st1 z).reqTable.length = M ∧ lookupReq (st1 z).reqTable = q :=
    repRound1_lookupReq D q
  -- Characterize `heldChunk` at every helper `h = repHelperOffset q y + k`.
  have h2_helper : ∀ (y : Fin M) (k : ℕ) (hk : k < repReqCount q y),
      let h : Fin M := ⟨repHelperOffset q y + k, repHelperOffset_add_lt q y hk⟩
      (st2 h).heldChunk = some (y, k, chunkSlice (D y) (repReqCount q y) k) := by
    intro y k hk h
    have hin_mem : (y, RepMsg.scatter y k (chunkSlice (D y) (repReqCount q y) k)) ∈
        (repRound2 M Val).inbox st1 h := by
      rw [MPCRound.inbox_eq_flatMap, List.mem_flatMap]
      refine ⟨y, List.mem_finRange y, ?_⟩
      rw [List.mem_map]
      refine ⟨(h, RepMsg.scatter y k (chunkSlice (D y) (repReqCount q y) k)), ?_, rfl⟩
      rw [List.mem_filter]
      refine ⟨?_, by simp⟩
      rw [repRound2_outgoing_eq st1 y (D y) q (h1 y).1 (h1 y).2.2.2, List.mem_map]
      exact ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
    have hin_unique : ∀ p ∈ (repRound2 M Val).inbox st1 h,
        p = (y, RepMsg.scatter y k (chunkSlice (D y) (repReqCount q y) k)) := by
      intro p hp
      rw [MPCRound.inbox_eq_flatMap, List.mem_flatMap] at hp
      obtain ⟨y', _, hp'⟩ := hp
      rw [List.mem_map] at hp'
      obtain ⟨m, hm, rfl⟩ := hp'
      rw [List.mem_filter] at hm
      obtain ⟨hm_out, hm_eq⟩ := hm
      rw [repRound2_outgoing_eq st1 y' (D y') q (h1 y').1 (h1 y').2.2.2, List.mem_map] at hm_out
      obtain ⟨k', _, rfl⟩ := hm_out
      simp only [beq_iff_eq] at hm_eq
      have hval := congrArg Fin.val hm_eq
      obtain ⟨rfl, hk_eq⟩ := repHelper_injective q k'.isLt hk hval
      subst hk_eq
      rfl
    change (((repRound2 M Val).inbox st1 h).findSome? _) = _
    cases hin : (repRound2 M Val).inbox st1 h with
    | nil => rw [hin] at hin_mem; simp at hin_mem
    | cons p tl =>
      have hp := hin_unique p (hin ▸ List.mem_cons_self)
      subst hp
      simp
  -- Show Round 3 delivers every chunk `k < repReqCount q (q x)` to machine `x`.
  have h2_req : ∀ z, lookupReq (st2 z).reqTable = q := fun z => (h1 z).2.2.2
  have h2_tgt : (st2 x).target = q x := (h1 x).2.1
  set y := q x
  set r := repReqCount q y
  have hr_pos : 1 ≤ r := by
    have hx_mem : x ∈ repRequesters q y := by
      unfold repRequesters
      rw [List.mem_filter]
      exact ⟨List.mem_finRange x, by simp [y]⟩
    exact List.length_pos_of_mem hx_mem
  change (st3 x).result = D y
  have hpairs_mem : ∀ k (hk : k < r),
      (k, chunkSlice (D y) r k) ∈
        (((repRound3 M Val).inbox st2 x).filterMap fun p =>
          match p.2 with
          | RepMsg.deliver idx ch => some (idx, ch)
          | _ => none) := by
    intro k hk
    set h : Fin M := ⟨repHelperOffset q y + k, repHelperOffset_add_lt q y hk⟩
    rw [List.mem_filterMap]
    refine ⟨(h, RepMsg.deliver k (chunkSlice (D y) r k)), ?_, rfl⟩
    rw [MPCRound.inbox_eq_flatMap, List.mem_flatMap]
    refine ⟨h, List.mem_finRange h, ?_⟩
    rw [List.mem_map]
    refine ⟨(x, RepMsg.deliver k (chunkSlice (D y) r k)), ?_, rfl⟩
    rw [List.mem_filter]
    refine ⟨?_, by simp⟩
    rw [MPCRound.outgoing_eq]
    unfold repRound3
    dsimp only
    rw [h2_req h, h2_helper y k hk]
    dsimp only
    rw [List.mem_map]
    refine ⟨x, ?_, rfl⟩
    unfold repRequesters
    rw [List.mem_filter]
    exact ⟨List.mem_finRange x, by simp [y]⟩
  have hpairs_eq : ∀ p ∈ (((repRound3 M Val).inbox st2 x).filterMap fun p =>
      match p.2 with
      | RepMsg.deliver idx ch => some (idx, ch)
      | _ => none), p.2 = chunkSlice (D y) r p.1 := by
    intro p hp
    rw [List.mem_filterMap] at hp
    obtain ⟨⟨h, msg⟩, hmsg_in, hmatch⟩ := hp
    rw [MPCRound.inbox_eq_flatMap, List.mem_flatMap] at hmsg_in
    obtain ⟨h', _, hmsg_in'⟩ := hmsg_in
    rw [List.mem_map] at hmsg_in'
    obtain ⟨m, hm, hm_eq⟩ := hmsg_in'
    injection hm_eq with hh hmsg_eq
    subst hh; subst hmsg_eq
    rw [List.mem_filter] at hm
    obtain ⟨hm_out, hm_dst⟩ := hm
    rw [MPCRound.outgoing_eq] at hm_out
    unfold repRound3 at hm_out
    dsimp only at hm_out hm_dst
    rw [h2_req h'] at hm_out
    cases hchunk : (st2 h').heldChunk with
    | none => rw [hchunk] at hm_out; simp at hm_out
    | some val =>
      rcases val with ⟨y', k', ch'⟩
      rw [hchunk] at hm_out
      dsimp only at hm_out
      rw [List.mem_map] at hm_out
      obtain ⟨x', hx'_req, rfl⟩ := hm_out
      simp only [beq_iff_eq] at hm_dst
      subst hm_dst
      -- `x' ∈ repRequesters q y'` implies `q x' = y'`, so `y' = y`.
      unfold repRequesters at hx'_req
      rw [List.mem_filter] at hx'_req
      have hy' : y' = y := by
        have := beq_iff_eq.mp hx'_req.2
        exact this.symm
      subst hy'
      -- Also `h'` got `heldChunk` from Round 2, so `ch' = chunkSlice (D y) r k'`.
      have hch_eq : ch' = chunkSlice (D y) r k' := by
        change (((repRound2 M Val).inbox st1 h').findSome? _) = some (y, k', ch') at hchunk
        obtain ⟨qmsg, hqmem, hqval⟩ := List.exists_of_findSome?_eq_some hchunk
        rcases qmsg with ⟨src, smsg⟩
        cases smsg with
        | announce _ _ => simp at hqval
        | deliver _ _ => simp at hqval
        | scatter s kk cc =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hqval
          obtain ⟨rfl, rfl, rfl⟩ := hqval
          rw [MPCRound.inbox_eq_flatMap, List.mem_flatMap] at hqmem
          obtain ⟨z, _, hqm'⟩ := hqmem
          rw [List.mem_map] at hqm'
          obtain ⟨m2, hm2, hm2_eq⟩ := hqm'
          injection hm2_eq with hz hm2_msg
          subst hz
          rw [List.mem_filter] at hm2
          have hm2_o := hm2.1
          rw [repRound2_outgoing_eq st1 z (D z) q (h1 z).1 (h1 z).2.2.2, List.mem_map] at hm2_o
          obtain ⟨k2, _, hm2_k⟩ := hm2_o
          rw [← hm2_k] at hm2_msg
          injection hm2_msg with hs hk2 hch2
          subst hs; subst hk2; subst hch2
          rfl
      simp only [Option.some.injEq] at hmatch
      subst hmatch
      exact hch_eq
  have h2_r : repReqCount (lookupReq (st2 x).reqTable) (st2 x).target = r := by
    rw [h2_req x, h2_tgt]
  change ((List.range (repReqCount (lookupReq (st2 x).reqTable) (st2 x).target)).flatMap fun k =>
    match ((((repRound3 M Val).inbox st2 x).filterMap fun p =>
        match p.2 with
        | RepMsg.deliver idx ch => some (idx, ch)
        | _ => none).find? fun pk => pk.1 == k) with
    | some (_, ch) => ch
    | none => []) = D y
  rw [h2_r]
  rw [show (List.range r).flatMap (fun k =>
      match ((((repRound3 M Val).inbox st2 x).filterMap fun p =>
          match p.2 with
          | RepMsg.deliver idx ch => some (idx, ch)
          | _ => none).find? fun pk => pk.1 == k) with
      | some (_, ch) => ch
      | none => []) = (List.range r).flatMap (chunkSlice (D y) r) from by
    refine List.flatMap_congr fun k hk => ?_
    rw [List.mem_range] at hk
    set pairs := ((repRound3 M Val).inbox st2 x).filterMap fun p =>
      match p.2 with
      | RepMsg.deliver idx ch => some (idx, ch)
      | _ => none
    cases hf : pairs.find? (fun pk => pk.1 == k) with
    | none =>
      have hnone := List.find?_eq_none.mp hf (k, chunkSlice (D y) r k) (hpairs_mem k hk)
      simp at hnone
    | some pk =>
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      simp only [beq_iff_eq] at hpred
      have hch := hpairs_eq pk hmem
      rw [hpred] at hch
      exact hch]
  exact flatMap_chunkSlice (D y) hr_pos

/-- **Resource bounds of 3-round MPC Data Replication**: when every `D y` has length `≤ S_max`
and `M ≤ S_max`, `mpcDataReplication` runs in exactly `3` rounds, uses `≤ 6 * S_max + 10` words
of local memory per machine, `≤ M * (6 * S_max + 10)` total memory, and `≤ M * (25 * S_max + 24)`
total time. -/
theorem mpcDataReplication_resources {M S_max : ℕ} {Val : Type*}
    (D : Fin M → List Val) (q : Fin M → Fin M)
    (hD : ∀ y, (D y).length ≤ S_max) (hM : M ≤ S_max) :
    (mpcDataReplication M Val).numRounds = 3 ∧
      (mpcDataReplication M Val).maxLocalMem (D, q) ≤ 6 * S_max + 10 ∧
      (mpcDataReplication M Val).maxTotalMem (D, q) ≤ M * (6 * S_max + 10) ∧
      (mpcDataReplication M Val).totalTime (D, q) ≤ M * (25 * S_max + 24) := by
  have hrounds : (mpcDataReplication M Val).numRounds = 3 := rfl
  set st0 : Fin M → RepState M Val := fun z => ⟨D z, q z, [], none, []⟩
  set st1 := (repRound1 M Val).step st0
  set st2 := (repRound2 M Val).step st1
  set st3 := (repRound3 M Val).step st2
  have h1 : ∀ z, (st1 z).data = D z ∧ (st1 z).target = q z ∧
      (st1 z).reqTable.length = M ∧ lookupReq (st1 z).reqTable = q :=
    repRound1_lookupReq D q
  -- Bound states at each step.
  have hst0_w : ∀ z, repStateWords (st0 z) ≤ S_max + 2 := by
    intro z; unfold repStateWords st0; have := hD z; simp; omega
  have hst1_w : ∀ z, repStateWords (st1 z) ≤ 3 * S_max + 2 := by
    intro z
    have hz := h1 z
    unfold repStateWords
    have hD' := hD z
    have hch1 : (st1 z).heldChunk = none := rfl
    have hres1 : (st1 z).result = [] := rfl
    rw [hz.1, hz.2.2.1, hch1, hres1]
    simp only [List.length_nil]
    omega
  -- Round 1 sent & received words.
  have hr1_sent : ∀ x, (repRound1 M Val).sentWords repMsgWords st0 x = 2 * M := by
    intro x
    rw [MPCRound.sentWords_eq_sum, MPCRound.outgoing_eq]
    unfold repRound1 repMsgWords
    dsimp only
    rw [List.map_map]
    have hmap : ((List.finRange M).map fun _ => (2 : ℕ)) = List.replicate M 2 := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by simp, fun a ha => by rw [List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; rfl⟩
    change ((List.finRange M).map fun _ => (2 : ℕ)).sum = 2 * M
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
  have hr1_recv : ∀ y, (repRound1 M Val).recvWords repMsgWords st0 y = 2 * M := by
    intro y
    have hinbox_len : ((repRound1 M Val).inbox st0 y).length = M := by
      have := (h1 y).2.2.1
      -- Direct calculation of inbox length from Round 1.
      rw [MPCRound.inbox_eq_flatMap]
      simp_rw [MPCRound.outgoing_eq]
      unfold repRound1
      dsimp only
      have hfilt : ∀ x : Fin M,
          (((List.finRange M).map fun z => (z, (RepMsg.announce x (q x) : RepMsg M Val))).filter
            fun m => m.1 == y).length = 1 := by
        intro x
        rw [List.filter_map, List.length_map]
        have hsub : (List.finRange M).filter (fun z => z == y) = [y] := by
          have hnd := (List.nodup_finRange M).filter (fun z => z == y)
          have hmem : ∀ z, z ∈ (List.finRange M).filter (fun z => z == y) ↔ z = y := by
            intro z; simp
          cases h : (List.finRange M).filter (fun z => z == y) with
          | nil => have := (hmem y).mpr rfl; rw [h] at this; simp at this
          | cons a tl =>
            have ha : a = y := (hmem a).mp (h ▸ List.mem_cons_self)
            subst ha
            cases tl with
            | nil => rfl
            | cons b _ =>
              have hb : b = a := (hmem b).mp (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
              rw [h, List.nodup_cons] at hnd
              exact absurd (hb ▸ List.mem_cons_self) hnd.1
        change ((List.finRange M).filter fun z => z == y).length = 1
        rw [hsub]; rfl
      rw [List.length_flatMap]
      have hmap1 : ((List.finRange M).map fun x =>
          ((((List.finRange M).map fun z => (z, (RepMsg.announce x (q x) : RepMsg M Val))).filter
            fun m => m.1 == y).map fun m => (x, m.2)).length) = List.replicate M 1 := by
        apply List.eq_replicate_iff.mpr
        exact ⟨by simp, fun a ha => by
          rw [List.mem_map] at ha; obtain ⟨x, _, rfl⟩ := ha; rw [List.length_map, hfilt x]⟩
      change ((List.finRange M).map fun x =>
          ((((List.finRange M).map fun z => (z, (RepMsg.announce x (q x) : RepMsg M Val))).filter
            fun m => m.1 == y).map fun m => (x, m.2)).length).sum = M
      rw [hmap1, List.sum_replicate, smul_eq_mul, mul_one]
    rw [MPCRound.recvWords_eq_sum]
    have hall : ∀ p ∈ (repRound1 M Val).inbox st0 y, repMsgWords p.2 = 2 := by
      intro p hp
      rw [MPCRound.inbox_eq_flatMap, List.mem_flatMap] at hp
      obtain ⟨x, _, hx⟩ := hp
      rw [List.mem_map] at hx
      obtain ⟨m, hm, rfl⟩ := hx
      rw [List.mem_filter, MPCRound.outgoing_eq] at hm
      unfold repRound1 at hm
      rw [List.mem_map] at hm
      obtain ⟨⟨z, _, rfl⟩, _⟩ := hm
      rfl
    have hmap : (((repRound1 M Val).inbox st0 y).map fun m => repMsgWords m.2) =
        List.replicate M 2 := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by rw [List.length_map, hinbox_len], fun a ha => by
        rw [List.mem_map] at ha; obtain ⟨p, hp, rfl⟩ := ha; exact hall p hp⟩
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
  -- Round 2 sent & received words and `st2` size.
  have hr2_sent : ∀ y, (repRound2 M Val).sentWords repMsgWords st1 y ≤ 3 * S_max := by
    intro y
    rw [MPCRound.sentWords_eq_sum]
    rw [repRound2_outgoing_eq st1 y (D y) q (h1 y).1 (h1 y).2.2.2, List.map_map]
    set r := repReqCount q y
    have hr_le : r ≤ M := by
      have := sum_repReqCount q
      have hle : repReqCount q y ≤ ∑ z : Fin M, repReqCount q z :=
        Finset.single_le_sum (f := repReqCount q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
      omega
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · change ((List.finRange r).map fun k : Fin r =>
          2 + (chunkSlice (D y) r k.val).length).sum ≤ 3 * S_max
      rw [hr0]; simp
    · have hsum : ((List.finRange r).map fun k : Fin r =>
          2 + (chunkSlice (D y) r k.val).length).sum =
          2 * r + ((List.range r).map fun k => (chunkSlice (D y) r k).length).sum := by
        have hfin : (List.finRange r).map Fin.val = List.range r := List.map_coe_finRange_eq_range
        have h1' : ((List.finRange r).map fun k : Fin r =>
            2 + (chunkSlice (D y) r k.val).length).sum =
            ((List.range r).map fun k => 2 + (chunkSlice (D y) r k).length).sum := by
          rw [← hfin, List.map_map]; rfl
        rw [h1']
        have hadd : ∀ (t : ℕ) (g : ℕ → ℕ),
            ((List.range t).map fun k => 2 + g k).sum = 2 * t + ((List.range t).map g).sum := by
          intro t g
          induction t with
          | zero => simp
          | succ u ih =>
            rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append,
              ih]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            omega
        exact hadd r (fun k => (chunkSlice (D y) r k).length)
      change ((List.finRange r).map fun k : Fin r =>
        2 + (chunkSlice (D y) r k.val).length).sum ≤ 3 * S_max
      rw [hsum, sum_length_chunkSlice (D y) hrpos]
      have := hD y
      omega
  have hr2_inbox_le : ∀ h, ((repRound2 M Val).inbox st1 h).length ≤ 1 := by
    intro h
    have hexact : ∀ y : Fin M,
        (((repRound2 M Val).outgoing st1 y).filter fun m => m.1 == h).length =
          ((List.finRange (repReqCount q y)).filter fun k =>
            repHelperOffset q y + k.val == h.val).length := by
      intro y
      rw [repRound2_outgoing_eq st1 y (D y) q (h1 y).1 (h1 y).2.2.2,
        List.filter_map, List.length_map]
      congr 1
    have hlen_sum : ((repRound2 M Val).inbox st1 h).length =
        ∑ y : Fin M, ((List.finRange (repReqCount q y)).filter fun k =>
          repHelperOffset q y + k.val == h.val).length := by
      rw [MPCRound.inbox_eq_flatMap, List.length_flatMap, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [List.length_map, hexact y]
    rw [hlen_sum]
    have hsingle : ∀ y : Fin M,
        ((List.finRange (repReqCount q y)).filter fun k =>
          repHelperOffset q y + k.val == h.val).length ≤
        if ∃ k : Fin (repReqCount q y), repHelperOffset q y + k.val = h.val then 1 else 0 := by
      intro y
      split_ifs with hex
      · obtain ⟨k₀, hk₀⟩ := hex
        have hnd := (List.nodup_finRange (repReqCount q y)).filter
          (fun k => repHelperOffset q y + k.val == h.val)
        have hsub : ((List.finRange (repReqCount q y)).filter fun k =>
            repHelperOffset q y + k.val == h.val) ⊆ [k₀] := by
          intro k hk
          rw [List.mem_filter] at hk
          have heq : repHelperOffset q y + k.val = h.val := beq_iff_eq.mp hk.2
          have : k = k₀ := Fin.ext (by omega)
          simp [this]
        calc
          ((List.finRange (repReqCount q y)).filter fun k =>
              repHelperOffset q y + k.val == h.val).length
              ≤ (({k₀} : Finset (Fin (repReqCount q y)))).card := by
            rw [← List.toFinset_card_of_nodup hnd]
            refine Finset.card_le_card fun k hk => ?_
            rw [List.mem_toFinset] at hk
            simpa using hsub hk
          _ = 1 := Finset.card_singleton _
      · have hemp : ((List.finRange (repReqCount q y)).filter fun k =>
            repHelperOffset q y + k.val == h.val) = [] := by
          rw [List.filter_eq_nil_iff]
          intro k _ hEq
          exact hex ⟨k, beq_iff_eq.mp hEq⟩
        simp [hemp]
    refine (Finset.sum_le_sum fun y _ => hsingle y).trans ?_
    by_cases hexAll : ∃ y : Fin M, ∃ k : Fin (repReqCount q y), repHelperOffset q y + k.val = h.val
    · obtain ⟨y₀, k₀, hk₀⟩ := hexAll
      rw [Finset.sum_eq_single y₀]
      · split_ifs with hex
        · rfl
        · exact absurd ⟨k₀, hk₀⟩ hex
      · intro y _ hyne
        split_ifs with hex
        · obtain ⟨k, hk⟩ := hex
          exact absurd (repHelper_injective q k.isLt k₀.isLt (hk.trans hk₀.symm)).1 hyne
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ y₀) hnot
    · have hzero : ∑ y : Fin M,
          (if ∃ k : Fin (repReqCount q y),
            repHelperOffset q y + k.val = h.val then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        split_ifs with hex
        · exact absurd ⟨y, hex⟩ hexAll
        · rfl
      omega
  have hr2_msg_bound : ∀ h, ∀ p ∈ (repRound2 M Val).inbox st1 h,
      repMsgWords p.2 ≤ S_max + 2 := by
    intro h p hp
    rw [MPCRound.inbox_eq_flatMap, List.mem_flatMap] at hp
    obtain ⟨y, _, hy⟩ := hp
    rw [List.mem_map] at hy
    obtain ⟨m, hm, rfl⟩ := hy
    rw [List.mem_filter] at hm
    have hm_o := hm.1
    rw [repRound2_outgoing_eq st1 y (D y) q (h1 y).1 (h1 y).2.2.2, List.mem_map] at hm_o
    obtain ⟨k, _, rfl⟩ := hm_o
    unfold repMsgWords
    dsimp only
    have hch := length_chunkSlice_le (D y) (repReqCount q y) k.val
    have hDy := hD y
    have hdiv : ((D y).length + repReqCount q y - 1) / repReqCount q y ≤ (D y).length := by
      have hrpos : 1 ≤ repReqCount q y := by have := k.isLt; omega
      rcases Nat.eq_zero_or_pos (D y).length with h0 | hpos
      · rw [h0]; exact (Nat.div_eq_of_lt (by omega)).le
      · have hle : (D y).length + repReqCount q y ≤ repReqCount q y * (D y).length + 1 := by
          nlinarith
        exact Nat.div_le_of_le_mul (by omega)
    omega
  have hr2_recv : ∀ h, (repRound2 M Val).recvWords repMsgWords st1 h ≤ S_max + 2 := by
    intro h
    rw [MPCRound.recvWords_eq_sum]
    have hlen := hr2_inbox_le h
    cases hin : (repRound2 M Val).inbox st1 h with
    | nil => simp
    | cons p tl =>
      rw [hin, List.length_cons] at hlen
      have htl : tl = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst htl
      have hp := hr2_msg_bound h p (hin ▸ List.mem_cons_self)
      simpa using hp
  have hst2_chunk : ∀ h, match (st2 h).heldChunk with
      | none => True
      | some (y, k, ch) =>
        ch = chunkSlice (D y) (repReqCount q y) k ∧
        1 ≤ repReqCount q y ∧
        ch.length ≤ S_max ∧
        repHelperOffset q y + k = h.val ∧
        k < repReqCount q y := by
    intro h
    have hheld : (st2 h).heldChunk = (((repRound2 M Val).inbox st1 h).findSome? fun p =>
        match p.2 with
        | RepMsg.scatter src k ch => some (src, k, ch)
        | _ => none) := rfl
    rw [hheld]
    cases hf : (((repRound2 M Val).inbox st1 h).findSome? fun p =>
        match p.2 with
        | RepMsg.scatter src k ch => some (src, k, ch)
        | _ => none) with
    | none => trivial
    | some val =>
      rcases val with ⟨y, k, ch⟩
      obtain ⟨p, hpmem, hpval⟩ := List.exists_of_findSome?_eq_some hf
      rw [MPCRound.inbox_eq_flatMap, List.mem_flatMap] at hpmem
      obtain ⟨y', _, hy'⟩ := hpmem
      rw [List.mem_map] at hy'
      obtain ⟨m, hm, rfl⟩ := hy'
      rw [List.mem_filter] at hm
      obtain ⟨hm_o, hm_eq⟩ := hm
      rw [repRound2_outgoing_eq st1 y' (D y') q (h1 y').1 (h1 y').2.2.2, List.mem_map] at hm_o
      obtain ⟨k', _, rfl⟩ := hm_o
      simp only [Option.some.injEq, Prod.mk.injEq] at hpval
      obtain ⟨rfl, rfl, rfl⟩ := hpval
      have hrpos : 1 ≤ repReqCount q y' := by have := k'.isLt; omega
      have hch := length_chunkSlice_le (D y') (repReqCount q y') k'.val
      have hdiv : ((D y').length + repReqCount q y' - 1) / repReqCount q y' ≤ (D y').length := by
        rcases Nat.eq_zero_or_pos (D y').length with h0 | hpos
        · rw [h0]; exact (Nat.div_eq_of_lt (by omega)).le
        · have hle : (D y').length + repReqCount q y' ≤ repReqCount q y' * (D y').length + 1 := by
            nlinarith
          exact Nat.div_le_of_le_mul (by omega)
      have hDy := hD y'
      exact ⟨rfl, hrpos, by omega, congrArg Fin.val (beq_iff_eq.mp hm_eq), k'.isLt⟩
  have hst2_w : ∀ z, repStateWords (st2 z) ≤ 4 * S_max + 4 := by
    intro z
    have hz1 := h1 z
    have hch := hst2_chunk z
    have hDz := hD z
    unfold repStateWords
    have hdata : (st2 z).data = D z := hz1.1
    have hreq : (st2 z).reqTable.length = M := hz1.2.2.1
    have hres : (st2 z).result = [] := rfl
    rw [hdata, hreq, hres]
    cases hc : (st2 z).heldChunk with
    | none => simp; omega
    | some val =>
      rcases val with ⟨y, k, ch⟩
      rw [hc] at hch
      have hcl := hch.2.2.1
      simp; omega
  have hreq2 : ∀ z, lookupReq (st2 z).reqTable = q := fun z => (h1 z).2.2.2
  have htgt2 : ∀ z, (st2 z).target = q z := fun z => (h1 z).2.1
  -- Round 3 sent & received words and `st3` size.
  have hr3_sent : ∀ h, (repRound3 M Val).sentWords repMsgWords st2 h ≤ 3 * S_max := by
    intro h
    rw [MPCRound.sentWords_eq_sum, MPCRound.outgoing_eq]
    unfold repRound3
    dsimp only
    rw [hreq2 h]
    have hch := hst2_chunk h
    cases hc : (st2 h).heldChunk with
    | none => simp
    | some val =>
      rcases val with ⟨y, k, ch⟩
      rw [hc] at hch
      obtain ⟨rfl, hrpos, _, _, _⟩ := hch
      dsimp only
      rw [List.map_map]
      have hconst : ((repRequesters q y).map fun _ =>
          1 + (chunkSlice (D y) (repReqCount q y) k).length).sum =
          repReqCount q y * (1 + (chunkSlice (D y) (repReqCount q y) k).length) := by
        have hgen : ∀ (l : List (Fin M)) (c : ℕ), (l.map fun _ => c).sum = l.length * c := by
          intro l c
          induction l with
          | nil => simp
          | cons _ tl ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
            ring
        exact hgen (repRequesters q y) _
      change ((repRequesters q y).map fun _ =>
          1 + (chunkSlice (D y) (repReqCount q y) k).length).sum ≤ 3 * S_max
      rw [hconst, mul_add, mul_one]
      have hmul := mul_length_chunkSlice_le (D y) hrpos k
      have hr_le : repReqCount q y ≤ M := by
        have := sum_repReqCount q
        have hle : repReqCount q y ≤ ∑ z : Fin M, repReqCount q z :=
          Finset.single_le_sum (f := repReqCount q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
        omega
      have hDy := hD y
      omega
  have hr3_recv : ∀ x, (repRound3 M Val).recvWords repMsgWords st2 x ≤ 2 * S_max ∧
      ((repRound3 M Val).inbox st2 x).length ≤ M := by
    intro x
    set y := q x
    set r := repReqCount q y
    have hcontrib : ∀ h : Fin M,
        (((repRound3 M Val).outgoing st2 h).filter fun m => m.1 == x).length ≤ 1 ∧
        ((((repRound3 M Val).outgoing st2 h).filter fun m => m.1 == x).map
            fun m => repMsgWords m.2).sum ≤
          match (st2 h).heldChunk with
          | some (y', k', ch') => if y' = y then 1 + ch'.length else 0
          | none => 0 := by
      intro h
      rw [MPCRound.outgoing_eq]
      unfold repRound3
      dsimp only
      rw [hreq2 h]
      cases hc : (st2 h).heldChunk with
      | none => simp
      | some val =>
        rcases val with ⟨y', k', ch'⟩
        dsimp only
        rw [List.filter_map, List.map_map]
        have hcomp : ((fun m : Fin M × RepMsg M Val => m.1 == x) ∘
            fun z : Fin M => (z, RepMsg.deliver k' ch')) = fun z => z == x := rfl
        rw [hcomp]
        have hnd : ((repRequesters q y').filter fun z => z == x).Nodup :=
          ((List.nodup_finRange M).filter _).filter _
        by_cases hy' : y' = y
        · subst hy'
          have hsub : ((repRequesters q y).filter fun z => z == x) ⊆ [x] := by
            intro z hz
            rw [List.mem_filter] at hz
            simp [beq_iff_eq.mp hz.2]
          have hlen1 : ((repRequesters q y).filter fun z => z == x).length ≤ 1 := by
            rw [← List.toFinset_card_of_nodup hnd]
            calc
              ((repRequesters q y).filter fun z => z == x).toFinset.card
                  ≤ ({x} : Finset (Fin M)).card := Finset.card_le_card fun z hz => by
                rw [List.mem_toFinset] at hz; simpa using hsub hz
              _ = 1 := Finset.card_singleton x
          refine ⟨by rw [List.length_map]; exact hlen1, ?_⟩
          simp only [↓reduceIte]
          cases hf : (repRequesters q y).filter fun z => z == x with
          | nil => simp
          | cons a tl =>
            rw [hf, List.length_cons] at hlen1
            have htl : tl = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst htl
            simp [repMsgWords]
        · have hemp : ((repRequesters q y').filter fun z => z == x) = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz hzx
            have hz_eq : z = x := beq_iff_eq.mp hzx
            subst hz_eq
            unfold repRequesters at hz
            rw [List.mem_filter] at hz
            exact hy' (beq_iff_eq.mp hz.2).symm
          rw [hemp]
          simp [hy']
    have hinbox_len : ((repRound3 M Val).inbox st2 x).length ≤ M := by
      rw [MPCRound.inbox_eq_flatMap, List.length_flatMap, ← Fin.sum_univ_def]
      calc
        ∑ h : Fin M, ((((repRound3 M Val).outgoing st2 h).filter fun m => m.1 == x).map
            fun m => (h, m.2)).length
            ≤ ∑ _h : Fin M, 1 := Finset.sum_le_sum fun h _ => by
              rw [List.length_map]; exact (hcontrib h).1
        _ = M := by simp
    refine ⟨?_, hinbox_len⟩
    have hsum_flatMap : ∀ (l : List (Fin M)) (f : Fin M → List ℕ),
        (l.flatMap f).sum = (l.map fun z => (f z).sum).sum := by
      intro l f
      induction l with
      | nil => rfl
      | cons a tl ih => simp [List.sum_append, ih]
    rw [MPCRound.recvWords_eq_sum, MPCRound.inbox_eq_flatMap]
    rw [List.map_flatMap, hsum_flatMap, ← Fin.sum_univ_def]
    have hsum1 :
        ∑ h : Fin M, ((((repRound3 M Val).outgoing st2 h).filter fun m => m.1 == x).map
            fun m => repMsgWords (h, m.2).2).sum ≤
          ∑ h : Fin M,
            match (st2 h).heldChunk with
            | some (y', _, ch') => if y' = y then 1 + ch'.length else 0
            | none => 0 := by
      refine Finset.sum_le_sum fun h _ => ?_
      have hc := (hcontrib h).2
      simpa only [List.map_map] using hc
    have hsum2 :
        (∑ h : Fin M,
            match (st2 h).heldChunk with
            | some (y', _, ch') => if y' = y then 1 + ch'.length else 0
            | none => 0) ≤ r + (D y).length := by
      set f : Fin r → Fin M :=
        fun k => ⟨repHelperOffset q y + k.val, repHelperOffset_add_lt q y k.isLt⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        exact Fin.ext (by have := congrArg Fin.val hab; dsimp [f] at this; omega)
      have hterm : ∀ h : Fin M,
          (match (st2 h).heldChunk with
            | some (y', _, ch') => if y' = y then 1 + ch'.length else 0
            | none => 0) ≤
          if hmem : ∃ k : Fin r, f k = h then
            1 + (chunkSlice (D y) r hmem.choose.val).length
          else 0 := by
        intro h
        have hch := hst2_chunk h
        cases hc : (st2 h).heldChunk with
        | none => simp
        | some val =>
          rcases val with ⟨y', k', ch'⟩
          rw [hc] at hch
          by_cases hy' : y' = y
          · subst hy'
            obtain ⟨rfl, _, _, hoff, hklt⟩ := hch
            have hex : ∃ k : Fin r, f k = h := ⟨⟨k', hklt⟩, Fin.ext hoff⟩
            simp only [↓reduceIte, hex, ↓reduceDIte]
            have hkeq : hex.choose = ⟨k', hklt⟩ :=
              hf_inj (hex.choose_spec.trans (Fin.ext hoff).symm)
            rw [hkeq]
          · simp [hy']
      refine (Finset.sum_le_sum fun h _ => hterm h).trans ?_
      have himg : (∑ h : Fin M,
            if hmem : ∃ k : Fin r, f k = h then
              1 + (chunkSlice (D y) r hmem.choose.val).length
            else 0) =
          ∑ k : Fin r, (1 + (chunkSlice (D y) r k.val).length) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
        · rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hex : ∃ k' : Fin r, f k' = f k := ⟨k, rfl⟩
          simp only [hex, ↓reduceDIte, hf_inj hex.choose_spec]
        · intro h _ hnot
          split_ifs with hex
          · obtain ⟨k, rfl⟩ := hex
            exact absurd (Finset.mem_image_of_mem f (Finset.mem_univ k)) hnot
          · rfl
      rw [himg]
      have hrpos : 1 ≤ r := by
        have hx_mem : x ∈ repRequesters q y := by
          unfold repRequesters; rw [List.mem_filter]; exact ⟨List.mem_finRange x, by simp [y]⟩
        exact List.length_pos_of_mem hx_mem
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
      have hchunk_sum : ∑ k : Fin r, (chunkSlice (D y) r k.val).length = (D y).length := by
        rw [Fin.sum_univ_def]
        have hmap_eq : ((List.finRange r).map fun k : Fin r => (chunkSlice (D y) r k.val).length) =
            (List.range r).map fun k => (chunkSlice (D y) r k).length := by
          rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl
        rw [hmap_eq, sum_length_chunkSlice (D y) hrpos]
      rw [hchunk_sum]
    have hr_le : r ≤ M := by
      have := sum_repReqCount q
      have hle : r ≤ ∑ z : Fin M, repReqCount q z :=
        Finset.single_le_sum (f := repReqCount q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
      omega
    have hDy := hD y
    have hfin := hsum1.trans hsum2
    have hgoal_eq : (∑ h : Fin M,
        ((((((repRound3 M Val).outgoing st2 h).filter fun m => m.1 == x).map
            fun m => (h, m.2)).map fun m => repMsgWords m.2).sum)) =
        ∑ h : Fin M, ((((repRound3 M Val).outgoing st2 h).filter fun m => m.1 == x).map
            fun m => repMsgWords (h, m.2).2).sum := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [List.map_map]
      rfl
    rw [hgoal_eq]
    exact hfin.trans (by omega)
  have hst3_res : ∀ x, (st3 x).result = D (q x) := fun x =>
    congrFun (mpcDataReplication_correct D q) x
  have hst3_w : ∀ x, repStateWords (st3 x) ≤ 5 * S_max + 4 := by
    intro x
    have h2w := hst2_w x
    have hres := hst3_res x
    have hDq := hD (q x)
    unfold repStateWords at h2w ⊢
    have hdata : (st3 x).data = (st2 x).data := rfl
    have hreq : (st3 x).reqTable = (st2 x).reqTable := rfl
    have hch : (st3 x).heldChunk = (st2 x).heldChunk := rfl
    have hres2 : (st2 x).result = [] := rfl
    rw [hdata, hreq, hch, hres]
    rw [hres2] at h2w
    simp only [List.length_nil] at h2w
    omega
  -- Combine local memory bounds across all 3 rounds.
  have hlocal : (mpcDataReplication M Val).maxLocalMem (D, q) ≤ 6 * S_max + 10 := by
    rw [MPCProtocol.maxLocalMem_eq]
    have hinit_eq : (mpcDataReplication M Val).init (D, q) = st0 := rfl
    rw [hinit_eq, mpcDataReplication_stateWords, mpcDataReplication_msgWords,
      mpcDataReplication_rounds]
    refine maxLocalMemRounds_cons_le _ _ _ _ _ (fun x => ?_)
      (maxLocalMemRounds_cons_le _ _ _ _ _ (fun x => ?_)
        (maxLocalMemRounds_cons_le _ _ _ _ _ (fun x => ?_)
          (maxLocalMemRounds_nil_le _ _ _ fun x => ?_)))
    · have h0 := hst0_w x
      have h1w : repStateWords ((repRound1 M Val).step st0 x) ≤ 3 * S_max + 2 := hst1_w x
      have hs := hr1_sent x
      have hr := hr1_recv x
      have hmid : ((repRound1 M Val).localStep x (st0 x)).1 = st0 x := rfl
      exact MPCRound.localMem_le (by omega) (by rw [hmid]; omega) (by omega) (by omega) (by omega)
    · have h1w : repStateWords ((repRound1 M Val).step st0 x) ≤ 3 * S_max + 2 := hst1_w x
      have h2w : repStateWords ((repRound2 M Val).step ((repRound1 M Val).step st0) x) ≤
          4 * S_max + 4 := hst2_w x
      have hs : (repRound2 M Val).sentWords repMsgWords ((repRound1 M Val).step st0) x ≤
          3 * S_max := hr2_sent x
      have hr : (repRound2 M Val).recvWords repMsgWords ((repRound1 M Val).step st0) x ≤
          S_max + 2 := hr2_recv x
      have hmid : ((repRound2 M Val).localStep x (st1 x)).1 = (repRound1 M Val).step st0 x := rfl
      exact MPCRound.localMem_le (by omega) (by rw [hmid]; omega) (by omega) (by omega) (by omega)
    · have h2w : repStateWords ((repRound2 M Val).step ((repRound1 M Val).step st0) x) ≤
          4 * S_max + 4 := hst2_w x
      have h3w : repStateWords ((repRound3 M Val).step
          ((repRound2 M Val).step ((repRound1 M Val).step st0)) x) ≤ 5 * S_max + 4 := hst3_w x
      have hs : (repRound3 M Val).sentWords repMsgWords
          ((repRound2 M Val).step ((repRound1 M Val).step st0)) x ≤ 3 * S_max := hr3_sent x
      have hr : (repRound3 M Val).recvWords repMsgWords
          ((repRound2 M Val).step ((repRound1 M Val).step st0)) x ≤ 2 * S_max := (hr3_recv x).1
      have hmid : ((repRound3 M Val).localStep x (st2 x)).1 =
          (repRound2 M Val).step ((repRound1 M Val).step st0) x := rfl
      exact MPCRound.localMem_le (by omega) (by rw [hmid]; omega) (by omega) (by omega) (by omega)
    · exact (hst3_w x).trans (by omega)
  have htotMem : (mpcDataReplication M Val).maxTotalMem (D, q) ≤ M * (6 * S_max + 10) :=
    maxTotalMemRounds_le_mul_maxLocalMemRounds _ _ _ _ hlocal
  -- Bound total time across all 3 rounds + initial input loading.
  have htotTime : (mpcDataReplication M Val).totalTime (D, q) ≤ M * (25 * S_max + 24) := by
    rw [MPCProtocol.totalTime_eq]
    have hinit_eq : (mpcDataReplication M Val).init (D, q) = st0 := rfl
    rw [hinit_eq, mpcDataReplication_stateWords, mpcDataReplication_msgWords,
      mpcDataReplication_rounds]
    simp only [totalWorkRounds_cons, totalWorkRounds_nil]
    have hinit : ∑ x : Fin M, repStateWords (st0 x) ≤ M * (S_max + 2) := by
      calc
        ∑ x : Fin M, repStateWords (st0 x) ≤ ∑ _x : Fin M, (S_max + 2) :=
          Finset.sum_le_sum fun x _ => hst0_w x
        _ = M * (S_max + 2) := by simp
    have hw1 :
        ∑ x : Fin M, (repRound1 M Val).localWork repMsgWords st0 x ≤ M * (6 * S_max + 2) := by
      calc
        ∑ x : Fin M, (repRound1 M Val).localWork repMsgWords st0 x
            ≤ ∑ _x : Fin M, (6 * S_max + 2) := Finset.sum_le_sum fun x _ => by
              rw [MPCRound.localWork_eq]
              have hs := hr1_sent x
              have hr := hr1_recv x
              have hlen_in : ((repRound1 M Val).inbox st0 x).length ≤ M := by
                have h2m := hr1_recv x
                have : ((repRound1 M Val).inbox st0 x).length * 2 ≤
                    (repRound1 M Val).recvWords repMsgWords st0 x := by
                  rw [MPCRound.recvWords_eq_sum]
                  have hall : ∀ p ∈ (repRound1 M Val).inbox st0 x, 2 ≤ repMsgWords p.2 := by
                    intro p hp
                    rw [MPCRound.inbox_eq_flatMap, List.mem_flatMap] at hp
                    obtain ⟨z, _, hz⟩ := hp
                    rw [List.mem_map] at hz; obtain ⟨m, hm, rfl⟩ := hz
                    rw [List.mem_filter, MPCRound.outgoing_eq] at hm
                    unfold repRound1 at hm
                    rw [List.mem_map] at hm
                    obtain ⟨⟨_, _, rfl⟩, _⟩ := hm; exact le_rfl
                  generalize (repRound1 M Val).inbox st0 x = l at hall ⊢
                  induction l with
                  | nil => simp
                  | cons a tl ih =>
                    have h1' := hall a List.mem_cons_self
                    have h2' := ih fun p hp => hall p (List.mem_cons_of_mem _ hp)
                    simp only [List.length_cons, List.map_cons, List.sum_cons]
                    omega
                omega
              change (M + 1) + (((repRound1 M Val).inbox st0 x).length + 1) +
                (repRound1 M Val).sentWords repMsgWords st0 x +
                (repRound1 M Val).recvWords repMsgWords st0 x ≤ 6 * S_max + 2
              omega
        _ = M * (6 * S_max + 2) := by simp
    have hw2 :
        ∑ x : Fin M, (repRound2 M Val).localWork repMsgWords st1 x ≤ M * (7 * S_max + 5) := by
      calc
        ∑ x : Fin M, (repRound2 M Val).localWork repMsgWords st1 x
            ≤ ∑ _x : Fin M, (7 * S_max + 5) := Finset.sum_le_sum fun x _ => by
              rw [MPCRound.localWork_eq]
              have hs := hr2_sent x
              have hr := hr2_recv x
              have hin := hr2_inbox_le x
              have hDx := hD x
              have hrx : repReqCount q x ≤ M := by
                have := sum_repReqCount q
                have hle : repReqCount q x ≤ ∑ z : Fin M, repReqCount q z :=
                  Finset.single_le_sum (f := repReqCount q) (fun _ _ => Nat.zero_le _)
                    (Finset.mem_univ x)
                omega
              change ((st1 x).data.length + repReqCount (lookupReq (st1 x).reqTable) x + M + 1) +
                (((repRound2 M Val).inbox st1 x).length + 1) +
                (repRound2 M Val).sentWords repMsgWords st1 x +
                (repRound2 M Val).recvWords repMsgWords st1 x ≤ 7 * S_max + 5
              rw [(h1 x).1, (h1 x).2.2.2]
              omega
        _ = M * (7 * S_max + 5) := by simp
    have hw3 :
        ∑ x : Fin M, (repRound3 M Val).localWork repMsgWords st2 x ≤ M * (11 * S_max + 15) := by
      calc
        ∑ x : Fin M, (repRound3 M Val).localWork repMsgWords st2 x
            ≤ ∑ _x : Fin M, (11 * S_max + 15) := Finset.sum_le_sum fun x _ => by
              rw [MPCRound.localWork_eq]
              have hs := hr3_sent x
              have hr := (hr3_recv x).1
              have hin := (hr3_recv x).2
              have hcomp1 : ((repRound3 M Val).localStep x (st2 x)).2.2 ≤ 3 * S_max + 1 := by
                unfold repRound3
                dsimp only
                rw [hreq2 x]
                have hch := hst2_chunk x
                cases hc : (st2 x).heldChunk with
                | none => simp
                | some val =>
                  rcases val with ⟨y, k, ch⟩
                  rw [hc] at hch
                  obtain ⟨rfl, hrpos, _, _, _⟩ := hch
                  dsimp only
                  have hmul := mul_length_chunkSlice_le (D y) hrpos k
                  have hr_le : repReqCount q y ≤ M := by
                    have := sum_repReqCount q
                    have hle : repReqCount q y ≤ ∑ z : Fin M, repReqCount q z :=
                      Finset.single_le_sum (f := repReqCount q) (fun _ _ => Nat.zero_le _)
                        (Finset.mem_univ y)
                    omega
                  have hDy := hD y
                  have hlen_eq : (repRequesters q y).length = repReqCount q y := rfl
                  rw [hlen_eq, mul_add, mul_one]
                  omega
              have hcomp2 : ((repRound3 M Val).recvStep x
                  ((repRound3 M Val).localStep x (st2 x)).1
                  ((repRound3 M Val).inbox st2 x)).2 ≤ 3 * S_max + 1 := by
                have hres := hst3_res x
                have hDq := hD (q x)
                have hr_le : repReqCount q (q x) ≤ M := by
                  have := sum_repReqCount q
                  have hle : repReqCount q (q x) ≤ ∑ z : Fin M, repReqCount q z :=
                    Finset.single_le_sum (f := repReqCount q) (fun _ _ => Nat.zero_le _)
                      (Finset.mem_univ (q x))
                  omega
                change (st3 x).result.length +
                  repReqCount (lookupReq (st2 x).reqTable) (st2 x).target +
                  ((repRound3 M Val).inbox st2 x).length + 1 ≤ 3 * S_max + 1
                rw [hres, hreq2 x, htgt2 x]
                omega
              omega
        _ = M * (11 * S_max + 15) := by simp
    have hsum_all :
        M * (S_max + 2) + (M * (6 * S_max + 2) + (M * (7 * S_max + 5) + M * (11 * S_max + 15))) =
          M * (25 * S_max + 24) := by ring
    change (∑ x : Fin M, repStateWords (st0 x)) +
      ((∑ x : Fin M, (repRound1 M Val).localWork repMsgWords st0 x) +
        ((∑ x : Fin M, (repRound2 M Val).localWork repMsgWords st1 x) +
          ((∑ x : Fin M, (repRound3 M Val).localWork repMsgWords st2 x) + 0))) ≤
      M * (25 * S_max + 24)
    omega
  exact ⟨hrounds, hlocal, htotMem, htotTime⟩


end Papers.arxiv_2511_13014
