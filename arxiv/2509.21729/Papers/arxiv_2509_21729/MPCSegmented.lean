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

public import Papers.arxiv_2509_21729.MPCModel
public import Papers.arxiv_2509_21729.MPCTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MPC Monoids, Record Codecs, Segmented Broadcast, and Segmented Reduction

This module provides reusable deterministic MPC monoids and `2 * H`-round segmented primitives
built on `mpcTreeAllReduce`:

* `BoundedWords`, `boundedWordsMonoid`: length-bounded word lists under truncated concatenation.
* `vecAddMonoid`: coordinate-wise natural-number vector addition of dimension `B`.
* `lastKeyValMonoid`: rightmost keyed bounded-width value for segmented broadcast.
* `SegVal`, `segOp`, `segMonoid`: unconditionally associative segmented lifting of any
  `MPCMonoid M W`.
* `encKeyRecs`, `decKeyRecs`, `carryRecsCodec`: canonical word encoding of `(carry, recs)` states.
* `mpcSegBroadcast` + `mpcSegBroadcast_spec` + `scanKeyBroadcast_exact`.
* `mpcSegReduceWithSentinels` + `mpcSegReduceWithSentinels_spec` + `segReduce_sentinel_exact`.
-/

namespace Papers.arxiv_2509_21729

public section

section Monoids

/-- Length-bounded word list of at most `d` natural-number words. -/
@[ext]
structure BoundedWords (d : ℕ) where
  /-- Underlying word list. -/
  words : List ℕ
  /-- Upper bound on the number of words. -/
  length_le : words.length ≤ d

/-- Associative monoid of length-bounded word lists under truncated concatenation. -/
def boundedWordsMonoid (d : ℕ) : MPCMonoid (BoundedWords d) d where
  one := ⟨[], Nat.zero_le d⟩
  op a b := ⟨(a.words ++ b.words).take d, List.length_take_le d _⟩
  one_op a := by
    apply BoundedWords.ext
    simpa using List.take_of_length_le a.length_le
  op_one a := by
    apply BoundedWords.ext
    simpa using List.take_of_length_le a.length_le
  op_assoc a b c := by
    apply BoundedWords.ext
    dsimp only
    have hL : ((a.words ++ b.words).take d ++ c.words).take d =
        ((a.words ++ b.words) ++ c.words).take d := by
      rw [List.take_append, List.take_take, List.length_take, Nat.min_self]
      have hsub : d - min d (a.words ++ b.words).length = d - (a.words ++ b.words).length := by
        omega
      rw [hsub, ← List.take_append]
    have hR : (a.words ++ (b.words ++ c.words).take d).take d =
        (a.words ++ (b.words ++ c.words)).take d := by
      rw [List.take_append, List.take_take]
      have hmin : min (d - a.words.length) d = d - a.words.length := by omega
      rw [hmin, ← List.take_append]
    rw [hL, hR, List.append_assoc]
  codec :=
    { encode := fun x ↦ x.words
      decode := fun l ↦ ⟨l.take d, List.length_take_le d l⟩
      left_inv := fun x ↦ BoundedWords.ext (List.take_of_length_le x.length_le) }
  width_le x := x.length_le

/-- Coordinate-wise natural-number vector addition monoid of dimension `B`. -/
def vecAddMonoid (B : ℕ) : MPCMonoid (Fin B → ℕ) B where
  one := fun _ ↦ 0
  op a b := fun i ↦ a i + b i
  one_op a := by funext i; exact Nat.zero_add (a i)
  op_one a := by funext i; exact Nat.add_zero (a i)
  op_assoc a b c := by funext i; exact Nat.add_assoc (a i) (b i) (c i)
  codec :=
    { encode := fun v ↦ (List.finRange B).map v
      decode := fun l i ↦ l.getD i.val 0
      left_inv := fun v ↦ by
        funext i
        have hlt : i.val < ((List.finRange B).map v).length := by simp [i.isLt]
        simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some,
          List.getElem_map, List.getElem_finRange]
        rfl }
  width_le v := by simp

/-- Identity coordinate of `vecAddMonoid`. -/
theorem vecAddMonoid_one (B : ℕ) (j : Fin B) : (vecAddMonoid B).one j = 0 := by rfl

/-- Operation coordinate of `vecAddMonoid`. -/
theorem vecAddMonoid_op (B : ℕ) (a b : Fin B → ℕ) (j : Fin B) :
    (vecAddMonoid B).op a b j = a j + b j := by rfl

/-- Coordinate-wise equality for `blockFold` under `vecAddMonoid`. -/
theorem blockFold_vecAddMonoid {N B : ℕ} (val : Fin N → Fin B → ℕ) (a b : ℕ) (j : Fin B) :
    blockFold (vecAddMonoid B) val a b j =
      ((List.finRange N).filter fun p ↦ decide (a ≤ p.val ∧ p.val < b)).foldl
        (fun acc p ↦ acc + val p j) 0 := by
  rw [blockFold_eq_foldl_filter]
  have hgen : ∀ (l : List (Fin N)) (acc : Fin B → ℕ),
      (l.foldl (fun acc p ↦ (vecAddMonoid B).op acc (val p)) acc) j =
      l.foldl (fun s p ↦ s + val p j) (acc j) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro acc
      simp only [List.foldl_cons, ih]
      rfl
  exact hgen _ _

/-- Monoid retaining the rightmost keyed bounded-width value, used for segmented broadcast. -/
def lastKeyValMonoid (W : ℕ) : MPCMonoid (Option (ℕ × BoundedWords W)) (W + 2) where
  one := none
  op a b := match b with | none => a | some y => some y
  one_op a := by cases a <;> rfl
  op_one a := rfl
  op_assoc a b c := by cases c <;> rfl
  codec :=
    { encode := fun
        | none => []
        | some (k, v) => 1 :: k :: v.words
      decode := fun
        | 1 :: k :: rest => some (k, ⟨rest.take W, List.length_take_le W rest⟩)
        | _ => none
      left_inv := fun
        | none => rfl
        | some (k, v) => by
            simp only [Option.some.injEq, Prod.mk.injEq, true_and]
            exact BoundedWords.ext (List.take_of_length_le v.length_le) }
  width_le x := by
    cases x with
    | none => simp
    | some kv => simp only [List.length_cons]; have := kv.2.length_le; omega

/-- Segmented monoid summary across a contiguous block of key-tagged elements. -/
inductive SegVal (M : Type*) where
  /-- Empty segment (identity element). -/
  | empty
  /-- Homogeneous segment whose records all share `key` with total aggregate `val`. -/
  | single (key : ℕ) (val : M)
  /-- Multi-key segment starting with `(firstKey, firstVal)` and ending with
  `(lastKey, lastVal)`. -/
  | multi (firstKey : ℕ) (firstVal : M) (lastKey : ℕ) (lastVal : M)

/-- Associative composition of segmented monoid summaries. -/
def segOp {M : Type*} {W : ℕ} (mon : MPCMonoid M W) : SegVal M → SegVal M → SegVal M
  | .empty, y => y
  | x, .empty => x
  | .single k₁ v₁, .single k₂ v₂ =>
      if k₁ = k₂ then .single k₁ (mon.op v₁ v₂) else .multi k₁ v₁ k₂ v₂
  | .single k₁ v₁, .multi kL vL kR vR =>
      if k₁ = kL then .multi k₁ (mon.op v₁ vL) kR vR else .multi k₁ v₁ kR vR
  | .multi kL vL kR vR, .single k₂ v₂ =>
      if kR = k₂ then .multi kL vL kR (mon.op vR v₂) else .multi kL vL k₂ v₂
  | .multi kL₁ vL₁ _ _, .multi _ _ kR₂ vR₂ => .multi kL₁ vL₁ kR₂ vR₂

/-- Generic segmented aggregation monoid lifted from any base `MPCMonoid M W`. -/
def segMonoid {M : Type*} {W : ℕ} (mon : MPCMonoid M W) :
    MPCMonoid (SegVal M) (2 * W + 4) where
  one := .empty
  op := segOp mon
  one_op x := by cases x <;> rfl
  op_one x := by cases x <;> rfl
  op_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp only [segOp]
    all_goals split_ifs <;> simp_all [mon.op_assoc]
  codec :=
    { encode := fun
        | .empty => [0]
        | .single k v => 1 :: k :: mon.codec.encode v
        | .multi k₁ v₁ k₂ v₂ =>
            2 :: k₁ :: k₂ :: encPair (mon.codec.encode v₁) (mon.codec.encode v₂)
      decode := fun
        | 1 :: k :: rest => .single k (mon.codec.decode rest)
        | 2 :: k₁ :: k₂ :: rest =>
            let p := decPair rest
            .multi k₁ (mon.codec.decode p.1) k₂ (mon.codec.decode p.2)
        | _ => .empty
      left_inv := fun
        | .empty => rfl
        | .single k v => by simp [mon.codec.left_inv]
        | .multi k₁ v₁ k₂ v₂ => by simp [decPair_encPair, mon.codec.left_inv] }
  width_le x := by
    cases x with
    | empty => simp
    | single k v =>
      simp only [List.length_cons]
      have := mon.width_le v; omega
    | multi k₁ v₁ k₂ v₂ =>
      simp only [List.length_cons, encPair_length]
      have h1 := mon.width_le v₁; have h2 := mon.width_le v₂; omega

/-- Last-key/value projection of a `SegVal M` (returns `none` iff `.empty`). -/
def SegVal.lastPair {M : Type*} : SegVal M → Option (ℕ × M)
  | .empty => none
  | .single k v => some (k, v)
  | .multi _ _ k v => some (k, v)

/-- Folding a list of `(key, val)` pairs into `segMonoid mon` recovers the rightmost key and its
exact aggregate over the maximal suffix of identical keys. -/
theorem segOp_lastPair {M : Type*} {W : ℕ} (mon : MPCMonoid M W) (x : SegVal M) (k : ℕ) (v : M) :
    (segOp mon x (.single k v)).lastPair =
      match x.lastPair with
      | some (k', v') => some (k, if k' = k then mon.op v' v else v)
      | none => some (k, v) := by
  cases x with
  | empty => rfl
  | single k₁ v₁ =>
    simp only [segOp, SegVal.lastPair]
    split_ifs with h
    · subst h; rfl
    · rfl
  | multi kL vL kR vR =>
    simp only [segOp, SegVal.lastPair]
    split_ifs with h
    · subst h; rfl
    · rfl

/-- `segMonoid`'s identity is `SegVal.empty`. -/
theorem segMonoid_one {M : Type*} {W : ℕ} (mon : MPCMonoid M W) :
    (segMonoid mon).one = .empty := by rfl

/-- `segMonoid`'s binary operation is `segOp mon`. -/
theorem segMonoid_op {M : Type*} {W : ℕ} (mon : MPCMonoid M W) (a b : SegVal M) :
    (segMonoid mon).op a b = segOp mon a b := by rfl

/-- `SegVal.lastPair` of `.empty` is `none`. -/
theorem SegVal.lastPair_empty {M : Type*} : (SegVal.empty : SegVal M).lastPair = none := by rfl

/-- `SegVal.lastPair` of `.single k v` is `some (k, v)`. -/
theorem SegVal.lastPair_single {M : Type*} (k : ℕ) (v : M) :
    (SegVal.single k v).lastPair = some (k, v) := by rfl

end Monoids

section RecordEncoding

/-- Encode a list of `(key, payload)` records as a single raw word list. -/
def encKeyRecs (recs : List (ℕ × List ℕ)) : List ℕ :=
  encWordLists (recs.map fun r ↦ r.1 :: r.2)

/-- Decode a list of `(key, payload)` records from a raw word list. -/
def decKeyRecs (raw : List ℕ) : List (ℕ × List ℕ) :=
  (decWordLists raw).map fun xs ↦
    match xs with
    | [] => (0, [])
    | k :: pay => (k, pay)

/-- `decKeyRecs` is a left inverse to `encKeyRecs`. -/
theorem decKeyRecs_encKeyRecs (recs : List (ℕ × List ℕ)) :
    decKeyRecs (encKeyRecs recs) = recs := by
  dsimp only [decKeyRecs, encKeyRecs]
  rw [decWordLists_encWordLists, List.map_map]
  induction recs with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | mk k pay =>
      simp only [List.map_cons, Function.comp_def]
      exact congrArg _ ih

/-- Word-length upper bound for `encKeyRecs`. -/
theorem encKeyRecs_length_le (recs : List (ℕ × List ℕ)) (W_pay : ℕ)
    (hpay : ∀ r ∈ recs, r.2.length ≤ W_pay) :
    (encKeyRecs recs).length ≤ recs.length * (W_pay + 2) := by
  dsimp only [encKeyRecs]
  rw [encWordLists_length]
  induction recs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := hpay r (List.mem_cons_self ..)
    have h2 := ih fun x hx ↦ hpay x (List.mem_cons_of_mem r hx)
    omega

/-- `WordCodec` for `(carry, recs)` machine states carrying a preserved buffer and key-payload
records. -/
def carryRecsCodec : WordCodec (List ℕ × List (ℕ × List ℕ)) where
  encode x := encPair x.1 (encKeyRecs x.2)
  decode raw :=
    let p := decPair raw
    (p.1, decKeyRecs p.2)
  left_inv x := by simp [decPair_encPair, decKeyRecs_encKeyRecs]

/-- Word-length bound for `carryRecsCodec`. -/
theorem carryRecsCodec_length_le (carry : List ℕ) (recs : List (ℕ × List ℕ))
    (W_carry R_cap W_pay : ℕ)
    (hc : carry.length ≤ W_carry) (hr : recs.length ≤ R_cap)
    (hp : ∀ r ∈ recs, r.2.length ≤ W_pay) :
    (carryRecsCodec.encode (carry, recs)).length ≤ W_carry + 1 + R_cap * (W_pay + 2) := by
  dsimp only [carryRecsCodec]
  rw [encPair_length]
  have h1 := encKeyRecs_length_le recs W_pay hp
  have h2 : recs.length * (W_pay + 2) ≤ R_cap * (W_pay + 2) := Nat.mul_le_mul_right _ hr
  omega

end RecordEncoding

section SegmentedPrimitives

private theorem finRange_split_at (n : ℕ) (p : Fin n) :
    List.finRange n =
      ((List.finRange n).filter fun q ↦ decide (q.val < p.val)) ++
      p :: ((List.finRange n).filter fun q ↦ decide (p.val < q.val)) := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ihn =>
    refine Fin.cases ?_ ?_ p
    · have h1 : (List.finRange (n + 1)).filter (fun q ↦ decide (q.val < (0 : Fin (n + 1)).val)) =
          [] := by
        rw [List.filter_eq_nil_iff]; intro q _; simp
      have h2 : (List.finRange (n + 1)).filter (fun q ↦ decide ((0 : Fin (n + 1)).val < q.val)) =
          (List.finRange n).map Fin.succ := by
        rw [List.finRange_succ, List.filter_cons]
        simp only [Fin.val_zero, lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.filter_map]
        have htrue : (List.finRange n).filter (fun q ↦ decide (0 < q.succ.val)) =
            List.finRange n := by
          rw [List.filter_eq_self]; intro q _; simp
        exact congrArg (List.map Fin.succ) htrue
      rw [h1, h2, List.nil_append, List.finRange_succ]
    · intro p'
      rw [List.finRange_succ, List.filter_cons, List.filter_cons]
      simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, decide_true, ↓reduceIte,
        Nat.not_lt_zero, decide_false, Bool.false_eq_true, List.filter_map, List.cons_append]
      congr 1
      have hrec := congrArg (List.map Fin.succ) (ihn p')
      rw [List.map_append, List.map_cons] at hrec
      simpa [Function.comp_def] using hrec

/-- Local scan propagating the rightmost header value `(key, val)` from left to right. -/
def scanKeyBroadcast (W : ℕ) :
    Option (ℕ × BoundedWords W) → List (ℕ × List ℕ) →
      List (ℕ × List ℕ × Option (BoundedWords W))
  | _, [] => []
  | cur, (k, pay) :: rs =>
    let key := k / 2
    if k % 2 = 0 then
      let bw : BoundedWords W := ⟨pay.take W, List.length_take_le W pay⟩
      (key, pay, some bw) :: scanKeyBroadcast W (some (key, bw)) rs
    else
      let ans := match cur with
        | some (k', bw) => if k' = key then some bw else none
        | none => none
      (key, pay, ans) :: scanKeyBroadcast W cur rs

/-- `scanKeyBroadcast` on an empty list is empty. -/
theorem scanKeyBroadcast_nil (W : ℕ) (cur : Option (ℕ × BoundedWords W)) :
    scanKeyBroadcast W cur [] = [] := by rfl

/-- One-step unfolding of `scanKeyBroadcast` on a cons cell. -/
theorem scanKeyBroadcast_cons (W : ℕ) (cur : Option (ℕ × BoundedWords W))
    (k : ℕ) (pay : List ℕ) (rs : List (ℕ × List ℕ)) :
    scanKeyBroadcast W cur ((k, pay) :: rs) =
      let key := k / 2
      if k % 2 = 0 then
        let bw : BoundedWords W := ⟨pay.take W, List.length_take_le W pay⟩
        (key, pay, some bw) :: scanKeyBroadcast W (some (key, bw)) rs
      else
        let ans := match cur with
          | some (k', bw) => if k' = key then some bw else none
          | none => none
        (key, pay, ans) :: scanKeyBroadcast W cur rs := by rfl

/-- `scanKeyBroadcast` preserves list length. -/
theorem scanKeyBroadcast_length (W : ℕ) :
    ∀ (cur : Option (ℕ × BoundedWords W)) (l : List (ℕ × List ℕ)),
      (scanKeyBroadcast W cur l).length = l.length
  | _, [] => rfl
  | cur, (k, pay) :: rs => by
    rw [scanKeyBroadcast_cons]
    split_ifs <;> simp [scanKeyBroadcast_length]

/-- Every output entry of `scanKeyBroadcast` preserves the original payload. -/
theorem scanKeyBroadcast_getElem_pay (W : ℕ) :
    ∀ (cur : Option (ℕ × BoundedWords W)) (l : List (ℕ × List ℕ))
      (i : ℕ) (hi : i < (scanKeyBroadcast W cur l).length) (hi' : i < l.length),
      ((scanKeyBroadcast W cur l)[i]'hi).2.1 = (l[i]'hi').2
  | _, [], _, hi, _ => by simp [scanKeyBroadcast_nil] at hi
  | cur, (k, pay) :: rs, 0, hi, _ => by
    revert hi
    rw [scanKeyBroadcast_cons]
    split_ifs <;> (intro _; rfl)
  | cur, (k, pay) :: rs, i + 1, hi, hi' => by
    revert hi
    rw [scanKeyBroadcast_cons]
    split_ifs <;> (intro hi; exact scanKeyBroadcast_getElem_pay W _ rs i _ _)

/-- Last header value `(k/2, pay)` appearing in a local list `recs` (tagged with `k % 2 = 0`). -/
def localLastHeader (W : ℕ) (recs : List (ℕ × List ℕ)) : Option (ℕ × BoundedWords W) :=
  recs.foldl (fun acc r ↦
    if r.1 % 2 = 0 then some (r.1 / 2, ⟨r.2.take W, List.length_take_le W r.2⟩) else acc) none

/-- `2 * H`-round segmented broadcast on globally key-sorted records where headers have even key
`2 * k` (with payload of length `≤ W`) and queries have odd key `2 * k + 1`. -/
def mpcSegBroadcast {N S : ℕ} (H B W : ℕ) :
    MPCProtocol N S (H + H) (Fin N → List ℕ) :=
  let mon := lastKeyValMonoid W
  let prepP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let pair := carryRecsCodec.decode raw
      encPair raw (mon.codec.encode (localLastHeader W pair.2))
  let treeP := mpcTreeAllReduce (N := N) (S := S) mon H B
  let finP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let xs := decWordLists raw
      let pair := carryRecsCodec.decode (xs.getD 0 [])
      let excl := mon.codec.decode (xs.getD 2 [])
      let scanned := scanKeyBroadcast W excl pair.2
      encPair pair.1 (encWordLists (scanned.map fun item ↦
        match item.2.2 with
        | none => item.1 :: 0 :: encPair item.2.1 []
        | some bw => item.1 :: 1 :: encPair item.2.1 bw.words))
  ((prepP.seq treeP).seq finP).castRounds (by omega)

/-- Strict `ValidOn` and exact final-state specification of `mpcSegBroadcast`. -/
theorem mpcSegBroadcast_spec {N S H B W R_cap W_carry W_pay : ℕ}
    (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H)
    (carry : Fin N → List ℕ) (recs : Fin N → List (ℕ × List ℕ))
    (hcarry : ∀ p, (carry p).length ≤ W_carry)
    (hrecs : ∀ p, (recs p).length ≤ R_cap)
    (hpay : ∀ p, ∀ r ∈ recs p, r.2.length ≤ W_pay)
    (hS1 : W_carry + 2 + R_cap * (W_pay + W + 5) + (3 + H * B) * (W + 3) ≤ S)
    (hS2 : B * (2 * (W + 2) + 2) ≤ S) :
    let input := fun p ↦ carryRecsCodec.encode (carry p, recs p)
    let P := mpcSegBroadcast (N := N) (S := S) H B W
    let mon := lastKeyValMonoid W
    let excl : Fin N → Option (ℕ × BoundedWords W) := fun p ↦
      blockFold mon (fun q ↦ localLastHeader W (recs q)) 0 p.val
    P.ValidOn input ∧
    ∀ p : Fin N, P.finalState input p =
      encPair (carry p) (encWordLists ((scanKeyBroadcast W (excl p) (recs p)).map fun item ↦
        match item.2.2 with
        | none => item.1 :: 0 :: encPair item.2.1 []
        | some bw => item.1 :: 1 :: encPair item.2.1 bw.words)) := by
  intro input P mon excl
  set W_in := W_carry + 1 + R_cap * (W_pay + 2)
  have hin_le : ∀ p, (input p).length ≤ W_in := fun p ↦
    carryRecsCodec_length_le (carry p) (recs p) W_carry R_cap W_pay (hcarry p) (hrecs p) (hpay p)
  have hW_in_le : W_in ≤ W_carry + 1 + R_cap * (W_pay + W + 5) := by
    have : R_cap * (W_pay + 2) ≤ R_cap * (W_pay + W + 5) := Nat.mul_le_mul_left R_cap (by omega)
    omega
  let prepP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let pair := carryRecsCodec.decode raw
      encPair raw (mon.codec.encode (localLastHeader W pair.2))
  have hprep_st : prepP.finalState input = fun p ↦
      encPair (input p) (mon.codec.encode (localLastHeader W (recs p))) := by
    funext p
    simp [prepP, MPCProtocol.localStep_finalState, input, carryRecsCodec.left_inv]
  have hprep_valid : prepP.ValidOn input := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ (hin_le p).trans (by omega))
    intro p
    have heq := congrFun hprep_st p
    rw [MPCProtocol.localStep_finalState] at heq; dsimp only at heq
    rw [heq, encPair_length]
    have h1 := hin_le p; have h2 := mon.width_le (localLastHeader W (recs p))
    have h3 : W + 3 ≤ (3 + H * B) * (W + 3) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  let treeP := mpcTreeAllReduce (N := N) (S := S) mon H B
  have htree_S1 : W_in + 1 + (3 + H * B) * ((W + 2) + 1) ≤ S := by
    change W_in + 1 + (3 + H * B) * (W + 3) ≤ S; omega
  have htree := mpcTreeAllReduce_correct_and_valid (N := N) (S := S) mon hH hB hN input
    (fun q ↦ localLastHeader W (recs q)) hin_le htree_S1 hS2
  let finP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let xs := decWordLists raw
      let pair := carryRecsCodec.decode (xs.getD 0 [])
      let e := mon.codec.decode (xs.getD 2 [])
      let scanned := scanKeyBroadcast W e pair.2
      encPair pair.1 (encWordLists (scanned.map fun item ↦
        match item.2.2 with
        | none => item.1 :: 0 :: encPair item.2.1 []
        | some bw => item.1 :: 1 :: encPair item.2.1 bw.words))
  set midState : Fin N → List ℕ := fun p ↦
    encWordLists [input p,
      mon.codec.encode (blockFold mon (fun q ↦ localLastHeader W (recs q)) 0 N),
      mon.codec.encode (excl p)]
  have htree_fin : treeP.finalState (prepP.finalState input) = midState := by
    funext p; rw [hprep_st]; exact htree.2 p
  have hfin_st : ∀ p : Fin N, finP.finalState midState p =
      encPair (carry p) (encWordLists ((scanKeyBroadcast W (excl p) (recs p)).map fun item ↦
        match item.2.2 with
        | none => item.1 :: 0 :: encPair item.2.1 []
        | some bw => item.1 :: 1 :: encPair item.2.1 bw.words)) := by
    intro p
    simp [finP, MPCProtocol.localStep_finalState, midState, decWordLists_encWordLists, input,
      carryRecsCodec.left_inv, mon.codec.left_inv]
  have hscan_len : ∀ (cur : Option (ℕ × BoundedWords W)) (l : List (ℕ × List ℕ)),
      (∀ r ∈ l, r.2.length ≤ W_pay) →
      (encWordLists ((scanKeyBroadcast W cur l).map fun item ↦
        match item.2.2 with
        | none => item.1 :: 0 :: encPair item.2.1 []
        | some bw => item.1 :: 1 :: encPair item.2.1 bw.words)).length ≤
        l.length * (W_pay + W + 5) := by
    intro cur l
    induction l generalizing cur with
    | nil => intro _; simp [scanKeyBroadcast, encWordLists_length]
    | cons r rs ih =>
      intro hpl
      have hrp := hpl r (List.mem_cons_self ..)
      have htail := fun c ↦ ih c fun x hx ↦ hpl x (List.mem_cons_of_mem r hx)
      have hstep_mul : (rs.length + 1) * (W_pay + W + 5) =
          rs.length * (W_pay + W + 5) + (W_pay + W + 5) := by ring
      dsimp only [scanKeyBroadcast]
      split_ifs
      · rw [List.map_cons, encWordLists_length, List.map_cons, List.sum_cons, List.length_cons]
        have htr := htail (some (r.1 / 2, ⟨r.2.take W, List.length_take_le W r.2⟩))
        rw [encWordLists_length] at htr
        simp only [List.length_cons, encPair_length, List.length_take]
        omega
      · rw [List.map_cons, encWordLists_length, List.map_cons, List.sum_cons, List.length_cons]
        have htr := htail cur
        rw [encWordLists_length] at htr
        cases cur with
        | none =>
          simp only [List.length_cons, encPair_length, List.length_nil]
          omega
        | some kv =>
          dsimp only
          split_ifs
          · simp only [List.length_cons, encPair_length]
            have := kv.2.length_le; omega
          · simp only [List.length_cons, encPair_length, List.length_nil]
            omega
  have hfin_valid : finP.ValidOn midState := by
    apply MPCProtocol.localStep_validOn
    · intro p
      dsimp only [midState]
      rw [encWordLists_length]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h1 := hin_le p
      have h2 := mon.width_le (blockFold mon (fun q ↦ localLastHeader W (recs q)) 0 N)
      have h3 := mon.width_le (excl p)
      have h4 : 2 * (W + 3) ≤ (3 + H * B) * (W + 3) := Nat.mul_le_mul_right _ (by omega)
      omega
    · intro p
      have heq := hfin_st p
      rw [MPCProtocol.localStep_finalState] at heq; dsimp only at heq
      rw [heq, encPair_length]
      have h1 := hcarry p
      have h2 := hscan_len (excl p) (recs p) (hpay p)
      have h3 : (recs p).length * (W_pay + W + 5) ≤ R_cap * (W_pay + W + 5) :=
        Nat.mul_le_mul_right _ (hrecs p)
      omega
  have hP_eq : P = ((prepP.seq treeP).seq finP).castRounds (by omega) := rfl
  refine ⟨?_, ?_⟩
  · rw [hP_eq]
    apply MPCProtocol.castRounds_validOn
    apply MPCProtocol.seq_validOn
    · apply MPCProtocol.seq_validOn hprep_valid
      rw [hprep_st]; exact htree.1
    · rw [MPCProtocol.seq_finalState, htree_fin]; exact hfin_valid
  · intro p
    rw [hP_eq, MPCProtocol.castRounds_finalState, MPCProtocol.seq_finalState,
      MPCProtocol.seq_finalState, htree_fin]
    exact hfin_st p

/-- Correctness of `scanKeyBroadcast` on globally sorted lists: if the global list
`flat = (List.finRange N).flatMap recs` is sorted by `r.1`, and a query `(2 * k + 1, pay)` appears
at position `i` on machine `p` while a unique header `(2 * k, hdr)` (with `hdr.length ≤ W`)
appears in `flat`, then `scanKeyBroadcast W (excl p) (recs p)` annotates that query with
`some ⟨hdr, _⟩`. -/
theorem scanKeyBroadcast_exact {N W : ℕ} (recs : Fin N → List (ℕ × List ℕ))
    (hsort : (((List.finRange N).flatMap recs).map Prod.fst).Pairwise (· ≤ ·))
    (p : Fin N) (i : ℕ) (hi : i < (recs p).length)
    (k : ℕ) (pay : List ℕ) (hrec : (recs p)[i]'hi = (2 * k + 1, pay))
    (hdr : List ℕ) (hhdr_len : hdr.length ≤ W)
    (hhdr_mem : (2 * k, hdr) ∈ (List.finRange N).flatMap recs)
    (hhdr_uniq : ∀ hdr', (2 * k, hdr') ∈ (List.finRange N).flatMap recs → hdr' = hdr) :
    let mon := lastKeyValMonoid W
    let excl := blockFold mon (fun q ↦ localLastHeader W (recs q)) 0 p.val
    let scanned := scanKeyBroadcast W excl (recs p)
    ∃ hi' : i < scanned.length,
      scanned[i]'hi' = (k, pay, some ⟨hdr, hhdr_len⟩) := by
  intro mon excl scanned
  have hscan_len : ∀ (cur : Option (ℕ × BoundedWords W)) (l : List (ℕ × List ℕ)),
      (scanKeyBroadcast W cur l).length = l.length := by
    intro cur l
    induction l generalizing cur with
    | nil => rfl
    | cons r rs ih =>
      dsimp only [scanKeyBroadcast]; split_ifs <;> simp [ih]
  have hfold_append : ∀ (l₁ l₂ : List (ℕ × List ℕ)),
      localLastHeader W (l₁ ++ l₂) = mon.op (localLastHeader W l₁) (localLastHeader W l₂) := by
    intro l₁ l₂
    dsimp only [localLastHeader]
    rw [List.foldl_append]
    have hshift : ∀ (l : List (ℕ × List ℕ)) (a : Option (ℕ × BoundedWords W)),
        l.foldl (fun acc r ↦
          if r.1 % 2 = 0 then some (r.1 / 2, ⟨r.2.take W, List.length_take_le W r.2⟩) else acc)
          a =
        mon.op a (l.foldl (fun acc r ↦
          if r.1 % 2 = 0 then some (r.1 / 2, ⟨r.2.take W, List.length_take_le W r.2⟩) else acc)
          none) := by
      intro l
      induction l with
      | nil => intro a; rfl
      | cons r rs ih =>
        intro a
        simp only [List.foldl_cons]
        split_ifs
        · let kv : ℕ × BoundedWords W := (r.1 / 2, ⟨r.2.take W, List.length_take_le W r.2⟩)
          rw [ih (some kv), ← mon.op_assoc]; rfl
        · exact ih a
    exact hshift l₂ _
  set prefList : List (ℕ × List ℕ) :=
    ((List.finRange N).filter fun q ↦ decide (q.val < p.val)).flatMap recs
  have hexcl_eq : excl = localLastHeader W prefList := by
    dsimp only [excl]
    rw [blockFold_eq_foldl_filter]
    have hfilt : (List.finRange N).filter (fun q ↦ decide (0 ≤ q.val ∧ q.val < p.val)) =
        (List.finRange N).filter (fun q ↦ decide (q.val < p.val)) :=
      List.filter_congr fun q _ ↦ by simp
    rw [hfilt]
    dsimp only [prefList]
    have hgen : ∀ (qs : List (Fin N)) (acc : Option (ℕ × BoundedWords W)),
        qs.foldl (fun a q ↦ mon.op a (localLastHeader W (recs q))) acc =
        mon.op acc (localLastHeader W (qs.flatMap recs)) := by
      intro qs
      induction qs with
      | nil => intro a; rfl
      | cons q qs ih =>
        intro a
        simp only [List.foldl_cons, List.flatMap_cons, hfold_append, ih, mon.op_assoc]
    simpa [mon.one_op] using hgen ((List.finRange N).filter fun q ↦ decide (q.val < p.val)) mon.one
  set fullPref : List (ℕ × List ℕ) := prefList ++ (recs p).take i
  have hscan_at : ∀ (cur : Option (ℕ × BoundedWords W)) (l : List (ℕ × List ℕ))
      (j : ℕ) (hj : j < l.length) (hodd : (l[j]'hj).1 % 2 = 1),
      ∀ (hj' : j < (scanKeyBroadcast W cur l).length),
      (scanKeyBroadcast W cur l)[j]'hj' =
        ((l[j]'hj).1 / 2, (l[j]'hj).2,
          match mon.op cur (localLastHeader W (l.take j)) with
          | some (k', bw) => if k' = (l[j]'hj).1 / 2 then some bw else none
          | none => none) := by
    intro cur l
    induction l generalizing cur with
    | nil => intro _ hj; simp at hj
    | cons r rs ih =>
      intro j hj hodd hj'
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hodd
        revert hj'
        dsimp only [scanKeyBroadcast]
        rw [ite_eq_right (by omega : r.1 % 2 ≠ 0)]
        intro hj'
        simp only [List.getElem_cons_zero, List.take_zero]
        rfl
      | succ j =>
        have hj_rs : j < rs.length := Nat.lt_of_succ_lt_succ hj
        revert hj'
        dsimp only [scanKeyBroadcast]
        by_cases hev : r.1 % 2 = 0
        · rw [ite_eq_left hev]
          intro hj'
          simp only [List.getElem_cons_succ, List.take_succ_cons]
          rw [ih _ j hj_rs hodd _]
          have hcons : localLastHeader W (r :: rs.take j) =
              mon.op (localLastHeader W [r]) (localLastHeader W (rs.take j)) := by
            simpa using hfold_append [r] (rs.take j)
          rw [hcons, ← mon.op_assoc]
          have hr1 : localLastHeader W [r] =
              some (r.1 / 2, ⟨r.2.take W, List.length_take_le W r.2⟩) := by
            simp [localLastHeader, hev]
          rw [hr1]; rfl
        · rw [ite_eq_right hev]
          intro hj'
          simp only [List.getElem_cons_succ, List.take_succ_cons]
          rw [ih cur j hj_rs hodd _]
          have hcons : localLastHeader W (r :: rs.take j) =
              mon.op (localLastHeader W [r]) (localLastHeader W (rs.take j)) := by
            simpa using hfold_append [r] (rs.take j)
          rw [hcons, ← mon.op_assoc]
          have hr1 : localLastHeader W [r] = none := by simp [localLastHeader, hev]
          rw [hr1]; rfl
  have hflat_split : ∃ suff : List (ℕ × List ℕ),
      (List.finRange N).flatMap recs = fullPref ++ (2 * k + 1, pay) :: suff := by
    refine ⟨(recs p).drop (i + 1) ++
        ((List.finRange N).filter fun q ↦ decide (p.val < q.val)).flatMap recs, ?_⟩
    conv_lhs => rw [finRange_split_at N p]
    rw [List.flatMap_append, List.flatMap_cons]
    have hrec_split : recs p = (recs p).take i ++ (2 * k + 1, pay) :: (recs p).drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i (recs p)]
      rw [← List.cons_getElem_drop_succ (h := hi), hrec]
    conv_lhs => rw [hrec_split]
    simp [fullPref, prefList, List.append_assoc]
  obtain ⟨suff, hflat_eq⟩ := hflat_split
  rw [hflat_eq, List.map_append, List.map_cons, List.pairwise_append] at hsort
  obtain ⟨hsort_pref, hsort_tail, hcross⟩ := hsort
  have hpref_le : ∀ r ∈ fullPref, r.1 ≤ 2 * k + 1 := fun r hr ↦
    hcross r.1 (List.mem_map_of_mem hr) (2 * k + 1) (List.mem_cons_self ..)
  have hsuff_ge : ∀ r ∈ suff, 2 * k + 1 ≤ r.1 := fun r hr ↦ by
    rw [List.pairwise_cons] at hsort_tail
    exact hsort_tail.1 r.1 (List.mem_map_of_mem hr)
  have hhdr_in_pref : (2 * k, hdr) ∈ fullPref := by
    rw [hflat_eq, List.mem_append, List.mem_cons] at hhdr_mem
    rcases hhdr_mem with h1 | h2 | h3
    · exact h1
    · have : 2 * k = 2 * k + 1 := congrArg Prod.fst h2; omega
    · have := hsuff_ge _ h3; dsimp only at this; omega
  have hlast_eq : localLastHeader W fullPref = some (k, ⟨hdr, hhdr_len⟩) := by
    have hgen : ∀ (l : List (ℕ × List ℕ)),
        (l.map Prod.fst).Pairwise (· ≤ ·) →
        (∀ r ∈ l, r.1 ≤ 2 * k + 1) →
        (2 * k, hdr) ∈ l →
        (∀ r ∈ l, r.1 = 2 * k → r.2 = hdr) →
        localLastHeader W l = some (k, ⟨hdr, hhdr_len⟩) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _ _ h _; simp at h
      | append_singleton xs r ih =>
        intro hpw hle hmem huniq
        rw [hfold_append]
        have hr_le : r.1 ≤ 2 * k + 1 := hle r (by simp)
        by_cases hrev : r.1 % 2 = 0
        · have hmem_or := List.mem_append.mp hmem
          have hr_eq : r.1 = 2 * k := by
            rcases hmem_or with hxs | hr1
            · rw [List.map_append, List.pairwise_append] at hpw
              have hge : 2 * k ≤ r.1 :=
                hpw.2.2 (2 * k) (List.mem_map_of_mem hxs) r.1 (by simp)
              omega
            · simp only [List.mem_singleton] at hr1
              exact congrArg Prod.fst hr1.symm
          have hr_pay : r.2 = hdr := huniq r (by simp) hr_eq
          have hr_last : localLastHeader W [r] = some (k, ⟨hdr, hhdr_len⟩) := by
            dsimp only [localLastHeader]
            rw [List.foldl_cons, List.foldl_nil, ite_eq_left hrev]
            congr 1; apply Prod.ext
            · omega
            · apply BoundedWords.ext; dsimp only; rw [hr_pay, List.take_of_length_le hhdr_len]
          rw [hr_last]; rfl
        · have hr_last : localLastHeader W [r] = none := by
            simp [localLastHeader, hrev]
          rw [hr_last]
          change localLastHeader W xs = _
          have hmem_xs : (2 * k, hdr) ∈ xs := by
            rcases List.mem_append.mp hmem with h1 | h2
            · exact h1
            · simp only [List.mem_singleton] at h2
              have : r.1 = 2 * k := congrArg Prod.fst h2.symm
              omega
          rw [List.map_append, List.pairwise_append] at hpw
          exact ih hpw.1 (fun x hx ↦ hle x (List.mem_append_left _ hx)) hmem_xs
            (fun x hx ↦ huniq x (List.mem_append_left _ hx))
    exact hgen fullPref hsort_pref hpref_le hhdr_in_pref fun r hr hkey ↦ by
      have hmem' : r ∈ (List.finRange N).flatMap recs := by
        rw [hflat_eq]; exact List.mem_append_left _ hr
      have hr_eq : r = (2 * k, r.2) := Prod.ext hkey rfl
      exact hhdr_uniq r.2 (hr_eq ▸ hmem')
  have hodd : ((recs p)[i]'hi).1 % 2 = 1 := by rw [hrec]; omega
  refine ⟨by rw [hscan_len]; exact hi, ?_⟩
  rw [hscan_at excl (recs p) i hi hodd _, hexcl_eq, ← hfold_append]
  have hfp : prefList ++ (recs p).take i = fullPref := rfl
  rw [hfp, hlast_eq, hrec]
  have hkdiv : (2 * k + 1) / 2 = k := by omega
  simp [hkdiv]

/-- `2 * H`-round generic segmented monoid reduction over globally key-sorted records where data
records have even key `2 * k` and unique trailing sentinel records have odd key `2 * k + 1`. -/
def mpcSegReduceWithSentinels {N S W : ℕ} {M : Type*} (mon : MPCMonoid M W) (H B : ℕ) :
    MPCProtocol N S (H + H) (Fin N → List ℕ) :=
  let smon := segMonoid mon
  let prepP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let pair := carryRecsCodec.decode raw
      let agg := pair.2.foldl (fun acc r ↦
        if r.1 % 2 = 0 then segOp mon acc (.single (r.1 / 2) (mon.codec.decode r.2)) else acc)
        .empty
      encPair raw (smon.codec.encode agg)
  let treeP := mpcTreeAllReduce (N := N) (S := S) smon H B
  let finP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let xs := decWordLists raw
      let pair := carryRecsCodec.decode (xs.getD 0 [])
      let excl := smon.codec.decode (xs.getD 2 [])
      let res := (pair.2.foldl (fun (st : Option (ℕ × M) × List (ℕ × List ℕ)) r ↦
        let k := r.1 / 2
        if r.1 % 2 = 0 then
          let v := mon.codec.decode r.2
          let newV := match st.1 with
            | some (k', v') => if k' = k then mon.op v' v else v
            | none => v
          (some (k, newV), st.2)
        else
          let ans := match st.1 with
            | some (k', v') => if k' = k then v' else mon.one
            | none => mon.one
          (st.1, st.2 ++ [(k, mon.codec.encode ans)]))
        (excl.lastPair, [])).2
      carryRecsCodec.encode (pair.1, res)
  ((prepP.seq treeP).seq finP).castRounds (by omega)

/-- Strict `ValidOn` and exact final-state specification of `mpcSegReduceWithSentinels`. -/
theorem mpcSegReduceWithSentinels_spec {N S H B W R_cap W_carry W_pay : ℕ} {M : Type*}
    (mon : MPCMonoid M W) (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H)
    (carry : Fin N → List ℕ) (recs : Fin N → List (ℕ × List ℕ))
    (hcarry : ∀ p, (carry p).length ≤ W_carry)
    (hrecs : ∀ p, (recs p).length ≤ R_cap)
    (hpay : ∀ p, ∀ r ∈ recs p, r.2.length ≤ W_pay)
    (hS1 : W_carry + 2 + R_cap * (max W_pay W + 2) + (3 + H * B) * (2 * W + 5) ≤ S)
    (hS2 : B * (2 * (2 * W + 4) + 2) ≤ S) :
    let input := fun p ↦ carryRecsCodec.encode (carry p, recs p)
    let P := mpcSegReduceWithSentinels (N := N) (S := S) mon H B
    let smon := segMonoid mon
    let localAgg : Fin N → SegVal M := fun p ↦
      (recs p).foldl (fun acc r ↦
        if r.1 % 2 = 0 then segOp mon acc (.single (r.1 / 2) (mon.codec.decode r.2)) else acc)
        .empty
    let excl : Fin N → SegVal M := fun p ↦ blockFold smon localAgg 0 p.val
    let outRecs : Fin N → List (ℕ × List ℕ) := fun p ↦
      ((recs p).foldl (fun (st : Option (ℕ × M) × List (ℕ × List ℕ)) r ↦
        let k := r.1 / 2
        if r.1 % 2 = 0 then
          let v := mon.codec.decode r.2
          let newV := match st.1 with
            | some (k', v') => if k' = k then mon.op v' v else v
            | none => v
          (some (k, newV), st.2)
        else
          let ans := match st.1 with
            | some (k', v') => if k' = k then v' else mon.one
            | none => mon.one
          (st.1, st.2 ++ [(k, mon.codec.encode ans)]))
        ((excl p).lastPair, [])).2
    P.ValidOn input ∧
    ∀ p : Fin N, P.finalState input p = carryRecsCodec.encode (carry p, outRecs p) := by
  intro input P smon localAgg excl outRecs
  set W_in := W_carry + 1 + R_cap * (W_pay + 2)
  have hin_le : ∀ p, (input p).length ≤ W_in := fun p ↦
    carryRecsCodec_length_le (carry p) (recs p) W_carry R_cap W_pay (hcarry p) (hrecs p) (hpay p)
  have hWin_le : W_in ≤ W_carry + 1 + R_cap * (max W_pay W + 2) := by
    have : R_cap * (W_pay + 2) ≤ R_cap * (max W_pay W + 2) :=
      Nat.mul_le_mul_left R_cap (by omega)
    omega
  let prepP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let pair := carryRecsCodec.decode raw
      let agg := pair.2.foldl (fun acc r ↦
        if r.1 % 2 = 0 then segOp mon acc (.single (r.1 / 2) (mon.codec.decode r.2)) else acc)
        .empty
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
  let finP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let xs := decWordLists raw
      let pair := carryRecsCodec.decode (xs.getD 0 [])
      let e := smon.codec.decode (xs.getD 2 [])
      let res := (pair.2.foldl (fun (st : Option (ℕ × M) × List (ℕ × List ℕ)) r ↦
        let k := r.1 / 2
        if r.1 % 2 = 0 then
          let v := mon.codec.decode r.2
          let newV := match st.1 with
            | some (k', v') => if k' = k then mon.op v' v else v
            | none => v
          (some (k, newV), st.2)
        else
          let ans := match st.1 with
            | some (k', v') => if k' = k then v' else mon.one
            | none => mon.one
          (st.1, st.2 ++ [(k, mon.codec.encode ans)]))
        (e.lastPair, [])).2
      carryRecsCodec.encode (pair.1, res)
  set midState : Fin N → List ℕ := fun p ↦
    encWordLists [input p, smon.codec.encode (blockFold smon localAgg 0 N),
      smon.codec.encode (excl p)]
  have htree_fin : treeP.finalState (prepP.finalState input) = midState := by
    funext p; rw [hprep_st]; exact htree.2 p
  have hfin_st : ∀ p : Fin N, finP.finalState midState p =
      carryRecsCodec.encode (carry p, outRecs p) := by
    intro p
    simp [finP, MPCProtocol.localStep_finalState, midState, decWordLists_encWordLists, input,
      carryRecsCodec.left_inv, smon.codec.left_inv, outRecs]
  have hout_bounds : ∀ p : Fin N,
      (outRecs p).length ≤ (recs p).length ∧ ∀ r ∈ outRecs p, r.2.length ≤ W := by
    intro p
    have hgen : ∀ (l : List (ℕ × List ℕ)) (cur : Option (ℕ × M)) (acc : List (ℕ × List ℕ)),
        (∀ r ∈ acc, r.2.length ≤ W) →
        let res := (l.foldl (fun (st : Option (ℕ × M) × List (ℕ × List ℕ)) r ↦
          let k := r.1 / 2
          if r.1 % 2 = 0 then
            let v := mon.codec.decode r.2
            let newV := match st.1 with
              | some (k', v') => if k' = k then mon.op v' v else v
              | none => v
            (some (k, newV), st.2)
          else
            let ans := match st.1 with
              | some (k', v') => if k' = k then v' else mon.one
              | none => mon.one
            (st.1, st.2 ++ [(k, mon.codec.encode ans)])) (cur, acc)).2
        res.length ≤ acc.length + l.length ∧ ∀ r ∈ res, r.2.length ≤ W := by
      intro l
      induction l with
      | nil => intro _ acc hacc; exact ⟨by simp, hacc⟩
      | cons r rs ih =>
        intro cur acc hacc
        simp only [List.foldl_cons, List.length_cons]
        by_cases hrev : r.1 % 2 = 0
        · rw [ite_eq_left hrev]
          obtain ⟨h1, h2⟩ := ih _ acc hacc
          dsimp only at h1 ⊢
          exact ⟨by omega, h2⟩
        · rw [ite_eq_right hrev]
          let ans : M := match cur with
            | some (k', v') => if k' = r.1 / 2 then v' else mon.one
            | none => mon.one
          have hacc' : ∀ x ∈ acc ++ [(r.1 / 2, mon.codec.encode ans)], x.2.length ≤ W := by
            intro x hx
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx' | rfl
            · exact hacc x hx'
            · exact mon.width_le _
          obtain ⟨h1, h2⟩ := ih cur (acc ++ [(r.1 / 2, mon.codec.encode ans)]) hacc'
          simp only [List.length_append, List.length_singleton] at h1
          dsimp only [ans] at h1 ⊢
          exact ⟨by omega, h2⟩
    simpa [outRecs] using hgen (recs p) (excl p).lastPair [] (fun _ h ↦ by simp at h)
  have hfin_valid : finP.ValidOn midState := by
    apply MPCProtocol.localStep_validOn
    · intro p
      dsimp only [midState]
      rw [encWordLists_length]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h1 := hin_le p; have h2 := smon.width_le (blockFold smon localAgg 0 N)
      have h3 := smon.width_le (excl p)
      have h4 : 2 * (2 * W + 5) ≤ (3 + H * B) * (2 * W + 5) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · intro p
      have heq := hfin_st p
      rw [MPCProtocol.localStep_finalState] at heq; dsimp only at heq
      rw [heq]
      obtain ⟨hl, hp⟩ := hout_bounds p
      have h1 := carryRecsCodec_length_le (carry p) (outRecs p) W_carry R_cap W (hcarry p)
        (hl.trans (hrecs p)) hp
      have h2 : R_cap * (W + 2) ≤ R_cap * (max W_pay W + 2) :=
        Nat.mul_le_mul_left R_cap (by omega)
      omega
  have hP_eq : P = ((prepP.seq treeP).seq finP).castRounds (by omega) := rfl
  refine ⟨?_, ?_⟩
  · rw [hP_eq]
    apply MPCProtocol.castRounds_validOn
    apply MPCProtocol.seq_validOn
    · apply MPCProtocol.seq_validOn hprep_valid
      rw [hprep_st]; exact htree.1
    · rw [MPCProtocol.seq_finalState, htree_fin]; exact hfin_valid
  · intro p
    rw [hP_eq, MPCProtocol.castRounds_finalState, MPCProtocol.seq_finalState,
      MPCProtocol.seq_finalState, htree_fin]
    exact hfin_st p

/-- Exactness of `mpcSegReduceWithSentinels` on globally sorted records: for every key `k` that has
a sentinel `(2 * k + 1, _)` in `(List.finRange N).flatMap recs`, the emitted output record on that
machine carries `mon.codec.encode` of the exact `mon`-fold of all data records `(2 * k, v)` for
key `k` across all `N` machines. -/
theorem segReduce_sentinel_exact {N W : ℕ} {M : Type*} (mon : MPCMonoid M W)
    (recs : Fin N → List (ℕ × List ℕ))
    (hsort : (((List.finRange N).flatMap recs).map Prod.fst).Pairwise (· ≤ ·))
    (p : Fin N) (i : ℕ) (hi : i < (recs p).length)
    (k : ℕ) (pay : List ℕ) (hrec : (recs p)[i]'hi = (2 * k + 1, pay)) :
    let smon := segMonoid mon
    let localAgg : Fin N → SegVal M := fun q ↦
      (recs q).foldl (fun acc r ↦
        if r.1 % 2 = 0 then segOp mon acc (.single (r.1 / 2) (mon.codec.decode r.2)) else acc)
        .empty
    let excl := blockFold smon localAgg 0 p.val
    let outP := ((recs p).foldl (fun (st : Option (ℕ × M) × List (ℕ × List ℕ)) r ↦
      let k' := r.1 / 2
      if r.1 % 2 = 0 then
        let v := mon.codec.decode r.2
        let newV := match st.1 with
          | some (k₀, v₀) => if k₀ = k' then mon.op v₀ v else v
          | none => v
        (some (k', newV), st.2)
      else
        let ans := match st.1 with
          | some (k₀, v₀) => if k₀ = k' then v₀ else mon.one
          | none => mon.one
        (st.1, st.2 ++ [(k', mon.codec.encode ans)]))
      (excl.lastPair, [])).2
    let dataVals : List M := (((List.finRange N).flatMap recs).filter fun r ↦ r.1 == 2 * k).map
      fun r ↦ mon.codec.decode r.2
    (k, mon.codec.encode (dataVals.foldl mon.op mon.one)) ∈ outP := by
  intro smon localAgg excl outP dataVals
  let stepSeg : SegVal M → ℕ × List ℕ → SegVal M := fun acc r ↦
    if r.1 % 2 = 0 then segOp mon acc (.single (r.1 / 2) (mon.codec.decode r.2)) else acc
  let stepOpt : Option (ℕ × M) → ℕ × List ℕ → Option (ℕ × M) := fun cur r ↦
    if r.1 % 2 = 0 then
      let k' := r.1 / 2
      let v := mon.codec.decode r.2
      some (k', match cur with | some (k₀, v₀) => if k₀ = k' then mon.op v₀ v else v | none => v)
    else cur
  have hstep_last : ∀ (s : SegVal M) (r : ℕ × List ℕ),
      (stepSeg s r).lastPair = stepOpt s.lastPair r := by
    intro s r
    dsimp only [stepSeg, stepOpt]
    split_ifs
    · rw [segOp_lastPair]
      cases s.lastPair <;> rfl
    · rfl
  have hfold_last : ∀ (l : List (ℕ × List ℕ)) (s : SegVal M),
      (l.foldl stepSeg s).lastPair = l.foldl stepOpt s.lastPair := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons r rs ih =>
      intro s
      simp only [List.foldl_cons, ← hstep_last, ih]
  have hfold_seg_shift : ∀ (l : List (ℕ × List ℕ)) (s : SegVal M),
      l.foldl stepSeg s = segOp mon s (l.foldl stepSeg .empty) := by
    intro l
    induction l with
    | nil => intro s; exact (smon.op_one s).symm
    | cons r rs ih =>
      intro s
      simp only [List.foldl_cons]
      rw [ih, ih (stepSeg .empty r)]
      dsimp only [stepSeg]
      split_ifs
      · exact (smon.op_assoc s (.single (r.1 / 2) (mon.codec.decode r.2)) _)
      · rfl
  have hfold_seg_append : ∀ (l₁ l₂ : List (ℕ × List ℕ)),
      (l₁ ++ l₂).foldl stepSeg .empty =
        segOp mon (l₁.foldl stepSeg .empty) (l₂.foldl stepSeg .empty) := by
    intro l₁ l₂
    rw [List.foldl_append, hfold_seg_shift]
  set prefList : List (ℕ × List ℕ) :=
    ((List.finRange N).filter fun q ↦ decide (q.val < p.val)).flatMap recs
  have hexcl_eq : excl = prefList.foldl stepSeg .empty := by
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
      | nil => intro a; exact (smon.op_one a).symm
      | cons q qs ih =>
        intro a
        simp only [List.foldl_cons, List.flatMap_cons, hfold_seg_append, ih]
        exact smon.op_assoc a (localAgg q) _
    rw [hgen ((List.finRange N).filter fun q ↦ decide (q.val < p.val)) smon.one]
    exact smon.one_op _
  set fullPref : List (ℕ × List ℕ) := prefList ++ (recs p).take i
  have hout_mem : ∀ (l : List (ℕ × List ℕ)) (cur : Option (ℕ × M)) (acc : List (ℕ × List ℕ)),
      ∀ (j : ℕ) (hj : j < l.length) (hodd : (l[j]'hj).1 % 2 = 1),
      let stBefore := (l.take j).foldl stepOpt cur
      let kj := (l[j]'hj).1 / 2
      let ans := match stBefore with
        | some (k₀, v₀) => if k₀ = kj then v₀ else mon.one
        | none => mon.one
      (kj, mon.codec.encode ans) ∈ (l.foldl (fun (st : Option (ℕ × M) × List (ℕ × List ℕ)) r ↦
        let k' := r.1 / 2
        if r.1 % 2 = 0 then
          let v := mon.codec.decode r.2
          let newV := match st.1 with
            | some (k₀, v₀) => if k₀ = k' then mon.op v₀ v else v
            | none => v
          (some (k', newV), st.2)
        else
          let ans := match st.1 with
            | some (k₀, v₀) => if k₀ = k' then v₀ else mon.one
            | none => mon.one
          (st.1, st.2 ++ [(k', mon.codec.encode ans)])) (cur, acc)).2 := by
    have hmono : ∀ (l : List (ℕ × List ℕ)) (cur : Option (ℕ × M)) (acc : List (ℕ × List ℕ))
        (x : ℕ × List ℕ), x ∈ acc → x ∈ (l.foldl (fun (st : Option (ℕ × M) × List (ℕ × List ℕ)) r ↦
          let k' := r.1 / 2
          if r.1 % 2 = 0 then
            let v := mon.codec.decode r.2
            let newV := match st.1 with
              | some (k₀, v₀) => if k₀ = k' then mon.op v₀ v else v
              | none => v
            (some (k', newV), st.2)
          else
            let ans := match st.1 with
              | some (k₀, v₀) => if k₀ = k' then v₀ else mon.one
              | none => mon.one
            (st.1, st.2 ++ [(k', mon.codec.encode ans)])) (cur, acc)).2 := by
      intro l
      induction l with
      | nil => intro _ _ _ hx; exact hx
      | cons r rs ih =>
        intro cur acc x hx
        simp only [List.foldl_cons]
        split_ifs
        · exact ih _ acc x hx
        · exact ih cur _ x (List.mem_append_left _ hx)
    intro l
    induction l with
    | nil => intro _ _ _ hj; simp at hj
    | cons r rs ih =>
      intro cur acc j hj hodd
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hodd
        simp only [List.foldl_cons, ite_eq_right (by omega : r.1 % 2 ≠ 0), List.take_zero,
          List.foldl_nil]
        exact hmono rs cur _ _ (by simp)
      | succ j =>
        have hj_rs : j < rs.length := Nat.lt_of_succ_lt_succ hj
        simp only [List.foldl_cons, List.getElem_cons_succ, List.take_succ_cons]
        split_ifs with hev
        · simpa [stepOpt, hev] using ih _ acc j hj_rs hodd
        · simpa [stepOpt, hev] using ih cur _ j hj_rs hodd
  have hmem_raw := hout_mem (recs p) excl.lastPair [] i hi (by rw [hrec]; omega)
  dsimp only at hmem_raw
  rw [hrec] at hmem_raw
  have hkdiv : (2 * k + 1) / 2 = k := by omega
  rw [hkdiv] at hmem_raw
  have hst_eq : ((recs p).take i).foldl stepOpt excl.lastPair =
      (fullPref.foldl stepSeg .empty).lastPair := by
    rw [hexcl_eq, ← hfold_last, hfold_seg_append, hfold_seg_shift]
  rw [hst_eq] at hmem_raw
  have hflat_split : ∃ suff : List (ℕ × List ℕ),
      (List.finRange N).flatMap recs = fullPref ++ (2 * k + 1, pay) :: suff := by
    refine ⟨(recs p).drop (i + 1) ++
        ((List.finRange N).filter fun q ↦ decide (p.val < q.val)).flatMap recs, ?_⟩
    conv_lhs => rw [finRange_split_at N p]
    rw [List.flatMap_append, List.flatMap_cons]
    have hrec_split : recs p = (recs p).take i ++ (2 * k + 1, pay) :: (recs p).drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i (recs p)]
      rw [← List.cons_getElem_drop_succ (h := hi), hrec]
    conv_lhs => rw [hrec_split]
    simp [fullPref, prefList, List.append_assoc]
  obtain ⟨suff, hflat_eq⟩ := hflat_split
  rw [hflat_eq, List.map_append, List.map_cons, List.pairwise_append] at hsort
  obtain ⟨hsort_pref, hsort_tail, hcross⟩ := hsort
  have hpref_le : ∀ r ∈ fullPref, r.1 ≤ 2 * k + 1 := fun r hr ↦
    hcross r.1 (List.mem_map_of_mem hr) (2 * k + 1) (List.mem_cons_self ..)
  have hsuff_ge : ∀ r ∈ suff, 2 * k + 1 ≤ r.1 := fun r hr ↦ by
    rw [List.pairwise_cons] at hsort_tail
    exact hsort_tail.1 r.1 (List.mem_map_of_mem hr)
  have hdata_eq : dataVals = (fullPref.filter fun r ↦ r.1 == 2 * k).map
      fun r ↦ mon.codec.decode r.2 := by
    dsimp only [dataVals]
    rw [hflat_eq, List.filter_append, List.filter_cons]
    have hne : (2 * k + 1 == 2 * k) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hnil : suff.filter (fun r ↦ r.1 == 2 * k) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr
      have hge := hsuff_ge r hr
      intro hbeq
      have := beq_iff_eq.mp hbeq
      omega
    simp [hne, hnil]
  have hans_eq :
      (match (fullPref.foldl stepSeg .empty).lastPair with
        | some (k₀, v₀) => if k₀ = k then v₀ else mon.one
        | none => mon.one) =
      ((fullPref.filter fun r ↦ r.1 == 2 * k).map fun r ↦ mon.codec.decode r.2).foldl
        mon.op mon.one := by
    have hgen : ∀ (l : List (ℕ × List ℕ)),
        (l.map Prod.fst).Pairwise (· ≤ ·) →
        (∀ r ∈ l, r.1 ≤ 2 * k + 1) →
        (match (l.foldl stepSeg .empty).lastPair with
          | some (k₀, v₀) => if k₀ = k then v₀ else mon.one
          | none => mon.one) =
        ((l.filter fun r ↦ r.1 == 2 * k).map fun r ↦ mon.codec.decode r.2).foldl
          mon.op mon.one := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _ _; rfl
      | append_singleton xs r ih =>
        intro hpw hle
        rw [List.map_append, List.pairwise_append] at hpw
        have hih := ih hpw.1 (fun x hx ↦ hle x (List.mem_append_left _ hx))
        have hr_le : r.1 ≤ 2 * k + 1 := hle r (by simp)
        rw [hfold_seg_append, List.filter_append, List.map_append, List.foldl_append]
        by_cases hr2k : r.1 = 2 * k
        · have hrev : r.1 % 2 = 0 := by omega
          have hr_seg : [r].foldl stepSeg .empty = .single k (mon.codec.decode r.2) := by
            dsimp only [stepSeg]
            rw [List.foldl_cons, List.foldl_nil, ite_eq_left hrev]
            change SegVal.single (r.1 / 2) (mon.codec.decode r.2) = _
            congr 1; omega
          rw [hr_seg, segOp_lastPair]
          have hfilt_r : [r].filter (fun x ↦ x.1 == 2 * k) = [r] := by simp [hr2k]
          rw [hfilt_r, List.map_singleton, List.foldl_cons, List.foldl_nil, ← hih]
          cases hlp : (xs.foldl stepSeg .empty).lastPair with
          | none => simp [mon.one_op]
          | some kv =>
            dsimp only
            by_cases hkv : kv.1 = k
            · simp [hkv]
            · simp [hkv, mon.one_op]
        · have hfilt_r : [r].filter (fun x ↦ x.1 == 2 * k) = [] := by
            simp [beq_eq_false_iff_ne.mpr hr2k]
          rw [hfilt_r, List.map_nil, List.foldl_nil]
          by_cases hrev : r.1 % 2 = 0
          · have hr_lt : r.1 < 2 * k := by omega
            have hr_seg : [r].foldl stepSeg .empty = .single (r.1 / 2) (mon.codec.decode r.2) := by
              dsimp only [stepSeg]
              rw [List.foldl_cons, List.foldl_nil, ite_eq_left hrev]; rfl
            rw [hr_seg, segOp_lastPair]
            have hdiv_ne : r.1 / 2 ≠ k := by omega
            have hxs_none : xs.filter (fun x ↦ x.1 == 2 * k) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx hbeq
              have hx_le := hpw.2.2 x.1 (List.mem_map_of_mem hx) r.1 (by simp)
              have hx_eq := beq_iff_eq.mp hbeq
              omega
            rw [hxs_none, List.map_nil, List.foldl_nil]
            cases (xs.foldl stepSeg .empty).lastPair with
            | none => simp [hdiv_ne]
            | some kv => simp [hdiv_ne]
          · have hr_seg : [r].foldl stepSeg .empty = .empty := by
              dsimp only [stepSeg]; simp [hrev]
            rw [hr_seg]
            have hop : segOp mon (xs.foldl stepSeg .empty) .empty = xs.foldl stepSeg .empty :=
              smon.op_one _
            rw [hop, hih]
    exact hgen fullPref hsort_pref hpref_le
  rw [hdata_eq, ← hans_eq]
  exact hmem_raw

end SegmentedPrimitives

end

end Papers.arxiv_2509_21729
