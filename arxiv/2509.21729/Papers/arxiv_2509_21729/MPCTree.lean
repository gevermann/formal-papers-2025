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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# In-Place Deterministic `B`-ary Tree All-Reduce & Exclusive Prefix-Sum MPC Primitive

This module implements `mpcTreeAllReduce`: a concrete `2 H`-round in-place deterministic `B`-ary
tree all-reduce and exclusive prefix-sum protocol over any associative monoid `(M, op, one)` with
bounded-width `WordCodec`, operating directly on `N ≤ B^H` raw-word MPC machines without extra
tree machines.

## Main definitions

* `Papers.arxiv_2509_21729.MPCMonoid`: associative monoid equipped with a width-`W` `WordCodec`.
* `Papers.arxiv_2509_21729.blockFold`: monoid fold over a contiguous index interval `[a, b)`.
* `Papers.arxiv_2509_21729.mpcTreeAllReduce`: `2 H`-round `MPCProtocol` computing both the
  global aggregate and exclusive prefix sums on all `N` machines while preserving local carry data.

## Main results

* `Papers.arxiv_2509_21729.mpcTreeAllReduce_correct_and_valid`: strict `ValidOn` capacity
  compliance and exact output specification on all `N` machines.
-/

public section

namespace Papers.arxiv_2509_21729

section TreeAllReduce

/-- Associative monoid structure with a bounded-width `WordCodec` for `mpcTreeAllReduce`. -/
structure MPCMonoid (M : Type*) (W : ℕ) where
  /-- Associative binary operation. -/
  op : M → M → M
  /-- Identity element. -/
  one : M
  /-- Associativity of `op`. -/
  op_assoc : ∀ a b c, op (op a b) c = op a (op b c)
  /-- Left identity law. -/
  one_op : ∀ a, op one a = a
  /-- Right identity law. -/
  op_one : ∀ a, op a one = a
  /-- Concrete injective word encoding of elements of `M`. -/
  codec : WordCodec M
  /-- Every element encodes in at most `W` machine words. -/
  width_le : ∀ a, (codec.encode a).length ≤ W

/-- Fold of `val` over indices `a ≤ i < min b N`. -/
def blockFold {N W : ℕ} {M : Type*} (mon : MPCMonoid M W) (val : Fin N → M) (a b : ℕ) : M :=
  (List.finRange N).foldl
    (fun acc p ↦ if a ≤ p.val ∧ p.val < b then mon.op acc (val p) else acc) mon.one

/-- `blockFold mon val a b` equals folding `mon.op` over the filtered list of machines in
`[a, b)`. -/
theorem blockFold_eq_foldl_filter {N W : ℕ} {M : Type*} (mon : MPCMonoid M W)
    (val : Fin N → M) (a b : ℕ) :
    blockFold mon val a b =
      ((List.finRange N).filter fun p ↦ decide (a ≤ p.val ∧ p.val < b)).foldl
        (fun acc p ↦ mon.op acc (val p)) mon.one := by
  dsimp only [blockFold]
  have hgen : ∀ (l : List (Fin N)) (acc : M),
      l.foldl (fun acc p ↦ if a ≤ p.val ∧ p.val < b then mon.op acc (val p) else acc) acc =
      (l.filter fun p ↦ decide (a ≤ p.val ∧ p.val < b)).foldl
        (fun acc p ↦ mon.op acc (val p)) acc := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro acc
      simp only [List.foldl_cons, List.filter_cons]
      by_cases hp : a ≤ p.val ∧ p.val < b
      · simp only [ite_eq_left hp, decide_eq_true hp, ↓reduceIte, List.foldl_cons, ih]
      · simp only [ite_eq_right hp, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte, ih]
  exact hgen (List.finRange N) mon.one

private theorem blockFold_eq_one_of_ge {N W : ℕ} {M : Type*} (mon : MPCMonoid M W)
    (val : Fin N → M) {a b : ℕ} (h : b ≤ a) : blockFold mon val a b = mon.one := by
  dsimp only [blockFold]
  have hgen : ∀ (l : List (Fin N)) (acc : M),
      l.foldl (fun acc p ↦ if a ≤ p.val ∧ p.val < b then mon.op acc (val p) else acc) acc =
        acc := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro acc
      have hnot : ¬(a ≤ p.val ∧ p.val < b) := by omega
      simp only [List.foldl_cons, ite_eq_right hnot, ih]
  exact hgen _ _

private theorem blockFold_singleton {N W : ℕ} {M : Type*} (mon : MPCMonoid M W)
    (val : Fin N → M) (p : Fin N) : blockFold mon val p.val (p.val + 1) = val p := by
  dsimp only [blockFold]
  have hgen : ∀ (l : List (Fin N)) (acc : M), l.Nodup →
      l.foldl (fun acc x ↦ if p.val ≤ x.val ∧ x.val < p.val + 1 then mon.op acc (val x) else acc)
        acc = if p ∈ l then mon.op acc (val p) else acc := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons x l ih =>
      intro acc hnd
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.mem_cons]
      by_cases hxp : x = p
      · subst hxp
        have hcond : x.val ≤ x.val ∧ x.val < x.val + 1 := ⟨le_rfl, Nat.lt_succ_self _⟩
        rw [ite_eq_left hcond, ih _ hnd.2, ite_eq_right hnd.1, ite_eq_left (Or.inl rfl)]
      · have hnot : ¬(p.val ≤ x.val ∧ x.val < p.val + 1) := by
          intro h; exact hxp (Fin.ext (by omega))
        rw [ite_eq_right hnot, ih _ hnd.2]
        by_cases hmem : p ∈ l
        · rw [ite_eq_left hmem, ite_eq_left (Or.inr hmem)]
        · rw [ite_eq_right hmem, ite_eq_right (by tauto)]
  rw [hgen _ _ (List.nodup_finRange N), ite_eq_left (List.mem_finRange p), mon.one_op]

private theorem foldl_op_shift {α M : Type*} {W : ℕ} (mon : MPCMonoid M W)
    (f : α → M) : ∀ (l : List α) (a b : M),
      l.foldl (fun acc x ↦ mon.op acc (f x)) (mon.op a b) =
        mon.op a (l.foldl (fun acc x ↦ mon.op acc (f x)) b)
  | [], _, _ => rfl
  | x :: l, a, b => by
      simp only [List.foldl_cons, mon.op_assoc, foldl_op_shift mon f l]

private theorem blockFold_split {N W : ℕ} {M : Type*} (mon : MPCMonoid M W)
    (val : Fin N → M) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    mon.op (blockFold mon val a b) (blockFold mon val b c) = blockFold mon val a c := by
  dsimp only [blockFold]
  have hgen : ∀ (l : List (Fin N)),
      (∀ i j (hi : i < l.length) (hj : j < l.length), i < j → (l[i]'hi).val < (l[j]'hj).val) →
      mon.op
        (l.foldl (fun acc p ↦ if a ≤ p.val ∧ p.val < b then mon.op acc (val p) else acc) mon.one)
        (l.foldl (fun acc p ↦ if b ≤ p.val ∧ p.val < c then mon.op acc (val p) else acc) mon.one) =
        l.foldl (fun acc p ↦ if a ≤ p.val ∧ p.val < c then mon.op acc (val p) else acc)
          mon.one := by
    intro l
    induction l with
    | nil => intro _; exact mon.one_op mon.one
    | cons x l ih =>
      intro hord
      have hord_l : ∀ i j (hi : i < l.length) (hj : j < l.length),
          i < j → (l[i]'hi).val < (l[j]'hj).val := fun i j hi hj hij ↦
        hord (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
      have hgt : ∀ y ∈ l, x.val < y.val := by
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        exact hord 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ j)
      simp only [List.foldl_cons]
      have hstep : ∀ (P : Fin N → Prop) [DecidablePred P] (y : M),
          l.foldl (fun acc p ↦ if P p then mon.op acc (val p) else acc) y =
            mon.op y (l.foldl (fun acc p ↦ if P p then mon.op acc (val p) else acc) mon.one) := by
        intro P _ y
        have heq : ∀ z, l.foldl (fun acc p ↦ if P p then mon.op acc (val p) else acc) z =
            l.foldl (fun acc p ↦ mon.op acc (if P p then val p else mon.one)) z := by
          clear ih hord hord_l hgt
          intro z
          induction l generalizing z with
          | nil => rfl
          | cons u us ihu =>
            simp only [List.foldl_cons]
            split_ifs
            · exact ihu _
            · rw [mon.op_one]; exact ihu _
        have hsh := foldl_op_shift mon (fun p ↦ if P p then val p else mon.one) l y mon.one
        rw [heq y, heq mon.one, ← hsh, mon.op_one]
      by_cases h1 : a ≤ x.val ∧ x.val < b
      · have hnot2 : ¬(b ≤ x.val ∧ x.val < c) := by omega
        have h3 : a ≤ x.val ∧ x.val < c := by omega
        rw [ite_eq_left h1, ite_eq_right hnot2, ite_eq_left h3, mon.one_op,
          hstep (fun p ↦ a ≤ p.val ∧ p.val < b) (val x),
          hstep (fun p ↦ a ≤ p.val ∧ p.val < c) (val x),
          mon.op_assoc, ih hord_l]
      · by_cases h2 : b ≤ x.val ∧ x.val < c
        · have h3 : a ≤ x.val ∧ x.val < c := by omega
          have hfirst_one : l.foldl
              (fun acc p ↦ if a ≤ p.val ∧ p.val < b then mon.op acc (val p) else acc)
              mon.one = mon.one := by
            have hnone : ∀ y ∈ l, ¬(a ≤ y.val ∧ y.val < b) := fun y hy ↦ by
              have := hgt y hy; omega
            clear ih hord hord_l hstep hgt
            induction l with
            | nil => rfl
            | cons u us ihu =>
              simp only [List.foldl_cons, ite_eq_right (hnone u (List.mem_cons_self ..))]
              exact ihu fun y hy ↦ hnone y (List.mem_cons_of_mem u hy)
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, hfirst_one, mon.one_op, mon.one_op,
            hstep (fun p ↦ b ≤ p.val ∧ p.val < c) (val x),
            hstep (fun p ↦ a ≤ p.val ∧ p.val < c) (val x), ← ih hord_l, hfirst_one, mon.one_op]
        · have hnot3 : ¬(a ≤ x.val ∧ x.val < c) := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hnot3, ih hord_l]
  exact hgen (List.finRange N) fun i j hi hj hij ↦ by
    simp only [List.getElem_finRange]
    exact hij

/-- Local state maintained by each machine during `mpcTreeAllReduce`. -/
structure TreeReduceState (M : Type*) (H B : ℕ) where
  /-- Preserved local carry buffer (untouched by the tree all-reduce). -/
  carry : List ℕ
  /-- Current subtree aggregate on this machine. -/
  agg : M
  /-- Saved child prefix sums `childPref ℓ c = ⨁_{c' < c} agg(p + c' * B^ℓ)`. -/
  childPref : Fin H → Fin B → M
  /-- Computed global aggregate over all `N` machines. -/
  total : M
  /-- Computed exclusive prefix aggregate over all machines `< p`. -/
  exclPref : M

private def treeStateCodec {M : Type*} {W : ℕ} (mon : MPCMonoid M W) (H B : ℕ) :
    WordCodec (TreeReduceState M H B) where
  encode st :=
    let prefs : List (List ℕ) :=
      (List.finRange H).flatMap fun ℓ ↦ (List.finRange B).map fun c ↦
        mon.codec.encode (st.childPref ℓ c)
    encWordLists ([st.carry, mon.codec.encode st.agg, mon.codec.encode st.total,
      mon.codec.encode st.exclPref] ++ prefs)
  decode raw :=
    let xs := decWordLists raw
    let carry := xs.getD 0 []
    let agg := mon.codec.decode (xs.getD 1 [])
    let total := mon.codec.decode (xs.getD 2 [])
    let exclPref := mon.codec.decode (xs.getD 3 [])
    let childPref : Fin H → Fin B → M := fun ℓ c ↦
      mon.codec.decode (xs.getD (4 + ℓ.val * B + c.val) [])
    ⟨carry, agg, childPref, total, exclPref⟩
  left_inv st := by
    dsimp only
    rw [decWordLists_encWordLists]
    have hget : ∀ (ℓ : Fin H) (c : Fin B),
        ([st.carry, mon.codec.encode st.agg, mon.codec.encode st.total,
            mon.codec.encode st.exclPref] ++
          ((List.finRange H).flatMap fun ℓ ↦ (List.finRange B).map fun c ↦
            mon.codec.encode (st.childPref ℓ c))).getD (4 + ℓ.val * B + c.val) [] =
          mon.codec.encode (st.childPref ℓ c) := by
      intro ℓ c
      set prefs := (List.finRange H).flatMap fun ℓ ↦ (List.finRange B).map fun c ↦
        mon.codec.encode (st.childPref ℓ c)
      have hlen_p : prefs.length = H * B := by
        dsimp only [prefs]
        rw [List.length_flatMap]
        have hmap : ((List.finRange H).map fun ℓ ↦
            ((List.finRange B).map fun c ↦ mon.codec.encode (st.childPref ℓ c)).length) =
            List.replicate H B := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2; simp
        rw [hmap, List.sum_replicate, smul_eq_mul]
      have hidx : ℓ.val * B + c.val < prefs.length := by
        rw [hlen_p]
        have h1 : (ℓ.val + 1) * B ≤ H * B := Nat.mul_le_mul_right B ℓ.isLt
        have h2 : ℓ.val * B + B = (ℓ.val + 1) * B := by ring
        omega
      have hget_p : prefs[ℓ.val * B + c.val]'hidx = mon.codec.encode (st.childPref ℓ c) := by
        dsimp only [prefs]
        have haux : ∀ (n : ℕ) (f : Fin n → Fin B → List ℕ) (i : Fin n) (j : Fin B)
            (h : i.val * B + j.val <
              ((List.finRange n).flatMap fun a ↦ (List.finRange B).map fun b ↦ f a b).length),
            ((List.finRange n).flatMap fun a ↦ (List.finRange B).map fun b ↦ f a b)[
              i.val * B + j.val]'h = f i j := by
          intro n
          induction n with
          | zero => intro _ i; exact Fin.elim0 i
          | succ n ih =>
            intro f i j h
            revert h
            rw [List.finRange_succ, List.flatMap_cons]
            intro h
            have hhead_len : ((List.finRange B).map fun b ↦ f 0 b).length = B := by simp
            revert h
            refine Fin.cases ?_ ?_ i
            · intro h
              simp only [Fin.val_zero, zero_mul, zero_add] at h ⊢
              rw [List.getElem_append_left (by omega)]
              simp
            · intro i' h
              simp only [Fin.val_succ, Nat.succ_mul] at h ⊢
              rw [List.getElem_append_right (by omega)]
              have hsub : i'.val * B + B + j.val - ((List.finRange B).map fun b ↦ f 0 b).length =
                  i'.val * B + j.val := by rw [hhead_len]; omega
              simp only [hsub, List.flatMap_map]
              exact ih (fun a b ↦ f a.succ b) i' j _
        exact haux H (fun a b ↦ mon.codec.encode (st.childPref a b)) ℓ c hidx
      have hlt_all : 4 + ℓ.val * B + c.val <
          ([st.carry, mon.codec.encode st.agg, mon.codec.encode st.total,
            mon.codec.encode st.exclPref] ++ prefs).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      simp only [List.getD, List.getElem?_eq_getElem hlt_all, Option.getD_some]
      have hge4 : 4 ≤ 4 + ℓ.val * B + c.val := by omega
      rw [List.getElem_append_right (by simpa using hge4)]
      have hsub : 4 + ℓ.val * B + c.val - 4 = ℓ.val * B + c.val := by omega
      simpa [hsub] using hget_p
    cases st with
    | mk carry agg childPref total exclPref =>
      simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
        mon.codec.left_inv]
      congr 1
      funext ℓ c
      rw [show (carry :: mon.codec.encode agg :: mon.codec.encode total ::
          mon.codec.encode exclPref ::
          (List.finRange H).flatMap fun ℓ ↦ (List.finRange B).map fun c ↦
            mon.codec.encode (childPref ℓ c)) =
          [carry, mon.codec.encode agg, mon.codec.encode total, mon.codec.encode exclPref] ++
            (List.finRange H).flatMap fun ℓ ↦ (List.finRange B).map fun c ↦
              mon.codec.encode (childPref ℓ c) by rfl]
      rw [hget ℓ c, mon.codec.left_inv]

private theorem treeStateCodec_length_le {M : Type*} {W : ℕ} (mon : MPCMonoid M W) (H B : ℕ)
    (st : TreeReduceState M H B) :
    ((treeStateCodec mon H B).encode st).length ≤
      st.carry.length + 1 + (3 + H * B) * (W + 1) := by
  dsimp only [treeStateCodec]
  rw [encWordLists_length, List.map_append, List.sum_append]
  have h1 : ([st.carry, mon.codec.encode st.agg, mon.codec.encode st.total,
      mon.codec.encode st.exclPref].map fun l ↦ l.length + 1).sum ≤
      st.carry.length + 1 + 3 * (W + 1) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have ha := mon.width_le st.agg
    have ht := mon.width_le st.total
    have he := mon.width_le st.exclPref
    omega
  have h2 : (((List.finRange H).flatMap fun ℓ ↦ (List.finRange B).map fun c ↦
      mon.codec.encode (st.childPref ℓ c)).map fun l ↦ l.length + 1).sum ≤
      H * B * (W + 1) := by
    set L := (List.finRange H).flatMap fun ℓ ↦ (List.finRange B).map fun c ↦
      mon.codec.encode (st.childPref ℓ c)
    have hlen : L.length = H * B := by
      dsimp only [L]
      rw [List.length_flatMap]
      have hmap : ((List.finRange H).map fun ℓ ↦
          ((List.finRange B).map fun c ↦ mon.codec.encode (st.childPref ℓ c)).length) =
          List.replicate H B := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      rw [hmap, List.sum_replicate, smul_eq_mul]
    have hmem : ∀ l ∈ L, l.length + 1 ≤ W + 1 := by
      intro l hl
      dsimp only [L] at hl
      rw [List.mem_flatMap] at hl
      obtain ⟨ℓ, _, hl⟩ := hl
      rw [List.mem_map] at hl
      obtain ⟨c, _, rfl⟩ := hl
      exact Nat.add_le_add_right (mon.width_le _) 1
    have hsum_le : ∀ (xs : List (List ℕ)), (∀ l ∈ xs, l.length + 1 ≤ W + 1) →
        (xs.map fun l ↦ l.length + 1).sum ≤ xs.length * (W + 1) := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hx
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1' := hx x (List.mem_cons_self ..)
        have h2' := ih fun y hy ↦ hx y (List.mem_cons_of_mem x hy)
        rw [Nat.succ_mul]
        omega
    exact (hsum_le L hmem).trans (by rw [hlen])
  have hmul : (3 + H * B) * (W + 1) = 3 * (W + 1) + H * B * (W + 1) := by ring
  omega

private def treeUpMsgCodec {M : Type*} {W : ℕ} (mon : MPCMonoid M W) :
    WordCodec (ℕ × M) where
  encode x := x.1 :: mon.codec.encode x.2
  decode
    | [] => (0, mon.one)
    | c :: rest => (c, mon.codec.decode rest)
  left_inv x := by simp [mon.codec.left_inv]

private def treeDownMsgCodec {M : Type*} {W : ℕ} (mon : MPCMonoid M W) :
    WordCodec (M × M) where
  encode x := encPair (mon.codec.encode x.1) (mon.codec.encode x.2)
  decode raw :=
    let p := decPair raw
    (mon.codec.decode p.1, mon.codec.decode p.2)
  left_inv x := by simp [decPair_encPair, mon.codec.left_inv]

/-- Single up-sweep round `ℓ < H` of the in-place `B`-ary tree all-reduce. -/
def mpcTreeUpRound {N S W : ℕ} {M : Type*} (mon : MPCMonoid M W) (H B : ℕ)
    (ℓ : Fin H) : MPCProtocol N S 1 (Fin N → List ℕ) :=
  typedRound (S := S) (treeStateCodec mon H B) (treeUpMsgCodec mon)
    (fun p st ↦
      (st, if B ^ ℓ.val ∣ p.val then
        let step := B ^ (ℓ.val + 1)
        let parentVal := (p.val / step) * step
        let childIdx := (p.val / B ^ ℓ.val) % B
        if hp : parentVal < N then [(⟨parentVal, hp⟩, (childIdx, st.agg))] else []
      else []))
    (fun q st inbox ↦
      if B ^ (ℓ.val + 1) ∣ q.val then
        let slotVal : Fin B → M := fun c ↦
          match inbox.find? fun msg ↦ msg.2.1 == c.val with
          | none => mon.one
          | some msg => msg.2.2
        let prefAt : Fin B → M := fun c ↦
          (List.finRange B).foldl
            (fun acc c' ↦ if c'.val < c.val then mon.op acc (slotVal c') else acc)
            mon.one
        let newAgg := (List.finRange B).foldl (fun acc c' ↦ mon.op acc (slotVal c')) mon.one
        { st with
          agg := newAgg
          childPref := fun ℓ' c ↦ if ℓ' = ℓ then prefAt c else st.childPref ℓ' c }
      else st)

/-- Single down-sweep round `r < H` (level `ℓ = H - 1 - r`) of the in-place `B`-ary tree
all-reduce. -/
def mpcTreeDownRound {N S W : ℕ} {M : Type*} (mon : MPCMonoid M W) (H B : ℕ)
    (r : Fin H) : MPCProtocol N S 1 (Fin N → List ℕ) :=
  let ℓ : Fin H := ⟨H - 1 - r.val, by omega⟩
  typedRound (S := S) (treeStateCodec mon H B) (treeDownMsgCodec mon)
    (fun q st ↦
      (st, if B ^ (ℓ.val + 1) ∣ q.val then
        let totVal := if r.val = 0 then st.agg else st.total
        let exclVal := if r.val = 0 then mon.one else st.exclPref
        (List.finRange B).filterMap fun c ↦
          let childVal := q.val + c.val * B ^ ℓ.val
          if h : childVal < N then
            some (⟨childVal, h⟩, (totVal, mon.op exclVal (st.childPref ℓ c)))
          else none
      else []))
    (fun p st inbox ↦
      if B ^ ℓ.val ∣ p.val then
        match inbox with
        | [] => st
        | msg :: _ => { st with total := msg.2.1, exclPref := msg.2.2 }
      else st)

/-- Full `2 H`-round in-place deterministic `B`-ary tree all-reduce and exclusive prefix-sum
protocol. Expects each machine `p` to hold `encPair (carry p) (mon.codec.encode (val p))` and
returns `encWordLists [carry p, mon.codec.encode (total), mon.codec.encode (exclPref p)]`. -/
def mpcTreeAllReduce {N S W : ℕ} {M : Type*} (mon : MPCMonoid M W) (H B : ℕ) :
    MPCProtocol N S (H + H) (Fin N → List ℕ) :=
  let initP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let p := decPair raw
      (treeStateCodec mon H B).encode
        ⟨p.1, mon.codec.decode p.2, fun _ _ ↦ mon.one, mon.one, mon.one⟩
  let upP : MPCProtocol N S (H * 1) (Fin N → List ℕ) :=
    MPCProtocol.iter H fun ℓ ↦ mpcTreeUpRound mon H B ℓ
  let downP : MPCProtocol N S (H * 1) (Fin N → List ℕ) :=
    MPCProtocol.iter H fun r ↦ mpcTreeDownRound mon H B r
  let finP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let st := (treeStateCodec mon H B).decode raw
      encWordLists [st.carry, mon.codec.encode st.total, mon.codec.encode st.exclPref]
  (((initP.seq (upP.castRounds (Nat.mul_one H))).seq
      (downP.castRounds (Nat.mul_one H))).seq finP).castRounds (by omega)

private theorem blockFold_eq_all_of_ge {N W : ℕ} {M : Type*} (mon : MPCMonoid M W)
    (val : Fin N → M) {b : ℕ} (hb : N ≤ b) :
    blockFold mon val 0 b = blockFold mon val 0 N := by
  dsimp only [blockFold]
  congr 1; funext acc p
  have h1 : 0 ≤ p.val ∧ p.val < b := ⟨Nat.zero_le _, lt_of_lt_of_le p.isLt hb⟩
  have h2 : 0 ≤ p.val ∧ p.val < N := ⟨Nat.zero_le _, p.isLt⟩
  rw [ite_eq_left h1, ite_eq_left h2]

private theorem foldl_finRange_blockFold {N W : ℕ} {M : Type*} (mon : MPCMonoid M W)
    (val : Fin N → M) (q step : ℕ) :
    ∀ (B : ℕ),
      (List.finRange B).foldl
        (fun acc c ↦ mon.op acc (blockFold mon val (q + c.val * step) (q + (c.val + 1) * step)))
        mon.one = blockFold mon val q (q + B * step)
  | 0 => by
      simp only [List.finRange_zero, List.foldl_nil, zero_mul, add_zero]
      exact (blockFold_eq_one_of_ge mon val le_rfl).symm
  | B + 1 => by
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_map]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [foldl_finRange_blockFold mon val q step B]
      exact blockFold_split mon val (Nat.le_add_right q _)
        (Nat.add_le_add_left (Nat.mul_le_mul_right step (Nat.le_succ B)) q)

private theorem foldl_finRange_lt_blockFold {N W : ℕ} {M : Type*} (mon : MPCMonoid M W)
    (val : Fin N → M) (q step B : ℕ) (c : Fin B) :
    (List.finRange B).foldl
      (fun acc c' ↦
        if c'.val < c.val then
          mon.op acc (blockFold mon val (q + c'.val * step) (q + (c'.val + 1) * step))
        else acc)
      mon.one = blockFold mon val q (q + c.val * step) := by
  have haux : ∀ (k : ℕ) (hk : k ≤ B),
      (List.finRange k).foldl
        (fun acc i ↦
          if i.val < c.val then
            mon.op acc (blockFold mon val (q + i.val * step) (q + (i.val + 1) * step))
          else acc)
        mon.one = blockFold mon val q (q + min k c.val * step) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.finRange_zero, List.foldl_nil, Nat.zero_min, zero_mul, add_zero]
      exact (blockFold_eq_one_of_ge mon val le_rfl).symm
    | succ k ih =>
      intro hk
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_map]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      by_cases hkc : k < c.val
      · rw [ite_eq_left hkc, Nat.min_eq_left (Nat.le_of_lt hkc), Nat.min_eq_left hkc]
        exact blockFold_split mon val (Nat.le_add_right q _)
          (Nat.add_le_add_left (Nat.mul_le_mul_right step (Nat.le_succ k)) q)
      · rw [ite_eq_right hkc, Nat.min_eq_right (Nat.le_of_not_lt hkc),
          Nat.min_eq_right (Nat.le_trans (Nat.le_of_not_lt hkc) (Nat.le_succ k))]
  simpa [Nat.min_eq_right (Nat.le_of_lt c.isLt)] using haux B le_rfl

private theorem list_sum_le_of_forall_le {α : Type*} (f : α → ℕ) (K : ℕ) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ K) → (l.map f).sum ≤ l.length * K
  | [], _ => by simp
  | x :: xs, hx => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hx x (List.mem_cons_self ..)
      have h2 := list_sum_le_of_forall_le f K xs fun y hy ↦ hx y (List.mem_cons_of_mem x hy)
      omega

private theorem upInbox_spec {N W H B : ℕ} {M : Type*} (mon : MPCMonoid M W)
    (hB : 2 ≤ B) (ℓ : Fin H) (st : Fin N → TreeReduceState M H B) (q : Fin N) :
    let sendFn := fun (p : Fin N) (s : TreeReduceState M H B) ↦
      if B ^ ℓ.val ∣ p.val then
        let step := B ^ (ℓ.val + 1)
        let parentVal := (p.val / step) * step
        let childIdx := (p.val / B ^ ℓ.val) % B
        if hp : parentVal < N then [(⟨parentVal, hp⟩, (childIdx, s.agg))] else []
      else []
    let inQ := (List.finRange N).flatMap fun p ↦
      (sendFn p (st p)).filterMap fun msg ↦ if msg.1 = q then some (p, msg.2) else none
    inQ.length ≤ B ∧
    (B ^ (ℓ.val + 1) ∣ q.val → ∀ c : Fin B,
      (match inQ.find? fun msg ↦ msg.2.1 == c.val with
        | none => mon.one
        | some msg => msg.2.2) =
      if h : q.val + c.val * B ^ ℓ.val < N then (st ⟨q.val + c.val * B ^ ℓ.val, h⟩).agg
      else mon.one) := by
  intro sendFn inQ
  have hBpos : 0 < B := by omega
  have hpow_pos : 0 < B ^ ℓ.val := Nat.pow_pos hBpos
  have hstep_pos : 0 < B ^ (ℓ.val + 1) := Nat.pow_pos hBpos
  have hmem_iff : ∀ msg, msg ∈ inQ ↔
      ∃ (p : Fin N), B ^ ℓ.val ∣ p.val ∧
        (p.val / B ^ (ℓ.val + 1)) * B ^ (ℓ.val + 1) = q.val ∧
        msg = (p, ((p.val / B ^ ℓ.val) % B, (st p).agg)) := by
    intro msg
    dsimp only [inQ, sendFn]
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨p, _, hm⟩
      split_ifs at hm with hdiv hp
      · simp only [List.filterMap_cons, List.filterMap_nil] at hm
        split_ifs at hm with heq
        · simp only [List.mem_singleton] at hm
          exact ⟨p, hdiv, congrArg Fin.val heq, hm⟩
        · simp at hm
      · simp at hm
      · simp at hm
    · rintro ⟨p, hdiv, hpar, rfl⟩
      refine ⟨p, List.mem_finRange p, ?_⟩
      have hp_lt : (p.val / B ^ (ℓ.val + 1)) * B ^ (ℓ.val + 1) < N := hpar ▸ q.isLt
      rw [ite_eq_left hdiv, dite_eq_left hp_lt]
      simp only [List.filterMap_cons, List.filterMap_nil,
        ite_eq_left (Fin.ext hpar : (⟨_, hp_lt⟩ : Fin N) = q), List.mem_singleton]
  have hnd : inQ.Nodup := by
    have hsub : ∀ p : Fin N, ((sendFn p (st p)).filterMap fun msg ↦
        if msg.1 = q then some (p, msg.2) else none).Nodup := by
      intro p
      dsimp only [sendFn]
      split_ifs <;> simp only [List.filterMap_cons, List.filterMap_nil]
      · split_ifs <;> simp
      · exact List.nodup_nil
      · exact List.nodup_nil
    refine List.nodup_flatMap.mpr ⟨fun p _ ↦ hsub p, ?_⟩
    exact (List.nodup_finRange N).pairwise_of_forall_ne fun p₁ _ p₂ _ hne x hx₁ hx₂ ↦ by
      have h1 : x.1 = p₁ := by
        dsimp only [sendFn] at hx₁
        split_ifs at hx₁ <;> simp only [List.filterMap_cons, List.filterMap_nil] at hx₁
        · split_ifs at hx₁
          · simp only [List.mem_singleton] at hx₁; rw [hx₁]
          · simp at hx₁
        · simp at hx₁
        · simp at hx₁
      have h2 : x.1 = p₂ := by
        dsimp only [sendFn] at hx₂
        split_ifs at hx₂ <;> simp only [List.filterMap_cons, List.filterMap_nil] at hx₂
        · split_ifs at hx₂
          · simp only [List.mem_singleton] at hx₂; rw [hx₂]
          · simp at hx₂
        · simp at hx₂
        · simp at hx₂
      exact hne (h1.symm.trans h2)
  have hdecomp : ∀ (p : Fin N), B ^ ℓ.val ∣ p.val →
      (p.val / B ^ (ℓ.val + 1)) * B ^ (ℓ.val + 1) = q.val →
      p.val = q.val + ((p.val / B ^ ℓ.val) % B) * B ^ ℓ.val := by
    intro p hdiv hpar
    have h1 : p.val / B ^ (ℓ.val + 1) = (p.val / B ^ ℓ.val) / B := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have h2 : (p.val / B ^ ℓ.val) = ((p.val / B ^ ℓ.val) / B) * B + (p.val / B ^ ℓ.val) % B := by
      rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
    have h3 : p.val = (p.val / B ^ ℓ.val) * B ^ ℓ.val := (Nat.div_mul_cancel hdiv).symm
    calc p.val = (p.val / B ^ ℓ.val) * B ^ ℓ.val := h3
      _ = (((p.val / B ^ ℓ.val) / B) * B + (p.val / B ^ ℓ.val) % B) * B ^ ℓ.val := by rw [← h2]
      _ = ((p.val / B ^ (ℓ.val + 1)) * B ^ (ℓ.val + 1)) +
            ((p.val / B ^ ℓ.val) % B) * B ^ ℓ.val := by rw [h1, pow_succ]; ring
      _ = q.val + ((p.val / B ^ ℓ.val) % B) * B ^ ℓ.val := by rw [hpar]
  constructor
  · classical
    rw [← List.toFinset_card_of_nodup hnd]
    have hcard : inQ.toFinset.card ≤ Fintype.card (Fin B) := by
      refine Finset.card_le_card_of_injOn (fun msg ↦ (⟨msg.2.1 % B, Nat.mod_lt _ hBpos⟩ : Fin B))
        (fun _ _ ↦ Finset.mem_univ _) ?_
      intro m₁ hm₁ m₂ hm₂ heq
      obtain ⟨p₁, hd₁, hp₁, rfl⟩ := (hmem_iff m₁).mp (List.mem_toFinset.mp (Finset.mem_coe.mp hm₁))
      obtain ⟨p₂, hd₂, hp₂, rfl⟩ := (hmem_iff m₂).mp (List.mem_toFinset.mp (Finset.mem_coe.mp hm₂))
      have hmod : (p₁.val / B ^ ℓ.val) % B = (p₂.val / B ^ ℓ.val) % B := by
        have := congrArg Fin.val heq
        simpa [Nat.mod_mod] using this
      have hp_eq : p₁ = p₂ := Fin.ext (by rw [hdecomp p₁ hd₁ hp₁, hdecomp p₂ hd₂ hp₂, hmod])
      subst hp_eq; rfl
    simpa [Fintype.card_fin] using hcard
  · intro hq_div c
    cases hfind : inQ.find? fun msg ↦ msg.2.1 == c.val with
    | none =>
      split_ifs with hlt
      · exfalso
        let p : Fin N := ⟨q.val + c.val * B ^ ℓ.val, hlt⟩
        have hdiv_p : B ^ ℓ.val ∣ p.val := by
          obtain ⟨k, hk⟩ := hq_div
          refine ⟨k * B + c.val, ?_⟩
          dsimp only [p]; rw [hk, pow_succ]; ring
        have hpar_p : (p.val / B ^ (ℓ.val + 1)) * B ^ (ℓ.val + 1) = q.val := by
          obtain ⟨k, hk⟩ := hq_div
          have hrem : c.val * B ^ ℓ.val < B ^ (ℓ.val + 1) := by
            rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right c.isLt hpow_pos
          have hdiv' : p.val / B ^ (ℓ.val + 1) = k := by
            dsimp only [p]; rw [hk, Nat.mul_add_div hstep_pos, Nat.div_eq_of_lt hrem, add_zero]
          rw [hdiv', hk, mul_comm]
        have hc_p : (p.val / B ^ ℓ.val) % B = c.val := by
          obtain ⟨k, hk⟩ := hq_div
          have hdiv' : p.val / B ^ ℓ.val = k * B + c.val := by
            dsimp only [p]
            have heq : q.val + c.val * B ^ ℓ.val = (k * B + c.val) * B ^ ℓ.val := by
              rw [hk, pow_succ]; ring
            rw [heq, Nat.mul_div_cancel _ hpow_pos]
          rw [hdiv', Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]
        have hmem : (p, (c.val, (st p).agg)) ∈ inQ :=
          (hmem_iff _).mpr ⟨p, hdiv_p, hpar_p, by rw [hc_p]⟩
        have hbad := List.find?_eq_none.mp hfind _ hmem
        simp at hbad
      · rfl
    | some msg =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred : msg.2.1 = c.val := by simpa using List.find?_some hfind
      obtain ⟨p, hdiv, hpar, rfl⟩ := (hmem_iff msg).mp hmem
      dsimp only at hpred
      have hp_val : p.val = q.val + c.val * B ^ ℓ.val := by
        rw [hdecomp p hdiv hpar, hpred]
      have hlt : q.val + c.val * B ^ ℓ.val < N := hp_val ▸ p.isLt
      rw [dite_eq_left hlt]
      have hp_eq : p = ⟨q.val + c.val * B ^ ℓ.val, hlt⟩ := Fin.ext hp_val
      rw [hp_eq]

private theorem downInbox_spec {N W H B : ℕ} {M : Type*} (mon : MPCMonoid M W)
    (hB : 2 ≤ B) (r : Fin H) (st : Fin N → TreeReduceState M H B) (p : Fin N) :
    let ℓ : Fin H := ⟨H - 1 - r.val, by omega⟩
    let sendFn := fun (q : Fin N) (s : TreeReduceState M H B) ↦
      if B ^ (ℓ.val + 1) ∣ q.val then
        let totVal := if r.val = 0 then s.agg else s.total
        let exclVal := if r.val = 0 then mon.one else s.exclPref
        (List.finRange B).filterMap fun c ↦
          let childVal := q.val + c.val * B ^ ℓ.val
          if h : childVal < N then
            some (⟨childVal, h⟩, (totVal, mon.op exclVal (s.childPref ℓ c)))
          else none
      else []
    let inP := (List.finRange N).flatMap fun q ↦
      (sendFn q (st q)).filterMap fun msg ↦ if msg.1 = p then some (q, msg.2) else none
    inP.length ≤ 1 ∧
    (B ^ ℓ.val ∣ p.val →
      let qVal := (p.val / B ^ (ℓ.val + 1)) * B ^ (ℓ.val + 1)
      let cVal := (p.val / B ^ ℓ.val) % B
      ∃ (hq : qVal < N) (hc : cVal < B),
        let q : Fin N := ⟨qVal, hq⟩
        let totVal := if r.val = 0 then (st q).agg else (st q).total
        let exclVal := if r.val = 0 then mon.one else (st q).exclPref
        inP = [(q, (totVal, mon.op exclVal ((st q).childPref ℓ ⟨cVal, hc⟩)))]) := by
  intro ℓ sendFn inP
  have hBpos : 0 < B := by omega
  have hpow_pos : 0 < B ^ ℓ.val := Nat.pow_pos hBpos
  have hstep_pos : 0 < B ^ (ℓ.val + 1) := Nat.pow_pos hBpos
  have huniq : ∀ (q : Fin N) (c : Fin B), B ^ (ℓ.val + 1) ∣ q.val →
      q.val + c.val * B ^ ℓ.val = p.val →
      q.val = (p.val / B ^ (ℓ.val + 1)) * B ^ (ℓ.val + 1) ∧
      c.val = (p.val / B ^ ℓ.val) % B := by
    intro q c hdiv heq
    obtain ⟨k, hk⟩ := hdiv
    have hrem : c.val * B ^ ℓ.val < B ^ (ℓ.val + 1) := by
      rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right c.isLt hpow_pos
    have hq_eq : p.val / B ^ (ℓ.val + 1) = k := by
      rw [← heq, hk, Nat.mul_add_div hstep_pos, Nat.div_eq_of_lt hrem, add_zero]
    have hc_eq : p.val / B ^ ℓ.val = k * B + c.val := by
      have h1 : p.val = (k * B + c.val) * B ^ ℓ.val := by rw [← heq, hk, pow_succ]; ring
      rw [h1, Nat.mul_div_cancel _ hpow_pos]
    refine ⟨by rw [hq_eq, hk, mul_comm], ?_⟩
    rw [hc_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]
  have hsingle : ∀ q : Fin N,
      ((sendFn q (st q)).filterMap fun msg ↦ if msg.1 = p then some (q, msg.2) else none) =
      if hq : B ^ (ℓ.val + 1) ∣ q.val ∧ B ^ ℓ.val ∣ p.val ∧
          q.val = (p.val / B ^ (ℓ.val + 1)) * B ^ (ℓ.val + 1) then
        let totVal := if r.val = 0 then (st q).agg else (st q).total
        let exclVal := if r.val = 0 then mon.one else (st q).exclPref
        [(q, (totVal, mon.op exclVal ((st q).childPref ℓ
          ⟨(p.val / B ^ ℓ.val) % B, Nat.mod_lt _ hBpos⟩)))]
      else [] := by
    intro q
    dsimp only [sendFn]
    by_cases hqdiv : B ^ (ℓ.val + 1) ∣ q.val
    · rw [ite_eq_left hqdiv]
      set totVal := if r.val = 0 then (st q).agg else (st q).total
      set exclVal := if r.val = 0 then mon.one else (st q).exclPref
      have hfm : ∀ (cs : List (Fin B)),
          ((cs.filterMap fun c ↦
            if h : q.val + c.val * B ^ ℓ.val < N then
              some (⟨q.val + c.val * B ^ ℓ.val, h⟩,
                (totVal, mon.op exclVal ((st q).childPref ℓ c)))
            else none).filterMap fun msg ↦ if msg.1 = p then some (q, msg.2) else none) =
          cs.filterMap fun c ↦
            if q.val + c.val * B ^ ℓ.val = p.val then
              some (q, (totVal, mon.op exclVal ((st q).childPref ℓ c)))
            else none := by
        intro cs
        induction cs with
        | nil => rfl
        | cons c cs ih =>
          simp only [List.filterMap_cons]
          by_cases hlt : q.val + c.val * B ^ ℓ.val < N
          · rw [dite_eq_left hlt, List.filterMap_cons]
            by_cases heq : q.val + c.val * B ^ ℓ.val = p.val
            · have hfin : (⟨q.val + c.val * B ^ ℓ.val, hlt⟩ : Fin N) = p := Fin.ext heq
              rw [ite_eq_left hfin, ite_eq_left heq]; exact congrArg _ ih
            · have hfin : (⟨q.val + c.val * B ^ ℓ.val, hlt⟩ : Fin N) ≠ p :=
                fun h ↦ heq (congrArg Fin.val h)
              rw [ite_eq_right hfin, ite_eq_right heq]; exact ih
          · have hne : q.val + c.val * B ^ ℓ.val ≠ p.val := fun h ↦ hlt (h ▸ p.isLt)
            rw [dite_eq_right hlt, ite_eq_right hne]; exact ih
      rw [hfm (List.finRange B)]
      by_cases hcond : B ^ ℓ.val ∣ p.val ∧ q.val = (p.val / B ^ (ℓ.val + 1)) * B ^ (ℓ.val + 1)
      · rw [dite_eq_left ⟨hqdiv, hcond⟩]
        let c₀ : Fin B := ⟨(p.val / B ^ ℓ.val) % B, Nat.mod_lt _ hBpos⟩
        have hc₀_eq : q.val + c₀.val * B ^ ℓ.val = p.val := by
          have h1 : p.val / B ^ (ℓ.val + 1) = (p.val / B ^ ℓ.val) / B := by
            rw [pow_succ, Nat.div_div_eq_div_mul]
          have h2 : p.val / B ^ ℓ.val =
              ((p.val / B ^ ℓ.val) / B) * B + (p.val / B ^ ℓ.val) % B := by
            rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
          have h3 : p.val = (p.val / B ^ ℓ.val) * B ^ ℓ.val := (Nat.div_mul_cancel hcond.1).symm
          dsimp only [c₀]
          rw [hcond.2, h1]
          conv_rhs => rw [h3]
          calc ((p.val / B ^ ℓ.val) / B) * B ^ (ℓ.val + 1) +
                ((p.val / B ^ ℓ.val) % B) * B ^ ℓ.val
              = (((p.val / B ^ ℓ.val) / B) * B + (p.val / B ^ ℓ.val) % B) * B ^ ℓ.val := by
                rw [pow_succ]; ring
            _ = (p.val / B ^ ℓ.val) * B ^ ℓ.val := by rw [← h2]
        have honly : ∀ c : Fin B, q.val + c.val * B ^ ℓ.val = p.val ↔ c = c₀ := fun c ↦
          ⟨fun h ↦ Fin.ext (huniq q c hqdiv h).2, fun h ↦ h ▸ hc₀_eq⟩
        have hfilt_one : ∀ (cs : List (Fin B)), cs.Nodup →
            (cs.filterMap fun c ↦
              if q.val + c.val * B ^ ℓ.val = p.val then
                some (q, (totVal, mon.op exclVal ((st q).childPref ℓ c)))
              else none) =
            if c₀ ∈ cs then [(q, (totVal, mon.op exclVal ((st q).childPref ℓ c₀)))] else [] := by
          intro cs
          induction cs with
          | nil => intro _; simp
          | cons c cs ih =>
            intro hnd
            rw [List.nodup_cons] at hnd
            simp only [List.filterMap_cons, List.mem_cons]
            by_cases hc : c = c₀
            · subst hc
              rw [ite_eq_left hc₀_eq, ih hnd.2, ite_eq_right hnd.1, ite_eq_left (Or.inl rfl)]
            · rw [ite_eq_right (fun h ↦ hc ((honly c).mp h)), ih hnd.2]
              by_cases hmem : c₀ ∈ cs
              · rw [ite_eq_left hmem, ite_eq_left (Or.inr hmem)]
              · rw [ite_eq_right hmem, ite_eq_right (by tauto)]
        rw [hfilt_one _ (List.nodup_finRange B), ite_eq_left (List.mem_finRange c₀)]
      · rw [dite_eq_right (fun h ↦ hcond h.2)]
        rw [List.filterMap_eq_nil_iff]
        intro c _
        have hne : q.val + c.val * B ^ ℓ.val ≠ p.val := by
          intro heq
          have hu := huniq q c hqdiv heq
          have hdiv_p : B ^ ℓ.val ∣ p.val := by
            obtain ⟨k, hk⟩ := hqdiv
            exact ⟨k * B + c.val, by rw [← heq, hk, pow_succ]; ring⟩
          exact hcond ⟨hdiv_p, hu.1⟩
        exact ite_eq_right hne
    · rw [ite_eq_right hqdiv, dite_eq_right (fun h ↦ hqdiv h.1)]
      rfl
  have hflat : ∀ (qs : List (Fin N)), qs.Nodup →
      (qs.flatMap fun q ↦ (sendFn q (st q)).filterMap fun msg ↦
        if msg.1 = p then some (q, msg.2) else none) =
      if hdiv : B ^ ℓ.val ∣ p.val then
        let qVal := (p.val / B ^ (ℓ.val + 1)) * B ^ (ℓ.val + 1)
        if hq : qVal < N then
          let q : Fin N := ⟨qVal, hq⟩
          if q ∈ qs then
            let totVal := if r.val = 0 then (st q).agg else (st q).total
            let exclVal := if r.val = 0 then mon.one else (st q).exclPref
            [(q, (totVal, mon.op exclVal ((st q).childPref ℓ
              ⟨(p.val / B ^ ℓ.val) % B, Nat.mod_lt _ hBpos⟩)))]
          else []
        else []
      else [] := by
    intro qs
    induction qs with
    | nil =>
      intro _
      simp only [List.flatMap_nil, List.not_mem_nil, ↓reduceIte]
      split_ifs <;> rfl
    | cons q qs ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, hsingle q, ih hnd.2]
      by_cases hdiv : B ^ ℓ.val ∣ p.val
      · have hqVal_le : (p.val / B ^ (ℓ.val + 1)) * B ^ (ℓ.val + 1) ≤ p.val :=
          Nat.div_mul_le_self _ _
        have hq_lt : (p.val / B ^ (ℓ.val + 1)) * B ^ (ℓ.val + 1) < N :=
          lt_of_le_of_lt hqVal_le p.isLt
        simp only [dite_eq_left hdiv, dite_eq_left hq_lt]
        set q₀ : Fin N := ⟨(p.val / B ^ (ℓ.val + 1)) * B ^ (ℓ.val + 1), hq_lt⟩
        have hq₀_div : B ^ (ℓ.val + 1) ∣ q₀.val := Nat.dvd_mul_left _ _
        by_cases hqq : q = q₀
        · subst hqq
          rw [dite_eq_left ⟨hq₀_div, hdiv, rfl⟩, ite_eq_right hnd.1,
            ite_eq_left (List.mem_cons_self ..), List.append_nil]
        · have hne : q.val ≠ q₀.val := fun hv ↦ hqq (Fin.ext hv)
          rw [dite_eq_right (fun h ↦ hne h.2.2), List.nil_append]
          by_cases hmem : q₀ ∈ qs
          · rw [ite_eq_left hmem, ite_eq_left (List.mem_cons_of_mem q hmem)]
          · rw [ite_eq_right hmem, ite_eq_right (by simp [Ne.symm hqq, hmem])]
      · rw [dite_eq_right hdiv, dite_eq_right hdiv, dite_eq_right (fun h ↦ hdiv h.2.1),
          List.nil_append]
  have hinP_eq := hflat (List.finRange N) (List.nodup_finRange N)
  constructor
  · rw [show inP = (List.finRange N).flatMap fun q ↦
      (sendFn q (st q)).filterMap fun msg ↦ if msg.1 = p then some (q, msg.2) else none
      from rfl, hinP_eq]
    by_cases hdiv : B ^ ℓ.val ∣ p.val
    · have hqVal_lt : (p.val / B ^ (ℓ.val + 1)) * B ^ (ℓ.val + 1) < N :=
        lt_of_le_of_lt (Nat.div_mul_le_self _ _) p.isLt
      rw [dite_eq_left hdiv, dite_eq_left hqVal_lt, ite_eq_left (List.mem_finRange _)]
      simp
    · rw [dite_eq_right hdiv]; simp
  · intro hdiv
    have hqVal_lt : (p.val / B ^ (ℓ.val + 1)) * B ^ (ℓ.val + 1) < N :=
      lt_of_le_of_lt (Nat.div_mul_le_self _ _) p.isLt
    refine ⟨hqVal_lt, Nat.mod_lt _ hBpos, ?_⟩
    change inP = _
    rw [show inP = (List.finRange N).flatMap fun q ↦
      (sendFn q (st q)).filterMap fun msg ↦ if msg.1 = p then some (q, msg.2) else none
      from rfl, hinP_eq, dite_eq_left hdiv, dite_eq_left hqVal_lt,
      ite_eq_left (List.mem_finRange _)]

/-- Strict `ValidOn` and exact output specification of `mpcTreeAllReduce`: in `2 H` synchronous
rounds with per-machine capacity `S ≥ max (W_carry + 1 + (3 + H * B) * (W + 1)) (B * (2 * W + 2))`,
every machine `p` preserves `carry p` and obtains the exact global aggregate `blockFold mon val 0 N`
and exact exclusive prefix aggregate `blockFold mon val 0 p.val`. -/
theorem mpcTreeAllReduce_correct_and_valid {N S W H B W_carry : ℕ} {M : Type*}
    (mon : MPCMonoid M W) (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H)
    (carry : Fin N → List ℕ) (val : Fin N → M)
    (hcarry : ∀ p, (carry p).length ≤ W_carry)
    (hS1 : W_carry + 1 + (3 + H * B) * (W + 1) ≤ S)
    (hS2 : B * (2 * W + 2) ≤ S) :
    let input := fun p ↦ encPair (carry p) (mon.codec.encode (val p))
    let P := mpcTreeAllReduce (N := N) (S := S) mon H B
    P.ValidOn input ∧
    ∀ p : Fin N, P.finalState input p =
      encWordLists [carry p, mon.codec.encode (blockFold mon val 0 N),
        mon.codec.encode (blockFold mon val 0 p.val)] := by
  intro input P
  set cSt := treeStateCodec mon H B
  set st0 : Fin N → TreeReduceState M H B :=
    fun p ↦ ⟨carry p, val p, fun _ _ ↦ mon.one, mon.one, mon.one⟩
  have hst0_len : ∀ st : TreeReduceState M H B, st.carry.length ≤ W_carry →
      (cSt.encode st).length ≤ S := fun st hc ↦
    (treeStateCodec_length_le mon H B st).trans (by omega)
  have hin_le : ∀ p, (input p).length ≤ S := by
    intro p
    dsimp only [input]
    rw [encPair_length]
    have h1 := hcarry p
    have h2 := mon.width_le (val p)
    have h3 : W + 1 ≤ (3 + H * B) * (W + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  let initP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let pr := decPair raw
      cSt.encode ⟨pr.1, mon.codec.decode pr.2, fun _ _ ↦ mon.one, mon.one, mon.one⟩
  have hinit_st : initP.finalState input = fun p ↦ cSt.encode (st0 p) := by
    funext p
    simp [initP, MPCProtocol.localStep_finalState, input, decPair_encPair, mon.codec.left_inv, st0]
  have hinit_valid : initP.ValidOn input := by
    apply MPCProtocol.localStep_validOn _ _ hin_le
    intro p
    have heq := congrFun hinit_st p
    rw [MPCProtocol.localStep_finalState] at heq
    dsimp only at heq
    rw [heq]
    exact hst0_len (st0 p) (hcarry p)
  -- Typed up-sweep evolution
  let upStep : (ℓ : Fin H) → (Fin N → TreeReduceState M H B) → (Fin N → TreeReduceState M H B) :=
    fun ℓ st q ↦
      if B ^ (ℓ.val + 1) ∣ q.val then
        let slotVal : Fin B → M := fun c ↦
          if h : q.val + c.val * B ^ ℓ.val < N then (st ⟨q.val + c.val * B ^ ℓ.val, h⟩).agg
          else mon.one
        { st q with
          agg := (List.finRange B).foldl (fun acc c' ↦ mon.op acc (slotVal c')) mon.one
          childPref := fun ℓ' c ↦
            if ℓ' = ℓ then
              (List.finRange B).foldl
                (fun acc c' ↦ if c'.val < c.val then mon.op acc (slotVal c') else acc) mon.one
            else (st q).childPref ℓ' c }
      else st q
  have hup_round : ∀ (ℓ : Fin H) (st : Fin N → TreeReduceState M H B),
      (∀ p, (st p).carry = carry p) →
      (mpcTreeUpRound (S := S) mon H B ℓ).ValidOn (fun p ↦ cSt.encode (st p)) ∧
      (mpcTreeUpRound (S := S) mon H B ℓ).finalState (fun p ↦ cSt.encode (st p)) =
        fun q ↦ cSt.encode (upStep ℓ st q) := by
    intro ℓ st hcar
    have hfin : (mpcTreeUpRound (S := S) mon H B ℓ).finalState (fun p ↦ cSt.encode (st p)) =
        fun q ↦ cSt.encode (upStep ℓ st q) := by
      funext q
      rw [mpcTreeUpRound, typedRound_finalState]
      congr 1
      dsimp only [upStep]
      split_ifs with hdiv
      · have hspec := (upInbox_spec mon hB ℓ st q).2 hdiv
        congr 1
        · congr 1; funext acc c'; rw [hspec c']
        · funext ℓ' c
          by_cases hℓ : ℓ' = ℓ
          · rw [ite_eq_left hℓ, ite_eq_left hℓ]
            congr 1; funext acc c'
            by_cases hlt : c'.val < c.val
            · rw [ite_eq_left hlt, ite_eq_left hlt, hspec c']
            · rw [ite_eq_right hlt, ite_eq_right hlt]
          · rw [ite_eq_right hℓ, ite_eq_right hℓ]
      · rfl
    refine ⟨?_, hfin⟩
    apply typedRound_validOn
    · intro p; exact hst0_len (st p) (by rw [hcar p]; exact hcarry p)
    · intro p
      dsimp only
      split_ifs
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          treeUpMsgCodec, List.length_cons]
        have hw := mon.width_le (st p).agg
        have : W + 2 ≤ B * (2 * W + 2) := by nlinarith
        omega
      · simp
      · simp
    · intro q
      have hlen := (upInbox_spec mon hB ℓ st q).1
      have hmul : B * (W + 2) ≤ B * (2 * W + 2) := Nat.mul_le_mul_left B (by omega)
      exact (list_sum_le_of_forall_le
        (fun m : Fin N × (ℕ × M) ↦ ((treeUpMsgCodec mon).encode m.2).length + 1) (W + 2) _
        fun m _ ↦ by
          dsimp only [treeUpMsgCodec]; simp only [List.length_cons]
          have := mon.width_le m.2.2; omega).trans
        ((Nat.mul_le_mul_right _ hlen).trans (hmul.trans hS2))
    · intro q
      have heq := congrFun hfin q
      rw [mpcTreeUpRound, typedRound_finalState] at heq
      have hcar' : (upStep ℓ st q).carry = carry q := by
        dsimp only [upStep]; split_ifs <;> exact hcar q
      have := hst0_len (upStep ℓ st q) (by rw [hcar']; exact hcarry q)
      dsimp only [cSt] at this ⊢
      rw [congrArg List.length heq]
      exact this
  -- Up-sweep induction
  let upStates : ∀ k ≤ H, Fin N → TreeReduceState M H B := fun k hk ↦
    (List.finRange k).foldl (fun st j ↦ upStep ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ st) st0
  have hup_inv : ∀ (k : ℕ) (hk : k ≤ H),
      (∀ p, (upStates k hk p).carry = carry p) ∧
      (∀ p, B ^ k ∣ p.val → (upStates k hk p).agg = blockFold mon val p.val (p.val + B ^ k)) ∧
      (∀ (ℓ : Fin H), ℓ.val < k → ∀ p, B ^ (ℓ.val + 1) ∣ p.val → ∀ c : Fin B,
        (upStates k hk p).childPref ℓ c = blockFold mon val p.val (p.val + c.val * B ^ ℓ.val)) ∧
      ((List.finRange k).foldl
        (fun raw j ↦ (mpcTreeUpRound (S := S) mon H B ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).finalState
          raw) (fun p ↦ cSt.encode (st0 p)) = fun p ↦ cSt.encode (upStates k hk p)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨fun _ ↦ rfl, fun p _ ↦ ?_, fun _ h ↦ by omega, rfl⟩
      simpa [upStates, st0, pow_zero] using (blockFold_singleton mon val p).symm
    | succ k ih =>
      intro hk
      have hk_le : k ≤ H := Nat.le_of_succ_le hk
      obtain ⟨hcar, hagg, hpref, hraw⟩ := ih hk_le
      let ℓk : Fin H := ⟨k, hk⟩
      have hst_succ : upStates (k + 1) hk = upStep ℓk (upStates k hk_le) := by
        dsimp only [upStates]
        rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_map]
        rfl
      have hraw_succ : (List.finRange (k + 1)).foldl
          (fun raw j ↦ (mpcTreeUpRound (S := S) mon H B
            ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).finalState raw) (fun p ↦ cSt.encode (st0 p)) =
          fun p ↦ cSt.encode (upStates (k + 1) hk p) := by
        rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_map]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hraw, (hup_round ℓk (upStates k hk_le) hcar).2, hst_succ]
      refine ⟨?_, ?_, ?_, hraw_succ⟩
      · intro p; rw [hst_succ]; dsimp only [upStep]; split_ifs <;> exact hcar p
      · intro p hp_div
        rw [hst_succ]; dsimp only [upStep]; rw [ite_eq_left hp_div]
        have hslot : ∀ c : Fin B,
            (if h : p.val + c.val * B ^ k < N then
              (upStates k hk_le ⟨p.val + c.val * B ^ k, h⟩).agg else mon.one) =
            blockFold mon val (p.val + c.val * B ^ k) (p.val + (c.val + 1) * B ^ k) := by
          intro c
          split_ifs with hlt
          · have hdiv_c : B ^ k ∣ p.val + c.val * B ^ k := by
              obtain ⟨m, hm⟩ := hp_div
              exact ⟨m * B + c.val, by rw [hm, pow_succ]; ring⟩
            rw [hagg ⟨p.val + c.val * B ^ k, hlt⟩ hdiv_c]
            congr 1; ring
          · symm
            have hge : N ≤ p.val + c.val * B ^ k := by omega
            dsimp only [blockFold]
            have hgen : ∀ (l : List (Fin N)) (acc : M),
                l.foldl (fun acc x ↦ if p.val + c.val * B ^ k ≤ x.val ∧
                  x.val < p.val + (c.val + 1) * B ^ k then mon.op acc (val x) else acc) acc =
                acc := by
              intro l
              induction l with
              | nil => intro _; rfl
              | cons x xs ihx =>
                intro acc
                have hnot : ¬(p.val + c.val * B ^ k ≤ x.val ∧
                    x.val < p.val + (c.val + 1) * B ^ k) := by have := x.isLt; omega
                simp only [List.foldl_cons, ite_eq_right hnot, ihx]
            exact hgen _ _
        simp only [ℓk, hslot]
        rw [foldl_finRange_blockFold mon val p.val (B ^ k) B, pow_succ']
      · intro ℓ hℓ p hp_div c
        rw [hst_succ]; dsimp only [upStep]
        by_cases hEq : ℓ = ℓk
        · subst hEq
          rw [ite_eq_left hp_div]
          dsimp only
          rw [ite_eq_left rfl]
          have hslot : ∀ c' : Fin B,
              (if h : p.val + c'.val * B ^ k < N then
                (upStates k hk_le ⟨p.val + c'.val * B ^ k, h⟩).agg else mon.one) =
              blockFold mon val (p.val + c'.val * B ^ k) (p.val + (c'.val + 1) * B ^ k) := by
            intro c'
            split_ifs with hlt
            · have hdiv_c : B ^ k ∣ p.val + c'.val * B ^ k := by
                obtain ⟨m, hm⟩ := hp_div
                exact ⟨m * B + c'.val, by rw [hm, pow_succ]; ring⟩
              rw [hagg ⟨p.val + c'.val * B ^ k, hlt⟩ hdiv_c]
              congr 1; ring
            · symm
              have hge : N ≤ p.val + c'.val * B ^ k := by omega
              dsimp only [blockFold]
              have hgen : ∀ (l : List (Fin N)) (acc : M),
                  l.foldl (fun acc x ↦ if p.val + c'.val * B ^ k ≤ x.val ∧
                    x.val < p.val + (c'.val + 1) * B ^ k then mon.op acc (val x) else acc) acc =
                  acc := by
                intro l
                induction l with
                | nil => intro _; rfl
                | cons x xs ihx =>
                  intro acc
                  have hnot : ¬(p.val + c'.val * B ^ k ≤ x.val ∧
                      x.val < p.val + (c'.val + 1) * B ^ k) := by have := x.isLt; omega
                  simp only [List.foldl_cons, ite_eq_right hnot, ihx]
              exact hgen _ _
          simp only [ℓk, hslot]
          exact foldl_finRange_lt_blockFold mon val p.val (B ^ k) B c
        · have hlt_k : ℓ.val < k := by
            have : ℓ.val ≠ k := fun h ↦ hEq (Fin.ext h)
            omega
          split_ifs
          · dsimp only; rw [ite_eq_right hEq]; exact hpref ℓ hlt_k p hp_div c
          · exact hpref ℓ hlt_k p hp_div c
  -- Up-sweep ValidOn
  let upP : MPCProtocol N S (H * 1) (Fin N → List ℕ) :=
    MPCProtocol.iter H fun ℓ ↦ mpcTreeUpRound mon H B ℓ
  have hup_valid : upP.ValidOn (fun p ↦ cSt.encode (st0 p)) := by
    apply MPCProtocol.iter_validOn H _ _ (fun p ↦ hst0_len (st0 p) (hcarry p))
    intro ℓ
    obtain ⟨hcar, _, _, hraw⟩ := hup_inv ℓ.val ℓ.isLt.le
    rw [hraw]
    exact (hup_round ℓ (upStates ℓ.val ℓ.isLt.le) hcar).1
  have hup_final : upP.finalState (fun p ↦ cSt.encode (st0 p)) =
      fun p ↦ cSt.encode (upStates H le_rfl p) := by
    rw [MPCProtocol.iter_finalState]
    exact (hup_inv H le_rfl).2.2.2
  -- Typed down-sweep evolution
  let stMid := upStates H le_rfl
  obtain ⟨hmid_car, hmid_agg, hmid_pref, _⟩ := hup_inv H le_rfl
  let downStep : (r : Fin H) → (Fin N → TreeReduceState M H B) → (Fin N → TreeReduceState M H B) :=
    fun r st p ↦
      let ℓ : Fin H := ⟨H - 1 - r.val, by omega⟩
      if B ^ ℓ.val ∣ p.val then
        let qVal := (p.val / B ^ (ℓ.val + 1)) * B ^ (ℓ.val + 1)
        let cVal := (p.val / B ^ ℓ.val) % B
        if hq : qVal < N then
          let q : Fin N := ⟨qVal, hq⟩
          let totVal := if r.val = 0 then (st q).agg else (st q).total
          let exclVal := if r.val = 0 then mon.one else (st q).exclPref
          { st p with
            total := totVal
            exclPref := mon.op exclVal ((st q).childPref ℓ ⟨cVal, Nat.mod_lt _ (by omega)⟩) }
        else st p
      else st p
  have hdown_round : ∀ (r : Fin H) (st : Fin N → TreeReduceState M H B),
      (∀ p, (st p).carry = carry p) →
      (mpcTreeDownRound (S := S) mon H B r).ValidOn (fun p ↦ cSt.encode (st p)) ∧
      (mpcTreeDownRound (S := S) mon H B r).finalState (fun p ↦ cSt.encode (st p)) =
        fun p ↦ cSt.encode (downStep r st p) := by
    intro r st hcar
    have hfin : (mpcTreeDownRound (S := S) mon H B r).finalState (fun p ↦ cSt.encode (st p)) =
        fun p ↦ cSt.encode (downStep r st p) := by
      funext p
      rw [mpcTreeDownRound, typedRound_finalState]
      congr 1
      dsimp only [downStep]
      by_cases hdiv : B ^ (H - 1 - r.val) ∣ p.val
      · have hq : (p.val / B ^ (H - 1 - r.val + 1)) * B ^ (H - 1 - r.val + 1) < N :=
          lt_of_le_of_lt (Nat.div_mul_le_self _ _) p.isLt
        rw [ite_eq_left hdiv, ite_eq_left hdiv, dite_eq_left hq]
        obtain ⟨hq', hc', hlist⟩ := (downInbox_spec mon hB r st p).2 hdiv
        rw [hlist]
      · rw [ite_eq_right hdiv, ite_eq_right hdiv]
    refine ⟨?_, hfin⟩
    apply typedRound_validOn
    · intro p; exact hst0_len (st p) (by rw [hcar p]; exact hcarry p)
    · intro q
      dsimp only
      by_cases hdiv : B ^ (H - 1 - r.val + 1) ∣ q.val
      · rw [ite_eq_left hdiv]
        have hlen : ((List.finRange B).filterMap fun c ↦
            if h : q.val + c.val * B ^ (H - 1 - r.val) < N then
              some ((⟨q.val + c.val * B ^ (H - 1 - r.val), h⟩ : Fin N),
                (if r.val = 0 then (st q).agg else (st q).total,
                  mon.op (if r.val = 0 then mon.one else (st q).exclPref)
                    ((st q).childPref ⟨H - 1 - r.val, by omega⟩ c)))
            else none).length ≤ B :=
          (List.length_filterMap_le _ _).trans (by simp)
        exact (list_sum_le_of_forall_le
          (fun m : Fin N × (M × M) ↦ ((treeDownMsgCodec mon).encode m.2).length + 1)
          (2 * W + 2) _ fun m _ ↦ by
            dsimp only [treeDownMsgCodec]; rw [encPair_length]
            have h1 := mon.width_le m.2.1; have h2 := mon.width_le m.2.2; omega).trans
          ((Nat.mul_le_mul_right _ hlen).trans hS2)
      · rw [ite_eq_right hdiv]; simp
    · intro p
      have hlen := (downInbox_spec mon hB r st p).1
      have h1B : 1 * (2 * W + 2) ≤ B * (2 * W + 2) := Nat.mul_le_mul_right _ (by omega)
      exact (list_sum_le_of_forall_le
        (fun m : Fin N × (M × M) ↦ ((treeDownMsgCodec mon).encode m.2).length + 1)
        (2 * W + 2) _ fun m _ ↦ by
          dsimp only [treeDownMsgCodec]; rw [encPair_length]
          have h1 := mon.width_le m.2.1; have h2 := mon.width_le m.2.2; omega).trans
        ((Nat.mul_le_mul_right _ hlen).trans (h1B.trans hS2))
    · intro p
      have heq := congrFun hfin p
      rw [mpcTreeDownRound, typedRound_finalState] at heq
      have hcar' : (downStep r st p).carry = carry p := by
        dsimp only [downStep]; split_ifs <;> exact hcar p
      have := hst0_len (downStep r st p) (by rw [hcar']; exact hcarry p)
      dsimp only [cSt] at this ⊢
      rw [congrArg List.length heq]
      exact this
  -- Down-sweep induction
  let downStates : ∀ k ≤ H, Fin N → TreeReduceState M H B := fun k hk ↦
    (List.finRange k).foldl (fun st j ↦ downStep ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ st) stMid
  have hdown_inv : ∀ (k : ℕ) (hk : k ≤ H),
      (∀ p, (downStates k hk p).carry = carry p) ∧
      (∀ p, (downStates k hk p).childPref = (stMid p).childPref) ∧
      (∀ p, (downStates k hk p).agg = (stMid p).agg) ∧
      (k = 0 ∨ ∀ p, B ^ (H - k) ∣ p.val →
        (downStates k hk p).total = blockFold mon val 0 N ∧
        (downStates k hk p).exclPref = blockFold mon val 0 p.val) ∧
      ((List.finRange k).foldl
        (fun raw j ↦
          (mpcTreeDownRound (S := S) mon H B ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).finalState
          raw) (fun p ↦ cSt.encode (stMid p)) = fun p ↦ cSt.encode (downStates k hk p)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨hmid_car, fun _ ↦ rfl, fun _ ↦ rfl, Or.inl rfl, rfl⟩
    | succ k ih =>
      intro hk
      have hk_le : k ≤ H := Nat.le_of_succ_le hk
      obtain ⟨hcar, hcp, hagg, hprop, hraw⟩ := ih hk_le
      let rk : Fin H := ⟨k, hk⟩
      have hst_succ : downStates (k + 1) hk = downStep rk (downStates k hk_le) := by
        dsimp only [downStates]
        rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_map]
        rfl
      have hraw_succ : (List.finRange (k + 1)).foldl
          (fun raw j ↦ (mpcTreeDownRound (S := S) mon H B
            ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).finalState raw) (fun p ↦ cSt.encode (stMid p)) =
          fun p ↦ cSt.encode (downStates (k + 1) hk p) := by
        rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_map]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hraw, (hdown_round rk (downStates k hk_le) hcar).2, hst_succ]
      refine ⟨?_, ?_, ?_, Or.inr ?_, hraw_succ⟩
      · intro p; rw [hst_succ]; dsimp only [downStep]; split_ifs <;> exact hcar p
      · intro p; rw [hst_succ]; dsimp only [downStep]; split_ifs <;> exact hcp p
      · intro p; rw [hst_succ]; dsimp only [downStep]; split_ifs <;> exact hagg p
      · intro p hdiv_p
        have hℓ_eq : H - 1 - k = H - (k + 1) := by omega
        have hℓ_succ : H - 1 - k + 1 = H - k := by omega
        rw [hst_succ]; dsimp only [downStep]
        have hdiv' : B ^ (H - 1 - k) ∣ p.val := hℓ_eq ▸ hdiv_p
        have hq_lt : (p.val / B ^ (H - 1 - k + 1)) * B ^ (H - 1 - k + 1) < N :=
          lt_of_le_of_lt (Nat.div_mul_le_self _ _) p.isLt
        rw [ite_eq_left hdiv', dite_eq_left hq_lt]
        let q : Fin N := ⟨(p.val / B ^ (H - 1 - k + 1)) * B ^ (H - 1 - k + 1), hq_lt⟩
        let c : Fin B := ⟨(p.val / B ^ (H - 1 - k)) % B, Nat.mod_lt _ (by omega)⟩
        have hq_div : B ^ (H - k) ∣ q.val := hℓ_succ ▸ Nat.dvd_mul_left _ _
        have hq_step : q.val + c.val * B ^ (H - 1 - k) = p.val := by
          have h1 : p.val / B ^ (H - 1 - k + 1) = (p.val / B ^ (H - 1 - k)) / B := by
            rw [pow_succ, Nat.div_div_eq_div_mul]
          have h2 : p.val / B ^ (H - 1 - k) =
              ((p.val / B ^ (H - 1 - k)) / B) * B + (p.val / B ^ (H - 1 - k)) % B := by
            rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
          have h3 : p.val = (p.val / B ^ (H - 1 - k)) * B ^ (H - 1 - k) :=
            (Nat.div_mul_cancel hdiv').symm
          dsimp only [q, c]
          rw [h1]
          conv_rhs => rw [h3]
          calc ((p.val / B ^ (H - 1 - k)) / B) * B ^ (H - 1 - k + 1) +
                ((p.val / B ^ (H - 1 - k)) % B) * B ^ (H - 1 - k)
              = (((p.val / B ^ (H - 1 - k)) / B) * B +
                  (p.val / B ^ (H - 1 - k)) % B) * B ^ (H - 1 - k) := by rw [pow_succ]; ring
            _ = (p.val / B ^ (H - 1 - k)) * B ^ (H - 1 - k) := by rw [← h2]
        have hcp_q : (downStates k hk_le q).childPref ⟨H - 1 - k, by omega⟩ c =
            blockFold mon val q.val p.val := by
          rw [hcp q, hmid_pref ⟨H - 1 - k, by omega⟩ (by omega) q (hℓ_succ.symm ▸ hq_div) c,
            hq_step]
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · have hq0 : q.val = 0 := by
            have h1 : B ^ H ∣ q.val := by simpa using hq_div
            obtain ⟨m, hm⟩ := h1
            have hlt : q.val < B ^ H := lt_of_lt_of_le q.isLt hN
            rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · simpa using hm
            · have : B ^ H ≤ B ^ H * m := Nat.le_mul_of_pos_right _ hmpos
              omega
          dsimp only [rk]
          rw [ite_eq_left rfl, ite_eq_left rfl, hagg q, hcp_q, hq0,
            hmid_agg q (by rw [hq0]; exact dvd_zero _), hq0, zero_add,
            blockFold_eq_all_of_ge mon val hN, mon.one_op]
          exact ⟨rfl, rfl⟩
        · have hprev := (hprop.resolve_left (by omega)) q hq_div
          dsimp only [rk]
          rw [ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : k ≠ 0),
            hprev.1, hprev.2, hcp_q]
          exact ⟨rfl, blockFold_split mon val (Nat.zero_le q.val) (hq_step ▸ Nat.le_add_right _ _)⟩
  -- Down-sweep ValidOn
  let downP : MPCProtocol N S (H * 1) (Fin N → List ℕ) :=
    MPCProtocol.iter H fun r ↦ mpcTreeDownRound mon H B r
  have hdown_valid : downP.ValidOn (fun p ↦ cSt.encode (stMid p)) := by
    apply MPCProtocol.iter_validOn H _ _
      (fun p ↦ hst0_len (stMid p) (by rw [hmid_car p]; exact hcarry p))
    intro r
    obtain ⟨hcar, _, _, _, hraw⟩ := hdown_inv r.val r.isLt.le
    rw [hraw]
    exact (hdown_round r (downStates r.val r.isLt.le) hcar).1
  have hdown_final : downP.finalState (fun p ↦ cSt.encode (stMid p)) =
      fun p ↦ cSt.encode (downStates H le_rfl p) := by
    rw [MPCProtocol.iter_finalState]
    exact (hdown_inv H le_rfl).2.2.2.2
  -- Final local step
  obtain ⟨hend_car, _, _, hend_prop, _⟩ := hdown_inv H le_rfl
  have hend_exact := hend_prop.resolve_left (by omega)
  let finP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let st := cSt.decode raw
      encWordLists [st.carry, mon.codec.encode st.total, mon.codec.encode st.exclPref]
  have hfin_st : finP.finalState (fun p ↦ cSt.encode (downStates H le_rfl p)) =
      fun p ↦ encWordLists [carry p, mon.codec.encode (blockFold mon val 0 N),
        mon.codec.encode (blockFold mon val 0 p.val)] := by
    funext p
    have hp := hend_exact p (by simp)
    simp only [finP, MPCProtocol.localStep_finalState, cSt.left_inv, hend_car p, hp.1, hp.2]
  have hfin_valid : finP.ValidOn (fun p ↦ cSt.encode (downStates H le_rfl p)) := by
    apply MPCProtocol.localStep_validOn _ _
      (fun p ↦ hst0_len _ (by rw [hend_car p]; exact hcarry p))
    intro p
    have heq := congrFun hfin_st p
    rw [MPCProtocol.localStep_finalState] at heq
    dsimp only at heq
    rw [heq, encWordLists_length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 := hcarry p; have h2 := mon.width_le (blockFold mon val 0 N)
    have h3 := mon.width_le (blockFold mon val 0 p.val)
    have h4 : 3 * (W + 1) ≤ (3 + H * B) * (W + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  -- Combine all 4 sequential stages
  have hP_eq : P = (((initP.seq (upP.castRounds (Nat.mul_one H))).seq
      (downP.castRounds (Nat.mul_one H))).seq finP).castRounds (by omega) := rfl
  refine ⟨?_, ?_⟩
  · rw [hP_eq]
    apply MPCProtocol.castRounds_validOn
    apply MPCProtocol.seq_validOn
    · apply MPCProtocol.seq_validOn
      · apply MPCProtocol.seq_validOn hinit_valid
        rw [hinit_st]; exact MPCProtocol.castRounds_validOn _ hup_valid
      · simp only [MPCProtocol.seq_finalState, MPCProtocol.castRounds_finalState, hinit_st,
          hup_final]
        exact MPCProtocol.castRounds_validOn _ hdown_valid
    · simp only [MPCProtocol.seq_finalState, MPCProtocol.castRounds_finalState, hinit_st,
        hup_final]
      rw [show (fun p ↦ cSt.encode (upStates H le_rfl p)) = fun p ↦ cSt.encode (stMid p) from rfl,
        hdown_final]
      exact hfin_valid
  · intro p
    simp only [hP_eq, MPCProtocol.castRounds_finalState, MPCProtocol.seq_finalState, hinit_st,
      hup_final]
    rw [show (fun p ↦ cSt.encode (upStates H le_rfl p)) = fun p ↦ cSt.encode (stMid p) from rfl,
      hdown_final]
    exact congrFun hfin_st p

end TreeAllReduce

end Papers.arxiv_2509_21729
