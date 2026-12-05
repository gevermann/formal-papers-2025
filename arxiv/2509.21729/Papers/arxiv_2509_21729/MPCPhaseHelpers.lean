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

public import Papers.arxiv_2509_21729.MPCRadixSort
public import Papers.arxiv_2509_21729.MPCAggDeliver
public import Papers.arxiv_2509_21729.MPCGraphExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MPC Phase Helpers: Packed Bitmasks, Initial-Ball Monoid, and Sort-Deliver Primitives

Provides reusable word-packed MPC primitives shared across the sub-stages of the multi-phase
Algorithm 2 MPC protocol (`MPCPhaseProtocol.lean`):

* `packBits` / `testPackedBit`: pack `K_z` boolean flags into `K_z / b + 1` words of `b` bits.
* `initBallMonoid`: associative monoid aggregating per-vertex frozen-neighbor step counts and
  capped non-frozen sampled adjacency lists across all `K_z` guesses in parallel.
* `mpcKeySortAggDeliver`: composite radix-sort + sparse/dense segmented monoid aggregation and
  direct delivery (`D_key * (2 H + 1) + 2 H + 1` rounds).
* `mpcVertexToEdgeLookup`: composite radix-sort + segmented broadcast + 1-round delivery attaching
  left or right vertex payloads to all edges across all machines (`D_key * (2 H + 1) + 2 H + 1`
  rounds).
-/

public section

namespace Papers.arxiv_2509_21729

section PackedBitmasks

/-- Pack the slice `[w * b, (w + 1) * b)` of boolean flags `f : Fin K_z → Bool` into one word. -/
def packWord (K_z b w : ℕ) (f : Fin K_z → Bool) : ℕ :=
  (List.finRange b).foldl
    (fun acc j ↦
      if h : w * b + j.val < K_z then
        if f ⟨w * b + j.val, h⟩ then acc ||| (1 <<< j.val) else acc
      else acc)
    0

/-- Pack `K_z` boolean flags into `K_z / b + 1` words of `b` bits each. -/
def packBits (K_z b : ℕ) (f : Fin K_z → Bool) : List ℕ :=
  (List.finRange (K_z / b + 1)).map fun w ↦ packWord K_z b w.val f

/-- Extract bit `g` from a word-packed bitmask with `b` bits per word. -/
def testPackedBit (b : ℕ) (ws : List ℕ) (g : ℕ) : Bool :=
  (ws.getD (g / b) 0).testBit (g % b)

/-- Packed bitmask word count. -/
theorem packBits_length (K_z b : ℕ) (f : Fin K_z → Bool) :
    (packBits K_z b f).length = K_z / b + 1 := by
  simp [packBits]

private theorem testBit_one_shiftLeft (j k : ℕ) : (1 <<< j).testBit k = decide (j = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hjk : j ≤ k
  · simp only [decide_eq_true hjk, Bool.true_and]
    by_cases heq : j = k
    · subst heq; simp
    · have hne : k - j ≠ 0 := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
      rw [hm, decide_eq_false heq]
      simp [Nat.testBit_succ]
  · simp only [decide_eq_false hjk, Bool.false_and]
    have hne : j ≠ k := by omega
    simp [hne]

/-- Exact bit recovery from `packBits` for every `g : Fin K_z` whenever `1 ≤ b`. -/
theorem testPackedBit_packBits {K_z b : ℕ} (hb : 1 ≤ b) (f : Fin K_z → Bool) (g : Fin K_z) :
    testPackedBit b (packBits K_z b f) g.val = f g := by
  dsimp only [testPackedBit, packBits]
  have hdiv_lt : g.val / b < K_z / b + 1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right g.isLt.le)
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hdiv_lt])]
  simp only [Option.map_some, Option.getD_some, List.getElem_finRange, Fin.cast_mk]
  dsimp only [packWord]
  set w := g.val / b
  set k := g.val % b
  have hstep : ∀ (l : List (Fin b)) (acc : ℕ),
      (l.foldl
        (fun acc j ↦
          if h : w * b + j.val < K_z then
            if f ⟨w * b + j.val, h⟩ then acc ||| (1 <<< j.val) else acc
          else acc)
        acc).testBit k =
      (acc.testBit k ||
        l.any fun j ↦
          decide (j.val = k) &&
            if h : w * b + j.val < K_z then f ⟨w * b + j.val, h⟩ else false) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons j js ih =>
      intro acc
      rw [List.foldl_cons, ih, List.any_cons]
      by_cases hlt : w * b + j.val < K_z
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        cases hfj : f ⟨w * b + j.val, hlt⟩ with
        | false => simp
        | true =>
          simp only [ite_true, Nat.testBit_or, testBit_one_shiftLeft, Bool.and_true, Bool.or_assoc]
      · rw [dite_eq_right hlt, dite_eq_right hlt]
        simp
  rw [hstep, Nat.zero_testBit, Bool.false_or]
  have hk_lt : k < b := Nat.mod_lt g.val (by omega)
  have hwg : w * b + k = g.val := by
    dsimp only [w, k]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod g.val b
  cases hfg : f g with
  | true =>
    rw [List.any_eq_true]
    refine ⟨⟨k, hk_lt⟩, List.mem_finRange _, ?_⟩
    have hlt : w * b + k < K_z := hwg ▸ g.isLt
    simp only [decide_true, Bool.true_and, dite_eq_left hlt]
    convert hfg using 2
    exact Fin.ext hwg
  | false =>
    rw [Bool.eq_false_iff]
    intro htrue
    rw [List.any_eq_true] at htrue
    obtain ⟨j, _, hj⟩ := htrue
    rw [Bool.and_eq_true, decide_eq_true_eq] at hj
    have hlt : w * b + j.val < K_z := by rw [hj.1, hwg]; exact g.isLt
    rw [dite_eq_left hlt] at hj
    have hfin : (⟨w * b + j.val, hlt⟩ : Fin K_z) = g :=
      Fin.ext (show w * b + j.val = g.val by rw [hj.1, hwg])
    rw [hfin, hfg] at hj
    exact Bool.false_ne_true hj.2

end PackedBitmasks

section InitBallMonoid

/-- Per-vertex parallel initial-ball accumulator across `K_z` guesses: for each guess `g`, stores
`(frozenCounts : Fin t → ℕ)` and a capped non-frozen adjacency list of length `≤ d_cap`. -/
abbrev InitBallData (K_z t d_cap : ℕ) : Type :=
  Fin K_z → (Fin t → ℕ) × { l : List (ℕ × ℕ) // l.length ≤ d_cap }

private theorem take_append_take_left {α : Type*} (d : ℕ) (a b : List α) :
    (a.take d ++ b).take d = (a ++ b).take d := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take]
  split_ifs with hi
  · rw [List.getElem?_append, List.getElem?_append, List.length_take]
    by_cases hia : i < a.length
    · have h1 : i < min d a.length := lt_min hi hia
      rw [ite_eq_left h1, ite_eq_left hia, List.getElem?_take, ite_eq_left hi]
    · have had : a.length < d := by omega
      have hmin : min d a.length = a.length := Nat.min_eq_right had.le
      rw [hmin, ite_eq_right hia, ite_eq_right hia]
  · rfl

private theorem take_append_take_right {α : Type*} (d : ℕ) (a b : List α) :
    (a ++ b.take d).take d = (a ++ b).take d := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take]
  split_ifs with hi
  · rw [List.getElem?_append, List.getElem?_append]
    by_cases hia : i < a.length
    · rw [ite_eq_left hia, ite_eq_left hia]
    · rw [ite_eq_right hia, ite_eq_right hia, List.getElem?_take, ite_eq_left (by omega)]
  · rfl

/-- Associative MPC monoid aggregating per-vertex frozen-neighbor step counts and capped
non-frozen sampled adjacency lists across all `K_z` guesses in parallel. -/
def initBallMonoid (K_z t d_cap : ℕ) :
    MPCMonoid (InitBallData K_z t d_cap) (K_z * (t + 2 * d_cap + 3)) where
  one := fun _ ↦ (fun _ ↦ 0, ⟨[], Nat.zero_le _⟩)
  op x y := fun g ↦
    (fun r ↦ (x g).1 r + (y g).1 r,
      ⟨((x g).2.1 ++ (y g).2.1).take d_cap, List.length_take_le _ _⟩)
  one_op x := by
    funext g
    apply Prod.ext
    · funext r; exact Nat.zero_add _
    · apply Subtype.ext; exact List.take_of_length_le (x g).2.2
  op_one x := by
    funext g
    apply Prod.ext
    · funext r; exact Nat.add_zero _
    · apply Subtype.ext
      rw [List.append_nil]
      exact List.take_of_length_le (x g).2.2
  op_assoc x y z := by
    funext g
    apply Prod.ext
    · funext r; exact Nat.add_assoc _ _ _
    · apply Subtype.ext
      dsimp only
      rw [take_append_take_left, take_append_take_right, List.append_assoc]
  codec :=
    { encode := fun x ↦
        encWordLists ((List.finRange K_z).map fun g ↦
          encPair ((List.finRange t).map (x g).1) (encNatPairs (x g).2.1))
      decode := fun raw ↦
        let items := decWordLists raw
        fun g ↦
          let p := decPair (items.getD g.val [])
          (fun r ↦ p.1.getD r.val 0, ⟨(decNatPairs p.2).take d_cap, List.length_take_le _ _⟩)
      left_inv := fun x ↦ by
        funext g
        simp only [decWordLists_encWordLists]
        have hget : (((List.finRange K_z).map fun g' ↦
            encPair ((List.finRange t).map (x g').1) (encNatPairs (x g').2.1)).getD g.val []) =
            encPair ((List.finRange t).map (x g).1) (encNatPairs (x g).2.1) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by simp [g.isLt])]
          simp
        apply Prod.ext
        · funext r
          dsimp only
          rw [hget, decPair_encPair, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by simp [r.isLt])]
          simp
        · apply Subtype.ext
          dsimp only
          rw [hget, decPair_encPair, decNatPairs_encNatPairs, List.take_of_length_le (x g).2.2] }
  width_le x := by
    dsimp only
    rw [encWordLists_length]
    have hsum : ∀ (l : List (Fin K_z)),
        ((l.map fun g ↦
          encPair ((List.finRange t).map (x g).1) (encNatPairs (x g).2.1)).map
            fun w ↦ w.length + 1).sum ≤ l.length * (t + 2 * d_cap + 3) := by
      intro l
      induction l with
      | nil => simp
      | cons g gs ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        rw [encPair_length, List.length_map, List.length_finRange, encNatPairs_length]
        have hlen := (x g).2.2
        omega
    simpa using hsum (List.finRange K_z)

/-- Identity frozen-count coordinate of `initBallMonoid`. -/
theorem initBallMonoid_one_fc (K_z t d_cap : ℕ) (g : Fin K_z) (r : Fin t) :
    ((initBallMonoid K_z t d_cap).one g).1 r = 0 := by rfl

/-- Identity adjacency coordinate of `initBallMonoid`. -/
theorem initBallMonoid_one_adj (K_z t d_cap : ℕ) (g : Fin K_z) :
    ((initBallMonoid K_z t d_cap).one g).2.1 = [] := by rfl

/-- Operation frozen-count coordinate of `initBallMonoid`. -/
theorem initBallMonoid_op_fc (K_z t d_cap : ℕ) (x y : InitBallData K_z t d_cap)
    (g : Fin K_z) (r : Fin t) :
    ((initBallMonoid K_z t d_cap).op x y g).1 r = (x g).1 r + (y g).1 r := by rfl

/-- Operation adjacency coordinate of `initBallMonoid`. -/
theorem initBallMonoid_op_adj (K_z t d_cap : ℕ) (x y : InitBallData K_z t d_cap)
    (g : Fin K_z) :
    ((initBallMonoid K_z t d_cap).op x y g).2.1 = ((x g).2.1 ++ (y g).2.1).take d_cap := by rfl

/-- Exact fold formula for `initBallMonoid` frozen-neighbor counts. -/
theorem initBallMonoid_foldl_fc (K_z t d_cap : ℕ) (vs : List (InitBallData K_z t d_cap))
    (g : Fin K_z) (r : Fin t) :
    (vs.foldl (initBallMonoid K_z t d_cap).op (initBallMonoid K_z t d_cap).one g).1 r =
      (vs.map fun v ↦ (v g).1 r).sum := by
  have hgen : ∀ (l : List (InitBallData K_z t d_cap)) (acc : InitBallData K_z t d_cap),
      (l.foldl (initBallMonoid K_z t d_cap).op acc g).1 r =
        (acc g).1 r + (l.map fun v ↦ (v g).1 r).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons v vs ih =>
      intro acc
      rw [List.foldl_cons, ih, initBallMonoid_op_fc, List.map_cons, List.sum_cons]
      omega
  simpa [initBallMonoid_one_fc] using hgen vs (initBallMonoid K_z t d_cap).one

/-- Exact fold formula for `initBallMonoid` capped adjacency lists. -/
theorem initBallMonoid_foldl_adj (K_z t d_cap : ℕ) (vs : List (InitBallData K_z t d_cap))
    (g : Fin K_z) :
    (vs.foldl (initBallMonoid K_z t d_cap).op (initBallMonoid K_z t d_cap).one g).2.1 =
      (vs.flatMap fun v ↦ (v g).2.1).take d_cap := by
  have hgen : ∀ (l : List (InitBallData K_z t d_cap)) (acc : InitBallData K_z t d_cap),
      (l.foldl (initBallMonoid K_z t d_cap).op acc g).2.1 =
        ((acc g).2.1 ++ l.flatMap fun v ↦ (v g).2.1).take d_cap := by
    intro l
    induction l with
    | nil =>
      intro acc
      simp only [List.foldl_nil, List.flatMap_nil, List.append_nil]
      exact (List.take_of_length_le (acc g).2.2).symm
    | cons v vs ih =>
      intro acc
      rw [List.foldl_cons, ih, initBallMonoid_op_adj, take_append_take_left, List.flatMap_cons,
        List.append_assoc]
  simpa [initBallMonoid_one_adj] using hgen vs (initBallMonoid K_z t d_cap).one

/-- Exact fold formula for `vecAddMonoid`. -/
theorem vecAddMonoid_foldl (B : ℕ) (vs : List (Fin B → ℕ)) (j : Fin B) :
    vs.foldl (vecAddMonoid B).op (vecAddMonoid B).one j = (vs.map fun v ↦ v j).sum := by
  have hgen : ∀ (l : List (Fin B → ℕ)) (acc : Fin B → ℕ),
      l.foldl (vecAddMonoid B).op acc j = acc j + (l.map fun v ↦ v j).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons v vs ih =>
      intro acc
      rw [List.foldl_cons, ih, vecAddMonoid_op, List.map_cons, List.sum_cons]
      omega
  simpa [vecAddMonoid_one] using hgen vs (vecAddMonoid B).one

end InitBallMonoid

section SortAggDeliver

private theorem eq_of_filter_map_nodup {α β : Type*} (P : α → Bool) (f : α → β) :
    ∀ (l : List α), ((l.filter P).map f).Nodup →
      ∀ i₁ i₂ (hi₁ : i₁ < l.length) (hi₂ : i₂ < l.length),
        P (l[i₁]'hi₁) = true → P (l[i₂]'hi₂) = true →
        f (l[i₁]'hi₁) = f (l[i₂]'hi₂) → i₁ = i₂
  | [], _, _, _, hi₁, _, _, _, _ => by simp at hi₁
  | a :: as, hnd, 0, 0, _, _, _, _, _ => rfl
  | a :: as, hnd, 0, j + 1, _, hj, hP0, hPj, hfeq => by
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hP0 hPj hfeq
      rw [List.filter_cons, ite_eq_left hP0, List.map_cons, List.nodup_cons] at hnd
      exfalso
      apply hnd.1
      rw [hfeq]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.getElem_mem _, hPj⟩)
  | a :: as, hnd, i + 1, 0, hi, _, hPi, hP0, hfeq => by
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hP0 hPi hfeq
      rw [List.filter_cons, ite_eq_left hP0, List.map_cons, List.nodup_cons] at hnd
      exfalso
      apply hnd.1
      rw [← hfeq]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.getElem_mem _, hPi⟩)
  | a :: as, hnd, i + 1, j + 1, hi, hj, hPi, hPj, hfeq => by
      simp only [List.getElem_cons_succ] at hPi hPj hfeq
      have hsub : ((as.filter P).map f).Nodup := by
        rw [List.filter_cons] at hnd
        split_ifs at hnd
        · rw [List.map_cons, List.nodup_cons] at hnd; exact hnd.2
        · exact hnd
      exact congrArg Nat.succ (eq_of_filter_map_nodup P f as hsub i j _ _ hPi hPj hfeq)

private theorem flatMap_uniq_of_filter_map_nodup {α β γ : Type*}
    (recs : α → List β) (P : β → Bool) (f : β → γ) :
    ∀ (l : List α), l.Nodup → (((l.flatMap recs).filter P).map f).Nodup →
      ∀ p₁ ∈ l, ∀ p₂ ∈ l, ∀ i₁ i₂
        (hi₁ : i₁ < (recs p₁).length) (hi₂ : i₂ < (recs p₂).length),
        P ((recs p₁)[i₁]'hi₁) = true → P ((recs p₂)[i₂]'hi₂) = true →
        f ((recs p₁)[i₁]'hi₁) = f ((recs p₂)[i₂]'hi₂) → p₁ = p₂ ∧ i₁ = i₂
  | [], _, _, _, hp₁, _, _, _, _, _, _, _, _, _ => by simp at hp₁
  | x :: xs, hndL, hndF, p₁, hp₁, p₂, hp₂, i₁, i₂, hi₁, hi₂, hP₁, hP₂,
      hfeq => by
      rw [List.nodup_cons] at hndL
      rw [List.flatMap_cons, List.filter_append, List.map_append, List.nodup_append] at hndF
      rcases List.mem_cons.mp hp₁ with heq1 | hp₁'
      · subst heq1
        rcases List.mem_cons.mp hp₂ with heq2 | hp₂'
        · subst heq2
          exact ⟨rfl,
            eq_of_filter_map_nodup P f (recs _) hndF.1 i₁ i₂ hi₁ hi₂ hP₁ hP₂ hfeq⟩
        · exfalso
          have hm1 : f ((recs _)[i₁]'hi₁) ∈ ((recs _).filter P).map f :=
            List.mem_map_of_mem (List.mem_filter.mpr ⟨List.getElem_mem hi₁, hP₁⟩)
          have hm2 : f ((recs p₂)[i₂]'hi₂) ∈ ((xs.flatMap recs).filter P).map f :=
            List.mem_map_of_mem (List.mem_filter.mpr
              ⟨List.mem_flatMap.mpr ⟨p₂, hp₂', List.getElem_mem hi₂⟩, hP₂⟩)
          exact hndF.2.2 _ hm1 _ hm2 hfeq
      · rcases List.mem_cons.mp hp₂ with heq2 | hp₂'
        · subst heq2
          exfalso
          have hm1 : f ((recs p₁)[i₁]'hi₁) ∈ ((xs.flatMap recs).filter P).map f :=
            List.mem_map_of_mem (List.mem_filter.mpr
              ⟨List.mem_flatMap.mpr ⟨p₁, hp₁', List.getElem_mem hi₁⟩, hP₁⟩)
          have hm2 : f ((recs _)[i₂]'hi₂) ∈ ((recs _).filter P).map f :=
            List.mem_map_of_mem (List.mem_filter.mpr ⟨List.getElem_mem hi₂, hP₂⟩)
          exact hndF.2.2 _ hm2 _ hm1 hfeq.symm
        · exact flatMap_uniq_of_filter_map_nodup recs P f xs hndL.2 hndF.2.1
            p₁ hp₁' p₂ hp₂' i₁ i₂ hi₁ hi₂ hP₁ hP₂ hfeq

/-- Composite radix-sort + sparse/dense segmented key-aggregate delivery protocol
(`D_key * (2 H + 1) + 2 H + 1` rounds). -/
def mpcKeySortAggDeliver {N S W : ℕ} {M : Type*} (mon : MPCMonoid M W)
    (H B R_cap D_key : ℕ) (mkVal : List ℕ → M) (dst : ℕ → Fin N) :
    MPCProtocol N S (D_key * (H + H + 1) + (H + H + 1)) (Fin N → List ℕ) :=
  (mpcRadixSort (N := N) (S := S) H B R_cap D_key).seq
    (mpcKeyAggregateDeliver (N := N) (S := S) mon H B mkVal dst)

/-- Specification of `mpcKeySortAggDeliver`: strict `ValidOn` and exact per-key monoid aggregate
delivery over a permutation of the unsorted input records, requiring only pre-sort uniqueness of
sentinel destinations. -/
theorem mpcKeySortAggDeliver_spec {N S H B W R_cap D_key W_carry W_pay : ℕ} {M : Type*}
    (mon : MPCMonoid M W) (hW : 1 ≤ W) (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H)
    (hR : 1 ≤ R_cap) (mkVal : List ℕ → M) (dst : ℕ → Fin N)
    (carry : Fin N → List ℕ) (recs : Fin N → List (ℕ × List ℕ))
    (hcarry : ∀ p, (carry p).length ≤ W_carry)
    (hrecs : ∀ p, (recs p).length ≤ R_cap)
    (hpay : ∀ p, ∀ r ∈ recs p, r.2.length ≤ W_pay)
    (hkeys : ∀ p, ∀ r ∈ recs p, r.1 < B ^ D_key)
    (huniq_sent :
      ((((List.finRange N).flatMap recs).filter fun r ↦ decide (r.1 % 2 = 1)).map
        fun r ↦ dst (r.1 / 2)).Nodup)
    (hS1 : W_carry + 2 + R_cap * (W_pay + 2) + (3 + H * B) * max (B + 1) (2 * W + 5) ≤ S)
    (hS2 : B * (2 * max B (2 * W + 4) + 2) ≤ S)
    (hS3 : W + 2 + R_cap * (W_pay + 3) ≤ S)
    (hS4 : max (W + 2) (W * (W_pay + 1) + 2) ≤ S) :
    let input := fun p ↦ carryRecsCodec.encode (carry p, recs p)
    let P := mpcKeySortAggDeliver (N := N) (S := S) mon H B R_cap D_key mkVal dst
    let flatInit := (List.finRange N).flatMap recs
    P.ValidOn input ∧
    ∃ flatSorted : List (ℕ × List ℕ),
      flatSorted.Perm flatInit ∧
      ∀ q : Fin N,
        (∀ k pay, (2 * k + 1, pay) ∈ flatInit → dst k = q →
          P.finalState input q =
            encPair (carry q) (mon.codec.encode
              (((flatSorted.filter fun r ↦ r.1 == 2 * k).map fun r ↦ mkVal r.2).foldl
                mon.op mon.one))) ∧
        ((∀ k pay, (2 * k + 1, pay) ∈ flatInit → dst k ≠ q) →
          P.finalState input q = encPair (carry q) (mon.codec.encode mon.one)) := by
  intro input P flatInit
  have hsort_S1 : W_carry + 2 + R_cap * (W_pay + 2) + (3 + H * B) * (B + 1) ≤ S := by
    have : (3 + H * B) * (B + 1) ≤ (3 + H * B) * max (B + 1) (2 * W + 5) :=
      Nat.mul_le_mul_left _ (le_max_left _ _)
    omega
  have hsort_S2 : B * (2 * B + 2) ≤ S := by
    have : 2 * B + 2 ≤ 2 * max B (2 * W + 4) + 2 := by omega
    exact (Nat.mul_le_mul_left B this).trans hS2
  have hsort_S3 : R_cap * (W_pay + 3) ≤ S := by omega
  obtain ⟨hsort_valid, sortedRecs, hsort_fin, hsort_len, hsort_pay, hsort_perm, hsort_pw⟩ :=
    mpcRadixSort_spec (N := N) (S := S) hH hB hN hR carry recs hcarry hrecs hpay hkeys
      hsort_S1 hsort_S2 hsort_S3
  have hnd_sorted :
      ((((List.finRange N).flatMap sortedRecs).filter fun r ↦ decide (r.1 % 2 = 1)).map
        fun r ↦ dst (r.1 / 2)).Nodup :=
    ((hsort_perm.filter _).map _).nodup_iff.mpr huniq_sent
  have huniq_agg : ∀ p₁ p₂ i₁ i₂
      (hi₁ : i₁ < (sortedRecs p₁).length) (hi₂ : i₂ < (sortedRecs p₂).length),
      ((sortedRecs p₁)[i₁]'hi₁).1 % 2 = 1 → ((sortedRecs p₂)[i₂]'hi₂).1 % 2 = 1 →
      dst (((sortedRecs p₁)[i₁]'hi₁).1 / 2) = dst (((sortedRecs p₂)[i₂]'hi₂).1 / 2) →
      p₁ = p₂ ∧ i₁ = i₂ := fun p₁ p₂ i₁ i₂ hi₁ hi₂ h1 h2 hdst ↦
    flatMap_uniq_of_filter_map_nodup sortedRecs (fun r ↦ decide (r.1 % 2 = 1))
      (fun r ↦ dst (r.1 / 2)) (List.finRange N) (List.nodup_finRange N) hnd_sorted
      p₁ (List.mem_finRange p₁) p₂ (List.mem_finRange p₂) i₁ i₂ hi₁ hi₂
      (decide_eq_true h1) (decide_eq_true h2) hdst
  have hagg_S1 : W_carry + 2 + R_cap * (W_pay + 2) + (3 + H * B) * (2 * W + 5) ≤ S := by
    have : (3 + H * B) * (2 * W + 5) ≤ (3 + H * B) * max (B + 1) (2 * W + 5) :=
      Nat.mul_le_mul_left _ (le_max_right _ _)
    omega
  have hagg_S2 : B * (2 * (2 * W + 4) + 2) ≤ S := by
    have : 2 * (2 * W + 4) + 2 ≤ 2 * max B (2 * W + 4) + 2 := by omega
    exact (Nat.mul_le_mul_left B this).trans hS2
  obtain ⟨hagg_valid, hagg_spec⟩ :=
    mpcKeyAggregateDeliver_spec (N := N) (S := S) mon hW hH hB hN mkVal dst carry sortedRecs
      hcarry hsort_len hsort_pay hsort_pw huniq_agg hagg_S1 hagg_S2 hS3 hS4
  have hsort_eq : (mpcRadixSort (N := N) (S := S) H B R_cap D_key).finalState input =
      fun p ↦ carryRecsCodec.encode (carry p, sortedRecs p) := funext hsort_fin
  refine ⟨MPCProtocol.seq_validOn hsort_valid (by rw [hsort_eq]; exact hagg_valid),
    (List.finRange N).flatMap sortedRecs, hsort_perm, fun q ↦ ⟨?_, ?_⟩⟩
  · intro k pay hmem hdst
    rw [show P.finalState input q = _ from MPCProtocol.seq_finalState _ _ input |> fun h ↦
      congrFun h q, hsort_eq]
    exact (hagg_spec q).2.1 k pay (hsort_perm.mem_iff.mpr hmem) hdst
  · intro hnone
    rw [show P.finalState input q = _ from MPCProtocol.seq_finalState _ _ input |> fun h ↦
      congrFun h q, hsort_eq]
    exact (hagg_spec q).2.2 fun k pay hm ↦ hnone k pay (hsort_perm.mem_iff.mp hm)

end SortAggDeliver

section VertexToEdgeLookup

/-- `D_key * (2 H + 1) + 2 H + 1`-round vertex-to-edge lookup protocol: each machine `p` holds
`encPair (carry p) (encPair (encNatPairs (edges p)) (hdrVal p))` with left vertices at `0..n_V - 1`
and right vertices at `n_V..2*n_V - 1`, and receives `encPair (carry p) (encWordLists vals)` where
`vals[i] = hdrVal (if useRight then n_V + e_i.2 else e_i.1)` for every edge `e_i ∈ edges p`. -/
def mpcVertexToEdgeLookup {N S : ℕ} (H B D_key n_V E_cap W_val : ℕ) (useRight : Bool) :
    MPCProtocol N S (D_key * (H + H + 1) + (H + H) + 1) (Fin N → List ℕ) :=
  let prepP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let p1 := decPair raw
      let p2 := decPair p1.2
      let es := (decNatPairs p2.1).take E_cap
      let hdr := p2.2.take W_val
      let hdrRecs : List (ℕ × List ℕ) :=
        if p.val < 2 * n_V then [(2 * p.val, 0 :: hdr)] else []
      let qRecs : List (ℕ × List ℕ) :=
        (List.finRange es.length).map fun i ↦
          let e := es[i.val]'(i.isLt)
          let tgt := if useRight then n_V + e.2 else e.1
          (2 * tgt + 1, [1, p.val, i.val])
      carryRecsCodec.encode (raw, hdrRecs ++ qRecs)
  let sortP := mpcRadixSort (N := N) (S := S) H B (E_cap + 1) D_key
  let bcastP := mpcSegBroadcast (N := N) (S := S) H B (W_val + 1)
  let cId : WordCodec (List ℕ) := ⟨id, id, fun _ ↦ rfl⟩
  let deliverP : MPCProtocol N S 1 (Fin N → List ℕ) :=
    typedRound cId cId
      (fun _ raw ↦
        let pair := decPair raw
        let items := decWordLists pair.2
        let msgs : List (Fin N × List ℕ) := items.filterMap fun item ↦
          match item with
          | _ :: 1 :: rest =>
            let p2 := decPair rest
            match p2.1, p2.2 with
            | [1, req, idx], 0 :: valWords =>
              if hreq : req < N then some (⟨req, hreq⟩, idx :: valWords) else none
            | _, _ => none
          | _ => none
        (pair.1, msgs))
      (fun _ keptRaw inbox ↦
        let p1 := decPair keptRaw
        let p2 := decPair p1.2
        let es := (decNatPairs p2.1).take E_cap
        let vals := (List.finRange es.length).map fun i ↦
          match inbox.find? fun m ↦ m.2.head? == some i.val with
          | some m => m.2.tail
          | none => []
        encPair p1.1 (encWordLists vals))
  (((prepP.seq sortP).seq bcastP).seq deliverP).castRounds (by omega)

/-- Full specification of `mpcVertexToEdgeLookup`: strict `ValidOn` and exact attachment of
`hdrVal (if useRight then n_V + e.2 else e.1)` to every edge `e` on every machine. -/
theorem mpcVertexToEdgeLookup_spec {N S H B D_key n_V E_cap W_val W_carry : ℕ}
    (useRight : Bool)
    (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H) (hn_V : 2 * n_V ≤ N)
    (hkey_bound : 4 * n_V ≤ B ^ D_key)
    (carry : Fin N → List ℕ) (edges : Fin N → List (ℕ × ℕ)) (hdrVal : Fin N → List ℕ)
    (hcarry : ∀ p, (carry p).length ≤ W_carry)
    (hedges_len : ∀ p, (edges p).length ≤ E_cap)
    (hedges_lt : ∀ p, ∀ e ∈ edges p, e.1 < n_V ∧ e.2 < n_V)
    (hhdr_len : ∀ p, (hdrVal p).length ≤ W_val)
    (hS1 :
      let W_in := W_carry + 2 + 2 * E_cap + W_val
      let R_cap := E_cap + 1
      let W_pay := max 3 (W_val + 1)
      W_in + 2 + R_cap * (W_pay + W_val + 6) + (3 + H * B) * max (B + 1) (W_val + 4) ≤ S)
    (hS2 : B * (2 * max B (W_val + 3) + 2) ≤ S)
    (hS3 : (E_cap + 1) * (max 3 (W_val + 1) + 3) ≤ S) :
    let input := fun p ↦ encPair (carry p) (encPair (encNatPairs (edges p)) (hdrVal p))
    let P := mpcVertexToEdgeLookup (N := N) (S := S) H B D_key n_V E_cap W_val useRight
    P.ValidOn input ∧
    ∀ q : Fin N,
      P.finalState input q =
        encPair (carry q) (encWordLists ((edges q).map fun e ↦
          let tgt := if useRight then n_V + e.2 else e.1
          if h : tgt < N then hdrVal ⟨tgt, h⟩ else [])) := by
  intro input P
  set W_in := W_carry + 2 + 2 * E_cap + W_val
  set R_cap := E_cap + 1
  set W_pay := max 3 (W_val + 1)
  change W_in + 2 + R_cap * (W_pay + W_val + 6) +
    (3 + H * B) * max (B + 1) (W_val + 4) ≤ S at hS1
  change R_cap * (W_pay + 3) ≤ S at hS3
  have hR_pos : 1 ≤ R_cap := Nat.succ_le_succ (Nat.zero_le _)
  have hin_le : ∀ p, (input p).length ≤ W_in := fun p ↦ by
    dsimp only [input]
    rw [encPair_length, encPair_length, encNatPairs_length]
    have h1 := hcarry p; have h2 := hedges_len p; have h3 := hhdr_len p
    omega
  set initRecs : Fin N → List (ℕ × List ℕ) := fun p ↦
    (if p.val < 2 * n_V then [(2 * p.val, 0 :: hdrVal p)] else []) ++
    (List.finRange (edges p).length).map fun i ↦
      let e := (edges p)[i.val]'(i.isLt)
      let tgt := if useRight then n_V + e.2 else e.1
      (2 * tgt + 1, [1, p.val, i.val])
  have hinit_len : ∀ p, (initRecs p).length ≤ R_cap := fun p ↦ by
    dsimp only [initRecs]
    rw [List.length_append, List.length_map, List.length_finRange]
    have h1 := hedges_len p
    split_ifs <;> simp <;> omega
  have hinit_pay : ∀ p, ∀ r ∈ initRecs p, r.2.length ≤ W_pay := fun p r hr ↦ by
    dsimp only [initRecs] at hr
    rcases List.mem_append.mp hr with h1 | h2
    · split_ifs at h1
      · rw [List.mem_singleton.mp h1]; simp only [List.length_cons]; have := hhdr_len p; omega
      · simp at h1
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
      simp only [List.length_cons, List.length_nil]; omega
  have hinit_keys : ∀ p, ∀ r ∈ initRecs p, r.1 < B ^ D_key := fun p r hr ↦ by
    dsimp only [initRecs] at hr
    rcases List.mem_append.mp hr with h1 | h2
    · split_ifs at h1 with hpn
      · rw [List.mem_singleton.mp h1]; omega
      · simp at h1
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
      have hlt := hedges_lt p _ (List.getElem_mem i.isLt)
      dsimp only
      split_ifs <;> omega
  -- Stage 1: `prepP`
  let prepP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let p1 := decPair raw
      let p2 := decPair p1.2
      let es := (decNatPairs p2.1).take E_cap
      let hdr := p2.2.take W_val
      let hdrRecs : List (ℕ × List ℕ) :=
        if p.val < 2 * n_V then [(2 * p.val, 0 :: hdr)] else []
      let qRecs : List (ℕ × List ℕ) :=
        (List.finRange es.length).map fun i ↦
          let e := es[i.val]'(i.isLt)
          let tgt := if useRight then n_V + e.2 else e.1
          (2 * tgt + 1, [1, p.val, i.val])
      carryRecsCodec.encode (raw, hdrRecs ++ qRecs)
  have hprep_st :
      prepP.finalState input = fun p ↦ carryRecsCodec.encode (input p, initRecs p) := by
    funext p
    rw [MPCProtocol.localStep_finalState]
    dsimp only [prepP, input]
    rw [decPair_encPair, decPair_encPair, decNatPairs_encNatPairs,
      List.take_of_length_le (hedges_len p), List.take_of_length_le (hhdr_len p)]
  have hprep_valid : prepP.ValidOn input := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ (hin_le p).trans (by omega))
    intro p
    have hst := congrFun hprep_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]
    have h1 := carryRecsCodec_length_le (input p) (initRecs p) W_in R_cap W_pay (hin_le p)
      (hinit_len p) (hinit_pay p)
    have h2 : R_cap * (W_pay + 2) ≤ R_cap * (W_pay + W_val + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  -- Stage 2: `sortP`
  let sortP := mpcRadixSort (N := N) (S := S) H B R_cap D_key
  have hsort_S1 : W_in + 2 + R_cap * (W_pay + 2) + (3 + H * B) * (B + 1) ≤ S := by
    have h1 : R_cap * (W_pay + 2) ≤ R_cap * (W_pay + W_val + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (3 + H * B) * (B + 1) ≤ (3 + H * B) * max (B + 1) (W_val + 4) :=
      Nat.mul_le_mul_left _ (le_max_left _ _)
    omega
  have hsort_S2 : B * (2 * B + 2) ≤ S := by
    have : 2 * B + 2 ≤ 2 * max B (W_val + 3) + 2 := by omega
    exact (Nat.mul_le_mul_left B this).trans hS2
  obtain ⟨hsort_valid, sortedRecs, hsort_fin, hsort_len, hsort_pay, hsort_perm, hsort_pw⟩ :=
    mpcRadixSort_spec (N := N) (S := S) hH hB hN hR_pos input initRecs hin_le
      hinit_len hinit_pay hinit_keys hsort_S1 hsort_S2 hS3
  -- Stage 3: `bcastP`
  let bcastP := mpcSegBroadcast (N := N) (S := S) H B (W_val + 1)
  have hbcast_S1 : W_in + 2 + R_cap * (W_pay + (W_val + 1) + 5) +
      (3 + H * B) * ((W_val + 1) + 3) ≤ S := by
    have h1 : (3 + H * B) * (W_val + 4) ≤ (3 + H * B) * max (B + 1) (W_val + 4) :=
      Nat.mul_le_mul_left _ (le_max_right _ _)
    have h2 : W_pay + (W_val + 1) + 5 = W_pay + W_val + 6 := by omega
    have h3 : W_val + 1 + 3 = W_val + 4 := by omega
    rw [h2, h3]; omega
  have hbcast_S2 : B * (2 * ((W_val + 1) + 2) + 2) ≤ S := by
    have : 2 * (W_val + 3) + 2 ≤ 2 * max B (W_val + 3) + 2 := by omega
    exact (Nat.mul_le_mul_left B this).trans hS2
  have hbcast_spec := mpcSegBroadcast_spec (N := N) (S := S) (W := W_val + 1) hH hB hN
    input sortedRecs hin_le hsort_len hsort_pay hbcast_S1 hbcast_S2
  set mon := lastKeyValMonoid (W_val + 1)
  set excl : Fin N → Option (ℕ × BoundedWords (W_val + 1)) := fun p ↦
    blockFold mon (fun q ↦ localLastHeader (W_val + 1) (sortedRecs q)) 0 p.val
  set bcastState : Fin N → List ℕ := fun p ↦
    encPair (input p) (encWordLists ((scanKeyBroadcast (W_val + 1) (excl p) (sortedRecs p)).map
      fun item ↦ match item.2.2 with
        | none => item.1 :: 0 :: encPair item.2.1 []
        | some bw => item.1 :: 1 :: encPair item.2.1 bw.words))
  have hbcast_fin : bcastP.finalState (fun p ↦ carryRecsCodec.encode (input p, sortedRecs p)) =
      bcastState := by
    funext p
    rw [show bcastP = mpcSegBroadcast H B (W_val + 1) from rfl, hbcast_spec.2 p]
    dsimp only [bcastState, excl, mon]
    congr 2
    apply List.map_congr_left
    intro item _
    cases item.2.2 <;> rfl
  -- Stage 4: `deliverP`
  let cId : WordCodec (List ℕ) := ⟨id, id, fun _ ↦ rfl⟩
  let sendFn : Fin N → List ℕ → List ℕ × List (Fin N × List ℕ) := fun _ raw ↦
    let pair := decPair raw
    let items := decWordLists pair.2
    let msgs : List (Fin N × List ℕ) := items.filterMap fun item ↦
      match item with
      | _ :: 1 :: rest =>
        let p2 := decPair rest
        match p2.1, p2.2 with
        | [1, req, idx], 0 :: valWords =>
          if hreq : req < N then some (⟨req, hreq⟩, idx :: valWords) else none
        | _, _ => none
      | _ => none
    (pair.1, msgs)
  let recvFn : Fin N → List ℕ → List (Fin N × List ℕ) → List ℕ :=
    fun _ keptRaw inbox ↦
      let p1 := decPair keptRaw
      let p2 := decPair p1.2
      let es := (decNatPairs p2.1).take E_cap
      let vals := (List.finRange es.length).map fun i ↦
        match inbox.find? fun m ↦ m.2.head? == some i.val with
        | some m => m.2.tail
        | none => []
      encPair p1.1 (encWordLists vals)
  let deliverP : MPCProtocol N S 1 (Fin N → List ℕ) := typedRound cId cId sendFn recvFn
  let fItem (item : ℕ × List ℕ × Option (BoundedWords (W_val + 1))) :
      Option (Fin N × List ℕ) :=
    match item.2.2 with
    | some bw =>
      match item.2.1, bw.words with
      | [1, req, idx], 0 :: valWords =>
        if hreq : req < N then some ((⟨req, hreq⟩ : Fin N), idx :: valWords) else none
      | _, _ => none
    | none => none
  have hsend_decode : ∀ p,
      sendFn p (bcastState p) =
        (input p, (scanKeyBroadcast (W_val + 1) (excl p) (sortedRecs p)).filterMap fItem) := by
    intro p
    simp only [sendFn, bcastState, decPair_encPair, decWordLists_encWordLists, List.filterMap_map]
    congr 1
    apply List.filterMap_congr
    intro item _
    rcases item with ⟨k, pay, mbw⟩
    cases mbw with
    | none => simp [fItem]
    | some bw => simp [fItem, decPair_encPair]
  have hf_bd : ∀ item m, fItem item = some m → m.2.length + 1 ≤ W_val + 2 := by
    rintro ⟨k, pay, mbw⟩ m hm
    dsimp only [fItem] at hm
    cases mbw with
    | none => simp at hm
    | some bw =>
      have hbw := bw.length_le
      cases pay with
      | nil => simp at hm
      | cons a as =>
        cases a with
        | zero => simp at hm
        | succ a' =>
          cases a' with
          | succ _ => simp at hm
          | zero =>
            cases as with
            | nil => simp at hm
            | cons req rs =>
              cases rs with
              | nil => simp at hm
              | cons idx rs' =>
                cases rs' with
                | cons _ _ => simp at hm
                | nil =>
                  cases hbw_eq : bw.words with
                  | nil => simp [hbw_eq] at hm
                  | cons tag rest =>
                    cases tag with
                    | succ _ => simp [hbw_eq] at hm
                    | zero =>
                      rw [hbw_eq, List.length_cons] at hbw
                      simp only [hbw_eq] at hm
                      by_cases hreq : req < N
                      · rw [dite_eq_left hreq, Option.some.injEq] at hm
                        rw [← hm]; simp only [List.length_cons]; omega
                      · rw [dite_eq_right hreq] at hm; simp at hm
  have hsend_len : ∀ p,
      ((sendFn p (bcastState p)).2.map fun m ↦ m.2.length + 1).sum ≤ R_cap * (W_val + 2) := by
    intro p
    rw [hsend_decode p]
    have hgen : ∀ (l : List (ℕ × List ℕ × Option (BoundedWords (W_val + 1)))),
        ((l.filterMap fItem).map fun m ↦ m.2.length + 1).sum ≤ l.length * (W_val + 2) := by
      intro l
      induction l with
      | nil => simp
      | cons item rest ih =>
        rw [List.filterMap_cons, List.length_cons, Nat.succ_mul]
        cases hfi : fItem item with
        | none => dsimp only; omega
        | some m =>
          have hmb := hf_bd item m hfi
          simp only [List.map_cons, List.sum_cons]; omega
    exact (hgen _).trans
      (by rw [scanKeyBroadcast_length]; exact Nat.mul_le_mul_right _ (hsort_len p))
  let inQ (q : Fin N) : List (Fin N × List ℕ) :=
    (List.finRange N).flatMap fun p ↦
      (sendFn p (bcastState p)).2.filterMap fun msg ↦ if msg.1 = q then some (p, msg.2) else none
  -- Bound incoming message count and sizes at machine `q`
  have hrecv_len : ∀ q,
      (inQ q).length ≤ R_cap ∧ ∀ m ∈ inQ q, m.2.length + 1 ≤ W_val + 2 := by
    intro q
    have hmsg_bd : ∀ m ∈ inQ q, m.2.length + 1 ≤ W_val + 2 := by
      intro m hm
      dsimp only [inQ] at hm
      rw [List.mem_flatMap] at hm
      obtain ⟨p, _, hp⟩ := hm
      rw [hsend_decode p, List.mem_filterMap] at hp
      obtain ⟨msg, hmsg, hif⟩ := hp
      by_cases hmq : msg.1 = q
      · rw [ite_eq_left hmq, Option.some.injEq] at hif
        rw [← hif]
        rw [List.mem_filterMap] at hmsg
        obtain ⟨item, _, hfi⟩ := hmsg
        exact hf_bd item msg hfi
      · rw [ite_eq_right hmq] at hif; simp at hif
    refine ⟨?_, hmsg_bd⟩
    let isReqForQ (r : ℕ × List ℕ) : Bool :=
      match r.2 with
      | [1, req, _] => decide (req = q.val)
      | _ => false
    have hper_p : ∀ p,
        ((sendFn p (bcastState p)).2.filterMap fun msg ↦
          if msg.1 = q then some (p, msg.2) else none).length ≤
        ((sortedRecs p).filter isReqForQ).length := by
      intro p
      rw [hsend_decode p, List.filterMap_filterMap]
      let fQ (item : ℕ × List ℕ × Option (BoundedWords (W_val + 1))) :
          Option (Fin N × List ℕ) :=
        Option.bind (fItem item) fun msg ↦ if msg.1 = q then some (p, msg.2) else none
      have hfm_le : ∀ (xs : List (ℕ × List ℕ × Option (BoundedWords (W_val + 1))))
          (ys : List (ℕ × List ℕ)),
          xs.length = ys.length →
          (∀ i (hi : i < xs.length) (hi' : i < ys.length), (xs[i]'hi).2.1 = (ys[i]'hi').2) →
          (xs.filterMap fQ).length ≤ (ys.filter isReqForQ).length := by
        intro xs
        induction xs with
        | nil => intro ys _ _; simp
        | cons x xs ih =>
          intro ys hlen hpay_eq
          cases ys with
          | nil => simp at hlen
          | cons y ys =>
            have h0 : x.2.1 = y.2 := hpay_eq 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
            have hrest := ih ys (by simpa using hlen) fun i hi hi' ↦
              hpay_eq (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi')
            rw [List.filterMap_cons, List.filter_cons]
            cases hfx : fQ x with
            | none => split_ifs <;> simp <;> omega
            | some m =>
              have hyq : isReqForQ y = true := by
                rcases x with ⟨k, pay, mbw⟩
                dsimp only [fQ, fItem] at hfx
                cases mbw with
                | none => simp at hfx
                | some bw =>
                  cases pay with
                  | nil => simp at hfx
                  | cons a as =>
                    cases a with
                    | zero => simp at hfx
                    | succ a' =>
                      cases a' with
                      | succ _ => simp at hfx
                      | zero =>
                        cases as with
                        | nil => simp at hfx
                        | cons req rs =>
                          cases rs with
                          | nil => simp at hfx
                          | cons idx rs' =>
                            cases rs' with
                            | cons _ _ => simp at hfx
                            | nil =>
                              cases hbw : bw.words with
                              | nil => simp [hbw] at hfx
                              | cons tag rest =>
                                cases tag with
                                | succ _ => simp [hbw] at hfx
                                | zero =>
                                  simp only [hbw] at hfx
                                  by_cases hreq : req < N
                                  · rw [dite_eq_left hreq, Option.bind_some] at hfx
                                    by_cases hmq : (⟨req, hreq⟩ : Fin N) = q
                                    · have hreq_q : req = q.val := congrArg Fin.val hmq
                                      dsimp only [isReqForQ]; rw [← h0]; simp [hreq_q]
                                    · rw [ite_eq_right hmq] at hfx; simp at hfx
                                  · rw [dite_eq_right hreq] at hfx; simp at hfx
              rw [ite_eq_left hyq, List.length_cons, List.length_cons]
              omega
      exact hfm_le _ (sortedRecs p) (scanKeyBroadcast_length _ _ _)
        (scanKeyBroadcast_getElem_pay (W_val + 1) (excl p) (sortedRecs p))
    have hsum_inQ :
        (inQ q).length ≤ (((List.finRange N).flatMap sortedRecs).filter isReqForQ).length := by
      dsimp only [inQ]
      rw [List.filter_flatMap, List.length_flatMap, List.length_flatMap]
      exact List.sum_le_sum fun p _ ↦ hper_p p
    have hperm_len : (((List.finRange N).flatMap sortedRecs).filter isReqForQ).length =
        (((List.finRange N).flatMap initRecs).filter isReqForQ).length :=
      (hsort_perm.filter isReqForQ).length_eq
    have hinit_q : (((List.finRange N).flatMap initRecs).filter isReqForQ).length ≤ R_cap := by
      rw [List.filter_flatMap, List.length_flatMap]
      have hzero : ∀ p : Fin N, p ≠ q → ((initRecs p).filter isReqForQ).length = 0 := by
        intro p hpq
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro r hr
        dsimp only [initRecs] at hr
        rcases List.mem_append.mp hr with h1 | h2
        · split_ifs at h1
          · rw [List.mem_singleton.mp h1]; simp [isReqForQ]
          · simp at h1
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
          simp only [isReqForQ, decide_eq_true_eq]
          exact fun h ↦ hpq (Fin.ext h)
      have hsum_single : ∀ (l : List (Fin N)) (f : Fin N → ℕ),
          l.Nodup → (∀ p ∈ l, p ≠ q → f p = 0) → (l.map f).sum ≤ f q := by
        intro l f
        induction l with
        | nil => intro _ _; simp
        | cons x xs ih =>
          intro hnd hz
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.sum_cons]
          by_cases hxq : x = q
          · subst hxq
            have hrest : (xs.map f).sum = 0 := by
              rw [List.sum_eq_zero_iff]
              intro v hv
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
              exact hz y (List.mem_cons_of_mem x hy) (fun h ↦ hnd.1 (h ▸ hy))
            omega
          · rw [hz x (List.mem_cons_self ..) hxq, zero_add]
            exact ih hnd.2 fun y hy ↦ hz y (List.mem_cons_of_mem x hy)
      calc ((List.finRange N).map fun p ↦ ((initRecs p).filter isReqForQ).length).sum
          ≤ ((initRecs q).filter isReqForQ).length :=
            hsum_single (List.finRange N) _ (List.nodup_finRange N) fun p _ ↦ hzero p
        _ ≤ (initRecs q).length := List.length_filter_le _ _
        _ ≤ R_cap := hinit_len q
    omega
  -- Unique headers for every `v < 2 * n_V`
  have hhdr_in : ∀ (v : ℕ) (hv : v < 2 * n_V),
      (2 * v, 0 :: hdrVal ⟨v, lt_of_lt_of_le hv hn_V⟩) ∈
        (List.finRange N).flatMap sortedRecs := by
    intro v hv
    rw [hsort_perm.mem_iff, List.mem_flatMap]
    refine ⟨⟨v, lt_of_lt_of_le hv hn_V⟩, List.mem_finRange _, ?_⟩
    dsimp only [initRecs]
    rw [ite_eq_left hv]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  have hhdr_uniq : ∀ (v : ℕ) (hv : v < 2 * n_V) (hdr' : List ℕ),
      (2 * v, hdr') ∈ (List.finRange N).flatMap sortedRecs →
      hdr' = 0 :: hdrVal ⟨v, lt_of_lt_of_le hv hn_V⟩ := by
    intro v hv hdr' hmem
    rw [hsort_perm.mem_iff, List.mem_flatMap] at hmem
    obtain ⟨p', _, hp'⟩ := hmem
    dsimp only [initRecs] at hp'
    rcases List.mem_append.mp hp' with h1 | h2
    · split_ifs at h1 with hp'n
      · rw [List.mem_singleton, Prod.mk.injEq] at h1
        have h1fst : 2 * v = 2 * p'.val := h1.1
        have hpv : p' = ⟨v, lt_of_lt_of_le hv hn_V⟩ := Fin.ext (show p'.val = v by omega)
        rw [h1.2, hpv]
      · simp at h1
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp h2
      have := congrArg Prod.fst hi; omega
  -- Exact characterization of `inQ q`!
  let valOf (e : ℕ × ℕ) : List ℕ :=
    let tgt := if useRight then n_V + e.2 else e.1
    if h : tgt < N then hdrVal ⟨tgt, h⟩ else []
  have hinQ_sound : ∀ q m, m ∈ inQ q →
      ∃ i : Fin (edges q).length, m.2 = i.val :: valOf ((edges q)[i.val]'i.isLt) := by
    intro q m hm
    dsimp only [inQ] at hm
    rw [List.mem_flatMap] at hm
    obtain ⟨p, _, hp⟩ := hm
    rw [hsend_decode p, List.mem_filterMap] at hp
    obtain ⟨msg, hmsg, hif⟩ := hp
    by_cases hmq : msg.1 = q
    · rw [ite_eq_left hmq, Option.some.injEq] at hif
      rw [← hif]
      rw [List.mem_filterMap] at hmsg
      obtain ⟨item, hitem, hfi⟩ := hmsg
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hitem
      have hj_rec : j < (sortedRecs p).length := by rwa [scanKeyBroadcast_length] at hj
      have hitem_pay : ((scanKeyBroadcast (W_val + 1) (excl p) (sortedRecs p))[j]'hj).2.1 =
          ((sortedRecs p)[j]'hj_rec).2 :=
        scanKeyBroadcast_getElem_pay (W_val + 1) (excl p) (sortedRecs p) j hj hj_rec
      rcases hcur : (scanKeyBroadcast (W_val + 1) (excl p) (sortedRecs p))[j]'hj with
        ⟨k_it, pay_it, mbw⟩
      rw [hcur] at hfi hitem_pay
      dsimp only [fItem] at hfi
      cases mbw with
      | none => simp at hfi
      | some bw =>
        cases pay_it with
        | nil => simp at hfi
        | cons a as =>
          cases a with
          | zero => simp at hfi
          | succ a' =>
            cases a' with
            | succ _ => simp at hfi
            | zero =>
              cases as with
              | nil => simp at hfi
              | cons req rs =>
                cases rs with
                | nil => simp at hfi
                | cons idx rs' =>
                  cases rs' with
                  | cons _ _ => simp at hfi
                  | nil =>
                    cases hbw_eq : bw.words with
                    | nil => simp [hbw_eq] at hfi
                    | cons tag valWords =>
                      cases tag with
                      | succ _ => simp [hbw_eq] at hfi
                      | zero =>
                        simp only [hbw_eq] at hfi
                        by_cases hreq : req < N
                        · rw [dite_eq_left hreq, Option.some.injEq] at hfi
                          rw [← hfi] at hmq ⊢
                          have hreq_q : req = q.val := congrArg Fin.val hmq
                          subst hreq_q
                          have hrec_mem : (sortedRecs p)[j]'hj_rec ∈
                              (List.finRange N).flatMap initRecs := by
                            rw [← hsort_perm.mem_iff, List.mem_flatMap]
                            exact ⟨p, List.mem_finRange p, List.getElem_mem hj_rec⟩
                          rw [List.mem_flatMap] at hrec_mem
                          obtain ⟨p₀, _, hp₀⟩ := hrec_mem
                          dsimp only [initRecs] at hp₀
                          rcases List.mem_append.mp hp₀ with hhd | hqr
                          · split_ifs at hhd
                            · have := congrArg Prod.snd (List.mem_singleton.mp hhd)
                              rw [← hitem_pay] at this; simp at this
                            · simp at hhd
                          · obtain ⟨i, _, hi_eq⟩ := List.mem_map.mp hqr
                            have hpay_eq := congrArg Prod.snd hi_eq
                            rw [← hitem_pay] at hpay_eq
                            simp only [List.cons.injEq, and_true] at hpay_eq
                            rcases hpay_eq with ⟨_, hp₀_eq, hidx_eq⟩
                            have hp₀q : p₀ = q := Fin.ext hp₀_eq
                            subst hp₀q
                            subst hidx_eq
                            set e := (edges p₀)[i.val]'i.isLt
                            set tgt := if useRight then n_V + e.2 else e.1
                            have htgt_lt : tgt < 2 * n_V := by
                              have := hedges_lt p₀ e (List.getElem_mem i.isLt)
                              dsimp only [tgt]; split_ifs <;> omega
                            have hkey_rec : (sortedRecs p)[j]'hj_rec =
                                (2 * tgt + 1, [1, p₀.val, i.val]) := by rw [← hi_eq]
                            have hhdr_len' :
                                (0 :: hdrVal ⟨tgt, lt_of_lt_of_le htgt_lt hn_V⟩).length ≤
                                  W_val + 1 := by
                              simp only [List.length_cons]
                              have := hhdr_len ⟨tgt, lt_of_lt_of_le htgt_lt hn_V⟩; omega
                            obtain ⟨hj', hexact⟩ :=
                              scanKeyBroadcast_exact (W := W_val + 1) sortedRecs hsort_pw p j
                                hj_rec tgt [1, p₀.val, i.val] hkey_rec
                                (0 :: hdrVal ⟨tgt, lt_of_lt_of_le htgt_lt hn_V⟩) hhdr_len'
                                (hhdr_in tgt htgt_lt) (hhdr_uniq tgt htgt_lt)
                            rw [hcur] at hexact
                            simp only [Prod.mk.injEq, Option.some.injEq] at hexact
                            have hbw_val : bw.words =
                                0 :: hdrVal ⟨tgt, lt_of_lt_of_le htgt_lt hn_V⟩ :=
                              congrArg BoundedWords.words hexact.2.2
                            rw [hbw_eq] at hbw_val
                            simp only [List.cons.injEq, true_and] at hbw_val
                            refine ⟨i, ?_⟩
                            dsimp only [valOf]
                            rw [dite_eq_left (lt_of_lt_of_le htgt_lt hn_V), hbw_val]
                        · rw [dite_eq_right hreq] at hfi; simp at hfi
    · rw [ite_eq_right hmq] at hif; simp at hif
  have hinQ_complete : ∀ q (i : Fin (edges q).length),
      ∃ p : Fin N, (p, i.val :: valOf ((edges q)[i.val]'i.isLt)) ∈ inQ q := by
    intro q i
    set e := (edges q)[i.val]'i.isLt
    set tgt := if useRight then n_V + e.2 else e.1
    have htgt_lt : tgt < 2 * n_V := by
      have := hedges_lt q e (List.getElem_mem i.isLt)
      dsimp only [tgt]; split_ifs <;> omega
    have hq_mem : (2 * tgt + 1, [1, q.val, i.val]) ∈ (List.finRange N).flatMap sortedRecs := by
      rw [hsort_perm.mem_iff, List.mem_flatMap]
      refine ⟨q, List.mem_finRange q, List.mem_append_right _ ?_⟩
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    rw [List.mem_flatMap] at hq_mem
    obtain ⟨p, _, hp⟩ := hq_mem
    obtain ⟨j, hj, hrec⟩ := List.getElem_of_mem hp
    have hhdr_len' : (0 :: hdrVal ⟨tgt, lt_of_lt_of_le htgt_lt hn_V⟩).length ≤ W_val + 1 := by
      simp only [List.length_cons]
      have := hhdr_len ⟨tgt, lt_of_lt_of_le htgt_lt hn_V⟩; omega
    obtain ⟨hj', hexact⟩ :=
      scanKeyBroadcast_exact (W := W_val + 1) sortedRecs hsort_pw p j hj tgt [1, q.val, i.val] hrec
        (0 :: hdrVal ⟨tgt, lt_of_lt_of_le htgt_lt hn_V⟩) hhdr_len' (hhdr_in tgt htgt_lt)
        (hhdr_uniq tgt htgt_lt)
    refine ⟨p, ?_⟩
    dsimp only [inQ]
    rw [List.mem_flatMap]
    refine ⟨p, List.mem_finRange p, ?_⟩
    rw [hsend_decode p, List.mem_filterMap]
    refine ⟨(q, i.val :: valOf e), ?_, by simp⟩
    rw [List.mem_filterMap]
    refine ⟨_, List.getElem_mem hj', ?_⟩
    rw [hexact]
    simp [fItem, valOf, tgt, q.isLt, lt_of_lt_of_le htgt_lt hn_V]
  have hdel_fin : ∀ q, deliverP.finalState bcastState q =
      encPair (carry q) (encWordLists ((edges q).map valOf)) := by
    intro q
    have h1 := typedRound_finalState (S := S) cId cId sendFn recvFn bcastState q
    have hkept : (sendFn q (bcastState q)).1 = input q := by rw [hsend_decode q]
    dsimp only [deliverP]
    change (typedRound cId cId sendFn recvFn).finalState (fun p ↦ cId.encode (bcastState p)) q = _
    rw [h1, hkept]
    dsimp only [cId, id_eq, recvFn, input]
    rw [decPair_encPair, decPair_encPair, decNatPairs_encNatPairs,
      List.take_of_length_le (hedges_len q)]
    congr 2
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      rw [List.length_map, List.length_finRange] at h1
      rw [List.getElem_map, List.getElem_finRange, List.getElem_map]
      simp only [Fin.val_cast]
      change (match (inQ q).find? fun m ↦ m.2.head? == some idx with
        | some m => m.2.tail | none => []) = valOf ((edges q)[idx]'h1)
      obtain ⟨p, hp⟩ := hinQ_complete q ⟨idx, h1⟩
      cases hfind : (inQ q).find? (fun m ↦ m.2.head? == some idx) with
      | none =>
        exfalso
        have hfalse := List.find?_eq_none.mp hfind _ hp
        simp at hfalse
      | some m =>
        have hm_mem := List.mem_of_find?_eq_some hfind
        have hm_pred := List.find?_some hfind
        obtain ⟨i', hi'⟩ := hinQ_sound q m hm_mem
        dsimp only
        rw [hi'] at hm_pred ⊢
        simp only [List.head?_cons, beq_iff_eq, Option.some.injEq] at hm_pred
        have hi_eq : i' = ⟨idx, h1⟩ := Fin.ext hm_pred
        rw [hi_eq]; rfl
  have hdel_valid : deliverP.ValidOn bcastState := by
    change (typedRound cId cId sendFn recvFn).ValidOn (fun p ↦ cId.encode (bcastState p))
    apply typedRound_validOn cId cId sendFn recvFn bcastState
    · intro p
      dsimp only [cId, id_eq]
      rw [← hbcast_fin]
      exact hbcast_spec.1.finalState_le p
    · intro p
      dsimp only [cId, id_eq]
      have h1 := hsend_len p
      have h2 : R_cap * (W_val + 2) ≤ R_cap * (W_pay + 3) := Nat.mul_le_mul_left _ (by omega)
      omega
    · intro q
      dsimp only [cId, id_eq]
      obtain ⟨hlen, hbd⟩ := hrecv_len q
      have hsum : ((inQ q).map fun m ↦ m.2.length + 1).sum ≤ (inQ q).length * (W_val + 2) := by
        have hgen : ∀ (l : List (Fin N × List ℕ)),
            (∀ m ∈ l, m.2.length + 1 ≤ W_val + 2) →
            (l.map fun m ↦ m.2.length + 1).sum ≤ l.length * (W_val + 2) := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons m ms ih =>
            intro hm
            rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have := hm m (List.mem_cons_self ..)
            have := ih fun x hx ↦ hm x (List.mem_cons_of_mem m hx)
            omega
        exact hgen (inQ q) hbd
      have hmul : (inQ q).length * (W_val + 2) ≤ R_cap * (W_pay + 3) :=
        Nat.mul_le_mul hlen (by omega)
      have hgoal : (List.map (fun m : Fin N × List ℕ ↦ m.2.length + 1)
          (List.flatMap (fun p ↦ List.filterMap
            (fun msg ↦ if msg.1 = q then some (p, msg.2) else none)
            (sendFn p (bcastState p)).2) (List.finRange N))).sum =
          ((inQ q).map fun m ↦ m.2.length + 1).sum := rfl
      omega
    · intro q
      have h1 := hdel_fin q
      have h2 := typedRound_finalState (S := S) cId cId sendFn recvFn bcastState q
      change (typedRound cId cId sendFn recvFn).finalState
          (fun p ↦ cId.encode (bcastState p)) q = _ at h1
      rw [h2] at h1
      dsimp only [cId, id_eq] at h1 ⊢
      rw [h1, encPair_length, encWordLists_length]
      have hval_len : ∀ e ∈ edges q, (valOf e).length ≤ W_val := fun e _ ↦ by
        dsimp only [valOf]
        by_cases h : (if useRight then n_V + e.2 else e.1) < N
        · rw [dite_eq_left h]; exact hhdr_len _
        · rw [dite_eq_right h]; simp
      have hsum : ∀ (l : List (ℕ × ℕ)), (∀ e ∈ l, (valOf e).length ≤ W_val) →
          ((l.map valOf).map fun w ↦ w.length + 1).sum ≤ l.length * (W_val + 1) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons e es ih =>
          intro hl
          rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have := hl e (List.mem_cons_self ..)
          have := ih fun x hx ↦ hl x (List.mem_cons_of_mem e hx)
          omega
      have h3 := hsum (edges q) hval_len
      have h4 : (edges q).length * (W_val + 1) ≤ E_cap * (W_val + 1) :=
        Nat.mul_le_mul_right _ (hedges_len q)
      have h5 : E_cap * (W_val + 1) ≤ R_cap * (W_pay + W_val + 6) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h6 := hcarry q
      omega
  have hP_eq : P = (((prepP.seq sortP).seq bcastP).seq deliverP).castRounds (by omega) := rfl
  refine ⟨?_, ?_⟩
  · rw [hP_eq]
    apply MPCProtocol.castRounds_validOn
    apply MPCProtocol.seq_validOn
    · apply MPCProtocol.seq_validOn
      · apply MPCProtocol.seq_validOn hprep_valid
        rw [hprep_st]; exact hsort_valid
      · rw [MPCProtocol.seq_finalState, hprep_st,
          show sortP.finalState _ = _ from funext hsort_fin]
        exact hbcast_spec.1
    · rw [MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, hprep_st,
        show sortP.finalState _ = _ from funext hsort_fin, hbcast_fin]
      exact hdel_valid
  · intro q
    rw [hP_eq, MPCProtocol.castRounds_finalState, MPCProtocol.seq_finalState,
      MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, hprep_st,
      show sortP.finalState _ = _ from funext hsort_fin, hbcast_fin]
    exact hdel_fin q

end VertexToEdgeLookup

end Papers.arxiv_2509_21729

end

