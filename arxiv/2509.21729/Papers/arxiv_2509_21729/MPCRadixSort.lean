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
public import Papers.arxiv_2509_21729.MPCSegmented
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Sublinear MPC `B`-ary LSD Radix Sort

This module implements and verifies `mpcRadixSort`: a deterministic `D * (2 * H + 1)`-round
`B`-ary least-significant-digit radix sort across `N ≤ B ^ H` MPC machines, built on
`mpcTreeAllReduce (vecAddMonoid B)`.

## Main definitions
* `mpcRadixPass`: single `(2 * H + 1)`-round stable counting-sort pass on digit `d`.
* `mpcRadixSort`: full `D * (2 * H + 1)`-round deterministic radix sort for keys `< B ^ D`.

## Main results
* `mpcRadixPass_spec`: strict `ValidOn`, carry preservation, `List.Perm`, load balance `≤ R_cap`,
  and stable sorting by digit `d`.
* `mpcRadixSort_spec`: strict `ValidOn`, carry preservation, `List.Perm`, load balance `≤ R_cap`,
  and globally sorted key order.
-/

namespace Papers.arxiv_2509_21729

public section

section RadixSort

/-- Number of records in `recs` having digit `b` at base-`B` position `d`. -/
def countDigit (B d b : ℕ) (recs : List (ℕ × List ℕ)) : ℕ :=
  (recs.filter fun r ↦ (r.1 / B ^ d) % B == b).length

/-- Local digit-frequency vector for digit position `d` in base `B`. -/
def digitCounts (B d : ℕ) (recs : List (ℕ × List ℕ)) : Fin B → ℕ :=
  fun b ↦ countDigit B d b.val recs

/-- Attach to each record `r` at position `i` its local rank among records with the same digit. -/
private def tagLocalRanks (B d : ℕ) :
    List (ℕ × List ℕ) → (ℕ → ℕ) → List ((ℕ × List ℕ) × ℕ)
  | [], _ => []
  | r :: rs, seen =>
    let dig := (r.1 / B ^ d) % B
    let idx := seen dig
    (r, idx) :: tagLocalRanks B d rs (fun b ↦ if b = dig then idx + 1 else seen b)

private theorem tagLocalRanks_length (B d : ℕ) (recs : List (ℕ × List ℕ)) (seen : ℕ → ℕ) :
    (tagLocalRanks B d recs seen).length = recs.length := by
  induction recs generalizing seen with
  | nil => rfl
  | cons r rs ih => simp [tagLocalRanks, ih]

private theorem tagLocalRanks_getElem (B d : ℕ) (recs : List (ℕ × List ℕ)) (seen : ℕ → ℕ)
    (i : ℕ) (hi : i < recs.length) :
    let tagged := tagLocalRanks B d recs seen
    have hi' : i < tagged.length := by simpa [tagged, tagLocalRanks_length] using hi
    let r := recs[i]'hi
    let dig := (r.1 / B ^ d) % B
    tagged[i]'hi' = (r, seen dig + countDigit B d dig (recs.take i)) := by
  induction recs generalizing seen i with
  | nil => simp at hi
  | cons r₀ rs ih =>
    cases i with
    | zero =>
      simp [tagLocalRanks, countDigit]
    | succ i =>
      dsimp only [tagLocalRanks, List.getElem_cons_succ, List.take_succ_cons]
      have hi_rs : i < rs.length := Nat.lt_of_succ_lt_succ hi
      have hrec := ih (fun b ↦ if b = (r₀.1 / B ^ d) % B then seen ((r₀.1 / B ^ d) % B) + 1
        else seen b) i hi_rs
      dsimp only at hrec
      rw [hrec]
      congr 1
      set dig := (rs[i].1 / B ^ d) % B
      dsimp only [countDigit]
      rw [List.filter_cons]
      by_cases heq : (r₀.1 / B ^ d) % B = dig
      · rw [ite_eq_left heq.symm, heq]
        have hbeq : (dig == dig) = true := beq_iff_eq.mpr rfl
        simp only [hbeq, ↓reduceIte, List.length_cons]
        omega
      · rw [ite_eq_right (Ne.symm heq)]
        have hbeq : ((r₀.1 / B ^ d) % B == dig) = false := beq_eq_false_iff_ne.mpr heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]

/-- Global destination rank for record `i` on machine `p` in pass `d`. -/
private def globalRank {N : ℕ} (B d : ℕ) (recs : Fin N → List (ℕ × List ℕ))
    (p : Fin N) (i : ℕ) (hi : i < (recs p).length) : ℕ :=
  let r := (recs p)[i]'hi
  let dig := (r.1 / B ^ d) % B
  let totBefore := ((List.finRange B).filter fun b ↦ decide (b.val < dig)).foldl
    (fun acc b ↦ acc + ((List.finRange N).map fun q ↦ countDigit B d b.val (recs q)).sum) 0
  let prefBefore := ((List.finRange N).filter fun q ↦ decide (q.val < p.val)).foldl
    (fun acc q ↦ acc + countDigit B d dig (recs q)) 0
  totBefore + prefBefore + countDigit B d dig ((recs p).take i)

/-- Codec for routing messages `(slotInMachine, (key, payload))`. -/
private def radixMsgCodec : WordCodec (ℕ × (ℕ × List ℕ)) where
  encode m := m.1 :: m.2.1 :: m.2.2
  decode
    | a :: b :: rest => (a, (b, rest))
    | _ => (0, (0, []))
  left_inv _ := rfl

private def rawIdCodec : WordCodec (List ℕ) where
  encode := id
  decode := id
  left_inv _ := rfl

/-- Routing round following the `mpcTreeAllReduce` digit-count phase in radix pass `d`. -/
def mpcRadixRouteRound {N S : ℕ} (B R_cap d : ℕ) :
    MPCProtocol N S 1 (Fin N → List ℕ) :=
  typedRound (S := S) rawIdCodec radixMsgCodec
    (fun _ raw ↦
      let xs := decWordLists raw
      let carryAndRecs := xs.getD 0 []
      let totVec := (vecAddMonoid B).codec.decode (xs.getD 1 [])
      let prefVec := (vecAddMonoid B).codec.decode (xs.getD 2 [])
      let pair := carryRecsCodec.decode carryAndRecs
      let carry := pair.1
      let recs := pair.2
      let tagged := tagLocalRanks B d recs (fun _ ↦ 0)
      let msgs : List (Fin N × (ℕ × (ℕ × List ℕ))) := tagged.filterMap fun item ↦
        let r := item.1
        let locIdx := item.2
        let dig := (r.1 / B ^ d) % B
        let totBefore := ((List.finRange B).filter fun b ↦ decide (b.val < dig)).foldl
          (fun acc b ↦ acc + totVec b) 0
        let prefBefore := if h : dig < B then prefVec ⟨dig, h⟩ else 0
        let rank := totBefore + prefBefore + locIdx
        let dst := if R_cap = 0 then 0 else rank / R_cap
        let slot := if R_cap = 0 then 0 else rank % R_cap
        if hdst : dst < N then some (⟨dst, hdst⟩, (slot, r)) else none
      (carry, msgs))
    (fun _ carry inbox ↦
      let sorted := (inbox.map Prod.snd).mergeSort (fun a b ↦ decide (a.1 ≤ b.1))
      carryRecsCodec.encode (carry, sorted.map Prod.snd))

/-- Single `B`-ary LSD radix-sort pass (`2 * H + 1` rounds) on digit position `d`. -/
def mpcRadixPass {N S : ℕ} (H B R_cap d : ℕ) :
    MPCProtocol N S (H + H + 1) (Fin N → List ℕ) :=
  let prepP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let pair := carryRecsCodec.decode raw
      encPair raw ((vecAddMonoid B).codec.encode (digitCounts B d pair.2))
  let treeP := mpcTreeAllReduce (N := N) (S := S) (vecAddMonoid B) H B
  let routeP := mpcRadixRouteRound (N := N) (S := S) B R_cap d
  ((prepP.seq treeP).seq routeP).castRounds (by omega)

/-- Full deterministic `B`-ary LSD radix sort (`D * (2 * H + 1)` rounds) for keys `< B ^ D`. -/
def mpcRadixSort {N S : ℕ} (H B R_cap D : ℕ) :
    MPCProtocol N S (D * (H + H + 1)) (Fin N → List ℕ) :=
  MPCProtocol.iter D fun d ↦ mpcRadixPass H B R_cap d.val

private theorem list_sum_le_of_forall {α : Type*} (f : α → ℕ) (K : ℕ) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ K) → (l.map f).sum ≤ l.length * K
  | [], _ => by simp
  | x :: xs, hx => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hx x (List.mem_cons_self ..)
      have h2 := list_sum_le_of_forall f K xs fun y hy ↦ hx y (List.mem_cons_of_mem x hy)
      omega

private theorem countDigit_take_lt (B d : ℕ) (l : List (ℕ × List ℕ)) (i : ℕ) (hi : i < l.length) :
    countDigit B d ((l[i]'hi).1 / B ^ d % B) (l.take i) <
      countDigit B d ((l[i]'hi).1 / B ^ d % B) l := by
  set dig := (l[i]'hi).1 / B ^ d % B
  have hsplit : l = l.take i ++ (l[i]'hi) :: l.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i l]
    rw [← List.cons_getElem_drop_succ (h := hi)]
  dsimp only [countDigit]
  conv_rhs => rw [hsplit]
  rw [List.filter_append, List.filter_cons]
  have hbeq : ((l[i]'hi).1 / B ^ d % B == dig) = true := beq_iff_eq.mpr rfl
  simp only [hbeq, ↓reduceIte, List.length_append, List.length_cons]
  omega

private theorem countDigit_take_lt_of_lt (B d : ℕ) (l : List (ℕ × List ℕ)) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i < j)
    (heq : (l[i]'hi).1 / B ^ d % B = (l[j]'hj).1 / B ^ d % B) :
    countDigit B d ((l[i]'hi).1 / B ^ d % B) (l.take i) <
      countDigit B d ((l[j]'hj).1 / B ^ d % B) (l.take j) := by
  rw [← heq]
  have hsub : l.take j = l.take i ++ (l[i]'hi) :: (l.take j).drop (i + 1) := by
    have hi' : i < (l.take j).length := by rw [List.length_take]; omega
    have hget : (l.take j)[i]'hi' = l[i]'hi := List.getElem_take
    have htake : (l.take j).take i = l.take i := by rw [List.take_take, Nat.min_eq_left hij.le]
    conv_lhs => rw [← List.take_append_drop i (l.take j), htake,
      ← List.cons_getElem_drop_succ (h := hi'), hget]
  dsimp only [countDigit]
  rw [hsub, List.filter_append, List.filter_cons]
  have hbeq : ((l[i]'hi).1 / B ^ d % B == (l[i]'hi).1 / B ^ d % B) = true := beq_iff_eq.mpr rfl
  simp only [hbeq, ↓reduceIte, List.length_append, List.length_cons]
  omega

private theorem foldl_add_eq_sum {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (acc : ℕ), l.foldl (fun a x ↦ a + f x) acc = acc + (l.map f).sum
  | [], acc => by simp
  | x :: xs, acc => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_add_eq_sum f xs]
      omega

private theorem sum_countDigit_eq_length (B d : ℕ) (hB : 0 < B) (l : List (ℕ × List ℕ)) :
    ((List.finRange B).map fun b ↦ countDigit B d b.val l).sum = l.length := by
  induction l with
  | nil =>
    have : ((List.finRange B).map fun b ↦ countDigit B d b.val []) = List.replicate B 0 := by
      apply List.ext_getElem <;> simp [countDigit]
    rw [this, List.sum_replicate, smul_eq_mul, mul_zero]; rfl
  | cons r rs ih =>
    simp only [List.length_cons, ← ih]
    set dig : Fin B := ⟨(r.1 / B ^ d) % B, Nat.mod_lt _ hB⟩
    have hstep : ∀ (bs : List (Fin B)), bs.Nodup →
        (bs.map fun b ↦ countDigit B d b.val (r :: rs)).sum =
          (bs.map fun b ↦ countDigit B d b.val rs).sum + if dig ∈ bs then 1 else 0 := by
      intro bs
      induction bs with
      | nil => intro _; simp
      | cons b bs ihb =>
        intro hnd
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons, ihb hnd.2, List.mem_cons]
        have hdc : countDigit B d b.val (r :: rs) =
            countDigit B d b.val rs + if b = dig then 1 else 0 := by
          dsimp only [countDigit]
          rw [List.filter_cons]
          by_cases hbd : b = dig
          · subst hbd
            have hbeq : ((r.1 / B ^ d) % B == dig.val) = true := beq_iff_eq.mpr rfl
            simp only [hbeq, ↓reduceIte, List.length_cons]
          · have hne : (r.1 / B ^ d) % B ≠ b.val := fun h ↦ hbd (Fin.ext h.symm)
            have hbeq : ((r.1 / B ^ d) % B == b.val) = false := beq_eq_false_iff_ne.mpr hne
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ite_eq_right hbd, add_zero]
        rw [hdc]
        by_cases hbd : b = dig
        · subst hbd
          rw [ite_eq_left rfl, ite_eq_right hnd.1, ite_eq_left (Or.inl rfl)]
          omega
        · rw [ite_eq_right hbd]
          by_cases hmem : dig ∈ bs
          · rw [ite_eq_left hmem, ite_eq_left (Or.inr hmem)]; omega
          · rw [ite_eq_right hmem, ite_eq_right (by tauto)]; omega
    rw [hstep (List.finRange B) (List.nodup_finRange B), ite_eq_left (List.mem_finRange dig)]

private theorem sum_map_sum_swap {α β : Type*} (f : α → β → ℕ) (xs : List α) (ys : List β) :
    (xs.map fun a ↦ (ys.map fun b ↦ f a b).sum).sum =
      (ys.map fun b ↦ (xs.map fun a ↦ f a b).sum).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    have : (ys.map fun _ ↦ (0 : ℕ)) = List.replicate ys.length 0 := by
      apply List.ext_getElem <;> simp
    rw [this, List.sum_replicate, smul_eq_mul, mul_zero]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons b ys ihy =>
      simp only [List.map_cons, List.sum_cons] at ihy ⊢
      omega

private theorem sum_filter_lt_add_le {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (((List.finRange n).filter fun j ↦ decide (j.val < i.val)).map f).sum + f i ≤
      ((List.finRange n).map f).sum := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup → i ∈ l →
      ((l.filter fun j ↦ decide (j.val < i.val)).map f).sum + f i ≤ (l.map f).sum := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons x xs ih =>
      intro hnd hmem
      rw [List.nodup_cons] at hnd
      rw [List.mem_cons] at hmem
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      rcases hmem with rfl | hmem'
      · have hnot : ¬(i.val < i.val) := Nat.lt_irrefl _
        simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte]
        have hle : ((xs.filter fun j ↦ decide (j.val < i.val)).map f).sum ≤ (xs.map f).sum := by
          clear ih hnd
          induction xs with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            by_cases h : y.val < i.val
            · simp only [decide_eq_true h, ↓reduceIte, List.map_cons, List.sum_cons]; omega
            · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; omega
        omega
      · have hih := ih hnd.2 hmem'
        by_cases h : x.val < i.val
        · simp only [decide_eq_true h, ↓reduceIte, List.map_cons, List.sum_cons]; omega
        · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; omega
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)

private theorem sum_filter_lt_mono {n : ℕ} (f : Fin n → ℕ) {i j : Fin n} (hij : i.val < j.val) :
    (((List.finRange n).filter fun k ↦ decide (k.val < i.val)).map f).sum + f i ≤
      (((List.finRange n).filter fun k ↦ decide (k.val < j.val)).map f).sum := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup → i ∈ l →
      ((l.filter fun k ↦ decide (k.val < i.val)).map f).sum + f i ≤
        ((l.filter fun k ↦ decide (k.val < j.val)).map f).sum := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons x xs ih =>
      intro hnd hmem
      rw [List.nodup_cons] at hnd
      rw [List.mem_cons] at hmem
      simp only [List.filter_cons]
      rcases hmem with rfl | hmem'
      · simp only [decide_eq_false (Nat.lt_irrefl i.val), decide_eq_true hij, Bool.false_eq_true,
          ↓reduceIte, List.map_cons, List.sum_cons]
        have hle : ((xs.filter fun k ↦ decide (k.val < i.val)).map f).sum ≤
            ((xs.filter fun k ↦ decide (k.val < j.val)).map f).sum := by
          clear ih hnd
          induction xs with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.filter_cons]
            by_cases h1 : y.val < i.val
            · simp only [decide_eq_true h1, decide_eq_true (lt_trans h1 hij), ↓reduceIte,
                List.map_cons, List.sum_cons]
              omega
            · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : y.val < j.val
              · simp only [decide_eq_true h2, ↓reduceIte, List.map_cons, List.sum_cons]; omega
              · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]; exact ihy
        omega
      · have hih := ih hnd.2 hmem'
        by_cases h1 : x.val < i.val
        · simp only [decide_eq_true h1, decide_eq_true (lt_trans h1 hij), ↓reduceIte,
            List.map_cons, List.sum_cons]
          omega
        · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : x.val < j.val
          · simp only [decide_eq_true h2, ↓reduceIte, List.map_cons, List.sum_cons]; omega
          · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]; exact hih
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)

/-- Strict monotonicity of `globalRank` with respect to `(digit, machine, localIndex)`. -/
private theorem globalRank_lt {N B d : ℕ} (hB : 0 < B) (recs : Fin N → List (ℕ × List ℕ))
    {p₁ p₂ : Fin N} {i₁ i₂ : ℕ} (hi₁ : i₁ < (recs p₁).length) (hi₂ : i₂ < (recs p₂).length)
    (hord :
      ((recs p₁)[i₁]'hi₁).1 / B ^ d % B < ((recs p₂)[i₂]'hi₂).1 / B ^ d % B ∨
      (((recs p₁)[i₁]'hi₁).1 / B ^ d % B = ((recs p₂)[i₂]'hi₂).1 / B ^ d % B ∧
        (p₁.val < p₂.val ∨ (p₁ = p₂ ∧ i₁ < i₂)))) :
    globalRank B d recs p₁ i₁ hi₁ < globalRank B d recs p₂ i₂ hi₂ := by
  set d₁ : Fin B := ⟨((recs p₁)[i₁]'hi₁).1 / B ^ d % B, Nat.mod_lt _ hB⟩
  set d₂ : Fin B := ⟨((recs p₂)[i₂]'hi₂).1 / B ^ d % B, Nat.mod_lt _ hB⟩
  dsimp only [globalRank]
  rw [foldl_add_eq_sum, foldl_add_eq_sum, foldl_add_eq_sum, foldl_add_eq_sum]
  simp only [zero_add]
  rcases hord with hdig_lt | ⟨hdig_eq, hp_ord⟩
  · have hpref1 :
        (((List.finRange N).filter fun q ↦ decide (q.val < p₁.val)).map fun q ↦
          countDigit B d d₁.val (recs q)).sum + countDigit B d d₁.val (recs p₁) ≤
        ((List.finRange N).map fun q ↦ countDigit B d d₁.val (recs q)).sum :=
      sum_filter_lt_add_le (fun q ↦ countDigit B d d₁.val (recs q)) p₁
    have hloc1 := countDigit_take_lt B d (recs p₁) i₁ hi₁
    have htot := sum_filter_lt_mono
      (fun b : Fin B ↦ ((List.finRange N).map fun q ↦ countDigit B d b.val (recs q)).sum)
      (i := d₁) (j := d₂) hdig_lt
    dsimp only [d₁, d₂] at hpref1 htot
    have h1 : (((List.finRange B).filter fun b ↦
          decide (b.val < ((recs p₁)[i₁]'hi₁).1 / B ^ d % B)).map fun b ↦
          ((List.finRange N).map fun q ↦ countDigit B d b.val (recs q)).sum).sum +
        (((List.finRange N).filter fun q ↦ decide (q.val < p₁.val)).map fun q ↦
          countDigit B d (((recs p₁)[i₁]'hi₁).1 / B ^ d % B) (recs q)).sum +
        countDigit B d (((recs p₁)[i₁]'hi₁).1 / B ^ d % B) ((recs p₁).take i₁) <
        (((List.finRange B).filter fun b ↦
          decide (b.val < ((recs p₂)[i₂]'hi₂).1 / B ^ d % B)).map fun b ↦
          ((List.finRange N).map fun q ↦ countDigit B d b.val (recs q)).sum).sum := by
      omega
    omega
  · rw [hdig_eq]
    rcases hp_ord with hp_lt | ⟨rfl, hi_lt⟩
    · have hloc1 := countDigit_take_lt B d (recs p₁) i₁ hi₁
      rw [hdig_eq] at hloc1
      have hpmono := sum_filter_lt_mono (fun q ↦ countDigit B d d₂.val (recs q)) hp_lt
      dsimp only [d₂] at hpmono
      omega
    · have hloc := countDigit_take_lt_of_lt B d (recs p₁) hi₁ hi₂ hi_lt hdig_eq
      rw [hdig_eq] at hloc
      omega

/-- Upper bound: every `globalRank` is strictly less than the total record count across all `N`
machines. -/
private theorem globalRank_lt_total {N B d : ℕ} (hB : 0 < B) (recs : Fin N → List (ℕ × List ℕ))
    (p : Fin N) (i : ℕ) (hi : i < (recs p).length) :
    globalRank B d recs p i hi < ((List.finRange N).flatMap recs).length := by
  set dig : Fin B := ⟨((recs p)[i]'hi).1 / B ^ d % B, Nat.mod_lt _ hB⟩
  dsimp only [globalRank]
  rw [foldl_add_eq_sum, foldl_add_eq_sum, List.length_flatMap]
  simp only [zero_add]
  have hloc := countDigit_take_lt B d (recs p) i hi
  have hpref :
      (((List.finRange N).filter fun q ↦ decide (q.val < p.val)).map fun q ↦
        countDigit B d dig.val (recs q)).sum + countDigit B d dig.val (recs p) ≤
      ((List.finRange N).map fun q ↦ countDigit B d dig.val (recs q)).sum :=
    sum_filter_lt_add_le (fun q ↦ countDigit B d dig.val (recs q)) p
  have htot := sum_filter_lt_add_le
    (fun b : Fin B ↦ ((List.finRange N).map fun q ↦ countDigit B d b.val (recs q)).sum) dig
  have hsum_all : ((List.finRange B).map fun b ↦
      ((List.finRange N).map fun q ↦ countDigit B d b.val (recs q)).sum).sum =
      ((List.finRange N).map fun q ↦ (recs q).length).sum := by
    rw [sum_map_sum_swap]
    congr 1
    apply List.map_congr_left
    intro q _
    exact sum_countDigit_eq_length B d hB (recs q)
  dsimp only [dig] at hpref htot
  omega

/-- Specification of a single radix-sort pass `mpcRadixPass`: `ValidOn`, carry preservation,
exact `List.Perm`, load balance `≤ R_cap`, and stable sorting by digit `d`. -/
theorem mpcRadixPass_spec {N S H B R_cap W_carry W_pay : ℕ}
    (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H) (hR : 1 ≤ R_cap) (d : ℕ)
    (carry : Fin N → List ℕ) (recs : Fin N → List (ℕ × List ℕ))
    (hcarry : ∀ p, (carry p).length ≤ W_carry)
    (hrecs : ∀ p, (recs p).length ≤ R_cap)
    (hpay : ∀ p, ∀ r ∈ recs p, r.2.length ≤ W_pay)
    (hS1 : W_carry + 2 + R_cap * (W_pay + 2) + (3 + H * B) * (B + 1) ≤ S)
    (hS2 : B * (2 * B + 2) ≤ S)
    (hS3 : R_cap * (W_pay + 3) ≤ S) :
    let input := fun p ↦ carryRecsCodec.encode (carry p, recs p)
    let P := mpcRadixPass (N := N) (S := S) H B R_cap d
    P.ValidOn input ∧
    ∃ outRecs : Fin N → List (ℕ × List ℕ),
      (∀ p, P.finalState input p = carryRecsCodec.encode (carry p, outRecs p)) ∧
      (∀ p, (outRecs p).length ≤ R_cap) ∧
      (∀ p, ∀ r ∈ outRecs p, r.2.length ≤ W_pay) ∧
      ((List.finRange N).flatMap outRecs).Perm ((List.finRange N).flatMap recs) ∧
      (∀ (a b : ℕ × List ℕ) (i j : ℕ)
          (hi : i < ((List.finRange N).flatMap outRecs).length)
          (hj : j < ((List.finRange N).flatMap outRecs).length),
        i < j → ((List.finRange N).flatMap outRecs)[i]'hi = a →
        ((List.finRange N).flatMap outRecs)[j]'hj = b →
        (a.1 / B ^ d) % B ≤ (b.1 / B ^ d) % B) ∧
      ((((List.finRange N).flatMap recs).map fun r ↦ r.1 % B ^ d).Pairwise (· ≤ ·) →
        (((List.finRange N).flatMap outRecs).map fun r ↦ r.1 % B ^ (d + 1)).Pairwise (· ≤ ·)) := by
  intro input P
  have hBpos : 0 < B := by omega
  set W_in := W_carry + 1 + R_cap * (W_pay + 2)
  have hin_le : ∀ p, (input p).length ≤ W_in := fun p ↦
    carryRecsCodec_length_le (carry p) (recs p) W_carry R_cap W_pay (hcarry p) (hrecs p) (hpay p)
  have hS_in : W_in ≤ S := by omega
  -- Stage 1: prepP
  let prepP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let pair := carryRecsCodec.decode raw
      encPair raw ((vecAddMonoid B).codec.encode (digitCounts B d pair.2))
  have hprep_st : prepP.finalState input = fun p ↦
      encPair (input p) ((vecAddMonoid B).codec.encode (digitCounts B d (recs p))) := by
    funext p
    simp [prepP, MPCProtocol.localStep_finalState, input, carryRecsCodec.left_inv]
  have hprep_valid : prepP.ValidOn input := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ (hin_le p).trans hS_in)
    intro p
    have heq := congrFun hprep_st p
    rw [MPCProtocol.localStep_finalState] at heq; dsimp only at heq
    rw [heq, encPair_length]
    have h1 := hin_le p
    have h2 := (vecAddMonoid B).width_le (digitCounts B d (recs p))
    have h3 : B + 1 ≤ (3 + H * B) * (B + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- Stage 2: treeP
  let treeP := mpcTreeAllReduce (N := N) (S := S) (vecAddMonoid B) H B
  have htree := mpcTreeAllReduce_correct_and_valid (N := N) (S := S) (vecAddMonoid B)
    hH hB hN input (fun p ↦ digitCounts B d (recs p)) hin_le (by omega) hS2
  set totVec : Fin B → ℕ := blockFold (vecAddMonoid B) (fun p ↦ digitCounts B d (recs p)) 0 N
  set prefVec : Fin N → Fin B → ℕ := fun p ↦
    blockFold (vecAddMonoid B) (fun q ↦ digitCounts B d (recs q)) 0 p.val
  have htot_eq : ∀ b : Fin B,
      totVec b = ((List.finRange N).map fun q ↦ countDigit B d b.val (recs q)).sum := by
    intro b
    dsimp only [totVec]
    rw [blockFold_vecAddMonoid, foldl_add_eq_sum, zero_add]
    have hfilt : (List.finRange N).filter (fun p ↦ decide (0 ≤ p.val ∧ p.val < N)) =
        List.finRange N := by
      rw [List.filter_eq_self]
      intro p _; exact decide_eq_true ⟨Nat.zero_le _, p.isLt⟩
    rw [hfilt]; rfl
  have hpref_eq : ∀ (p : Fin N) (b : Fin B),
      prefVec p b =
        (((List.finRange N).filter fun q ↦ decide (q.val < p.val)).map fun q ↦
          countDigit B d b.val (recs q)).sum := by
    intro p b
    dsimp only [prefVec]
    rw [blockFold_vecAddMonoid, foldl_add_eq_sum, zero_add]
    have hfilt : (List.finRange N).filter (fun q ↦ decide (0 ≤ q.val ∧ q.val < p.val)) =
        (List.finRange N).filter (fun q ↦ decide (q.val < p.val)) :=
      List.filter_congr fun q _ ↦ by simp
    rw [hfilt]; rfl
  -- Stage 3: routing round analysis
  set midState : Fin N → List ℕ := fun p ↦
    encWordLists [input p, (vecAddMonoid B).codec.encode totVec,
      (vecAddMonoid B).codec.encode (prefVec p)]
  have htree_fin : treeP.finalState (prepP.finalState input) = midState := by
    funext p; rw [hprep_st]; exact htree.2 p
  set flatIn : List (ℕ × List ℕ) := (List.finRange N).flatMap recs
  set M_tot : ℕ := flatIn.length
  have hM_tot_le : M_tot ≤ N * R_cap := by
    dsimp only [M_tot, flatIn]
    rw [List.length_flatMap]
    calc ((List.finRange N).map fun p ↦ (recs p).length).sum
        ≤ (List.finRange N).length * R_cap := list_sum_le_of_forall _ R_cap _ (fun p _ ↦ hrecs p)
      _ = N * R_cap := by simp
  let allIndexed : List (Σ p : Fin N, Fin (recs p).length) :=
    (List.finRange N).flatMap fun p ↦ (List.finRange (recs p).length).map fun i ↦ ⟨p, i⟩
  have hall_len : allIndexed.length = M_tot := by
    dsimp only [allIndexed, M_tot, flatIn]
    rw [List.length_flatMap, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro p _; simp
  have hall_nd : allIndexed.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun p _ ↦ ?_, ?_⟩
    · exact (List.nodup_finRange _).map fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
    · exact (List.nodup_finRange N).pairwise_of_forall_ne fun p₁ _ p₂ _ hne x h1 h2 ↦ by
        rw [List.mem_map] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
        exact hne (congrArg Sigma.fst h).symm
  let rnk : (Σ p : Fin N, Fin (recs p).length) → ℕ :=
    fun x ↦ globalRank B d recs x.1 x.2.val x.2.isLt
  have hrnk_lt : ∀ x, rnk x < M_tot := fun x ↦ globalRank_lt_total hBpos recs x.1 x.2.val x.2.isLt
  have hrnk_inj : Function.Injective rnk := by
    intro x y hxy
    by_contra hne
    set dx := ((recs x.1)[x.2.val]'x.2.isLt).1 / B ^ d % B
    set dy := ((recs y.1)[y.2.val]'y.2.isLt).1 / B ^ d % B
    rcases lt_trichotomy dx dy with hlt | heq | hgt
    · exact (globalRank_lt hBpos recs x.2.isLt y.2.isLt (Or.inl hlt)).ne hxy
    · rcases lt_trichotomy x.1.val y.1.val with hp1 | hpeq | hp2
      · exact (globalRank_lt hBpos recs x.2.isLt y.2.isLt (Or.inr ⟨heq, Or.inl hp1⟩)).ne hxy
      · have hp : x.1 = y.1 := Fin.ext hpeq
        cases x with | mk px ix => cases y with | mk py iy =>
        dsimp only at hp; subst hp
        rcases lt_trichotomy ix.val iy.val with hi1 | hieq | hi2
        · exact (globalRank_lt hBpos recs ix.isLt iy.isLt
            (Or.inr ⟨heq, Or.inr ⟨rfl, hi1⟩⟩)).ne hxy
        · exact hne (by congr 1; exact Fin.ext hieq)
        · exact (globalRank_lt hBpos recs iy.isLt ix.isLt
            (Or.inr ⟨heq.symm, Or.inr ⟨rfl, hi2⟩⟩)).ne hxy.symm
      · exact (globalRank_lt hBpos recs y.2.isLt x.2.isLt
          (Or.inr ⟨heq.symm, Or.inl hp2⟩)).ne hxy.symm
    · exact (globalRank_lt hBpos recs y.2.isLt x.2.isLt (Or.inl hgt)).ne hxy.symm
  let rnkFin : (Σ p : Fin N, Fin (recs p).length) → Fin M_tot := fun x ↦ ⟨rnk x, hrnk_lt x⟩
  have hrnkFin_inj : Function.Injective rnkFin := fun x y h ↦ hrnk_inj (congrArg Fin.val h)
  have hcard_idx : Fintype.card (Σ p : Fin N, Fin (recs p).length) = M_tot := by
    rw [← hall_len, ← List.toFinset_card_of_nodup hall_nd]
    change Finset.univ.card = allIndexed.toFinset.card
    congr 1; ext x
    simp only [List.mem_toFinset, Finset.mem_univ, true_iff, allIndexed, List.mem_flatMap,
      List.mem_finRange, true_and, List.mem_map]
    exact ⟨x.1, x.2, rfl⟩
  have hrnkFin_bij : Function.Bijective rnkFin :=
    (Fintype.bijective_iff_injective_and_card rnkFin).mpr
      ⟨hrnkFin_inj, by rw [hcard_idx, Fintype.card_fin]⟩
  let invRnk : Fin M_tot → (Σ p : Fin N, Fin (recs p).length) :=
    (Equiv.ofBijective rnkFin hrnkFin_bij).symm
  have hinv_rnk : ∀ k : Fin M_tot, rnk (invRnk k) = k.val := fun k ↦
    congrArg Fin.val ((Equiv.ofBijective rnkFin hrnkFin_bij).apply_symm_apply k)
  have hrnk_inv : ∀ x, invRnk ⟨rnk x, hrnk_lt x⟩ = x := fun x ↦
    (Equiv.ofBijective rnkFin hrnkFin_bij).symm_apply_apply x
  have hsend_eq : ∀ p : Fin N,
      let xs := decWordLists (midState p)
      let pair := carryRecsCodec.decode (xs.getD 0 [])
      let totV := (vecAddMonoid B).codec.decode (xs.getD 1 [])
      let prefV := (vecAddMonoid B).codec.decode (xs.getD 2 [])
      pair = (carry p, recs p) ∧ totV = totVec ∧ prefV = prefVec p := by
    intro p
    dsimp only [midState]
    rw [decWordLists_encWordLists]
    simp [input, carryRecsCodec.left_inv, (vecAddMonoid B).codec.left_inv]
  let sendMsgs : Fin N → List (Fin N × (ℕ × (ℕ × List ℕ))) := fun p ↦
    (List.finRange (recs p).length).map fun i ↦
      let r := (recs p)[i.val]'i.isLt
      let rk := globalRank B d recs p i.val i.isLt
      have hdst : rk / R_cap < N := Nat.div_lt_of_lt_mul (by
        have h1 : rk < M_tot := hrnk_lt ⟨p, i⟩
        have h2 : M_tot ≤ R_cap * N := by rw [mul_comm]; exact hM_tot_le
        omega)
      (⟨rk / R_cap, hdst⟩, (rk % R_cap, r))
  have hsend_match : ∀ p : Fin N,
      ((tagLocalRanks B d (recs p) (fun _ ↦ 0)).filterMap fun item ↦
        let r := item.1
        let locIdx := item.2
        let dig := (r.1 / B ^ d) % B
        let totBefore := ((List.finRange B).filter fun b ↦ decide (b.val < dig)).foldl
          (fun acc b ↦ acc + totVec b) 0
        let prefBefore := if h : dig < B then prefVec p ⟨dig, h⟩ else 0
        let rank := totBefore + prefBefore + locIdx
        let dst := if R_cap = 0 then 0 else rank / R_cap
        let slot := if R_cap = 0 then 0 else rank % R_cap
        if hdst : dst < N then some (⟨dst, hdst⟩, (slot, r)) else none) = sendMsgs p := by
    intro p
    have hR0 : R_cap ≠ 0 := by omega
    have hitem_eq : ∀ (i : ℕ) (hi : i < (recs p).length),
        let item := (tagLocalRanks B d (recs p) (fun _ ↦ 0))[i]'(by
          rw [tagLocalRanks_length]; exact hi)
        let r := item.1
        let locIdx := item.2
        let dig := (r.1 / B ^ d) % B
        let totBefore := ((List.finRange B).filter fun b ↦ decide (b.val < dig)).foldl
          (fun acc b ↦ acc + totVec b) 0
        let prefBefore := if h : dig < B then prefVec p ⟨dig, h⟩ else 0
        let rank := totBefore + prefBefore + locIdx
        r = (recs p)[i]'hi ∧ rank = globalRank B d recs p i hi := by
      intro i hi
      have hget := tagLocalRanks_getElem B d (recs p) (fun _ ↦ 0) i hi
      dsimp only at hget
      rw [hget]
      refine ⟨rfl, ?_⟩
      dsimp only [globalRank]
      have hdig_lt : ((recs p)[i]'hi).1 / B ^ d % B < B := Nat.mod_lt _ hBpos
      rw [dite_eq_left hdig_lt, hpref_eq p ⟨_, hdig_lt⟩, zero_add]
      congr 1
      congr 1
      · congr 1; funext acc b; rw [htot_eq b]
      · rw [foldl_add_eq_sum, zero_add]
    have hmap_some : ∀ (f : (ℕ × List ℕ) × ℕ → Option (Fin N × (ℕ × (ℕ × List ℕ))))
        (g : Fin (recs p).length → Fin N × (ℕ × (ℕ × List ℕ)))
        (l : List ((ℕ × List ℕ) × ℕ)) (hlen : l.length = (recs p).length),
        (∀ (i : Fin (recs p).length) (hi : i.val < l.length), f (l[i.val]'hi) = some (g i)) →
        l.filterMap f = (List.finRange (recs p).length).map g := by
      intro f g l hlen hfg
      have hgen : ∀ (k : ℕ) (l' : List ((ℕ × List ℕ) × ℕ))
          (g' : Fin k → Fin N × (ℕ × (ℕ × List ℕ))) (hk : l'.length = k),
          (∀ (i : Fin k) (hi : i.val < l'.length), f (l'[i.val]'hi) = some (g' i)) →
          l'.filterMap f = (List.finRange k).map g' := by
        intro k
        induction k with
        | zero =>
          intro l' _ hk _
          cases l' with
          | nil => rfl
          | cons _ _ => simp at hk
        | succ k ih =>
          intro l' g' hk hfg'
          cases l' with
          | nil => simp at hk
          | cons a as =>
            simp only [List.length_cons, Nat.succ.injEq] at hk
            have h0 := hfg' 0 (Nat.zero_lt_succ as.length)
            simp only [Fin.val_zero, List.getElem_cons_zero] at h0
            rw [List.filterMap_cons, h0, List.finRange_succ, List.map_cons, List.map_map]
            simpa [Function.comp_def] using
              ih as (fun i ↦ g' i.succ) hk (fun i hi ↦ hfg' i.succ (Nat.succ_lt_succ hi))
      exact hgen _ l g hlen hfg
    apply hmap_some _ _ _ (tagLocalRanks_length B d (recs p) _)
    intro i _
    obtain ⟨hr_eq, hrk_eq⟩ := hitem_eq i.val i.isLt
    dsimp only
    rw [ite_eq_right hR0, ite_eq_right hR0, hrk_eq, hr_eq]
    have hdst : globalRank B d recs p i.val i.isLt / R_cap < N := Nat.div_lt_of_lt_mul (by
      have h1 : globalRank B d recs p i.val i.isLt < M_tot := hrnk_lt ⟨p, i⟩
      have h2 : M_tot ≤ R_cap * N := by rw [mul_comm]; exact hM_tot_le
      omega)
    rw [dite_eq_left hdst]
  let outRecs : Fin N → List (ℕ × List ℕ) := fun q ↦
    (List.finRange R_cap).filterMap fun s ↦
      if h : q.val * R_cap + s.val < M_tot then
        let x := invRnk ⟨q.val * R_cap + s.val, h⟩
        some ((recs x.1)[x.2.val]'x.2.isLt)
      else none
  let inQ : Fin N → List (Fin N × (ℕ × (ℕ × List ℕ))) := fun q ↦
    (List.finRange N).flatMap fun p ↦
      (sendMsgs p).filterMap fun msg ↦ if msg.1 = q then some (p, msg.2) else none
  let targetSlots : Fin N → List (ℕ × (ℕ × List ℕ)) := fun q ↦
    (List.finRange R_cap).filterMap fun s ↦
      if h : q.val * R_cap + s.val < M_tot then
        let x := invRnk ⟨q.val * R_cap + s.val, h⟩
        some (s.val, (recs x.1)[x.2.val]'x.2.isLt)
      else none
  have hinQ_perm : ∀ q : Fin N, ((inQ q).map Prod.snd).Perm (targetSlots q) := by
    intro q
    have hnd_in : ((inQ q).map Prod.snd).Nodup := by
      have hnd_src : (inQ q).Nodup := by
        refine List.nodup_flatMap.mpr ⟨fun p _ ↦ ?_, ?_⟩
        · dsimp only [sendMsgs]
          have hmap_nd : ((List.finRange (recs p).length).map fun i : Fin (recs p).length ↦
              let r := (recs p)[i.val]'i.isLt
              let rk := globalRank B d recs p i.val i.isLt
              have hdst : rk / R_cap < N := Nat.div_lt_of_lt_mul (by
                have h1 : rk < M_tot := hrnk_lt ⟨p, i⟩
                have h2 : M_tot ≤ R_cap * N := by rw [mul_comm]; exact hM_tot_le
                omega)
              ((⟨rk / R_cap, hdst⟩ : Fin N), (rk % R_cap, r))).Nodup := by
            refine (List.nodup_finRange _).map fun i₁ i₂ heq ↦ ?_
            have hdiv : globalRank B d recs p i₁.val i₁.isLt / R_cap =
                globalRank B d recs p i₂.val i₂.isLt / R_cap :=
              congrArg (fun x ↦ x.1.val) heq
            have hmod : globalRank B d recs p i₁.val i₁.isLt % R_cap =
                globalRank B d recs p i₂.val i₂.isLt % R_cap :=
              congrArg (fun x ↦ x.2.1) heq
            have hrk : rnk ⟨p, i₁⟩ = rnk ⟨p, i₂⟩ := by
              dsimp only [rnk]
              rw [← Nat.div_add_mod (globalRank B d recs p i₁.val i₁.isLt) R_cap,
                ← Nat.div_add_mod (globalRank B d recs p i₂.val i₂.isLt) R_cap, hdiv, hmod]
            exact eq_of_heq (Sigma.mk.inj_iff.mp (hrnk_inj hrk)).2
          refine List.Nodup.filterMap (fun a b c ha hb ↦ ?_) hmap_nd
          by_cases haq : a.1 = q
          · by_cases hbq : b.1 = q
            · rw [ite_eq_left haq] at ha; rw [ite_eq_left hbq] at hb
              have h1 := Option.some.inj ha
              have h2 := Option.some.inj hb
              exact Prod.ext (haq.trans hbq.symm)
                ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm)
            · rw [ite_eq_right hbq] at hb; simp at hb
          · rw [ite_eq_right haq] at ha; simp at ha
        · exact (List.nodup_finRange N).pairwise_of_forall_ne fun p₁ _ p₂ _ hne m h1 h2 ↦ by
            rw [List.mem_filterMap] at h1 h2
            obtain ⟨a₁, _, hm1⟩ := h1; obtain ⟨a₂, _, hm2⟩ := h2
            by_cases hq1 : a₁.1 = q
            · by_cases hq2 : a₂.1 = q
              · rw [ite_eq_left hq1] at hm1; rw [ite_eq_left hq2] at hm2
                have hp1 : p₁ = m.1 := congrArg Prod.fst (Option.some.inj hm1)
                have hp2 : p₂ = m.1 := congrArg Prod.fst (Option.some.inj hm2)
                exact hne (hp1.trans hp2.symm)
              · rw [ite_eq_right hq2] at hm2; simp at hm2
            · rw [ite_eq_right hq1] at hm1; simp at hm1
      have hinj_snd : ∀ m₁ ∈ inQ q, ∀ m₂ ∈ inQ q, m₁.2 = m₂.2 → m₁ = m₂ := by
        intro m₁ hm₁ m₂ hm₂ hsnd
        simp only [inQ, sendMsgs, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_filterMap, List.mem_map] at hm₁ hm₂
        obtain ⟨p₁, _, ⟨i₁, _, rfl⟩, hm₁'⟩ := hm₁
        obtain ⟨p₂, _, ⟨i₂, _, rfl⟩, hm₂'⟩ := hm₂
        split_ifs at hm₁' hm₂' with hq1 hq2
        · simp only [Option.some.injEq] at hm₁' hm₂'
          subst hm₁' hm₂'
          have hdiv1 : rnk ⟨p₁, i₁⟩ / R_cap = q.val := congrArg Fin.val hq1
          have hdiv2 : rnk ⟨p₂, i₂⟩ / R_cap = q.val := congrArg Fin.val hq2
          have hmod : rnk ⟨p₁, i₁⟩ % R_cap = rnk ⟨p₂, i₂⟩ % R_cap := congrArg Prod.fst hsnd
          have hrk : rnk ⟨p₁, i₁⟩ = rnk ⟨p₂, i₂⟩ := by
            rw [← Nat.div_add_mod (rnk ⟨p₁, i₁⟩) R_cap, ← Nat.div_add_mod (rnk ⟨p₂, i₂⟩) R_cap,
              hdiv1, hdiv2, hmod]
          have hsig := hrnk_inj hrk
          have hp : p₁ = p₂ := congrArg Sigma.fst hsig
          subst hp; exact Prod.ext rfl hsnd
      exact hnd_src.map_on hinj_snd
    have hnd_tgt : (targetSlots q).Nodup := by
      refine List.Nodup.filterMap (fun s₁ s₂ c h1 h2 ↦ ?_) (List.nodup_finRange R_cap)
      by_cases hl1 : q.val * R_cap + s₁.val < M_tot
      · by_cases hl2 : q.val * R_cap + s₂.val < M_tot
        · rw [dite_eq_left hl1] at h1; rw [dite_eq_left hl2] at h2
          exact Fin.ext ((congrArg Prod.fst (Option.some.inj h1)).trans
            (congrArg Prod.fst (Option.some.inj h2)).symm)
        · rw [dite_eq_right hl2] at h2; simp at h2
      · rw [dite_eq_right hl1] at h1; simp at h1
    refine (List.perm_ext_iff_of_nodup hnd_in hnd_tgt).mpr fun a ↦ ?_
    simp only [List.mem_map, inQ, sendMsgs, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_filterMap, targetSlots]
    constructor
    · rintro ⟨m, ⟨p, _, ⟨i, _, rfl⟩, hm⟩, rfl⟩
      split_ifs at hm with hq
      simp only [Option.some.injEq] at hm
      subst hm
      have hdiv : rnk ⟨p, i⟩ / R_cap = q.val := congrArg Fin.val hq
      have hrem : rnk ⟨p, i⟩ % R_cap < R_cap := Nat.mod_lt _ (by omega)
      refine ⟨⟨rnk ⟨p, i⟩ % R_cap, hrem⟩, ?_⟩
      have hsum : q.val * R_cap + rnk ⟨p, i⟩ % R_cap = rnk ⟨p, i⟩ := by
        rw [← hdiv, mul_comm]; exact Nat.div_add_mod _ _
      have hlt : q.val * R_cap + rnk ⟨p, i⟩ % R_cap < M_tot := by
        rw [hsum]; exact hrnk_lt ⟨p, i⟩
      rw [dite_eq_left hlt]
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨rfl, ?_⟩
      have hfin : (⟨q.val * R_cap + rnk ⟨p, i⟩ % R_cap, hlt⟩ : Fin M_tot) =
          ⟨rnk ⟨p, i⟩, hrnk_lt ⟨p, i⟩⟩ := Fin.ext hsum
      rw [hfin, hrnk_inv]
    · rintro ⟨s, hs⟩
      by_cases hlt : q.val * R_cap + s.val < M_tot
      · rw [dite_eq_left hlt] at hs
        simp only [Option.some.injEq] at hs
        subst hs
        set x := invRnk ⟨q.val * R_cap + s.val, hlt⟩
        have hx_rnk : rnk x = q.val * R_cap + s.val := hinv_rnk _
        have hdiv : rnk x / R_cap = q.val := by
          rw [hx_rnk, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt s.isLt, add_zero]
        have hmod : rnk x % R_cap = s.val := by
          rw [hx_rnk, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
        refine ⟨(x.1, (s.val, (recs x.1)[x.2.val]'x.2.isLt)), ?_, rfl⟩
        refine ⟨x.1, _, ⟨x.2, rfl⟩, ?_⟩
        have hq_lt : rnk x / R_cap < N := by rw [hdiv]; exact q.isLt
        have hq : (⟨rnk x / R_cap, hq_lt⟩ : Fin N) = q := Fin.ext hdiv
        rw [ite_eq_left hq]
        dsimp only [rnk] at hmod
        rw [hmod]
      · rw [dite_eq_right hlt] at hs; simp at hs
  have htarget_sorted : ∀ q : Fin N, ((targetSlots q).map Prod.fst).Pairwise (· < ·) := by
    intro q
    dsimp only [targetSlots]
    have hgen : ∀ (l : List (Fin R_cap)), (l.map Fin.val).Pairwise (· < ·) →
        ((l.filterMap fun s ↦
          if h : q.val * R_cap + s.val < M_tot then
            let x := invRnk ⟨q.val * R_cap + s.val, h⟩
            some (s.val, (recs x.1)[x.2.val]'x.2.isLt)
          else none).map Prod.fst).Pairwise (· < ·) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons s ss ih =>
        intro hp
        simp only [List.map_cons, List.pairwise_cons] at hp
        simp only [List.filterMap_cons]
        split_ifs with hlt
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun a ha ↦ ?_, ih hp.2⟩
          simp only [List.mem_map, List.mem_filterMap] at ha
          obtain ⟨_, ⟨s', hs', heq⟩, rfl⟩ := ha
          split_ifs at heq
          simp only [Option.some.injEq] at heq; subst heq
          exact hp.1 s'.val (List.mem_map_of_mem hs')
        · exact ih hp.2
    refine hgen (List.finRange R_cap) ?_
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_map, List.getElem_finRange]
    exact hij
  have hsorted_eq : ∀ q : Fin N,
      ((inQ q).map Prod.snd).mergeSort (fun a b ↦ decide (a.1 ≤ b.1)) = targetSlots q := by
    intro q
    set L₁ := ((inQ q).map Prod.snd).mergeSort (fun a b ↦ decide (a.1 ≤ b.1))
    set L₂ := targetSlots q
    have hperm : L₁.Perm L₂ := (List.mergeSort_perm _ _).trans (hinQ_perm q)
    have hpair1 : L₁.Pairwise (fun a b ↦ a.1 ≤ b.1) := by
      have h := List.pairwise_mergeSort (le := fun a b : ℕ × (ℕ × List ℕ) ↦ decide (a.1 ≤ b.1))
        (by intro a b c h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
        (by intro a b; by_cases h : a.1 ≤ b.1 <;> simp [h]; omega)
        ((inQ q).map Prod.snd)
      exact h.imp fun h' ↦ of_decide_eq_true h'
    have hpair2 : L₂.Pairwise (fun a b ↦ a.1 < b.1) := by
      rw [← List.pairwise_map]; exact htarget_sorted q
    have hnd2 : (L₂.map Prod.fst).Nodup := (htarget_sorted q).imp fun h ↦ ne_of_lt h
    have hnd1 : (L₁.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mpr hnd2
    have hpair1_lt : L₁.Pairwise (fun a b ↦ a.1 < b.1) := by
      have h1 : (L₁.map Prod.fst).Pairwise (· ≤ ·) := List.pairwise_map.mpr hpair1
      rw [← List.pairwise_map]
      exact (List.Pairwise.and h1 hnd1).imp fun h ↦ lt_of_le_of_ne h.1 h.2
    have huniq_eq : ∀ (xs ys : List (ℕ × (ℕ × List ℕ))),
        xs.Perm ys → xs.Pairwise (fun a b ↦ a.1 < b.1) → ys.Pairwise (fun a b ↦ a.1 < b.1) →
        xs = ys := by
      intro xs
      induction xs with
      | nil => intro ys hp _ _; exact hp.nil_eq
      | cons a xs ih =>
        intro ys hp hpx hpy
        cases ys with
        | nil => exact (hp.symm.nil_eq).symm
        | cons b ys =>
          rw [List.pairwise_cons] at hpx hpy
          have ha_in : a ∈ b :: ys := hp.subset (List.mem_cons_self ..)
          have hb_in : b ∈ a :: xs := hp.symm.subset (List.mem_cons_self ..)
          have hab : a = b := by
            rcases List.mem_cons.mp ha_in with rfl | ha'
            · rfl
            · rcases List.mem_cons.mp hb_in with rfl | hb'
              · rfl
              · exfalso
                have h1 := hpy.1 a ha'
                have h2 := hpx.1 b hb'
                omega
          subst hab
          congr 1
          exact ih ys hp.cons_inv hpx.2 hpy.2
    exact huniq_eq L₁ L₂ hperm hpair1_lt hpair2
  have hout_map : ∀ q : Fin N, (targetSlots q).map Prod.snd = outRecs q := by
    intro q
    dsimp only [targetSlots, outRecs]
    induction List.finRange R_cap with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.filterMap_cons]
      split_ifs
      · simp only [List.map_cons, ih]
      · exact ih
  let routeP := mpcRadixRouteRound (N := N) (S := S) B R_cap d
  have hroute_fin : ∀ q : Fin N,
      routeP.finalState midState q = carryRecsCodec.encode (carry q, outRecs q) := by
    intro q
    change (mpcRadixRouteRound (N := N) (S := S) B R_cap d).finalState
      (fun p ↦ rawIdCodec.encode (midState p)) q = _
    rw [mpcRadixRouteRound, typedRound_finalState]
    have hq_eq := hsend_eq q
    have hfn : (List.finRange N).flatMap (fun p ↦
        (let xs := decWordLists (midState p)
          let pair := carryRecsCodec.decode (xs.getD 0 [])
          let totV := (vecAddMonoid B).codec.decode (xs.getD 1 [])
          let prefV := (vecAddMonoid B).codec.decode (xs.getD 2 [])
          (tagLocalRanks B d pair.2 (fun _ ↦ 0)).filterMap fun item ↦
            let r := item.1
            let locIdx := item.2
            let dig := (r.1 / B ^ d) % B
            let totBefore := ((List.finRange B).filter fun b ↦ decide (b.val < dig)).foldl
              (fun acc b ↦ acc + totV b) 0
            let prefBefore := if h : dig < B then prefV ⟨dig, h⟩ else 0
            let rank := totBefore + prefBefore + locIdx
            let dst := if R_cap = 0 then 0 else rank / R_cap
            let slot := if R_cap = 0 then 0 else rank % R_cap
            if hdst : dst < N then some (⟨dst, hdst⟩, (slot, r)) else none).filterMap
          fun msg ↦ if msg.1 = q then some (p, msg.2) else none) = inQ q := by
      dsimp only [inQ]
      congr 1; funext p
      obtain ⟨hp1, hp2, hp3⟩ := hsend_eq p
      rw [hp1, hp2, hp3, hsend_match p]
    simp only [rawIdCodec, id_eq]
    rw [hq_eq.1, hfn, hsorted_eq q, hout_map q]
  have hout_len : ∀ q, (outRecs q).length ≤ R_cap := fun q ↦
    (List.length_filterMap_le _ _).trans (by simp)
  have hout_pay : ∀ q, ∀ r ∈ outRecs q, r.2.length ≤ W_pay := by
    intro q r hr
    simp only [outRecs, List.mem_filterMap, List.mem_finRange, true_and] at hr
    obtain ⟨s, hs⟩ := hr
    split_ifs at hs
    simp only [Option.some.injEq] at hs; subst hs
    exact hpay _ _ (List.getElem_mem _)
  have hroute_valid : routeP.ValidOn midState := by
    change (mpcRadixRouteRound (N := N) (S := S) B R_cap d).ValidOn
      (fun p ↦ rawIdCodec.encode (midState p))
    rw [mpcRadixRouteRound]
    apply typedRound_validOn
    · intro p
      change (midState p).length ≤ S
      dsimp only [midState]
      rw [encWordLists_length]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h1 := hin_le p
      have h2 := (vecAddMonoid B).width_le totVec
      have h3 := (vecAddMonoid B).width_le (prefVec p)
      have h4 : 2 * (B + 1) ≤ (3 + H * B) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    · intro p
      obtain ⟨hp1, hp2, hp3⟩ := hsend_eq p
      dsimp only
      rw [hp1, hp2, hp3, hsend_match p]
      refine (list_sum_le_of_forall _ (W_pay + 3) _ fun m hm ↦ ?_).trans ?_
      · simp only [sendMsgs, List.mem_map, List.mem_finRange, true_and] at hm
        obtain ⟨i, rfl⟩ := hm
        dsimp only [radixMsgCodec]
        simp only [List.length_cons]
        have := hpay p _ (List.getElem_mem i.isLt); omega
      · have hlen : (sendMsgs p).length = (recs p).length := by simp [sendMsgs]
        rw [hlen]
        exact (Nat.mul_le_mul_right _ (hrecs p)).trans hS3
    · intro q
      have hfn : (List.finRange N).flatMap (fun p ↦
          (let xs := decWordLists (midState p)
            let pair := carryRecsCodec.decode (xs.getD 0 [])
            let totV := (vecAddMonoid B).codec.decode (xs.getD 1 [])
            let prefV := (vecAddMonoid B).codec.decode (xs.getD 2 [])
            (tagLocalRanks B d pair.2 (fun _ ↦ 0)).filterMap fun item ↦
              let r := item.1
              let locIdx := item.2
              let dig := (r.1 / B ^ d) % B
              let totBefore := ((List.finRange B).filter fun b ↦ decide (b.val < dig)).foldl
                (fun acc b ↦ acc + totV b) 0
              let prefBefore := if h : dig < B then prefV ⟨dig, h⟩ else 0
              let rank := totBefore + prefBefore + locIdx
              let dst := if R_cap = 0 then 0 else rank / R_cap
              let slot := if R_cap = 0 then 0 else rank % R_cap
              if hdst : dst < N then some (⟨dst, hdst⟩, (slot, r)) else none).filterMap
            fun msg ↦ if msg.1 = q then some (p, msg.2) else none) = inQ q := by
        dsimp only [inQ]
        congr 1; funext p
        obtain ⟨hp1, hp2, hp3⟩ := hsend_eq p
        rw [hp1, hp2, hp3, hsend_match p]
      rw [hfn]
      have hlen : (inQ q).length ≤ R_cap := by
        have h1 : (inQ q).length = ((inQ q).map Prod.snd).length := (List.length_map ..).symm
        rw [h1, (hinQ_perm q).length_eq]
        exact (List.length_filterMap_le _ _).trans (by simp)
      refine (list_sum_le_of_forall _ (W_pay + 3) _ fun m hm ↦ ?_).trans
        ((Nat.mul_le_mul_right _ hlen).trans hS3)
      have hm2 : m.2 ∈ targetSlots q := (hinQ_perm q).subset (List.mem_map_of_mem hm)
      simp only [targetSlots, List.mem_filterMap, List.mem_finRange, true_and] at hm2
      obtain ⟨s, hs⟩ := hm2
      split_ifs at hs with hlt
      simp only [Option.some.injEq] at hs
      dsimp only [radixMsgCodec]
      rw [← hs]
      simp only [List.length_cons]
      have := hpay (invRnk ⟨q.val * R_cap + s.val, hlt⟩).1 _
        (List.getElem_mem (invRnk ⟨q.val * R_cap + s.val, hlt⟩).2.isLt)
      omega
    · intro q
      have heq := hroute_fin q
      change (mpcRadixRouteRound (N := N) (S := S) B R_cap d).finalState
        (fun p ↦ rawIdCodec.encode (midState p)) q = _ at heq
      rw [mpcRadixRouteRound, typedRound_finalState] at heq
      dsimp only [rawIdCodec] at heq ⊢
      rw [heq]
      exact (carryRecsCodec_length_le (carry q) (outRecs q) W_carry R_cap W_pay (hcarry q)
        (hout_len q) (hout_pay q)).trans hS_in
  set flatOut : List (ℕ × List ℕ) := (List.finRange N).flatMap outRecs
  have hflatOut_eq : flatOut =
      (List.finRange M_tot).map fun k ↦ let x := invRnk k; (recs x.1)[x.2.val]'x.2.isLt := by
    have hsplit : ∀ (q : Fin N),
        outRecs q = ((List.finRange R_cap).filterMap fun s ↦
          if h : q.val * R_cap + s.val < M_tot then
            some (⟨q.val * R_cap + s.val, h⟩ : Fin M_tot)
          else none).map fun k ↦ let x := invRnk k; (recs x.1)[x.2.val]'x.2.isLt := by
      intro q
      dsimp only [outRecs]
      induction List.finRange R_cap with
      | nil => rfl
      | cons s ss ih =>
        simp only [List.filterMap_cons]
        split_ifs
        · simp only [List.map_cons, ih]
        · exact ih
    dsimp only [flatOut]
    have hmap : ((List.finRange N).flatMap outRecs) =
        ((List.finRange N).flatMap fun q ↦
          (List.finRange R_cap).filterMap fun s ↦
            if h : q.val * R_cap + s.val < M_tot then
              some (⟨q.val * R_cap + s.val, h⟩ : Fin M_tot)
            else none).map fun k ↦ let x := invRnk k; (recs x.1)[x.2.val]'x.2.isLt := by
      rw [List.map_flatMap]
      congr 1; funext q; exact hsplit q
    rw [hmap]
    congr 1
    set idxList : List (Fin M_tot) := (List.finRange N).flatMap fun q ↦
      (List.finRange R_cap).filterMap fun s ↦
        if h : q.val * R_cap + s.val < M_tot then some (⟨q.val * R_cap + s.val, h⟩ : Fin M_tot)
        else none
    have hstrict : (idxList.map Fin.val).Pairwise (· < ·) := by
      dsimp only [idxList]
      rw [List.map_flatMap, List.pairwise_flatMap]
      refine ⟨fun q _ ↦ ?_, ?_⟩
      · have hgen : ∀ (l : List (Fin R_cap)), (l.map Fin.val).Pairwise (· < ·) →
            ((l.filterMap fun s ↦
              if h : q.val * R_cap + s.val < M_tot then
                some (⟨q.val * R_cap + s.val, h⟩ : Fin M_tot)
              else none).map Fin.val).Pairwise (· < ·) := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons s ss ih =>
            intro hp
            simp only [List.map_cons, List.pairwise_cons] at hp
            simp only [List.filterMap_cons]
            split_ifs with hlt
            · simp only [List.map_cons, List.pairwise_cons]
              refine ⟨fun a ha ↦ ?_, ih hp.2⟩
              simp only [List.mem_map, List.mem_filterMap] at ha
              obtain ⟨_, ⟨s', hs', heq⟩, rfl⟩ := ha
              split_ifs at heq
              simp only [Option.some.injEq] at heq; subst heq
              have := hp.1 s'.val (List.mem_map_of_mem hs')
              dsimp only; omega
            · exact ih hp.2
        refine hgen (List.finRange R_cap) ?_
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij; simp only [List.getElem_map, List.getElem_finRange]; exact hij
      · have hfin_pw : (List.finRange N).Pairwise (fun q₁ q₂ ↦ q₁.val < q₂.val) := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij; simp only [List.getElem_finRange]; exact hij
        refine hfin_pw.imp fun {q₁ q₂} hlt a ha b hb ↦ ?_
        simp only [List.mem_map, List.mem_filterMap, List.mem_finRange, true_and] at ha hb
        obtain ⟨_, ⟨s₁, h1⟩, rfl⟩ := ha
        obtain ⟨_, ⟨s₂, h2⟩, rfl⟩ := hb
        split_ifs at h1 h2
        simp only [Option.some.injEq] at h1 h2; subst h1 h2
        have hmul : (q₁.val + 1) * R_cap ≤ q₂.val * R_cap := Nat.mul_le_mul_right R_cap hlt
        have hstep : q₁.val * R_cap + R_cap = (q₁.val + 1) * R_cap := by ring
        dsimp only; omega
    have hmem_all : ∀ k : Fin M_tot, k ∈ idxList := by
      intro k
      simp only [idxList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
      have hq_lt : k.val / R_cap < N := Nat.div_lt_of_lt_mul (by
        have h2 : M_tot ≤ R_cap * N := by rw [mul_comm]; exact hM_tot_le
        omega)
      refine ⟨⟨k.val / R_cap, hq_lt⟩, ⟨k.val % R_cap, Nat.mod_lt _ (by omega)⟩, ?_⟩
      have hsum : k.val / R_cap * R_cap + k.val % R_cap = k.val := by
        rw [mul_comm]; exact Nat.div_add_mod _ _
      have hlt : k.val / R_cap * R_cap + k.val % R_cap < M_tot := by rw [hsum]; exact k.isLt
      rw [dite_eq_left hlt]
      exact congrArg some (Fin.ext hsum)
    have hnd_idx : idxList.Nodup :=
      (hstrict.imp fun h ↦ ne_of_lt h).of_map Fin.val (fun _ _ h heq ↦ h (congrArg Fin.val heq))
    have hperm_idx : idxList.Perm (List.finRange M_tot) :=
      (List.perm_ext_iff_of_nodup hnd_idx (List.nodup_finRange M_tot)).mpr
        fun k ↦ ⟨fun _ ↦ List.mem_finRange k, fun _ ↦ hmem_all k⟩
    have hstrict_fin : ((List.finRange M_tot).map Fin.val).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij; simp only [List.getElem_map, List.getElem_finRange]; exact hij
    have heq_of_strict : ∀ (xs ys : List (Fin M_tot)),
        xs.Perm ys → (xs.map Fin.val).Pairwise (· < ·) → (ys.map Fin.val).Pairwise (· < ·) →
        xs = ys := by
      intro xs
      induction xs with
      | nil => intro ys hp _ _; exact hp.nil_eq
      | cons a xs ih =>
        intro ys hp hpx hpy
        cases ys with
        | nil => exact (hp.symm.nil_eq).symm
        | cons b ys =>
          simp only [List.map_cons, List.pairwise_cons] at hpx hpy
          have ha_in : a ∈ b :: ys := hp.subset (List.mem_cons_self ..)
          have hb_in : b ∈ a :: xs := hp.symm.subset (List.mem_cons_self ..)
          have hab : a = b := by
            rcases List.mem_cons.mp ha_in with rfl | ha'
            · rfl
            · rcases List.mem_cons.mp hb_in with rfl | hb'
              · rfl
              · exfalso
                have h1 := hpy.1 a.val (List.mem_map_of_mem ha')
                have h2 := hpx.1 b.val (List.mem_map_of_mem hb')
                omega
          subst hab
          congr 1; exact ih ys hp.cons_inv hpx.2 hpy.2
    exact heq_of_strict idxList (List.finRange M_tot) hperm_idx hstrict hstrict_fin
  have hperm_out : flatOut.Perm flatIn := by
    have hflatIn_eq : flatIn = allIndexed.map fun x ↦ (recs x.1)[x.2.val]'x.2.isLt := by
      dsimp only [flatIn, allIndexed]
      rw [List.map_flatMap]
      congr 1; funext p
      rw [List.map_map]
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    rw [hflatOut_eq, hflatIn_eq]
    have hperm_bij : ((List.finRange M_tot).map invRnk).Perm allIndexed := by
      have hnd1 : ((List.finRange M_tot).map invRnk).Nodup :=
        (List.nodup_finRange M_tot).map (Equiv.ofBijective rnkFin hrnkFin_bij).symm.injective
      refine (List.perm_ext_iff_of_nodup hnd1 hall_nd).mpr fun x ↦ ?_
      simp only [List.mem_map, List.mem_finRange, true_and, allIndexed, List.mem_flatMap]
      exact ⟨fun _ ↦ ⟨x.1, x.2, rfl⟩, fun _ ↦ ⟨⟨rnk x, hrnk_lt x⟩, hrnk_inv x⟩⟩
    simpa [List.map_map, Function.comp_def] using hperm_bij.map fun x ↦ (recs x.1)[x.2.val]'x.2.isLt
  have hdig_mono : ∀ (i j : ℕ) (hi : i < M_tot) (hj : j < M_tot), i < j →
      let x := invRnk ⟨i, hi⟩
      let y := invRnk ⟨j, hj⟩
      ((recs x.1)[x.2.val]'x.2.isLt).1 / B ^ d % B ≤
        ((recs y.1)[y.2.val]'y.2.isLt).1 / B ^ d % B ∧
      (((recs x.1)[x.2.val]'x.2.isLt).1 / B ^ d % B =
        ((recs y.1)[y.2.val]'y.2.isLt).1 / B ^ d % B →
        x.1.val < y.1.val ∨ (x.1 = y.1 ∧ x.2.val < y.2.val)) := by
    intro i j hi hj hij
    set x := invRnk ⟨i, hi⟩
    set y := invRnk ⟨j, hj⟩
    have hx : rnk x = i := hinv_rnk ⟨i, hi⟩
    have hy : rnk y = j := hinv_rnk ⟨j, hj⟩
    constructor
    · by_contra hgt
      have h1 := globalRank_lt hBpos recs y.2.isLt x.2.isLt (Or.inl (Nat.lt_of_not_le hgt))
      change rnk y < rnk x at h1
      omega
    · intro heq
      by_contra hnot
      have hle : y.1.val < x.1.val ∨ (y.1 = x.1 ∧ y.2.val ≤ x.2.val) := by
        rcases lt_trichotomy y.1.val x.1.val with h1 | h2 | h3
        · exact Or.inl h1
        · have hp : y.1 = x.1 := Fin.ext h2
          right; refine ⟨hp, ?_⟩
          by_contra hlt; exact hnot (Or.inr ⟨hp.symm, Nat.lt_of_not_le hlt⟩)
        · exact False.elim (hnot (Or.inl h3))
      rcases hle with h1 | ⟨hp, h2⟩
      · have hlt := globalRank_lt hBpos recs y.2.isLt x.2.isLt (Or.inr ⟨heq.symm, Or.inl h1⟩)
        change rnk y < rnk x at hlt; omega
      · rcases Nat.eq_or_lt_of_le h2 with h2eq | h2lt
        · have hsig_eq : ∀ (a b : Σ p : Fin N, Fin (recs p).length),
              a.1 = b.1 → a.2.val = b.2.val → a = b := fun ⟨p₁, i₁⟩ ⟨p₂, i₂⟩ h1 h2 ↦ by
            cases h1; congr 1; exact Fin.ext h2
          have hxy : y = x := hsig_eq y x hp h2eq
          rw [hxy] at hy; omega
        · have hlt := globalRank_lt hBpos recs y.2.isLt x.2.isLt
            (Or.inr ⟨heq.symm, Or.inr ⟨hp, h2lt⟩⟩)
          change rnk y < rnk x at hlt; omega
  have hflatOut_get : ∀ (k : ℕ) (hk : k < flatOut.length) (hk' : k < M_tot),
      flatOut[k]'hk =
        (recs (invRnk ⟨k, hk'⟩).1)[(invRnk ⟨k, hk'⟩).2.val]'(invRnk ⟨k, hk'⟩).2.isLt := by
    intro k hk hk'
    revert hk
    rw [hflatOut_eq]
    intro hk
    rw [List.getElem_map]
    have hfin : (List.finRange M_tot)[k]'(by simp [hk']) = ⟨k, hk'⟩ := Fin.ext (by simp)
    exact congrArg (fun k' : Fin M_tot ↦ (recs (invRnk k').1)[(invRnk k').2.val]'(invRnk k').2.isLt)
      hfin
  have hP_eq : P = ((prepP.seq treeP).seq routeP).castRounds (by omega) := rfl
  refine ⟨?_, outRecs, ?_, hout_len, hout_pay, hperm_out, ?_, ?_⟩
  · rw [hP_eq]
    apply MPCProtocol.castRounds_validOn
    apply MPCProtocol.seq_validOn
    · apply MPCProtocol.seq_validOn hprep_valid
      rw [hprep_st]; exact htree.1
    · rw [MPCProtocol.seq_finalState, htree_fin]
      exact hroute_valid
  · intro q
    rw [hP_eq, MPCProtocol.castRounds_finalState, MPCProtocol.seq_finalState,
      MPCProtocol.seq_finalState, htree_fin]
    exact hroute_fin q
  · intro a b i j hi hj hij ha hb
    have hlen_out : flatOut.length = M_tot := by rw [hflatOut_eq]; simp
    have hi' : i < M_tot := hlen_out ▸ hi
    have hj' : j < M_tot := hlen_out ▸ hj
    have ha' : a =
        (recs (invRnk ⟨i, hi'⟩).1)[(invRnk ⟨i, hi'⟩).2.val]'(invRnk ⟨i, hi'⟩).2.isLt := by
      rw [← ha]; exact hflatOut_get i hi hi'
    have hb' : b =
        (recs (invRnk ⟨j, hj'⟩).1)[(invRnk ⟨j, hj'⟩).2.val]'(invRnk ⟨j, hj'⟩).2.isLt := by
      rw [← hb]; exact hflatOut_get j hj hj'
    rw [ha', hb']
    exact (hdig_mono i j hi' hj' hij).1
  · intro hprev
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hlen_out : flatOut.length = M_tot := by rw [hflatOut_eq]; simp
    have hi' : i < M_tot := by rw [← hlen_out]; simpa [flatOut] using hi
    have hj' : j < M_tot := by rw [← hlen_out]; simpa [flatOut] using hj
    simp only [List.getElem_map]
    rw [hflatOut_get i _ hi', hflatOut_get j _ hj']
    set x := invRnk ⟨i, hi'⟩
    set y := invRnk ⟨j, hj'⟩
    set kx := ((recs x.1)[x.2.val]'x.2.isLt).1
    set ky := ((recs y.1)[y.2.val]'y.2.isLt).1
    have hmod_decomp : ∀ k : ℕ, k % B ^ (d + 1) = (k / B ^ d % B) * B ^ d + k % B ^ d := by
      intro k
      have h1 : k % (B ^ d * B) = k % B ^ d + B ^ d * (k / B ^ d % B) := Nat.mod_mul
      rw [pow_succ, h1]; ring
    rw [hmod_decomp kx, hmod_decomp ky]
    obtain ⟨hd_le, hstab⟩ := hdig_mono i j hi' hj' hij
    rcases Nat.eq_or_lt_of_le hd_le with hd_eq | hd_lt
    · rw [hd_eq]
      have hord := hstab hd_eq
      have hpos : ∀ (z : Σ p : Fin N, Fin (recs p).length),
          let idx := (((List.finRange N).filter fun q ↦ decide (q.val < z.1.val)).map
            fun q ↦ (recs q).length).sum + z.2.val
          ∃ (hidx : idx < flatIn.length), flatIn[idx]'hidx = (recs z.1)[z.2.val]'z.2.isLt := by
        intro z
        have hgen : ∀ (n : ℕ) (f : Fin n → List (ℕ × List ℕ)) (p : Fin n) (i : Fin (f p).length),
            let idx := (((List.finRange n).filter fun q ↦ decide (q.val < p.val)).map
              fun q ↦ (f q).length).sum + i.val
            ∃ (hidx : idx < ((List.finRange n).flatMap f).length),
              ((List.finRange n).flatMap f)[idx]'hidx = (f p)[i.val]'i.isLt := by
          intro n
          induction n with
          | zero => intro _ p; exact Fin.elim0 p
          | succ n ihn =>
            intro f p i
            revert i
            refine Fin.cases ?_ ?_ p
            · intro i
              have hfilt : (List.finRange (n + 1)).filter
                  (fun q ↦ decide (q.val < (0 : Fin (n + 1)).val)) = [] := by
                rw [List.filter_eq_nil_iff]; intro q _; simp
              refine ⟨?_, ?_⟩
              · rw [hfilt, List.map_nil, List.sum_nil, zero_add, List.finRange_succ,
                  List.flatMap_cons, List.length_append]
                exact lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
              · simp only [hfilt, List.map_nil, List.sum_nil, zero_add]
                have hfl : (List.finRange (n + 1)).flatMap f =
                    f 0 ++ ((List.finRange n).flatMap fun q ↦ f q.succ) := by
                  rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
                simp only [hfl, List.getElem_append_left i.isLt]
            · intro p' i
              have hfilt : (List.finRange (n + 1)).filter
                  (fun q ↦ decide (q.val < p'.succ.val)) =
                  0 :: ((List.finRange n).filter fun q ↦ decide (q.val < p'.val)).map Fin.succ := by
                rw [List.finRange_succ, List.filter_cons]
                simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, decide_true, ↓reduceIte,
                  List.filter_map]
                congr 1
              obtain ⟨hidx', hget'⟩ := ihn (fun q ↦ f q.succ) p' i
              have hfl : (List.finRange (n + 1)).flatMap f =
                  f 0 ++ ((List.finRange n).flatMap fun q ↦ f q.succ) := by
                rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
              have hsum : (((List.finRange (n + 1)).filter
                    fun q ↦ decide (q.val < p'.succ.val)).map
                    fun q ↦ (f q).length).sum + i.val =
                  (f 0).length + ((((List.finRange n).filter fun q ↦ decide (q.val < p'.val)).map
                    fun q ↦ (f q.succ).length).sum + i.val) := by
                rw [hfilt, List.map_cons, List.sum_cons, List.map_map]; simp [Function.comp_def]
                omega
              refine ⟨?_, ?_⟩
              · rw [hfl, List.length_append, hsum]; omega
              · simp only [hfl, hsum, List.getElem_append_right (Nat.le_add_right _ _)]
                simpa [Nat.add_sub_cancel_left] using hget'
        exact hgen N recs z.1 z.2
      obtain ⟨hix, hgx⟩ := hpos x
      obtain ⟨hiy, hgy⟩ := hpos y
      have hidx_lt :
          (((List.finRange N).filter fun q ↦ decide (q.val < x.1.val)).map
              fun q ↦ (recs q).length).sum + x.2.val <
          (((List.finRange N).filter fun q ↦ decide (q.val < y.1.val)).map
              fun q ↦ (recs q).length).sum + y.2.val := by
        change x.1.val < y.1.val ∨ (x.1 = y.1 ∧ x.2.val < y.2.val) at hord
        rcases hord with hp_lt | ⟨hp_eq, hi_lt⟩
        · have hmono := sum_filter_lt_mono (fun q ↦ (recs q).length) hp_lt
          have := x.2.isLt; omega
        · rw [congrArg Fin.val hp_eq]; omega
      rw [List.pairwise_iff_getElem] at hprev
      have hle_rem := hprev _ _ (by simpa using hix) (by simpa using hiy) hidx_lt
      simp only [List.getElem_map, hgx, hgy] at hle_rem
      exact Nat.add_le_add_left hle_rem _
    · have hpow_pos : 0 < B ^ d := Nat.pow_pos hBpos
      have hrem_lt : kx % B ^ d < B ^ d := Nat.mod_lt kx hpow_pos
      have hmul : (kx / B ^ d % B + 1) * B ^ d ≤ (ky / B ^ d % B) * B ^ d :=
        Nat.mul_le_mul_right _ hd_lt
      have hstep : (kx / B ^ d % B) * B ^ d + B ^ d = (kx / B ^ d % B + 1) * B ^ d := by ring
      change kx / B ^ d % B * B ^ d + kx % B ^ d ≤ ky / B ^ d % B * B ^ d + ky % B ^ d
      exact (calc kx / B ^ d % B * B ^ d + kx % B ^ d
          < kx / B ^ d % B * B ^ d + B ^ d := Nat.add_lt_add_left hrem_lt _
        _ = (kx / B ^ d % B + 1) * B ^ d := hstep
        _ ≤ ky / B ^ d % B * B ^ d := hmul
        _ ≤ ky / B ^ d % B * B ^ d + ky % B ^ d := Nat.le_add_right _ _).le

/-- Full specification of `mpcRadixSort` (`D * (2 * H + 1)` rounds): `ValidOn`, carry preservation,
exact `List.Perm`, load balance `≤ R_cap`, and globally sorted keys `< B ^ D`. -/
theorem mpcRadixSort_spec {N S H B R_cap D W_carry W_pay : ℕ}
    (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H) (hR : 1 ≤ R_cap)
    (carry : Fin N → List ℕ) (recs : Fin N → List (ℕ × List ℕ))
    (hcarry : ∀ p, (carry p).length ≤ W_carry)
    (hrecs : ∀ p, (recs p).length ≤ R_cap)
    (hpay : ∀ p, ∀ r ∈ recs p, r.2.length ≤ W_pay)
    (hkeys : ∀ p, ∀ r ∈ recs p, r.1 < B ^ D)
    (hS1 : W_carry + 2 + R_cap * (W_pay + 2) + (3 + H * B) * (B + 1) ≤ S)
    (hS2 : B * (2 * B + 2) ≤ S)
    (hS3 : R_cap * (W_pay + 3) ≤ S) :
    let input := fun p ↦ carryRecsCodec.encode (carry p, recs p)
    let P := mpcRadixSort (N := N) (S := S) H B R_cap D
    P.ValidOn input ∧
    ∃ outRecs : Fin N → List (ℕ × List ℕ),
      (∀ p, P.finalState input p = carryRecsCodec.encode (carry p, outRecs p)) ∧
      (∀ p, (outRecs p).length ≤ R_cap) ∧
      (∀ p, ∀ r ∈ outRecs p, r.2.length ≤ W_pay) ∧
      ((List.finRange N).flatMap outRecs).Perm ((List.finRange N).flatMap recs) ∧
      (((List.finRange N).flatMap outRecs).map Prod.fst).Pairwise (· ≤ ·) := by
  intro input P
  have hinv : ∀ k ≤ D,
      ∃ curRecs : Fin N → List (ℕ × List ℕ),
        (∀ p, (List.finRange k).foldl
          (fun raw j ↦ (mpcRadixPass (N := N) (S := S) H B R_cap j.val).finalState raw)
          input p = carryRecsCodec.encode (carry p, curRecs p)) ∧
        (∀ p, (curRecs p).length ≤ R_cap) ∧
        (∀ p, ∀ r ∈ curRecs p, r.2.length ≤ W_pay) ∧
        ((List.finRange N).flatMap curRecs).Perm ((List.finRange N).flatMap recs) ∧
        (((List.finRange N).flatMap curRecs).map fun r ↦ r.1 % B ^ k).Pairwise (· ≤ ·) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨recs, fun _ ↦ rfl, hrecs, hpay, List.Perm.refl _, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj _; simp [Nat.mod_one]
    | succ k ih =>
      intro hk
      obtain ⟨cur, hfold, hlen, hcur_pay, hperm, hsort⟩ := ih (Nat.le_of_succ_le hk)
      have hpass := mpcRadixPass_spec (N := N) (S := S) hH hB hN hR k carry cur hcarry hlen
        hcur_pay hS1 hS2 hS3
      obtain ⟨next, hnext_fin, hnext_len, hnext_pay, hnext_perm, _, hnext_sort⟩ := hpass.2
      refine ⟨next, ?_, hnext_len, hnext_pay, hnext_perm.trans hperm, hnext_sort hsort⟩
      intro p
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_map]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hprev : (List.finRange k).foldl
          (fun raw j ↦ (mpcRadixPass (N := N) (S := S) H B R_cap j.val).finalState raw) input =
          fun q ↦ carryRecsCodec.encode (carry q, cur q) := funext hfold
      rw [hprev]
      exact hnext_fin p
  have hvalid : P.ValidOn input := by
    apply MPCProtocol.iter_validOn D _ _ fun p ↦
      (carryRecsCodec_length_le (carry p) (recs p) W_carry R_cap W_pay (hcarry p) (hrecs p)
        (hpay p)).trans (by omega)
    intro d
    obtain ⟨cur, hfold, hlen, hcur_pay, _, _⟩ := hinv d.val d.isLt.le
    have hprev : (List.finRange d.val).foldl
        (fun raw j ↦ (mpcRadixPass (N := N) (S := S) H B R_cap j.val).finalState raw) input =
        fun q ↦ carryRecsCodec.encode (carry q, cur q) := funext hfold
    rw [hprev]
    exact (mpcRadixPass_spec (N := N) (S := S) hH hB hN hR d.val carry cur hcarry hlen
      hcur_pay hS1 hS2 hS3).1
  obtain ⟨outRecs, hfoldD, hout_len, hout_pay, hpermD, hsortD⟩ := hinv D le_rfl
  refine ⟨hvalid, outRecs, ?_, hout_len, hout_pay, hpermD, ?_⟩
  · intro p
    dsimp only [P, mpcRadixSort]
    rw [MPCProtocol.iter_finalState]
    exact hfoldD p
  · have heq_map : ((List.finRange N).flatMap outRecs).map Prod.fst =
        ((List.finRange N).flatMap outRecs).map fun r ↦ r.1 % B ^ D := by
      apply List.map_congr_left
      intro r hr
      have hr_in : r ∈ (List.finRange N).flatMap recs := hpermD.subset hr
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at hr_in
      obtain ⟨p, hp⟩ := hr_in
      exact (Nat.mod_eq_of_lt (hkeys p r hp)).symm
    rw [heq_map]
    exact hsortD

end RadixSort

end

end Papers.arxiv_2509_21729
