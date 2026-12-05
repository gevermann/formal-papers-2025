module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Hovhannes A.
   Harutyunyan, "Source-Oblivious Broadcast", arXiv:2503.04511,
   https://arxiv.org/abs/2503.04511. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Source-Oblivious Broadcast: Binomial Trees and Furthest-Leaf Truncation

This module provides the bitstring representation of `d`-dimensional binomial trees `B_d`
on `Fin d → Bool` and the `(2^d - r)`-vertex subtree obtained by repeatedly deleting `r`
leaves furthest from the root, used in Section 4 (`Minimum Broadcast Graphs`) of Pierre
Fraigniaud and Hovhannes A. Harutyunyan, *Source-Oblivious Broadcast* (`arXiv:2503.04511`).

## Main definitions

* `Papers.arxiv_2503_04511.binomRoot`, `binomDim`, `binomChild`, `binomParent`:
  root, subtree dimension, indexed children, and parent in `B_d`.
* `Papers.arxiv_2503_04511.binomDepth`, `binomRank`: tree depth (Hamming weight) and
  depth-first total-order rank on `Fin d → Bool`.
* `Papers.arxiv_2503_04511.inTrunc`: membership in the `(2^d - r)`-vertex rooted
  subtree obtained by deleting `r` furthest leaves from `B_d`.

## Main results

* `binomDim_child`, `binomDim_lt_binomDim_parent`, `binomChild_parent`, `binomParent_child`:
  parent-child and subtree-dimension invariants of `B_d`.
* `card_inTrunc`, `inTrunc_zero`, `inTrunc_root`, `inTrunc_parent`: cardinality, root
  membership, and upward-closedness (rooted-subtree property) of `inTrunc`.
-/

public section

namespace Papers.arxiv_2503_04511

section BinomialTrees

/-- Root of the `d`-dimensional binomial tree `B_d` on `Fin d → Bool` (all-`false` string). -/
def binomRoot (d : ℕ) : Fin d → Bool := fun _ ↦ false

/-- Subtree dimension of a vertex `x` in the binomial tree `B_d`: the smallest index `j`
with `x j = true`, or `d` if `x = binomRoot d`. -/
def binomDim {d : ℕ} (x : Fin d → Bool) : ℕ :=
  match (List.finRange d).find? (fun j ↦ x j) with
  | some j => j.val
  | none => d

theorem binomDim_le {d : ℕ} (x : Fin d → Bool) : binomDim x ≤ d := by
  unfold binomDim
  cases h : (List.finRange d).find? (fun j ↦ x j) with
  | none => exact le_rfl
  | some j => exact le_of_lt j.isLt

@[simp]
theorem binomDim_root (d : ℕ) : binomDim (binomRoot d) = d := by
  unfold binomDim binomRoot
  have h : (List.finRange d).find? (fun _ : Fin d ↦ false) = none := by
    rw [List.find?_eq_none]
    intro _ _; simp
  rw [h]

theorem binomDim_eq_self_iff {d : ℕ} {x : Fin d → Bool} :
    binomDim x = d ↔ x = binomRoot d := by
  constructor
  · intro h
    unfold binomDim at h
    cases hfind : (List.finRange d).find? (fun j ↦ x j) with
    | some j =>
      rw [hfind] at h
      exact absurd h (ne_of_lt j.isLt)
    | none =>
      rw [List.find?_eq_none] at hfind
      funext j
      have hj := hfind j (List.mem_finRange j)
      cases hxj : x j <;> simp_all [binomRoot]
  · rintro rfl
    exact binomDim_root d

theorem binomDim_lt_of_ne {d : ℕ} {x : Fin d → Bool} (hx : x ≠ binomRoot d) :
    binomDim x < d :=
  lt_of_le_of_ne (binomDim_le x) (mt binomDim_eq_self_iff.mp hx)

private theorem find?_finRange_eq_some_iff {d : ℕ} {p : Fin d → Bool} {i : Fin d} :
    (List.finRange d).find? p = some i ↔ p i = true ∧ ∀ j : Fin d, j < i → p j = false := by
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hi, l₁, l₂, hsplit, hnone⟩
    refine ⟨hi, fun j hj ↦ ?_⟩
    have hlen_l1 : l₁.length = i.val := by
      have hi_idx : (List.finRange d)[l₁.length]? = some i := by rw [hsplit]; simp
      have hlt : l₁.length < d := by
        have := congrArg List.length hsplit
        simp only [List.length_finRange, List.length_append, List.length_cons] at this
        omega
      rw [List.getElem?_eq_getElem (by simpa using hlt)] at hi_idx
      simp only [List.getElem_finRange, Option.some.injEq] at hi_idx
      exact congrArg Fin.val hi_idx
    have hjlt : j.val < l₁.length := hlen_l1 ▸ hj
    have hget' : l₁[j.val] = j := by
      have := congrArg (fun l ↦ l[j.val]?) hsplit
      simp only [List.getElem?_eq_getElem (by simp : j.val < (List.finRange d).length),
        List.getElem_finRange, List.getElem?_append_left hjlt,
        List.getElem?_eq_getElem hjlt, Option.some.injEq] at this
      exact this.symm
    have hfj := hnone j (hget' ▸ List.getElem_mem hjlt)
    cases hpj : p j <;> simp_all
  · rintro ⟨hi, hlt⟩
    refine ⟨hi, (List.finRange d).take i.val, (List.finRange d).drop (i.val + 1), ?_, ?_⟩
    · have h1 := (List.take_append_drop i.val (List.finRange d)).symm
      have hi_lt : i.val < (List.finRange d).length := by simp
      have h2 := List.drop_eq_getElem_cons hi_lt
      rw [h2] at h1
      simpa using h1
    · intro j hj
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hj
      have hti : t < i.val := by
        rw [List.length_take, List.length_finRange] at ht
        omega
      have hjlt : (List.take i.val (List.finRange d))[t] < i := by
        rw [List.getElem_take]
        simpa [Fin.lt_def] using hti
      have hfalse := hlt _ hjlt
      rw [hfalse]; rfl

theorem binomDim_eq_iff {d : ℕ} {x : Fin d → Bool} {t : ℕ} (ht : t < d) :
    binomDim x = t ↔
      x ⟨t, ht⟩ = true ∧ ∀ j : Fin d, j.val < t → x j = false := by
  unfold binomDim
  constructor
  · intro h
    cases hfind : (List.finRange d).find? (fun j ↦ x j) with
    | none => rw [hfind] at h; dsimp only at h; omega
    | some i =>
      rw [hfind] at h
      have hi_eq : i = ⟨t, ht⟩ := Fin.ext h
      subst hi_eq
      exact find?_finRange_eq_some_iff.mp hfind
  · rintro ⟨hxt, hlt⟩
    have hfind : (List.finRange d).find? (fun j ↦ x j) = some ⟨t, ht⟩ :=
      find?_finRange_eq_some_iff.mpr ⟨hxt, hlt⟩
    rw [hfind]

theorem binom_bit_eq_false_of_lt_dim {d : ℕ} {x : Fin d → Bool} {j : Fin d}
    (hj : j.val < binomDim x) : x j = false := by
  by_cases hx : x = binomRoot d
  · subst hx; rfl
  · have hlt : binomDim x < d := binomDim_lt_of_ne hx
    exact ((binomDim_eq_iff hlt).mp rfl).2 j hj

theorem binom_bit_dim_eq_true {d : ℕ} {x : Fin d → Bool} (hx : x ≠ binomRoot d) :
    x ⟨binomDim x, binomDim_lt_of_ne hx⟩ = true :=
  ((binomDim_eq_iff (binomDim_lt_of_ne hx)).mp rfl).1

/-- The `t`-th child of `x` in `B_d` (for `t < binomDim x`), obtained by setting bit `t`
to `true`. -/
def binomChild {d : ℕ} (x : Fin d → Bool) {t : ℕ} (ht : t < binomDim x) : Fin d → Bool :=
  Function.update x ⟨t, lt_of_lt_of_le ht (binomDim_le x)⟩ true

theorem binomDim_child {d : ℕ} (x : Fin d → Bool) {t : ℕ} (ht : t < binomDim x) :
    binomDim (binomChild x ht) = t := by
  have htd : t < d := lt_of_lt_of_le ht (binomDim_le x)
  rw [binomDim_eq_iff htd]
  refine ⟨by simp [binomChild], fun j hj ↦ ?_⟩
  have hne : j ≠ ⟨t, htd⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  rw [binomChild, Function.update_of_ne hne]
  exact binom_bit_eq_false_of_lt_dim (lt_trans hj ht)

theorem binomChild_ne_root {d : ℕ} (x : Fin d → Bool) {t : ℕ} (ht : t < binomDim x) :
    binomChild x ht ≠ binomRoot d := by
  intro h
  have hdim := binomDim_child x ht
  rw [h, binomDim_root] at hdim
  have := binomDim_le x
  omega

/-- The parent of a non-root vertex `x` in `B_d`, obtained by clearing its lowest `true` bit. -/
def binomParent {d : ℕ} (x : Fin d → Bool) (hx : x ≠ binomRoot d) : Fin d → Bool :=
  Function.update x ⟨binomDim x, binomDim_lt_of_ne hx⟩ false

theorem binomParent_apply_of_ne {d : ℕ} {x : Fin d → Bool} (hx : x ≠ binomRoot d) {j : Fin d}
    (hj : j ≠ ⟨binomDim x, binomDim_lt_of_ne hx⟩) : binomParent x hx j = x j := by
  rw [binomParent, Function.update_of_ne hj]

theorem binomDim_lt_binomDim_parent {d : ℕ} {x : Fin d → Bool} (hx : x ≠ binomRoot d) :
    binomDim x < binomDim (binomParent x hx) := by
  by_contra hle
  push Not at hle
  have hlt : binomDim (binomParent x hx) < d := lt_of_le_of_lt hle (binomDim_lt_of_ne hx)
  have hp_ne : binomParent x hx ≠ binomRoot d :=
    mt binomDim_eq_self_iff.mpr (ne_of_lt hlt)
  have hbit := binom_bit_dim_eq_true hp_ne
  set j : Fin d := ⟨binomDim (binomParent x hx), hlt⟩
  by_cases hjeq : j = ⟨binomDim x, binomDim_lt_of_ne hx⟩
  · rw [hjeq, binomParent, Function.update_self] at hbit
    cases hbit
  · rw [binomParent, Function.update_of_ne hjeq] at hbit
    have hjlt : j.val < binomDim x := by
      have hne : j.val ≠ binomDim x := fun h ↦ hjeq (Fin.ext h)
      dsimp [j] at hne ⊢
      omega
    have hf := binom_bit_eq_false_of_lt_dim hjlt
    rw [hf] at hbit
    cases hbit

theorem binomChild_parent {d : ℕ} {x : Fin d → Bool} (hx : x ≠ binomRoot d) :
    binomChild (binomParent x hx) (binomDim_lt_binomDim_parent hx) = x := by
  funext j
  by_cases h : j = ⟨binomDim x, binomDim_lt_of_ne hx⟩
  · subst h
    simp [binomChild, binom_bit_dim_eq_true hx]
  · simp [binomChild, binomParent, Function.update_of_ne h]

theorem binomParent_child {d : ℕ} (x : Fin d → Bool) {t : ℕ} (ht : t < binomDim x) :
    binomParent (binomChild x ht) (binomChild_ne_root x ht) = x := by
  have htd : t < d := lt_of_lt_of_le ht (binomDim_le x)
  have hdim : (⟨binomDim (binomChild x ht), binomDim_lt_of_ne (binomChild_ne_root x ht)⟩ : Fin d) =
      ⟨t, htd⟩ := Fin.ext (binomDim_child x ht)
  funext j
  rw [binomParent, hdim]
  by_cases h : j = ⟨t, htd⟩
  · subst h
    rw [Function.update_self]
    exact (binom_bit_eq_false_of_lt_dim ht).symm
  · rw [Function.update_of_ne h, binomChild, Function.update_of_ne h]

/-- Depth (Hamming weight) of a vertex `x` in the binomial tree `B_d`. -/
def binomDepth {d : ℕ} (x : Fin d → Bool) : ℕ :=
  (Finset.univ.filter (fun j : Fin d ↦ x j = true)).card

@[simp]
theorem binomDepth_root (d : ℕ) : binomDepth (binomRoot d) = 0 := by
  simp [binomDepth, binomRoot]

theorem binomDepth_parent_add_one {d : ℕ} {x : Fin d → Bool} (hx : x ≠ binomRoot d) :
    binomDepth (binomParent x hx) + 1 = binomDepth x := by
  let i : Fin d := ⟨binomDim x, binomDim_lt_of_ne hx⟩
  have hi_mem : i ∈ Finset.univ.filter (fun j : Fin d ↦ x j = true) := by
    simp [i, binom_bit_dim_eq_true hx]
  have herase :
      Finset.univ.filter (fun j : Fin d ↦ binomParent x hx j = true) =
        (Finset.univ.filter (fun j : Fin d ↦ x j = true)).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases h : j = i
    · subst h; simp [binomParent, i]
    · simp [binomParent, i, h]
  unfold binomDepth
  rw [herase]
  exact Finset.card_erase_add_one hi_mem

/-- Binary integer value of a bitstring `x : Fin d → Bool`, used to tie-break vertices of equal
depth when deleting `r` furthest leaves from `T_k`. -/
def bitVal {d : ℕ} (x : Fin d → Bool) : ℕ :=
  ∑ j : Fin d, if x j = true then 2 ^ j.val else 0

private theorem bitVal_lt_two_pow : ∀ {d : ℕ} (x : Fin d → Bool), bitVal x < 2 ^ d
  | 0, x => by simp [bitVal]
  | d + 1, x => by
    unfold bitVal
    rw [Fin.sum_univ_succ]
    have htail :
        (∑ i : Fin d, if x i.succ = true then 2 ^ (i.succ : ℕ) else 0) =
          2 * bitVal (fun i : Fin d ↦ x i.succ) := by
      unfold bitVal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, pow_succ']
      split_ifs <;> ring
    rw [htail]
    have ih := bitVal_lt_two_pow (fun i : Fin d ↦ x i.succ)
    rw [pow_succ']
    cases x 0 <;> simp <;> omega

private theorem bitVal_injective : ∀ {d : ℕ}, Function.Injective (@bitVal d)
  | 0, x, y, _ => funext fun j ↦ Fin.elim0 j
  | d + 1, x, y, h => by
    unfold bitVal at h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    have htail : ∀ z : Fin (d + 1) → Bool,
        (∑ i : Fin d, if z i.succ = true then 2 ^ (i.succ : ℕ) else 0) =
          2 * bitVal (fun i : Fin d ↦ z i.succ) := fun z ↦ by
      unfold bitVal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, pow_succ']
      split_ifs <;> ring
    rw [htail x, htail y] at h
    have h0 : x 0 = y 0 := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp [hx, hy] at h <;> try rfl
      · omega
      · omega
    have hrest : bitVal (fun i : Fin d ↦ x i.succ) = bitVal (fun i : Fin d ↦ y i.succ) := by
      rw [h0] at h
      omega
    have hsucc : (fun i : Fin d ↦ x i.succ) = (fun i : Fin d ↦ y i.succ) :=
      bitVal_injective hrest
    funext j
    refine Fin.cases h0 (fun i ↦ congrFun hsucc i) j

/-- Strict total order rank on `Fin d → Bool` ordered primarily by depth (Hamming weight). -/
def binomRank {d : ℕ} (x : Fin d → Bool) : ℕ :=
  binomDepth x * 2 ^ d + bitVal x

theorem binomRank_injective {d : ℕ} : Function.Injective (@binomRank d) := by
  intro x y h
  unfold binomRank at h
  have hx := bitVal_lt_two_pow x
  have hy := bitVal_lt_two_pow y
  have hdepth : binomDepth x = binomDepth y := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (binomDepth x + 1) * 2 ^ d ≤ binomDepth y * 2 ^ d :=
        Nat.mul_le_mul_right _ hlt
      nlinarith
    · have : (binomDepth y + 1) * 2 ^ d ≤ binomDepth x * 2 ^ d :=
        Nat.mul_le_mul_right _ hgt
      nlinarith
  have hbit : bitVal x = bitVal y := by rw [hdepth] at h; omega
  exact bitVal_injective hbit

theorem binomRank_lt_of_depth_lt {d : ℕ} {x y : Fin d → Bool}
    (h : binomDepth x < binomDepth y) : binomRank x < binomRank y := by
  unfold binomRank
  have hx := bitVal_lt_two_pow x
  have hmul : (binomDepth x + 1) * 2 ^ d ≤ binomDepth y * 2 ^ d :=
    Nat.mul_le_mul_right _ h
  nlinarith

private def binomOrder (d : ℕ) (a b : Fin d → Bool) : Prop :=
  binomRank a ≤ binomRank b

private local instance instDecidableRelBinomOrder (d : ℕ) : DecidableRel (binomOrder d) :=
  fun a b ↦ inferInstanceAs (Decidable (binomRank a ≤ binomRank b))

private local instance instIsTransBinomOrder (d : ℕ) : IsTrans (Fin d → Bool) (binomOrder d) :=
  ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2⟩

private local instance instAntisymmBinomOrder (d : ℕ) : Std.Antisymm (binomOrder d) :=
  ⟨fun _ _ h1 h2 ↦ binomRank_injective (le_antisymm h1 h2)⟩

private local instance instTotalBinomOrder (d : ℕ) : Std.Total (binomOrder d) :=
  ⟨fun a b ↦ le_total (binomRank a) (binomRank b)⟩

/-- List of vertices retained in `B_d` after removing `r` furthest leaves (ordered by
increasing `binomRank`). -/
def truncList (d r : ℕ) : List (Fin d → Bool) :=
  ((Finset.univ : Finset (Fin d → Bool)).sort (binomOrder d)).take (2 ^ d - r)

/-- Membership predicate for the truncated binomial tree `T_d` obtained by deleting `r`
furthest leaves from `B_d`. -/
def inTrunc (d r : ℕ) (x : Fin d → Bool) : Prop := x ∈ truncList d r

instance (d r : ℕ) : DecidablePred (inTrunc d r) := fun x ↦
  inferInstanceAs (Decidable (x ∈ truncList d r))

theorem truncList_nodup (d r : ℕ) : (truncList d r).Nodup := by
  unfold truncList
  exact (Finset.sort_nodup _ _).sublist (List.take_sublist _ _)

theorem truncList_length (d r : ℕ) : (truncList d r).length = 2 ^ d - r := by
  unfold truncList
  rw [List.length_take, Finset.length_sort, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  exact Nat.min_eq_left (Nat.sub_le (2 ^ d) r)

theorem card_inTrunc (d r : ℕ) :
    Fintype.card { x : Fin d → Bool // inTrunc d r x } = 2 ^ d - r := by
  have h1 :
      Fintype.card { x : Fin d → Bool // inTrunc d r x } =
        (Finset.univ.filter (fun x : Fin d → Bool ↦ inTrunc d r x)).card :=
    Fintype.card_subtype _
  have h2 :
      Finset.univ.filter (fun x : Fin d → Bool ↦ inTrunc d r x) = (truncList d r).toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    simp [inTrunc]
  rw [h1, h2, List.toFinset_card_of_nodup (truncList_nodup d r), truncList_length]

theorem inTrunc_zero (d : ℕ) (x : Fin d → Bool) : inTrunc d 0 x := by
  unfold inTrunc truncList
  have hlen :
      ((Finset.univ : Finset (Fin d → Bool)).sort (binomOrder d)).length = 2 ^ d := by
    rw [Finset.length_sort, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Nat.sub_zero, ← hlen, List.take_length]
  exact (Finset.mem_sort _).mpr (Finset.mem_univ x)

theorem inTrunc_of_rank_lt {d r : ℕ} {x y : Fin d → Bool}
    (hx : inTrunc d r x) (hlt : binomRank y < binomRank x) : inTrunc d r y := by
  unfold inTrunc truncList at hx ⊢
  set L := (Finset.univ : Finset (Fin d → Bool)).sort (binomOrder d)
  have hpw : L.Pairwise (binomOrder d) := Finset.pairwise_sort _ _
  have hy_mem : y ∈ L := (Finset.mem_sort _).mpr (Finset.mem_univ y)
  obtain ⟨ix, hix, hx_get⟩ := List.getElem_of_mem hx
  obtain ⟨iy, hiy, hy_get⟩ := List.getElem_of_mem hy_mem
  have hix_lt_take : ix < 2 ^ d - r := by rw [List.length_take] at hix; omega
  have hix_lt_L : ix < L.length := by rw [List.length_take] at hix; omega
  have hx_getL : L[ix] = x := by
    rw [List.getElem_take] at hx_get
    exact hx_get
  have hiy_lt_ix : iy < ix := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt_idx
    · rw [hy_get] at hx_getL
      exact absurd (hx_getL ▸ hlt) (lt_irrefl _)
    · have hle : binomOrder d L[ix] L[iy] :=
        List.pairwise_iff_getElem.mp hpw ix iy hix_lt_L hiy hlt_idx
      rw [hx_getL, hy_get] at hle
      exact absurd hle (not_le_of_gt hlt)
  have hiy_take : iy < (L.take (2 ^ d - r)).length := by
    rw [List.length_take]
    exact lt_min (lt_trans hiy_lt_ix hix_lt_take) hiy
  have hy_take : (L.take (2 ^ d - r))[iy] = y := by
    rw [List.getElem_take]
    exact hy_get
  exact hy_take ▸ List.getElem_mem hiy_take

theorem inTrunc_parent {d r : ℕ} {x : Fin d → Bool} (hx : x ≠ binomRoot d)
    (hmem : inTrunc d r x) : inTrunc d r (binomParent x hx) := by
  refine inTrunc_of_rank_lt hmem (binomRank_lt_of_depth_lt ?_)
  have := binomDepth_parent_add_one hx
  omega

theorem inTrunc_root {d r : ℕ} (hr : r < 2 ^ d) : inTrunc d r (binomRoot d) := by
  have hlen : 0 < (truncList d r).length := by rw [truncList_length]; omega
  let x := (truncList d r)[0]
  have hx : inTrunc d r x := List.getElem_mem hlen
  by_cases hxr : x = binomRoot d
  · exact hxr ▸ hx
  · refine inTrunc_of_rank_lt hx ?_
    have h0 : binomRank (binomRoot d) = 0 := by
      unfold binomRank binomDepth bitVal binomRoot
      simp
    have hpos : 0 < binomRank x := by
      have hne : binomRank x ≠ binomRank (binomRoot d) := fun h ↦ hxr (binomRank_injective h)
      rw [h0] at hne
      omega
    omega

end BinomialTrees

end Papers.arxiv_2503_04511
