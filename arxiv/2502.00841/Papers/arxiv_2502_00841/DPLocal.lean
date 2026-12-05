module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Dimitris
   Fotakis, Panagiotis Patsilinakos, Michalis Xefteris, "Polynomial Time Learning-Augmented
   Algorithms for NP-hard Permutation Problems", arXiv:2502.00841,
   https://arxiv.org/abs/2502.00841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00841.Defs
public import Papers.arxiv_2502_00841.DPDecomp
public import Papers.arxiv_2502_00841.Examples

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming for `c`-Local Permutation Problems (`lem:presort_local`)

This module formalizes Lemma 3 (`lem:presort_local`) of `arXiv:2502.00841`: every `k`-position
enhanced `c`-local permutation optimization problem is solved exactly by dynamic programming in
`O(n * 2^(2k) * (2k + 1)^(c + 1))` transitions, which is polynomial in `n` whenever `c` is fixed
and `k = O(log n)`.

We also formalize the exact `k`-position-enhanced solver for cyclic TSP by minimizing the
`1`-local start-pinned cyclic TSP DP over the at most `min (k + 1) n` feasible starting cities
`u ≤ k`.

## Main definitions

- `Papers.arxiv_2502_00841.localStates`: feasible prefix-set and `c`-window DP states at step `m`.
- `Papers.arxiv_2502_00841.dpLocalTable`: prefix dynamic programming table for `CLocal c f`.
- `Papers.arxiv_2502_00841.dpLocalMin` / `dpLocalMax`: exact DP solvers for `k`-position
  enhanced `c`-local minimization and maximization problems.
- `Papers.arxiv_2502_00841.dpLocalWork`: exact DP transition count across all `n` steps.
- `Papers.arxiv_2502_00841.dpCyclicTspMin`: exact solver for `k`-position enhanced cyclic TSP.

## Main results

- `Papers.arxiv_2502_00841.card_localStates_le`: at most `2^(2k) * (2k + 1)^c` states per step.
- `Papers.arxiv_2502_00841.card_localPreds_le`: at most `2k + 1` predecessors per DP entry.
- `Papers.arxiv_2502_00841.dpLocalMin_optimal` / `dpLocalMax_optimal`: exact optimality of
  `dpLocalMin` and `dpLocalMax` on `k`-position enhanced `c`-local problems (`lem:presort_local`).
- `Papers.arxiv_2502_00841.dpLocalWork_le`: total DP transitions are at most
  `n * 2^(2k) * (2k + 1)^(c + 1)`.
- `Papers.arxiv_2502_00841.dpCyclicTspMin_optimal`: exact optimality for `k`-position enhanced
  cyclic TSP.
-/

public section

namespace Papers.arxiv_2502_00841

/-! ### Candidate Positions, Local Windows, States, and Cardinality Bounds -/

/-- Elements within displacement `k` of position `pos`. -/
def posWindow (n k pos : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ Int.natAbs ((x.val : ℤ) - (pos : ℤ)) ≤ k

/-- At most `2k + 1` elements lie within displacement `k` of a given position `pos`. -/
theorem card_posWindow_le (n k pos : ℕ) : (posWindow n k pos).card ≤ 2 * k + 1 := by
  have hinj : Set.InjOn (fun x : Fin n ↦ x.val + k - pos) (posWindow n k pos) := by
    intro x hx y hy heq
    simp only [Finset.mem_coe, posWindow, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    dsimp only at heq
    exact Fin.ext (by omega)
  have hsub : (posWindow n k pos).image (fun x : Fin n ↦ x.val + k - pos) ⊆
      Finset.range (2 * k + 1) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    simp only [posWindow, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_range]
    omega
  calc (posWindow n k pos).card
      = ((posWindow n k pos).image (fun x : Fin n ↦ x.val + k - pos)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (2 * k + 1)).card := Finset.card_le_card hsub
    _ = 2 * k + 1 := Finset.card_range _

/-- All lists of length `len` whose `t`-th entry lies in `posWindow n k (start + t)`. -/
def kCloseLists (n k : ℕ) : ℕ → ℕ → Finset (List (Fin n))
  | _, 0 => {[]}
  | start, len + 1 =>
    (posWindow n k start).biUnion fun x ↦ (kCloseLists n k (start + 1) len).image (x :: ·)

/-- Membership characterization of `kCloseLists`. -/
theorem mem_kCloseLists {n k start len : ℕ} {w : List (Fin n)} :
    w ∈ kCloseLists n k start len ↔
      w.length = len ∧ ∀ (t : ℕ) (ht : t < w.length), w[t] ∈ posWindow n k (start + t) := by
  induction len generalizing start w with
  | zero =>
    simp only [kCloseLists, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ len ih =>
    simp only [kCloseLists, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, tl, htl, rfl⟩
      obtain ⟨htlen, htlpos⟩ := ih.mp htl
      refine ⟨by simp [htlen], fun t ht ↦ ?_⟩
      cases t with
      | zero => simpa using hx
      | succ t' =>
        simp only [List.length_cons] at ht
        have hstep := htlpos t' (by omega)
        have hidx : start + (t' + 1) = (start + 1) + t' := by omega
        simpa only [List.getElem_cons_succ, hidx] using hstep
    · rintro ⟨hlen, hpos⟩
      cases w with
      | nil => simp at hlen
      | cons x tl =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have hx : x ∈ posWindow n k start := by
          have h0 := hpos 0 (by simp)
          simpa using h0
        refine ⟨x, hx, tl, ih.mpr ⟨hlen, fun t ht ↦ ?_⟩, rfl⟩
        have hstep := hpos (t + 1) (by simp; omega)
        have hidx : start + (t + 1) = (start + 1) + t := by omega
        simpa only [List.getElem_cons_succ, hidx] using hstep

/-- `kCloseLists n k start len` has cardinality at most `(2k + 1) ^ len`. -/
theorem card_kCloseLists_le (n k start len : ℕ) :
    (kCloseLists n k start len).card ≤ (2 * k + 1) ^ len := by
  induction len generalizing start with
  | zero => simp [kCloseLists]
  | succ len ih =>
    unfold kCloseLists
    calc ((posWindow n k start).biUnion fun x ↦
            (kCloseLists n k (start + 1) len).image (x :: ·)).card
        ≤ ∑ x ∈ posWindow n k start, ((kCloseLists n k (start + 1) len).image (x :: ·)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ posWindow n k start, (2 * k + 1) ^ len := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          exact Finset.card_image_le.trans (ih (start + 1))
      _ = (posWindow n k start).card * (2 * k + 1) ^ len := by simp
      _ ≤ (2 * k + 1) * (2 * k + 1) ^ len :=
          Nat.mul_le_mul_right _ (card_posWindow_le n k start)
      _ = (2 * k + 1) ^ (len + 1) := by rw [pow_succ']

/-- Candidate trailing windows of length `min m c` at prefix length `m`. -/
def localWindows (n k c m : ℕ) : Finset (List (Fin n)) :=
  (kCloseLists n k (m - min m c) (min m c)).filter List.Nodup

/-- There are at most `(2k + 1)^c` candidate trailing windows at step `m`. -/
theorem card_localWindows_le (n k c m : ℕ) :
    (localWindows n k c m).card ≤ (2 * k + 1) ^ c := by
  calc (localWindows n k c m).card
      ≤ (kCloseLists n k (m - min m c) (min m c)).card := Finset.card_filter_le _ _
    _ ≤ (2 * k + 1) ^ (min m c) := card_kCloseLists_le n k (m - min m c) (min m c)
    _ ≤ (2 * k + 1) ^ c := Nat.pow_le_pow_right (by omega) (Nat.min_le_right m c)

/-- Feasible DP states `(S, w)` after placing the first `m` positions (`0 .. m - 1`):
`S ∈ LSet n k m` is the set of placed elements and `w` is the ordered trailing window of length
`min m c`. -/
def localStates (n k c m : ℕ) : Finset (Finset (Fin n) × List (Fin n)) :=
  (LSet n k m ×ˢ localWindows n k c m).filter fun p ↦ p.2.toFinset ⊆ p.1

/-- At every step `m`, there are at most `2^(2k) * (2k + 1)^c` DP states (`lem:presort_local`). -/
theorem card_localStates_le (n k c m : ℕ) :
    (localStates n k c m).card ≤ 2 ^ (2 * k) * (2 * k + 1) ^ c := by
  calc (localStates n k c m).card
      ≤ (LSet n k m ×ˢ localWindows n k c m).card := Finset.card_filter_le _ _
    _ = (LSet n k m).card * (localWindows n k c m).card := Finset.card_product _ _
    _ ≤ 2 ^ (2 * k) * (2 * k + 1) ^ c :=
        Nat.mul_le_mul (card_LSet_le n k m) (card_localWindows_le n k c m)

/-- Valid predecessor transitions `(S₀, w₀, x)` from step `m` into state `(S, w)` at step `m + 1`,
where `x` is the element placed at position `m`. -/
def localPreds (n k c m : ℕ) (S : Finset (Fin n)) (w : List (Fin n)) :
    Finset (Finset (Fin n) × List (Fin n) × Fin n) :=
  if c = 0 then
    ((S ∩ posWindow n k m).filter fun x ↦ S.erase x ∈ LSet n k m).image
      fun x ↦ (S.erase x, [], x)
  else if m < c then
    match w.getLast? with
    | none => ∅
    | some x =>
      if x ∈ S ∧ x ∈ posWindow n k m ∧ S.erase x ∈ LSet n k m then
        {(S.erase x, w.dropLast, x)}
      else ∅
  else
    match w.getLast? with
    | none => ∅
    | some x =>
      if x ∈ S ∧ x ∈ posWindow n k m ∧ S.erase x ∈ LSet n k m then
        (((S.erase x ∩ posWindow n k (m - c)).filter fun y ↦ y ∉ w.dropLast).image
          fun y ↦ (S.erase x, y :: w.dropLast, x))
      else ∅

/-- Every DP entry `(S, w)` at step `m + 1` has at most `2k + 1` predecessor transitions
(`lem:presort_local`). -/
theorem card_localPreds_le (n k c m : ℕ) (S : Finset (Fin n)) (w : List (Fin n)) :
    (localPreds n k c m S w).card ≤ 2 * k + 1 := by
  unfold localPreds
  split_ifs with hc hmc
  · calc (((S ∩ posWindow n k m).filter fun x ↦ S.erase x ∈ LSet n k m).image
            fun x ↦ (S.erase x, [], x)).card
        ≤ ((S ∩ posWindow n k m).filter fun x ↦ S.erase x ∈ LSet n k m).card :=
          Finset.card_image_le
      _ ≤ (S ∩ posWindow n k m).card := Finset.card_filter_le _ _
      _ ≤ (posWindow n k m).card := Finset.card_le_card Finset.inter_subset_right
      _ ≤ 2 * k + 1 := card_posWindow_le n k m
  · cases w.getLast? with
    | none => simp
    | some x =>
      dsimp only
      split_ifs
      · simp
      · simp
  · cases w.getLast? with
    | none => simp
    | some x =>
      dsimp only
      split_ifs
      · calc ((((S.erase x ∩ posWindow n k (m - c)).filter fun y ↦ y ∉ w.dropLast).image
                fun y ↦ (S.erase x, y :: w.dropLast, x))).card
            ≤ ((S.erase x ∩ posWindow n k (m - c)).filter fun y ↦ y ∉ w.dropLast).card :=
              Finset.card_image_le
          _ ≤ (S.erase x ∩ posWindow n k (m - c)).card := Finset.card_filter_le _ _
          _ ≤ (posWindow n k (m - c)).card := Finset.card_le_card Finset.inter_subset_right
          _ ≤ 2 * k + 1 := card_posWindow_le n k (m - c)
      · simp

/-! ### Valid `k`-Close Prefixes and Partial Cost -/

/-- A list `p` is a valid `k`-close prefix for state `(m, S, w)` if it is duplicate-free, has
element set `S`, has length `m`, places every `p[t]` within `k` of position `t`, and has trailing
`c`-window `p.drop (m - c) = w`. -/
def ValidPrefix (n k c m : ℕ) (S : Finset (Fin n)) (w p : List (Fin n)) : Prop :=
  p.Nodup ∧ p.toFinset = S ∧ p.length = m ∧
    (∀ (t : ℕ) (ht : t < p.length), Int.natAbs ((p[t].val : ℤ) - (t : ℤ)) ≤ k) ∧
    p.drop (m - c) = w

/-- Partial `c`-local objective accumulated over the first `m` positions of a prefix `p`. -/
def prefixCost {n c m : ℕ} {α : Type*} [AddCommMonoid α] {f : Equiv.Perm (Fin n) → α}
    (loc : CLocal c f) (hm : m ≤ n) (p : List (Fin n)) : α :=
  ∑ r : Fin m, loc.cost ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ ((p.take (r.val + 1)).drop (r.val - c))

private theorem prefixCost_zero {n c : ℕ} {α : Type*} [AddCommMonoid α]
    {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) (p : List (Fin n)) :
    prefixCost loc (Nat.zero_le n) p = 0 := by
  simp [prefixCost]

private theorem prefixCost_append_singleton {n c m : ℕ} {α : Type*} [AddCommMonoid α]
    {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) (hm : m + 1 ≤ n)
    {p : List (Fin n)} (hplen : p.length = m) (x : Fin n) :
    prefixCost loc hm (p ++ [x]) =
      prefixCost loc (Nat.le_of_succ_le hm) p + loc.cost ⟨m, hm⟩ (p.drop (m - c) ++ [x]) := by
  unfold prefixCost
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hle : r.val + 1 ≤ p.length := by have := r.isLt; omega
    simp only [Fin.val_castSucc, List.take_append_of_le_length hle]
  · have hlen : (p ++ [x]).length = m + 1 := by simp [hplen]
    have htake : (p ++ [x]).take (m + 1) = p ++ [x] := List.take_of_length_le (by omega)
    have hdrop : (p ++ [x]).drop (m - c) = p.drop (m - c) ++ [x] :=
      List.drop_append_of_le_length (by omega)
    simp only [Fin.val_last, htake, hdrop]

private theorem prefixCost_ofFn_eq {n c : ℕ} {α : Type*} [AddCommMonoid α]
    {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) (σ : Equiv.Perm (Fin n)) :
    prefixCost loc le_rfl (List.ofFn σ) = f σ := by
  rw [loc.sum_eq σ]
  unfold prefixCost
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  rw [localWindow_eq_subperm, subperm_eq_ofFn σ (Nat.sub_le r.val c) r.isLt]
  apply List.ext_getElem
  · simp
  · intro t ht _
    simp only [List.getElem_drop, List.getElem_take, List.getElem_ofFn]

private theorem list_dropLast_append_getLast {α : Type*} {w : List α} {x : α}
    (hlast : w.getLast? = some x) : w.dropLast ++ [x] = w := by
  have hne : w ≠ [] := by
    intro h
    rw [h] at hlast
    simp at hlast
  rw [List.getLast?_eq_some_getLast hne] at hlast
  cases hlast
  exact List.dropLast_append_getLast hne

private theorem drop_succ_eq_tail_drop {α : Type*} (l : List α) (k : ℕ) :
    l.drop (k + 1) = (l.drop k).drop 1 := by
  rw [List.drop_drop, Nat.add_comm]

private theorem drop_eq_cons_drop_succ {α : Type*} {l : List α} {k : ℕ} (hk : k < l.length) :
    l.drop k = l[k] :: l.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons hk]

/-- Pick a minimum-value element from a non-empty list (returning `none` iff the list is empty). -/
private def pickMinLocal {β α : Type*} [LinearOrder α] (val : β → α) : List β → Option β
  | [] => none
  | x :: xs =>
    match pickMinLocal val xs with
    | none => some x
    | some y => if val x ≤ val y then some x else some y

private theorem pickMinLocal_mem {β α : Type*} [LinearOrder α] (val : β → α) {l : List β} {x : β}
    (h : pickMinLocal val l = some x) : x ∈ l := by
  induction l with
  | nil => simp [pickMinLocal] at h
  | cons a xs ih =>
    simp only [pickMinLocal] at h
    cases hp : pickMinLocal val xs with
    | none =>
      rw [hp] at h
      cases h
      exact List.mem_cons_self
    | some y =>
      rw [hp] at h
      dsimp only at h
      split_ifs at h
      · cases h; exact List.mem_cons_self
      · cases h; exact List.mem_cons_of_mem a (ih hp)

private theorem pickMinLocal_exists_le {β α : Type*} [LinearOrder α] (val : β → α) {l : List β}
    {x : β} (hx : x ∈ l) : ∃ y, pickMinLocal val l = some y ∧ val y ≤ val x := by
  induction l generalizing x with
  | nil => cases hx
  | cons a xs ih =>
    simp only [pickMinLocal]
    cases hp : pickMinLocal val xs with
    | none =>
      dsimp only
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact ⟨x, rfl, le_rfl⟩
      · obtain ⟨b, hb, _⟩ := ih hxs
        rw [hp] at hb
        cases hb
    | some y =>
      dsimp only
      have hy_le : ∀ z ∈ xs, val y ≤ val z := fun z hz ↦ by
        obtain ⟨b, hb, hle⟩ := ih hz
        rw [hp] at hb
        cases hb
        exact hle
      split_ifs with hle
      · refine ⟨a, rfl, ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact le_rfl
        · exact hle.trans (hy_le x hxs)
      · refine ⟨y, rfl, ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact le_of_not_ge hle
        · exact hy_le x hxs

/-! ### Prefix Dynamic Programming Table and Optimality (`lem:presort_local`) -/

/-- Forward dynamic programming table for `k`-position-enhanced `c`-local minimization
(`lem:presort_local`). At prefix length `m ≤ n`, `dpLocalTable loc k m hm S w` computes an
optimal `k`-close prefix `p` with element set `S` and trailing window `w`, together with its
accumulated cost `prefixCost loc hm p`. -/
noncomputable def dpLocalTable {n c : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) (k : ℕ) :
    (m : ℕ) → m ≤ n → Finset (Fin n) → List (Fin n) → Option (List (Fin n) × α)
  | 0, _, S, w => if S = ∅ ∧ w = [] then some ([], 0) else none
  | m + 1, hm, S, w =>
    let prev := dpLocalTable loc k m (Nat.le_of_succ_le hm)
    let cands : List (List (Fin n) × α) :=
      (localPreds n k c m S w).toList.filterMap fun ⟨S₀, w₀, x⟩ ↦
        match prev S₀ w₀ with
        | some (p, cost) => some (p ++ [x], cost + loc.cost ⟨m, hm⟩ (w₀ ++ [x]))
        | none => none
    pickMinLocal Prod.snd cands

private theorem validPrefix_mem_localStates {n k c m : ℕ} {S : Finset (Fin n)} {w p : List (Fin n)}
    (hm : m ≤ n) (hS : S ∈ LSet n k m) (hv : ValidPrefix n k c m S w p) :
    (S, w) ∈ localStates n k c m := by
  obtain ⟨hnd, hto, hlen, hcl, hdrop⟩ := hv
  have _ := hm
  simp only [localStates, Finset.mem_filter, Finset.mem_product, localWindows]
  refine ⟨⟨hS, ?_⟩, ?_⟩
  · refine ⟨mem_kCloseLists.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [← hdrop, List.length_drop, hlen]; omega
    · intro t ht
      have hdrop_len : (p.drop (m - c)).length = min m c := by
        rw [List.length_drop, hlen]; omega
      have hidx : (m - c) + t < p.length := by
        rw [← hdrop] at ht
        rw [List.length_drop] at ht
        omega
      have hget : w[t] = p[(m - c) + t] := by
        subst hdrop
        exact List.getElem_drop
      rw [hget]
      have hpos := hcl ((m - c) + t) hidx
      simp only [posWindow, Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : m - min m c + t = (m - c) + t := by omega
      rwa [heq]
    · rw [← hdrop]
      exact hnd.drop
  · intro x hx
    rw [← hto]
    have hxmem : x ∈ w := List.mem_toFinset.mp hx
    rw [← hdrop] at hxmem
    exact List.mem_toFinset.mpr (List.mem_of_mem_drop hxmem)

private theorem validPrefix_ofFn_take {n k c : ℕ} {σ : Equiv.Perm (Fin n)} (hk : IsKClose k σ)
    {m : ℕ} (hm : m ≤ n) :
    ValidPrefix n k c m (leftSet σ m) ((List.ofFn σ).take m |>.drop (m - c))
      ((List.ofFn σ).take m) := by
  have hnd_all : (List.ofFn σ).Nodup := List.nodup_ofFn.mpr σ.injective
  have hlen : ((List.ofFn σ).take m).length = m := by simp [Nat.min_eq_left hm]
  refine ⟨hnd_all.take, ?_, hlen, ?_, rfl⟩
  · ext x
    rw [List.mem_toFinset, mem_leftSet]
    constructor
    · intro hx
      obtain ⟨t, ht, hxt⟩ := List.getElem_of_mem hx
      rw [List.getElem_take, List.getElem_ofFn] at hxt
      have hsymm : σ.symm x = ⟨t, by omega⟩ := (Equiv.symm_apply_eq σ).mpr hxt.symm
      rw [hsymm]
      dsimp only
      omega
    · intro hx
      have hlt : (σ.symm x).val < ((List.ofFn σ).take m).length := by omega
      have hget : ((List.ofFn σ).take m)[(σ.symm x).val]'hlt = x := by
        rw [List.getElem_take, List.getElem_ofFn]
        exact Equiv.apply_symm_apply σ x
      rw [← hget]
      exact List.getElem_mem hlt
  · intro t ht
    rw [List.getElem_take, List.getElem_ofFn]
    exact hk.apply ⟨t, by omega⟩

/-- **Correctness of `dpLocalTable`**: for every step `m ≤ n` and every valid state
`(S, w) ∈ localStates n k c m`, every returned `(p, cost)` is a valid `k`-close prefix for
`(m, S, w)` with `cost = prefixCost loc hm p`, and every valid `k`-close prefix `p'` for `(m, S, w)`
is matched or beaten by the returned cost (`lem:presort_local`). -/
theorem dpLocalTable_spec {n c : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n) (S : Finset (Fin n)) (w : List (Fin n)),
      (S, w) ∈ localStates n k c m →
      (∀ p cost, dpLocalTable loc k m hm S w = some (p, cost) →
        ValidPrefix n k c m S w p ∧ cost = prefixCost loc hm p) ∧
      (∀ p', ValidPrefix n k c m S w p' →
        ∃ p cost, dpLocalTable loc k m hm S w = some (p, cost) ∧
          cost ≤ prefixCost loc hm p') := by
  intro m
  induction m with
  | zero =>
    intro hm S w hst
    simp only [localStates, Finset.mem_filter, Finset.mem_product, mem_LSet, localWindows,
      Nat.min_eq_left (Nat.zero_le c), Nat.sub_zero, kCloseLists, Finset.mem_singleton] at hst
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hst.1.1.1
    have hw0 : w = [] := hst.1.2.1
    subst hS0; subst hw0
    constructor
    · intro p cost hres
      simp only [dpLocalTable, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      refine ⟨⟨List.nodup_nil, by simp, rfl, fun t ht ↦ by simp at ht, by simp⟩,
        (prefixCost_zero loc []).symm⟩
    · intro p' hp'
      have hp0 : p' = [] := List.eq_nil_of_length_eq_zero hp'.2.2.1
      subst hp0
      exact ⟨[], 0, by simp [dpLocalTable], by rw [prefixCost_zero]⟩
  | succ m ih =>
    intro hm S w hst
    have hm_le : m ≤ n := Nat.le_of_succ_le hm
    have hst' := hst
    simp only [localStates, Finset.mem_filter, Finset.mem_product, localWindows] at hst'
    obtain ⟨⟨hSL, hwK, hwNd⟩, hwSub⟩ := hst'
    obtain ⟨hwLen, hwPos⟩ := mem_kCloseLists.mp hwK
    have hpred_state : ∀ S₀ w₀ x, (S₀, w₀, x) ∈ localPreds n k c m S w →
        S₀ = S.erase x ∧ x ∈ S ∧ x ∈ posWindow n k m ∧
        (S₀, w₀) ∈ localStates n k c m ∧
        ((c = 0 ∧ w = [] ∧ w₀ = []) ∨
         (0 < c ∧ m < c ∧ w = w₀ ++ [x]) ∨
         (0 < c ∧ c ≤ m ∧ ∃ y, w₀ = y :: w.dropLast ∧ w = w.dropLast ++ [x])) := by
      intro S₀ w₀ x hmem
      unfold localPreds at hmem
      split_ifs at hmem with hc hmc
      · rw [Finset.mem_image] at hmem
        obtain ⟨x', hx', heq⟩ := hmem
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        simp only [Finset.mem_filter, Finset.mem_inter] at hx'
        obtain ⟨⟨hxS, hxPos⟩, hS₀L⟩ := hx'
        have hw_nil : w = [] := List.eq_nil_of_length_eq_zero (by rw [hwLen, hc]; simp)
        refine ⟨rfl, hxS, hxPos, ?_, Or.inl ⟨hc, hw_nil, rfl⟩⟩
        simp only [localStates, Finset.mem_filter, Finset.mem_product, localWindows, hc,
          Nat.min_zero, kCloseLists, Finset.mem_singleton]
        exact ⟨⟨hS₀L, trivial, List.nodup_nil⟩, by simp⟩
      · cases hlast : w.getLast? with
        | none => rw [hlast] at hmem; simp at hmem
        | some x' =>
          rw [hlast] at hmem
          dsimp only at hmem
          split_ifs at hmem with hcond
          · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
            obtain ⟨rfl, rfl, rfl⟩ := hmem
            obtain ⟨hxS, hxPos, hS₀L⟩ := hcond
            have hw_eq : w.dropLast ++ [x] = w := list_dropLast_append_getLast hlast
            have hwlen_eq : w.length = m + 1 := by rw [hwLen]; omega
            have hdl_len : w.dropLast.length = m := by rw [List.length_dropLast, hwlen_eq]; omega
            have hdl_sub : w.dropLast.toFinset ⊆ S.erase x := by
              intro z hz
              have hz_dl : z ∈ w.dropLast := List.mem_toFinset.mp hz
              have hz_w : z ∈ w := by rw [← hw_eq]; exact List.mem_append_left _ hz_dl
              have hzx : z ≠ x := by
                intro hzx
                subst hzx
                have hnd_app : (w.dropLast ++ [z]).Nodup := hw_eq.symm ▸ hwNd
                rw [List.nodup_append] at hnd_app
                exact hnd_app.2.2 z hz_dl z (List.mem_singleton_self z) rfl
              exact Finset.mem_erase.mpr ⟨hzx, hwSub (List.mem_toFinset.mpr hz_w)⟩
            have hdl_k : w.dropLast ∈ kCloseLists n k (m - min m c) (min m c) := by
              rw [mem_kCloseLists]
              refine ⟨by omega, fun t ht ↦ ?_⟩
              have ht_w : t < w.length := by omega
              have hget : w.dropLast[t] = w[t] := List.getElem_dropLast ht
              rw [hget]
              have hpt := hwPos t ht_w
              have hidx : m - min m c + t = (m + 1) - min (m + 1) c + t := by omega
              rwa [hidx]
            have hdl_nd : w.dropLast.Nodup := by
              have hnd_app : (w.dropLast ++ [x]).Nodup := hw_eq.symm ▸ hwNd
              exact (List.nodup_append.mp hnd_app).1
            refine ⟨rfl, hxS, hxPos, ?_, Or.inr (Or.inl ⟨by omega, hmc, hw_eq.symm⟩)⟩
            simp only [localStates, Finset.mem_filter, Finset.mem_product, localWindows]
            exact ⟨⟨hS₀L, hdl_k, hdl_nd⟩, hdl_sub⟩
          · simp at hmem
      · cases hlast : w.getLast? with
        | none => rw [hlast] at hmem; simp at hmem
        | some x' =>
          rw [hlast] at hmem
          dsimp only at hmem
          split_ifs at hmem with hcond
          · rw [Finset.mem_image] at hmem
            obtain ⟨y, hy, heq⟩ := hmem
            simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl, hxx⟩ := heq
            subst x'
            obtain ⟨hxS, hxPos, hS₀L⟩ := hcond
            simp only [Finset.mem_filter, Finset.mem_inter] at hy
            obtain ⟨⟨hyS₀, hyPos⟩, hynot⟩ := hy
            have hw_eq : w.dropLast ++ [x] = w := list_dropLast_append_getLast hlast
            have hwlen_eq : w.length = c := by rw [hwLen]; omega
            have hdl_len : w.dropLast.length = c - 1 := by
              rw [List.length_dropLast, hwlen_eq]
            have hdl_nd : w.dropLast.Nodup := by
              have hnd_app : (w.dropLast ++ [x]).Nodup := hw_eq.symm ▸ hwNd
              exact (List.nodup_append.mp hnd_app).1
            have hyw_nd : (y :: w.dropLast).Nodup := List.nodup_cons.mpr ⟨hynot, hdl_nd⟩
            have hyw_sub : (y :: w.dropLast).toFinset ⊆ S.erase x := by
              intro z hz
              rw [List.mem_toFinset, List.mem_cons] at hz
              rcases hz with rfl | hz_dl
              · exact hyS₀
              · have hz_w : z ∈ w := by rw [← hw_eq]; exact List.mem_append_left _ hz_dl
                have hzx : z ≠ x := by
                  intro hzx
                  have hnd_app : (w.dropLast ++ [x]).Nodup := hw_eq.symm ▸ hwNd
                  rw [List.nodup_append] at hnd_app
                  exact hnd_app.2.2 z hz_dl x (List.mem_singleton_self x) hzx
                exact Finset.mem_erase.mpr ⟨hzx, hwSub (List.mem_toFinset.mpr hz_w)⟩
            have hyw_k : y :: w.dropLast ∈ kCloseLists n k (m - min m c) (min m c) := by
              rw [mem_kCloseLists]
              refine ⟨by simp [hdl_len]; omega, fun t ht ↦ ?_⟩
              cases t with
              | zero =>
                have hidx : m - min m c + 0 = m - c := by omega
                simpa [hidx] using hyPos
              | succ t' =>
                simp only [List.length_cons] at ht
                have ht'_dl : t' < w.dropLast.length := by omega
                have ht'_w : t' < w.length := by omega
                have hget : (y :: w.dropLast)[t' + 1] = w[t'] := by
                  simp only [List.getElem_cons_succ, List.getElem_dropLast ht'_dl]
                rw [hget]
                have hpt := hwPos t' ht'_w
                have hidx : m - min m c + (t' + 1) = (m + 1) - min (m + 1) c + t' := by omega
                rwa [hidx]
            refine ⟨rfl, hxS, hxPos, ?_,
              Or.inr (Or.inr ⟨by omega, by omega, y, rfl, hw_eq.symm⟩)⟩
            simp only [localStates, Finset.mem_filter, Finset.mem_product, localWindows]
            exact ⟨⟨hS₀L, hyw_k, hyw_nd⟩, hyw_sub⟩
          · simp at hmem
    constructor
    · intro p cost hres
      unfold dpLocalTable at hres
      have hmem := pickMinLocal_mem Prod.snd hres
      rw [List.mem_filterMap] at hmem
      obtain ⟨⟨S₀, w₀, x⟩, hpredL, hmatch⟩ := hmem
      have hpred : (S₀, w₀, x) ∈ localPreds n k c m S w := Finset.mem_toList.mp hpredL
      obtain ⟨hS₀_eq, hxS, hxPos, hst₀, hcase⟩ := hpred_state S₀ w₀ x hpred
      dsimp only at hmatch
      cases hprev : dpLocalTable loc k m hm_le S₀ w₀ with
      | none => rw [hprev] at hmatch; cases hmatch
      | some q =>
        rw [hprev] at hmatch
        dsimp only at hmatch
        cases hmatch
        obtain ⟨hv₀, hcost₀⟩ := (ih hm_le S₀ w₀ hst₀).1 q.1 q.2 hprev
        obtain ⟨hnd₀, hto₀, hlen₀, hcl₀, hdrop₀⟩ := hv₀
        have hxnot₀ : x ∉ q.1 := by
          intro hxq
          have hxS₀ : x ∈ S₀ := hto₀ ▸ List.mem_toFinset.mpr hxq
          rw [hS₀_eq] at hxS₀
          exact (Finset.mem_erase.mp hxS₀).1 rfl
        have hnd' : (q.1 ++ [x]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd₀, List.nodup_singleton x, fun a ha b hb hab ↦ ?_⟩
          rw [List.mem_singleton.mp hb] at hab
          exact hxnot₀ (hab ▸ ha)
        have hto' : (q.1 ++ [x]).toFinset = S := by
          rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, hto₀, hS₀_eq]
          ext z
          simp only [Finset.mem_union, Finset.mem_erase]
          by_cases hzx : z = x
          · subst hzx; simp [hxS]
          · simp [hzx]
        have hlen' : (q.1 ++ [x]).length = m + 1 := by simp [hlen₀]
        have hcl' : ∀ (t : ℕ) (ht : t < (q.1 ++ [x]).length),
            Int.natAbs (((q.1 ++ [x])[t].val : ℤ) - (t : ℤ)) ≤ k := by
          intro t ht
          by_cases htm : t < q.1.length
          · rw [List.getElem_append_left htm]
            exact hcl₀ t htm
          · have ht_eq : t = m := by omega
            subst t
            have hge : q.1.length ≤ m := by omega
            simp only [List.getElem_append_right hge, hlen₀, Nat.sub_self, List.getElem_singleton]
            simp only [posWindow, Finset.mem_filter, Finset.mem_univ, true_and] at hxPos
            exact hxPos
        have hdrop' : (q.1 ++ [x]).drop (m + 1 - c) = w := by
          rcases hcase with ⟨rfl, hw_nil, _⟩ | ⟨hcpos, hmc, hw_eq⟩ | ⟨hcpos, hcm, y, hw₀_eq, hw_eq⟩
          · rw [hw_nil, Nat.sub_zero, List.drop_eq_nil_of_le (by omega)]
          · have hsub0 : m + 1 - c = 0 := by omega
            have hm0 : m - c = 0 := by omega
            rw [hsub0, List.drop_zero, hw_eq]
            rw [hm0, List.drop_zero] at hdrop₀
            rw [hdrop₀]
          · have hsub : m + 1 - c = (m - c) + 1 := by omega
            rw [hsub, drop_succ_eq_tail_drop, List.drop_append_of_le_length (by omega), hdrop₀,
              hw₀_eq, List.cons_append, List.drop_succ_cons, List.drop_zero, ← hw_eq]
        refine ⟨⟨hnd', hto', hlen', hcl', hdrop'⟩, ?_⟩
        rw [hcost₀, prefixCost_append_singleton loc hm hlen₀ x, hdrop₀]
    · intro p' hv'
      obtain ⟨hnd', hto', hlen', hcl', hdrop'⟩ := hv'
      have hp'_ne : p' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'
      set p₀ := p'.dropLast
      set x := p'.getLast hp'_ne
      have hp'_eq : p₀ ++ [x] = p' := List.dropLast_append_getLast hp'_ne
      have hp₀_len : p₀.length = m := by
        simp only [p₀, List.length_dropLast, hlen']; omega
      have hnd_app : (p₀ ++ [x]).Nodup := hp'_eq.symm ▸ hnd'
      have hp₀_nd : p₀.Nodup := (List.nodup_append.mp hnd_app).1
      have hxnot₀ : x ∉ p₀ := fun hxp ↦
        (List.nodup_append.mp hnd_app).2.2 x hxp x (List.mem_singleton_self x) rfl
      have hxS : x ∈ S := hto' ▸ List.mem_toFinset.mpr (List.getLast_mem hp'_ne)
      set S₀ := S.erase x
      have hp₀_to : p₀.toFinset = S₀ := by
        ext z
        simp only [S₀, Finset.mem_erase, List.mem_toFinset]
        rw [← hto', ← hp'_eq, List.mem_toFinset, List.mem_append, List.mem_singleton]
        constructor
        · intro hz; exact ⟨fun hzx ↦ hxnot₀ (hzx ▸ hz), Or.inl hz⟩
        · rintro ⟨hzx, hz | rfl⟩
          · exact hz
          · exact absurd rfl hzx
      have hp₀_cl : ∀ (t : ℕ) (ht : t < p₀.length),
          Int.natAbs ((p₀[t].val : ℤ) - (t : ℤ)) ≤ k := by
        intro t ht
        have ht' : t < p'.length := by omega
        have hget : p₀[t] = p'[t] := List.getElem_dropLast ht
        rw [hget]
        exact hcl' t ht'
      have hxPos : x ∈ posWindow n k m := by
        simp only [posWindow, Finset.mem_filter, Finset.mem_univ, true_and]
        have hget : p'[m]'(by omega) = x := by
          have : (p₀ ++ [x])[m]'(by simp [hp₀_len]) = x := by
            simp [hp₀_len]
          simpa only [hp'_eq] using this
        rw [← hget]
        exact hcl' m (by omega)
      have hS₀L : S₀ ∈ LSet n k m := by
        rw [mem_LSet] at hSL ⊢
        refine ⟨by rw [Finset.card_erase_of_mem hxS, hSL.1]; omega, ?_, ?_⟩
        · intro z hz
          have hzS : z ∈ S := hSL.2.1 z (by omega)
          have hzx : z ≠ x := by
            intro hzx
            subst hzx
            simp only [posWindow, Finset.mem_filter, Finset.mem_univ, true_and] at hxPos
            omega
          exact Finset.mem_erase.mpr ⟨hzx, hzS⟩
        · intro z hz
          have hz_p : z ∈ p₀ := List.mem_toFinset.mp (hp₀_to.symm ▸ hz)
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hz_p
          have hclt := hp₀_cl t ht
          omega
      set w₀ := p₀.drop (m - c)
      have hv₀ : ValidPrefix n k c m S₀ w₀ p₀ := ⟨hp₀_nd, hp₀_to, hp₀_len, hp₀_cl, rfl⟩
      have hst₀ : (S₀, w₀) ∈ localStates n k c m := validPrefix_mem_localStates hm_le hS₀L hv₀
      have hpred : (S₀, w₀, x) ∈ localPreds n k c m S w := by
        unfold localPreds
        split_ifs with hc hmc
        · have hw₀_nil : w₀ = [] := by
            simp only [w₀, hc, Nat.sub_zero]
            exact List.drop_eq_nil_of_le (by omega)
          rw [hw₀_nil, Finset.mem_image]
          refine ⟨x, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨⟨hxS, hxPos⟩, hS₀L⟩
        · have hw_eq : w = p' := by
            have h0 : m + 1 - c = 0 := by omega
            rw [← hdrop', h0, List.drop_zero]
          have hlast : w.getLast? = some x := by
            rw [hw_eq, List.getLast?_eq_some_getLast hp'_ne]
          have hdl : w.dropLast = w₀ := by
            have h0 : m - c = 0 := by omega
            simp only [w₀, h0, List.drop_zero, hw_eq, p₀]
          rw [hlast]
          dsimp only
          have hS₀L' : S.erase x ∈ LSet n k m := hS₀L
          simp only [hxS, hxPos, hS₀L', and_self, ↓reduceIte, Finset.mem_singleton, hdl]
          rfl
        · have hsub : m + 1 - c = (m - c) + 1 := by omega
          have hcm : c ≤ m := by omega
          have hmc_lt : m - c < p₀.length := by omega
          have hdrop_app : w = p₀.drop ((m - c) + 1) ++ [x] := by
            rw [← hdrop', ← hp'_eq, hsub, List.drop_append_of_le_length (by omega)]
          have hlast : w.getLast? = some x := by
            rw [hdrop_app, List.getLast?_concat]
          have hdl : w.dropLast = p₀.drop ((m - c) + 1) := by
            rw [hdrop_app, List.dropLast_concat]
          set y := p₀[m - c]'hmc_lt
          have hw₀_cons : w₀ = y :: w.dropLast := by
            rw [hdl]
            exact drop_eq_cons_drop_succ hmc_lt
          have hyS₀ : y ∈ S₀ := hp₀_to ▸ List.mem_toFinset.mpr (List.getElem_mem hmc_lt)
          have hyPos : y ∈ posWindow n k (m - c) := by
            simp only [posWindow, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hp₀_cl (m - c) hmc_lt
          have hynot : y ∉ w.dropLast := by
            have hnd_drop : (p₀.drop (m - c)).Nodup := hp₀_nd.drop
            rw [show p₀.drop (m - c) = y :: w.dropLast from hw₀_cons, List.nodup_cons] at hnd_drop
            exact hnd_drop.1
          rw [hlast]
          dsimp only
          have hS₀L' : S.erase x ∈ LSet n k m := hS₀L
          simp only [hxS, hxPos, hS₀L', and_self, ↓reduceIte, Finset.mem_image]
          refine ⟨y, ?_, by rw [hw₀_cons]⟩
          simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨⟨hyS₀, hyPos⟩, hynot⟩
      obtain ⟨p₁, c₁, hprev, hle₁⟩ := (ih hm_le S₀ w₀ hst₀).2 p₀ hv₀
      have hcand_mem : (p₁ ++ [x], c₁ + loc.cost ⟨m, hm⟩ (w₀ ++ [x])) ∈
          (localPreds n k c m S w).toList.filterMap (fun ⟨S₀, w₀, x⟩ ↦
            match dpLocalTable loc k m hm_le S₀ w₀ with
            | some (p, cost) => some (p ++ [x], cost + loc.cost ⟨m, hm⟩ (w₀ ++ [x]))
            | none => none) := by
        rw [List.mem_filterMap]
        refine ⟨(S₀, w₀, x), Finset.mem_toList.mpr hpred, ?_⟩
        dsimp only
        rw [hprev]
      obtain ⟨⟨p, cost⟩, hres, hle⟩ := pickMinLocal_exists_le Prod.snd hcand_mem
      refine ⟨p, cost, hres, ?_⟩
      calc cost ≤ c₁ + loc.cost ⟨m, hm⟩ (w₀ ++ [x]) := hle
        _ ≤ prefixCost loc hm_le p₀ + loc.cost ⟨m, hm⟩ (w₀ ++ [x]) := add_le_add hle₁ le_rfl
        _ = prefixCost loc hm (p₀ ++ [x]) :=
            (prefixCost_append_singleton loc hm hp₀_len x).symm
        _ = prefixCost loc hm p' := by rw [hp'_eq]

/-- Convert a valid full-length `k`-close prefix `p` into a permutation `Equiv.Perm (Fin n)`. -/
private noncomputable def permOfValidPrefix {n k c : ℕ} {w p : List (Fin n)}
    (hv : ValidPrefix n k c n Finset.univ w p) : Equiv.Perm (Fin n) :=
  let hlen : p.length = n := hv.2.2.1
  let f : Fin n → Fin n := fun t ↦ p[t.val]'(by omega)
  have hfinj : Function.Injective f := fun a b hab ↦ by
    have h1 := (List.nodup_iff_injective_getElem.mp hv.1)
      (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab
    exact Fin.ext (congrArg (fun x : Fin p.length ↦ x.val) h1)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)

private theorem ofFn_permOfValidPrefix {n k c : ℕ} {w p : List (Fin n)}
    (hv : ValidPrefix n k c n Finset.univ w p) :
    List.ofFn (permOfValidPrefix hv) = p := by
  have hlen : p.length = n := hv.2.2.1
  apply List.ext_getElem (by simp [hlen])
  intro t ht _
  simp [permOfValidPrefix]

private theorem isKClose_permOfValidPrefix {n k c : ℕ} {w p : List (Fin n)}
    (hv : ValidPrefix n k c n Finset.univ w p) :
    IsKClose k (permOfValidPrefix hv) := by
  rw [isKClose_iff]
  intro i
  have hlen : p.length = n := hv.2.2.1
  have hcl := hv.2.2.2.1 i.val (by omega)
  simpa [permOfValidPrefix] using hcl

private theorem univ_mem_LSet (n k : ℕ) : (Finset.univ : Finset (Fin n)) ∈ LSet n k n := by
  rw [mem_LSet]
  refine ⟨by simp, fun _ _ ↦ Finset.mem_univ _, fun x _ ↦ ?_⟩
  have := x.isLt
  omega

/-- Root-level candidate list across all feasible final trailing windows `w`. -/
private noncomputable def dpLocalRootCands {n c : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) (k : ℕ) : List (List (Fin n) × α) :=
  (localWindows n k c n).toList.filterMap fun w ↦
    dpLocalTable loc k n le_rfl Finset.univ w

/-- **Dynamic programming solver for `k`-position-enhanced `c`-local minimization problems**
(`lem:presort_local`, `arXiv:2502.00841` Section 4). -/
noncomputable def dpLocalMin {n c : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) (k : ℕ) :
    Equiv.Perm (Fin n) :=
  match h : pickMinLocal Prod.snd (dpLocalRootCands loc k) with
  | some (p, cost) =>
    have hmem := pickMinLocal_mem Prod.snd h
    have hex : ∃ w ∈ localWindows n k c n,
        dpLocalTable loc k n le_rfl Finset.univ w = some (p, cost) := by
      unfold dpLocalRootCands at hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨w, hwL, hres⟩ := hmem
      exact ⟨w, Finset.mem_toList.mp hwL, hres⟩
    let w := Classical.choose hex
    have hw_spec := Classical.choose_spec hex
    have hst : (Finset.univ, w) ∈ localStates n k c n := by
      simp only [localStates, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨univ_mem_LSet n k, hw_spec.1⟩, Finset.subset_univ _⟩
    have hv := ((dpLocalTable_spec loc k n le_rfl Finset.univ w hst).1 p cost hw_spec.2).1
    permOfValidPrefix hv
  | none => 1

/-- `dpLocalMin loc k` always returns a `k`-close permutation. -/
theorem dpLocalMin_isKClose {n c : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) (k : ℕ) :
    IsKClose k (dpLocalMin loc k) := by
  unfold dpLocalMin
  split
  · exact isKClose_permOfValidPrefix _
  · exact isKClose_one k

/-- `dpLocalMin loc k` achieves the exact minimum of `f` over all `k`-close permutations. -/
theorem dpLocalMin_le_of_isKClose {n c : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) (k : ℕ)
    {σ : Equiv.Perm (Fin n)} (hk : IsKClose k σ) :
    f (dpLocalMin loc k) ≤ f σ := by
  have hleft_n : leftSet σ n = Finset.univ := by
    ext x
    simp only [mem_leftSet, Finset.mem_univ, iff_true]
    exact (σ.symm x).isLt
  have htake_n : (List.ofFn σ).take n = List.ofFn σ := by simp
  set wσ := (List.ofFn σ).drop (n - c)
  have hvσ : ValidPrefix n k c n Finset.univ wσ (List.ofFn σ) := by
    have h := validPrefix_ofFn_take (c := c) hk le_rfl
    rwa [hleft_n, htake_n] at h
  have hstσ : (Finset.univ, wσ) ∈ localStates n k c n :=
    validPrefix_mem_localStates le_rfl (univ_mem_LSet n k) hvσ
  obtain ⟨pσ, cσ, htabσ, hleσ⟩ := (dpLocalTable_spec loc k n le_rfl Finset.univ wσ hstσ).2
    (List.ofFn σ) hvσ
  have hwσ_mem : wσ ∈ localWindows n k c n := by
    simp only [localStates, Finset.mem_filter, Finset.mem_product] at hstσ
    exact hstσ.1.2
  have hcand_mem : (pσ, cσ) ∈ dpLocalRootCands loc k := by
    unfold dpLocalRootCands
    rw [List.mem_filterMap]
    exact ⟨wσ, Finset.mem_toList.mpr hwσ_mem, htabσ⟩
  obtain ⟨⟨p, cost⟩, hpick, hle_pick⟩ := pickMinLocal_exists_le Prod.snd hcand_mem
  have hmem := pickMinLocal_mem Prod.snd hpick
  have hex : ∃ w ∈ localWindows n k c n,
      dpLocalTable loc k n le_rfl Finset.univ w = some (p, cost) := by
    unfold dpLocalRootCands at hmem
    rw [List.mem_filterMap] at hmem
    obtain ⟨w, hwL, hres⟩ := hmem
    exact ⟨w, Finset.mem_toList.mp hwL, hres⟩
  have hdef : ∃ (w : List (Fin n)) (hv : ValidPrefix n k c n Finset.univ w p),
      dpLocalMin loc k = permOfValidPrefix hv ∧ cost = prefixCost loc le_rfl p := by
    let w := Classical.choose hex
    have hw_spec := Classical.choose_spec hex
    have hst : (Finset.univ, w) ∈ localStates n k c n := by
      simp only [localStates, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨univ_mem_LSet n k, hw_spec.1⟩, Finset.subset_univ _⟩
    have hspec := (dpLocalTable_spec loc k n le_rfl Finset.univ w hst).1 p cost hw_spec.2
    refine ⟨w, hspec.1, ?_, hspec.2⟩
    unfold dpLocalMin
    split
    next p' c' h' =>
      rw [hpick] at h'
      cases h'
      rfl
    next h' =>
      rw [hpick] at h'
      cases h'
  obtain ⟨w, hv, hdef_eq, hcost_eq⟩ := hdef
  calc f (dpLocalMin loc k)
      = f (permOfValidPrefix hv) := by rw [hdef_eq]
    _ = prefixCost loc le_rfl (List.ofFn (permOfValidPrefix hv)) := (prefixCost_ofFn_eq loc _).symm
    _ = prefixCost loc le_rfl p := by rw [ofFn_permOfValidPrefix hv]
    _ = cost := hcost_eq.symm
    _ ≤ cσ := hle_pick
    _ ≤ prefixCost loc le_rfl (List.ofFn σ) := hleσ
    _ = f σ := prefixCost_ofFn_eq loc σ

/-- **Lemma 3 (`lem:presort_local`, minimization)**: if a `c`-local minimization problem `f` is
`k`-position enhanced, then `dpLocalMin loc k` returns a global minimizer of `f`. -/
theorem dpLocalMin_optimal {n c : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) (k : ℕ)
    (hpe : IsKPositionEnhancedMin f k) : IsOptimalMin f (dpLocalMin loc k) := by
  obtain ⟨σStar, hopt, hk⟩ := isKPositionEnhancedMin_iff.mp hpe
  rw [isOptimalMin_iff]
  intro τ
  exact (dpLocalMin_le_of_isKClose loc k hk).trans (hopt.le τ)

/-- **Dynamic programming solver for `k`-position-enhanced `c`-local maximization problems**
(`lem:presort_local`, obtained by dualizing `dpLocalMin`). -/
noncomputable def dpLocalMax {n c : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) (k : ℕ) :
    Equiv.Perm (Fin n) :=
  dpLocalMin loc.toDual k

/-- `dpLocalMax loc k` always returns a `k`-close permutation. -/
theorem dpLocalMax_isKClose {n c : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) (k : ℕ) :
    IsKClose k (dpLocalMax loc k) :=
  dpLocalMin_isKClose loc.toDual k

/-- `dpLocalMax loc k` achieves the exact maximum of `f` over all `k`-close permutations. -/
theorem dpLocalMax_ge_of_isKClose {n c : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) (k : ℕ)
    {σ : Equiv.Perm (Fin n)} (hk : IsKClose k σ) :
    f σ ≤ f (dpLocalMax loc k) :=
  dpLocalMin_le_of_isKClose loc.toDual k hk

/-- **Lemma 3 (`lem:presort_local`, maximization)**: if a `c`-local maximization problem `f` is
`k`-position enhanced, then `dpLocalMax loc k` returns a global maximizer of `f`. -/
theorem dpLocalMax_optimal {n c : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) (k : ℕ)
    (hpe : IsKPositionEnhancedMax f k) : IsOptimalMax f (dpLocalMax loc k) := by
  obtain ⟨σStar, hopt, hk⟩ := isKPositionEnhancedMax_iff.mp hpe
  rw [isOptimalMax_iff]
  intro τ
  exact (hopt.ge τ).trans (dpLocalMax_ge_of_isKClose loc k hk)

/-! ### Exact DP Transition-Count Bounds (`lem:presort_local`) -/

/-- Exact total number of DP predecessor transitions evaluated across steps `0 .. n - 1`. -/
def dpLocalWork (n k c : ℕ) : ℕ :=
  ∑ m ∈ Finset.range n, ∑ st ∈ localStates n k c (m + 1), (localPreds n k c m st.1 st.2).card

/-- **Running time bound of `lem:presort_local`**: total DP transitions are at most
`n * 2^(2k) * (2k + 1)^(c + 1)`. -/
theorem dpLocalWork_le (n k c : ℕ) :
    dpLocalWork n k c ≤ n * 2 ^ (2 * k) * (2 * k + 1) ^ (c + 1) := by
  unfold dpLocalWork
  calc ∑ m ∈ Finset.range n,
          ∑ st ∈ localStates n k c (m + 1), (localPreds n k c m st.1 st.2).card
      ≤ ∑ m ∈ Finset.range n,
          ∑ _st ∈ localStates n k c (m + 1), (2 * k + 1) := by
        refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun st _ ↦ ?_
        exact card_localPreds_le n k c m st.1 st.2
    _ = ∑ m ∈ Finset.range n, (localStates n k c (m + 1)).card * (2 * k + 1) := by
        simp
    _ ≤ ∑ _m ∈ Finset.range n, (2 ^ (2 * k) * (2 * k + 1) ^ c) * (2 * k + 1) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        exact Nat.mul_le_mul_right _ (card_localStates_le n k c (m + 1))
    _ = n * 2 ^ (2 * k) * (2 * k + 1) ^ (c + 1) := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
        rw [pow_succ]
        ring

/-- When `k ≤ d * Nat.log 2 n` (`n ≥ 1`), the total `c`-local DP transition count is polynomial in
`n`: `dpLocalWork n k c ≤ (2 * d + 1)^(c + 1) * n^(2 * d + c + 2)`. -/
theorem dpLocalWork_poly_of_log {n k c d : ℕ} (hn : 1 ≤ n) (hk : k ≤ d * Nat.log 2 n) :
    dpLocalWork n k c ≤ (2 * d + 1) ^ (c + 1) * n ^ (2 * d + c + 2) := by
  have hlog_le : Nat.log 2 n ≤ n := le_of_lt (Nat.log_lt_self 2 (by omega))
  have hpow2 : 2 ^ (2 * k) ≤ n ^ (2 * d) := by
    calc 2 ^ (2 * k) ≤ 2 ^ (2 * (d * Nat.log 2 n)) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 hk)
      _ = (2 ^ Nat.log 2 n) ^ (2 * d) := by rw [← pow_mul]; congr 1; ring
      _ ≤ n ^ (2 * d) := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) (2 * d)
  have hlin : 2 * k + 1 ≤ (2 * d + 1) * n := by
    have hk_le : k ≤ d * n := hk.trans (Nat.mul_le_mul_left d hlog_le)
    nlinarith
  have hpowk : (2 * k + 1) ^ (c + 1) ≤ (2 * d + 1) ^ (c + 1) * n ^ (c + 1) := by
    calc (2 * k + 1) ^ (c + 1) ≤ ((2 * d + 1) * n) ^ (c + 1) := Nat.pow_le_pow_left hlin _
      _ = (2 * d + 1) ^ (c + 1) * n ^ (c + 1) := mul_pow _ _ _
  calc dpLocalWork n k c
      ≤ n * 2 ^ (2 * k) * (2 * k + 1) ^ (c + 1) := dpLocalWork_le n k c
    _ ≤ n * n ^ (2 * d) * ((2 * d + 1) ^ (c + 1) * n ^ (c + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left n hpow2) hpowk
    _ = (2 * d + 1) ^ (c + 1) * (n * n ^ (2 * d) * n ^ (c + 1)) := by ring
    _ = (2 * d + 1) ^ (c + 1) * n ^ (2 * d + c + 2) := by
        congr 1
        rw [← pow_succ', ← pow_add]
        congr 1
        omega

/-! ### Exact `k`-Position-Enhanced Solver for Cyclic TSP -/

/-- Candidate starting cities `u` feasible for a `k`-close tour (`u.val ≤ k`). -/
def cyclicTspStarts (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦ u.val ≤ k

/-- There are at most `k + 1` feasible starting cities for a `k`-close tour. -/
theorem card_cyclicTspStarts_le (n k : ℕ) : (cyclicTspStarts n k).card ≤ k + 1 := by
  have hinj : Set.InjOn (fun u : Fin n ↦ u.val) (cyclicTspStarts n k) :=
    fun _ _ _ _ h ↦ Fin.ext h
  have hsub : (cyclicTspStarts n k).image (fun u : Fin n ↦ u.val) ⊆ Finset.range (k + 1) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    simp only [cyclicTspStarts, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Finset.mem_range.mpr (by omega)
  calc (cyclicTspStarts n k).card
      = ((cyclicTspStarts n k).image (fun u : Fin n ↦ u.val)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (k + 1)).card := Finset.card_le_card hsub
    _ = k + 1 := Finset.card_range _

/-- Exact solver for `k`-position-enhanced cyclic TSP (`arXiv:2502.00841` Section 3.2): run the
`1`-local DP `dpLocalMin (cLocal_pinnedCyclicTsp hn d u) k` for each starting city `u ≤ k` and
return the best tour. -/
noncomputable def dpCyclicTspMin {n : ℕ} (hn : 0 < n) (d : Fin n → Fin n → ℕ) (k : ℕ) :
    Equiv.Perm (Fin n) :=
  let cands : List (Equiv.Perm (Fin n)) :=
    (cyclicTspStarts n k).toList.map fun u ↦ dpLocalMin (cLocal_pinnedCyclicTsp hn d u) k
  match pickMinLocal (cyclicTspObj d) cands with
  | some σ => σ
  | none => 1

/-- `dpCyclicTspMin` always returns a `k`-close tour. -/
theorem dpCyclicTspMin_isKClose {n : ℕ} (hn : 0 < n) (d : Fin n → Fin n → ℕ) (k : ℕ) :
    IsKClose k (dpCyclicTspMin hn d k) := by
  unfold dpCyclicTspMin
  dsimp only
  cases h : pickMinLocal (cyclicTspObj d)
      ((cyclicTspStarts n k).toList.map fun u ↦ dpLocalMin (cLocal_pinnedCyclicTsp hn d u) k) with
  | none => exact isKClose_one k
  | some σ =>
    have hmem := pickMinLocal_mem (cyclicTspObj d) h
    rw [List.mem_map] at hmem
    obtain ⟨u, _, rfl⟩ := hmem
    exact dpLocalMin_isKClose (cLocal_pinnedCyclicTsp hn d u) k

/-- `dpCyclicTspMin` achieves the exact minimum cyclic tour length over all `k`-close tours. -/
theorem dpCyclicTspMin_le_of_isKClose {n : ℕ} (hn : 0 < n) (d : Fin n → Fin n → ℕ) (k : ℕ)
    {σ : Equiv.Perm (Fin n)} (hk : IsKClose k σ) :
    cyclicTspObj d (dpCyclicTspMin hn d k) ≤ cyclicTspObj d σ := by
  set u := σ ⟨0, hn⟩
  have hu_le : u.val ≤ k := cyclicTsp_kClose_start_le hn hk
  have hu_mem : u ∈ cyclicTspStarts n k := by
    simp only [cyclicTspStarts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hu_le
  set σu := dpLocalMin (cLocal_pinnedCyclicTsp hn d u) k
  have hpin_le : pinnedCyclicTspObj hn d u σu ≤ pinnedCyclicTspObj hn d u σ :=
    dpLocalMin_le_of_isKClose (cLocal_pinnedCyclicTsp hn d u) k hk
  have hσ_val : pinnedCyclicTspObj hn d u σ = (cyclicTspObj d σ : WithTop ℕ) :=
    pinnedCyclicTspObj_eq_of_eq hn d rfl
  rw [hσ_val] at hpin_le
  have hσu_le : cyclicTspObj d σu ≤ cyclicTspObj d σ :=
    cyclicTspObj_le_of_pinnedCyclicTspObj_le hn d hpin_le
  have hcand_mem : σu ∈ (cyclicTspStarts n k).toList.map
      (fun v ↦ dpLocalMin (cLocal_pinnedCyclicTsp hn d v) k) :=
    List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu_mem, rfl⟩
  obtain ⟨τ, hpick, hle_pick⟩ := pickMinLocal_exists_le (cyclicTspObj d) hcand_mem
  have hdef : dpCyclicTspMin hn d k = τ := by
    unfold dpCyclicTspMin
    dsimp only
    rw [hpick]
  rw [hdef]
  exact hle_pick.trans hσu_le

/-- If cyclic TSP is `k`-position enhanced, then `dpCyclicTspMin` returns an optimal tour
(`arXiv:2502.00841` Section 3.2 + `lem:presort_local`). -/
theorem dpCyclicTspMin_optimal {n : ℕ} (hn : 0 < n) (d : Fin n → Fin n → ℕ) (k : ℕ)
    (hpe : IsKPositionEnhancedMin (cyclicTspObj d) k) :
    IsOptimalMin (cyclicTspObj d) (dpCyclicTspMin hn d k) := by
  obtain ⟨σStar, hopt, hk⟩ := isKPositionEnhancedMin_iff.mp hpe
  rw [isOptimalMin_iff]
  intro τ
  exact (dpCyclicTspMin_le_of_isKClose hn d k hk).trans (hopt.le τ)

end Papers.arxiv_2502_00841
