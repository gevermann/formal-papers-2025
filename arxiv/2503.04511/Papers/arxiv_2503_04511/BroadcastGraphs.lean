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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2503_04511.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Source-Oblivious Broadcast: Section 3 Broadcast Graphs (Theorem 1)

This module formalizes Section 3 (`Broadcast Graphs`) of Pierre Fraigniaud and
Hovhannes A. Harutyunyan, *Source-Oblivious Broadcast* (`arXiv:2503.04511`).

## Main definitions

* `Papers.arxiv_2503_04511.flipBit`: single-coordinate bit flip on `Fin m → Bool`.
* `Papers.arxiv_2503_04511.partialHypercubeSet`: the `n`-vertex subset of the
  `⌈log₂ n⌉`-dimensional hypercube formed by disjoint hypercubes corresponding to the
  binary representation of `n`.
* `Papers.arxiv_2503_04511.partialHypercubeGraph`: the induced subgraph of
  `PaperLib.SimpleGraph.hypercubeGraph (Nat.clog 2 n)` on `partialHypercubeSet n`.

## Main results

* `faBroadcastTime_hypercubeGraph`: `b_fa(Q_d) = d` for every `d ≥ 0`.
* `faBroadcastTime_partialHypercubeGraph`: `b_fa(G) = ⌈log₂ n⌉` for the Section 3
  `n`-vertex partial-hypercube graph `G` (for non-powers of 2).
* `exists_faBroadcastGraph` (Theorem 1): for every `n ≥ 1`, there
  exists an `n`-node broadcast graph in the fully-adaptive source-oblivious model
  (with maximum degree `≤ ⌈log₂ n⌉` and at most `n * ⌈log₂ n⌉ / 2` edges).
* `faBroadcastTime_completeGraph` (Theorem 1): for every `n ≥ 1`,
  `b_fa(K_n) = ⌈log₂ n⌉`.
-/

public section

namespace Papers.arxiv_2503_04511

section HypercubeSubcube

/-- Flip bit `i` of a Boolean bitstring `x : Fin m → Bool`. -/
def flipBit {m : ℕ} (x : Fin m → Bool) (i : Fin m) : Fin m → Bool :=
  Function.update x i (!x i)

@[simp]
theorem flipBit_same {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    flipBit x i i = !x i := by
  simp [flipBit]

theorem flipBit_ne {m : ℕ} (x : Fin m → Bool) {i j : Fin m} (h : j ≠ i) :
    flipBit x i j = x j := by
  simp [flipBit, h]

@[simp]
theorem flipBit_involutive {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    flipBit (flipBit x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [flipBit_ne, h]

theorem flipBit_injective {m : ℕ} (x : Fin m → Bool) :
    Function.Injective (flipBit x) := by
  intro i j hij
  by_contra hne
  have h1 := congrFun hij i
  rw [flipBit_same, flipBit_ne x hne] at h1
  cases hx : x i <;> simp [hx] at h1

theorem hypercubeGraph_adj_flipBit {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    (SimpleGraph.hypercubeGraph m).Adj x (flipBit x i) := by
  rw [SimpleGraph.hypercubeGraph_adj_iff_exists_update_not]
  exact ⟨i, rfl⟩

/-- **Hypercube Subcube Broadcast Lemma:** In any induced subgraph of `Q_m` on a vertex set `S`,
if `C ⊆ S` is closed under flipping coordinates in a duplicate-free list `dims`, every `x ∈ C`
has its universal list starting with `[flipBit x d | d ∈ dims]`, and an anchor `x₀ ∈ C` is
informed at round `t₀`, then every vertex `y ∈ C` agreeing with `x₀` outside `dims` is informed
by round `t₀ + dims.length`. -/
theorem hypercube_subcube_broadcast {m : ℕ} {S : Set (Fin m → Bool)}
    (L : UniversalListScheme ((SimpleGraph.hypercubeGraph m).induce S))
    (s : S) (C : Set S) (dims : List (Fin m)) (hnd : dims.Nodup)
    (hclosed : ∀ x ∈ C, ∀ d ∈ dims, ∃ y ∈ C, y.val = flipBit x.val d)
    (hpref : ∀ x ∈ C, ∃ pref rest, L.list x = pref ++ rest ∧
      pref.map Subtype.val = dims.map (flipBit x.val))
    {x₀ : S} {t₀ : ℕ} (hx₀ : x₀ ∈ L.informed s t₀) :
    ∀ y ∈ C, (∀ j : Fin m, j ∉ dims → y.val j = x₀.val j) →
      y ∈ L.informed s (t₀ + dims.length) := by
  have hstep : ∀ q : ℕ, q ≤ dims.length →
      ∀ y ∈ C, (∀ j : Fin m, j ∉ dims → y.val j = x₀.val j) →
        (∀ t : ℕ, (ht : t < dims.length) → q ≤ t → y.val (dims[t]) = x₀.val (dims[t])) →
        y ∈ L.informed s (t₀ + q) := by
    intro q
    induction q with
    | zero =>
      intro _ y _ hout hin
      have hyeq : y = x₀ := by
        apply Subtype.ext
        funext j
        by_cases hj : j ∈ dims
        · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hj
          exact hin t ht (Nat.zero_le t)
        · exact hout j hj
      exact hyeq ▸ hx₀
    | succ q ih =>
      intro hq y hyC hout hin
      have hqlt : q < dims.length := by omega
      let d : Fin m := dims[q]
      by_cases hyd : y.val d = x₀.val d
      · have hyq : y ∈ L.informed s (t₀ + q) := by
          refine ih (by omega) y hyC hout fun t ht hqt ↦ ?_
          by_cases htq : t = q
          · subst htq; exact hyd
          · exact hin t ht (by omega)
        exact L.informed_subset_succ s (t₀ + q) hyq
      · obtain ⟨z, hzC, hz_eq⟩ := hclosed y hyC d (List.getElem_mem hqlt)
        have hzd : z.val d = x₀.val d := by
          rw [hz_eq, flipBit_same]
          cases hy1 : y.val d <;> cases hx1 : x₀.val d <;> simp_all
        have hz_out : ∀ j : Fin m, j ∉ dims → z.val j = x₀.val j := by
          intro j hj
          have hjd : j ≠ d := fun h ↦ hj (h ▸ List.getElem_mem hqlt)
          rw [hz_eq, flipBit_ne _ hjd]
          exact hout j hj
        have hz_in : ∀ t : ℕ, (ht : t < dims.length) → q ≤ t →
            z.val (dims[t]) = x₀.val (dims[t]) := by
          intro t ht hqt
          by_cases htq : t = q
          · subst htq; exact hzd
          · have hne : dims[t] ≠ d := by
              intro heq
              have := (List.Nodup.getElem_inj_iff hnd).mp heq
              omega
            rw [hz_eq, flipBit_ne _ hne]
            exact hin t ht (by omega)
        have hz_inf : z ∈ L.informed s (t₀ + q) := ih (by omega) z hzC hz_out hz_in
        obtain ⟨pref, rest, hlist_z, hmap_z⟩ := hpref z hzC
        have hpref_len : pref.length = dims.length := by
          have := congrArg List.length hmap_z
          simpa using this
        have hqlt_p : q < pref.length := hpref_len ▸ hqlt
        have hpref_q : pref[q] = y := by
          apply Subtype.ext
          have h1 := congrArg (fun l ↦ l[q]?) hmap_z
          simp only [List.getElem?_map, List.getElem?_eq_getElem hqlt_p,
            List.getElem?_eq_getElem hqlt, Option.map_some, Option.some.injEq] at h1
          rw [h1, hz_eq, flipBit_involutive]
        have hpref_split : pref = pref.take q ++ pref[q] :: pref.drop (q + 1) := by
          have h1 := (List.take_append_drop q pref).symm
          have h2 : pref.drop q = pref[q] :: pref.drop (q + 1) := List.drop_eq_getElem_cons hqlt_p
          rw [h2] at h1
          exact h1
        have hlist_split : L.list z = pref.take q ++ [] ++ y :: (pref.drop (q + 1) ++ rest) := by
          rw [hlist_z, List.append_nil]
          conv_lhs => rw [hpref_split]
          rw [hpref_q, List.append_assoc, List.cons_append]
        have htake_inf : ∀ u ∈ pref.take q, u ∈ L.informed s (t₀ + q) := by
          intro u hu
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hu
          have htq : t < q := by
            rw [List.length_take] at ht
            omega
          have ht_len : t < dims.length := by omega
          have ht_p : t < pref.length := by omega
          have hu_val : (pref.take q)[t].val = flipBit z.val (dims[t]) := by
            rw [List.getElem_take]
            have h1 := congrArg (fun l ↦ l[t]?) hmap_z
            simp only [List.getElem?_map, List.getElem?_eq_getElem ht_p,
              List.getElem?_eq_getElem ht_len, Option.map_some, Option.some.injEq] at h1
            exact h1
          obtain ⟨u', hu'C, hu'_val⟩ := hclosed z hzC (dims[t]) (List.getElem_mem ht_len)
          have hu_eq : (pref.take q)[t] = u' := Subtype.ext (hu_val.trans hu'_val.symm)
          rw [hu_eq]
          refine ih (by omega) u' hu'C ?_ ?_
          · intro j hj
            have hjt : j ≠ dims[t] := fun h ↦ hj (h ▸ List.getElem_mem ht_len)
            rw [hu'_val, flipBit_ne _ hjt]
            exact hz_out j hj
          · intro t' ht' hqt'
            have hne : dims[t'] ≠ dims[t] := by
              intro heq
              have := (List.Nodup.getElem_inj_iff hnd).mp heq
              omega
            rw [hu'_val, flipBit_ne _ hne]
            exact hz_in t' ht' hqt'
        have hy_next := L.informed_of_prefix_mid s hlist_split hz_inf htake_inf
        simpa [Nat.add_assoc] using hy_next
  intro y hyC hout
  exact hstep dims.length le_rfl y hyC hout fun t ht hge ↦ absurd hge (not_le_of_gt ht)

/-- Universal list scheme on the hypercube `Q_d`: every vertex calls dimensions `0, ..., d - 1`
in order. -/
def hypercubeListScheme (d : ℕ) : UniversalListScheme (SimpleGraph.hypercubeGraph d) where
  list x := (List.finRange d).map (flipBit x)
  adj_of_mem x y hy := by
    rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
    exact hypercubeGraph_adj_flipBit x i
  nodup x := (List.nodup_finRange d).map (flipBit_injective x)

/-- The hypercube `Q_d` is a broadcast graph in the fully-adaptive source-oblivious model:
`b_fa(Q_d) = d` (Gholami–Harutyunyan 2022, recalled in Sections 3 and 4). -/
theorem faBroadcastTime_hypercubeGraph (d : ℕ) :
    faBroadcastTime (SimpleGraph.hypercubeGraph d) = (d : ℕ) := by
  have hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  refine le_antisymm ?_ ?_
  · let e : SimpleGraph.hypercubeGraph d ≃g
        (SimpleGraph.hypercubeGraph d).induce (Set.univ : Set (Fin d → Bool)) :=
      { toFun := fun x ↦ ⟨x, trivial⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by intro _ _; rfl }
    rw [← faBroadcastTime_congr e]
    let L := (hypercubeListScheme d).mapIso e
    refine faBroadcastTime_le_of_scheme L fun s ↦ ?_
    ext y
    simp only [Set.mem_univ, iff_true]
    have hres := hypercube_subcube_broadcast L s Set.univ (List.finRange d)
      (List.nodup_finRange d)
      (fun x _ i _ ↦ ⟨⟨flipBit x.val i, trivial⟩, trivial, rfl⟩)
      (fun x _ ↦ ⟨L.list x, [], by simp, by
        simp only [L, UniversalListScheme.mapIso_list, hypercubeListScheme, List.map_map]
        refine List.map_congr_left fun a _ ↦ rfl⟩)
      (x₀ := s) (t₀ := 0) (L.self_mem_informed s 0) y trivial
      (fun j hj ↦ absurd (List.mem_finRange j) hj)
    rw [zero_add, List.length_finRange] at hres
    exact hres
  · have hlb := clog_two_le_faBroadcastTime (SimpleGraph.hypercubeGraph d)
    rw [hcard, Nat.clog_pow 2 d (by decide : 1 < 2)] at hlb
    exact hlb

theorem broadcastTime_hypercubeGraph (d : ℕ) :
    broadcastTime (SimpleGraph.hypercubeGraph d) = (d : ℕ) := by
  refine le_antisymm ?_ ?_
  · exact (broadcastTime_le_faBroadcastTime _).trans (faBroadcastTime_hypercubeGraph d).le
  · have hlb := clog_two_le_broadcastTime (SimpleGraph.hypercubeGraph d)
    have hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
    rw [hcard, Nat.clog_pow 2 d (by decide : 1 < 2)] at hlb
    exact hlb

end HypercubeSubcube

section PartialHypercube

/-- Index of the first `false` bit of a bitstring `x : Fin m → Bool`, if any. -/
def firstFalse {m : ℕ} (x : Fin m → Bool) : Option (Fin m) :=
  (List.finRange m).find? (fun i ↦ !x i)

theorem firstFalse_eq_some_iff {m : ℕ} {x : Fin m → Bool} {i : Fin m} :
    firstFalse x = some i ↔ x i = false ∧ ∀ j : Fin m, j < i → x j = true := by
  unfold firstFalse
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hi, l₁, l₂, hsplit, hnone⟩
    have hxi : x i = false := by cases hx : x i <;> simp_all
    refine ⟨hxi, fun j hj ↦ ?_⟩
    have hj_mem : j ∈ l₁ := by
      have hlen_l1 : l₁.length = i.val := by
        have hi_idx : (List.finRange m)[l₁.length]? = some i := by
          rw [hsplit]
          simp
        have hlt : l₁.length < m := by
          have := congrArg List.length hsplit
          simp only [List.length_finRange, List.length_append, List.length_cons] at this
          omega
        rw [List.getElem?_eq_getElem (by simpa using hlt)] at hi_idx
        simp only [List.getElem_finRange, Option.some.injEq] at hi_idx
        exact congrArg Fin.val hi_idx
      have hjlt : j.val < l₁.length := hlen_l1 ▸ hj
      have hget' : l₁[j.val] = j := by
        have := congrArg (fun l ↦ l[j.val]?) hsplit
        simp only [List.getElem?_eq_getElem (by simp : j.val < (List.finRange m).length),
          List.getElem_finRange, List.getElem?_append_left hjlt,
          List.getElem?_eq_getElem hjlt, Option.some.injEq] at this
        exact this.symm
      rw [← hget']
      exact List.getElem_mem hjlt
    have hfj := hnone j hj_mem
    cases hxj : x j <;> simp_all
  · rintro ⟨hxi, hlt⟩
    refine ⟨by simp [hxi], (List.finRange m).take i.val, (List.finRange m).drop (i.val + 1), ?_, ?_⟩
    · have h1 := (List.take_append_drop i.val (List.finRange m)).symm
      have hi_lt : i.val < (List.finRange m).length := by simp
      have h2 : (List.finRange m).drop i.val =
          (List.finRange m)[i.val] :: (List.finRange m).drop (i.val + 1) :=
        List.drop_eq_getElem_cons hi_lt
      rw [h2] at h1
      simpa using h1
    · intro j hj
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hj
      have hti : t < i.val := by
        rw [List.length_take, List.length_finRange] at ht
        omega
      have hjlt : (List.take i.val (List.finRange m))[t] < i := by
        rw [List.getElem_take]
        simpa [Fin.lt_def] using hti
      have htrue := hlt _ hjlt
      rw [htrue]; rfl

/-- Whether dimension `i : Fin m` (0-indexed from MSB) carries a hypercube `Q_{m - 1 - i}`
in the binary decomposition of `n` (with `m = ⌈log₂ n⌉`). -/
def activeDim (n : ℕ) (i : Fin (Nat.clog 2 n)) : Bool :=
  n.testBit (Nat.clog 2 n - 1 - i.val)

/-- Vertex set of the Section 3 partial-hypercube graph for a non-power-of-two `n`. -/
def partialHypercubeSet (n : ℕ) : Set (Fin (Nat.clog 2 n) → Bool) :=
  { x | ∃ i : Fin (Nat.clog 2 n), firstFalse x = some i ∧ activeDim n i = true }

instance (n : ℕ) : DecidablePred (· ∈ partialHypercubeSet n) := fun x ↦
  inferInstanceAs (Decidable (∃ i : Fin (Nat.clog 2 n),
    firstFalse x = some i ∧ activeDim n i = true))

/-- The Section 3 graph `G` on `partialHypercubeSet n`, defined as the induced subgraph of
`Q_{⌈log₂ n⌉}`. -/
def partialHypercubeGraph (n : ℕ) : SimpleGraph (partialHypercubeSet n) :=
  (SimpleGraph.hypercubeGraph (Nat.clog 2 n)).induce (partialHypercubeSet n)

private theorem sum_pow_testBit : ∀ (m n : ℕ), n < 2 ^ m →
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ n.testBit i.val = true), 2 ^ i.val = n
  | 0, n, hn => by
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simp
  | m + 1, n, hn => by
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    have hhalf : n / 2 < 2 ^ m := by
      rw [pow_succ'] at hn
      omega
    have ih := sum_pow_testBit m (n / 2) hhalf
    rw [Finset.sum_filter] at ih
    have htail :
        (∑ x : Fin m, if n.testBit (x.succ : ℕ) = true then 2 ^ (x.succ : ℕ) else 0) =
          2 * (n / 2) := by
      rw [← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Fin.val_succ, Nat.testBit_succ, pow_succ']
      split_ifs <;> ring
    rw [htail, Fin.val_zero, Nat.testBit_zero]
    by_cases hodd : n % 2 = 1
    · simp only [hodd, decide_true, ↓reduceIte, pow_zero]
      omega
    · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

private theorem card_firstFalse_eq_some {m : ℕ} (i : Fin m) :
    (Finset.univ.filter (fun x : Fin m → Bool ↦ firstFalse x = some i)).card =
      2 ^ (m - 1 - i.val) := by
  let e : { x : Fin m → Bool // firstFalse x = some i } ≃ (Fin (m - 1 - i.val) → Bool) :=
    { toFun := fun x t ↦ x.val ⟨i.val + 1 + t.val, by omega⟩
      invFun := fun f ↦
        ⟨fun j ↦
          if h1 : j.val < i.val then true
          else if h2 : j.val = i.val then false
          else f ⟨j.val - (i.val + 1), by omega⟩, by
          rw [firstFalse_eq_some_iff]
          refine ⟨?_, fun j hj ↦ ?_⟩
          · simp
          · have h1 : j.val < i.val := hj
            simp [h1]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rw [firstFalse_eq_some_iff] at hx
        apply Subtype.ext
        funext j
        by_cases h1 : j.val < i.val
        · simp only [h1, ↓reduceDIte]
          exact (hx.2 j h1).symm
        · by_cases h2 : j.val = i.val
          · have hji : j = i := Fin.ext h2
            subst hji
            simp [hx.1]
          · simp only [h1, h2, ↓reduceDIte]
            congr 1
            apply Fin.ext; dsimp; omega
      right_inv := fun f ↦ by
        funext t
        have h1 : ¬ (i.val + 1 + t.val < i.val) := by omega
        have h2 : ¬ (i.val + 1 + t.val = i.val) := by omega
        simp only [h1, h2, ↓reduceDIte]
        congr 1
        apply Fin.ext; dsimp; omega }
  have hcard1 :
      (Finset.univ.filter (fun x : Fin m → Bool ↦ firstFalse x = some i)).card =
        Fintype.card { x : Fin m → Bool // firstFalse x = some i } :=
    (Fintype.card_subtype _).symm
  rw [hcard1, Fintype.card_congr e]
  simp

/-- When `n` is not a power of 2 (so `n < 2 ^ ⌈log₂ n⌉`), `partialHypercubeSet n` has
cardinality exactly `n`. -/
theorem card_partialHypercubeSet {n : ℕ} (hlt : n < 2 ^ Nat.clog 2 n) :
    Fintype.card (partialHypercubeSet n) = n := by
  set m := Nat.clog 2 n
  have hpart :
      Finset.univ.filter (fun x : Fin m → Bool ↦ x ∈ partialHypercubeSet n) =
        (Finset.univ.filter (fun i : Fin m ↦ activeDim n i = true)).biUnion
          (fun i ↦ Finset.univ.filter (fun x : Fin m → Bool ↦ firstFalse x = some i)) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, partialHypercubeSet]
    exact ⟨fun ⟨i, h1, h2⟩ ↦ ⟨i, h2, h1⟩, fun ⟨i, h1, h2⟩ ↦ ⟨i, h2, h1⟩⟩
  have hdisj :
      Set.PairwiseDisjoint
        (↑(Finset.univ.filter (fun i : Fin m ↦ activeDim n i = true)) : Set (Fin m))
        (fun i ↦ Finset.univ.filter (fun x : Fin m → Bool ↦ firstFalse x = some i)) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    rw [hxi] at hxj
    exact hij (Option.some.inj hxj)
  rw [Fintype.card_subtype, hpart, Finset.card_biUnion hdisj]
  have hsum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ activeDim n i = true),
          (Finset.univ.filter (fun x : Fin m → Bool ↦ firstFalse x = some i)).card =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ activeDim n i = true), 2 ^ (m - 1 - i.val) :=
    Finset.sum_congr rfl fun i _ ↦ card_firstFalse_eq_some i
  rw [hsum]
  have hrev :
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ activeDim n i = true), 2 ^ (m - 1 - i.val) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ n.testBit i.val = true), 2 ^ i.val := by
    refine Finset.sum_nbij (fun i : Fin m ↦ i.rev) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      unfold activeDim at hi
      rw [Fin.val_rev]
      simpa [Nat.sub_sub, add_comm] using hi
    · intro i _ j _ h
      exact Fin.rev_injective h
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨j.rev, ?_, Fin.rev_rev j⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      unfold activeDim
      rw [Fin.val_rev]
      have hsub : Nat.clog 2 n - 1 - (Nat.clog 2 n - (j.val + 1)) = j.val := by omega
      rw [hsub]
      exact hj
    · intro i _
      rw [Fin.val_rev]
      congr 1; omega
  rw [hrev]
  exact sum_pow_testBit m n hlt

/-- Every vertex in `partialHypercubeGraph n` has degree at most `⌈log₂ n⌉`. -/
theorem degree_partialHypercubeGraph_le (n : ℕ)
    [DecidableRel (partialHypercubeGraph n).Adj] (x : partialHypercubeSet n) :
    (partialHypercubeGraph n).degree x ≤ Nat.clog 2 n := by
  classical
  have hsub :
      (partialHypercubeGraph n).neighborFinset x ⊆
        Finset.univ.filter (fun y : partialHypercubeSet n ↦
          ∃ i : Fin (Nat.clog 2 n), y.val = flipBit x.val i) := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hy
  have hcard_le :
      (Finset.univ.filter (fun y : partialHypercubeSet n ↦
        ∃ i : Fin (Nat.clog 2 n), y.val = flipBit x.val i)).card ≤
      (Finset.univ.image (fun i : Fin (Nat.clog 2 n) ↦ flipBit x.val i)).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨i, hi⟩
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨i, Finset.mem_univ _, hi.symm⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
  calc (partialHypercubeGraph n).degree x
      = ((partialHypercubeGraph n).neighborFinset x).card := rfl
    _ ≤ (Finset.univ.filter (fun y : partialHypercubeSet n ↦
          ∃ i : Fin (Nat.clog 2 n), y.val = flipBit x.val i)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.image (fun i : Fin (Nat.clog 2 n) ↦ flipBit x.val i)).card := hcard_le
    _ ≤ (Finset.univ : Finset (Fin (Nat.clog 2 n))).card := Finset.card_image_le
    _ = Nat.clog 2 n := Fintype.card_fin _

/-- The Section 3 graph `partialHypercubeGraph n` has at most `n * ⌈log₂ n⌉ / 2` edges. -/
theorem card_edgeFinset_partialHypercubeGraph_le {n : ℕ} (hlt : n < 2 ^ Nat.clog 2 n)
    [DecidableRel (partialHypercubeGraph n).Adj] :
    (partialHypercubeGraph n).edgeFinset.card ≤ n * Nat.clog 2 n / 2 := by
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (partialHypercubeGraph n)
  have hsum_le :
      ∑ v : partialHypercubeSet n, (partialHypercubeGraph n).degree v ≤
        ∑ _v : partialHypercubeSet n, Nat.clog 2 n :=
    Finset.sum_le_sum fun v _ ↦ degree_partialHypercubeGraph_le n v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_le
  rw [card_partialHypercubeSet hlt] at hsum_le
  omega

/-- Dimension ordering for a vertex in cube `Q_{m - 1 - i}`:
`i + 1, ..., m - 1, 0, ..., i` (1-indexed: `d_i + 1, ..., m, 1, ..., d_i`). -/
def partialHypercubeDimOrder {m : ℕ} (i : Fin m) : List (Fin m) :=
  (List.finRange m).drop (i.val + 1) ++ (List.finRange m).take (i.val + 1)

private theorem nodup_partialHypercubeDimOrder {m : ℕ} (i : Fin m) :
    (partialHypercubeDimOrder i).Nodup := by
  have hperm : List.Perm (partialHypercubeDimOrder i) (List.finRange m) := by
    unfold partialHypercubeDimOrder
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])
  exact hperm.nodup_iff.mpr (List.nodup_finRange m)

private def partialHypercubeStep (n : ℕ) (x : partialHypercubeSet n)
    (t : Fin (Nat.clog 2 n)) : Option (partialHypercubeSet n) :=
  if h : flipBit x.val t ∈ partialHypercubeSet n then some ⟨flipBit x.val t, h⟩ else none

private theorem nodup_filterMap_step {n : ℕ} (x : partialHypercubeSet n)
    {l : List (Fin (Nat.clog 2 n))} (hl : l.Nodup) :
    (l.filterMap (partialHypercubeStep n x)).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨ha_not, ht⟩
    rw [List.filterMap_cons]
    unfold partialHypercubeStep
    by_cases hmem : flipBit x.val a ∈ partialHypercubeSet n
    · simp only [hmem, ↓reduceDIte]
      rw [List.nodup_cons]
      refine ⟨fun hdup ↦ ?_, ih ht⟩
      rcases List.mem_filterMap.mp hdup with ⟨b, hb_mem, hfb⟩
      by_cases hb : flipBit x.val b ∈ partialHypercubeSet n
      · simp only [hb, ↓reduceDIte, Option.some.injEq] at hfb
        have hval := congrArg Subtype.val hfb
        have hba : b = a := flipBit_injective x.val hval
        exact ha_not (hba ▸ hb_mem)
      · simp only [hb, ↓reduceDIte] at hfb
        cases hfb
    · simp only [hmem, ↓reduceDIte]
      exact ih ht

/-- The universal list scheme of Section 3: each vertex `x` in cube
`Q_{m - 1 - i}` calls its existing neighbors in `G` in the dimension order
`i + 1, ..., m - 1, 0, ..., i`. -/
def partialHypercubeScheme (n : ℕ) :
    UniversalListScheme (partialHypercubeGraph n) where
  list x :=
    match firstFalse x.val with
    | some i => (partialHypercubeDimOrder i).filterMap (partialHypercubeStep n x)
    | none => []
  adj_of_mem x y hy := by
    cases hff : firstFalse x.val with
    | none => simp [hff] at hy
    | some i =>
      simp only [hff] at hy
      rcases List.mem_filterMap.mp hy with ⟨t, _, ht⟩
      unfold partialHypercubeStep at ht
      by_cases hmem : flipBit x.val t ∈ partialHypercubeSet n
      · simp only [hmem, ↓reduceDIte, Option.some.injEq] at ht
        subst ht
        exact hypercubeGraph_adj_flipBit x.val t
      · simp only [hmem, ↓reduceDIte] at ht
        cases ht
  nodup x := by
    cases hff : firstFalse x.val with
    | none => simp
    | some i =>
      simp only
      exact nodup_filterMap_step x (nodup_partialHypercubeDimOrder i)

private theorem firstFalse_flipBit_gt {m : ℕ} {x : Fin m → Bool} {i t : Fin m}
    (hff : firstFalse x = some i) (hit : i < t) :
    firstFalse (flipBit x t) = some i := by
  rw [firstFalse_eq_some_iff] at hff ⊢
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have hne : i ≠ t := ne_of_lt hit
    rw [flipBit_ne x hne, hff.1]
  · have hne : j ≠ t := ne_of_lt (lt_trans hj hit)
    rw [flipBit_ne x hne]
    exact hff.2 j hj

private theorem firstFalse_flipBit_lt {m : ℕ} {x : Fin m → Bool} {i t : Fin m}
    (hff : firstFalse x = some i) (hti : t < i) :
    firstFalse (flipBit x t) = some t := by
  rw [firstFalse_eq_some_iff] at hff ⊢
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [flipBit_same, hff.2 t hti]; rfl
  · have hne : j ≠ t := ne_of_lt hj
    rw [flipBit_ne x hne]
    exact hff.2 j (lt_trans hj hti)

/-- Core correctness theorem for the Section 3 partial-hypercube graph: for every `n` not a
power of 2 (`n < 2 ^ ⌈log₂ n⌉`), `partialHypercubeScheme n` broadcasts from every source in
`⌈log₂ n⌉` rounds. -/
theorem partialHypercubeScheme_informed (n : ℕ) (u : partialHypercubeSet n) :
    (partialHypercubeScheme n).informed u (Nat.clog 2 n) = Set.univ := by
  set m := Nat.clog 2 n
  set L := partialHypercubeScheme n
  have hfilt_all : ∀ (x : partialHypercubeSet n) (dims : List (Fin m)),
      (∀ t ∈ dims, flipBit x.val t ∈ partialHypercubeSet n) →
      (dims.filterMap (partialHypercubeStep n x)).map Subtype.val = dims.map (flipBit x.val) := by
    intro x dims hall
    induction dims with
    | nil => simp
    | cons a l ih =>
      have ha : flipBit x.val a ∈ partialHypercubeSet n := hall a List.mem_cons_self
      rw [List.filterMap_cons, List.map_cons]
      simp only [partialHypercubeStep, ha, ↓reduceDIte, List.map_cons]
      congr 1
      exact ih fun t ht ↦ hall t (List.mem_cons_of_mem a ht)
  have hlist_split : ∀ (x : partialHypercubeSet n) (c : Fin m),
      firstFalse x.val = some c →
      L.list x =
        ((List.finRange m).drop (c.val + 1)).filterMap (partialHypercubeStep n x) ++
          ((List.finRange m).take (c.val + 1)).filterMap (partialHypercubeStep n x) := by
    intro x c hff
    simp only [L, partialHypercubeScheme, hff, partialHypercubeDimOrder, List.filterMap_append]
    rfl
  have hgt_of_mem_drop : ∀ (c t : Fin m), t ∈ (List.finRange m).drop (c.val + 1) → c < t := by
    intro c t ht
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ht
    rw [List.getElem_drop, List.getElem_finRange]
    change c.val < c.val + 1 + idx
    omega
  let cube (c : Fin m) : Set (partialHypercubeSet n) := { x | firstFalse x.val = some c }
  have hcube_closed : ∀ (c : Fin m) (act : activeDim n c = true) (x : partialHypercubeSet n),
      x ∈ cube c → ∀ t : Fin m, c < t →
      ∃ y ∈ cube c, y.val = flipBit x.val t := by
    intro c act x hx t hct
    have hff : firstFalse (flipBit x.val t) = some c := firstFalse_flipBit_gt hx hct
    exact ⟨⟨flipBit x.val t, c, hff, act⟩, hff, rfl⟩
  -- Step 1: Let `j` be the cube containing source `u`. All of `cube j` is informed by `m - 1 - j`.
  obtain ⟨j, hju, hj_act⟩ := u.property
  have hcube_j_inf : ∀ x ∈ cube j, x ∈ L.informed u (m - 1 - j.val) := by
    intro x hx
    have hdims_nodup : ((List.finRange m).drop (j.val + 1)).Nodup :=
      (List.nodup_finRange m).sublist (List.drop_sublist _ _)
    have hres := hypercube_subcube_broadcast L u (cube j)
      ((List.finRange m).drop (j.val + 1)) hdims_nodup
      (fun z hz t ht ↦ hcube_closed j hj_act z hz t (hgt_of_mem_drop j t ht))
      (fun z hz ↦ by
        refine ⟨((List.finRange m).drop (j.val + 1)).filterMap (partialHypercubeStep n z),
          ((List.finRange m).take (j.val + 1)).filterMap (partialHypercubeStep n z),
          hlist_split z j hz, ?_⟩
        exact hfilt_all z _ fun t ht ↦
          ⟨j, firstFalse_flipBit_gt hz (hgt_of_mem_drop j t ht), hj_act⟩)
      (x₀ := u) (t₀ := 0) (L.self_mem_informed u 0) x hx
      (fun t ht_not ↦ by
        have htle : t.val ≤ j.val := by
          by_contra hgt
          push Not at hgt
          have hmem : t ∈ (List.finRange m).drop (j.val + 1) := by
            have hidx : t.val - (j.val + 1) < ((List.finRange m).drop (j.val + 1)).length := by
              rw [List.length_drop, List.length_finRange]; omega
            have hget : ((List.finRange m).drop (j.val + 1))[t.val - (j.val + 1)] = t := by
              rw [List.getElem_drop, List.getElem_finRange]
              apply Fin.ext; dsimp; omega
            rw [← hget]
            exact List.getElem_mem hidx
          exact ht_not hmem
        have hx' := firstFalse_eq_some_iff.mp hx
        have hu' := firstFalse_eq_some_iff.mp hju
        by_cases htj : t = j
        · subst htj; rw [hx'.1, hu'.1]
        · have htlt : t < j := lt_of_le_of_ne htle htj
          rw [hx'.2 t htlt, hu'.2 t htlt])
    have hlen : ((List.finRange m).drop (j.val + 1)).length = m - 1 - j.val := by
      rw [List.length_drop, List.length_finRange]; omega
    rw [zero_add, hlen] at hres
    exact hres
  -- Step 2: Show every vertex `y ∈ partialHypercubeSet n` is informed by round `m`.
  ext y
  simp only [Set.mem_univ, iff_true]
  obtain ⟨i, hiy, hi_act⟩ := y.property
  rcases lt_trichotomy i j with hij | rfl | hji
  · -- Case `i < j`: higher-dimensional cube `Q_{m - 1 - i}`.
    let x_val : Fin m → Bool := fun t ↦
      if t.val < j.val then true
      else if t.val = j.val then false
      else y.val t
    have hx_ff : firstFalse x_val = some j := by
      rw [firstFalse_eq_some_iff]
      refine ⟨?_, fun t ht ↦ ?_⟩
      · simp [x_val]
      · simp [x_val, ht]
    let x : partialHypercubeSet n := ⟨x_val, j, hx_ff, hj_act⟩
    have hx_inf : x ∈ L.informed u (m - 1 - j.val) := hcube_j_inf x hx_ff
    have hx0_ff : firstFalse (flipBit x_val i) = some i := firstFalse_flipBit_lt hx_ff hij
    let x₀ : partialHypercubeSet n := ⟨flipBit x_val i, i, hx0_ff, hi_act⟩
    have htake_split :
        (List.finRange m).take (j.val + 1) =
          (List.finRange m).take i.val ++
            i :: ((List.finRange m).take (j.val + 1)).drop (i.val + 1) := by
      have h1 := (List.take_append_drop i.val ((List.finRange m).take (j.val + 1))).symm
      have hi_lt : i.val < ((List.finRange m).take (j.val + 1)).length := by
        rw [List.length_take, List.length_finRange]; omega
      have h2 := List.drop_eq_getElem_cons hi_lt
      rw [h2, List.take_take, Nat.min_eq_left (by omega)] at h1
      have hget : ((List.finRange m).take (j.val + 1))[i.val] = i := by
        rw [List.getElem_take, List.getElem_finRange]
        exact Fin.ext rfl
      rw [hget] at h1
      exact h1
    have hfilt_i : partialHypercubeStep n x i = some x₀ := by
      have hmem : flipBit x.val i ∈ partialHypercubeSet n := ⟨i, hx0_ff, hi_act⟩
      simp only [partialHypercubeStep, hmem, ↓reduceDIte, Option.some.injEq]
      rfl
    have hlist_x :
        L.list x =
          ((List.finRange m).drop (j.val + 1)).filterMap (partialHypercubeStep n x) ++
            ((List.finRange m).take i.val).filterMap (partialHypercubeStep n x) ++
            x₀ :: (((List.finRange m).take (j.val + 1)).drop (i.val + 1)).filterMap
              (partialHypercubeStep n x) := by
      conv_lhs => rw [hlist_split x j hx_ff, htake_split]
      rw [List.filterMap_append, List.filterMap_cons, hfilt_i]
      simp [List.append_assoc]
    have hpref_x : ∀ z ∈ ((List.finRange m).drop (j.val + 1)).filterMap (partialHypercubeStep n x),
        z ∈ L.informed u (m - 1 - j.val) := by
      intro z hz
      rcases List.mem_filterMap.mp hz with ⟨t, ht, hft⟩
      have hct : j < t := hgt_of_mem_drop j t ht
      have hmem : flipBit x.val t ∈ partialHypercubeSet n :=
        ⟨j, firstFalse_flipBit_gt hx_ff hct, hj_act⟩
      simp only [partialHypercubeStep, hmem, ↓reduceDIte, Option.some.injEq] at hft
      subst hft
      exact hcube_j_inf _ (firstFalse_flipBit_gt hx_ff hct)
    have hx0_inf_raw := L.informed_of_prefix_mid u hlist_x hx_inf hpref_x
    have hmid_len : (((List.finRange m).take i.val).filterMap (partialHypercubeStep n x)).length ≤
        i.val := by
      calc (((List.finRange m).take i.val).filterMap (partialHypercubeStep n x)).length
          ≤ ((List.finRange m).take i.val).length := List.length_filterMap_le _ _
        _ ≤ i.val := by rw [List.length_take, List.length_finRange]; omega
    have hx0_inf : x₀ ∈ L.informed u (m - j.val + i.val) :=
      L.informed_mono u (by omega) hx0_inf_raw
    let dims : List (Fin m) := ((List.finRange m).drop (i.val + 1)).take (j.val - i.val)
    have hdims_len : dims.length = j.val - i.val := by
      simp only [dims, List.length_take, List.length_drop, List.length_finRange]
      omega
    have hdims_nodup : dims.Nodup :=
      ((List.nodup_finRange m).sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
    have hdims_sub : ∀ t ∈ dims, i < t := fun t ht ↦
      hgt_of_mem_drop i t (List.mem_of_mem_take ht)
    have hy_reach := hypercube_subcube_broadcast L u (cube i) dims hdims_nodup
      (fun z hz t ht ↦ hcube_closed i hi_act z hz t (hdims_sub t ht))
      (fun z hz ↦ by
        have hdrop_split :
            (List.finRange m).drop (i.val + 1) =
              dims ++ ((List.finRange m).drop (i.val + 1)).drop (j.val - i.val) :=
          (List.take_append_drop (j.val - i.val) _).symm
        refine ⟨dims.filterMap (partialHypercubeStep n z),
          (((List.finRange m).drop (i.val + 1)).drop (j.val - i.val)).filterMap
              (partialHypercubeStep n z) ++
            ((List.finRange m).take (i.val + 1)).filterMap (partialHypercubeStep n z), ?_, ?_⟩
        · conv_lhs => rw [hlist_split z i hz, hdrop_split]
          rw [List.filterMap_append, List.append_assoc]
        · exact hfilt_all z dims fun t ht ↦
            ⟨i, firstFalse_flipBit_gt hz (hdims_sub t ht), hi_act⟩)
      (x₀ := x₀) (t₀ := m - j.val + i.val) hx0_inf y hiy
      (fun t ht_not ↦ by
        have hy' := firstFalse_eq_some_iff.mp hiy
        have hx0' := firstFalse_eq_some_iff.mp hx0_ff
        by_cases hti : t < i
        · rw [hy'.2 t hti]; exact (hx0'.2 t hti).symm
        · by_cases hteq : t = i
          · subst hteq; rw [hy'.1]; exact hx0'.1.symm
          · have hgt_j : j.val < t.val := by
              by_contra hle_j
              push Not at hle_j
              have hidx : t.val - (i.val + 1) < dims.length := by rw [hdims_len]; omega
              have hget : dims[t.val - (i.val + 1)] = t := by
                simp only [dims, List.getElem_take, List.getElem_drop, List.getElem_finRange]
                apply Fin.ext; dsimp; omega
              exact ht_not (hget ▸ List.getElem_mem hidx)
            have hne_i : t ≠ i := hteq
            have h1 : ¬ (t.val < j.val) := by omega
            have h2 : ¬ (t.val = j.val) := by omega
            change y.val t = flipBit x_val i t
            rw [flipBit_ne x_val hne_i]
            simp only [x_val, h1, h2, ↓reduceIte])
    rw [hdims_len] at hy_reach
    exact L.informed_mono u (by omega) hy_reach
  · -- Case `i = j`: `y` is in `cube j`.
    exact L.informed_mono u (by omega) (hcube_j_inf y hiy)
  · -- Case `j < i`: lower-dimensional cube `Q_{m - 1 - i}`.
    have hx_ff : firstFalse (flipBit y.val j) = some j := firstFalse_flipBit_lt hiy hji
    let x : partialHypercubeSet n := ⟨flipBit y.val j, j, hx_ff, hj_act⟩
    have hx_inf : x ∈ L.informed u (m - 1 - j.val) := hcube_j_inf x hx_ff
    have htake_split :
        (List.finRange m).take (j.val + 1) = (List.finRange m).take j.val ++ [j] := by
      have hj_lt : j.val < (List.finRange m).length := by
        rw [List.length_finRange]; exact j.isLt
      rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, List.getElem_finRange,
        Option.toList_some]
      congr 2
    have hfilt_j : partialHypercubeStep n x j = some y := by
      have heq : flipBit x.val j = y.val := flipBit_involutive y.val j
      have hmem : flipBit x.val j ∈ partialHypercubeSet n := heq ▸ y.property
      simp only [partialHypercubeStep, hmem, ↓reduceDIte, Option.some.injEq]
      exact Subtype.ext heq
    have hlist_x :
        L.list x =
          ((List.finRange m).drop (j.val + 1)).filterMap (partialHypercubeStep n x) ++
            ((List.finRange m).take j.val).filterMap (partialHypercubeStep n x) ++
            y :: [] := by
      rw [hlist_split x j hx_ff, htake_split, List.filterMap_append, List.filterMap_cons,
        hfilt_j]
      simp [List.append_assoc]
    have hpref_x : ∀ z ∈ ((List.finRange m).drop (j.val + 1)).filterMap (partialHypercubeStep n x),
        z ∈ L.informed u (m - 1 - j.val) := by
      intro z hz
      rcases List.mem_filterMap.mp hz with ⟨t, ht, hft⟩
      have hct : j < t := hgt_of_mem_drop j t ht
      have hmem : flipBit x.val t ∈ partialHypercubeSet n :=
        ⟨j, firstFalse_flipBit_gt hx_ff hct, hj_act⟩
      simp only [partialHypercubeStep, hmem, ↓reduceDIte, Option.some.injEq] at hft
      subst hft
      exact hcube_j_inf _ (firstFalse_flipBit_gt hx_ff hct)
    have hy_raw := L.informed_of_prefix_mid u hlist_x hx_inf hpref_x
    have hmid_len : (((List.finRange m).take j.val).filterMap (partialHypercubeStep n x)).length ≤
        j.val := by
      calc (((List.finRange m).take j.val).filterMap (partialHypercubeStep n x)).length
          ≤ ((List.finRange m).take j.val).length := List.length_filterMap_le _ _
        _ ≤ j.val := by rw [List.length_take, List.length_finRange]; omega
    exact L.informed_mono u (by omega) hy_raw

theorem faBroadcastTime_partialHypercubeGraph {n : ℕ} (hn : 1 ≤ n) (hlt : n < 2 ^ Nat.clog 2 n) :
    faBroadcastTime (partialHypercubeGraph n) = (Nat.clog 2 n : ℕ) := by
  have hcard : Fintype.card (partialHypercubeSet n) = n := card_partialHypercubeSet hlt
  have : Nonempty (partialHypercubeSet n) := Fintype.card_pos_iff.mp (by omega)
  refine le_antisymm ?_ ?_
  · exact faBroadcastTime_le_of_scheme (partialHypercubeScheme n)
      (partialHypercubeScheme_informed n)
  · have hlb := clog_two_le_faBroadcastTime (partialHypercubeGraph n)
    rwa [hcard] at hlb

/-- **Theorem 1, existence of broadcast graphs:** For every `n ≥ 1`, there
exists an `n`-node graph `G` with `b_fa(G) = ⌈log₂ n⌉`, maximum degree at most `⌈log₂ n⌉`,
and at most `n * ⌈log₂ n⌉ / 2` edges. -/
theorem exists_faBroadcastGraph (n : ℕ) (hn : 1 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      faBroadcastTime G = (Nat.clog 2 n : ℕ) ∧
      (∀ [DecidableRel G.Adj] (v : Fin n), G.degree v ≤ Nat.clog 2 n) ∧
      (∀ [DecidableRel G.Adj], G.edgeFinset.card ≤ n * Nat.clog 2 n / 2) := by
  classical
  set m := Nat.clog 2 n
  have hle_pow : n ≤ 2 ^ m := Nat.le_pow_clog (by decide : 1 < 2) n
  by_cases heq : n = 2 ^ m
  · have hcard : Fintype.card (Fin m → Bool) = n := by simp [heq]
    let e : (Fin m → Bool) ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let G : SimpleGraph (Fin n) := SimpleGraph.comap e.symm (SimpleGraph.hypercubeGraph m)
    let iso : SimpleGraph.hypercubeGraph m ≃g G :=
      { toEquiv := e
        map_rel_iff' := by intro u v; simp [G] }
    refine ⟨G, ?_, fun {_} v ↦ ?_, fun {_} ↦ ?_⟩
    · rw [faBroadcastTime_congr iso, faBroadcastTime_hypercubeGraph m]
    · have hdeg := iso.degree_eq (e.symm v)
      have hev : iso (e.symm v) = v := e.apply_symm_apply v
      rw [hev] at hdeg
      rw [hdeg, SimpleGraph.degree_hypercubeGraph]
    · have hedge : G.edgeFinset.card = (SimpleGraph.hypercubeGraph m).edgeFinset.card := by
        simpa [SimpleGraph.edgeFinset] using (Fintype.card_congr iso.mapEdgeSet).symm
      rw [hedge, SimpleGraph.card_edgeFinset_hypercubeGraph, heq]
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · rw [hm0]; simp
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmpos)
        rw [hk, pow_succ]
        have hmul : 2 ^ k * 2 * (k + 1) = ((k + 1) * 2 ^ k) * 2 := by ring
        rw [hmul, Nat.mul_div_cancel _ (by decide)]
        simp
  · have hlt : n < 2 ^ m := lt_of_le_of_ne hle_pow heq
    have hcard : Fintype.card (partialHypercubeSet n) = n := card_partialHypercubeSet hlt
    let e : partialHypercubeSet n ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let G : SimpleGraph (Fin n) := SimpleGraph.comap e.symm (partialHypercubeGraph n)
    let iso : partialHypercubeGraph n ≃g G :=
      { toEquiv := e
        map_rel_iff' := by intro u v; simp [G] }
    refine ⟨G, ?_, fun {_} v ↦ ?_, fun {_} ↦ ?_⟩
    · rw [faBroadcastTime_congr iso, faBroadcastTime_partialHypercubeGraph hn hlt]
    · have hdeg := iso.degree_eq (e.symm v)
      have hev : iso (e.symm v) = v := e.apply_symm_apply v
      rw [hev] at hdeg
      rw [hdeg]
      exact degree_partialHypercubeGraph_le n (e.symm v)
    · have hedge : G.edgeFinset.card = (partialHypercubeGraph n).edgeFinset.card := by
        simpa [SimpleGraph.edgeFinset] using (Fintype.card_congr iso.mapEdgeSet).symm
      rw [hedge]
      exact card_edgeFinset_partialHypercubeGraph_le hlt

/-- **Theorem 1, complete graph:** For every `n ≥ 1`, the broadcast time
of the clique `K_n` in the fully-adaptive source-oblivious model is `⌈log₂ n⌉`. -/
theorem faBroadcastTime_completeGraph (n : ℕ) (hn : 1 ≤ n) :
    faBroadcastTime (⊤ : SimpleGraph (Fin n)) = (Nat.clog 2 n : ℕ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨G, hG, _, _⟩ := exists_faBroadcastGraph n hn
  refine le_antisymm ?_ ?_
  · exact (faBroadcastTime_anti (le_top : G ≤ ⊤)).trans hG.le
  · have hlb := clog_two_le_faBroadcastTime (⊤ : SimpleGraph (Fin n))
    simpa using hlb

end PartialHypercube

end Papers.arxiv_2503_04511
