module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Anaïs Denis, Bastien
   Cazaux, "Decomposing Words for Enhanced Compression: Exploring the Number of Runs in the
   Extended Burrows-Wheeler Transform", arXiv:2506.04926, https://arxiv.org/abs/2506.04926.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2506_04926.Defs

import CslibFrontier.Foundations.Data.List.FilterMap
import CslibFrontier.Foundations.Data.List.SortedCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Order.WithBot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LF-Mapping and Inversion of the Extended Burrows-Wheeler Transform

Formalizes Proposition 1 (`prop:inverting_ebwt`, `main.tex:122-127`) and the cycle-decomposition
inversion of the extended Burrows-Wheeler transform (`main.tex:120-130, 383-396`) of
*Decomposing Words for Enhanced Compression: Exploring the Number of Runs in the Extended
Burrows-Wheeler Transform* (`arXiv:2506.04926`).

Reuses `Cslib.Algorithms.Lean.BurrowsWheeler.lfMap` directly.

## Main results

- `ebwtFirst_eq_mergeSort_ebwt`: $F$ is the sorted $L = \texttt{ebwt}(W)$.
- `ebwt_perm_flatten`: $\texttt{ebwt}(W)$ is a permutation of the concatenation of the words of $W$.
- `prop_inverting_ebwt_one`, `prop_inverting_ebwt_two`, `prop_inverting_ebwt`: Proposition 1
  (`prop:inverting_ebwt`, `main.tex:122-127`).
- `lfPerm`, `flPerm`: the LF- and FL-permutations on `Fin L.length` for any word `L`.
- `invertEBWT`, `ebwt_invertEBWT`, `isPrimitive_of_mem_invertEBWT`: full bijective eBWT inversion
  into a multiset of primitive words (Mantaci–Restivo–Rosone–Sciortino 2007).
- `ebwtMatrix_eq_cycleWord_of_no_adj_eq`, `mem_lengths_of_ebwt_no_adj_eq`: when `L = ebwt W` has
  no equal adjacent characters (e.g. $(ba)^n$), every nonempty word in `W` is primitive and its
  length equals the cycle length of an orbit of `flPerm L`.
-/

public section

namespace Papers.arxiv_2506_04926

open Cslib.Algorithms.Lean.BurrowsWheeler

section OrderFree

variable {α : Type*}

private theorem getLast?_rotate_one : ∀ u : List α, (u.rotate 1).getLast? = u.head?
  | [] => rfl
  | a :: u => by simp

private theorem filterMap_head?_rotations (w : List α) :
    (rotations w).filterMap List.head? = w := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  · apply List.ext_getElem?
    intro i
    rw [List.getElem?_filterMap_of_forall_isSome fun u hu =>
      Option.isSome_iff_ne_none.mpr (mt List.head?_eq_none_iff.mp (ne_nil_of_mem_rotations hu))]
    rcases lt_or_ge i w.length with hi | hi
    · rw [List.getElem?_eq_getElem (by rw [length_rotations]; exact hi), Option.bind_some,
        getElem_rotations, List.head?_rotate hi, List.getElem?_eq_getElem hi]
    · rw [List.getElem?_eq_none (by rw [length_rotations]; exact hi), Option.bind_none,
        List.getElem?_eq_none hi]

end OrderFree

variable {α : Type*} [LinearOrder α]

/-! ### Column Properties and Proposition 1 (`prop:inverting_ebwt`) -/

/-- Rotating every row of `ebwtMatrix W` left by 1 permutes its rows. -/
theorem map_rotate_one_ebwtMatrix_perm (W : Multiset (List α)) :
    List.Perm ((ebwtMatrix W).map (·.rotate 1)) (ebwtMatrix W) := by
  have hrot : (ebwtRotations W).map (·.rotate 1) = ebwtRotations W := by
    induction W using Multiset.induction_on with
    | empty => simp
    | cons w W ih =>
      simp only [ebwtRotations_cons, Multiset.map_add, ih]
      congr 1
      rw [Multiset.map_coe, map_rotate_one_rotations]
      exact Quot.sound (List.rotate_perm _ _)
  rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, coe_ebwtMatrix, hrot]

/-- First-character key with `⊥` for the empty list. -/
private def ebwtHeadKey (u : List α) : WithBot α := u.head?

private theorem ebwtHeadKey_mono {u v : List α} (h : omegaLe u v) :
    ebwtHeadKey u ≤ ebwtHeadKey v := by
  rcases eq_or_ne u [] with rfl | hu
  · exact bot_le
  rcases eq_or_ne v [] with rfl | hv
  · exact absurd (omegaLe_nil_iff.mp h) hu
  · obtain ⟨a, u', rfl⟩ := List.exists_cons_of_ne_nil hu
    obtain ⟨b, v', rfl⟩ := List.exists_cons_of_ne_nil hv
    change (a : WithBot α) ≤ b
    exact WithBot.coe_le_coe.mpr (by simpa using head_le_of_omegaLe hu hv h)

/-- Rows of `ebwtMatrix W` starting with `c`, rotated left by 1, are exactly the rows ending in
`c`, in the same $\omega$-order. -/
theorem filter_head_map_rotate_one_ebwtMatrix (W : Multiset (List α)) (c : α) :
    ((ebwtMatrix W).filter (·.head? = some c)).map (·.rotate 1) =
      (ebwtMatrix W).filter (·.getLast? = some c) := by
  apply List.Perm.eq_of_pairwise' (r := omegaLe)
  · refine List.Pairwise.map _ ?_ (List.Pairwise.and_mem.mp ((pairwise_ebwtMatrix W).filter _))
    rintro u v ⟨hu, hv, huv⟩
    simp only [List.mem_filter, decide_eq_true_eq] at hu hv
    exact (omegaLe_rotate_one_iff_of_head?_eq (ne_nil_of_mem_ebwtMatrix hu.1)
      (ne_nil_of_mem_ebwtMatrix hv.1) (hu.2.trans hv.2.symm)).mpr huv
  · exact (pairwise_ebwtMatrix W).filter _
  · simpa [List.filter_map, Function.comp_def, getLast?_rotate_one] using
      (map_rotate_one_ebwtMatrix_perm W).filter (·.getLast? = some c)

/-- The first column $F$ is a permutation of the letters of the words in `W`. -/
theorem ebwtFirst_perm_flatten (W : List (List α)) :
    List.Perm (ebwtFirst (W : Multiset (List α))) W.flatten := by
  have hperm : List.Perm (ebwtMatrix (W : Multiset (List α))) (W.flatMap rotations) := by
    rw [← Multiset.coe_eq_coe, coe_ebwtMatrix]
    induction W with
    | nil => simp
    | cons w ws ih =>
      have hcons : ((w :: ws : List (List α)) : Multiset (List α)) =
          w ::ₘ (ws : Multiset (List α)) := rfl
      rw [hcons, ebwtRotations_cons, ih, List.flatMap_cons, ← Multiset.coe_add]
  have h1 := hperm.filterMap List.head?
  have h2 : ∀ L : List (List α), (L.flatMap rotations).filterMap List.head? = L.flatten := by
    intro L
    induction L with
    | nil => simp
    | cons w ws ih =>
      simp [List.filterMap_append, filterMap_head?_rotations, ih]
  rw [ebwtFirst_eq_filterMap, ← h2 W]
  exact h1

/-- The first column $F$ and last column $L = \texttt{ebwt}(W)$ are permutations of each other. -/
theorem ebwtFirst_perm_ebwt (W : Multiset (List α)) : List.Perm (ebwtFirst W) (ebwt W) := by
  have h := (map_rotate_one_ebwtMatrix_perm W).filterMap List.getLast?
  rw [List.filterMap_map, Function.comp_def, funext getLast?_rotate_one] at h
  rw [ebwtFirst_eq_filterMap, ebwt_eq_filterMap]
  exact h

/-- `ebwt W` is a permutation of the concatenation of `W`. -/
theorem ebwt_perm_flatten (W : List (List α)) :
    List.Perm (ebwt (W : Multiset (List α))) W.flatten :=
  (ebwtFirst_perm_ebwt _).symm.trans (ebwtFirst_perm_flatten W)

/-- The first column $F$ is sorted in ascending order. -/
theorem pairwise_ebwtFirst (W : Multiset (List α)) : (ebwtFirst W).Pairwise (· ≤ ·) := by
  rw [ebwtFirst_eq_filterMap]
  exact (pairwise_ebwtMatrix W).filterMap _ fun _ _ huv _ ha _ hb =>
    WithBot.coe_le_coe.mp (by
      simpa [ebwtHeadKey, ha, hb, WithBot.some_eq_coe] using ebwtHeadKey_mono huv)

/-- The first column $F$ is the sorted last column $L = \texttt{ebwt}(W)$ (`main.tex:120`). -/
theorem ebwtFirst_eq_mergeSort_ebwt (W : Multiset (List α)) :
    ebwtFirst W = (ebwt W).mergeSort (· ≤ ·) :=
  List.Perm.eq_of_pairwise' (pairwise_ebwtFirst W) (List.pairwise_mergeSort' _ _)
    ((ebwtFirst_perm_ebwt W).trans (List.mergeSort_perm _ _).symm)

private theorem exists_lfMap_ebwt (W : Multiset (List α)) {r : ℕ}
    (hr : r < (ebwtMatrix W).length) :
    ∃ h : lfMap (ebwt W) r < (ebwtMatrix W).length,
      ((ebwtMatrix W)[lfMap (ebwt W) r]'h).rotate 1 = (ebwtMatrix W)[r] := by
  let M := ebwtMatrix W
  have hsome : ∀ u ∈ M, u.getLast?.isSome := fun u hu =>
    Option.isSome_iff_ne_none.mpr (mt List.getLast?_eq_none_iff.mp (ne_nil_of_mem_ebwtMatrix hu))
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hsome _ (List.getElem_mem hr))
  have hLr : (ebwt W)[r]? = some c := by
    rw [getElem?_ebwt, List.getElem?_eq_getElem hr, Option.bind_some, hc]
  have hcount : ((ebwt W).take r).count c = (M.take r).countP (·.getLast? = some c) := by
    rw [ebwt_eq_filterMap, List.take_filterMap_of_forall_isSome hsome, List.count_eq_countP,
      List.countP_filterMap]
    exact List.countP_congr fun u _ => by cases u.getLast? <;> simp
  have hless : (ebwt W).countP (· < c) = M.countP (fun u => ebwtHeadKey u < c) := by
    rw [ebwt_eq_filterMap, List.countP_filterMap, ← (map_rotate_one_ebwtMatrix_perm W).countP_eq,
      List.countP_map]
    refine List.countP_congr fun u hu => ?_
    obtain ⟨a, u', rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_ebwtMatrix hu)
    simp only [Function.comp_apply, getLast?_rotate_one, List.head?_cons, Option.map_some,
      Option.getD_some]
    simp [ebwtHeadKey, WithBot.some_eq_coe]
  have hlf : lfMap (ebwt W) r =
      M.countP (fun u => ebwtHeadKey u < c) + (M.take r).countP (·.getLast? = some c) := by
    simp only [lfMap, hLr, hless, hcount]
  have hpos := List.getElem?_filter_countP_take (fun u => decide (u.getLast? = some c)) hr
    (by simpa using hc)
  rw [← filter_head_map_rotate_one_ebwtMatrix, List.getElem?_map] at hpos
  change ((M.filter fun u => ebwtHeadKey u = c)[(M.take r).countP (·.getLast? = some c)]?).map
      (·.rotate 1) = some M[r] at hpos
  rw [List.Pairwise.filter_key_eq ebwtHeadKey (c : WithBot α)
      ((pairwise_ebwtMatrix W).imp ebwtHeadKey_mono),
    List.getElem?_take, List.getElem?_drop] at hpos
  split_ifs at hpos with hk
  · obtain ⟨_, hv, hvr⟩ := Option.map_eq_some_iff.mp hpos
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hv
    exact hlf ▸ ⟨hlt, hvr⟩
  · simp at hpos

/-- The LF-mapping of `ebwt W` stays inside the eBWT matrix. -/
theorem lfMap_ebwt_lt (W : Multiset (List α)) {r : ℕ} (hr : r < (ebwtMatrix W).length) :
    lfMap (ebwt W) r < (ebwtMatrix W).length :=
  (exists_lfMap_ebwt W hr).1

/-- Row form of the eBWT LF-mapping: row `lfMap (ebwt W) r`, rotated left by 1, equals row `r`. -/
theorem rotate_one_getElem_ebwtMatrix_lfMap (W : Multiset (List α)) {r : ℕ}
    (hr : r < (ebwtMatrix W).length) :
    ((ebwtMatrix W)[lfMap (ebwt W) r]'(lfMap_ebwt_lt W hr)).rotate 1 = (ebwtMatrix W)[r] :=
  (exists_lfMap_ebwt W hr).2

/-- **Proposition 1, item (1)** (`prop:inverting_ebwt`, `main.tex:122-127`): for any row `j` of
the eBWT matrix of `W`, `F[j]` cyclically follows `L[j]` in some original string `w ∈ W` (namely,
row `j` is a rotation `u` of some `w ∈ W` whose first character is `F[j]` and last character is
`L[j]`). -/
theorem prop_inverting_ebwt_one (W : Multiset (List α)) {j : ℕ}
    (hj : j < (ebwtMatrix W).length) :
    ∃ w ∈ W, ∃ k : ℕ, ∃ hk : k < w.length,
      (ebwtFirst W)[j]? = some (w[k]'hk) ∧
      (ebwt W)[j]? =
        some (w[(k + w.length - 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))) := by
  have hmem : (ebwtMatrix W)[j] ∈ ebwtRotations W :=
    mem_ebwtMatrix_iff.mp (List.getElem_mem hj)
  obtain ⟨w, hwW, hrot⟩ := mem_ebwtRotations_iff.mp hmem
  obtain ⟨k, hk, heq⟩ := mem_rotations_iff.mp hrot
  refine ⟨w, hwW, k, hk, ?_, ?_⟩
  · rw [getElem?_ebwtFirst, List.getElem?_eq_getElem hj, Option.bind_some, ← heq,
      List.head?_rotate hk, List.getElem?_eq_getElem hk]
  · rw [getElem?_ebwt, List.getElem?_eq_getElem hj, Option.bind_some, ← heq,
      List.getLast?_eq_getElem?, List.length_rotate, List.getElem?_rotate (by omega)]
    have hidx : (w.length - 1 + k) % w.length = (k + w.length - 1) % w.length := by
      congr 1; omega
    rw [hidx, List.getElem?_eq_getElem (Nat.mod_lt _ (Nat.zero_lt_of_lt hk))]

/-- **Proposition 1, item (2)** (`prop:inverting_ebwt`, `main.tex:122-127`): for each character
`c`, the `i`-th occurrence of `c` in `L = ebwt W` maps under `lfMap` to the `i`-th occurrence of
`c` in `F = ebwtFirst W`. -/
theorem prop_inverting_ebwt_two (W : Multiset (List α)) {j : ℕ} {c : α}
    (hc : (ebwt W)[j]? = some c) :
    (ebwtFirst W)[lfMap (ebwt W) j]? = some c ∧
    ((ebwtFirst W).take (lfMap (ebwt W) j)).count c = ((ebwt W).take j).count c := by
  obtain ⟨hj', _⟩ := List.getElem?_eq_some_iff.mp hc
  have hj : j < (ebwtMatrix W).length := by rwa [length_ebwt] at hj'
  constructor
  · rw [getElem?_ebwtFirst, List.getElem?_eq_getElem (lfMap_ebwt_lt W hj), Option.bind_some,
      ← getLast?_rotate_one, rotate_one_getElem_ebwtMatrix_lfMap W hj,
      ← Option.bind_some (f := List.getLast?), ← List.getElem?_eq_getElem hj, ← getElem?_ebwt, hc]
  · have hperm := ebwtFirst_perm_ebwt W
    simp only [lfMap, hc, ← hperm.countP_eq,
      List.Pairwise.count_take_countP_lt_add c _ (pairwise_ebwtFirst W), hperm.count_eq]
    exact Nat.min_eq_left ((List.take_sublist _ _).count_le c)

/-- **Proposition 1** (`prop:inverting_ebwt`, `main.tex:122-127`): combined statement of both
eBWT inversion properties. -/
theorem prop_inverting_ebwt (W : Multiset (List α)) :
    (∀ j < (ebwtMatrix W).length, ∃ w ∈ W, ∃ k : ℕ, ∃ hk : k < w.length,
      (ebwtFirst W)[j]? = some (w[k]'hk) ∧
      (ebwt W)[j]? =
        some (w[(k + w.length - 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)))) ∧
    (∀ j c, (ebwt W)[j]? = some c →
      (ebwtFirst W)[lfMap (ebwt W) j]? = some c ∧
      ((ebwtFirst W).take (lfMap (ebwt W) j)).count c = ((ebwt W).take j).count c) :=
  ⟨fun _ hj => prop_inverting_ebwt_one W hj, fun _ _ hc => prop_inverting_ebwt_two W hc⟩

/-! ### General LF-Permutation and Full eBWT Inversion -/

/-- For any word `L` and index `r < L.length`, `lfMap L r < L.length`. -/
theorem lfMap_lt_length (L : List α) {r : ℕ} (hr : r < L.length) : lfMap L r < L.length := by
  have hLr : L[r]? = some L[r] := List.getElem?_eq_getElem hr
  simp only [lfMap, hLr]
  have h1 : (L.take r).count L[r] < L.count L[r] := by
    have hle := (List.take_sublist (r + 1) L).count_le L[r]
    rw [List.take_add_one, List.count_append, hLr, Option.toList_some,
      List.count_singleton_self] at hle
    omega
  have h2 : L.countP (· < L[r]) + L.count L[r] ≤ L.length := by
    have hsum : ∀ l : List α, l.countP (· < L[r]) + l.count L[r] ≤ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.countP_cons, List.count_cons, List.length_cons]
        by_cases hlt : x < L[r]
        · have hne : x ≠ L[r] := ne_of_lt hlt
          simp [hlt, hne]; omega
        · by_cases heq : x = L[r]
          · simp [heq]; omega
          · simp [hlt, heq]; omega
    exact hsum L
  omega

/-- Entry `lfMap L r` of `F = L.mergeSort (· ≤ ·)` equals `L[r]`. -/
theorem getElem_mergeSort_lfMap (L : List α) {r : ℕ} (hr : r < L.length) :
    (L.mergeSort (· ≤ ·))[lfMap L r]'(by
      rw [List.length_mergeSort]; exact lfMap_lt_length L hr) = L[r] := by
  set F := L.mergeSort (· ≤ ·)
  have hFperm : List.Perm F L := List.mergeSort_perm L _
  have hFpair : F.Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ L
  have hLr : L[r]? = some L[r] := List.getElem?_eq_getElem hr
  set c := L[r]
  have hkey := List.Pairwise.filter_key_eq (fun x : α => x) c hFpair
  have hcount : (L.take r).count c < F.count c := by
    rw [hFperm.count_eq]
    have hle := (List.take_sublist (r + 1) L).count_le c
    rw [List.take_add_one, List.count_append, hLr, Option.toList_some,
      List.count_singleton_self] at hle
    omega
  have hcountP_eq : F.countP (fun x => decide (x = c)) = F.count c := by
    rw [List.count_eq_countP]
    refine List.countP_congr fun x _ => ?_
    by_cases hxc : x = c <;> simp [hxc]
  have hidx_lt : (L.take r).count c < (F.filter (fun x => x = c)).length := by
    rw [← List.countP_eq_length_filter, hcountP_eq]
    omega
  have hmem : (F.filter (fun x => x = c))[(L.take r).count c]'hidx_lt = c := by
    have := List.mem_filter.mp (List.getElem_mem hidx_lt)
    simpa using this.2
  have hget : (F.filter (fun x => x = c))[(L.take r).count c]? = some c := by
    rw [List.getElem?_eq_getElem hidx_lt, hmem]
  rw [hkey, List.getElem?_take, List.getElem?_drop] at hget
  have hcountP_lt : F.countP (fun x => decide (x < c)) = L.countP (· < c) :=
    hFperm.countP_eq _
  rw [hcountP_eq, hcountP_lt] at hget
  simp only [hcount, ↓reduceIte] at hget
  have hlf : lfMap L r = L.countP (· < c) + (L.take r).count c := by
    simp only [lfMap, hLr, c]
  rw [← hlf, List.getElem?_eq_getElem (by rw [List.length_mergeSort]; exact lfMap_lt_length L hr)]
    at hget
  exact Option.some.inj hget

/-- Rank preservation for `L.mergeSort`: prefix count of `L[r]` before `lfMap L r` in `F` equals
prefix count before `r` in `L`. -/
theorem count_take_mergeSort_lfMap (L : List α) {r : ℕ} (hr : r < L.length) :
    ((L.mergeSort (· ≤ ·)).take (lfMap L r)).count L[r] = (L.take r).count L[r] := by
  have hFperm : List.Perm (L.mergeSort (· ≤ ·)) L := List.mergeSort_perm L _
  have hFpair : (L.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ L
  have hLr : L[r]? = some L[r] := List.getElem?_eq_getElem hr
  simp only [lfMap, hLr, ← hFperm.countP_eq,
    List.Pairwise.count_take_countP_lt_add L[r] _ hFpair, hFperm.count_eq]
  exact Nat.min_eq_left ((List.take_sublist _ _).count_le L[r])

/-- `lfMap L` is injective on `0, …, L.length - 1`. -/
theorem lfMap_injOn (L : List α) {r r' : ℕ} (hr : r < L.length) (hr' : r' < L.length)
    (h : lfMap L r = lfMap L r') : r = r' := by
  have key : ∀ {a b : ℕ}, a < b → b < L.length → lfMap L a = lfMap L b → False := by
    intro a b hab hb hab'
    have ha : a < L.length := lt_trans hab hb
    have hc : L[a] = L[b] := by
      rw [← getElem_mergeSort_lfMap L ha, ← getElem_mergeSort_lfMap L hb]
      congr 1
    have hcnt := count_take_mergeSort_lfMap L ha
    have hcnt' := count_take_mergeSort_lfMap L hb
    rw [hab', hc] at hcnt
    have hle := ((List.take_prefix_take_left (l := L) hab).sublist).count_le L[b]
    rw [List.take_add_one, List.count_append, List.getElem?_eq_getElem ha, Option.toList_some,
      hc, List.count_singleton_self] at hle
    omega
  rcases lt_trichotomy r r' with hlt | rfl | hgt
  · exact (key hlt hr' h).elim
  · rfl
  · exact (key hgt hr h.symm).elim

/-- The LF-mapping as an explicit permutation on `Fin L.length`. -/
noncomputable def lfPerm (L : List α) : Equiv.Perm (Fin L.length) :=
  Equiv.ofBijective (fun r => ⟨lfMap L r.val, lfMap_lt_length L r.isLt⟩)
    (Finite.injective_iff_bijective.mp fun r r' h =>
      Fin.ext (lfMap_injOn L r.isLt r'.isLt (congrArg Fin.val h)))

/-- The inverse (FL) permutation on `Fin L.length`. -/
noncomputable def flPerm (L : List α) : Equiv.Perm (Fin L.length) :=
  (lfPerm L).symm

theorem flPerm_eq_symm (L : List α) : flPerm L = (lfPerm L).symm := by
  rw [flPerm]

@[simp]
theorem lfPerm_flPerm (L : List α) (r : Fin L.length) : lfPerm L (flPerm L r) = r := by
  rw [flPerm_eq_symm, Equiv.apply_symm_apply]

@[simp]
theorem flPerm_lfPerm (L : List α) (r : Fin L.length) : flPerm L (lfPerm L r) = r := by
  rw [flPerm_eq_symm, Equiv.symm_apply_apply]

@[simp]
theorem val_lfPerm (L : List α) (r : Fin L.length) : (lfPerm L r).val = lfMap L r.val := by
  simp [lfPerm]

theorem getElem_mergeSort_eq_getElem_flPerm (L : List α) (r : Fin L.length) :
    (L.mergeSort (· ≤ ·))[r.val]'(by rw [List.length_mergeSort]; exact r.isLt) =
      L[(flPerm L r).val] := by
  have h := getElem_mergeSort_lfMap L (flPerm L r).isLt
  have hidx : lfMap L (flPerm L r).val = r.val := by
    rw [← val_lfPerm, flPerm, Equiv.apply_symm_apply]
  simpa [hidx] using h

/-- Key monotonicity of `flPerm`: if `r₁ < r₂` and `F[r₁] = F[r₂]`, then
`flPerm L r₁ < flPerm L r₂`. -/
theorem flPerm_lt_of_eq (L : List α) {r₁ r₂ : Fin L.length} (hlt : r₁ < r₂)
    (heq : (L.mergeSort (· ≤ ·))[r₁.val]'(by rw [List.length_mergeSort]; exact r₁.isLt) =
           (L.mergeSort (· ≤ ·))[r₂.val]'(by rw [List.length_mergeSort]; exact r₂.isLt)) :
    flPerm L r₁ < flPerm L r₂ := by
  set s₁ := flPerm L r₁
  set s₂ := flPerm L r₂
  have hs_eq : L[s₁.val] = L[s₂.val] := by
    rw [← getElem_mergeSort_eq_getElem_flPerm, ← getElem_mergeSort_eq_getElem_flPerm, heq]
  have hlf1 : lfMap L s₁.val = r₁.val := by
    rw [← val_lfPerm]; exact congrArg Fin.val (Equiv.apply_symm_apply (lfPerm L) r₁)
  have hlf2 : lfMap L s₂.val = r₂.val := by
    rw [← val_lfPerm]; exact congrArg Fin.val (Equiv.apply_symm_apply (lfPerm L) r₂)
  have hlt' : lfMap L s₁.val < lfMap L s₂.val := by rw [hlf1, hlf2]; exact hlt
  have hLr1 : L[s₁.val]? = some L[s₁.val] := List.getElem?_eq_getElem s₁.isLt
  have hLr2 : L[s₂.val]? = some L[s₂.val] := List.getElem?_eq_getElem s₂.isLt
  simp only [lfMap, hLr1, hLr2, hs_eq] at hlt'
  have hcnt_lt : (L.take s₁.val).count L[s₂.val] < (L.take s₂.val).count L[s₂.val] := by omega
  by_contra hge
  have hle : s₂.val ≤ s₁.val := Fin.not_lt.mp hge
  have hmono := ((List.take_prefix_take_left (l := L) hle).sublist).count_le L[s₂.val]
  omega

/-- The word read along the orbit of `r` under `flPerm L`. -/
noncomputable def cycleWord (L : List α) (r : Fin L.length) : List α :=
  (List.range (Function.minimalPeriod (flPerm L) r)).map fun t =>
    (L.mergeSort (· ≤ ·))[((flPerm L)^[t] r).val]'(by
      rw [List.length_mergeSort]; exact ((flPerm L)^[t] r).isLt)

theorem minimalPeriod_flPerm_pos (L : List α) (r : Fin L.length) :
    0 < Function.minimalPeriod (flPerm L) r :=
  Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.Injective.mem_periodicPts (flPerm L).injective r)

theorem length_cycleWord (L : List α) (r : Fin L.length) :
    (cycleWord L r).length = Function.minimalPeriod (flPerm L) r := by
  simp [cycleWord]

theorem cycleWord_ne_nil (L : List α) (r : Fin L.length) : cycleWord L r ≠ [] := by
  rw [← List.length_pos_iff, length_cycleWord]
  exact minimalPeriod_flPerm_pos L r

theorem omegaStream_cycleWord (L : List α) (r : Fin L.length) (t : ℕ) :
    omegaStream (cycleWord L r) (cycleWord_ne_nil L r) t =
      (L.mergeSort (· ≤ ·))[((flPerm L)^[t] r).val]'(by
        rw [List.length_mergeSort]; exact ((flPerm L)^[t] r).isLt) := by
  rw [omegaStream_eq_getElem]
  simp only [cycleWord, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  congr 2
  exact Function.iterate_mod_minimalPeriod_eq

theorem getLast_cycleWord (L : List α) (r : Fin L.length) :
    (cycleWord L r).getLast (cycleWord_ne_nil L r) = L[r.val] := by
  have hd : 0 < Function.minimalPeriod (flPerm L) r := minimalPeriod_flPerm_pos L r
  simp only [List.getLast_eq_getElem, cycleWord, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range]
  rw [getElem_mergeSort_eq_getElem_flPerm]
  congr 2
  have h1 : (flPerm L)^[Function.minimalPeriod (flPerm L) r] r = r :=
    Function.iterate_minimalPeriod
  have h2 : (flPerm L) ((flPerm L)^[Function.minimalPeriod (flPerm L) r - 1] r) = r := by
    have hsucc : (Function.minimalPeriod (flPerm L) r - 1).succ =
        Function.minimalPeriod (flPerm L) r := by omega
    rw [← Function.iterate_succ_apply' (flPerm L), hsucc]
    exact h1
  exact h2

theorem cycleWord_rotate_one (L : List α) (r : Fin L.length) :
    (cycleWord L r).rotate 1 = cycleWord L (flPerm L r) := by
  have hper : Function.minimalPeriod (flPerm L) (flPerm L r) =
      Function.minimalPeriod (flPerm L) r :=
    Function.minimalPeriod_apply (Function.Injective.mem_periodicPts (flPerm L).injective r)
  refine List.ext_getElem (by simp [length_cycleWord, hper]) fun i hi1 hi2 => ?_
  rw [List.getElem_rotate]
  simp only [cycleWord, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  congr 2
  rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply]

/-- Inductive comparison of `omegaStream (cycleWord L r₁)` and `omegaStream (cycleWord L r₂)`. -/
private theorem flPerm_iterate_lt_of_prefix_eq (L : List α) {r₁ r₂ : Fin L.length}
    (hlt : r₁ < r₂) (t : ℕ)
    (hpre : ∀ j < t,
      omegaStream (cycleWord L r₁) (cycleWord_ne_nil L r₁) j =
      omegaStream (cycleWord L r₂) (cycleWord_ne_nil L r₂) j) :
    (flPerm L)^[t] r₁ < (flPerm L)^[t] r₂ := by
  induction t with
  | zero => simpa using hlt
  | succ k ih =>
    have hk := ih (fun j hj => hpre j (Nat.lt_succ_of_lt hj))
    have heq := hpre k (Nat.lt_succ_self k)
    rw [omegaStream_cycleWord, omegaStream_cycleWord] at heq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact flPerm_lt_of_eq L hk heq

/-- Every `cycleWord L r` is primitive. -/
theorem isPrimitive_cycleWord (L : List α) (r : Fin L.length) : IsPrimitive (cycleWord L r) := by
  rw [isPrimitive_iff]
  refine ⟨cycleWord_ne_nil L r, ?_⟩
  rw [isPeriodic_iff]
  rintro ⟨v, e, he, hw⟩
  have hv_ne : v ≠ [] := by
    intro h
    rw [h] at hw
    have := congrArg List.length hw
    rw [length_wordPow, List.length_nil, Nat.mul_zero, List.length_eq_zero_iff] at this
    exact cycleWord_ne_nil L r this
  have hvl_pos : 0 < v.length := List.length_pos_iff.mpr hv_ne
  have hvl_lt : v.length < Function.minimalPeriod (flPerm L) r := by
    have := congrArg List.length hw
    rw [length_cycleWord, length_wordPow] at this
    nlinarith
  set r₂ := (flPerm L)^[v.length] r
  have hne : r ≠ r₂ := by
    intro heq
    have hper : Function.IsPeriodicPt (flPerm L) v.length r := heq.symm
    have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd hper
    have hle := Nat.le_of_dvd hvl_pos hdvd
    omega
  have hstream : omegaStream (cycleWord L r) (cycleWord_ne_nil L r) =
      omegaStream (cycleWord L r₂) (cycleWord_ne_nil L r₂) := by
    funext t
    have hidx : (flPerm L)^[t] r₂ = (flPerm L)^[t + v.length] r := by
      simp only [r₂, Function.iterate_add_apply]
    rw [omegaStream_cycleWord, omegaStream_cycleWord]
    have hEq :
        (L.mergeSort (· ≤ ·))[((flPerm L)^[t] r₂).val]'(by
          rw [List.length_mergeSort]; exact ((flPerm L)^[t] r₂).isLt) =
        omegaStream (cycleWord L r) (cycleWord_ne_nil L r) (t + v.length) := by
      rw [omegaStream_cycleWord]
      congr 2
    rw [hEq, ← omegaStream_cycleWord]
    have h1 : omegaStream (cycleWord L r) (cycleWord_ne_nil L r) = omegaStream v hv_ne := by
      have hpos : 0 < e := by omega
      have h2 := omegaStream_wordPow v hv_ne hpos
      calc omegaStream (cycleWord L r) (cycleWord_ne_nil L r)
          = omegaStream (wordPow v e) (wordPow_ne_nil hv_ne hpos) := by congr 1
        _ = omegaStream v hv_ne := h2
    rw [h1, omegaStream_periodic]
  have hord : ∀ a b : Fin L.length, a < b →
      omegaStream (cycleWord L a) (cycleWord_ne_nil L a) =
      omegaStream (cycleWord L b) (cycleWord_ne_nil L b) →
      (∃ m : ℕ, (flPerm L)^[m] a = b) → False := by
    intro a b hab hstr ⟨m, hm⟩
    have hmono : ∀ t, (flPerm L)^[t] a < (flPerm L)^[t] b := fun t =>
      flPerm_iterate_lt_of_prefix_eq L hab t (fun j _ => congrFun hstr j)
    have hstep : ∀ q : ℕ, a < (flPerm L)^[q * m + m] a := by
      intro q
      induction q with
      | zero => simpa [hm] using hab
      | succ k ih =>
        have h1 : (flPerm L)^[(k + 1) * m] a < (flPerm L)^[(k + 1) * m] b :=
          hmono ((k + 1) * m)
        rw [← hm, ← Function.iterate_add_apply] at h1
        have hidx1 : (k + 1) * m = k * m + m := by ring
        have hidx2 : (k + 1) * m + m = (k * m + m) + m := by ring
        rw [hidx1] at h1
        exact lt_trans ih (by rw [hidx2]; exact h1)
    set d := Function.minimalPeriod (flPerm L) a
    have hd : 0 < d := minimalPeriod_flPerm_pos L a
    have hlt_self : a < (flPerm L)^[(d - 1) * m + m] a := hstep (d - 1)
    have hdm : (d - 1) * m + m = d * m := by
      have := Nat.sub_add_cancel hd
      calc (d - 1) * m + m = (d - 1 + 1) * m := by ring
        _ = d * m := by rw [this]
    rw [hdm, Function.iterate_mul] at hlt_self
    have hfix : ((flPerm L)^[d])^[m] a = a := by
      have : Function.IsFixedPt ((flPerm L)^[d]) a := Function.iterate_minimalPeriod
      exact this.iterate m
    rw [hfix] at hlt_self
    exact lt_irrefl a hlt_self
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hord r r₂ hlt hstream ⟨v.length, rfl⟩
  · have hper : (flPerm L)^[Function.minimalPeriod (flPerm L) r] r = r :=
      Function.iterate_minimalPeriod
    refine hord r₂ r hgt hstream.symm
      ⟨Function.minimalPeriod (flPerm L) r - v.length, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hvl_lt)]
    exact hper

/-- `r ↦ cycleWord L r` is monotone with respect to `omegaLe`. -/
theorem omegaLe_cycleWord_mono (L : List α) {r₁ r₂ : Fin L.length} (hle : r₁ ≤ r₂) :
    omegaLe (cycleWord L r₁) (cycleWord L r₂) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact omegaLe_refl _
  by_cases hstr :
      omegaStream (cycleWord L r₁) (cycleWord_ne_nil L r₁) =
      omegaStream (cycleWord L r₂) (cycleWord_ne_nil L r₂)
  · have hcomm := (omegaStream_eq_iff_append_comm (cycleWord_ne_nil L r₁)
      (cycleWord_ne_nil L r₂)).mp hstr
    have hroot := (primitiveRoot_eq_iff_append_comm (cycleWord_ne_nil L r₁)
      (cycleWord_ne_nil L r₂)).mpr hcomm
    have h1 := (primitiveRoot_eq_of_isPrimitive_wordPow (cycleWord_ne_nil L r₁)
      (isPrimitive_cycleWord L r₁) (wordPow_one _).symm).1
    have h2 := (primitiveRoot_eq_of_isPrimitive_wordPow (cycleWord_ne_nil L r₂)
      (isPrimitive_cycleWord L r₂) (wordPow_one _).symm).1
    rw [h1, h2] at hroot
    rw [hroot]
    exact omegaLe_refl _
  · have hex : ∃ t,
        omegaStream (cycleWord L r₁) (cycleWord_ne_nil L r₁) t ≠
        omegaStream (cycleWord L r₂) (cycleWord_ne_nil L r₂) t := by
      by_contra hall
      push Not at hall
      exact hstr (funext hall)
    classical
    let t := Nat.find hex
    have hne : omegaStream (cycleWord L r₁) (cycleWord_ne_nil L r₁) t ≠
        omegaStream (cycleWord L r₂) (cycleWord_ne_nil L r₂) t := Nat.find_spec hex
    have hpre : ∀ j < t,
        omegaStream (cycleWord L r₁) (cycleWord_ne_nil L r₁) j =
        omegaStream (cycleWord L r₂) (cycleWord_ne_nil L r₂) j := fun j hj => by
      by_contra h
      exact Nat.find_min hex hj h
    have hlt_t := flPerm_iterate_lt_of_prefix_eq L hlt t hpre
    have hFpair : (L.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ L
    have hle_val :
        (L.mergeSort (· ≤ ·))[((flPerm L)^[t] r₁).val]'(by
          rw [List.length_mergeSort]; exact ((flPerm L)^[t] r₁).isLt) ≤
        (L.mergeSort (· ≤ ·))[((flPerm L)^[t] r₂).val]'(by
          rw [List.length_mergeSort]; exact ((flPerm L)^[t] r₂).isLt) :=
      List.pairwise_iff_getElem.mp hFpair _ _ _ _ hlt_t
    rw [← omegaStream_cycleWord, ← omegaStream_cycleWord] at hle_val
    have hlt_val := lt_of_le_of_ne hle_val hne
    exact omegaLe_iff.mpr (Or.inl ((omegaStreamLt_iff_append_lt (cycleWord_ne_nil L r₁)
      (cycleWord_ne_nil L r₂)).mp ((omegaStreamLt_iff _ _).mpr ⟨t, hpre, hlt_val⟩)))

/-- Predicate selecting the canonical minimum element of each cycle of `flPerm L`. -/
noncomputable def isOrbitMin (L : List α) (r : Fin L.length) : Prop :=
  ∀ t : ℕ, r ≤ (flPerm L)^[t] r

theorem isOrbitMin_iff {L : List α} {r : Fin L.length} :
    isOrbitMin L r ↔ ∀ t : ℕ, r ≤ (flPerm L)^[t] r := by
  rw [isOrbitMin]

/-- The finset of orbit-minimum representatives of `flPerm L`. -/
noncomputable def orbitMinFinset (L : List α) : Finset (Fin L.length) := by
  classical
  exact Finset.univ.filter (isOrbitMin L)

/-- The canonical inverse eBWT of any word `L`: one primitive cycle word per orbit of `flPerm L`
(`main.tex:129, 383`). -/
noncomputable def invertEBWT (L : List α) : Multiset (List α) :=
  (orbitMinFinset L).val.map (cycleWord L)

theorem invertEBWT_eq_map (L : List α) :
    invertEBWT L = (orbitMinFinset L).val.map (cycleWord L) := by
  rw [invertEBWT]

theorem mem_orbitMinFinset {L : List α} {r : Fin L.length} :
    r ∈ orbitMinFinset L ↔ isOrbitMin L r := by
  classical
  simp [orbitMinFinset]

theorem isPrimitive_of_mem_invertEBWT {L : List α} {w : List α} (hw : w ∈ invertEBWT L) :
    IsPrimitive w := by
  simp only [invertEBWT, Multiset.mem_map, Finset.mem_val, mem_orbitMinFinset] at hw
  obtain ⟨r, _, rfl⟩ := hw
  exact isPrimitive_cycleWord L r

/-- Every element of `Fin L.length` lies in the orbit of a unique `isOrbitMin` representative,
and reaches it in fewer than `minimalPeriod` steps. -/
private theorem existsUnique_orbitMin (L : List α) (r : Fin L.length) :
    ∃! p : { r₀ : Fin L.length // isOrbitMin L r₀ } × ℕ,
      p.2 < Function.minimalPeriod (flPerm L) p.1.1 ∧ (flPerm L)^[p.2] p.1.1 = r := by
  classical
  let orb : Finset (Fin L.length) :=
    (Finset.range (Function.minimalPeriod (flPerm L) r)).image fun t => (flPerm L)^[t] r
  have horb_ne : orb.Nonempty := ⟨r, Finset.mem_image.mpr
    ⟨0, Finset.mem_range.mpr (minimalPeriod_flPerm_pos L r), rfl⟩⟩
  let r₀ := orb.min' horb_ne
  have hr₀_mem : r₀ ∈ orb := Finset.min'_mem orb horb_ne
  obtain ⟨t₀, ht₀, hr₀_eq⟩ := Finset.mem_image.mp hr₀_mem
  have hper_eq : Function.minimalPeriod (flPerm L) r₀ = Function.minimalPeriod (flPerm L) r := by
    rw [← hr₀_eq]
    exact Function.minimalPeriod_apply_iterate
      (Function.Injective.mem_periodicPts (flPerm L).injective r) t₀
  have hr₀_min : isOrbitMin L r₀ := by
    intro k
    refine Finset.min'_le orb _ (Finset.mem_image.mpr ?_)
    refine ⟨(k + t₀) % Function.minimalPeriod (flPerm L) r,
      Finset.mem_range.mpr (Nat.mod_lt _ (minimalPeriod_flPerm_pos L r)), ?_⟩
    rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_add_apply, hr₀_eq]
  have hr_from_r₀ : ∃ k < Function.minimalPeriod (flPerm L) r₀, (flPerm L)^[k] r₀ = r := by
    let d := Function.minimalPeriod (flPerm L) r
    have ht₀_lt : t₀ < d := Finset.mem_range.mp ht₀
    refine ⟨(d - t₀) % d, by rw [hper_eq]; exact Nat.mod_lt _ (minimalPeriod_flPerm_pos L r), ?_⟩
    rw [← hr₀_eq, ← Function.iterate_add_apply]
    have hmod : ((d - t₀) % d + t₀) % d = 0 := by
      by_cases h0 : t₀ = 0
      · subst h0; simp
      · rw [Nat.mod_eq_of_lt (by omega : d - t₀ < d), Nat.sub_add_cancel (le_of_lt ht₀_lt),
          Nat.mod_self]
    rw [← Function.iterate_mod_minimalPeriod_eq, hmod, Function.iterate_zero_apply]
  obtain ⟨k, hk, hkr⟩ := hr_from_r₀
  refine ⟨⟨⟨r₀, hr₀_min⟩, k⟩, ⟨hk, hkr⟩, ?_⟩
  rintro ⟨⟨r₁, hr₁_min⟩, k₁⟩ ⟨hk₁, hk₁r⟩
  dsimp only at hk₁ hk₁r
  have hr₁_le : r₁ ≤ r₀ := by
    have hm : (flPerm L)^[t₀ + k₁] r₁ = r₀ := by
      rw [Function.iterate_add_apply, hk₁r, hr₀_eq]
    rw [← hm]
    exact hr₁_min (t₀ + k₁)
  have hr₀_le : r₀ ≤ r₁ := by
    have hmem₁ : r₁ ∈ orb := by
      refine Finset.mem_image.mpr ?_
      let d₁ := Function.minimalPeriod (flPerm L) r₁
      have hper₁ : d₁ = Function.minimalPeriod (flPerm L) r := by
        rw [← hk₁r]
        exact (Function.minimalPeriod_apply_iterate
          (Function.Injective.mem_periodicPts (flPerm L).injective r₁) k₁).symm
      have hlt_mod : (d₁ - k₁) % d₁ < Function.minimalPeriod (flPerm L) r := by
        rw [← hper₁]; exact Nat.mod_lt _ (minimalPeriod_flPerm_pos L r₁)
      refine ⟨(d₁ - k₁) % d₁, Finset.mem_range.mpr hlt_mod, ?_⟩
      rw [← hk₁r, ← Function.iterate_add_apply]
      have hmod : ((d₁ - k₁) % d₁ + k₁) % d₁ = 0 := by
        by_cases h0 : k₁ = 0
        · subst h0; simp
        · rw [Nat.mod_eq_of_lt (by omega : d₁ - k₁ < d₁), Nat.sub_add_cancel (le_of_lt hk₁),
            Nat.mod_self]
      rw [← Function.iterate_mod_minimalPeriod_eq, hmod, Function.iterate_zero_apply]
    exact Finset.min'_le orb r₁ hmem₁
  have hr_eq : r₁ = r₀ := le_antisymm hr₁_le hr₀_le
  subst hr_eq
  have hk_eq : k₁ = k := by
    have heq : (flPerm L)^[k₁] r₀ = (flPerm L)^[k] r₀ := hk₁r.trans hkr.symm
    exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using hk₁) (by simpa using hk) heq
  subst hk_eq
  rfl

/-- `ebwtRotations (invertEBWT L)` equals the multiset of all `cycleWord L r` for
`r : Fin L.length`. -/
theorem ebwtRotations_invertEBWT (L : List α) :
    ebwtRotations (invertEBWT L) = ((List.finRange L.length).map (cycleWord L) : Multiset _) := by
  classical
  let S := orbitMinFinset L
  have hrot_eq : ∀ r₀ : Fin L.length,
      rotations (cycleWord L r₀) =
        (List.range (Function.minimalPeriod (flPerm L) r₀)).map
          (fun k => cycleWord L ((flPerm L)^[k] r₀)) := by
    intro r₀
    refine List.ext_getElem (by simp [length_cycleWord]) fun k hk1 hk2 => ?_
    rw [getElem_rotations]
    simp only [List.getElem_map, List.getElem_range]
    clear hk1 hk2
    induction k with
    | zero => simp
    | succ m ih =>
      rw [← List.rotate_rotate, ih, cycleWord_rotate_one, Function.iterate_succ_apply']
  have h1 : ebwtRotations (invertEBWT L) =
      (S.val.bind fun r₀ =>
        ((List.range (Function.minimalPeriod (flPerm L) r₀)).map
          (fun k => (flPerm L)^[k] r₀) : Multiset (Fin L.length))).map (cycleWord L) := by
    rw [invertEBWT, ebwtRotations_eq_bind, Multiset.map_bind, Multiset.bind_map]
    congr 1
    funext r₀
    rw [hrot_eq r₀, Multiset.map_coe, List.map_map]
    rfl
  rw [h1]
  have hfin : (S.val.bind fun r₀ =>
      ((List.range (Function.minimalPeriod (flPerm L) r₀)).map
        (fun k => (flPerm L)^[k] r₀) : Multiset (Fin L.length))) =
      ((List.finRange L.length : List (Fin L.length)) : Multiset (Fin L.length)) := by
    refine Multiset.ext.mpr fun r => ?_
    have hcount_rhs :
        Multiset.count r ((List.finRange L.length : List (Fin L.length)) : Multiset _) = 1 := by
      rw [Multiset.coe_count,
        List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange _)]
    rw [hcount_rhs, Multiset.count_bind]
    obtain ⟨⟨⟨r₀, hr₀_min⟩, k₀⟩, ⟨hk₀, hk₀r⟩, huniq⟩ := existsUnique_orbitMin L r
    dsimp only at hk₀ hk₀r
    have hr₀S : r₀ ∈ S := mem_orbitMinFinset.mpr hr₀_min
    have hsum_eq :
        (S.val.map fun x => Multiset.count r
          (((List.range (Function.minimalPeriod (flPerm L) x)).map
            fun k => (flPerm L)^[k] x : List (Fin L.length)) : Multiset (Fin L.length))).sum =
        ∑ x ∈ S, Multiset.count r
          (((List.range (Function.minimalPeriod (flPerm L) x)).map
            fun k => (flPerm L)^[k] x : List (Fin L.length)) : Multiset (Fin L.length)) := rfl
    rw [hsum_eq, Finset.sum_eq_single r₀]
    · rw [Multiset.coe_count, List.count_eq_one_of_mem]
      · refine List.nodup_range.map_on fun a ha b hb hab => ?_
        exact Function.iterate_injOn_Iio_minimalPeriod
          (by simpa using List.mem_range.mp ha) (by simpa using List.mem_range.mp hb) hab
      · exact List.mem_map.mpr ⟨k₀, List.mem_range.mpr hk₀, hk₀r⟩
    · intro r₁ hr₁ hne
      rw [Multiset.coe_count, List.count_eq_zero]
      intro hmem
      obtain ⟨k₁, hk₁, hk₁r⟩ := List.mem_map.mp hmem
      have hr₁_min : isOrbitMin L r₁ := mem_orbitMinFinset.mp hr₁
      have := huniq ⟨⟨r₁, hr₁_min⟩, k₁⟩ ⟨List.mem_range.mp hk₁, hk₁r⟩
      exact hne (congrArg (fun p => p.1.1) this)
    · intro hnot
      exact absurd hr₀S hnot
  rw [hfin, Multiset.map_coe]

/-- The eBWT matrix of `invertEBWT L` is literally `r ↦ cycleWord L r`. -/
theorem ebwtMatrix_invertEBWT (L : List α) :
    ebwtMatrix (invertEBWT L) = (List.finRange L.length).map (cycleWord L) := by
  rw [ebwtMatrix_eq_sort, ebwtRotations_invertEBWT]
  refine List.Perm.eq_of_pairwise' (r := omegaLe) (Multiset.pairwise_sort _ _) ?_ ?_
  · refine List.Pairwise.map _ (fun a b hab => omegaLe_cycleWord_mono L (le_of_lt hab)) ?_
    exact List.pairwise_lt_finRange L.length
  · rw [← Multiset.coe_eq_coe, Multiset.sort_eq]

/-- **eBWT Surjectivity / Inversion Theorem** (`main.tex:120, 129, 383`, Mantaci et al. 2007):
for every word `L`, `ebwt (invertEBWT L) = L`. -/
theorem ebwt_invertEBWT (L : List α) : ebwt (invertEBWT L) = L := by
  apply List.ext_getElem?
  intro r
  rw [getElem?_ebwt, ebwtMatrix_invertEBWT]
  rcases lt_or_ge r L.length with hr | hr
  · rw [List.getElem?_eq_getElem (by simp [hr]), List.getElem_map, List.getElem_finRange,
      Option.bind_some]
    have hcast :
        (Fin.cast List.length_finRange ⟨r, by simpa using hr⟩ : Fin L.length) = ⟨r, hr⟩ := rfl
    rw [hcast, List.getLast?_eq_some_getLast (cycleWord_ne_nil L ⟨r, hr⟩),
      getLast_cycleWord, List.getElem?_eq_getElem hr]
  · rw [List.getElem?_eq_none (by simp [hr]), Option.bind_none, List.getElem?_eq_none hr]

/-- The multiset of word lengths of `invertEBWT L` equals the multiset of cycle lengths of
`flPerm L` (one per orbit). -/
theorem lengths_invertEBWT (L : List α) :
    (invertEBWT L).map List.length =
      (orbitMinFinset L).val.map (fun r => Function.minimalPeriod (flPerm L) r) := by
  simp only [invertEBWT, Multiset.map_map, Function.comp_def, length_cycleWord]

/-- Every word `w ∈ invertEBWT L` has length equal to `Function.minimalPeriod (flPerm L) r` for
some `r : Fin L.length`, and conversely every `r : Fin L.length` has its cycle length realized by
some `w ∈ invertEBWT L`. -/
theorem mem_lengths_invertEBWT_iff (L : List α) (d : ℕ) :
    (∃ w ∈ invertEBWT L, w.length = d) ↔
      ∃ r : Fin L.length, Function.minimalPeriod (flPerm L) r = d := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simp only [invertEBWT, Multiset.mem_map, Finset.mem_val, mem_orbitMinFinset] at hw
    obtain ⟨r, _, rfl⟩ := hw
    exact ⟨r, (length_cycleWord L r).symm⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨⟨⟨r₀, hr₀_min⟩, k⟩, ⟨_, hkr⟩, _⟩ := existsUnique_orbitMin L r
    refine ⟨cycleWord L r₀, ?_, ?_⟩
    · simp only [invertEBWT, Multiset.mem_map, Finset.mem_val, mem_orbitMinFinset]
      exact ⟨r₀, hr₀_min, rfl⟩
    · rw [length_cycleWord, ← hkr]
      exact (Function.minimalPeriod_apply_iterate
        (Function.Injective.mem_periodicPts (flPerm L).injective r₀) k).symm

/-- For any multiset `W`, if `ebwt W = L` and `L` has no two equal adjacent characters, then every
row of `ebwtMatrix W` equals the corresponding `cycleWord L r`. -/
theorem ebwtMatrix_eq_cycleWord_of_no_adj_eq {W : Multiset (List α)}
    (hno : ∀ i (hi : i + 1 < (ebwt W).length), (ebwt W)[i]'(by omega) ≠ (ebwt W)[i + 1]'hi) :
    ebwtMatrix W = (List.finRange (ebwt W).length).map (cycleWord (ebwt W)) := by
  set L := ebwt W
  have hlenM : (ebwtMatrix W).length = L.length := (length_ebwt W).symm
  have hprim : ∀ r : Fin L.length, IsPrimitive ((ebwtMatrix W)[r.val]'(by omega)) := by
    intro r
    have hne : (ebwtMatrix W)[r.val]'(by omega) ≠ [] :=
      ne_nil_of_mem_ebwtMatrix (List.getElem_mem _)
    rw [isPrimitive_iff]
    refine ⟨hne, ?_⟩
    rw [isPeriodic_iff]
    rintro ⟨v, e, he, hve⟩
    have hv_ne : v ≠ [] := by
      intro h
      rw [h] at hve
      have := congrArg List.length hve
      rw [length_wordPow, List.length_nil, Nat.mul_zero, List.length_eq_zero_iff] at this
      exact hne this
    have hmemW : (ebwtMatrix W)[r.val]'(by omega) ∈ ebwtRotations W :=
      mem_ebwtMatrix_iff.mp (List.getElem_mem _)
    obtain ⟨w, hwW, hrot⟩ := mem_ebwtRotations_iff.mp hmemW
    obtain ⟨k, hk, hwk⟩ := mem_rotations_iff.mp hrot
    have hvlen_lt : v.length < w.length := by
      have h1 := congrArg List.length (hwk.trans hve)
      rw [List.length_rotate, length_wordPow] at h1
      have hvpos : 0 < v.length := List.length_pos_iff.mpr hv_ne
      nlinarith
    have hrot_eq : ((ebwtMatrix W)[r.val]'(by omega)).rotate v.length =
        (ebwtMatrix W)[r.val]'(by omega) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      rw [List.getElem_rotate]
      simp only [hve, getElem_wordPow]
      congr 1
      have h1 : (i + v.length) % (e * v.length) % v.length = (i + v.length) % v.length :=
        Nat.mod_mul_left_mod _ e v.length
      rw [length_wordPow, h1, Nat.add_mod_right]
    have hcount_rot : 2 ≤ (rotations w).count ((ebwtMatrix W)[r.val]'(by omega)) := by
      let k₂ := (k + v.length) % w.length
      have hk₂_lt : k₂ < w.length := Nat.mod_lt _ (by omega)
      have hk_ne : k ≠ k₂ := by
        intro heq
        have hmod : (k + v.length) % w.length = k := heq.symm
        have hvpos : 0 < v.length := List.length_pos_iff.mpr hv_ne
        by_cases hsum : k + v.length < w.length
        · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
        · have hsub : (k + v.length) % w.length = k + v.length - w.length := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmod; omega
      have hwk₂ : w.rotate k₂ = (ebwtMatrix W)[r.val]'(by omega) := by
        rw [List.rotate_mod, ← List.rotate_rotate, hwk, hrot_eq]
      have hidx1 : (rotations w)[k]'(by simp [hk]) = (ebwtMatrix W)[r.val]'(by omega) := by
        rw [getElem_rotations, hwk]
      have hidx2 : (rotations w)[k₂]'(by simp [hk₂_lt]) = (ebwtMatrix W)[r.val]'(by omega) := by
        rw [getElem_rotations, hwk₂]
      have hlen_r : (rotations w).length = w.length := length_rotations w
      have hsub : 2 ≤ (Finset.univ.filter fun j : Fin (rotations w).length =>
          (rotations w)[j.val] = (ebwtMatrix W)[r.val]'(by omega)).card := by
        have hpair : ({⟨k, by omega⟩, ⟨k₂, by omega⟩} : Finset (Fin (rotations w).length)) ⊆
            Finset.univ.filter fun j : Fin (rotations w).length =>
              (rotations w)[j.val] = (ebwtMatrix W)[r.val]'(by omega) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hj with rfl | rfl
          · exact hidx1
          · exact hidx2
        have hcard2 : ({⟨k, by omega⟩, ⟨k₂, by omega⟩} : Finset (Fin (rotations w).length)).card =
            2 := by
          rw [Finset.card_pair]
          intro h; exact hk_ne (congrArg Fin.val h)
        exact hcard2 ▸ Finset.card_le_card hpair
      have hcnt_eq : (rotations w).count ((ebwtMatrix W)[r.val]'(by omega)) =
          (Finset.univ.filter fun j : Fin (rotations w).length =>
            (rotations w)[j.val] = (ebwtMatrix W)[r.val]'(by omega)).card := by
        rw [List.count_eq_countP]
        have : ∀ l : List (List α), ∀ u : List α,
            l.countP (· == u) = (Finset.univ.filter fun j : Fin l.length => l[j.val] = u).card := by
          intro l u
          induction l with
          | nil => simp
          | cons x xs ih =>
            rw [List.countP_cons, ih, Finset.card_filter, Finset.card_filter]
            have hbi :
                (∑ i : Fin (x :: xs).length, if (x :: xs)[i.val] = u then 1 else 0) =
                  (if x = u then 1 else 0) + ∑ i : Fin xs.length, if xs[i.val] = u then 1 else 0 :=
              Fin.sum_univ_succ (fun i : Fin (xs.length + 1) =>
                if (x :: xs)[i.val] = u then 1 else 0)
            rw [hbi, Nat.add_comm]
            by_cases hxu : x = u <;> simp [hxu]
        exact this _ _
      omega
    have hcount_M : 2 ≤ (ebwtMatrix W).count ((ebwtMatrix W)[r.val]'(by omega)) := by
      have hcoe_cnt : ∀ (l : List (List α)) (u : List α),
          l.count u = Multiset.count u (l : Multiset (List α)) := by
        intro l u
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.count_cons, ih]
          change _ = Multiset.count u (x ::ₘ (xs : Multiset (List α)))
          rw [Multiset.count_cons]
          by_cases hxu : x = u
          · subst hxu; simp
          · simp [hxu, Ne.symm hxu]
      rw [hcoe_cnt, coe_ebwtMatrix]
      obtain ⟨W', rfl⟩ := Multiset.exists_cons_of_mem hwW
      rw [ebwtRotations_cons, Multiset.count_add, ← hcoe_cnt]
      omega
    have hex_ne : ∃ j : Fin (ebwtMatrix W).length, j.val ≠ r.val ∧
        (ebwtMatrix W)[j.val] = (ebwtMatrix W)[r.val]'(by omega) := by
      by_contra hall
      push Not at hall
      have hcnt1 : (ebwtMatrix W).count ((ebwtMatrix W)[r.val]'(by omega)) ≤ 1 := by
        have hle : ∀ (l : List (List α)) (u : List α) (i : ℕ) (hi : i < l.length),
            (∀ j (hj : j < l.length), j ≠ i → l[j] ≠ u) → l.count u ≤ 1 := by
          intro l u i hi huniq
          induction l generalizing i with
          | nil => simp at hi
          | cons x xs ih =>
            cases i with
            | zero =>
              have h0 : xs.count u = 0 := by
                rw [List.count_eq_zero]
                intro hmem
                obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hmem
                exact huniq (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_ne_zero _) hxj
              rw [List.count_cons, h0]
              split_ifs <;> omega
            | succ k =>
              have hx : x ≠ u := huniq 0 (Nat.zero_lt_succ _) (Nat.succ_ne_zero _).symm
              rw [List.count_cons_of_ne hx]
              exact ih k (Nat.lt_of_succ_lt_succ hi) fun j hj hne =>
                huniq (j + 1) (Nat.succ_lt_succ hj) (by omega)
        exact hle _ _ r.val (by omega) fun j hj hne => hall ⟨j, hj⟩ hne
      omega
    obtain ⟨j, hjne, hjeq⟩ := hex_ne
    have hadj : ∃ i : ℕ, ∃ hi : i + 1 < (ebwtMatrix W).length,
        (ebwtMatrix W)[i]'(by omega) = (ebwtMatrix W)[i + 1]'hi := by
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · refine ⟨j.val, by omega, omegaLe_antisymm ?_ ?_⟩
        · exact List.pairwise_iff_getElem.mp (pairwise_ebwtMatrix W) _ _ _ _ (Nat.lt_succ_self _)
        · rw [hjeq]
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
          · have hidx_eq : (ebwtMatrix W)[j.val + 1]'(by omega) =
                (ebwtMatrix W)[r.val]'(by omega) := by congr 1
            rw [hidx_eq]; exact omegaLe_refl _
          · exact List.pairwise_iff_getElem.mp (pairwise_ebwtMatrix W) _ _ _ _ hlt'
      · refine ⟨r.val, by omega, omegaLe_antisymm ?_ ?_⟩
        · exact List.pairwise_iff_getElem.mp (pairwise_ebwtMatrix W) _ _ _ _ (Nat.lt_succ_self _)
        · rw [← hjeq]
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
          · have hidx_eq : (ebwtMatrix W)[r.val + 1]'(by omega) =
                (ebwtMatrix W)[j.val]'(by omega) := by congr 1
            rw [hidx_eq]; exact omegaLe_refl _
          · exact List.pairwise_iff_getElem.mp (pairwise_ebwtMatrix W) _ _ _ _ hlt'
    obtain ⟨i, hi, hi_eq⟩ := hadj
    have hi_L : i + 1 < (ebwt W).length := by rw [length_ebwt]; exact hi
    have hLi : (ebwt W)[i]'(by omega) = (ebwt W)[i + 1]'hi_L := by
      have h1 := getElem?_ebwt W i
      have h2 := getElem?_ebwt W (i + 1)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
      rw [List.getElem?_eq_getElem hi_L, List.getElem?_eq_getElem hi] at h2
      rw [hi_eq] at h1
      exact Option.some.inj (h1.trans h2.symm)
    exact hno i hi_L hLi
  have hrot_fl : ∀ r : Fin L.length,
      ((ebwtMatrix W)[r.val]'(by omega)).rotate 1 =
        (ebwtMatrix W)[(flPerm L r).val]'(by omega) := by
    intro r
    have h := rotate_one_getElem_ebwtMatrix_lfMap W (r := (flPerm L r).val) (by omega)
    have hidx : lfMap (ebwt W) (flPerm L r).val = r.val := by
      change lfMap L (flPerm L r).val = r.val
      rw [← val_lfPerm, flPerm, Equiv.apply_symm_apply]
    simpa [hidx] using h
  have hrot_iter : ∀ (t : ℕ) (r : Fin L.length),
      ((ebwtMatrix W)[r.val]'(by omega)).rotate t =
        (ebwtMatrix W)[((flPerm L)^[t] r).val]'(by omega) := by
    intro t
    induction t with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      rw [← List.rotate_rotate, ih r, hrot_fl]
      congr 1
      exact congrArg Fin.val (Function.iterate_succ_apply' (flPerm L) k r).symm
  refine List.ext_getElem (by simp [hlenM]) fun idx h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_finRange]
  set r : Fin L.length := ⟨idx, by omega⟩
  have hprim_r := (isPrimitive_iff.mp (hprim r)).1
  have hstream : omegaStream ((ebwtMatrix W)[r.val]'(by omega)) hprim_r =
      omegaStream (cycleWord L r) (cycleWord_ne_nil L r) := by
    funext t
    rw [omegaStream_cycleWord, omegaStream_eq_getElem]
    have hhead : ((ebwtMatrix W)[((flPerm L)^[t] r).val]'(by omega)).head? =
        some ((L.mergeSort (· ≤ ·))[((flPerm L)^[t] r).val]'(by
          rw [List.length_mergeSort]; exact ((flPerm L)^[t] r).isLt)) := by
      have h1 := getElem?_ebwtFirst W ((flPerm L)^[t] r).val
      rw [ebwtFirst_eq_mergeSort_ebwt W] at h1
      have hlt_ms : ((flPerm L)^[t] r).val < (L.mergeSort (· ≤ ·)).length := by
        rw [List.length_mergeSort]; exact ((flPerm L)^[t] r).isLt
      change (L.mergeSort (· ≤ ·))[((flPerm L)^[t] r).val]? = _ at h1
      rw [List.getElem?_eq_getElem hlt_ms, List.getElem?_eq_getElem (by omega),
        Option.bind_some] at h1
      exact h1.symm
    rw [← hrot_iter t r] at hhead
    have hlen_pos : 0 < ((ebwtMatrix W)[r.val]'(by omega)).length := List.length_pos_iff.mpr hprim_r
    rw [← List.rotate_mod, List.head?_rotate (Nat.mod_lt t hlen_pos),
      List.getElem?_eq_getElem (Nat.mod_lt t hlen_pos)] at hhead
    exact Option.some.inj hhead
  have hcomm := (omegaStream_eq_iff_append_comm hprim_r (cycleWord_ne_nil L r)).mp hstream
  have hroot := (primitiveRoot_eq_iff_append_comm hprim_r (cycleWord_ne_nil L r)).mpr hcomm
  have h1' := (primitiveRoot_eq_of_isPrimitive_wordPow hprim_r (hprim r) (wordPow_one _).symm).1
  have h2' := (primitiveRoot_eq_of_isPrimitive_wordPow (cycleWord_ne_nil L r)
    (isPrimitive_cycleWord L r) (wordPow_one _).symm).1
  rw [h1', h2'] at hroot
  have hcast : (Fin.cast List.length_finRange ⟨idx, by simpa using h2⟩ : Fin L.length) = r := rfl
  rw [hcast]
  exact hroot

/-- If `ebwt W` has no two equal adjacent characters, then every nonempty `w ∈ W` has length equal
to the cycle length of some orbit of `flPerm (ebwt W)` (hence equal to the length of some word in
`invertEBWT (ebwt W)`). -/
theorem mem_lengths_of_ebwt_no_adj_eq {W : Multiset (List α)}
    (hno : ∀ i (hi : i + 1 < (ebwt W).length), (ebwt W)[i]'(by omega) ≠ (ebwt W)[i + 1]'hi)
    {w : List α} (hwW : w ∈ W) (hwne : w ≠ []) :
    ∃ u ∈ invertEBWT (ebwt W), u.length = w.length := by
  have hw_mem : w ∈ ebwtMatrix W := by
    rw [mem_ebwtMatrix_iff, mem_ebwtRotations_iff]
    refine ⟨w, hwW, mem_rotations_iff.mpr ?_⟩
    exact ⟨0, List.length_pos_iff.mpr hwne, List.rotate_zero w⟩
  rw [ebwtMatrix_eq_cycleWord_of_no_adj_eq hno, List.mem_map] at hw_mem
  obtain ⟨r, _, hwr⟩ := hw_mem
  rw [mem_lengths_invertEBWT_iff]
  exact ⟨r, by rw [← length_cycleWord, hwr]⟩

end Papers.arxiv_2506_04926
