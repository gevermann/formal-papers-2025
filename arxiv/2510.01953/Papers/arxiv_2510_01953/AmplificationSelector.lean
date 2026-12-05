module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, Niklas Galke, Konstantinos
   Meichanetzidis, "Formal Framework for Quantum Advantage", arXiv:2510.01953,
   https://arxiv.org/abs/2510.01953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01953.GapAndAmplification
public import CslibFrontier.Computability.Circuit.Quantum.Reversible
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Empirical Frequency Selector Circuit for Amplification

This module constructs and proves correctness and polynomial-time uniform compilation of the
classical empirical frequency selector (`pickTopJ`) and its reversible quantum embedding used in
Theorem 1 (`Amplification.lean`).
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM Finset

private theorem polyEq {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α → β} (g : α → β) (hf : ComputableInPolyTime f ea eb) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g ea eb := by
  rwa [← funext h]

/-! ### Output Length Bound on `universalTMRunFor` -/

private theorem length_simulate_le (d : Universal.Desc) (x : List ℕ) (s : ℕ) :
    (Universal.simulate d x s).1.length ≤ s := by
  have hstep (k : ℕ) :
      ((Universal.stepOut d x)^[k] (Universal.init d, [])).2.length ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [Universal.stepOut]
      rw [List.length_append]
      have hlen : ((Universal.step d x
          ((Universal.stepOut d x)^[k] (Universal.init d, [])).1).2.toList).length ≤ 1 := by
        cases (Universal.step d x
          ((Universal.stepOut d x)^[k] (Universal.init d, [])).1).2 <;> simp
      omega
  simpa [Universal.simulate] using hstep s

/-- Any output emitted by `universalTMRunFor P s` has length at most `s`. -/
theorem length_mem_universalTMRunFor_le {P out : List Bool} {s : ℕ}
    (h : out ∈ universalTMRunFor P s) : out.length ≤ s := by
  obtain ⟨u, hu, rfl⟩ := mem_universalTMRunFor_iff.mp h
  rw [List.length_map]
  have hlen := length_simulate_le (Universal.decodeDesc (unframe P))
    ((dropFrame P).map Universal.eBit) s
  simpa [hu] using hlen

private theorem length_encList_ge {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    xs.length ≤ (encList enc xs).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, encList_cons, List.length_append, length_frame]
    omega

/-- Decoded quantum circuit dimensions are bounded by the raw encoded output length. -/
theorem le_length_of_decodeQCOutputDesc? {out : List Bool} {n : ℕ}
    {U : QuantumCircuitDesc} (hdec : decodeQCOutputDesc? out = some (n, U)) :
    n ≤ out.length ∧ U.1 ≤ out.length ∧ U.2.length ≤ out.length := by
  have heq := eq_encQCOutputDesc_of_decodeQCOutputDesc? hdec
  rw [heq]
  have hn : n ≤ (encQCOutputDesc (n, U)).length := by
    simp only [encPair_apply, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    omega
  have hw : U.1 ≤ (encQCOutputDesc (n, U)).length := by
    simp only [encPair_apply, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    omega
  have hg : U.2.length ≤ (encQCOutputDesc (n, U)).length := by
    simp only [encPair_apply, List.length_append, length_frame]
    exact (length_encList_ge encGateCode U.2).trans (by omega)
  exact ⟨hn, hw, hg⟩

/-! ### Classical Empirical Frequency Selector (`pickTopJ`) -/

/-- Partition `y` into `N` contiguous bit blocks of width `n`. -/
@[expose] def chunkBits (N n : ℕ) (y : List Bool) : List (List Bool) :=
  (List.range N).map fun m => (y.drop (m * n)).take n

/-- Deduplicate a list of bitstrings preserving first occurrence order. -/
@[expose] def uniqueChunks (chunks : List (List Bool)) : List (List Bool) :=
  (chunks.zipIdx.filter fun p => !(chunks.take p.2).any (fun y => decide (y = p.1))).map Prod.fst

/-- Sort `uniqueChunks chunks` in descending order of frequency inside `chunks`. -/
@[expose] def sortByCountDesc (chunks : List (List Bool)) : List (List Bool) :=
  (uniqueChunks chunks).insertionSort fun a b => decide (chunks.count b ≤ chunks.count a)

/-- Order bitstrings by MSB-first binary value `Cslib.BitString.binaryValue`. -/
@[expose] def lexRank (a b : List Bool) : Bool :=
  decide (Cslib.BitString.binaryValue a ≤ Cslib.BitString.binaryValue b)

/-- Given parameters `(N, n, j, a)` and raw concatenated outcomes `y` of `N` `n`-bit samples,
extract the `j` most frequent distinct strings, sort them by `binaryValue`, and return entry `a`.
-/
@[expose] def pickTopJ (N n j a : ℕ) (y : List Bool) : List Bool :=
  (((sortByCountDesc (chunkBits N n y)).take j).insertionSort fun s₁ s₂ => lexRank s₁ s₂).getD a []

private theorem mem_uniqueChunks_iff {chunks : List (List Bool)} {s : List Bool} :
    s ∈ uniqueChunks chunks ↔ s ∈ chunks := by
  unfold uniqueChunks
  constructor
  · intro hs
    simp only [List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?, Prod.exists] at hs
    rcases hs with ⟨u, i, ⟨hi, _⟩, rfl⟩
    exact List.mem_of_getElem? hi
  · intro hs
    obtain ⟨i, hi, his⟩ := List.getElem_of_mem hs
    have hex : ∃ idx, ∃ _ : idx < chunks.length, chunks[idx] = s := ⟨i, hi, his⟩
    classical
    let i₀ := Nat.find hex
    have hi₀ : ∃ _ : i₀ < chunks.length, chunks[i₀] = s := Nat.find_spec hex
    refine List.mem_map.mpr ⟨(s, i₀), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact List.mem_zipIdx_iff_getElem?.mpr (by simp [hi₀.1, hi₀.2])
    · rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro h
      rw [List.any_eq_true] at h
      rcases h with ⟨y, hy, heq⟩
      obtain ⟨k, hk, hyk⟩ := List.getElem_of_mem hy
      simp only [List.length_take] at hk
      have hk_lt : k < i₀ := (Nat.lt_min.mp hk).1
      have hk_len : k < chunks.length := (Nat.lt_min.mp hk).2
      rw [List.getElem_take] at hyk
      exact Nat.find_min hex hk_lt ⟨hk_len, hyk.trans (of_decide_eq_true heq)⟩

private theorem nodup_uniqueChunks (chunks : List (List Bool)) : (uniqueChunks chunks).Nodup := by
  unfold uniqueChunks
  have hzip : chunks.zipIdx.Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij h
    have := congrArg Prod.snd h
    simp only [List.getElem_zipIdx, Nat.zero_add] at this
    omega
  refine (hzip.filter _).map_on ?_
  rintro ⟨a₁, i₁⟩ hp₁ ⟨a₂, i₂⟩ hp₂ (rfl : a₁ = a₂)
  have hmem₁ := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_mem_filter hp₁)
  have hmem₂ := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_mem_filter hp₂)
  have hflt₁ := List.of_mem_filter hp₁
  have hflt₂ := List.of_mem_filter hp₂
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have ⟨hi₁, ha₁⟩ := List.getElem?_eq_some_iff.mp hmem₁
    have htake : a₁ ∈ chunks.take i₂ := List.mem_take_iff_getElem.mpr ⟨i₁, by omega, ha₁⟩
    have : ((chunks.take i₂).any fun y => decide (y = a₁)) = true :=
      List.any_eq_true.mpr ⟨a₁, htake, decide_eq_true rfl⟩
    simp [this] at hflt₂
  · rfl
  · have ⟨hi₂, ha₂⟩ := List.getElem?_eq_some_iff.mp hmem₂
    have htake : a₁ ∈ chunks.take i₁ := List.mem_take_iff_getElem.mpr ⟨i₂, by omega, ha₂⟩
    have : ((chunks.take i₁).any fun y => decide (y = a₁)) = true :=
      List.any_eq_true.mpr ⟨a₁, htake, decide_eq_true rfl⟩
    simp [this] at hflt₁

private theorem mem_sortByCountDesc_iff {chunks : List (List Bool)} {s : List Bool} :
    s ∈ sortByCountDesc chunks ↔ s ∈ chunks := by
  rw [sortByCountDesc, List.mem_insertionSort, mem_uniqueChunks_iff]

private theorem nodup_sortByCountDesc (chunks : List (List Bool)) :
    (sortByCountDesc chunks).Nodup := by
  unfold sortByCountDesc
  exact (List.perm_insertionSort _ _).nodup_iff.mpr (nodup_uniqueChunks chunks)

private theorem pairwise_sortByCountDesc (chunks : List (List Bool)) :
    (sortByCountDesc chunks).Pairwise fun a b => chunks.count b ≤ chunks.count a := by
  unfold sortByCountDesc
  have hp := List.pairwise_insertionSort
    (r := fun a b : List Bool => decide (chunks.count b ≤ chunks.count a)) (uniqueChunks chunks)
  exact hp.imp fun h => of_decide_eq_true h

theorem chunkBits_of_flatten {N n : ℕ} (ω : Fin N → List Bool)
    (hlen : ∀ k, (ω k).length = n) :
    chunkBits N n ((List.ofFn ω).flatten) = List.ofFn ω := by
  refine List.ext_getElem (by simp [chunkBits]) fun m hm₁ hm₂ => ?_
  have hm : m < N := by simpa [chunkBits] using hm₁
  simp only [chunkBits, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hprefix : (List.ofFn fun k : Fin m => ω ⟨k.1, k.2.trans hm⟩).flatten.length = m * n := by
    rw [List.length_flatten, List.map_ofFn]
    simp only [Function.comp_def, hlen, List.sum_ofFn, Finset.sum_const, Finset.card_fin,
      smul_eq_mul]
  have hsplit : (List.ofFn ω).flatten =
      (List.ofFn fun k : Fin m => ω ⟨k.1, k.2.trans hm⟩).flatten ++
        ω ⟨m, hm⟩ ++
        (List.ofFn fun k : Fin (N - (m + 1)) => ω ⟨m + 1 + k.1, by omega⟩).flatten := by
    have hsplit_ofFn : List.ofFn ω =
        (List.ofFn fun k : Fin m => ω ⟨k.1, k.2.trans hm⟩) ++ [ω ⟨m, hm⟩] ++
          (List.ofFn fun k : Fin (N - (m + 1)) => ω ⟨m + 1 + k.1, by omega⟩) := by
      refine List.ext_getElem (by simp; omega) fun idx h₁ h₂ => ?_
      simp only [List.length_ofFn] at h₁
      simp only [List.getElem_ofFn]
      rcases lt_trichotomy idx m with hlt | rfl | hgt
      · have h1 : idx < ((List.ofFn fun k : Fin m => ω ⟨k.1, k.2.trans hm⟩) ++
            [ω ⟨m, hm⟩]).length := by
          simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega
        have h2 : idx < (List.ofFn fun k : Fin m => ω ⟨k.1, k.2.trans hm⟩).length := by
          simp only [List.length_ofFn]; exact hlt
        rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_ofFn]
      · rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp),
          List.getElem_singleton]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [Nat.add_sub_cancel' (show m + 1 ≤ idx by omega)]
    rw [hsplit_ofFn, List.flatten_append, List.flatten_append, List.flatten_singleton]
  rw [hsplit, List.append_assoc, List.drop_left' hprefix, List.take_left' (hlen _)]

private theorem chunkBits_count_eq {N n : ℕ} (ω : Fin N → Fin n → Bool) (z : Fin n → Bool) :
    (chunkBits N n (List.ofFn fun k => List.ofFn (ω k)).flatten).count (List.ofFn z) =
      (Finset.univ.filter fun k : Fin N => ω k = z).card := by
  rw [chunkBits_of_flatten (fun k => List.ofFn (ω k)) fun _ => by simp, Finset.card_filter]
  have hsum : (∑ k : Fin N, if ω k = z then 1 else 0) =
      ((List.ofFn fun k : Fin N => List.ofFn (ω k)).count (List.ofFn z)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ]
      have hrec := ih (fun k => ω k.succ)
      have hbeq : (List.ofFn (ω 0) == List.ofFn z) = decide (ω 0 = z) := by
        by_cases h : ω 0 = z <;> simp [h, List.ofFn_injective.eq_iff]
      rw [hrec, hbeq]
      by_cases h : ω 0 = z <;> simp [h, Nat.add_comm]
  exact hsum.symm

/-- If the empirical counts separate `L` from `Lᶜ` around `N * thresh`, then `pickTopJ` returns the
`a`-th element of `L` in lexicographic (`binaryValue`) order. -/
theorem pickTopJ_eq_of_separated {N n j a : ℕ} (L : Finset (Fin n → Bool))
    (hj : j = L.card) (thresh : ℝ) (hthresh : 0 ≤ thresh)
    (x₀ : Fin n → Bool) (hxL : x₀ ∈ L)
    (ha_def : a = (L.filter fun z =>
      Cslib.BitString.binaryValue (List.ofFn z) <
        Cslib.BitString.binaryValue (List.ofFn x₀)).card)
    (ω : Fin N → Fin n → Bool)
    (hhi : ∀ z ∈ L, (N : ℝ) * thresh <
      ((Finset.univ.filter fun m => ω m = z).card : ℝ))
    (hlo : ∀ z ∉ L, ((Finset.univ.filter fun m => ω m = z).card : ℝ) <
      (N : ℝ) * thresh) :
    pickTopJ N n j a (List.ofFn fun k => List.ofFn (ω k)).flatten = List.ofFn x₀ := by
  set chunks := chunkBits N n (List.ofFn fun k => List.ofFn (ω k)).flatten
  set sorted := sortByCountDesc chunks
  set Limg : List (List Bool) := L.toList.map List.ofFn
  have hmem_L : ∀ z ∈ L, List.ofFn z ∈ chunks := by
    intro z hz
    have hc : 0 < (Finset.univ.filter fun m => ω m = z).card := by
      have h1 : 0 ≤ (N : ℝ) * thresh := mul_nonneg (Nat.cast_nonneg N) hthresh
      exact_mod_cast h1.trans_lt (hhi z hz)
    rw [← chunkBits_count_eq ω z] at hc
    exact List.count_pos_iff.mp hc
  have hsep : ∀ z₁ ∈ L, ∀ z₂ ∉ L, chunks.count (List.ofFn z₁) > chunks.count (List.ofFn z₂) := by
    intro z₁ hz₁ z₂ hz₂
    rw [chunkBits_count_eq, chunkBits_count_eq]
    have h1 := hhi z₁ hz₁
    have h2 := hlo z₂ hz₂
    exact_mod_cast h2.trans h1
  have hlen_chunks : ∀ s ∈ chunks, ∃ z : Fin n → Bool, s = List.ofFn z := by
    intro s hs
    rw [show chunks = List.ofFn fun k => List.ofFn (ω k) from
      chunkBits_of_flatten (fun k => List.ofFn (ω k)) fun _ => by simp] at hs
    obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem hs
    simp only [List.getElem_ofFn] at hk_eq
    exact ⟨ω ⟨k, by simpa using hk⟩, hk_eq.symm⟩
  have hL_sub_sorted : ∀ z ∈ L, List.ofFn z ∈ sorted := fun z hz =>
    mem_sortByCountDesc_iff.mpr (hmem_L z hz)
  have hj_le_sorted : j ≤ sorted.length := by
    rw [hj]
    have hmap_sub : L.image List.ofFn ⊆ sorted.toFinset := by
      intro s hs
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
      exact List.mem_toFinset.mpr (hL_sub_sorted z hz)
    calc L.card = (L.image List.ofFn).card :=
          (Finset.card_image_of_injective L List.ofFn_injective).symm
      _ ≤ sorted.toFinset.card := Finset.card_le_card hmap_sub
      _ ≤ sorted.length := List.toFinset_card_le sorted
  have htake_sub : ∀ s ∈ sorted.take j, ∃ z ∈ L, s = List.ofFn z := by
    intro s hs
    have hs_sorted : s ∈ sorted := List.mem_of_mem_take hs
    obtain ⟨i, hi_len, hi_eq⟩ := List.getElem_of_mem hs
    have hi_j : i < j := by
      have htake_len : (sorted.take j).length = j := List.length_take_of_le hj_le_sorted
      omega
    have hsi : sorted[i] = s := by
      rw [List.getElem_take] at hi_eq
      exact hi_eq
    have hmem_chunks : s ∈ chunks := mem_sortByCountDesc_iff.mp hs_sorted
    obtain ⟨z, rfl⟩ := hlen_chunks s hmem_chunks
    by_contra hnot
    push Not at hnot
    have hz_not : z ∉ L := fun hzL => hnot z hzL rfl
    have hall_before : ∀ z₁ ∈ L, List.ofFn z₁ ∈ sorted.take i := by
      intro z₁ hz₁
      have hz₁_sorted := hL_sub_sorted z₁ hz₁
      obtain ⟨k, hk_len, hk_eq⟩ := List.getElem_of_mem hz₁_sorted
      by_cases hki : k < i
      · exact List.mem_take_iff_getElem.mpr ⟨k, by omega, hk_eq⟩
      · have hik : i < k := by
          rcases lt_or_eq_of_le (not_lt.mp hki) with hlt | rfl
          · exact hlt
          · have hzz : z = z₁ := List.ofFn_injective (hsi.symm.trans hk_eq)
            exact absurd (hzz ▸ hz₁) hz_not
        have hpair := List.pairwise_iff_getElem.mp (pairwise_sortByCountDesc chunks) i k
          (Nat.lt_of_lt_of_le hi_j hj_le_sorted) hk_len hik
        rw [hsi, hk_eq] at hpair
        have hlt := hsep z₁ hz₁ z hz_not
        omega
    have hsub_i : L.image List.ofFn ⊆ (sorted.take i).toFinset := by
      intro s' hs'
      obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hs'
      exact List.mem_toFinset.mpr (hall_before z₁ hz₁)
    have hcard_i : j ≤ i := calc
      j = L.card := hj
      _ = (L.image List.ofFn).card :=
          (Finset.card_image_of_injective L List.ofFn_injective).symm
      _ ≤ (sorted.take i).toFinset.card := Finset.card_le_card hsub_i
      _ ≤ (sorted.take i).length := List.toFinset_card_le _
      _ ≤ i := List.length_take_le i sorted
    omega
  have htake_perm : (sorted.take j).Perm Limg := by
    have hnd_take : (sorted.take j).Nodup := (nodup_sortByCountDesc chunks).take
    have hnd_Limg : Limg.Nodup := (Finset.nodup_toList L).map List.ofFn_injective
    have hcard_eq : (sorted.take j).length = Limg.length := by
      dsimp only [Limg]
      rw [List.length_take_of_le hj_le_sorted, hj, List.length_map, Finset.length_toList]
    have hsub_take : ∀ s ∈ sorted.take j, s ∈ Limg := by
      intro s hs
      obtain ⟨z, hz, rfl⟩ := htake_sub s hs
      exact List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩
    have hmem_iff : ∀ s, s ∈ sorted.take j ↔ s ∈ Limg := by
      intro s
      refine ⟨hsub_take s, fun hs => ?_⟩
      by_contra hs_not
      have hcard_sub : ((sorted.take j).toFinset).card ≤ (Limg.toFinset.erase s).card := by
        refine Finset.card_le_card fun y hy => ?_
        rw [List.mem_toFinset] at hy
        exact Finset.mem_erase.mpr
          ⟨fun heq => hs_not (heq ▸ hy), List.mem_toFinset.mpr (hsub_take y hy)⟩
      rw [List.toFinset_card_of_nodup hnd_take,
        Finset.card_erase_of_mem (List.mem_toFinset.mpr hs),
        List.toFinset_card_of_nodup hnd_Limg, ← hcard_eq] at hcard_sub
      have hpos : 0 < (sorted.take j).length := Nat.lt_of_lt_of_le
        (by rw [List.length_take_of_le hj_le_sorted, hj]; exact Finset.card_pos.mpr ⟨x₀, hxL⟩)
        le_rfl
      omega
    exact (List.perm_ext_iff_of_nodup hnd_take hnd_Limg).mpr hmem_iff
  unfold pickTopJ
  set sl := (sorted.take j).insertionSort fun s₁ s₂ => lexRank s₁ s₂
  have hperm_sl : sl.Perm Limg := (List.perm_insertionSort _ _).trans htake_perm
  have hx_mem : List.ofFn x₀ ∈ sl :=
    hperm_sl.mem_iff.mpr (List.mem_map.mpr ⟨x₀, Finset.mem_toList.mpr hxL, rfl⟩)
  obtain ⟨pos, hpos_lt, hpos_eq⟩ := List.getElem_of_mem hx_mem
  have hnd_sl : sl.Nodup :=
    hperm_sl.nodup_iff.mpr ((Finset.nodup_toList L).map List.ofFn_injective)
  have : Std.Total fun s₁ s₂ : List Bool => lexRank s₁ s₂ = true := ⟨fun a b => by
    simpa [lexRank] using
      le_total (Cslib.BitString.binaryValue a) (Cslib.BitString.binaryValue b)⟩
  have : IsTrans (List Bool) fun s₁ s₂ => lexRank s₁ s₂ = true := ⟨fun a b c hab hbc => by
    simpa [lexRank] using le_trans (by simpa [lexRank] using hab) (by simpa [lexRank] using hbc)⟩
  have hpw_sl := List.pairwise_insertionSort (r := fun s₁ s₂ => lexRank s₁ s₂) (sorted.take j)
  have ha_eq : pos = a := by
    have hbij : (L.filter fun z => Cslib.BitString.binaryValue (List.ofFn z) <
        Cslib.BitString.binaryValue (List.ofFn x₀)).card = pos := by
      have hset : (L.filter fun z => Cslib.BitString.binaryValue (List.ofFn z) <
          Cslib.BitString.binaryValue (List.ofFn x₀)).image List.ofFn =
          (sl.take pos).toFinset := by
        ext s
        simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨z, ⟨hzL, hlt⟩, rfl⟩
          have hz_sl : List.ofFn z ∈ sl :=
            hperm_sl.mem_iff.mpr (List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hzL, rfl⟩)
          obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem hz_sl
          by_cases hqp : q < pos
          · exact List.mem_take_iff_getElem.mpr ⟨q, by omega, hq_eq⟩
          · have hlt' : Cslib.BitString.binaryValue (List.ofFn z) <
                Cslib.BitString.binaryValue (List.ofFn x₀) := hlt
            rcases eq_or_lt_of_le (not_lt.mp hqp) with rfl | hpq
            · rw [hq_eq] at hpos_eq
              rw [hpos_eq] at hlt'
              exact absurd hlt' (lt_irrefl _)
            · have hrel := List.pairwise_iff_getElem.mp hpw_sl pos q hpos_lt hq_lt hpq
              rw [hpos_eq, hq_eq] at hrel
              have hle : Cslib.BitString.binaryValue (List.ofFn x₀) ≤
                  Cslib.BitString.binaryValue (List.ofFn z) := of_decide_eq_true hrel
              exact absurd hlt' (not_lt_of_ge hle)
        · intro hs_take
          have hs_sl : s ∈ sl := List.mem_of_mem_take hs_take
          have hs_img := hperm_sl.mem_iff.mp hs_sl
          obtain ⟨z, hzL, rfl⟩ := List.mem_map.mp hs_img
          refine ⟨z, ⟨Finset.mem_toList.mp hzL, ?_⟩, rfl⟩
          obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem hs_take
          have hq_pos : q < pos := by
            rw [List.length_take_of_le hpos_lt.le] at hq_lt
            exact hq_lt
          have hrel :=
            List.pairwise_iff_getElem.mp hpw_sl q pos (hq_pos.trans hpos_lt) hpos_lt hq_pos
          have hsq : sl[q] = List.ofFn z := by
            rw [List.getElem_take] at hq_eq
            exact hq_eq
          rw [hsq, hpos_eq] at hrel
          have hle : Cslib.BitString.binaryValue (List.ofFn z) ≤
              Cslib.BitString.binaryValue (List.ofFn x₀) := of_decide_eq_true hrel
          have hne : sl[q] ≠ sl[pos] := (hnd_sl.getElem_inj_iff).not.mpr hq_pos.ne
          rw [hsq, hpos_eq] at hne
          have hval_ne : Cslib.BitString.binaryValue (List.ofFn z) ≠
              Cslib.BitString.binaryValue (List.ofFn x₀) := fun hv =>
            hne (Cslib.BitString.binaryValue_injective_of_length_eq (by simp) hv)
          exact lt_of_le_of_ne hle hval_ne
      calc _ = ((L.filter _).image List.ofFn).card :=
            (Finset.card_image_of_injective _ List.ofFn_injective).symm
        _ = (sl.take pos).toFinset.card := by rw [hset]
        _ = (sl.take pos).length := List.toFinset_card_of_nodup hnd_sl.take
        _ = pos := List.length_take_of_le hpos_lt.le
    omega
  rw [← ha_eq, List.getD_eq_getElem _ _ hpos_lt, hpos_eq]

theorem readBit_classicalRun_shift_of_wellFormed {W n M : ℕ} (hW : n + M ≤ W)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, g.WellFormed M)
    (X : Fin W → Bool) (Y : Fin M → Bool)
    (hXY : ∀ p < M, readBit X (p + n) = readBit Y p) {p : ℕ} (hp : p < M) :
    readBit (GateCode.classicalRun (gs.map (GateCode.shift n)) X) (p + n) =
      readBit (GateCode.classicalRun gs Y) p := by
  induction gs generalizing X Y with
  | nil => simpa using hXY p hp
  | cons g gs ih =>
    obtain ⟨hg₀, hgs'⟩ := List.forall_mem_cons.mp hgs
    rw [List.map_cons, GateCode.classicalRun_cons, GateCode.classicalRun_cons]
    refine ih hgs' _ _ fun q hq => ?_
    rw [GateCode.readBit_classicalStep, GateCode.readBit_classicalStep,
      hXY q hq, GateCode.target_mk]
    have ht_lt : g.2.1 < M := by
      rcases g with ⟨_ | _, t, cs⟩
      · exact hg₀.2.2 _ (List.mem_cons_self ..)
      · exact hg₀.1
    have hc_lt : ∀ c ∈ g.2.2, c < M := by
      intro c hc
      rcases g with ⟨_ | _, t, cs⟩
      · exact hg₀.2.2 _ (List.mem_cons_of_mem _ hc)
      · simp [hg₀.2] at hc
    have ht_iff : (q + n = g.2.1 + n ∧ g.2.1 + n < W) ↔ (q = g.2.1 ∧ g.2.1 < M) := by omega
    have hall : (List.map (fun x => x + n) g.2.2).all (readBit X) = g.2.2.all (readBit Y) := by
      rw [Bool.eq_iff_iff, List.all_map]
      simp only [List.all_eq_true, Function.comp_apply]
      exact ⟨fun h c hc => (hXY c (hc_lt c hc)).symm.trans (h c hc),
        fun h c hc => (hXY c (hc_lt c hc)).trans (h c hc)⟩
    dsimp only [GateCode.shift, GateCode.target, GateCode.controls]
    simp only [ht_iff, hall]

theorem nodup_targets_copyOut (N n M w : ℕ) :
    (((List.range N).flatMap fun k =>
      (List.range n).map fun j =>
        ((false, n + k * n + j, [n + M + k * w + j]) : GateCode)).map GateCode.target).Nodup := by
  have h1 : (((List.range N).flatMap fun k =>
      (List.range n).map fun j =>
        ((false, n + k * n + j, [n + M + k * w + j]) : GateCode)).map GateCode.target) =
      (List.range N).flatMap fun k => (List.range n).map fun j => n + k * n + j := by
    simp [List.map_flatMap, List.map_map, Function.comp_def]
  rw [h1]
  refine List.nodup_flatMap.mpr ⟨fun k _ => (List.nodup_range).map fun a b h => by omega, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro k₁ k₂ hk₁ hk₂ hlt q hq₁ hq₂
  simp only [List.length_range] at hk₁ hk₂
  simp only [List.getElem_range] at hq₁ hq₂
  obtain ⟨j₁, hj₁, hj₁eq⟩ := List.mem_map.mp hq₁
  obtain ⟨j₂, hj₂, hj₂eq⟩ := List.mem_map.mp hq₂
  have hj₁' : j₁ < n := List.mem_range.mp hj₁
  have hj₂' : j₂ < n := List.mem_range.mp hj₂
  have hk_mul : k₁ * n + n ≤ k₂ * n := by
    simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right n hlt
  omega

/-- Parameter tuple `((N, n), (j, a))` for the uniform `pickTopJ` circuit family. -/
abbrev AmpParam := (ℕ × ℕ) × (ℕ × ℕ)

/-- Canonical unary encoding of `AmpParam`. -/
abbrev encAmpP : AmpParam ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encUnary encUnary)

@[fun_prop]
private theorem computableInPolyTime_chunkBits :
    ComputableInPolyTime (fun q : AmpParam × List Bool => chunkBits q.1.1.1 q.1.1.2 q.2)
      (encPair encAmpP encBits) (encList encBits) := by
  unfold chunkBits
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_uniqueChunks :
    ComputableInPolyTime uniqueChunks (encList encBits) (encList encBits) := by
  unfold uniqueChunks
  have hzip : ComputableInPolyTime (fun l : List (List Bool) => l.zipIdx)
      (encList encBits) (encList (encPair encBits encUnary)) :=
    ComputableInPolyTime.zipIdx encBits
  have hfilt : ComputableInPolyTime
      (fun l : List (List Bool) =>
        l.zipIdx.filter fun p => !(l.take p.2).any (fun y => decide (y = p.1)))
      (encList encBits) (encList (encPair encBits encUnary)) := by
    refine ComputableInPolyTime.filterWithInput hzip ?_
    have hl : ComputableInPolyTime
        (fun x : List (List Bool) × (List Bool × ℕ) => x.1)
        (encPair (encList encBits) (encPair encBits encUnary)) (encList encBits) := by fun_prop
    have hp2 : ComputableInPolyTime
        (fun x : List (List Bool) × (List Bool × ℕ) => x.2.2)
        (encPair (encList encBits) (encPair encBits encUnary)) encUnary := by fun_prop
    have htake : ComputableInPolyTime
        (fun x : List (List Bool) × (List Bool × ℕ) => x.1.take x.2.2)
        (encPair (encList encBits) (encPair encBits encUnary)) (encList encBits) :=
      ComputableInPolyTime.listTakeWithInput hl hp2
    have hany : ComputableInPolyTime
        (fun x : List (List Bool) × (List Bool × ℕ) =>
          (x.1.take x.2.2).any fun y => decide (y = x.2.1))
        (encPair (encList encBits) (encPair encBits encUnary)) encBool := by
      refine ComputableInPolyTime.anyWithInput htake ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.fst _ _).snd'.fst')
    exact ComputableInPolyTime.bool_not.comp hany
  exact (ComputableInPolyTime.map (ComputableInPolyTime.fst encBits encUnary)).comp hfilt

@[fun_prop]
theorem computableInPolyTime_pickTopJ :
    ComputableInPolyTime
      (fun q : AmpParam × List Bool => pickTopJ q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair encAmpP encBits) encBits := by
  let encQ := encPair encAmpP encBits
  have hchunks : ComputableInPolyTime
      (fun q : AmpParam × List Bool => chunkBits q.1.1.1 q.1.1.2 q.2)
      encQ (encList encBits) := computableInPolyTime_chunkBits
  have huniq : ComputableInPolyTime
      (fun q : AmpParam × List Bool => uniqueChunks (chunkBits q.1.1.1 q.1.1.2 q.2))
      encQ (encList encBits) := computableInPolyTime_uniqueChunks.comp hchunks
  let rCount : (AmpParam × List Bool) → List Bool → List Bool → Prop :=
    fun q a b => (chunkBits q.1.1.1 q.1.1.2 q.2).count b ≤
      (chunkBits q.1.1.1 q.1.1.2 q.2).count a
  have hrCount : ComputableInPolyTime
      (fun p : ((AmpParam × List Bool) × List Bool) × List Bool =>
        decide (rCount p.1.1 p.1.2 p.2))
      (encCapturedComparison encQ encBits) encBool := by
    have hc1 : ComputableInPolyTime
        (fun p : ((AmpParam × List Bool) × List Bool) × List Bool =>
          (chunkBits p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.2).count p.1.2)
        (encCapturedComparison encQ encBits) encUnary :=
      ComputableInPolyTime.countWithInput (hchunks.comp (by fun_prop)) (by fun_prop)
    have hc2 : ComputableInPolyTime
        (fun p : ((AmpParam × List Bool) × List Bool) × List Bool =>
          (chunkBits p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.2).count p.2)
        (encCapturedComparison encQ encBits) encUnary :=
      ComputableInPolyTime.countWithInput (hchunks.comp (by fun_prop)) (by fun_prop)
    exact polyEq (fun p : ((AmpParam × List Bool) × List Bool) × List Bool =>
        decide (rCount p.1.1 p.1.2 p.2))
      (ComputableInPolyTime.unary_le.comp (hc2.prod hc1)) fun _ => by simp [rCount]
  have hsortC : ComputableInPolyTime
      (fun q : AmpParam × List Bool => sortByCountDesc (chunkBits q.1.1.1 q.1.1.2 q.2))
      encQ (encList encBits) := by
    have hi := ComputableInPolyTime.insertionSortWithInput (r := rCount) huniq hrCount
    exact polyEq _ hi fun q => by
      simp [sortByCountDesc, rCount]
  have hj : ComputableInPolyTime (fun q : AmpParam × List Bool => q.1.2.1) encQ encUnary := by
    fun_prop
  have ha : ComputableInPolyTime (fun q : AmpParam × List Bool => q.1.2.2) encQ encUnary := by
    fun_prop
  have htake : ComputableInPolyTime
      (fun q : AmpParam × List Bool =>
        (sortByCountDesc (chunkBits q.1.1.1 q.1.1.2 q.2)).take q.1.2.1)
      encQ (encList encBits) :=
    ComputableInPolyTime.listTakeWithInput hsortC hj
  let rLex : (AmpParam × List Bool) → List Bool → List Bool → Prop :=
    fun _ a b => Cslib.BitString.binaryValue a ≤ Cslib.BitString.binaryValue b
  have hrLex : ComputableInPolyTime
      (fun p : ((AmpParam × List Bool) × List Bool) × List Bool =>
        decide (rLex p.1.1 p.1.2 p.2))
      (encCapturedComparison encQ encBits) encBool := by
    have hb1 : ComputableInPolyTime
        (fun p : ((AmpParam × List Bool) × List Bool) × List Bool =>
          Cslib.BitString.binaryValue p.1.2)
        (encCapturedComparison encQ encBits) encNat :=
      ComputableInPolyTime.bitsBinaryValue.comp (by fun_prop)
    have hb2 : ComputableInPolyTime
        (fun p : ((AmpParam × List Bool) × List Bool) × List Bool =>
          Cslib.BitString.binaryValue p.2)
        (encCapturedComparison encQ encBits) encNat :=
      ComputableInPolyTime.bitsBinaryValue.comp (by fun_prop)
    exact polyEq (fun p : ((AmpParam × List Bool) × List Bool) × List Bool =>
        decide (rLex p.1.1 p.1.2 p.2))
      (ComputableInPolyTime.binary_le' hb1 hb2) fun _ => by simp [rLex]
  have hsortLex : ComputableInPolyTime
      (fun q : AmpParam × List Bool =>
        ((sortByCountDesc (chunkBits q.1.1.1 q.1.1.2 q.2)).take q.1.2.1).insertionSort
          fun s₁ s₂ => lexRank s₁ s₂)
      encQ (encList encBits) := by
    have hi := ComputableInPolyTime.insertionSortWithInput (r := rLex) htake hrLex
    exact polyEq _ hi fun q => by
      simp [lexRank, rLex]
  exact polyEq _ (ComputableInPolyTime.listGetDWithInput hsortLex ha []) fun _ => rfl

/-! ### Uniform Boolean Compilation & Reversible Embedding Helpers -/

/-- Uniformly compiled polynomial-time boolean circuit family evaluating `pickTopJ`. -/
noncomputable def ampPickCircuitFamily :
    Σ' f : (p : AmpParam) → Circuit signature (p.1.1 * p.1.2) p.1.2,
      ComputableInPolyTime (fun p => (f p).code) encAmpP encCode ∧
      ∀ p (y : Fin (p.1.1 * p.1.2) → Bool) (i : Fin p.1.2),
        (f p).eval interpretation y i =
          (pickTopJ p.1.1 p.1.2 p.2.1 p.2.2 (List.ofFn y)).getD i.1 false := by
  have hn : ComputableInPolyTime (fun p : AmpParam => p.1.1 * p.1.2) encAmpP encUnary := by
    fun_prop
  have hm : ComputableInPolyTime (fun p : AmpParam => p.1.2) encAmpP encUnary := by fun_prop
  have hcs := Classical.choose_spec
    (CircuitValue.exists_uniformCircuitFamily hn hm computableInPolyTime_pickTopJ)
  exact ⟨Classical.choose
    (CircuitValue.exists_uniformCircuitFamily hn hm computableInPolyTime_pickTopJ),
    hcs.1, hcs.2⟩

/-- Raw gate-and-output code of the uniform `pickTopJ` selector circuit. -/
noncomputable def ampPickCode (p : AmpParam) : List (Op × List ℕ) × List ℕ :=
  (ampPickCircuitFamily.1 p).code

@[fun_prop]
theorem computableInPolyTime_ampPickCode :
    ComputableInPolyTime ampPickCode encAmpP encCode :=
  ampPickCircuitFamily.2.1

theorem ampPickCode_evalOutput (p : AmpParam) (y : Fin (p.1.1 * p.1.2) → Bool) (i : Fin p.1.2) :
    evalOutput (List.ofFn y) (ampPickCode p).1 ((ampPickCode p).2.getD i.1 0) =
      (pickTopJ p.1.1 p.1.2 p.2.1 p.2.2 (List.ofFn y)).getD i.1 false := by
  have he := ampPickCircuitFamily.2.2 p y i
  have hout : ((ampPickCircuitFamily.1 p).outputs i).toNat = (ampPickCode p).2.getD i.1 0 := by
    dsimp only [ampPickCode]
    simp [Circuit.code, List.getD_eq_getElem?_getD]
  rw [Circuit.eval_eq_evalOutput, hout] at he
  exact he

/-- Workspace width for the reversible classical evaluation of `pickTopJ`. -/
@[expose] def ampM (N n : ℕ) (code : List (Op × List ℕ) × List ℕ) : ℕ :=
  N * n + code.1.length + 1

/-- Total qubit count of the amplified circuit for `N` copies of a `w`-qubit circuit. -/
@[expose] def ampWidth (N n w : ℕ) (code : List (Op × List ℕ) × List ℕ) : ℕ :=
  n + ampM N n code + N * w

/-- `N` parallel disjoint copies of `gs` placed on workspace qubits `n + ampM + k*w`. -/
@[expose] def ampCopies (N n w : ℕ) (code : List (Op × List ℕ) × List ℕ)
    (gs : List GateCode) : List GateCode :=
  (List.range N).flatMap fun k => gs.map (GateCode.shift (n + ampM N n code + k * w))

/-- Reversible classical post-processing: copy `N * n` output bits, run `Reversible.codes`,
and copy the `n`-bit selected answer onto qubits `0..n-1`. -/
@[expose] def ampPostCodes (N n w : ℕ) (code : List (Op × List ℕ) × List ℕ) : List GateCode :=
  ((List.range N).flatMap fun k =>
      (List.range n).map fun i => (false, n + k * n + i, [n + ampM N n code + k * w + i])) ++
    (Reversible.codes (N * n) (N * n + code.1.length) code.1).map (GateCode.shift n) ++
    ((List.range n).map fun i =>
      (false, i, [n + Reversible.outQubit (N * n + code.1.length) (code.2.getD i 0)]))

/-- Complete gate list of the amplified quantum circuit. -/
@[expose] def ampCodes (N n w : ℕ) (code : List (Op × List ℕ) × List ℕ)
    (gs : List GateCode) : List GateCode :=
  ampCopies N n w code gs ++ ampPostCodes N n w code

theorem isClassical_shift {W n M : ℕ} (hW : n + M ≤ W) {gs : List GateCode}
    (h : GateCode.IsClassical M gs) : GateCode.IsClassical W (gs.map (GateCode.shift n)) := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  obtain ⟨h0, hwf⟩ := h g₀ hg₀
  exact ⟨h0, hwf.shift (by omega)⟩

theorem isClassical_ampPostCodes (N n w : ℕ) (hn : n ≤ w)
    (code : List (Op × List ℕ) × List ℕ) :
    GateCode.IsClassical (ampWidth N n w code) (ampPostCodes N n w code) := by
  set W := ampWidth N n w code
  set M := ampM N n code
  have hW_eq : W = n + M + N * w := rfl
  have hM_eq : M = N * n + code.1.length + 1 := rfl
  refine GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr ⟨?_, ?_⟩, ?_⟩
  · refine GateCode.IsClassical.flatMap fun k hk => fun g hg => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hkN : k < N := List.mem_range.mp hk
    have hin : i < n := List.mem_range.mp hi
    have hlt1 : n + k * n + i < n + N * n := by
      have hmul : k * n + n ≤ N * n := by
        simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right n hkN
      omega
    have hlt2 : n + M + k * w + i < W := by
      have hmul : k * w + w ≤ N * w := by
        simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right w hkN
      have : i < w := lt_of_lt_of_le hin hn
      omega
    refine ⟨rfl, by simp, by simp; omega, ?_⟩
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> omega
  · have hrev : GateCode.IsClassical M (Reversible.codes (N * n) (N * n + code.1.length) code.1) :=
      Reversible.isClassical_codes (W := M) (n := N * n) (z := N * n + code.1.length)
        (gates := code.1) le_rfl (by omega)
    exact isClassical_shift (by omega) hrev
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hin : i < n := List.mem_range.mp hi
    have ho : Reversible.outQubit (N * n + code.1.length) (code.2.getD i 0) ≤
        N * n + code.1.length := Nat.min_le_left _ _
    refine ⟨rfl, by simp, by simp; omega, ?_⟩
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> omega

theorem wellFormed_ampCodes {N n w : ℕ} (hnw : n ≤ w) (_hw : 0 < w)
    (code : List (Op × List ℕ) × List ℕ) {gs : List GateCode} (hgs : ∀ g ∈ gs, g.WellFormed w) :
    QuantumCircuitDesc.WellFormed n (ampWidth N n w code, ampCodes N n w code gs) := by
  refine ⟨by dsimp only [ampWidth, ampM]; omega,
    by dsimp only [ampWidth, ampM]; omega, fun g hg => ?_⟩
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨k, hk, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    have hkN : k < N := List.mem_range.mp hk
    have hmul : k * w + w ≤ N * w := by
      simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right w hkN
    exact (hgs g₀ hg₀).shift (by dsimp only [ampWidth, ampM]; omega)
  · exact (isClassical_ampPostCodes N n w hnw code g hg).2

/-- Equation lemma for `chunkBits`. -/
theorem chunkBits_eq (N n : ℕ) (y : List Bool) :
    chunkBits N n y = (List.range N).map fun m => (y.drop (m * n)).take n := rfl

/-- Equation lemma for `ampM`. -/
theorem ampM_eq (N n : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    ampM N n code = N * n + code.1.length + 1 := rfl

/-- Equation lemma for `ampWidth`. -/
theorem ampWidth_eq (N n w : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    ampWidth N n w code = n + ampM N n code + N * w := rfl

/-- Equation lemma for `ampCopies`. -/
theorem ampCopies_eq (N n w : ℕ) (code : List (Op × List ℕ) × List ℕ) (gs : List GateCode) :
    ampCopies N n w code gs =
      (List.range N).flatMap fun k => gs.map (GateCode.shift (n + ampM N n code + k * w)) := rfl

/-- Equation lemma for `ampPostCodes`. -/
theorem ampPostCodes_eq (N n w : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    ampPostCodes N n w code =
      ((List.range N).flatMap fun k =>
          (List.range n).map fun i => (false, n + k * n + i, [n + ampM N n code + k * w + i])) ++
        (Reversible.codes (N * n) (N * n + code.1.length) code.1).map (GateCode.shift n) ++
        ((List.range n).map fun i =>
          (false, i, [n + Reversible.outQubit (N * n + code.1.length) (code.2.getD i 0)])) := rfl

/-- Equation lemma for `ampCodes`. -/
theorem ampCodes_eq (N n w : ℕ) (code : List (Op × List ℕ) × List ℕ) (gs : List GateCode) :
    ampCodes N n w code gs = ampCopies N n w code gs ++ ampPostCodes N n w code := rfl

end Papers.arxiv_2510_01953
