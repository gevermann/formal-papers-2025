module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Čertík, Andreas Emil Feldmann,
   Jaroslav Nešetřil, Paweł Rzążewski, "On Computational Aspects of Ordered Matching Problems",
   arXiv:2511.23093, https://arxiv.org/abs/2511.23093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2511_23093.Defs
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring

/-!
# Permutation Pattern Matching: NP Membership, Rank Compression, and Grid-Lock Definitions

Formal proof that the **Permutation Pattern Matching** problem (Bose, Buss, and Lubiw, WADS 1993 /
IPL 1998) is `NP`-complete under `Cslib.Complexity.NPComplete`, proved strictly under standard Lean
axioms via a polynomial-time many-one reduction from `Cslib.Complexity.ThreeSAT`.

## Main definitions

* `isPermListBool`: executable polynomial-time test for `IsPermList`.
* `permPatternVerifier`: polynomial-time verifier for `PermutationPatternMatching`.
* `rankList`: converts a duplicate-free list of natural numbers into the unique order-isomorphic
  permutation of `0, ..., n - 1`.
* `threeSATToPermPattern`: polynomial-time reduction from `ThreeSAT` to
  `PermutationPatternMatching` using a 2D diagonal-wall grid-lock gadget.

## Main results

* `permutationPatternMatching_mem_NP`: `PermutationPatternMatching ∈ NP encPermPatternInstance`.
* `polyTimeReducible_ThreeSAT_PermutationPatternMatching`:
  `PolyTimeReducible encCNF encPermPatternInstance ThreeSAT PermutationPatternMatching`.
* `permutationPatternMatching_npComplete`:
  `NPComplete encPermPatternInstance PermutationPatternMatching`.
-/

public section

namespace Papers.arxiv_2511_23093

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Permutation list recognition and NP membership -/

/-- Executable check that `π` lists every element of `0, ..., π.length - 1`. -/
@[expose]
def isPermListBool (π : List ℕ) : Bool :=
  (List.range π.length).all fun k => π.any fun x => decide (x = k)

/-- `isPermListBool π = true` iff `IsPermList π`. -/
theorem isPermListBool_eq_true_iff (π : List ℕ) : isPermListBool π = true ↔ IsPermList π := by
  simp only [isPermListBool, List.all_eq_true, List.mem_range, List.any_eq_true,
    decide_eq_true_eq, isPermList_iff]
  constructor
  · intro h
    have hsub : (List.range π.length).toFinset ⊆ π.toFinset := by
      intro k hk
      rw [List.mem_toFinset, List.mem_range] at hk
      obtain ⟨x, hx, rfl⟩ := h k hk
      exact List.mem_toFinset.mpr hx
    have hcard_le : π.toFinset.card ≤ π.length := List.toFinset_card_le π
    have hrange_card : (List.range π.length).toFinset.card = π.length := by
      rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
    have hcard_eq : π.toFinset.card = π.length :=
      le_antisymm hcard_le (hrange_card ▸ Finset.card_le_card hsub)
    have hnodup : π.Nodup :=
      (Multiset.toFinset_card_eq_card_iff_nodup (m := (π : Multiset ℕ))).mp hcard_eq
    have heq_finset : π.toFinset = (List.range π.length).toFinset :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq, hrange_card])).symm
    exact (List.perm_ext_iff_of_nodup hnodup List.nodup_range).mpr fun k => by
      simpa only [← List.mem_toFinset] using iff_of_eq (congrArg (k ∈ ·) heq_finset)
  · intro h k hk
    exact ⟨k, h.symm.subset (List.mem_range.mpr hk), rfl⟩

/-- `isPermListBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isPermListBool :
    ComputableInPolyTime isPermListBool (encList encNat) encBool := by
  unfold isPermListBool
  have hinner : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.any fun x => decide (x = p.2))
      (encPair (encList encNat) encUnary) encBool := by
    have hdec : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => decide (q.2 = q.1.2))
        (encPair (encPair (encList encNat) encUnary) encNat) encBool :=
      ((snd _ _).beq (unary_to_binary.comp ((snd _ _).comp (fst _ _)))).of_enc_eq
        fun _ => by simp [beq_eq_decide]
    exact anyWithInput (fst _ _) hdec
  exact allWithInput (range.comp (length_list encNat)) hinner

/-- Verifier for `PermutationPatternMatching`: interprets the certificate bits as a subsequence
mask on `x.text` and checks order-isomorphism with `x.pattern`. -/
@[expose]
def permPatternVerifier (p : PermPatternInstance × List Bool) : Bool :=
  let x := p.1
  let w := p.2
  let sub := ((List.range x.text.length).filter fun j => w.getD j false).map
    fun j => x.text.getD j 0
  isPermListBool x.pattern && isPermListBool x.text &&
    decide (sub.length = x.pattern.length) &&
    (List.range x.pattern.length).all fun i =>
      (List.range x.pattern.length).all fun j =>
        decide (x.pattern.getD i 0 < x.pattern.getD j 0) ==
          decide (sub.getD i 0 < sub.getD j 0)

/-- `permPatternVerifier` is a valid NP verifier for `PermutationPatternMatching`. -/
theorem isVerifier_permPatternVerifier :
    IsVerifier encPermPatternInstance Polynomial.X permPatternVerifier
      PermutationPatternMatching := by
  intro x
  rw [mem_permutationPatternMatching_iff]
  simp only [Polynomial.eval_X,
    permPatternVerifier, Bool.and_eq_true, isPermListBool_eq_true_iff, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_decide]
  constructor
  · rintro ⟨hp, ht, ⟨f, hf_mono, hf_ord⟩⟩
    let L := (encPermPatternInstance x).length
    have htext_le : x.text.length ≤ L := by
      have h1 := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) x.text
      have h2 := encPermPatternInstance_text_length_le x
      omega
    let w : List Bool := (List.range L).map fun j =>
      (List.range x.pattern.length).any fun i =>
        if hi : i < x.pattern.length then decide ((f ⟨i, hi⟩).val = j) else false
    let idxs := (List.range x.text.length).filter fun j => w.getD j false
    have hidxs_eq : idxs = List.ofFn (fun i : Fin x.pattern.length => (f i).val) := by
      apply list_eq_of_perm_of_pairwise_lt
      · rw [List.perm_ext_iff_of_nodup ((List.nodup_range).filter _)
          (List.nodup_ofFn.mpr fun a b h => hf_mono.injective (Fin.ext h))]
        intro j
        simp only [List.mem_filter, List.mem_range, List.mem_ofFn, w]
        constructor
        · rintro ⟨hj, hw⟩
          have hjL : j < L := lt_of_lt_of_le hj htext_le
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjL,
            Option.map_some, Option.getD_some, List.any_eq_true, List.mem_range] at hw
          obtain ⟨i, hi, hfi⟩ := hw
          simp only [hi, ↓reduceDIte, decide_eq_true_eq] at hfi
          exact ⟨⟨i, hi⟩, hfi⟩
        · rintro ⟨i, rfl⟩
          refine ⟨(f i).isLt, ?_⟩
          have hjL : (f i).val < L := lt_of_lt_of_le (f i).isLt htext_le
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjL,
            Option.map_some, Option.getD_some, List.any_eq_true, List.mem_range]
          exact ⟨i.val, i.isLt, by simp [i.isLt]⟩
      · exact List.pairwise_lt_range.filter _
      · exact List.pairwise_ofFn.mpr fun a b hab => hf_mono hab
    have hsub_eq : idxs.map (fun j => x.text.getD j 0) =
        List.ofFn (fun i : Fin x.pattern.length => x.text[f i]) := by
      rw [hidxs_eq, List.map_ofFn]
      congr 1; funext i
      dsimp only [Function.comp_def]
      rw [List.getD_eq_getElem _ _ (f i).isLt]
      rfl
    refine ⟨w, by simp [w, L], ⟨⟨hp, ht⟩, by rw [hsub_eq, List.length_ofFn]⟩, fun i hi j hj => ?_⟩
    rw [hsub_eq, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hi),
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hj),
      List.getElem_ofFn, List.getElem_ofFn]
    exact hf_ord ⟨i, hi⟩ ⟨j, hj⟩
  · rintro ⟨w, -, ⟨⟨hp, ht⟩, hlen⟩, hord⟩
    let idxs := (List.range x.text.length).filter fun j => w.getD j false
    have hidxs_len : idxs.length = x.pattern.length := by simpa [idxs] using hlen
    have hidxs_sorted : idxs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hidxs_lt : ∀ i : Fin x.pattern.length, idxs[i.val]'(by omega) < x.text.length := by
      intro i
      have hmem : idxs[i.val]'(by omega) ∈ idxs := List.getElem_mem _
      exact List.mem_range.mp (List.mem_filter.mp hmem).1
    let f : Fin x.pattern.length → Fin x.text.length := fun i =>
      ⟨idxs[i.val]'(by omega), hidxs_lt i⟩
    refine ⟨hp, ht, ⟨f, fun a b hab => ?_, fun a b => ?_⟩⟩
    · exact List.pairwise_iff_getElem.mp hidxs_sorted a.val b.val (by omega) (by omega) hab
    · have ha := hord a.val a.isLt b.val b.isLt
      have hmap_a : a.val < (idxs.map fun j => x.text.getD j 0).length := by
        rw [List.length_map, hidxs_len]; exact a.isLt
      have hmap_b : b.val < (idxs.map fun j => x.text.getD j 0).length := by
        rw [List.length_map, hidxs_len]; exact b.isLt
      change x.pattern.getD a.val 0 < x.pattern.getD b.val 0 ↔
        (idxs.map fun j => x.text.getD j 0).getD a.val 0 <
          (idxs.map fun j => x.text.getD j 0).getD b.val 0 at ha
      rw [List.getD_eq_getElem _ _ a.isLt, List.getD_eq_getElem _ _ b.isLt,
        List.getD_eq_getElem _ _ hmap_a, List.getD_eq_getElem _ _ hmap_b,
        List.getElem_map, List.getElem_map,
        List.getD_eq_getElem _ _ (hidxs_lt a), List.getD_eq_getElem _ _ (hidxs_lt b)] at ha
      exact ha

/-- `permPatternVerifier` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_permPatternVerifier :
    ComputableInPolyTime permPatternVerifier
      (encPair encPermPatternInstance encBits) encBool := by
  unfold permPatternVerifier
  have hidxs : ComputableInPolyTime
      (fun p : PermPatternInstance × List Bool =>
        (List.range p.1.text.length).filter fun j => p.2.getD j false)
      (encPair encPermPatternInstance encBits) (encList encUnary) := by
    have hrange : ComputableInPolyTime
        (fun p : PermPatternInstance × List Bool => List.range p.1.text.length)
        (encPair encPermPatternInstance encBits) (encList encUnary) := by
      fun_prop
    exact filterWithInput hrange (bitsGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) false)
  have hsub : ComputableInPolyTime
      (fun p : PermPatternInstance × List Bool =>
        ((List.range p.1.text.length).filter fun j => p.2.getD j false).map
          fun j => p.1.text.getD j 0)
      (encPair encPermPatternInstance encBits) (encList encNat) := by
    have hget : ComputableInPolyTime
        (fun q : (PermPatternInstance × List Bool) × ℕ => q.1.1.text.getD q.2 0)
        (encPair (encPair encPermPatternInstance encBits) encUnary) encNat := by
      fun_prop
    exact mapWithInput hidxs hget
  have hlen : ComputableInPolyTime
      (fun p : PermPatternInstance × List Bool =>
        decide ((((List.range p.1.text.length).filter fun j => p.2.getD j false).map
          fun j => p.1.text.getD j 0).length = p.1.pattern.length))
      (encPair encPermPatternInstance encBits) encBool :=
    (unary_beq ((length_list encNat).comp hsub)
      ((length_list encNat).comp (encPermPatternInstance_pattern_polyTime
        (fst _ _)))).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hord : ComputableInPolyTime
      (fun p : PermPatternInstance × List Bool =>
        let sub := ((List.range p.1.text.length).filter fun j => p.2.getD j false).map
          fun j => p.1.text.getD j 0
        (List.range p.1.pattern.length).all fun i =>
          (List.range p.1.pattern.length).all fun j =>
            decide (p.1.pattern.getD i 0 < p.1.pattern.getD j 0) ==
              decide (sub.getD i 0 < sub.getD j 0))
      (encPair encPermPatternInstance encBits) encBool := by
    have hsubPair : ComputableInPolyTime
        (fun p : PermPatternInstance × List Bool =>
          (p.1.pattern, ((List.range p.1.text.length).filter fun j => p.2.getD j false).map
            fun j => p.1.text.getD j 0))
        (encPair encPermPatternInstance encBits)
        (encPair (encList encNat) (encList encNat)) :=
      (encPermPatternInstance_pattern_polyTime (fst _ _)).prod hsub
    have hcheck : ComputableInPolyTime
        (fun q : List ℕ × List ℕ =>
          (List.range q.1.length).all fun i =>
            (List.range q.1.length).all fun j =>
              decide (q.1.getD i 0 < q.1.getD j 0) == decide (q.2.getD i 0 < q.2.getD j 0))
        (encPair (encList encNat) (encList encNat)) encBool := by
      have hpair : ComputableInPolyTime
          (fun r : ((List ℕ × List ℕ) × ℕ) × ℕ =>
            decide (r.1.1.1.getD r.1.2 0 < r.1.1.1.getD r.2 0) ==
              decide (r.1.1.2.getD r.1.2 0 < r.1.1.2.getD r.2 0))
          (encPair (encPair (encPair (encList encNat) (encList encNat)) encUnary) encUnary)
          encBool := by
        have hp1 : ComputableInPolyTime
            (fun r : ((List ℕ × List ℕ) × ℕ) × ℕ =>
              decide (r.1.1.1.getD r.1.2 0 < r.1.1.1.getD r.2 0))
            (encPair (encPair (encPair (encList encNat) (encList encNat)) encUnary) encUnary)
            encBool :=
          binary_lt' (by fun_prop) (by fun_prop)
        have hp2 : ComputableInPolyTime
            (fun r : ((List ℕ × List ℕ) × ℕ) × ℕ =>
              decide (r.1.1.2.getD r.1.2 0 < r.1.1.2.getD r.2 0))
            (encPair (encPair (encPair (encList encNat) (encList encNat)) encUnary) encUnary)
            encBool :=
          binary_lt' (by fun_prop) (by fun_prop)
        exact hp1.beq hp2
      have hallj : ComputableInPolyTime
          (fun s : (List ℕ × List ℕ) × ℕ =>
            (List.range s.1.1.length).all fun j =>
              decide (s.1.1.getD s.2 0 < s.1.1.getD j 0) ==
                decide (s.1.2.getD s.2 0 < s.1.2.getD j 0))
          (encPair (encPair (encList encNat) (encList encNat)) encUnary) encBool :=
        allWithInput (range.comp ((length_list encNat).comp ((fst _ _).comp (fst _ _)))) hpair
      exact allWithInput (range.comp ((length_list encNat).comp (fst _ _))) hallj
    exact hcheck.comp hsubPair
  have hp1 : ComputableInPolyTime
      (fun p : PermPatternInstance × List Bool => isPermListBool p.1.pattern)
      (encPair encPermPatternInstance encBits) encBool := by fun_prop
  have hp2 : ComputableInPolyTime
      (fun p : PermPatternInstance × List Bool => isPermListBool p.1.text)
      (encPair encPermPatternInstance encBits) encBool := by fun_prop
  exact bool_and' (bool_and' (bool_and' hp1 hp2) hlen) hord

/-- `PermutationPatternMatching` belongs to `NP`. -/
theorem permutationPatternMatching_mem_NP :
    PermutationPatternMatching ∈ NP encPermPatternInstance :=
  ⟨Polynomial.X, permPatternVerifier, computableInPolyTime_permPatternVerifier,
    isVerifier_permPatternVerifier⟩

/-! ### Rank compression of duplicate-free lists -/

/-- Compress a list of natural numbers to their strictly-smaller counts in the list. -/
@[expose]
def rankList (ys : List ℕ) : List ℕ :=
  ys.map fun y => ys.countP fun z => decide (z < y)

/-- `rankList ys` preserves list length. -/
theorem length_rankList (ys : List ℕ) : (rankList ys).length = ys.length :=
  List.length_map _

/-- `rankList` preserves strict order on any list of natural numbers. -/
theorem rankList_lt_iff {ys : List ℕ} {i j : Fin ys.length} :
    (rankList ys)[i.val]'(by rw [length_rankList]; exact i.isLt) <
      (rankList ys)[j.val]'(by rw [length_rankList]; exact j.isLt) ↔
    ys[i.val] < ys[j.val] := by
  simp only [rankList, List.getElem_map]
  constructor
  · intro hlt
    by_contra hge
    have hle : ys[j.val] ≤ ys[i.val] := Nat.le_of_not_lt hge
    have hmono : ∀ l : List ℕ,
        l.countP (fun z => decide (z < ys[j.val])) ≤
          l.countP (fun z => decide (z < ys[i.val])) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.countP_cons]
        split_ifs <;> simp_all <;> omega
    exact absurd (hmono ys) (not_le_of_gt hlt)
  · intro hlt
    -- `ys[i]` satisfies `< ys[j]` and not `< ys[i]`, while every `z < ys[i]` satisfies `< ys[j]`.
    have hstrict : ∀ l : List ℕ, ys[i.val] ∈ l →
        l.countP (fun z => decide (z < ys[i.val])) <
          l.countP (fun z => decide (z < ys[j.val])) := by
      intro l hmem
      induction l with
      | nil => cases hmem
      | cons a l ih =>
        simp only [List.countP_cons]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · have hmono : ∀ l' : List ℕ,
              l'.countP (fun z => decide (z < ys[i.val])) ≤
                l'.countP (fun z => decide (z < ys[j.val])) := by
            intro l'
            induction l' with
            | nil => simp
            | cons b l' ih2 =>
              simp only [List.countP_cons]
              by_cases hbi : b < ys[i.val]
              · have hbj : b < ys[j.val] := lt_trans hbi hlt
                simp only [hbi, hbj, decide_true, ↓reduceIte]; omega
              · simp only [hbi, decide_false, Bool.false_eq_true, ↓reduceIte]
                split_ifs <;> omega
          have hlt' : ys[i.val] < ys[j.val] := hlt
          have hmono_l := hmono l
          simp only [lt_irrefl, decide_false, hlt', decide_true, Bool.false_eq_true, ↓reduceIte]
          omega
        · have hstep := ih hmem'
          by_cases hai : a < ys[i.val]
          · have haj : a < ys[j.val] := lt_trans hai hlt
            simp only [hai, haj, decide_true, ↓reduceIte]; omega
          · simp only [hai, decide_false, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> omega
    exact hstrict ys (List.getElem_mem _)

/-- `rankList ys` is a valid permutation of `0 .. ys.length - 1` when `ys.Nodup`. -/
theorem isPermList_rankList {ys : List ℕ} (hnd : ys.Nodup) : IsPermList (rankList ys) := by
  rw [← isPermListBool_eq_true_iff, isPermListBool]
  rw [List.all_eq_true]
  intro k hk
  rw [List.mem_range, length_rankList] at hk
  rw [List.any_eq_true]
  -- Sort `ys` increasingly; the `k`-th element has rank `k`.
  let s := ys.mergeSort (· ≤ ·)
  have hperm : s.Perm ys := List.mergeSort_perm ys (· ≤ ·)
  have hsorted : s.Pairwise (· ≤ ·) := (List.sortedLE_mergeSort (l := ys)).pairwise
  have hnd_s : s.Nodup := hperm.nodup_iff.mpr hnd
  have hlt_s : ∀ a b : ℕ, (ha : a < s.length) → (hb : b < s.length) → a < b → s[a] < s[b] := by
    intro a b ha hb hab
    have hle := List.pairwise_iff_getElem.mp hsorted a b ha hb hab
    have hne : s[a] ≠ s[b] := fun heq => (ne_of_lt hab) (hnd_s.getElem_inj_iff.mp heq)
    exact lt_of_le_of_ne hle hne
  have hk_s : k < s.length := by rwa [hperm.length_eq]
  refine ⟨k, List.mem_map.mpr ⟨s[k], hperm.subset (List.getElem_mem hk_s), ?_⟩, decide_eq_true rfl⟩
  rw [hperm.symm.countP_eq]
  have hfilt : s.countP (fun z => decide (z < s[k])) =
      ((List.range s.length).filter fun idx => decide (idx < k)).length := by
    rw [List.countP_eq_length_filter]
    have hmap : s = (List.range s.length).map (fun idx => s.getD idx 0) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
    have hfilt_eq : (s.filter fun z => decide (z < s[k])).length =
        (((List.range s.length).map fun idx => s.getD idx 0).filter
          fun z => decide (z < s[k])).length := by
      congr 1; exact congrArg (List.filter _) hmap
    rw [hfilt_eq, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro idx hidx
    have hidx' : idx < s.length := List.mem_range.mp hidx
    simp only [Function.comp_def, List.getD_eq_getElem _ _ hidx', decide_eq_decide]
    constructor
    · intro hlt
      by_contra hge
      have hge' : k ≤ idx := Nat.le_of_not_lt hge
      rcases lt_or_eq_of_le hge' with hgt | rfl
      · exact not_lt_of_gt (hlt_s k idx hk_s hidx' hgt) hlt
      · exact lt_irrefl _ hlt
    · intro hlt
      exact hlt_s idx k hidx' hk_s hlt
  rw [hfilt]
  have hrf : (List.range s.length).filter (fun idx => decide (idx < k)) = List.range k := by
    apply list_eq_of_perm_of_pairwise_lt
    · rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) List.nodup_range]
      intro idx
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨lt_trans h hk_s, h⟩⟩
    · exact List.pairwise_lt_range.filter _
    · exact List.pairwise_lt_range
  rw [hrf, List.length_range]

/-- `rankList` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rankList :
    ComputableInPolyTime rankList (encList encNat) (encList encNat) := by
  unfold rankList
  have hcount : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.countP fun z => decide (z < p.2))
      (encPair (encList encNat) encNat) encNat :=
    unary_to_binary.comp (countPWithInput (fst _ _)
      ((binary_lt' (snd _ _) ((snd _ _).comp (fst _ _))).of_enc_eq fun _ => by simp))
  exact mapWithInput id' hcount

/-! ### 2D Grid-Lock Reduction from `ThreeSAT` to `PermutationPatternMatching` -/

namespace GridLock

/-- Extract the `m`-th literal (`m ∈ {0, 1, 2}`) of a nonempty clause `c` of length `≤ 3`,
duplicating the head literal when `c` has fewer than `3` literals. -/
@[expose]
def litAt (c : Clause ℕ) (m : ℕ) : Literal ℕ :=
  c.getD m (c.headD (0, false))

/-- Equation lemma for `litAt`. -/
theorem litAt_eq_getD (c : Clause ℕ) (m : ℕ) :
    litAt c m = c.getD m (c.headD (0, false)) := rfl

/-- `litAt c m` belongs to every nonempty clause `c`. -/
theorem litAt_mem {c : Clause ℕ} (hne : c ≠ []) (m : ℕ) : litAt c m ∈ c := by
  unfold litAt
  by_cases hm : m < c.length
  · rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem hm
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hm)]
    cases c with
    | nil => exact absurd rfl hne
    | cons a _ => simp

/-- Every literal of a nonempty clause of length `≤ 3` is `litAt c m` for some `m < 3`. -/
theorem mem_clause_iff_exists_litAt {c : Clause ℕ} (hne : c ≠ []) (hlen : c.length ≤ 3)
    (l : Literal ℕ) : l ∈ c ↔ ∃ m < 3, litAt c m = l := by
  constructor
  · intro hl
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hl
    exact ⟨m, lt_of_lt_of_le hm hlen, by unfold litAt; rw [List.getD_eq_getElem _ _ hm]⟩
  · rintro ⟨m, -, rfl⟩
    exact litAt_mem hne m

/-- Distinct variables of `φ` in order of first occurrence. -/
@[expose]
def distinctVars (φ : CNF ℕ) : List ℕ :=
  selectDistinct φ.vars (List.replicate φ.vars.length true)

/-- Equation lemma for `distinctVars`. -/
theorem distinctVars_eq_selectDistinct (φ : CNF ℕ) :
    distinctVars φ = selectDistinct φ.vars (List.replicate φ.vars.length true) := rfl

/-- Membership characterization of `distinctVars φ`. -/
theorem mem_distinctVars {φ : CNF ℕ} {v : ℕ} : v ∈ distinctVars φ ↔ v ∈ φ.vars :=
  mem_selectDistinct_replicate

/-- `distinctVars φ` has no duplicates. -/
theorem nodup_distinctVars (φ : CNF ℕ) : (distinctVars φ).Nodup :=
  nodup_selectDistinct _ _

/-- Whether variable `i` taking truth value `b` is compatible with choosing literal `m` in
clause `j` of `φ`. -/
@[expose]
def clauseAllowed (φ : CNF ℕ) (vars : List ℕ) (i j m : ℕ) (b : Bool) : Bool :=
  let lit := litAt (φ.getD j []) m
  !(decide (vars.idxOf lit.1 = i) && decide (lit.2 = !b))

/-- Equation lemma for `clauseAllowed`. -/
theorem clauseAllowed_eq_not (φ : CNF ℕ) (vars : List ℕ) (i j m : ℕ) (b : Bool) :
    clauseAllowed φ vars i j m b =
      !(decide (vars.idxOf (litAt (φ.getD j []) m).1 = i) &&
        decide ((litAt (φ.getD j []) m).2 = !b)) := rfl

/-- Wall size `B` chosen strictly larger than the total number of non-wall points in the text. -/
@[expose]
def wallSize (V C : ℕ) : ℕ :=
  4 * V + 6 * C + 6 * V * C + 1

/-- Explicit formula for `wallSize`. -/
theorem wallSize_eq (V C : ℕ) : wallSize V C = 4 * V + 6 * C + 6 * V * C + 1 := rfl

/-- Vertical offset capacity inside each non-wall strip. -/
@[expose]
def stripCap (V : ℕ) : ℕ :=
  6 * V + 10

/-- Explicit formula for `stripCap`. -/
theorem stripCap_eq (V : ℕ) : stripCap V = 6 * V + 10 := rfl

/-- Total vertical stride per `(wall, strip)` pair. -/
@[expose]
def stride (V C : ℕ) : ℕ :=
  wallSize V C + stripCap V

/-- Explicit formula for `stride`. -/
theorem stride_eq (V C : ℕ) : stride V C = wallSize V C + stripCap V := rfl

/-- Wall `t` consists of `B` increasing `y`-coordinates in `[t * Stride, t * Stride + B)`. -/
@[expose]
def wallYs (V C t : ℕ) : List ℕ :=
  (List.range (wallSize V C)).map fun k => t * stride V C + k

/-- Explicit formula for `wallYs`. -/
theorem wallYs_eq_map (V C t : ℕ) :
    wallYs V C t = (List.range (wallSize V C)).map fun k => t * stride V C + k := rfl

/-- Base `y`-coordinate of non-wall strip `s`: `s * Stride + B`. -/
@[expose]
def stripBase (V C s : ℕ) : ℕ :=
  s * stride V C + wallSize V C

/-- Explicit formula for `stripBase`. -/
theorem stripBase_eq (V C s : ℕ) : stripBase V C s = s * stride V C + wallSize V C := rfl

/-- Non-wall `y`-coordinates of the pattern in `x`-strip `t`. -/
@[expose]
def patternStripYs (V C t : ℕ) : List ℕ :=
  let sVar := V + C + 2 + t
  let cBase (j : ℕ) := stripBase V C (2 * V + C + 2 + j)
  if t < V then
    [stripBase V C sVar + 1] ++
      ((List.range C).map fun j => cBase j + 2 * t + 1) ++
      [stripBase V C sVar]
  else if t < V + C then
    let j := t - V
    [cBase j + 2 * V + 1, cBase j]
  else []

/-- Explicit branched formula for `patternStripYs`. -/
theorem patternStripYs_eq_ite (V C t : ℕ) :
    patternStripYs V C t =
      if t < V then
        [stripBase V C (V + C + 2 + t) + 1] ++
          ((List.range C).map fun j => stripBase V C (2 * V + C + 2 + j) + 2 * t + 1) ++
          [stripBase V C (V + C + 2 + t)]
      else if t < V + C then
        [stripBase V C (2 * V + C + 2 + (t - V)) + 2 * V + 1,
          stripBase V C (2 * V + C + 2 + (t - V))]
      else [] := rfl

/-- Non-wall `y`-coordinates of the text in `x`-strip `t`. -/
@[expose]
def textStripYs (φ : CNF ℕ) (vars : List ℕ) (V C t : ℕ) : List ℕ :=
  let sVar := V + C + 2 + t
  let cBase (j : ℕ) := stripBase V C (2 * V + C + 2 + j)
  if t < V then
    [stripBase V C sVar + 1] ++
      ((List.range C).flatMap fun j =>
        [0, 1, 2].flatMap fun m =>
          if clauseAllowed φ vars t j m false then
            [cBase j + m * (2 * V + 2) + 2 * t + 1]
          else []) ++
      [stripBase V C sVar] ++
      [stripBase V C sVar + 3] ++
      ((List.range C).flatMap fun j =>
        [0, 1, 2].flatMap fun m =>
          if clauseAllowed φ vars t j m true then
            [cBase j + m * (2 * V + 2) + 2 * t + 2]
          else []) ++
      [stripBase V C sVar + 2]
  else if t < V + C then
    let j := t - V
    [0, 1, 2].flatMap fun m =>
      [cBase j + m * (2 * V + 2) + 2 * V + 1, cBase j + m * (2 * V + 2)]
  else []

/-- Explicit branched formula for `textStripYs`. -/
theorem textStripYs_eq_ite (φ : CNF ℕ) (vars : List ℕ) (V C t : ℕ) :
    textStripYs φ vars V C t =
      if t < V then
        [stripBase V C (V + C + 2 + t) + 1] ++
          ((List.range C).flatMap fun j =>
            [0, 1, 2].flatMap fun m =>
              if clauseAllowed φ vars t j m false then
                [stripBase V C (2 * V + C + 2 + j) + m * (2 * V + 2) + 2 * t + 1]
              else []) ++
          [stripBase V C (V + C + 2 + t)] ++
          [stripBase V C (V + C + 2 + t) + 3] ++
          ((List.range C).flatMap fun j =>
            [0, 1, 2].flatMap fun m =>
              if clauseAllowed φ vars t j m true then
                [stripBase V C (2 * V + C + 2 + j) + m * (2 * V + 2) + 2 * t + 2]
              else []) ++
          [stripBase V C (V + C + 2 + t) + 2]
      else if t < V + C then
        [0, 1, 2].flatMap fun m =>
          [stripBase V C (2 * V + C + 2 + (t - V)) + m * (2 * V + 2) + 2 * V + 1,
            stripBase V C (2 * V + C + 2 + (t - V)) + m * (2 * V + 2)]
      else [] := rfl

/-- Complete list of `y`-coordinates of the pattern in `x`-order. -/
@[expose]
def patternYs (V C : ℕ) : List ℕ :=
  let K := 2 * V + 2 * C + 2
  ((List.range K).flatMap fun t => wallYs V C t ++ patternStripYs V C t) ++ wallYs V C K

/-- Explicit formula for `patternYs`. -/
theorem patternYs_eq_append (V C : ℕ) :
    patternYs V C =
      ((List.range (2 * V + 2 * C + 2)).flatMap fun t =>
        wallYs V C t ++ patternStripYs V C t) ++ wallYs V C (2 * V + 2 * C + 2) := rfl

/-- Complete list of `y`-coordinates of the text in `x`-order. -/
@[expose]
def textYs (φ : CNF ℕ) (vars : List ℕ) (V C : ℕ) : List ℕ :=
  let K := 2 * V + 2 * C + 2
  ((List.range K).flatMap fun t => wallYs V C t ++ textStripYs φ vars V C t) ++ wallYs V C K

/-- Explicit formula for `textYs`. -/
theorem textYs_eq_append (φ : CNF ℕ) (vars : List ℕ) (V C : ℕ) :
    textYs φ vars V C =
      ((List.range (2 * V + 2 * C + 2)).flatMap fun t =>
        wallYs V C t ++ textStripYs φ vars V C t) ++ wallYs V C (2 * V + 2 * C + 2) := rfl

/-- The polynomial-time reduction from `ThreeSAT` to `PermutationPatternMatching`. -/
@[expose]
def threeSATToPermPattern (φ : CNF ℕ) : PermPatternInstance :=
  if !(φ.all fun c => decide (c.length ≤ 3)) || φ.any List.isEmpty then
    ⟨[1, 0], [0, 1]⟩
  else if φ.isEmpty then
    ⟨[0], [0]⟩
  else
    let vars := distinctVars φ
    let V := vars.length
    let C := φ.length
    ⟨rankList (patternYs V C), rankList (textYs φ vars V C)⟩

/-- Explicit branched formula for `threeSATToPermPattern`. -/
theorem threeSATToPermPattern_eq_ite (φ : CNF ℕ) :
    threeSATToPermPattern φ =
      if !(φ.all fun c => decide (c.length ≤ 3)) || φ.any List.isEmpty then
        ⟨[1, 0], [0, 1]⟩
      else if φ.isEmpty then
        ⟨[0], [0]⟩
      else
        ⟨rankList (patternYs (distinctVars φ).length φ.length),
          rankList (textYs φ (distinctVars φ) (distinctVars φ).length φ.length)⟩ := rfl

/-! #### Arithmetic and `Nodup` properties of `patternYs` and `textYs` -/

/-- Helper `wallSize_pos` for the 2D Grid-Lock reduction. -/
theorem wallSize_pos (V C : ℕ) : 0 < wallSize V C := by
  unfold wallSize; omega

/-- Helper `wallSize_lt_stride` for the 2D Grid-Lock reduction. -/
theorem wallSize_lt_stride (V C : ℕ) : wallSize V C < stride V C := by
  unfold stride stripCap; omega

/-- Helper `stride_pos` for the 2D Grid-Lock reduction. -/
theorem stride_pos (V C : ℕ) : 0 < stride V C :=
  lt_trans (wallSize_pos V C) (wallSize_lt_stride V C)

/-- Helper `length_wallYs` for the 2D Grid-Lock reduction. -/
theorem length_wallYs (V C t : ℕ) : (wallYs V C t).length = wallSize V C := by
  simp [wallYs]

/-- Helper `mem_wallYs_iff` for the 2D Grid-Lock reduction. -/
theorem mem_wallYs_iff {V C t y : ℕ} :
    y ∈ wallYs V C t ↔ ∃ k < wallSize V C, y = t * stride V C + k := by
  simp [wallYs, eq_comm]

/-- Helper `mem_wallYs_bounds` for the 2D Grid-Lock reduction. -/
theorem mem_wallYs_bounds {V C t y : ℕ} (hy : y ∈ wallYs V C t) :
    t * stride V C ≤ y ∧ y < t * stride V C + wallSize V C := by
  obtain ⟨k, hk, rfl⟩ := mem_wallYs_iff.mp hy
  omega

/-- Helper `mem_wallYs_div_mod` for the 2D Grid-Lock reduction. -/
theorem mem_wallYs_div_mod {V C t y : ℕ} (hy : y ∈ wallYs V C t) :
    y / stride V C = t ∧ y % stride V C < wallSize V C := by
  obtain ⟨k, hk, rfl⟩ := mem_wallYs_iff.mp hy
  have hlt : k < stride V C := lt_trans hk (wallSize_lt_stride V C)
  have hpos := stride_pos V C
  rw [Nat.mul_comm t (stride V C), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  exact ⟨rfl, hk⟩

/-- Helper `stripBase_add_bounds` for the 2D Grid-Lock reduction. -/
theorem stripBase_add_bounds {V C s off : ℕ} (hoff : off < stripCap V) :
    s * stride V C + wallSize V C ≤ stripBase V C s + off ∧
      stripBase V C s + off < (s + 1) * stride V C := by
  unfold stripBase stride
  rw [Nat.succ_mul]
  omega

/-- Helper `stripBase_add_div_mod` for the 2D Grid-Lock reduction. -/
theorem stripBase_add_div_mod {V C s off : ℕ} (hoff : off < stripCap V) :
    (stripBase V C s + off) / stride V C = s ∧
      (stripBase V C s + off) % stride V C = wallSize V C + off := by
  have hlt : wallSize V C + off < stride V C := by unfold stride; omega
  have hpos := stride_pos V C
  have heq : stripBase V C s + off = stride V C * s + (wallSize V C + off) := by
    unfold stripBase; ring
  rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  exact ⟨rfl, rfl⟩

/-- Helper `nodup_wallYs` for the 2D Grid-Lock reduction. -/
theorem nodup_wallYs (V C t : ℕ) : (wallYs V C t).Nodup := by
  unfold wallYs
  exact List.nodup_range.map (fun _ _ h => by omega)

/-- Every element of `textStripYs` is a non-wall point of the form `stripBase V C s + off` with
`off < stripCap V`, and specifically determines its `(s, off)` pair. -/
theorem mem_textStripYs_nonwall {φ : CNF ℕ} {vars : List ℕ} {V C t y : ℕ}
    (hy : y ∈ textStripYs φ vars V C t) :
    ∃ s off, (V + C + 2 ≤ s ∧ s < 2 * V + 2 * C + 2) ∧ off < stripCap V ∧
      y = stripBase V C s + off := by
  unfold textStripYs at hy
  split_ifs at hy with h1 h2
  · simp only [List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with ((((rfl | ⟨j, hj, m, hm, hmem⟩) | rfl) | rfl) |
        ⟨j, hj, m, hm, hmem⟩) | rfl
    · exact ⟨V + C + 2 + t, 1, ⟨by omega, by omega⟩, by unfold stripCap; omega, rfl⟩
    · split_ifs at hmem
      · simp only [List.mem_singleton] at hmem
        exact ⟨2 * V + C + 2 + j, m * (2 * V + 2) + 2 * t + 1, ⟨by omega, by omega⟩,
          by rcases hm with rfl | rfl | rfl <;> unfold stripCap <;> omega, by omega⟩
      · simp at hmem
    · exact ⟨V + C + 2 + t, 0, ⟨by omega, by omega⟩, by unfold stripCap; omega, by omega⟩
    · exact ⟨V + C + 2 + t, 3, ⟨by omega, by omega⟩, by unfold stripCap; omega, rfl⟩
    · split_ifs at hmem
      · simp only [List.mem_singleton] at hmem
        exact ⟨2 * V + C + 2 + j, m * (2 * V + 2) + 2 * t + 2, ⟨by omega, by omega⟩,
          by rcases hm with rfl | rfl | rfl <;> unfold stripCap <;> omega, by omega⟩
      · simp at hmem
    · exact ⟨V + C + 2 + t, 2, ⟨by omega, by omega⟩, by unfold stripCap; omega, rfl⟩
  · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain ⟨m, hm, hmem⟩ := hy
    rcases hmem with rfl | rfl
    · exact ⟨2 * V + C + 2 + (t - V), m * (2 * V + 2) + 2 * V + 1, ⟨by omega, by omega⟩,
        by rcases hm with rfl | rfl | rfl <;> unfold stripCap <;> omega, by omega⟩
    · exact ⟨2 * V + C + 2 + (t - V), m * (2 * V + 2), ⟨by omega, by omega⟩,
        by rcases hm with rfl | rfl | rfl <;> unfold stripCap <;> omega, by omega⟩
  · simp at hy

/-- Helper `mem_patternStripYs_nonwall` for the 2D Grid-Lock reduction. -/
theorem mem_patternStripYs_nonwall {V C t y : ℕ} (hy : y ∈ patternStripYs V C t) :
    ∃ s off, (V + C + 2 ≤ s ∧ s < 2 * V + 2 * C + 2) ∧ off < stripCap V ∧
      y = stripBase V C s + off := by
  unfold patternStripYs at hy
  split_ifs at hy with h1 h2
  · simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hy
    rcases hy with (rfl | ⟨j, hj, rfl⟩) | rfl
    · exact ⟨V + C + 2 + t, 1, ⟨by omega, by omega⟩, by unfold stripCap; omega, rfl⟩
    · exact ⟨2 * V + C + 2 + j, 2 * t + 1, ⟨by omega, by omega⟩,
        by unfold stripCap; omega, rfl⟩
    · exact ⟨V + C + 2 + t, 0, ⟨by omega, by omega⟩, by unfold stripCap; omega, by omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨2 * V + C + 2 + (t - V), 2 * V + 1, ⟨by omega, by omega⟩,
        by unfold stripCap; omega, rfl⟩
    · exact ⟨2 * V + C + 2 + (t - V), 0, ⟨by omega, by omega⟩,
        by unfold stripCap; omega, by omega⟩
  · simp at hy

/-- Helper `mem_textStripYs_div_mod` for the 2D Grid-Lock reduction. -/
theorem mem_textStripYs_div_mod {φ : CNF ℕ} {vars : List ℕ} {V C t y : ℕ}
    (hy : y ∈ textStripYs φ vars V C t) :
    y % stride V C ≥ wallSize V C ∧
      V + C + 2 ≤ y / stride V C ∧ y / stride V C < 2 * V + 2 * C + 2 := by
  obtain ⟨s, off, hs, hoff, rfl⟩ := mem_textStripYs_nonwall hy
  obtain ⟨hdiv, hmod⟩ := stripBase_add_div_mod (C := C) hoff
  rw [hdiv, hmod]
  exact ⟨by omega, hs.1, hs.2⟩

/-- Helper `mem_patternStripYs_div_mod` for the 2D Grid-Lock reduction. -/
theorem mem_patternStripYs_div_mod {V C t y : ℕ} (hy : y ∈ patternStripYs V C t) :
    y % stride V C ≥ wallSize V C ∧
      V + C + 2 ≤ y / stride V C ∧ y / stride V C < 2 * V + 2 * C + 2 := by
  obtain ⟨s, off, hs, hoff, rfl⟩ := mem_patternStripYs_nonwall hy
  obtain ⟨hdiv, hmod⟩ := stripBase_add_div_mod (C := C) hoff
  rw [hdiv, hmod]
  exact ⟨by omega, hs.1, hs.2⟩

/-- Pointwise comparison of mapped `ℕ`-list sums. -/
theorem list_sum_map_le {α : Type*} {l : List α} {f g : α → ℕ}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Helper `length_textStripYs_le` for the 2D Grid-Lock reduction. -/
theorem length_textStripYs_le (φ : CNF ℕ) (vars : List ℕ) (V C t : ℕ) :
    (textStripYs φ vars V C t).length ≤
      if t < V then 4 + 6 * C else if t < V + C then 6 else 0 := by
  unfold textStripYs
  split_ifs with h1 h2
  · have hflat : ∀ b : Bool,
        ((List.range C).flatMap fun j =>
          [0, 1, 2].flatMap fun m =>
            if clauseAllowed φ vars t j m b then
              [stripBase V C (2 * V + C + 2 + j) + m * (2 * V + 2) + 2 * t +
                (if b then 2 else 1)]
            else []).length ≤ 3 * C := by
      intro b
      rw [List.length_flatMap]
      calc ((List.range C).map fun j =>
              ([0, 1, 2].flatMap fun m =>
                if clauseAllowed φ vars t j m b then
                  [stripBase V C (2 * V + C + 2 + j) + m * (2 * V + 2) + 2 * t +
                    (if b then 2 else 1)]
                else []).length).sum
          ≤ ((List.range C).map fun _ => 3).sum := by
            apply list_sum_map_le
            intro j _
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
            split_ifs <;> simp
        _ = 3 * C := by
            have hrep : ((List.range C).map fun _ => 3) = List.replicate C 3 := by
              apply List.ext_getElem (by simp)
              intro i hi _; simp
            rw [hrep, List.sum_replicate_nat, Nat.mul_comm]
    have hF := hflat false
    have hT := hflat true
    simp only [Bool.false_eq_true, ↓reduceIte] at hF hT
    simp only [List.length_append, List.length_singleton]
    omega
  · simp [List.flatMap_cons, List.flatMap_nil]
  · simp

/-- Total number of non-wall elements in `textYs` is strictly less than `wallSize V C`. -/
theorem sum_length_textStripYs_lt (φ : CNF ℕ) (vars : List ℕ) (V C : ℕ) :
    ((List.range (2 * V + 2 * C + 2)).map fun t =>
      (textStripYs φ vars V C t).length).sum < wallSize V C := by
  have hle : ((List.range (2 * V + 2 * C + 2)).map fun t =>
      (textStripYs φ vars V C t).length).sum ≤
      ((List.range (2 * V + 2 * C + 2)).map fun t =>
        if t < V then 4 + 6 * C else if t < V + C then 6 else 0).sum :=
    list_sum_map_le fun t _ => length_textStripYs_le φ vars V C t
  have hsum : ((List.range (2 * V + 2 * C + 2)).map fun t =>
      if t < V then 4 + 6 * C else if t < V + C then 6 else 0).sum =
      4 * V + 6 * C + 6 * V * C := by
    have hdecomp : 2 * V + 2 * C + 2 = V + (C + (V + C + 2)) := by omega
    rw [hdecomp, List.range_add, List.map_append, List.sum_append,
      List.range_add, List.map_append, List.map_append, List.sum_append,
      List.map_map, List.map_map]
    have h1 : ((List.range V).map fun t =>
        if t < V then 4 + 6 * C else if t < V + C then 6 else 0).sum = V * (4 + 6 * C) := by
      have : ((List.range V).map fun t =>
          if t < V then 4 + 6 * C else if t < V + C then 6 else 0) =
          List.replicate V (4 + 6 * C) := by
        apply List.ext_getElem (by simp)
        intro i hi _
        simp only [List.length_map, List.length_range] at hi
        simp [hi]
      rw [this, List.sum_replicate_nat]
    have h2 : ((List.range C).map fun k =>
        if V + k < V then 4 + 6 * C else if V + k < V + C then 6 else 0).sum = C * 6 := by
      have : ((List.range C).map fun k =>
          if V + k < V then 4 + 6 * C else if V + k < V + C then 6 else 0) =
          List.replicate C 6 := by
        apply List.ext_getElem (by simp)
        intro i hi _
        simp only [List.length_map, List.length_range] at hi
        have hlt : ¬(V + i < V) := by omega
        have hlt2 : V + i < V + C := by omega
        rw [List.getElem_map, List.getElem_range, List.getElem_replicate]
        simp only [hlt, hlt2, ↓reduceIte]
      rw [this, List.sum_replicate_nat]
    have h2' : ((List.range C).map
        ((fun t => if t < V then 4 + 6 * C else if t < V + C then 6 else 0) ∘ (V + ·))).sum =
        C * 6 := by
      simpa [Function.comp_def] using h2
    have h3' : ((List.range (V + C + 2)).map
        (((fun t => if t < V then 4 + 6 * C else if t < V + C then 6 else 0) ∘ (V + ·)) ∘
          (C + ·))).sum = 0 := by
      apply List.sum_eq_zero_iff_forall_eq_nat.mpr
      intro x hx
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      simp only [Function.comp_def]
      have h1' : ¬(V + (C + k) < V) := by omega
      have h2' : ¬(V + (C + k) < V + C) := by omega
      simp only [h1', h2', ↓reduceIte]
    rw [List.map_map, h1, h2', h3']
    ring
  unfold wallSize
  omega

/-- Helper: `textStripYs` is duplicate-free for each `t`, and disjoint across distinct `t`. -/
theorem nodup_textStripYs (φ : CNF ℕ) (vars : List ℕ) (V C t : ℕ) :
    (textStripYs φ vars V C t).Nodup := by
  unfold textStripYs
  split_ifs with h1 h2
  · -- `t < V`: check offsets inside variable strip `sVar` and clause strips `cBase j`.
    have hinner : ∀ (b : Bool),
        ((List.range C).flatMap fun j =>
          [0, 1, 2].flatMap fun m =>
            if clauseAllowed φ vars t j m b then
              [stripBase V C (2 * V + C + 2 + j) + m * (2 * V + 2) + 2 * t +
                (if b then 2 else 1)]
            else []).Nodup := by
      intro b
      rw [List.nodup_flatMap]
      refine ⟨fun j _ => ?_,
        List.nodup_range.pairwise_of_forall_ne fun j₁ _ j₂ _ hne x hx₁ hx₂ => ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun m _ => by split_ifs <;> simp,
          (by decide : ([0, 1, 2] : List ℕ).Nodup).pairwise_of_forall_ne
            fun m₁ hm₁ m₂ hm₂ hne x hx₁ hx₂ => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
        by_cases hc1 : clauseAllowed φ vars t j m₁ b = true
        · by_cases hc2 : clauseAllowed φ vars t j m₂ b = true
          · simp only [hc1, hc2, ↓reduceIte, List.mem_singleton] at hx₁ hx₂
            have hrew : stripBase V C (2 * V + C + 2 + j) + m₁ * (2 * V + 2) + 2 * t +
                (if b then 2 else 1) =
                stripBase V C (2 * V + C + 2 + j) +
                  (m₁ * (2 * V + 2) + 2 * t + (if b then 2 else 1)) := by omega
            have hrew₂ : stripBase V C (2 * V + C + 2 + j) + m₂ * (2 * V + 2) + 2 * t +
                (if b then 2 else 1) =
                stripBase V C (2 * V + C + 2 + j) +
                  (m₂ * (2 * V + 2) + 2 * t + (if b then 2 else 1)) := by omega
            rw [hx₁, hrew] at hx₂
            rw [hrew₂] at hx₂
            have heq_off : m₁ * (2 * V + 2) = m₂ * (2 * V + 2) := by omega
            exact hne (Nat.eq_of_mul_eq_mul_right (by omega) heq_off)
          · simp [hc2] at hx₂
        · simp [hc1] at hx₁
      · simp only [List.mem_flatMap] at hx₁ hx₂
        obtain ⟨m₁, hm₁, hmem₁⟩ := hx₁
        obtain ⟨m₂, hm₂, hmem₂⟩ := hx₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
        by_cases hc1 : clauseAllowed φ vars t j₁ m₁ b = true
        · by_cases hc2 : clauseAllowed φ vars t j₂ m₂ b = true
          · simp only [hc1, hc2, ↓reduceIte, List.mem_singleton] at hmem₁ hmem₂
            have h1' : m₁ * (2 * V + 2) + 2 * t + (if b then 2 else 1) < stripCap V := by
              cases b <;> rcases hm₁ with rfl | rfl | rfl <;> unfold stripCap <;> simp <;> omega
            have h2' : m₂ * (2 * V + 2) + 2 * t + (if b then 2 else 1) < stripCap V := by
              cases b <;> rcases hm₂ with rfl | rfl | rfl <;> unfold stripCap <;> simp <;> omega
            have hd₁ := (stripBase_add_div_mod (V := V) (C := C) (s := 2 * V + C + 2 + j₁) h1').1
            have hd₂ := (stripBase_add_div_mod (V := V) (C := C) (s := 2 * V + C + 2 + j₂) h2').1
            have hx' : stripBase V C (2 * V + C + 2 + j₁) +
                (m₁ * (2 * V + 2) + 2 * t + (if b then 2 else 1)) =
                stripBase V C (2 * V + C + 2 + j₂) +
                  (m₂ * (2 * V + 2) + 2 * t + (if b then 2 else 1)) := by omega
            have hd := congrArg (· / stride V C) hx'
            rw [hd₁, hd₂] at hd
            exact hne (by omega)
          · simp [hc2] at hmem₂
        · simp [hc1] at hmem₁
    have hdisj : ∀ (b₁ b₂ : Bool) (x : ℕ),
        x ∈ ((List.range C).flatMap fun j =>
          [0, 1, 2].flatMap fun m =>
            if clauseAllowed φ vars t j m b₁ then
              [stripBase V C (2 * V + C + 2 + j) + m * (2 * V + 2) + 2 * t +
                (if b₁ then 2 else 1)]
            else []) →
        x / stride V C ≥ 2 * V + C + 2 ∧
          (b₁ = false → (x % stride V C - wallSize V C) % 2 = 1) ∧
          (b₁ = true → (x % stride V C - wallSize V C) % 2 = 0) := by
      intro b₁ _ x hx
      simp only [List.mem_flatMap, List.mem_range] at hx
      obtain ⟨j, hj, m, hm, hmem⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      by_cases hc : clauseAllowed φ vars t j m b₁ = true
      · simp only [hc, ↓reduceIte, List.mem_singleton] at hmem
        have hoff : m * (2 * V + 2) + 2 * t + (if b₁ then 2 else 1) < stripCap V := by
          cases b₁ <;> rcases hm with rfl | rfl | rfl <;> unfold stripCap <;> simp <;> omega
        have hrew : x = stripBase V C (2 * V + C + 2 + j) +
            (m * (2 * V + 2) + 2 * t + (if b₁ then 2 else 1)) := by omega
        obtain ⟨hd, hmod⟩ := stripBase_add_div_mod (V := V) (C := C) (s := 2 * V + C + 2 + j) hoff
        rw [hrew, hd, hmod, Nat.add_sub_cancel_left]
        refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
        · subst hb
          rcases hm with rfl | rfl | rfl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        · subst hb; rcases hm with rfl | rfl | rfl <;> simp only [↓reduceIte] <;> omega
      · simp [hc] at hmem
    have hvar_div : ∀ r < 4, (stripBase V C (V + C + 2 + t) + r) / stride V C = V + C + 2 + t :=
      fun r hr => (stripBase_add_div_mod (C := C) (s := V + C + 2 + t)
        (by unfold stripCap; omega)).1
    -- Assemble `Nodup` from disjoint y-buckets and distinct offsets/parities.
    have hF_not_var : ∀ r < 4, ∀ b : Bool,
        stripBase V C (V + C + 2 + t) + r ∉
          ((List.range C).flatMap fun j =>
            [0, 1, 2].flatMap fun m =>
              if clauseAllowed φ vars t j m b then
                [stripBase V C (2 * V + C + 2 + j) + m * (2 * V + 2) + 2 * t +
                  (if b then 2 else 1)]
              else []) := by
      intro r hr b hmem
      have h1' := (hdisj b b _ hmem).1
      have h2' := hvar_div r hr
      omega
    have hFT_disj : ∀ x,
        x ∈ ((List.range C).flatMap fun j =>
          [0, 1, 2].flatMap fun m =>
            if clauseAllowed φ vars t j m false then
              [stripBase V C (2 * V + C + 2 + j) + m * (2 * V + 2) + 2 * t + 1]
            else []) →
        x ∉ ((List.range C).flatMap fun j =>
          [0, 1, 2].flatMap fun m =>
            if clauseAllowed φ vars t j m true then
              [stripBase V C (2 * V + C + 2 + j) + m * (2 * V + 2) + 2 * t + 2]
            else []) := by
      intro x hx1 hx2
      have hp1 := (hdisj false false x hx1).2.1 rfl
      have hp2 := (hdisj true true x hx2).2.2 rfl
      omega
    simp only [List.nodup_append', List.nodup_singleton, true_and, List.Disjoint,
      List.mem_append, List.mem_singleton]
    refine ⟨⟨⟨⟨⟨hinner false, ?_⟩, ?_⟩, ?_⟩, hinner true, ?_⟩, ?_⟩
    · rintro x rfl h
      exact hF_not_var 1 (by omega) false h
    · rintro x (rfl | hx) h
      · omega
      · exact hF_not_var 0 (by omega) false (by simpa [h] using hx)
    · rintro x ((rfl | hx) | h0) h3
      · omega
      · exact hF_not_var 3 (by omega) false (by simpa [h3] using hx)
      · omega
    · rintro x (((rfl | hx) | h0) | h3) hxT
      · exact hF_not_var 1 (by omega) true hxT
      · exact hFT_disj x hx hxT
      · exact hF_not_var 0 (by omega) true (by simpa [h0] using hxT)
      · exact hF_not_var 3 (by omega) true (by simpa [h3] using hxT)
    · rintro x ((((rfl | hx) | h0) | h3) | hxT) h2
      · omega
      · exact hF_not_var 2 (by omega) false (by simpa [h2] using hx)
      · omega
      · omega
      · exact hF_not_var 2 (by omega) true (by simpa [h2] using hxT)
  · -- `V ≤ t < V + C`: 6 points in `cBase j` with distinct offsets.
    rw [List.nodup_flatMap]
    refine ⟨fun m hm => ?_,
      (by decide : ([0, 1, 2] : List ℕ).Nodup).pairwise_of_forall_ne
        fun m₁ hm₁ m₂ hm₂ hne x hx₁ hx₂ => ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂ hx₁ hx₂
      have hdiff : m₁ * (2 * V + 2) + 2 * V + 1 ≠ m₂ * (2 * V + 2) + 2 * V + 1 ∧
          m₁ * (2 * V + 2) + 2 * V + 1 ≠ m₂ * (2 * V + 2) ∧
          m₁ * (2 * V + 2) ≠ m₂ * (2 * V + 2) + 2 * V + 1 ∧
          m₁ * (2 * V + 2) ≠ m₂ * (2 * V + 2) := by
        rcases hm₁ with rfl | rfl | rfl <;> rcases hm₂ with rfl | rfl | rfl <;> omega
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> omega
  · simp

/-- Helper `textStripYs_disjoint` for the 2D Grid-Lock reduction. -/
theorem textStripYs_disjoint {φ : CNF ℕ} {vars : List ℕ} {V C t₁ t₂ y : ℕ}
    (hne : t₁ ≠ t₂) (h₁ : y ∈ textStripYs φ vars V C t₁) (h₂ : y ∈ textStripYs φ vars V C t₂) :
    False := by
  unfold textStripYs at h₁ h₂
  -- Compare `(y / stride, y % stride)`!
  have extract (t : ℕ) (hy : y ∈ textStripYs φ vars V C t) :
      (t < V ∧ y / stride V C = V + C + 2 + t) ∨
      (t < V ∧ 2 * V + C + 2 ≤ y / stride V C ∧
        ((y % stride V C - wallSize V C) % (2 * V + 2) = 2 * t + 1 ∨
         (y % stride V C - wallSize V C) % (2 * V + 2) = 2 * t + 2)) ∨
      (V ≤ t ∧ t < V + C ∧ y / stride V C = 2 * V + C + 2 + (t - V) ∧
        ((y % stride V C - wallSize V C) % (2 * V + 2) = 0 ∨
         (y % stride V C - wallSize V C) % (2 * V + 2) = 2 * V + 1)) := by
    unfold textStripYs at hy
    split_ifs at hy with ht1 ht2
    · simp only [List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with ((((rfl | ⟨j, hj, m, hm, hmem⟩) | rfl) | rfl) |
          ⟨j, hj, m, hm, hmem⟩) | rfl
      · left; exact ⟨ht1, (stripBase_add_div_mod (C := C) (by unfold stripCap; omega)).1⟩
      · split_ifs at hmem
        · simp only [List.mem_singleton] at hmem
          have hoff : m * (2 * V + 2) + 2 * t + 1 < stripCap V := by
            rcases hm with rfl | rfl | rfl <;> unfold stripCap <;> omega
          have hrew : y = stripBase V C (2 * V + C + 2 + j) +
              (m * (2 * V + 2) + 2 * t + 1) := by omega
          obtain ⟨hd, hmod⟩ := stripBase_add_div_mod (C := C) hoff
          rw [hrew, hd, hmod]
          right; left; refine ⟨ht1, by omega, Or.inl ?_⟩
          have : m * (2 * V + 2) + 2 * t + 1 = (2 * t + 1) + (2 * V + 2) * m := by ring
          rw [Nat.add_sub_cancel_left, this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        · simp at hmem
      · left; exact ⟨ht1, (stripBase_add_div_mod (C := C) (s := V + C + 2 + t)
          (off := 0) (by unfold stripCap; omega)).1⟩
      · left; exact ⟨ht1, (stripBase_add_div_mod (C := C) (by unfold stripCap; omega)).1⟩
      · split_ifs at hmem
        · simp only [List.mem_singleton] at hmem
          have hoff : m * (2 * V + 2) + 2 * t + 2 < stripCap V := by
            rcases hm with rfl | rfl | rfl <;> unfold stripCap <;> omega
          have hrew : y = stripBase V C (2 * V + C + 2 + j) +
              (m * (2 * V + 2) + 2 * t + 2) := by omega
          obtain ⟨hd, hmod⟩ := stripBase_add_div_mod (C := C) hoff
          rw [hrew, hd, hmod]
          right; left; refine ⟨ht1, by omega, Or.inr ?_⟩
          have : m * (2 * V + 2) + 2 * t + 2 = (2 * t + 2) + (2 * V + 2) * m := by ring
          rw [Nat.add_sub_cancel_left, this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        · simp at hmem
      · left; exact ⟨ht1, (stripBase_add_div_mod (C := C) (by unfold stripCap; omega)).1⟩
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hy
      obtain ⟨m, hm, hmem⟩ := hy
      right; right
      rcases hmem with rfl | rfl
      · have hoff : m * (2 * V + 2) + 2 * V + 1 < stripCap V := by
          rcases hm with rfl | rfl | rfl <;> unfold stripCap <;> omega
        have hrew : stripBase V C (2 * V + C + 2 + (t - V)) + m * (2 * V + 2) + 2 * V + 1 =
            stripBase V C (2 * V + C + 2 + (t - V)) + (m * (2 * V + 2) + 2 * V + 1) := by omega
        obtain ⟨hd, hmod⟩ := stripBase_add_div_mod (C := C) (s := 2 * V + C + 2 + (t - V)) hoff
        rw [hrew, hd, hmod]
        refine ⟨by omega, ht2, rfl, Or.inr ?_⟩
        have : m * (2 * V + 2) + 2 * V + 1 = (2 * V + 1) + (2 * V + 2) * m := by ring
        rw [Nat.add_sub_cancel_left, this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      · have hoff : m * (2 * V + 2) < stripCap V := by
          rcases hm with rfl | rfl | rfl <;> unfold stripCap <;> omega
        obtain ⟨hd, hmod⟩ := stripBase_add_div_mod (C := C) (s := 2 * V + C + 2 + (t - V)) hoff
        rw [hd, hmod]
        refine ⟨by omega, ht2, rfl, Or.inl ?_⟩
        have : m * (2 * V + 2) = 0 + (2 * V + 2) * m := by ring
        rw [Nat.add_sub_cancel_left, this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · simp at hy
  rcases extract t₁ h₁ with ⟨ht₁, hd₁⟩ | ⟨ht₁, hd₁, hm₁⟩ | ⟨ht₁a, ht₁b, hd₁, hm₁⟩ <;>
    rcases extract t₂ h₂ with ⟨ht₂, hd₂⟩ | ⟨ht₂, hd₂, hm₂⟩ | ⟨ht₂a, ht₂b, hd₂, hm₂⟩ <;>
    omega

/-- `textYs φ vars V C` is duplicate-free. -/
theorem nodup_textYs (φ : CNF ℕ) (vars : List ℕ) (V C : ℕ) :
    (textYs φ vars V C).Nodup := by
  unfold textYs
  set K := 2 * V + 2 * C + 2
  have hflat :
      ((List.range K).flatMap fun t => wallYs V C t ++ textStripYs φ vars V C t).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ => ?_, List.nodup_range.pairwise_of_forall_ne fun t₁ _ t₂ _ hne y hy1 hy2 => ?_⟩
    · rw [List.nodup_append']
      refine ⟨nodup_wallYs V C t, nodup_textStripYs φ vars V C t, fun y hy1 hy2 => ?_⟩
      have h1 := (mem_wallYs_div_mod hy1).2
      have h2 := (mem_textStripYs_div_mod hy2).1
      omega
    · simp only [List.mem_append] at hy1 hy2
      rcases hy1 with hy1 | hy1 <;> rcases hy2 with hy2 | hy2
      · exact hne ((mem_wallYs_div_mod hy1).1.symm.trans (mem_wallYs_div_mod hy2).1)
      · have := (mem_wallYs_div_mod hy1).2; have := (mem_textStripYs_div_mod hy2).1; omega
      · have := (mem_textStripYs_div_mod hy1).1; have := (mem_wallYs_div_mod hy2).2; omega
      · exact textStripYs_disjoint hne hy1 hy2
  rw [List.nodup_append']
  refine ⟨hflat, nodup_wallYs V C K, fun y hy1 hy2 => ?_⟩
  simp only [List.mem_flatMap, List.mem_range, List.mem_append] at hy1
  obtain ⟨t, ht, hmem⟩ := hy1
  have hK := mem_wallYs_div_mod hy2
  rcases hmem with hw | hs
  · have := (mem_wallYs_div_mod hw).1; omega
  · have := (mem_textStripYs_div_mod hs).1; omega

/-- `patternYs V C` is duplicate-free. -/
theorem nodup_patternYs (V C : ℕ) : (patternYs V C).Nodup := by
  -- Every element of `patternStripYs` is a subset of `textStripYs` for a tautological formula?
  -- Direct short proof matching `nodup_textYs`:
  unfold patternYs
  set K := 2 * V + 2 * C + 2
  have hstrip : ∀ t, (patternStripYs V C t).Nodup := by
    intro t
    unfold patternStripYs
    split_ifs with h1 h2
    · have hmap : ((List.range C).map fun j =>
          stripBase V C (2 * V + C + 2 + j) + 2 * t + 1).Nodup := by
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro j₁ _ j₂ _ heq
        have hoff : 2 * t + 1 < stripCap V := by unfold stripCap; omega
        have hd₁ := (stripBase_add_div_mod (C := C) (s := 2 * V + C + 2 + j₁) hoff).1
        have hd₂ := (stripBase_add_div_mod (C := C) (s := 2 * V + C + 2 + j₂) hoff).1
        have heq' : stripBase V C (2 * V + C + 2 + j₁) + (2 * t + 1) =
            stripBase V C (2 * V + C + 2 + j₂) + (2 * t + 1) := by omega
        have hd := congrArg (· / stride V C) heq'
        rw [hd₁, hd₂] at hd; omega
      have hvar_div : ∀ r < 2, (stripBase V C (V + C + 2 + t) + r) / stride V C = V + C + 2 + t :=
        fun r hr => (stripBase_add_div_mod (C := C) (by unfold stripCap; omega)).1
      simp only [List.nodup_append', List.nodup_singleton, true_and, List.Disjoint,
        List.mem_append, List.mem_singleton, List.mem_map, List.mem_range]
      refine ⟨⟨hmap, ?_⟩, ?_⟩
      · rintro _ rfl ⟨j, _, heq⟩
        have hoff : 2 * t + 1 < stripCap V := by unfold stripCap; omega
        have hd1 := hvar_div 1 (by omega)
        have hd2 := (stripBase_add_div_mod (C := C) (s := 2 * V + C + 2 + j) hoff).1
        have heq' : stripBase V C (2 * V + C + 2 + j) + (2 * t + 1) =
            stripBase V C (V + C + 2 + t) + 1 := by omega
        have hd := congrArg (· / stride V C) heq'
        rw [hd2, hd1] at hd; omega
      · rintro _ (rfl | ⟨j, _, rfl⟩) heq
        · omega
        · have hoff : 2 * t + 1 < stripCap V := by unfold stripCap; omega
          have hd1 := hvar_div 0 (by omega)
          have hd2 := (stripBase_add_div_mod (C := C) (s := 2 * V + C + 2 + j) hoff).1
          have heq' : stripBase V C (2 * V + C + 2 + j) + (2 * t + 1) =
              stripBase V C (V + C + 2 + t) + 0 := by omega
          have hd := congrArg (· / stride V C) heq'
          rw [hd2, hd1] at hd; omega
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      omega
    · simp
  have hdisj : ∀ t₁ t₂ y, t₁ ≠ t₂ → y ∈ patternStripYs V C t₁ → y ∈ patternStripYs V C t₂ →
      False := by
    intro t₁ t₂ y hne h1 h2
    have extract (t : ℕ) (hy : y ∈ patternStripYs V C t) :
        (t < V ∧ y / stride V C = V + C + 2 + t) ∨
        (t < V ∧ 2 * V + C + 2 ≤ y / stride V C ∧
          y % stride V C - wallSize V C = 2 * t + 1) ∨
        (V ≤ t ∧ t < V + C ∧ y / stride V C = 2 * V + C + 2 + (t - V) ∧
          (y % stride V C - wallSize V C = 0 ∨
           y % stride V C - wallSize V C = 2 * V + 1)) := by
      unfold patternStripYs at hy
      split_ifs at hy with ht1 ht2
      · simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hy
        rcases hy with (rfl | ⟨j, hj, rfl⟩) | rfl
        · left; exact ⟨ht1, (stripBase_add_div_mod (C := C) (by unfold stripCap; omega)).1⟩
        · have hoff : 2 * t + 1 < stripCap V := by unfold stripCap; omega
          have hrew : stripBase V C (2 * V + C + 2 + j) + 2 * t + 1 =
              stripBase V C (2 * V + C + 2 + j) + (2 * t + 1) := by omega
          obtain ⟨hd, hmod⟩ := stripBase_add_div_mod (C := C) (s := 2 * V + C + 2 + j) hoff
          rw [hrew, hd, hmod]
          right; left; exact ⟨ht1, by omega, by omega⟩
        · left; exact ⟨ht1, (stripBase_add_div_mod (C := C) (s := V + C + 2 + t)
            (off := 0) (by unfold stripCap; omega)).1⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        right; right
        rcases hy with rfl | rfl
        · have hrew : stripBase V C (2 * V + C + 2 + (t - V)) + 2 * V + 1 =
              stripBase V C (2 * V + C + 2 + (t - V)) + (2 * V + 1) := by omega
          obtain ⟨hd, hmod⟩ := stripBase_add_div_mod (V := V) (C := C)
            (s := 2 * V + C + 2 + (t - V)) (off := 2 * V + 1) (by unfold stripCap; omega)
          rw [hrew, hd, hmod]; exact ⟨by omega, ht2, rfl, Or.inr (by omega)⟩
        · obtain ⟨hd, hmod⟩ := stripBase_add_div_mod (V := V) (C := C)
            (s := 2 * V + C + 2 + (t - V)) (off := 0) (by unfold stripCap; omega)
          rw [Nat.add_zero] at hd hmod
          rw [hd, hmod]; exact ⟨by omega, ht2, rfl, Or.inl (by omega)⟩
      · simp at hy
    rcases extract t₁ h1 with ⟨_, hd₁⟩ | ⟨_, hd₁, hm₁⟩ | ⟨_, _, hd₁, hm₁⟩ <;>
      rcases extract t₂ h2 with ⟨_, hd₂⟩ | ⟨_, hd₂, hm₂⟩ | ⟨_, _, hd₂, hm₂⟩ <;>
      omega
  have hflat : ((List.range K).flatMap fun t => wallYs V C t ++ patternStripYs V C t).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ => ?_, List.nodup_range.pairwise_of_forall_ne fun t₁ _ t₂ _ hne y hy1 hy2 => ?_⟩
    · rw [List.nodup_append']
      refine ⟨nodup_wallYs V C t, hstrip t, fun y hy1 hy2 => ?_⟩
      have := (mem_wallYs_div_mod hy1).2; have := (mem_patternStripYs_div_mod hy2).1; omega
    · simp only [List.mem_append] at hy1 hy2
      rcases hy1 with hy1 | hy1 <;> rcases hy2 with hy2 | hy2
      · exact hne ((mem_wallYs_div_mod hy1).1.symm.trans (mem_wallYs_div_mod hy2).1)
      · have := (mem_wallYs_div_mod hy1).2; have := (mem_patternStripYs_div_mod hy2).1; omega
      · have := (mem_patternStripYs_div_mod hy1).1; have := (mem_wallYs_div_mod hy2).2; omega
      · exact hdisj t₁ t₂ y hne hy1 hy2
  rw [List.nodup_append']
  refine ⟨hflat, nodup_wallYs V C K, fun y hy1 hy2 => ?_⟩
  simp only [List.mem_flatMap, List.mem_range, List.mem_append] at hy1
  obtain ⟨t, ht, hmem⟩ := hy1
  have hK := mem_wallYs_div_mod hy2
  rcases hmem with hw | hs
  · have := (mem_wallYs_div_mod hw).1; omega
  · have := (mem_patternStripYs_div_mod hs).1; omega

end GridLock

end Papers.arxiv_2511_23093
