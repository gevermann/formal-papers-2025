module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Agnetis, Roel Leus, Emmeline
   Perneel, Ilaria Salvadori, "The Unreliable Job Selection and Sequencing Problem",
   arXiv:2511.17105, https://arxiv.org/abs/2511.17105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# NP-Completeness of the Product Partition Problem

This module formalizes the **Product Partition Problem** (PPP), cited in Section 3.3 of
Agnetis–Leus–Perneel–Salvadori (`arXiv:2511.17105`) from Ng–Barkett–Cheng–Kovalyov (2010), and
proves its NP-completeness unconditionally under standard Lean axioms by a polynomial-time
many-one reduction from 3-Exact Cover (`Cslib.Complexity.ThreeExactCover`).

Given a 3-Exact Cover instance `C` over deduplicated universe `U`, we compute `|U| + 1` distinct
primes via trial division up to `6 (|U| + 2)^2` (whose sufficiency is guaranteed by Chebyshev's
prime-counting lower bound `Nat.le_card_primesLE_mul_log`). Assigning distinct primes `p(u)` to
elements `u ∈ U` and a fresh sentinel prime `pBig`, each triple `T ∈ C` is mapped to
`a(T) = ∏_{u ∈ T} p(u)`, and two sentinel entries `pBig * W₀` and `pBig * P^2` are appended,
where `W₀ = ∏_{T ∈ C} a(T)` and `P = ∏_{u ∈ U} p(u)`.

## Main definitions

* `Papers.arxiv_2511_17105.ProductPartition`: the Product Partition decision problem on lists of
  positive integers.
* `Papers.arxiv_2511_17105.productPartitionVerifier`: polynomial-time mask verifier for PPP.
* `Papers.arxiv_2511_17105.firstPrimes`: polynomial-time generator of at least `w` distinct
  primes in unary/binary.
* `Papers.arxiv_2511_17105.threeExactCoverToProductPartition`: polynomial-time reduction from
  3-Exact Cover to Product Partition.

## Main results

* `Papers.arxiv_2511_17105.mem_productPartition_iff_multiset`,
  `Papers.arxiv_2511_17105.mem_productPartition_iff_sublist`,
  `Papers.arxiv_2511_17105.mem_productPartition_iff_finset`: equivalent characterizations of PPP.
* `Papers.arxiv_2511_17105.productPartition_mem_NP`: PPP belongs to `NP`.
* `Papers.arxiv_2511_17105.threeExactCoverToProductPartition_mem_iff`: correctness of the 3XC to
  PPP reduction.
* `Papers.arxiv_2511_17105.polyTimeReducible_threeExactCover_productPartition`: polynomial-time
  reducibility from 3-Exact Cover to PPP.
* `Papers.arxiv_2511_17105.productPartition_npHard`,
  `Papers.arxiv_2511_17105.productPartition_npComplete`: PPP is NP-hard and NP-complete.
-/

public section

namespace Papers.arxiv_2511_17105

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped List

/-! ### Definition and characterizations of Product Partition -/

/-- The **Product Partition Problem** (PPP): lists of positive integers (`≥ 1`) that split into
two sub-multisets with equal products. -/
def ProductPartition : Set (List ℕ) :=
  {a | (∀ x ∈ a, 1 ≤ x) ∧ ∃ s t : Multiset ℕ, s + t = a ∧ s.prod = t.prod}

/-- Positive-entry lists have positive product. -/
private theorem list_prod_pos_of_one_le {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : 0 < a := lt_of_lt_of_le Nat.zero_lt_one (hl a List.mem_cons_self)
    have hl' : 0 < l.prod := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    rw [List.prod_cons]
    exact Nat.mul_pos ha hl'

/-- A sub-multiset of a positive-entry list has positive product. -/
private theorem multiset_prod_pos_of_le {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x) {s : Multiset ℕ}
    (hs : s ≤ (l : Multiset ℕ)) : 0 < s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha_mem : a ∈ l :=
      Multiset.mem_coe.mp (Multiset.subset_of_le hs (Multiset.mem_cons_self a s))
    have ha : 0 < a := lt_of_lt_of_le Nat.zero_lt_one (hl a ha_mem)
    have hs' : s ≤ (l : Multiset ℕ) := le_trans (Multiset.le_cons_self s a) hs
    rw [Multiset.prod_cons]
    exact Nat.mul_pos ha (ih hs')

/-- Characterization of `ProductPartition` via a sub-multiset whose product squares to `a.prod`. -/
theorem mem_productPartition_iff_multiset {a : List ℕ} :
    a ∈ ProductPartition ↔
      (∀ x ∈ a, 1 ≤ x) ∧ ∃ s ≤ (a : Multiset ℕ), s.prod * s.prod = a.prod := by
  simp only [ProductPartition, Set.mem_ofPred_eq]
  refine and_congr_right fun ha => ⟨?_, ?_⟩
  · rintro ⟨s, t, hst, hprod⟩
    refine ⟨s, hst ▸ Multiset.le_add_right s t, ?_⟩
    rw [← Multiset.prod_coe, ← hst, Multiset.prod_add, hprod]
  · rintro ⟨s, hs, hsq⟩
    refine ⟨s, (a : Multiset ℕ) - s, add_tsub_cancel_of_le hs, ?_⟩
    have hmul : s.prod * ((a : Multiset ℕ) - s).prod = a.prod := by
      rw [← Multiset.prod_add, add_tsub_cancel_of_le hs, Multiset.prod_coe]
    have hspos : 0 < s.prod := multiset_prod_pos_of_le ha hs
    exact Nat.eq_of_mul_eq_mul_left hspos (hsq.trans hmul.symm)

/-- Characterization of `ProductPartition` via a sublist whose product squares to `a.prod`. -/
theorem mem_productPartition_iff_sublist {a : List ℕ} :
    a ∈ ProductPartition ↔ (∀ x ∈ a, 1 ≤ x) ∧ ∃ s, s <+ a ∧ s.prod * s.prod = a.prod := by
  rw [mem_productPartition_iff_multiset]
  refine and_congr_right fun _ => ?_
  simpa only [Multiset.prod_coe] using
    exists_le_coe_iff_exists_sublist (l := a) (fun s => s.prod * s.prod = a.prod)

/-- Every index subset `S : Finset (Fin a.length)` yields a sublist of `a` with equal product. -/
private theorem exists_sublist_prod_eq_finset {a : List ℕ} (S : Finset (Fin a.length)) :
    ∃ s, s <+ a ∧ s.prod = ∏ i ∈ S, a[i] := by
  induction a with
  | nil =>
    refine ⟨[], List.Sublist.slnil, ?_⟩
    have hS : S = ∅ := by ext i; exact Fin.elim0 i
    simp [hS]
  | cons x l ih =>
    let S' : Finset (Fin l.length) := Finset.univ.filter (fun i => i.succ ∈ S)
    obtain ⟨s, hs, hprod⟩ := ih S'
    have hS'_prod : ∏ i ∈ S', l[i] =
        ∏ i ∈ S.filter (fun j : Fin (x :: l).length => j ≠ 0), (x :: l)[i] := by
      refine Finset.prod_bij (fun i _ => i.succ) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S'] at hi ⊢
        exact ⟨hi, Fin.succ_ne_zero i⟩
      · intro i _ j _ hij
        exact Fin.succ_injective _ hij
      · intro j hj
        simp only [Finset.mem_filter] at hj
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj.2
        exact ⟨i, by simp [S', hj.1], rfl⟩
      · intro i _
        rfl
    by_cases h0 : (0 : Fin (x :: l).length) ∈ S
    · refine ⟨x :: s, hs.cons_cons x, ?_⟩
      rw [List.prod_cons, hprod, hS'_prod]
      have hsplit : S = insert 0 (S.filter (fun j : Fin (x :: l).length => j ≠ 0)) := by
        ext j
        by_cases hj : j = 0 <;> simp [hj, h0]
      conv_rhs => rw [hsplit]
      rw [Finset.prod_insert (by simp)]
      rfl
    · refine ⟨s, hs.cons x, ?_⟩
      rw [hprod, hS'_prod]
      congr 1
      ext j
      by_cases hj : j = 0
      · subst hj; simp [h0]
      · simp [hj]

/-- Every sublist `s <+ a` arises as the product over an index subset of `Fin a.length`. -/
private theorem exists_finset_prod_eq_sublist {a s : List ℕ} (hs : s <+ a) :
    ∃ S : Finset (Fin a.length), s.prod = ∏ i ∈ S, a[i] := by
  induction hs with
  | slnil => exact ⟨∅, by simp⟩
  | @cons s a x _ ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨S.map ⟨Fin.succ, Fin.succ_injective _⟩, ?_⟩
    rw [hS, Finset.prod_map]
    rfl
  | @cons_cons s a x _ ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨insert 0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩), ?_⟩
    rw [List.prod_cons, hS, Finset.prod_insert (by simp), Finset.prod_map]
    rfl

/-- Product of all entries of a list equals the `Finset.univ` product over `Fin a.length`. -/
private theorem list_prod_eq_finset_prod (a : List ℕ) :
    a.prod = ∏ i : Fin a.length, a[i] := by
  induction a with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons, ih]
    have hsucc : ∏ i : Fin (x :: l).length, (x :: l)[i] =
        (x :: l)[0] * ∏ i : Fin l.length, (x :: l)[i.succ] :=
      Fin.prod_univ_succ (fun i : Fin (l.length + 1) => (x :: l)[i])
    rw [hsucc]
    rfl

/-- Characterization of `ProductPartition` via an index subset `S ⊆ Fin a.length` with
`∏_{j ∈ S} a_j = ∏_{j ∉ S} a_j`, matching Section 3.3 of the paper. -/
theorem mem_productPartition_iff_finset {a : List ℕ} :
    a ∈ ProductPartition ↔
      (∀ x ∈ a, 1 ≤ x) ∧
        ∃ S : Finset (Fin a.length), ∏ i ∈ S, a[i] = ∏ i ∈ Sᶜ, a[i] := by
  rw [mem_productPartition_iff_sublist]
  refine and_congr_right fun ha => ⟨?_, ?_⟩
  · rintro ⟨s, hs, hsq⟩
    obtain ⟨S, hS⟩ := exists_finset_prod_eq_sublist hs
    refine ⟨S, ?_⟩
    have hmul : (∏ i ∈ S, a[i]) * (∏ i ∈ Sᶜ, a[i]) = a.prod := by
      rw [Finset.prod_mul_prod_compl, list_prod_eq_finset_prod]
    have hpos : 0 < ∏ i ∈ S, a[i] := by
      refine Finset.prod_pos fun i _ => lt_of_lt_of_le Nat.zero_lt_one (ha _ (List.getElem_mem _))
    rw [hS] at hsq
    exact Nat.eq_of_mul_eq_mul_left hpos (hsq.trans hmul.symm)
  · rintro ⟨S, hS⟩
    obtain ⟨s, hs, hprod⟩ := exists_sublist_prod_eq_finset S
    refine ⟨s, hs, ?_⟩
    rw [hprod, list_prod_eq_finset_prod, ← Finset.prod_mul_prod_compl S, hS]

/-! ### Membership in NP -/

/-- The mask verifier for `ProductPartition`: checks that every entry is positive and that the
selected sub-multiset's product squares to the full product. -/
def productPartitionVerifier : List ℕ × List Bool → Bool :=
  maskVerifier id fun x =>
    x.1.all (fun n => decide (1 ≤ n)) && decide (x.2.prod * x.2.prod = x.1.prod)

/-- `productPartitionVerifier` is a valid polynomial-time verifier for `ProductPartition`. -/
theorem productPartitionVerifier_isVerifier :
    IsVerifier (encList encNat) Polynomial.X productPartitionVerifier ProductPartition := by
  rw [show ProductPartition =
      {a : List ℕ | ∃ s ≤ (a : Multiset ℕ), (∀ x ∈ a, 1 ≤ x) ∧ s.prod * s.prod = a.prod} by
    ext a
    rw [mem_productPartition_iff_multiset]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ha, s, hs, hsq⟩; exact ⟨s, hs, ha, hsq⟩
    · rintro ⟨s, hs, ha, hsq⟩; exact ⟨ha, s, hs, hsq⟩]
  refine isVerifier_maskVerifier (items := id)
    (fun a => by rw [Polynomial.eval_X]; exact length_le_length_encList encNat a) ?_
  intro a s _
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Multiset.prod_coe]

/-- The `ProductPartition` verifier is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_productPartitionVerifier :
    ComputableInPolyTime productPartitionVerifier (encPair (encList encNat) encBits) encBool := by
  refine computableInPolyTime_maskVerifier (encγ := encNat) (by fun_prop) ?_
  have hall : ComputableInPolyTime
      (fun x : List ℕ × List ℕ => x.1.all (fun n => decide (1 ≤ n)))
      (encPair (encList encNat) (encList encNat)) encBool :=
    allWithInput (fst _ _) (binary_le' (const 1) (snd _ _))
  have heq : ComputableInPolyTime
      (fun x : List ℕ × List ℕ => decide (x.2.prod * x.2.prod = x.1.prod))
      (encPair (encList encNat) (encList encNat)) encBool := by
    fun_prop
  fun_prop

/-- `ProductPartition` belongs to `NP`. -/
theorem productPartition_mem_NP : ProductPartition ∈ NP (encList encNat) :=
  ⟨Polynomial.X, productPartitionVerifier, computableInPolyTime_productPartitionVerifier,
    productPartitionVerifier_isVerifier⟩

/-! ### Polynomial-time prime generation and deduplication -/

/-- Elementary trial-division primality test (polynomial time in unary input). -/
def isPrimeBool (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all fun d => decide (d < 2) || decide (n % d != 0)

/-- `isPrimeBool n = true` if and only if `Nat.Prime n`. -/
theorem isPrimeBool_eq_true_iff (n : ℕ) : isPrimeBool n = true ↔ Nat.Prime n := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne]
  rw [Nat.prime_def_lt]
  refine and_congr_right fun hn => ⟨?_, ?_⟩
  · intro hall d hlt hdvd
    by_cases hd2 : d < 2
    · by_cases hd0 : d = 0
      · subst hd0
        simp only [zero_dvd_iff] at hdvd
        omega
      · omega
    · rcases hall d hlt with h | h
      · exact (hd2 h).elim
      · exact (h (Nat.mod_eq_zero_of_dvd hdvd)).elim
  · intro hdiv d hlt
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · refine Or.inr fun hmod => ?_
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have := hdiv d hlt hdvd
      omega

/-- `isPrimeBool` is computable in polynomial time on unary naturals. -/
private theorem computableInPolyTime_isPrimeBool :
    ComputableInPolyTime isPrimeBool encUnary encBool := by
  unfold isPrimeBool
  have hall : ComputableInPolyTime
      (fun n : ℕ => (List.range n).all fun d => decide (d < 2) || decide (n % d != 0))
      encUnary encBool :=
    allWithInput (range.comp id') (by fun_prop)
  fun_prop

/-- Quadratic upper bound guaranteed by Chebyshev's bound to contain at least `w` primes. -/
def primeBound (w : ℕ) : ℕ :=
  6 * (w + 1) * (w + 1)

/-- List of all primes up to `primeBound w`, computed by filtering `List.range` with
`isPrimeBool`. -/
def firstPrimes (w : ℕ) : List ℕ :=
  (List.range (primeBound w + 1)).filter isPrimeBool

/-- Every element of `firstPrimes w` is prime. -/
theorem prime_of_mem_firstPrimes {w p : ℕ} (hp : p ∈ firstPrimes w) : Nat.Prime p := by
  simp only [firstPrimes, List.mem_filter] at hp
  exact (isPrimeBool_eq_true_iff p).mp hp.2

/-- `firstPrimes w` has no duplicates. -/
theorem firstPrimes_nodup (w : ℕ) : (firstPrimes w).Nodup :=
  List.nodup_range.filter _

/-- `firstPrimes w` contains at least `w` primes. -/
theorem le_length_firstPrimes (w : ℕ) : w ≤ (firstPrimes w).length := by
  have hlog : Nat.log 2 (w + 1) ≤ w + 1 := by
    have hlt : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    exact (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero w) hlt).le
  have hle : (w + 1) * (2 * Nat.log 2 (w + 1) + 4) ≤ primeBound w := by
    unfold primeBound
    nlinarith
  have hcard : w ≤ (Nat.primesLE (primeBound w)).card := by
    refine (Nat.le_card_primesLE_mul_log w).trans ?_
    refine Finset.card_le_card fun p hp => ?_
    simp only [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hle, hp.2⟩
  have hset : (firstPrimes w).toFinset = Nat.primesLE (primeBound w) := by
    ext p
    simp only [List.mem_toFinset, firstPrimes, List.mem_filter, List.mem_range,
      isPrimeBool_eq_true_iff, Nat.mem_primesLE, Nat.lt_succ_iff]
  rw [← List.toFinset_card_of_nodup (firstPrimes_nodup w), hset]
  exact hcard

/-- `firstPrimes` is computable in polynomial time from unary `w` to binary-encoded primes. -/
private theorem computableInPolyTime_firstPrimes :
    ComputableInPolyTime firstPrimes encUnary (encList encNat) := by
  have hunary : ComputableInPolyTime firstPrimes encUnary (encList encUnary) := by
    unfold firstPrimes primeBound
    exact (ComputableInPolyTime.filter computableInPolyTime_isPrimeBool).comp (by fun_prop)
  exact ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hunary).of_enc_eq
    fun w => by simp

/-- Polynomial-time deduplication preserving membership by retaining first occurrences. -/
def dedupList (l : List ℕ) : List ℕ :=
  ((List.range l.length).filter fun i => decide (l.idxOf (l.getD i 0) = i)).map
    fun i => l.getD i 0

/-- `dedupList l` has the exact same elements as `l`. -/
theorem mem_dedupList {l : List ℕ} {x : ℕ} : x ∈ dedupList l ↔ x ∈ l := by
  simp only [dedupList, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨hi, _⟩, rfl⟩
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  · intro hx
    refine ⟨l.idxOf x, ⟨List.idxOf_lt_length_iff.mpr hx, ?_⟩, ?_⟩
    · rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hx), List.getElem_idxOf]
    · rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hx), List.getElem_idxOf]

/-- `dedupList l` has no duplicate elements. -/
theorem dedupList_nodup (l : List ℕ) : (dedupList l).Nodup := by
  unfold dedupList
  rw [List.nodup_map_iff_inj_on (List.nodup_range.filter _)]
  intro i hi j hj hij
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi hj
  rw [← hi.2, hij, hj.2]

/-- `dedupList` is computable in polynomial time on binary natural lists. -/
private theorem computableInPolyTime_dedupList :
    ComputableInPolyTime dedupList (encList encNat) (encList encNat) := by
  unfold dedupList
  have hfilt : ComputableInPolyTime
      (fun l : List ℕ =>
        (List.range l.length).filter fun i => decide (l.idxOf (l.getD i 0) = i))
      (encList encNat) (encList encUnary) := by
    refine filterWithInput (range.comp (length_list encNat)) ?_
    have hget : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD p.2 0)
        (encPair (encList encNat) encUnary) encNat :=
      listGetDWithInput (fst _ _) (snd _ _) 0
    have hidx : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.idxOf (p.1.getD p.2 0))
        (encPair (encList encNat) encUnary) encUnary :=
      idxOfWithInput (fst _ _) hget
    exact decide_eq' hidx (snd _ _)
  exact mapWithInput hfilt (listGetDWithInput (fst _ _) (snd _ _) 0)

/-! ### Reduction from 3-Exact Cover to Product Partition -/

/-- Checks whether a list represents a 3-element set with distinct entries. -/
private def isTripleCheck (S : List ℕ) : Bool :=
  (S.length == 3) && (S.getD 0 0 != S.getD 1 0) && (S.getD 0 0 != S.getD 2 0) &&
    (S.getD 1 0 != S.getD 2 0)

private theorem isTripleCheck_eq_true_iff (S : List ℕ) :
    isTripleCheck S = true ↔ S.length = 3 ∧ S.Nodup := by
  rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩
  all_goals simp [isTripleCheck, List.getD, List.nodup_cons, and_assoc, and_left_comm, and_comm]

private theorem computableInPolyTime_isTripleCheck :
    ComputableInPolyTime isTripleCheck (encList encNat) encBool := by
  unfold isTripleCheck
  fun_prop

/-- Prime encoding of an element `u` relative to universe list `U` and prime table `primes`. -/
def elemPrime (U primes : List ℕ) (u : ℕ) : ℕ :=
  primes.getD (U.idxOf u) 2

/-- Product weight of a triple `T` under prime assignment `(U, primes)`. -/
private def tripleWeight (U primes T : List ℕ) : ℕ :=
  (T.map (elemPrime U primes)).prod

/-- Core of the 3XC-to-PPP reduction given valid `C`, universe `U`, and prime table `primes`. -/
private def reduceCore (p : List (List ℕ) × (List ℕ × List ℕ)) : List ℕ :=
  let C := p.1
  let U := p.2.1
  let primes := p.2.2
  let pBig := primes.getD U.length 2
  let weights := C.map (tripleWeight U primes)
  let W0 := weights.prod
  let P := tripleWeight U primes U
  weights ++ [pBig * W0, pBig * P * P]

/-- Polynomial-time many-one reduction from `ThreeExactCover` to `ProductPartition`. -/
def threeExactCoverToProductPartition (C : List (List ℕ)) : List ℕ :=
  if C.all isTripleCheck then
    let U := dedupList C.flatten
    reduceCore (C, (U, firstPrimes (U.length + 1)))
  else
    [2]

/-- The fixed no-instance `[2]` is not in `ProductPartition`. -/
private theorem singleton_two_notMem_productPartition : [2] ∉ ProductPartition := by
  rw [mem_productPartition_iff_sublist]
  rintro ⟨_, s, hs, hsq⟩
  have hmem := List.mem_sublists.mpr hs
  simp only [List.sublists, List.foldr_cons, List.foldr_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> norm_num at hsq

/-- Factorization of a list product of nonzero naturals equals the sum of factorizations. -/
private theorem factorization_list_prod {l : List ℕ} (hl : ∀ x ∈ l, x ≠ 0) (q : ℕ) :
    l.prod.factorization q = (l.map fun x => x.factorization q).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ≠ 0 := hl a List.mem_cons_self
    have hl' : ∀ x ∈ l, x ≠ 0 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hprod : l.prod ≠ 0 :=
      (list_prod_pos_of_one_le (fun x hx => Nat.pos_of_ne_zero (hl' x hx))).ne'
    rw [List.prod_cons, List.map_cons, List.sum_cons, Nat.factorization_mul ha hprod,
      Finsupp.coe_add, Pi.add_apply, ih hl']

/-- Prime factorization of a prime at another natural number. -/
private theorem prime_factorization_apply {p q : ℕ} (hp : Nat.Prime p) :
    p.factorization q = if p = q then 1 else 0 := by
  by_cases h : p = q
  · subst h
    simp [hp.factorization_self]
  · simp only [h, ↓reduceIte]
    by_cases hq : Nat.Prime q
    · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
        h ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd).symm
    · exact Nat.factorization_eq_zero_of_not_prime p hq

/-- If `f` maps distinct elements of a `Nodup` list `l` to distinct primes, then `(l.map f).prod`
has factorization `1` at `f u` for `u ∈ l`, and `0` at any prime not in `l.map f`. -/
private theorem factorization_map_primes {l : List ℕ} {f : ℕ → ℕ}
    (hl : l.Nodup) (hprime : ∀ x ∈ l, Nat.Prime (f x))
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (q : ℕ) :
    ((l.map f).prod).factorization q = if ∃ x ∈ l, f x = q then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have ha_prime : Nat.Prime (f a) := hprime a List.mem_cons_self
    have hl_prime : ∀ x ∈ l, Nat.Prime (f x) := fun x hx => hprime x (List.mem_cons_of_mem _ hx)
    have hl_inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy
    have hprod_ne : (l.map f).prod ≠ 0 :=
      (list_prod_pos_of_one_le (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact (hl_prime x hx).one_le)).ne'
    rw [List.map_cons, List.prod_cons, Nat.factorization_mul ha_prime.ne_zero hprod_ne,
      Finsupp.coe_add, Pi.add_apply, prime_factorization_apply ha_prime,
      ih hl.2 hl_prime hl_inj]
    by_cases hfa : f a = q
    · have hnot : ¬ ∃ x ∈ l, f x = q := by
        rintro ⟨x, hx, hfx⟩
        have hax : a = x :=
          hinj a List.mem_cons_self x (List.mem_cons_of_mem _ hx) (hfa.trans hfx.symm)
        exact hl.1 (hax ▸ hx)
      simp [hfa, hnot]
    · simp [hfa]

/-- Correctness of the reduction `threeExactCoverToProductPartition`. -/
theorem threeExactCoverToProductPartition_mem_iff (C : List (List ℕ)) :
    threeExactCoverToProductPartition C ∈ ProductPartition ↔ C ∈ ThreeExactCover := by
  by_cases htri : C.all isTripleCheck = true
  · have hCtri : ∀ S ∈ C, S.length = 3 ∧ S.Nodup := fun S hS =>
      (isTripleCheck_eq_true_iff S).mp (List.all_eq_true.mp htri S hS)
    simp only [threeExactCoverToProductPartition, reduceCore, htri, ↓reduceIte]
    set U := dedupList C.flatten with hU_def
    set primes := firstPrimes (U.length + 1) with hprimes_def
    set pBig := primes.getD U.length 2 with hpBig_def
    set p : ℕ → ℕ := elemPrime U primes with hp_def
    set a : List ℕ → ℕ := tripleWeight U primes with ha_def
    set weights := C.map a with hweights_def
    set W0 := weights.prod with hW0_def
    set P := a U with hP_def
    have hplen : U.length + 1 ≤ primes.length := le_length_firstPrimes (U.length + 1)
    have hpnodup : primes.Nodup := firstPrimes_nodup (U.length + 1)
    have hpBig_eq : pBig = primes[U.length]'(by omega) :=
      List.getD_eq_getElem primes 2 (by omega)
    have hpBig_prime : Nat.Prime pBig := by
      rw [hpBig_eq]
      exact prime_of_mem_firstPrimes (List.getElem_mem _)
    have hp_eq : ∀ {u} (hu : u ∈ U), p u = primes[U.idxOf u]'(by
        have := List.idxOf_lt_length_iff.mpr hu; omega) := fun {u} hu =>
      List.getD_eq_getElem primes 2 (by have := List.idxOf_lt_length_iff.mpr hu; omega)
    have hp_prime : ∀ u ∈ U, Nat.Prime (p u) := fun u hu => by
      rw [hp_eq hu]
      exact prime_of_mem_firstPrimes (List.getElem_mem _)
    have hp_ne_pBig : ∀ u ∈ U, p u ≠ pBig := fun u hu h => by
      rw [hp_eq hu, hpBig_eq] at h
      have hidx := (List.Nodup.getElem_inj_iff hpnodup).mp h
      have hlt := List.idxOf_lt_length_iff.mpr hu
      omega
    have hp_inj : ∀ u ∈ U, ∀ v ∈ U, p u = p v → u = v := fun u hu v hv h => by
      rw [hp_eq hu, hp_eq hv] at h
      have hidx := (List.Nodup.getElem_inj_iff hpnodup).mp h
      have hu_lt := List.idxOf_lt_length_iff.mpr hu
      have hv_lt := List.idxOf_lt_length_iff.mpr hv
      have hget : U[U.idxOf u] = U[U.idxOf v] := by simp [hidx]
      rwa [List.getElem_idxOf, List.getElem_idxOf] at hget
    have ha_eq : ∀ T, a T = (T.map p).prod := fun _ => rfl
    have ha_pos : ∀ T ∈ C, 1 ≤ a T := fun T hT => by
      rw [ha_eq]
      exact list_prod_pos_of_one_le fun x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        have huU : u ∈ U := mem_dedupList.mpr (List.mem_flatten.mpr ⟨T, hT, hu⟩)
        exact (hp_prime u huU).one_le
    have hW0_pos : 0 < W0 := list_prod_pos_of_one_le fun x hx => by
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hx
      exact ha_pos T hT
    have hP_pos : 0 < P := by
      rw [hP_def, ha_eq]
      exact list_prod_pos_of_one_le fun x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        exact (hp_prime u hu).one_le
    have hpos_all : ∀ x ∈ weights ++ [pBig * W0, pBig * P * P], 1 ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hx
        exact ha_pos T hT
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Nat.mul_pos hpBig_prime.pos hW0_pos
        · exact Nat.mul_pos (Nat.mul_pos hpBig_prime.pos hP_pos) hP_pos
    have hpBig_not_dvd_a : ∀ T ∈ C, ¬ pBig ∣ a T := by
      intro T hT hdvd
      have hnot : (a T).factorization pBig = 0 := by
        rw [ha_eq, factorization_map_primes (hCtri T hT).2
          (fun u hu => hp_prime u (mem_dedupList.mpr (List.mem_flatten.mpr ⟨T, hT, hu⟩)))
          (fun u hu v hv => hp_inj u (mem_dedupList.mpr (List.mem_flatten.mpr ⟨T, hT, hu⟩))
            v (mem_dedupList.mpr (List.mem_flatten.mpr ⟨T, hT, hv⟩)))]
        simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
        intro u hu
        exact hp_ne_pBig u (mem_dedupList.mpr (List.mem_flatten.mpr ⟨T, hT, hu⟩))
      have hle := (Nat.factorization_le_iff_dvd hpBig_prime.ne_zero
        (Nat.pos_of_ne_zero (Nat.ne_of_gt (ha_pos T hT))).ne').mpr hdvd pBig
      rw [hpBig_prime.factorization_self, hnot] at hle
      omega
    have hpBig_not_dvd_W0 : ¬ pBig ∣ W0 := by
      intro hdvd
      have hfac : W0.factorization pBig = 0 := by
        rw [hW0_def, factorization_list_prod (fun x hx => by
          obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hx
          exact (Nat.pos_of_ne_zero (Nat.ne_of_gt (ha_pos T hT))).ne')]
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hx
        exact Nat.factorization_eq_zero_of_not_dvd (hpBig_not_dvd_a T hT)
      have hle := (Nat.factorization_le_iff_dvd hpBig_prime.ne_zero hW0_pos.ne').mpr hdvd pBig
      rw [hpBig_prime.factorization_self, hfac] at hle
      omega
    have hpBig_not_dvd_P : ¬ pBig ∣ P := by
      intro hdvd
      have hfac : P.factorization pBig = 0 := by
        rw [hP_def, ha_eq, factorization_map_primes (dedupList_nodup C.flatten) hp_prime hp_inj]
        simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
        exact hp_ne_pBig
      have hle := (Nat.factorization_le_iff_dvd hpBig_prime.ne_zero hP_pos.ne').mpr hdvd pBig
      rw [hpBig_prime.factorization_self, hfac] at hle
      omega
    have htotal_prod :
        (weights ++ [pBig * W0, pBig * P * P]).prod = (pBig * W0 * P) * (pBig * W0 * P) := by
      simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← hW0_def]
      ring
    constructor
    · -- PPP YES → 3XC YES
      intro hmem
      obtain ⟨_, s, hs, hsq⟩ := mem_productPartition_iff_sublist.mp hmem
      rw [htotal_prod] at hsq
      have hs_eq : s.prod = pBig * W0 * P := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (Nat.mul_lt_mul'' hlt hlt).ne hsq
        · exact (Nat.mul_lt_mul'' hgt hgt).ne' hsq
      obtain ⟨s1, s2, rfl, hs1, hs2⟩ := List.sublist_append_iff.mp hs
      rw [List.prod_append] at hs_eq
      have hsub2 := List.mem_sublists.mpr hs2
      simp only [List.sublists, List.foldr_cons, List.foldr_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hsub2
      -- Extract a sublist `sub <+ C` with `(sub.map a).prod = P`.
      have hex_sub : ∃ sub, sub <+ C ∧ (sub.map a).prod = P := by
        have hs1_dvd_W0 : s1.prod ∣ W0 := by
          obtain ⟨r, hr⟩ := hs1.exists_perm_append
          exact ⟨r.prod, by rw [hW0_def, ← List.prod_append, hr.prod_eq]⟩
        rcases hsub2 with rfl | rfl | rfl | rfl
        · -- `s2 = []`: `pBig ∣ s1.prod ∣ W0`, contradiction.
          simp only [List.prod_nil, mul_one] at hs_eq
          have hdvd : pBig ∣ s1.prod := ⟨W0 * P, by linarith⟩
          exact (hpBig_not_dvd_W0 (hdvd.trans hs1_dvd_W0)).elim
        · -- `s2 = [pBig * W0]`: `s1` itself has product `P`.
          simp only [List.prod_cons, List.prod_nil, mul_one] at hs_eq
          have hP_eq : s1.prod = P := by
            have h1 : (pBig * W0) * s1.prod = (pBig * W0) * P := by linarith
            exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpBig_prime.pos hW0_pos) h1
          obtain ⟨sub, hsub, hmap⟩ := List.sublist_map_iff.mp hs1
          exact ⟨sub, hsub, by rw [← hmap, hP_eq]⟩
        · -- `s2 = [pBig * P * P]`: complement of `s1` in `weights` has product `P`.
          simp only [List.prod_cons, List.prod_nil, mul_one] at hs_eq
          obtain ⟨r, hr⟩ := hs1.exists_perm_append
          have hr_prod : s1.prod * r.prod = W0 := by
            rw [hW0_def, ← List.prod_append, hr.prod_eq]
          have hs1_pos : 0 < s1.prod :=
            list_prod_pos_of_one_le fun x hx => by
              obtain ⟨T, hT, rfl⟩ := List.mem_map.mp (hs1.subset hx)
              exact ha_pos T hT
          have hP_eq : r.prod = P := by
            have h1 : pBig * P * (s1.prod * P) = pBig * P * W0 := by linarith
            have h2 : s1.prod * P = W0 :=
              Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpBig_prime.pos hP_pos) h1
            exact Nat.eq_of_mul_eq_mul_left hs1_pos (hr_prod.trans h2.symm)
          obtain ⟨r', hr'perm, hr'sub⟩ : ∃ r', r'.Perm r ∧ r' <+ weights := by
            have hsp : r <+~ weights :=
              (List.sublist_append_right s1 r).subperm.trans hr.symm.subperm
            exact hsp
          obtain ⟨sub, hsub, hmap⟩ := List.sublist_map_iff.mp hr'sub
          exact ⟨sub, hsub, by rw [← hmap, hr'perm.prod_eq, hP_eq]⟩
        · -- `s2 = [pBig * W0, pBig * P * P]`: `pBig ^ 2 ∣ pBig * W0 * P`, contradiction.
          simp only [List.prod_cons, List.prod_nil, mul_one] at hs_eq
          have hdvd : pBig ∣ W0 * P := by
            have h1 : pBig * (s1.prod * W0 * pBig * P * P) = pBig * (W0 * P) := by linarith
            have h2 := Nat.eq_of_mul_eq_mul_left hpBig_prime.pos h1
            exact ⟨s1.prod * W0 * P * P, by linarith⟩
          rcases hpBig_prime.dvd_mul.mp hdvd with h | h
          · exact (hpBig_not_dvd_W0 h).elim
          · exact (hpBig_not_dvd_P h).elim
      obtain ⟨sub, hsub, hsub_prod⟩ := hex_sub
      -- Every `u ∈ C.flatten` occurs in exactly one list of `sub`.
      have hcount : ∀ u ∈ C.flatten, sub.countP (fun T => decide (u ∈ T)) = 1 := by
        intro u hu
        have huU : u ∈ U := mem_dedupList.mpr hu
        have hP_fac : P.factorization (p u) = 1 := by
          rw [hP_def, ha_eq, factorization_map_primes (dedupList_nodup C.flatten) hp_prime hp_inj]
          simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not]
          exact ⟨u, huU, rfl⟩
        have hsub_fac : ((sub.map a).prod).factorization (p u) =
            sub.countP (fun T => decide (u ∈ T)) := by
          rw [factorization_list_prod (fun x hx => by
            obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hx
            exact (Nat.pos_of_ne_zero (Nat.ne_of_gt (ha_pos T (hsub.subset hT)))).ne')]
          rw [List.map_map]
          have hcongr : ∀ T ∈ sub, (a T).factorization (p u) = (decide (u ∈ T)).toNat := by
            intro T hT
            have hTC : T ∈ C := hsub.subset hT
            rw [ha_eq, factorization_map_primes (hCtri T hTC).2
              (fun v hv => hp_prime v (mem_dedupList.mpr (List.mem_flatten.mpr ⟨T, hTC, hv⟩)))
              (fun v hv w hw => hp_inj v (mem_dedupList.mpr (List.mem_flatten.mpr ⟨T, hTC, hv⟩))
                w (mem_dedupList.mpr (List.mem_flatten.mpr ⟨T, hTC, hw⟩)))]
            by_cases huT : u ∈ T
            · have hex : ∃ v ∈ T, p v = p u := ⟨u, huT, rfl⟩
              simp [huT, hex]
            · have hnot : ¬ ∃ v ∈ T, p v = p u := by
                rintro ⟨v, hv, hpv⟩
                have hvU : v ∈ U := mem_dedupList.mpr (List.mem_flatten.mpr ⟨T, hTC, hv⟩)
                exact huT (hp_inj v hvU u huU hpv ▸ hv)
              simp [huT, hnot]
          rw [List.map_congr_left (fun T hT => by
            simp only [Function.comp_apply]; exact hcongr T hT)]
          clear hcongr hsub_prod hP_fac hsub
          induction sub with
          | nil => simp
          | cons T rest ih =>
            rw [List.map_cons, List.sum_cons, List.countP_cons, ih]
            cases decide (u ∈ T) <;> simp [Nat.add_comm]
        rw [hsub_prod] at hsub_fac
        exact hsub_fac.symm.trans hP_fac
      -- `sub` must be `Nodup`, since each `T ∈ sub` has length 3 (so is nonempty).
      have hsub_nodup : sub.Nodup := by
        rw [List.nodup_iff_count_le_one]
        intro T
        by_contra hgt
        push Not at hgt
        have hTsub : T ∈ sub := List.count_pos_iff.mp (by omega)
        have hTC : T ∈ C := hsub.subset hTsub
        obtain ⟨u, huT⟩ := List.exists_mem_of_length_pos (l := T) (by rw [(hCtri T hTC).1]; omega)
        have huflat : u ∈ C.flatten := List.mem_flatten.mpr ⟨T, hTC, huT⟩
        have hle : sub.count T ≤ sub.countP (fun S => decide (u ∈ S)) := by
          rw [List.count_eq_countP]
          refine List.countP_mono_left fun S _ hST => ?_
          have hEq : S = T := by simpa using hST
          simp [hEq, huT]
        have hc1 := hcount u huflat
        omega
      refine ⟨hCtri, sub.toFinset, fun T hT => hsub.subset (List.mem_toFinset.mp hT), ?_⟩
      intro u hu
      have hfilt_eq :
          sub.toFinset.filter (u ∈ ·) = (sub.filter fun T => decide (u ∈ T)).toFinset := by
        ext T
        simp
      rw [hfilt_eq, List.toFinset_card_of_nodup (hsub_nodup.filter _),
        ← List.countP_eq_length_filter]
      exact hcount u hu
    · -- 3XC YES → PPP YES
      rintro ⟨_, D, hDC, hD⟩
      rw [mem_productPartition_iff_multiset]
      refine ⟨hpos_all, (D.val.map a) + {pBig * W0}, ?_, ?_⟩
      · have hDle : D.val ≤ (C : Multiset (List ℕ)) :=
          (Multiset.le_iff_subset D.nodup).mpr fun T hT => Multiset.mem_coe.mpr (hDC T hT)
        have hmap_le : D.val.map a ≤ (weights : Multiset ℕ) := by
          rw [hweights_def, ← Multiset.map_coe]
          exact Multiset.map_le_map hDle
        have hpair_le : ({pBig * W0} : Multiset ℕ) ≤ ([pBig * W0, pBig * P * P] : Multiset ℕ) := by
          change {pBig * W0} ≤ pBig * W0 ::ₘ {pBig * P * P}
          simp
        rw [← Multiset.coe_add]
        exact add_le_add hmap_le hpair_le
      · -- Show `(D.val.map a).prod = P`.
        have hDprod : (D.val.map a).prod = P := by
          have hP_fin : P = ∏ u ∈ U.toFinset, p u := by
            rw [hP_def, ha_eq, ← Multiset.prod_coe, ← Multiset.map_coe,
              Finset.prod_eq_multiset_prod, List.toFinset_val,
              List.Nodup.dedup (dedupList_nodup C.flatten)]
          have hD_fin : (D.val.map a).prod = ∏ T ∈ D, ∏ u ∈ T.toFinset, p u := by
            rw [← Finset.prod_eq_multiset_prod]
            refine Finset.prod_congr rfl fun T hT => ?_
            rw [ha_eq, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.prod_eq_multiset_prod,
              List.toFinset_val, List.Nodup.dedup (hCtri T (hDC T hT)).2]
          rw [hD_fin, hP_fin, ← Finset.prod_biUnion]
          · congr 1
            ext u
            simp only [Finset.mem_biUnion, List.mem_toFinset]
            constructor
            · rintro ⟨T, hTD, huT⟩
              exact mem_dedupList.mpr (List.mem_flatten.mpr ⟨T, hDC T hTD, huT⟩)
            · intro hu
              have huflat : u ∈ C.flatten := mem_dedupList.mp hu
              obtain ⟨T, hT⟩ := Finset.card_pos.mp (by rw [hD u huflat]; omega)
              simp only [Finset.mem_filter] at hT
              exact ⟨T, hT.1, hT.2⟩
          · intro T₁ hT₁ T₂ hT₂ hne
            change Disjoint T₁.toFinset T₂.toFinset
            rw [Finset.disjoint_left]
            intro u hu₁ hu₂
            rw [List.mem_toFinset] at hu₁ hu₂
            have huflat : u ∈ C.flatten := List.mem_flatten.mpr ⟨T₁, hDC T₁ hT₁, hu₁⟩
            obtain ⟨T₀, hT₀⟩ := Finset.card_eq_one.mp (hD u huflat)
            have h1 : T₁ = T₀ := Finset.mem_singleton.mp (hT₀ ▸ Finset.mem_filter.mpr ⟨hT₁, hu₁⟩)
            have h2 : T₂ = T₀ := Finset.mem_singleton.mp (hT₀ ▸ Finset.mem_filter.mpr ⟨hT₂, hu₂⟩)
            exact hne (h1.trans h2.symm)
        rw [Multiset.prod_add, Multiset.prod_singleton, hDprod, htotal_prod]
        ring
  · -- Invalid 3XC syntax: output is `[2] ∉ ProductPartition`.
    simp only [threeExactCoverToProductPartition, htri, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h => (singleton_two_notMem_productPartition h).elim, fun h => ?_⟩
    exfalso
    apply htri
    rw [List.all_eq_true]
    intro S hS
    exact (isTripleCheck_eq_true_iff S).mpr (h.1 S hS)

private theorem computableInPolyTime_elemPrime :
    ComputableInPolyTime (fun q : (List ℕ × List ℕ) × ℕ => elemPrime q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encNat) (encList encNat)) encNat) encNat := by
  unfold elemPrime
  exact listGetDWithInput ((fst _ _).snd') (idxOfWithInput ((fst _ _).fst') (snd _ _)) 2

private theorem computableInPolyTime_tripleWeight :
    ComputableInPolyTime (fun q : (List ℕ × List ℕ) × List ℕ => tripleWeight q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encNat) (encList encNat)) (encList encNat)) encNat := by
  unfold tripleWeight
  refine binary_prod.comp ?_
  exact mapWithInput (snd _ _)
    (computableInPolyTime_elemPrime.comp ((fst _ _).fst'.prod (snd _ _)))

private theorem computableInPolyTime_reduceCore :
    ComputableInPolyTime reduceCore
      (encPair encNatSetList (encPair (encList encNat) (encList encNat))) (encList encNat) := by
  let encIn := encPair encNatSetList (encPair (encList encNat) (encList encNat))
  have hC : ComputableInPolyTime (fun p : List (List ℕ) × (List ℕ × List ℕ) => p.1)
      encIn encNatSetList := fst _ _
  have hUP : ComputableInPolyTime (fun p : List (List ℕ) × (List ℕ × List ℕ) => p.2)
      encIn (encPair (encList encNat) (encList encNat)) := snd _ _
  have hU : ComputableInPolyTime (fun p : List (List ℕ) × (List ℕ × List ℕ) => p.2.1)
      encIn (encList encNat) := hUP.fst'
  have hprimes : ComputableInPolyTime (fun p : List (List ℕ) × (List ℕ × List ℕ) => p.2.2)
      encIn (encList encNat) := hUP.snd'
  have hpBig : ComputableInPolyTime
      (fun p : List (List ℕ) × (List ℕ × List ℕ) => p.2.2.getD p.2.1.length 2)
      encIn encNat :=
    listGetDWithInput hprimes ((length_list encNat).comp hU) 2
  have hweights : ComputableInPolyTime
      (fun p : List (List ℕ) × (List ℕ × List ℕ) => p.1.map (tripleWeight p.2.1 p.2.2))
      encIn (encList encNat) :=
    mapWith computableInPolyTime_tripleWeight hUP hC
  have hW0 : ComputableInPolyTime
      (fun p : List (List ℕ) × (List ℕ × List ℕ) => (p.1.map (tripleWeight p.2.1 p.2.2)).prod)
      encIn encNat :=
    binary_prod.comp hweights
  have hP : ComputableInPolyTime
      (fun p : List (List ℕ) × (List ℕ × List ℕ) => tripleWeight p.2.1 p.2.2 p.2.1)
      encIn encNat :=
    computableInPolyTime_tripleWeight.comp (hUP.prod hU)
  have htail1 : ComputableInPolyTime
      (fun p : List (List ℕ) × (List ℕ × List ℕ) =>
        p.2.2.getD p.2.1.length 2 * (p.1.map (tripleWeight p.2.1 p.2.2)).prod)
      encIn encNat :=
    binary_mul' hpBig hW0
  have htail2 : ComputableInPolyTime
      (fun p : List (List ℕ) × (List ℕ × List ℕ) =>
        p.2.2.getD p.2.1.length 2 * tripleWeight p.2.1 p.2.2 p.2.1 *
          tripleWeight p.2.1 p.2.2 p.2.1)
      encIn encNat :=
    binary_mul' (binary_mul' hpBig hP) hP
  unfold reduceCore
  exact (listAppend encNat).comp
    (hweights.prod
      ((cons encNat).comp (htail1.prod ((cons encNat).comp (htail2.prod (const []))))))

/-- The reduction `threeExactCoverToProductPartition` is computable in polynomial time. -/
theorem computableInPolyTime_threeExactCoverToProductPartition :
    ComputableInPolyTime threeExactCoverToProductPartition encNatSetList (encList encNat) := by
  have hall : ComputableInPolyTime (fun C : List (List ℕ) => C.all isTripleCheck)
      encNatSetList encBool :=
    allWithInput (id' (encIn := encNatSetList))
      (computableInPolyTime_isTripleCheck.comp (snd _ _))
  have hU : ComputableInPolyTime (fun C : List (List ℕ) => dedupList C.flatten)
      encNatSetList (encList encNat) :=
    computableInPolyTime_dedupList.comp (flatten encNat)
  have hprimes : ComputableInPolyTime
      (fun C : List (List ℕ) => firstPrimes ((dedupList C.flatten).length + 1))
      encNatSetList (encList encNat) :=
    computableInPolyTime_firstPrimes.comp (unary_add' ((length_list encNat).comp hU) (const 1))
  have hbranch : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        let U := dedupList C.flatten
        reduceCore (C, (U, firstPrimes (U.length + 1))))
      encNatSetList (encList encNat) :=
    computableInPolyTime_reduceCore.comp ((id' (encIn := encNatSetList)).prod (hU.prod hprimes))
  unfold threeExactCoverToProductPartition
  exact hall.ite' hbranch (const [2])

/-- `ThreeExactCover` reduces in polynomial time to `ProductPartition`. -/
theorem polyTimeReducible_threeExactCover_productPartition :
    PolyTimeReducible encNatSetList (encList encNat) ThreeExactCover ProductPartition :=
  ⟨threeExactCoverToProductPartition, computableInPolyTime_threeExactCoverToProductPartition,
    fun C => (threeExactCoverToProductPartition_mem_iff C).symm⟩

/-- **Product Partition is NP-hard** (Ng et al. 2010), proved unconditionally from 3-Exact Cover
under standard Lean axioms. -/
theorem productPartition_npHard : NPHard (encList encNat) ProductPartition :=
  ThreeExactCover_npHard.trans polyTimeReducible_threeExactCover_productPartition

/-- **Product Partition is NP-complete**, proved unconditionally under standard Lean axioms. -/
theorem productPartition_npComplete : NPComplete (encList encNat) ProductPartition :=
  ⟨productPartition_mem_NP, productPartition_npHard⟩

/-! ### Concrete ground witnesses -/

/-- Non-trivial YES-instance witness: `[2, 3, 6]` splits into `{2, 3}` and `{6}`. -/
theorem productPartition_yes_witness : [2, 3, 6] ∈ ProductPartition := by
  rw [mem_productPartition_iff_sublist]
  refine ⟨by decide, [2, 3], by decide, by norm_num⟩

/-- Non-trivial NO-instance witness: `[2, 3, 5]` has product `30`, which is not a square. -/
theorem productPartition_no_witness : [2, 3, 5] ∉ ProductPartition := by
  rw [mem_productPartition_iff_sublist]
  rintro ⟨_, s, hs, hsq⟩
  have hmem := List.mem_sublists.mpr hs
  simp only [List.sublists, List.foldr_cons, List.foldr_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hsq

end Papers.arxiv_2511_17105
