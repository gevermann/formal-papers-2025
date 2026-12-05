module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saveliy V. Skresanov, "On finite groups
   with exactly one noncommutator", arXiv:2509.17587 (v1), https://arxiv.org/abs/2509.17587.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Commutator.Basic
public import Papers.arxiv_2509_17587.WreathCommutator

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group
import Papers.arxiv_2509_17587.Mathieu22Classes

/-!
# Base Commutators and the Unique Noncommutator `tNoncomm` in `GMacHale`

This module proves the two base-vector commutator results in `GMacHale`:

* `tNoncomm_not_mem_commutatorSet`: the central involution `tNoncomm = (allOnesVec, 1)` is not a
  commutator in `GMacHale`.
* `mkGMacHale_one_mem_commutatorSet_of_ne`: every other base element `(w, 1) ∈ GMacHale` with
  `w ≠ allOnesVec` is a commutator in `GMacHale`.
-/

public section

namespace Papers.arxiv_2509_17587

open scoped commutatorElement Pointwise

/-! ### 1. Local word evaluation and `ZMod 2` / bitmask utilities -/

private def m3L : Equiv.Perm (Fin 22) :=
  ⟨![19, 18, 17, 16, 4, 5, 21, 20, 15, 14, 9, 8, 0, 1, 3, 2, 10, 11, 7, 6, 13, 12],
   ![12, 13, 15, 14, 4, 5, 19, 18, 11, 10, 16, 17, 21, 20, 9, 8, 3, 2, 1, 0, 7, 6],
   by decide, by decide⟩

private def m4L : Equiv.Perm (Fin 22) :=
  ⟨![11, 10, 7, 6, 21, 20, 8, 9, 18, 19, 12, 13, 4, 5, 3, 2, 16, 17, 14, 15, 0, 1],
   ![20, 21, 15, 14, 12, 13, 3, 2, 6, 7, 1, 0, 10, 11, 18, 19, 16, 17, 8, 9, 5, 4],
   by decide, by decide⟩

private def localChar (c : Char) : Equiv.Perm (Fin 22) :=
  if c = 'a' then m3L else if c = 'A' then m3L⁻¹
  else if c = 'b' then m4L else if c = 'B' then m4L⁻¹ else 1

private def localWord (w : String) : Equiv.Perm (Fin 22) :=
  (w.toList.map localChar).prod

private theorem coe_wordToM22L (w : String) :
    (wordToM22 w : Equiv.Perm (Fin 22)) = localWord w := by
  have hm3 : (m3Elem : Equiv.Perm (Fin 22)) = m3L := by ext i; rw [coe_m3Elem, m3Perm_apply]; rfl
  have hm4 : (m4Elem : Equiv.Perm (Fin 22)) = m4L := by ext i; rw [coe_m4Elem, m4Perm_apply]; rfl
  rw [wordToM22_def, localWord]; induction w.toList with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih]; congr 1
    split <;> simp_all [localChar]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b h; decide
private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by revert a h; decide
private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma bool_xor_zmod2 (a b : Bool) :
    ((a != b).toNat : ZMod 2) = (a.toNat : ZMod 2) + (b.toNat : ZMod 2) := by
  cases a <;> cases b <;> decide
private lemma bool_not_zmod2 (a : Bool) :
    ((!a).toNat : ZMod 2) = (a.toNat : ZMod 2) + 1 := by cases a <;> decide
private lemma bool_beq_fin_zmod2 (k : ℕ) (hk : k < 11) (b : Fin 11) :
    ((k == b.1).toNat : ZMod 2) = if (⟨k, hk⟩ : Fin 11) = b then 1 else 0 := by
  by_cases h : (⟨k, hk⟩ : Fin 11) = b
  · subst h; simp
  · simp [h, beq_false_of_ne (fun e ↦ h (Fin.ext e))]

private def maskToFinset (m : ℕ) : Finset (Fin 22) := Finset.univ.filter fun i ↦ m.testBit i.1

private lemma odd_card_maskToFinset_of_foldl {m : ℕ}
    (h : (List.finRange 22).foldl (fun b (i : Fin 22) ↦ b != m.testBit i.1) false = true) :
    Odd (maskToFinset m).card := by
  have hsum : ∑ i : Fin 22, ((m.testBit i.1).toNat : ZMod 2) = 1 := by
    rw [← foldl_xor_finRange_eq_sum, h]; decide
  have hcard : ((maskToFinset m).card : ZMod 2) = ∑ i : Fin 22, ((m.testBit i.1).toNat : ZMod 2) :=
    by rw [maskToFinset, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
       exact Finset.sum_congr rfl fun i _ ↦ by cases m.testBit i.1 <;> simp
  rw [← hcard] at hsum
  rcases Nat.mod_two_eq_zero_or_one (maskToFinset m).card with hm | hm
  · exfalso; rw [(ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hm)] at hsum
    revert hsum; decide
  · exact Nat.odd_iff.mpr hm

private lemma isEvenVec_maskToVec_of_foldl {m : ℕ}
    (h : (List.finRange 22).foldl (fun b (i : Fin 22) ↦ b != m.testBit i.1) false = false) :
    IsEvenVec (maskToVec m) := by
  simp only [isEvenVec_iff, maskToVec_apply]
  rw [← foldl_xor_finRange_eq_sum (fun i : Fin 22 ↦ m.testBit i.1), h]; decide

/-! ### 2. Good sets, annihilator lemma, and exhaustion of commuting pairs -/

private def GoodSet (m : M22) (S : Finset (Fin 22)) : Prop :=
  (∀ i ∈ S, m • i ∈ S) ∨ (S.card = 11 ∧ ∀ i ∈ S, m • i ∉ S)

private lemma even_annihilator {m : M22} {S : Finset (Fin 22)} (hS : GoodSet m S)
    {w : Fin 22 → ZMod 2} (hw : IsEvenVec w) :
    ∑ i ∈ S, (w + permActVec m w) i = 0 := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, permActVec_apply]
  rcases hS with hm | ⟨hcard, hm⟩
  · have himg : S.image (fun i ↦ m • i) = S := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr hm)
      (by rw [Finset.card_image_of_injective S (MulAction.injective m)])
    have hsum : ∑ i ∈ S, w (m⁻¹ • i) = ∑ i ∈ S, w i := Finset.sum_bij (fun i _ ↦ m⁻¹ • i)
      (fun i hi ↦ by
        rw [← himg, Finset.mem_image] at hi; obtain ⟨j, hj, rfl⟩ := hi; simpa using hj)
      (fun _ _ _ _ h ↦ MulAction.injective m⁻¹ h) (fun b hb ↦ ⟨m • b, hm b hb, by simp⟩)
      (fun _ _ ↦ rfl)
    rw [hsum]; exact zmod2_add_self _
  · have hcomp_card : (Finset.univ \ S).card = 11 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
    have himg : S.image (fun i ↦ m • i) = Finset.univ \ S := Finset.eq_of_subset_of_card_le
      (fun j hj ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm i hi⟩)
      (by rw [Finset.card_image_of_injective S (MulAction.injective m), hcard, hcomp_card])
    have hsum : ∑ i ∈ S, w (m⁻¹ • i) = ∑ i ∈ Finset.univ \ S, w i :=
      Finset.sum_bij (fun i _ ↦ m⁻¹ • i)
        (fun i hi ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦
          hm (m⁻¹ • i) hmem (by simpa using hi)⟩)
        (fun _ _ _ _ h ↦ MulAction.injective m⁻¹ h)
        (fun b hb ↦ ⟨m • b, by
          by_contra hnot
          have hmem : m • b ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          rw [← himg, Finset.mem_image] at hmem; obtain ⟨i, hi, heq⟩ := hmem
          exact (Finset.mem_sdiff.mp hb).2 ((MulAction.injective m heq.symm) ▸ hi), by simp⟩)
        (fun _ _ ↦ rfl)
    rw [hsum, add_comm, Finset.sum_sdiff (Finset.subset_univ S)]; exact (isEvenVec_iff w).mp hw

private lemma no_common_goodSet {x y : M22} {u v : Fin 22 → ZMod 2}
    (hu : IsEvenVec u) (hv : IsEvenVec v)
    (heq : (u + permActVec y u) + (v + permActVec x v) = allOnesVec)
    {S : Finset (Fin 22)} (hodd : Odd S.card) (hx : GoodSet x S) (hy : GoodSet y S) : False := by
  have hlhs : ∑ i ∈ S, ((u + permActVec y u) + (v + permActVec x v)) i = 0 := by
    rw [Finset.sum_congr rfl fun i _ ↦ Pi.add_apply _ _ i, Finset.sum_add_distrib,
      even_annihilator hy hu, even_annihilator hx hv, zero_add]
  have hsum : (0 : ZMod 2) = S.card :=
    hlhs.symm.trans ((Finset.sum_congr rfl fun i _ ↦ congrFun heq i).trans (by
      simp only [allOnesVec_apply, Finset.sum_const, nsmul_eq_mul, mul_one]))
  rcases hodd with ⟨k, hk⟩
  rw [hk, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul,
    zero_add] at hsum
  revert hsum; decide

private lemma preserves_pow_of_preserves {m : M22} {S : Finset (Fin 22)}
    (h : ∀ i ∈ S, m • i ∈ S) : ∀ (k : ℤ), ∀ i ∈ S, (m ^ k) • i ∈ S := by
  have hnat : ∀ (g : M22), (∀ i ∈ S, g • i ∈ S) →
      ∀ (n : ℕ), ∀ i ∈ S, (g ^ n) • i ∈ S := by
    intro g hg n; induction n with
    | zero => intro i hi; simpa using hi
    | succ n ih => intro i hi; rw [pow_succ', mul_smul]; exact hg _ (ih i hi)
  have hinv : ∀ i ∈ S, m⁻¹ • i ∈ S := by
    have himg : S.image (fun j ↦ m • j) = S := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr h)
      (by rw [Finset.card_image_of_injective S (MulAction.injective m)])
    intro i hi; rw [← himg, Finset.mem_image] at hi; obtain ⟨j, hj, rfl⟩ := hi; simpa using hj
  intro k i hi; cases k with
  | ofNat n => simpa using hnat m h n i hi
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hnat m⁻¹ hinv (n + 1) i hi

private lemma centralizer_eq_zpowers_of_card_le {r : M22} {n : ℕ}
    (hord : orderOf r = n) (hcard : Nat.card (Subgroup.centralizer {r}) ≤ n) :
    Subgroup.centralizer {r} = Subgroup.zpowers r := by
  have hle : Subgroup.zpowers r ≤ Subgroup.centralizer {r} := by
    rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]; rintro x rfl; rfl
  have hcard' : Nat.card (Subgroup.centralizer {r}) ≤ Nat.card (Subgroup.zpowers r) := by
    rw [Nat.card_zpowers, hord]; exact hcard
  exact SetLike.coe_injective (Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hle hcard').symm

private lemma isConj_orderOf_eq {a b : M22} (h : IsConj a b) : orderOf a = orderOf b := by
  rw [isConj_iff] at h; obtain ⟨c, rfl⟩ := h; rw [orderOf_eq_orderOf_iff]; intro n; rw [conj_pow]
  exact ⟨fun hn ↦ by rw [hn]; group,
    fun hn ↦ conj_injective (by rw [hn]; group : c * a ^ n * c⁻¹ = c * 1 * c⁻¹)⟩

private def c3Words : List String :=
  ["", "aaBaBab", "baaBBAb", "BabbAAB", "BAbAbAA", "aabbAAbA", "aBaaBBAA", "aBabbAAb",
   "ABBAbbAb", "baababba", "bAABABaB", "bAbabaaB", "ababAABBA", "AABaabbAB", "AbABABBab",
   "AbbaaBaBB", "baBBAAbaa", "BABAAbaabb"]
private def c3Masks : List ℕ :=
  [256, 256, 33856, 33856, 256, 327684, 327684, 256, 8209, 256, 256, 256, 33856, 8209, 256,
   256, 8209, 327684]
private theorem c3Words_inj : ∀ k₁ k₂ : Fin 18,
    localWord (c3Words.getD k₁.1 "") = localWord (c3Words.getD k₂.1 "") → k₁ = k₂ := by
  decide +kernel
private theorem c3Words_comm : ∀ k : Fin 18, localWord (c3Words.getD k.1 "") *
    localWord "BAbAbAA" = localWord "BAbAbAA" * localWord (c3Words.getD k.1 "") := by
  decide +kernel
private theorem c3Masks_spec : ∀ k : Fin 18,
    ((List.finRange 22).foldl
        (fun b (i : Fin 22) ↦ b != (c3Masks.getD k.1 0).testBit i.1) false = true) ∧
      (∀ i : Fin 22, (c3Masks.getD k.1 0).testBit i.1 = true →
        (c3Masks.getD k.1 0).testBit ((localWord "BAbAbAA") i).1 = true ∧
        (c3Masks.getD k.1 0).testBit ((localWord (c3Words.getD k.1 "")) i).1 = true) := by
  decide +kernel

private def s8Set : Finset (Fin 22) := {0, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15}
private theorem s8Set_card : s8Set.card = 11 := by decide
private theorem s8Set_swap_g8 : ∀ i : Fin 22, i ∈ s8Set ↔ localWord "aaB" i ∉ s8Set := by
  decide +kernel
private def paOrb0Mask : ℕ := 2464409
private theorem paOrb0_spec :
    ((List.finRange 22).foldl (fun b (i : Fin 22) ↦ b != paOrb0Mask.testBit i.1) false = true) ∧
      (∀ i : Fin 22, paOrb0Mask.testBit i.1 = true →
        paOrb0Mask.testBit ((localWord "aab") i).1 = true) := by decide +kernel
private theorem rep5A_preserves_8 : (localWord "aBAABABB") 8 = 8 := by decide +kernel
private theorem rep6A_preserves_set : ∀ i : Fin 22, i ∈ ({2, 7, 14} : Finset (Fin 22)) →
    (localWord "babaBabba") i ∈ ({2, 7, 14} : Finset (Fin 22)) := by decide +kernel

private lemma absurd_of_mem_zpowers_g8 {x y : M22}
    (hx : x ∈ Subgroup.zpowers g8Elem) (hy : y ∈ Subgroup.zpowers g8Elem)
    {u v : Fin 22 → ZMod 2} (hu : IsEvenVec u) (hv : IsEvenVec v)
    (heq : (u + permActVec y u) + (v + permActVec x v) = allOnesVec) : False := by
  have hstep : ∀ i : Fin 22, i ∈ s8Set ↔ g8Elem • i ∉ s8Set := fun i ↦ by
    change i ∈ s8Set ↔ g8Elem.1 i ∉ s8Set; rw [g8Elem_def, coe_wordToM22L]; exact s8Set_swap_g8 i
  have hpow : ∀ n : ℕ, (Even n → ∀ i ∈ s8Set, (g8Elem ^ n) • i ∈ s8Set) ∧
      (Odd n → ∀ i ∈ s8Set, (g8Elem ^ n) • i ∉ s8Set) := fun n ↦ by
    induction n with
    | zero => exact ⟨fun _ i hi ↦ by simpa using hi, fun hodd ↦ absurd hodd (by decide)⟩
    | succ n ih =>
      refine ⟨fun hev i hi ↦ ?_, fun hodd i hi ↦ ?_⟩
      · have hodd : Odd n := by rw [Nat.even_iff] at hev; rw [Nat.odd_iff]; omega
        rw [pow_succ', mul_smul]
        have h := ih.2 hodd i hi; rw [hstep] at h; exact not_not.mp h
      · have hev : Even n := by rw [Nat.odd_iff] at hodd; rw [Nat.even_iff]; omega
        rw [pow_succ', mul_smul]; exact (hstep _).mp (ih.1 hev i hi)
  have hgood : ∀ z ∈ Subgroup.zpowers g8Elem, GoodSet z s8Set := fun z hz ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    obtain ⟨m, hm⟩ : ∃ m : ℕ, g8Elem ^ k = g8Elem ^ m := match k with
      | Int.ofNat n => ⟨n, by simp⟩
      | Int.negSucc n => ⟨7 * (n + 1), by
          have h8 : g8Elem ^ 8 = 1 := by rw [← orderOf_g8Elem]; exact pow_orderOf_eq_one g8Elem
          have hinv : g8Elem⁻¹ = g8Elem ^ 7 := by rw [inv_eq_iff_mul_eq_one, ← pow_succ', h8]
          rw [zpow_negSucc, ← inv_pow, hinv, ← pow_mul]⟩
    rw [hm]; rcases Nat.even_or_odd m with h | h
    · exact Or.inl ((hpow m).1 h)
    · exact Or.inr ⟨s8Set_card, (hpow m).2 h⟩
  exact no_common_goodSet hu hv heq (by rw [s8Set_card]; decide) (hgood x hx) (hgood y hy)

private lemma absurd_of_preserves_zpowers {r x y : M22} {S : Finset (Fin 22)}
    (hodd : Odd S.card) (hpres : ∀ i ∈ S, r • i ∈ S)
    (hx : x ∈ Subgroup.zpowers r) (hy : y ∈ Subgroup.zpowers r)
    {u v : Fin 22 → ZMod 2} (hu : IsEvenVec u) (hv : IsEvenVec v)
    (heq : (u + permActVec y u) + (v + permActVec x v) = allOnesVec) : False := by
  obtain ⟨kx, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨ky, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  exact no_common_goodSet hu hv heq hodd
    (Or.inl (preserves_pow_of_preserves hpres kx)) (Or.inl (preserves_pow_of_preserves hpres ky))

private lemma comm_pair_absurd_rep3A {y : M22} (hcomm : Commute rep3A y)
    {u v : Fin 22 → ZMod 2} (hu : IsEvenVec u) (hv : IsEvenVec v)
    (heq : (u + permActVec y u) + (v + permActVec rep3A v) = allOnesVec) : False := by
  let f : Fin 18 → M22 := fun k ↦ wordToM22 (c3Words.getD k.1 "")
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦
    c3Words_inj k₁ k₂ (by simpa only [f, coe_wordToM22L] using congrArg Subtype.val h)
  have hsub : Set.range f ⊆ (Subgroup.centralizer {rep3A} : Set M22) := by
    rintro _ ⟨k, rfl⟩; rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]; rintro z rfl
    exact Subtype.ext <| by
      simp only [f, Subgroup.coe_mul, rep3A_def, coe_wordToM22L]; exact (c3Words_comm k).symm
  have hset : Set.range f = (Subgroup.centralizer {rep3A} : Set M22) :=
    Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hsub
      (by rw [← Nat.card_congr (Equiv.ofInjective f hf_inj), Nat.card_fin]
          exact centralizer_rep3A_card_le)
  obtain ⟨k, rfl⟩ : y ∈ Set.range f := by
    rw [hset, SetLike.mem_coe, Subgroup.mem_centralizer_iff]; rintro z rfl; exact hcomm.eq
  have hspec := c3Masks_spec k
  exact no_common_goodSet hu hv heq (odd_card_maskToFinset_of_foldl hspec.1)
    (Or.inl fun i hi ↦ by
      simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      change (c3Masks.getD k.1 0).testBit (rep3A.1 i).1 = true
      rw [rep3A_def, coe_wordToM22L]; exact (hspec.2 i hi).1)
    (Or.inl fun i hi ↦ by
      simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      change (c3Masks.getD k.1 0).testBit ((f k).1 i).1 = true
      rw [coe_wordToM22L]; exact (hspec.2 i hi).2)

private lemma conj_comm_data {a b c : M22} (hab : Commute a b) {u v : Fin 22 → ZMod 2}
    (heq : (u + permActVec b u) + (v + permActVec a v) = allOnesVec) :
    Commute (c * a * c⁻¹) (c * b * c⁻¹) ∧
      (permActVec c u + permActVec (c * b * c⁻¹) (permActVec c u)) +
        (permActVec c v + permActVec (c * a * c⁻¹) (permActVec c v)) = allOnesVec := by
  refine ⟨?_, ?_⟩
  · rw [Commute, SemiconjBy]; calc c * a * c⁻¹ * (c * b * c⁻¹) = c * (a * b) * c⁻¹ := by group
      _ = c * (b * a) * c⁻¹ := by rw [hab.eq]
      _ = c * b * c⁻¹ * (c * a * c⁻¹) := by group
  · have h1 : permActVec (c * b * c⁻¹) (permActVec c u) = permActVec c (permActVec b u) := by
      simp only [← permActVec_mul]; congr 1; group
    have h2 : permActVec (c * a * c⁻¹) (permActVec c v) = permActVec c (permActVec a v) := by
      simp only [← permActVec_mul]; congr 1; group
    rw [h1, h2, ← permActVec_add, ← permActVec_add, ← permActVec_add, heq, permActVec_allOnesVec]

private lemma comm_pair_absurd_s2 {x y : M22} (hcomm : Commute x y)
    (hx4 : x ^ 4 = 1) (hy4 : y ^ 4 = 1)
    {u v : Fin 22 → ZMod 2} (hu : IsEvenVec u) (hv : IsEvenVec v)
    (heq : (u + permActVec y u) + (v + permActVec x v) = allOnesVec) : False := by
  let K : Subgroup M22 := Subgroup.closure ({x, y} : Set M22)
  have hK_comm : ∀ a ∈ K, ∀ b ∈ K, Commute a b := fun a ha b hb ↦ by
    refine Subgroup.closure_induction (p := fun a _ ↦ Commute a b) (fun z hz ↦ ?_)
      (Commute.one_left b) (fun _ _ _ _ ↦ Commute.mul_left) (fun _ _ h ↦ h.inv_left) ha
    refine Subgroup.closure_induction (p := fun b _ ↦ Commute z b) (fun w hw ↦ ?_)
      (Commute.one_right z) (fun _ _ _ _ ↦ Commute.mul_right) (fun _ _ h ↦ h.inv_right) hb
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
      first | exact rfl | exact hcomm | exact hcomm.symm
  have hK_pow4 : ∀ g ∈ K, g ^ 4 = 1 := fun g hg ↦
    Subgroup.closure_induction (p := fun g _ ↦ g ^ 4 = 1) (by rintro z (rfl | rfl) <;> assumption)
      rfl (fun a b ha hb ha4 hb4 ↦ by rw [(hK_comm a ha b hb).mul_pow, ha4, hb4, mul_one])
      (fun a _ ha4 ↦ by rw [inv_pow, ha4, inv_one]) hg
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK_pgroup : IsPGroup 2 K := fun ⟨g, hg⟩ ↦ ⟨2, Subtype.ext (by simpa using hK_pow4 g hg)⟩
  obtain ⟨Q, hKQ⟩ := hK_pgroup.exists_le_sylow
  have hfact : Nat.card S2Subgroup = 2 ^ (Nat.card M22).factorization 2 := by
    rw [natCard_S2Subgroup, natCard_M22, show (7920 : ℕ).factorization 2 = 4 by
      have h4 : 4 ≤ (7920 : ℕ).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
      have h5 : ¬ 5 ≤ (7920 : ℕ).factorization 2 := fun h ↦
        absurd ((Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mpr h) (by decide)
      omega]; decide
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq M22 Q (Sylow.ofCard S2Subgroup hfact)
  have hc_mem : ∀ g ∈ K, c * g * c⁻¹ ∈ S2Subgroup := fun g hg ↦ by
    have hsmul : MulAut.conj c g ∈ ((c • Q : Sylow 2 M22) : Subgroup M22) := by
      rw [Sylow.coe_subgroup_smul]
      exact Subgroup.smul_mem_pointwise_smul g (MulAut.conj c) Q (hKQ hg)
    rw [hc] at hsmul; simpa [MulAut.conj_apply] using hsmul
  let x' := c * x * c⁻¹; let y' := c * y * c⁻¹
  let u' := permActVec c u; let v' := permActVec c v
  obtain ⟨hcomm', heq'⟩ := conj_comm_data (c := c) hcomm heq
  have hu' : IsEvenVec u' := isEvenVec_permActVec c hu
  have hv' : IsEvenVec v' := isEvenVec_permActVec c hv
  have odd_pow : ∀ (a b : M22) (k : Fin 4) (ua vb : Fin 22 → ZMod 2), Commute a b →
      IsEvenVec ua → IsEvenVec vb → (ua + permActVec b ua) + (vb + permActVec a vb) = allOnesVec →
      a = g8Elem ^ (2 * k.1 + 1) → False := fun a b k ua vb hab hua hvb heqab ha ↦ by
    have h8 : g8Elem ^ 8 = 1 := by rw [← orderOf_g8Elem]; exact pow_orderOf_eq_one g8Elem
    have hg8_pow : a ^ (2 * k.1 + 1) = g8Elem := by
      rw [ha, ← pow_mul, ← Nat.div_add_mod ((2 * k.1 + 1) * (2 * k.1 + 1)) 8, pow_add, pow_mul,
        h8, one_pow, one_mul, (by decide : ∀ j : Fin 4, ((2 * j.1 + 1) * (2 * j.1 + 1)) % 8 = 1) k,
        pow_one]
    have hb_mem : b ∈ Subgroup.zpowers g8Elem := by
      rw [← centralizer_g8Elem_eq_zpowers, Subgroup.mem_centralizer_iff]
      rintro z rfl; rw [← hg8_pow]; exact (hab.pow_left _).eq
    exact absurd_of_mem_zpowers_g8 (by rw [ha]; exact pow_mem (Subgroup.mem_zpowers g8Elem) _)
      hb_mem hua hvb heqab
  rcases s2_comm_dichotomy x' y' (hc_mem x (Subgroup.subset_closure (by simp)))
      (hc_mem y (Subgroup.subset_closure (by simp))) hcomm' with ⟨i, hi1, hi2⟩ | ⟨k, hk | hk⟩
  · exact no_common_goodSet hu' hv' heq' (by simp : Odd ({i} : Finset (Fin 22)).card)
      (Or.inl fun j hj ↦ by rw [Finset.mem_singleton] at hj ⊢; subst hj; exact hi1)
      (Or.inl fun j hj ↦ by rw [Finset.mem_singleton] at hj ⊢; subst hj; exact hi2)
  · exact odd_pow x' y' k u' v' hcomm' hu' hv' heq' hk
  · exact odd_pow y' x' k v' u' hcomm'.symm hv' hu' (by rw [add_comm]; exact heq') hk

private def isHeavy (a : M22) : Prop :=
  IsConj a rep3A ∨ IsConj a rep5A ∨ IsConj a rep6A ∨ IsConj a rep8A ∨
    IsConj a rep8B ∨ IsConj a rep11A ∨ IsConj a rep11B

private lemma comm_pair_absurd (x y : M22) (hcomm : Commute x y)
    (u v : Fin 22 → ZMod 2) (hu : IsEvenVec u) (hv : IsEvenVec v)
    (heq : (u + permActVec y u) + (v + permActVec x v) = allOnesVec) : False := by
  have conj_red : ∀ (r a b : M22), IsConj a r → Commute a b →
      ∀ (ua vb : Fin 22 → ZMod 2), IsEvenVec ua → IsEvenVec vb →
      (ua + permActVec b ua) + (vb + permActVec a vb) = allOnesVec →
      (∀ (y' : M22) (u' v' : Fin 22 → ZMod 2), Commute r y' → IsEvenVec u' → IsEvenVec v' →
        (u' + permActVec y' u') + (v' + permActVec r v') = allOnesVec → False) → False :=
    fun r a b har hab ua vb hua hvb heqab hred ↦ by
      obtain ⟨c, rfl⟩ := isConj_iff.mp har; have hcd := conj_comm_data (c := c) hab heqab
      exact hred (c * b * c⁻¹) (permActVec c ua) (permActVec c vb) hcd.1
        (isEvenVec_permActVec c hua) (isEvenVec_permActVec c hvb) hcd.2
  have mem_zp : ∀ {r z : M22} {n : ℕ}, orderOf r = n →
      Nat.card (Subgroup.centralizer {r}) ≤ n → Commute r z → z ∈ Subgroup.zpowers r :=
    fun hord hle hcz ↦ by
      rw [← centralizer_eq_zpowers_of_card_le hord hle, Subgroup.mem_centralizer_iff]
      rintro w rfl; exact hcz.eq
  have pa_pres :
      ∀ i ∈ maskToFinset paOrb0Mask, rep11A • i ∈ maskToFinset paOrb0Mask := fun i hi ↦ by
    simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    change paOrb0Mask.testBit (rep11A.1 i).1 = true
    rw [rep11A_def, paElem_eq_wordToM22, coe_wordToM22L]; exact paOrb0_spec.2 i hi
  have h_heavy : ∀ (a b : M22) (ua vb : Fin 22 → ZMod 2), Commute a b → IsEvenVec ua →
      IsEvenVec vb → (ua + permActVec b ua) + (vb + permActVec a vb) = allOnesVec →
      isHeavy a → False := fun a b ua vb hab hua hvb heqab ha ↦ by
    rcases ha with ha | ha | ha | ha | ha | ha | ha
    · exact conj_red rep3A a b ha hab ua vb hua hvb heqab
        (fun _ _ _ hc' hu' hv' he' ↦ comm_pair_absurd_rep3A hc' hu' hv' he')
    · exact conj_red rep5A a b ha hab ua vb hua hvb heqab (fun _ _ _ hc' hu' hv' he' ↦
        absurd_of_preserves_zpowers (S := {8}) (by decide) (fun i hi ↦ by
            rw [Finset.mem_singleton] at hi ⊢; subst hi; change rep5A.1 8 = 8
            rw [rep5A_def, coe_wordToM22L]; exact rep5A_preserves_8)
          (Subgroup.mem_zpowers rep5A)
          (mem_zp orderOf_rep5A centralizer_rep5A_card_le hc') hu' hv' he')
    · exact conj_red rep6A a b ha hab ua vb hua hvb heqab (fun _ _ _ hc' hu' hv' he' ↦
        absurd_of_preserves_zpowers (S := {2, 7, 14}) (by decide) (fun i hi ↦ by
            change rep6A.1 i ∈ ({2, 7, 14} : Finset (Fin 22))
            rw [rep6A_def, coe_wordToM22L]; exact rep6A_preserves_set i hi)
          (Subgroup.mem_zpowers rep6A)
          (mem_zp orderOf_rep6A centralizer_rep6A_card_le hc') hu' hv' he')
    · exact conj_red rep8A a b ha hab ua vb hua hvb heqab (fun _ _ _ hc' hu' hv' he' ↦ by
        rw [rep8A_def] at hc' he'
        exact absurd_of_mem_zpowers_g8 (Subgroup.mem_zpowers g8Elem)
          (mem_zp orderOf_g8Elem (by rw [← rep8A_def]; exact centralizer_rep8A_card_le) hc')
          hu' hv' he')
    · exact conj_red rep8B a b ha hab ua vb hua hvb heqab (fun _ _ _ hc' hu' hv' he' ↦ by
        rw [rep8B_def] at hc' he'
        exact absurd_of_mem_zpowers_g8 (inv_mem (Subgroup.mem_zpowers g8Elem))
          (mem_zp orderOf_g8Elem (by rw [← rep8A_def]; exact centralizer_rep8A_card_le)
            (Commute.inv_left_iff.mp hc')) hu' hv' he')
    · exact conj_red rep11A a b ha hab ua vb hua hvb heqab (fun _ _ _ hc' hu' hv' he' ↦
        absurd_of_preserves_zpowers (odd_card_maskToFinset_of_foldl paOrb0_spec.1) pa_pres
          (Subgroup.mem_zpowers rep11A)
          (mem_zp orderOf_rep11A centralizer_rep11A_card_le hc') hu' hv' he')
    · exact conj_red rep11B a b ha hab ua vb hua hvb heqab (fun _ _ _ hc' hu' hv' he' ↦ by
        rw [rep11B_def, ← rep11A_def] at hc' he'
        exact absurd_of_preserves_zpowers (odd_card_maskToFinset_of_foldl paOrb0_spec.1) pa_pres
          (inv_mem (Subgroup.mem_zpowers rep11A))
          (mem_zp orderOf_rep11A centralizer_rep11A_card_le (Commute.inv_left_iff.mp hc'))
          hu' hv' he')
  have not_heavy_pow4 : ∀ z : M22, ¬ isHeavy z → z ^ 4 = 1 := fun z hnh ↦ by
    rcases exists_isConj_rep z with rfl | hz2 | hz3 | hz4 | hz5 | hz6 | hz8a | hz8b | hz11a | hz11b
    · simp
    · rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, show z ^ 2 = 1 from by
        rw [← (isConj_orderOf_eq hz2).trans orderOf_rep2A]; exact pow_orderOf_eq_one z, one_pow]
    · exact absurd (Or.inl hz3) hnh
    · rw [← (isConj_orderOf_eq hz4).trans orderOf_rep4A]; exact pow_orderOf_eq_one z
    all_goals exact absurd (by simp only [isHeavy]; tauto) hnh
  by_cases hx : isHeavy x
  · exact h_heavy x y u v hcomm hu hv heq hx
  · by_cases hy : isHeavy y
    · exact h_heavy y x v u hcomm.symm hv hu (by rw [add_comm]; exact heq) hy
    · exact comm_pair_absurd_s2 hcomm (not_heavy_pow4 x hx) (not_heavy_pow4 y hy) hu hv heq

/-- The central involution `tNoncomm = (allOnesVec, 1)` is not a commutator in `GMacHale`. -/
theorem tNoncomm_not_mem_commutatorSet : tNoncomm ∉ commutatorSet GMacHale := by
  rintro ⟨a, b, hab⟩
  obtain ⟨u, hu, x, rfl⟩ := exists_mkGMacHale a
  obtain ⟨v, hv, y, rfl⟩ := exists_mkGMacHale b
  rw [commutatorElement_mkGMacHale, tNoncomm_def, mkGMacHale_eq_iff] at hab
  rcases hab with ⟨hvec, hcomm1⟩
  have hcomm : Commute x y := by
    rw [Commute, SemiconjBy]; calc x * y = ⁅x, y⁆ * y * x := by rw [commutatorElement_def]; group
      _ = y * x := by rw [hcomm1, one_mul]
  have hvec' : (u + permActVec y u) + (v + permActVec x v) = allOnesVec := by
    rw [← hvec]; ext i
    simp only [commVec_apply, Pi.add_apply, permActVec_apply, hcomm1, one_mul, inv_one, one_smul]
    ring
  exact comm_pair_absurd x y hcomm u v hu hv hvec'

/-! ### 3. Every non-central base element `(w, 1)` is a commutator -/

private def paUsMasks : List ℕ :=
  [1721666, 1734014, 1729910, 1729862, 8292, 4248, 1057124, 2092391, 16386, 32769, 4112,
   8224, 1729892, 1729895, 296961, 541698, 1764711, 1712484, 673026, 363009]
private def c11Conjs : List String :=
  ["", "a", "A", "b", "aa", "bb", "Ba", "aBa", "Abb", "baa", "Baa"]
private def c11Orbs : List ℕ :=
  [2464409, 1660309, 1682085, 1480105, 1746521, 1464917, 2779545, 2516645, 1403241, 2791781,
   2467157]
private def blkSols : List ℕ :=
  [2963, 1333, 2016, 860, 1241, 246, 1607, 1422, 363, 1594, 685]
private def g8UsMasks : List ℕ :=
  [1088, 786480, 196620, 197388, 209676, 12, 786432, 258828]
private def g8J : Fin 7 → Fin 11 := ![2, 4, 6, 7, 8, 9, 10]

private theorem paUs_even : ∀ j : Fin 20, (List.finRange 22).foldl
    (fun b (i : Fin 22) ↦ b != (paUsMasks.getD j.1 0).testBit i.1) false = false := by
  decide +kernel
private theorem paUs_comm_spec : ∀ j : Fin 20, ∀ i : Fin 22,
    ((paUsMasks.getD j.1 0).testBit i.1 != (paUsMasks.getD j.1 0).testBit
      (((localWord "aab")⁻¹) i).1) = ((i.1 == j.1 + 2) !=
        (i.1 == if paOrb0Mask.testBit (j.1 + 2) then 0 else 1)) := by decide +kernel
private theorem paOrb0_bit0 : maskToVec paOrb0Mask 0 = 1 := by rw [maskToVec_apply]; decide +kernel
private theorem paOrb0_bit1 : maskToVec paOrb0Mask 1 = 0 := by rw [maskToVec_apply]; decide +kernel
private theorem c11_orb_eq_or_compl (k : Fin 11) :
    (∀ i : Fin 22, (c11Orbs.getD k.1 0).testBit i.1 =
      paOrb0Mask.testBit (((localWord (c11Conjs.getD k.1 ""))⁻¹) i).1) ∨
    (∀ i : Fin 22, (c11Orbs.getD k.1 0).testBit i.1 =
      !(paOrb0Mask.testBit (((localWord (c11Conjs.getD k.1 ""))⁻¹) i).1)) := by
  revert k; decide +kernel
private theorem blkSols_even_wt (j : Fin 10) : (List.finRange 11).foldl
    (fun b (k : Fin 11) ↦ b != (blkSols.getD (j.1 + 1) 0).testBit k.1) false = false := by
  revert j; decide +kernel
private theorem blkSols_xor_spec (j : Fin 10) (i : Fin 22) :
    (List.finRange 11).foldl (fun acc (k : Fin 11) ↦ acc != ((blkSols.getD (j.1 + 1) 0).testBit k.1
      && (c11Orbs.getD k.1 0).testBit i.1)) false =
      ((i.1 == 2 * (j.1 + 1)) || (i.1 == 2 * (j.1 + 1) + 1)) := by revert j i; decide +kernel
private theorem c11Orbs0_block_xor (b : Fin 11) : ((c11Orbs.getD 0 0).testBit (2 * b.1) !=
    (c11Orbs.getD 0 0).testBit (2 * b.1 + 1)) = true := by revert b; decide +kernel
private theorem g8Us_even (r : Fin 8) : (List.finRange 22).foldl
    (fun b (i : Fin 22) ↦ b != (g8UsMasks.getD r.1 0).testBit i.1) false = false := by
  revert r; decide +kernel
private theorem g8Us0_comm_spec (i : Fin 22) : ((g8UsMasks.getD 0 0).testBit i.1 !=
    (g8UsMasks.getD 0 0).testBit (((localWord "aaB")⁻¹) i).1) = (i.1 / 2 == 3) := by
  revert i; decide +kernel
private theorem g8Us_succ_comm_spec (r : Fin 7) (i : Fin 22) :
    ((g8UsMasks.getD (r.1 + 1) 0).testBit i.1 != (g8UsMasks.getD (r.1 + 1) 0).testBit
      (((localWord "aaB")⁻¹) i).1) = ((i.1 / 2 == 1) != (i.1 / 2 == (g8J r).1)) := by
  revert r i; decide +kernel

private lemma sum_fin22_split2 (f : Fin 22 → ZMod 2) :
    ∑ i : Fin 22, f i = f 0 + f 1 + ∑ j : Fin 20, f ⟨j.1 + 2, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]; congr 2

private lemma paUs_term_eval (j : Fin 20) (i : Fin 22) :
    maskToVec (paUsMasks.getD j.1 0) i +
        permActVec paElem (maskToVec (paUsMasks.getD j.1 0)) i =
      (((i.1 == j.1 + 2) !=
        (i.1 == if paOrb0Mask.testBit (j.1 + 2) then 0 else 1)).toNat : ZMod 2) := by
  rw [permActVec_apply, maskToVec_apply, maskToVec_apply, ← bool_xor_zmod2]
  have hperm : (paElem⁻¹ • i).1 = (((localWord "aab")⁻¹) i).1 := by
    change (paElem⁻¹.1 i).1 = _; rw [paElem_eq_wordToM22, Subgroup.coe_inv, coe_wordToM22L]
  rw [hperm, paUs_comm_spec j i]

private lemma paUs_bit0 (b : Bool) (n : ℕ) :
    (((0 == n + 2) != (0 == if b then 0 else 1)).toNat : ZMod 2) = (b.toNat : ZMod 2) := by
  rw [beq_false_of_ne (by omega : 0 ≠ n + 2)]; cases b <;> decide
private lemma paUs_bit1 (b : Bool) (n : ℕ) :
    (((1 == n + 2) != (1 == if b then 0 else 1)).toNat : ZMod 2) = 1 + (b.toNat : ZMod 2) := by
  rw [beq_false_of_ne (by omega : 1 ≠ n + 2)]; cases b <;> decide

private lemma mem_commutatorSet_of_paOrb0_dot_zero {v : Fin 22 → ZMod 2}
    (hv : IsEvenVec v) (hdot : ∑ i : Fin 22, maskToVec paOrb0Mask i * v i = 0) :
    mkGMacHale v hv 1 ∈ commutatorSet GMacHale := by
  let u : Fin 22 → ZMod 2 :=
    ∑ j : Fin 20, v ⟨j.1 + 2, by omega⟩ • maskToVec (paUsMasks.getD j.1 0)
  have hu : IsEvenVec u := isEvenVec_sum Finset.univ _ fun j _ ↦
    isEvenVec_smul _ (isEvenVec_maskToVec_of_foldl (paUs_even j))
  have hsum20 : ∑ j : Fin 20, v ⟨j.1 + 2, by omega⟩ *
      ((paOrb0Mask.testBit (j.1 + 2)).toNat : ZMod 2) = v 0 := by
    rw [sum_fin22_split2, paOrb0_bit0, paOrb0_bit1, one_mul, zero_mul, add_zero] at hdot
    simpa only [maskToVec_apply, mul_comm] using (zmod2_eq_of_add_eq_zero hdot).symm
  have hvsum20 : ∑ j : Fin 20, v ⟨j.1 + 2, by omega⟩ = v 0 + v 1 := by
    have hv' : ∑ i : Fin 22, v i = 0 := (isEvenVec_iff v).mp hv
    rw [sum_fin22_split2] at hv'; exact (zmod2_eq_of_add_eq_zero hv').symm
  have heq : u + permActVec paElem u = v := by
    ext i; simp only [u, Pi.add_apply, permActVec_sum, permActVec_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun j _ ↦ by rw [← mul_add, paUs_term_eval j i]]
    rcases Nat.lt_or_ge i.1 2 with hi | hi
    · interval_cases hi_val : i.1
      · have hi0 : i = 0 := Fin.ext hi_val; subst hi0
        rw [Finset.sum_congr rfl fun j _ ↦ by rw [paUs_bit0], hsum20]
      · have hi1 : i = 1 := Fin.ext hi_val; subst hi1
        rw [Finset.sum_congr rfl fun j _ ↦ by rw [paUs_bit1, mul_add, mul_one],
          Finset.sum_add_distrib, hvsum20, hsum20, add_comm (v 0) (v 1), add_assoc,
          zmod2_add_self, add_zero]
    · let j₀ : Fin 20 := ⟨i.1 - 2, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · rw [beq_iff_eq.mpr (by simp [j₀]; omega), beq_false_of_ne (by split_ifs <;> omega :
          i.1 ≠ if paOrb0Mask.testBit (j₀.1 + 2) then 0 else 1)]
        simp only [Bool.bne_false, Bool.toNat_true, Nat.cast_one, mul_one, j₀]
        exact congrArg v (Fin.ext (by dsimp; omega))
      · intro j _ hj
        rw [beq_false_of_ne fun h ↦ hj (Fin.ext (by simp [j₀, h])), beq_false_of_ne
          (by split_ifs <;> omega : i.1 ≠ if paOrb0Mask.testBit (j.1 + 2) then 0 else 1)]
        simp
      · exact fun h ↦ (h (Finset.mem_univ j₀)).elim
  have hcomm := commutatorElement_mkGMacHale_one_left u hu paElem
  rw [show mkGMacHale (u + permActVec paElem u) (isEvenVec_add_permActVec paElem u) 1 =
      mkGMacHale v hv 1 from mkGMacHale_eq_iff.mpr ⟨heq, rfl⟩] at hcomm
  exact ⟨mkGMacHale u hu 1, mkGMacHale 0 isEvenVec_zero paElem, hcomm⟩

private lemma sum_fin22_blocks (f : Fin 22 → ZMod 2) :
    ∑ i : Fin 22, f i = ∑ b : Fin 11, (f ⟨2 * b.1, by omega⟩ + f ⟨2 * b.1 + 1, by omega⟩) := by
  let e : Fin 11 × Bool ≃ Fin 22 :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.toNat, by cases p.2 <;> simp <;> omega⟩
      invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, i.1 % 2 == 1)
      left_inv := fun ⟨⟨k, hk⟩, b⟩ ↦ by cases b <;> ext <;> simp; omega
      right_inv := fun ⟨i, hi⟩ ↦ by
        ext; dsimp only; rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h] <;> omega }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [Fintype.sum_bool, add_comm]; rfl

private lemma blockConst_and_oddWeight_of_not_mem {w : Fin 22 → ZMod 2} (hw : IsEvenVec w)
    (hnot : mkGMacHale w hw 1 ∉ commutatorSet GMacHale) :
    (∀ b : Fin 11, w ⟨2 * b.1, by omega⟩ = w ⟨2 * b.1 + 1, by omega⟩) ∧
      (∑ b : Fin 11, w ⟨2 * b.1, by omega⟩ = 1) := by
  have horb_dot : ∀ k : Fin 11,
      ∑ i : Fin 22, maskToVec (c11Orbs.getD k.1 0) i * w i = 1 := fun k ↦ by
    let c := wordToM22 (c11Conjs.getD k.1 "")
    have hw' : IsEvenVec (permActVec c⁻¹ w) := isEvenVec_permActVec c⁻¹ hw
    have hnot' : mkGMacHale (permActVec c⁻¹ w) hw' 1 ∉ commutatorSet GMacHale := fun hm ↦
      hnot (mem_commutatorSet_mkGMacHale_of_conj c⁻¹ (by simpa using hm))
    have hdot1 : ∑ i : Fin 22, maskToVec paOrb0Mask i * permActVec c⁻¹ w i = 1 :=
      zmod2_eq_one_of_ne_zero fun h0 ↦ hnot' (mem_commutatorSet_of_paOrb0_dot_zero hw' h0)
    rw [Fintype.sum_bijective (fun i : Fin 22 ↦ c • i) (MulAction.bijective c) _
      (fun i ↦ maskToVec paOrb0Mask (c⁻¹ • i) * w i) (fun i ↦ by simp [permActVec_apply])] at hdot1
    have hperm : ∀ i : Fin 22, (c⁻¹ • i).1 = (((localWord (c11Conjs.getD k.1 ""))⁻¹) i).1 :=
      fun i ↦ by change (c⁻¹.1 i).1 = _; rw [Subgroup.coe_inv, coe_wordToM22L]
    rcases c11_orb_eq_or_compl k with h | h
    · rw [← hdot1]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [maskToVec_apply, maskToVec_apply, hperm i, h i]
    · have hplus : ∑ i : Fin 22, maskToVec (c11Orbs.getD k.1 0) i * w i =
          ∑ i : Fin 22, (maskToVec paOrb0Mask (c⁻¹ • i) + 1) * w i := Finset.sum_congr rfl
        fun i _ ↦ by rw [maskToVec_apply, maskToVec_apply, hperm i, h i, bool_not_zmod2]
      simp only [add_mul, one_mul, Finset.sum_add_distrib] at hplus
      rw [hplus, hdot1, (isEvenVec_iff w).mp hw, add_zero]
  have hblk_succ : ∀ j : Fin 10,
      w ⟨2 * (j.1 + 1), by omega⟩ = w ⟨2 * (j.1 + 1) + 1, by omega⟩ := fun j ↦ by
    let sol := blkSols.getD (j.1 + 1) 0
    have hleft : ∑ k : Fin 11, ((sol.testBit k.1).toNat : ZMod 2) *
        (∑ i : Fin 22, maskToVec (c11Orbs.getD k.1 0) i * w i) = 0 := by
      simp only [horb_dot, mul_one]; rw [← foldl_xor_finRange_eq_sum]
      change (((List.finRange 11).foldl (fun b (k : Fin 11) ↦
        b != (blkSols.getD (j.1 + 1) 0).testBit k.1) false).toNat : ZMod 2) = 0
      rw [blkSols_even_wt j]; decide
    have hright : ∑ k : Fin 11, ((sol.testBit k.1).toNat : ZMod 2) *
        (∑ i : Fin 22, maskToVec (c11Orbs.getD k.1 0) i * w i) =
        w ⟨2 * (j.1 + 1), by omega⟩ + w ⟨2 * (j.1 + 1) + 1, by omega⟩ := by
      calc _ = ∑ i : Fin 22, (∑ k : Fin 11,
              ((sol.testBit k.1).toNat : ZMod 2) * maskToVec (c11Orbs.getD k.1 0) i) * w i := by
            simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ i : Fin 22,
              (if i.1 = 2 * (j.1 + 1) ∨ i.1 = 2 * (j.1 + 1) + 1 then w i else 0) :=
            Finset.sum_congr rfl fun i _ ↦ by
              have hxor : ∑ k : Fin 11,
                  ((sol.testBit k.1).toNat : ZMod 2) * maskToVec (c11Orbs.getD k.1 0) i =
                  (((i.1 == 2 * (j.1 + 1)) || (i.1 == 2 * (j.1 + 1) + 1)).toNat : ZMod 2) := by
                rw [← blkSols_xor_spec j i, foldl_xor_finRange_eq_sum]
                exact Finset.sum_congr rfl fun k _ ↦ by
                  rw [maskToVec_apply]
                  cases sol.testBit k.1 <;> cases (c11Orbs.getD k.1 0).testBit i.1 <;> simp
              rw [hxor]; split_ifs with h
              · rcases h with h | h <;> simp [h]
              · simp [beq_false_of_ne (fun e ↦ h (Or.inl e)),
                  beq_false_of_ne (fun e ↦ h (Or.inr e))]
        _ = w ⟨2 * (j.1 + 1), by omega⟩ + w ⟨2 * (j.1 + 1) + 1, by omega⟩ := by
            rw [sum_fin22_blocks, Finset.sum_eq_single ⟨j.1 + 1, by omega⟩]
            · simp
            · intro b _ hb; have hbn : b.1 ≠ j.1 + 1 := fun h ↦ hb (Fin.ext h)
              simp [show 2 * b.1 ≠ 2 * (j.1 + 1) by omega,
                show 2 * b.1 ≠ 2 * (j.1 + 1) + 1 by omega,
                show 2 * b.1 + 1 ≠ 2 * (j.1 + 1) by omega]
            · exact fun h ↦ (h (Finset.mem_univ _)).elim
    exact zmod2_eq_of_add_eq_zero (hright.symm.trans hleft)
  have hblk : ∀ b : Fin 11, w ⟨2 * b.1, by omega⟩ = w ⟨2 * b.1 + 1, by omega⟩ := fun b ↦ by
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
    · have hsum : ∑ i : Fin 22, w i = 0 := (isEvenVec_iff w).mp hw
      rw [sum_fin22_blocks, Fin.sum_univ_succ] at hsum
      have hrest : ∑ j : Fin 10, (w ⟨2 * (j.1 + 1), by omega⟩ +
          w ⟨2 * (j.1 + 1) + 1, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hblk_succ j, zmod2_add_self]
      simpa [hrest] using zmod2_eq_of_add_eq_zero (by simpa [hrest] using hsum)
    · exact hblk_succ j
  refine ⟨hblk, ?_⟩
  have h0 := horb_dot 0; rw [sum_fin22_blocks] at h0; rw [← h0]
  have hx1 : ∀ a b : Bool, (a != b) = true → (a.toNat : ZMod 2) + (b.toNat : ZMod 2) = 1 := by
    decide
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [← hblk b, ← add_mul, maskToVec_apply, maskToVec_apply]
    simp only [Fin.val_zero]; rw [hx1 _ _ (c11Orbs0_block_xor b), one_mul]

private lemma fin11_sum_split (f : Fin 11 → ZMod 2) :
    ∑ b : Fin 11, f b = f 0 + f 1 + f 3 + f 5 + ∑ r : Fin 7, f (g8J r) := by
  have huniv : Finset.univ = ({0, 1, 3, 5} : Finset (Fin 11)) ∪ Finset.univ.image g8J := by
    decide +kernel
  have hdisj : Disjoint ({0, 1, 3, 5} : Finset (Fin 11)) (Finset.univ.image g8J) := by
    decide +kernel
  rw [huniv, Finset.sum_union hdisj, Finset.sum_image fun a _ b _ h ↦ (by decide :
    Function.Injective g8J) h]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert, Finset.sum_singleton,
    not_or, Fin.reduceEq, not_false_eq_true, and_self]; ring

private lemma g8_basis_eval (f : Fin 11 → ZMod 2) (hf0 : f 0 = 0) (hf3 : f 3 = 1) (hf5 : f 5 = 0)
    (hfJ : ∑ r : Fin 7, f (g8J r) = f 1) (b : Fin 11) :
    (if b = 3 then 1 else 0) + ∑ r : Fin 7,
      f (g8J r) * ((if b = 1 then 1 else 0) + (if b = g8J r then 1 else 0)) = f b := by
  have hfJ' : f 2 + (f 4 + (f 6 + (f 7 + (f 8 + (f 9 + f 10))))) = f 1 := by
    simpa [g8J, Fin.sum_univ_succ] using hfJ
  fin_cases b <;> simp [g8J, Fin.sum_univ_succ, hf0, hf3, hf5, hfJ']

/-- Every even-weight base element `(w, 1)` other than `tNoncomm` is a commutator in `GMacHale`. -/
theorem mkGMacHale_one_mem_commutatorSet_of_ne (w : Fin 22 → ZMod 2) (hw : IsEvenVec w)
    (hne : w ≠ allOnesVec) : mkGMacHale w hw 1 ∈ commutatorSet GMacHale := by
  by_contra hnot
  obtain ⟨hblk, hodd_wt⟩ := blockConst_and_oddWeight_of_not_mem hw hnot
  let wb : Fin 11 → ZMod 2 := fun b ↦ w ⟨2 * b.1, by omega⟩
  have hw_div : ∀ i : Fin 22, w i = wb ⟨i.1 / 2, by omega⟩ := fun i ↦ by
    rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
    · exact congrArg w (Fin.ext (by dsimp; omega))
    · exact (congrArg w (Fin.ext (by dsimp; omega))).trans (hblk ⟨i.1 / 2, by omega⟩).symm
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Fin 11, wb z₀ = 0 := by
    by_contra hall; push Not at hall; apply hne; ext i
    rw [hw_div i, zmod2_eq_one_of_ne_zero (hall _), allOnesVec_apply]
  obtain ⟨z₅, hz50, hz₅⟩ : ∃ z₅ : Fin 11, z₅ ≠ z₀ ∧ wb z₅ = 0 := by
    by_contra hall; push Not at hall
    have hs : ∑ b : Fin 11, wb b = 0 := by
      rw [← Finset.add_sum_erase Finset.univ wb (Finset.mem_univ z₀), hz₀, zero_add,
        Finset.sum_congr rfl fun b hb ↦ zmod2_eq_one_of_ne_zero (hall b
          (Finset.mem_erase.mp hb).1),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      decide
    rw [hs] at hodd_wt; revert hodd_wt; decide
  obtain ⟨o₃, ho₃⟩ : ∃ o₃ : Fin 11, wb o₃ = 1 := by
    by_contra hall; push Not at hall
    have h0 := Finset.sum_eq_zero fun b (_ : b ∈ Finset.univ) ↦
      (zmod2_cases (wb b)).resolve_right (hall b)
    rw [h0] at hodd_wt; revert hodd_wt; decide
  have ho3_ne0 : o₃ ≠ z₀ := fun h ↦ by rw [h, hz₀] at ho₃; revert ho₃; decide
  have ho3_ne5 : o₃ ≠ z₅ := fun h ↦ by rw [h, hz₅] at ho₃; revert ho₃; decide
  obtain ⟨p₈, hp₈⟩ : (Finset.univ \ ({z₀, o₃, z₅} : Finset (Fin 11))).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    rw [Fintype.card_fin]
    have h3 : ({z₀, o₃, z₅} : Finset (Fin 11)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  have hp8_ne : p₈ ≠ z₀ ∧ p₈ ≠ o₃ ∧ p₈ ≠ z₅ := by
    have h := (Finset.mem_sdiff.mp hp₈).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact ⟨h.1, h.2.1, h.2.2⟩
  let c := lookupM11 z₀ o₃ z₅ p₈ * (lookupM11 0 3 5 1)⁻¹
  obtain ⟨hc0_0, hc0_3, hc0_1, _⟩ := proj11_lookupM11 (y₀ := 0) (y₁ := 3) (y₂ := 5) (y₃ := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hg_0, hg_3, hg_1, _⟩ := proj11_lookupM11
    ho3_ne0.symm hz50.symm hp8_ne.1.symm ho3_ne5 hp8_ne.2.1.symm hp8_ne.2.2.symm
  have hc_pt : ∀ {k a b}, proj11Hom (lookupM11 0 3 5 1) k = a →
      proj11Hom (lookupM11 z₀ o₃ z₅ p₈) k = b → proj11Hom c a = b := fun h0 hg ↦ by
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq.mpr h0.symm, hg]
  let w' := permActVec c⁻¹ w
  have hw' : IsEvenVec w' := isEvenVec_permActVec c⁻¹ hw
  let w'b : Fin 11 → ZMod 2 := fun b ↦ wb (proj11Hom c b)
  have hw'_eq : ∀ i : Fin 22, w' i = w'b ⟨i.1 / 2, by omega⟩ := fun i ↦ by
    change permActVec c⁻¹ w i = wb (proj11Hom c ⟨i.1 / 2, by omega⟩)
    rw [permActVec_apply, inv_inv, hw_div (c • i), proj11Hom_apply]
    exact congrArg wb (Fin.ext (mem_M22_block_div_two_iff c
      (x := i) (y := ⟨2 * (i.1 / 2), by omega⟩) (by simp)))
  have hw'b0 : w'b 0 = 0 := by change wb (proj11Hom c 0) = 0; rw [hc_pt hc0_0 hg_0, hz₀]
  have hw'b3 : w'b 3 = 1 := by change wb (proj11Hom c 3) = 1; rw [hc_pt hc0_3 hg_3, ho₃]
  have hw'b5 : w'b 5 = 0 := by change wb (proj11Hom c 5) = 0; rw [hc_pt hc0_1 hg_1, hz₅]
  have hsumJ : ∑ r : Fin 7, w'b (g8J r) = w'b 1 := by
    have hs : ∑ b : Fin 11, w'b b = 1 := (Equiv.sum_comp (proj11Hom c) wb).trans hodd_wt
    rw [fin11_sum_split, hw'b0, hw'b3, hw'b5] at hs
    refine (zmod2_eq_of_add_eq_zero ?_).symm
    have h1 : (w'b 1 + ∑ r : Fin 7, w'b (g8J r)) + 1 = 1 := by
      calc _ = 0 + w'b 1 + 1 + 0 + ∑ r : Fin 7, w'b (g8J r) := by ring
        _ = 1 := hs
    rw [← add_zero (w'b 1 + _), ← zmod2_add_self 1, ← add_assoc, h1]
  let u : Fin 22 → ZMod 2 := maskToVec (g8UsMasks.getD 0 0) +
    ∑ r : Fin 7, w'b (g8J r) • maskToVec (g8UsMasks.getD (r.1 + 1) 0)
  have hu : IsEvenVec u := isEvenVec_add (isEvenVec_maskToVec_of_foldl (g8Us_even 0))
    (isEvenVec_sum Finset.univ _ fun r _ ↦
      isEvenVec_smul _ (isEvenVec_maskToVec_of_foldl (g8Us_even ⟨r.1 + 1, by omega⟩)))
  have heq : u + permActVec g8Elem u = w' := by
    ext i; simp only [u, Pi.add_apply, permActVec_add, permActVec_sum, permActVec_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hperm : (g8Elem⁻¹ • i).1 = (((localWord "aaB")⁻¹) i).1 := by
      change (g8Elem⁻¹.1 i).1 = _; rw [g8Elem_def, Subgroup.coe_inv, coe_wordToM22L]
    have h0 : maskToVec (g8UsMasks.getD 0 0) i +
        permActVec g8Elem (maskToVec (g8UsMasks.getD 0 0)) i =
        if (⟨i.1 / 2, by omega⟩ : Fin 11) = 3 then 1 else 0 := by
      rw [permActVec_apply, maskToVec_apply, maskToVec_apply, ← bool_xor_zmod2, hperm,
        g8Us0_comm_spec i]
      exact bool_beq_fin_zmod2 (i.1 / 2) (by omega) 3
    have hsucc : ∀ r : Fin 7, w'b (g8J r) * maskToVec (g8UsMasks.getD (r.1 + 1) 0) i +
        w'b (g8J r) * permActVec g8Elem (maskToVec (g8UsMasks.getD (r.1 + 1) 0)) i =
        w'b (g8J r) * ((if (⟨i.1 / 2, by omega⟩ : Fin 11) = 1 then 1 else 0) +
          (if (⟨i.1 / 2, by omega⟩ : Fin 11) = g8J r then 1 else 0)) := fun r ↦ by
      rw [← mul_add, permActVec_apply, maskToVec_apply, maskToVec_apply, ← bool_xor_zmod2, hperm,
        g8Us_succ_comm_spec r i, bool_xor_zmod2,
        show ((i.1 / 2 == 1).toNat : ZMod 2) =
          if (⟨i.1 / 2, by omega⟩ : Fin 11) = 1 then 1 else 0 from bool_beq_fin_zmod2 _ _ 1,
        bool_beq_fin_zmod2 _ (by omega) (g8J r)]
    rw [add_add_add_comm, ← Finset.sum_add_distrib, h0, Finset.sum_congr rfl fun r _ ↦ hsucc r,
      hw'_eq i]
    exact g8_basis_eval w'b hw'b0 hw'b3 hw'b5 hsumJ ⟨i.1 / 2, by omega⟩
  have hcomm := commutatorElement_mkGMacHale_one_left u hu g8Elem
  rw [show mkGMacHale (u + permActVec g8Elem u) (isEvenVec_add_permActVec g8Elem u) 1 =
      mkGMacHale w' hw' 1 from mkGMacHale_eq_iff.mpr ⟨heq, rfl⟩] at hcomm
  exact hnot (mem_commutatorSet_mkGMacHale_of_conj c⁻¹ ⟨mkGMacHale u hu 1,
    mkGMacHale 0 isEvenVec_zero g8Elem, by simpa using hcomm⟩)

end Papers.arxiv_2509_17587
