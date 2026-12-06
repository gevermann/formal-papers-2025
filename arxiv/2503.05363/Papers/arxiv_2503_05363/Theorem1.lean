/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Haslegrave, "Lonely passengers: a
   short proof", arXiv:2503.05363 (v2), https://arxiv.org/abs/2503.05363, DOI:
   https://doi.org/10.1214/25-ECP722. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Papers.arxiv_2503_05363.Definitions

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Papers.arxiv_2503_05363.Coupling

/-!
# Theorem 1: Strictly Increasing Probability of a Lonely Passenger

Formalizes Theorem 1 (`\label{first}`) of John Haslegrave's *Lonely passengers: a short proof*
(`arXiv:2503.05363v2`, Section 2):
for every `n ≥ 2` and `k ≥ 1`, `p_{n,k+1,1} > p_{n,k,1}`.
-/

namespace Papers.arxiv_2503_05363

private def firstIdx {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩

/-- Event `B_m` from Section 2: `X_{k+1} = 1`, `X_{Y_1} = m - 1`, and `X_i ≠ 1` for all
`i ≠ Y_1, k + 1`. -/
private def eventB {n k : ℕ} (hn : 2 ≤ n) (m : ℕ) : Finset (Config n k) :=
  Finset.univ.filter fun σ =>
    busCount σ.1 (Fin.last k) = 1 ∧
    busCount σ.1 (σ.2 (firstIdx hn)).castSucc = m - 1 ∧
    ∀ i : Fin k, i ≠ σ.2 (firstIdx hn) → busCount σ.1 i.castSucc ≠ 1

/-- Event `B'_m` from Section 2: `X_{k+1} = m`, `X_i ≠ 1` for all `i ≤ k`, and `X_{Y_j} = 0` for
some `j < m`. -/
private def eventB' (n k m : ℕ) : Finset (Config n k) :=
  Finset.univ.filter fun σ =>
    busCount σ.1 (Fin.last k) = m ∧
    (∀ i : Fin k, busCount σ.1 i.castSucc ≠ 1) ∧
    ∃ j : Fin n, j.val < m ∧ busCount σ.1 (σ.2 j).castSucc = 0

/-- Event `C_{m,j}` from Section 2: `B'_m` intersected with `X_{Y_j} = 0`. -/
private def eventC (n k m : ℕ) (j : Fin n) : Finset (Config n k) :=
  (eventB' n k m).filter fun σ => busCount σ.1 (σ.2 j).castSucc = 0

private lemma eventB_subset_sdiff {n k m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    eventB (k := k) hn m ⊆ eventA n k 1 \ eventA' n k 1 := by
  intro σ hσ
  simp only [eventB, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  obtain ⟨hlast, hy1, hother⟩ := hσ
  rw [Finset.mem_sdiff]
  constructor
  · simp only [eventA, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [lonelyCount_succ, hlast]
    simp
  · simp only [eventA', Finset.mem_filter, Finset.mem_univ, true_and, not_le, Nat.lt_one_iff]
    unfold lonelyCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [busCount_reassign, hlast]
    by_cases hi : i = σ.2 (firstIdx hn)
    · subst hi
      have hcnt :
          (Finset.univ.filter
            (fun j : Fin n => j.val < 1 ∧ σ.2 j = σ.2 (firstIdx hn))).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨firstIdx hn, ?_⟩
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hj, _⟩; exact Fin.ext (by simp [firstIdx]; omega)
        · rintro rfl; simp [firstIdx]
      rw [hy1, hcnt]
      omega
    · have hcnt :
          (Finset.univ.filter (fun j : Fin n => j.val < 1 ∧ σ.2 j = i)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        rintro ⟨hj, hjeq⟩
        have hjeq0 : j = firstIdx hn := Fin.ext (by simp [firstIdx]; omega)
        exact hi (hjeq0 ▸ hjeq).symm
      rw [hcnt, add_zero]
      exact hother i hi

private lemma eventB_pairwiseDisjoint {n k : ℕ} (hn : 2 ≤ n) :
    (Finset.Icc 2 n : Set ℕ).PairwiseDisjoint (eventB (k := k) hn) := by
  intro m₁ hm₁ m₂ hm₂ hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro σ h₁ h₂
  simp only [eventB, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
  have := h₁.2.1.symm.trans h₂.2.1
  omega

private lemma sdiff_subset_biUnion_eventB' {n k : ℕ} :
    eventA' n k 1 \ eventA n k 1 ⊆ (Finset.Icc 2 n).biUnion (eventB' n k) := by
  intro σ hσ
  rw [Finset.mem_sdiff] at hσ
  simp only [eventA', eventA, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
    Nat.lt_one_iff] at hσ
  obtain ⟨hpos, hzero⟩ := hσ
  have hall_ne : ∀ b : Fin (k + 1), busCount σ.1 b ≠ 1 := by
    intro b
    unfold lonelyCount at hzero
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
    exact hzero (Finset.mem_univ b)
  unfold lonelyCount at hpos
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  rw [busCount_reassign] at hs
  have hs0 : busCount σ.1 s.castSucc = 0 := by
    have hne1 := hall_ne s.castSucc
    omega
  have hcnt1 :
      (Finset.univ.filter
        (fun j : Fin n => j.val < busCount σ.1 (Fin.last k) ∧ σ.2 j = s)).card = 1 := by
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hcnt1]; decide)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hm_ge1 : 1 ≤ busCount σ.1 (Fin.last k) := by omega
  have hm_ne1 : busCount σ.1 (Fin.last k) ≠ 1 := hall_ne (Fin.last k)
  have hm_le : busCount σ.1 (Fin.last k) ≤ n := by
    simpa [busCount] using
      Finset.card_le_univ (Finset.univ.filter (fun p : Fin n => σ.1 p = Fin.last k))
  rw [Finset.mem_biUnion]
  refine ⟨busCount σ.1 (Fin.last k), Finset.mem_Icc.mpr ⟨by omega, hm_le⟩, ?_⟩
  simp only [eventB', Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun i => hall_ne i.castSucc, j, hj.1, hj.2.symm ▸ hs0⟩

private lemma sdiff_ssubset_biUnion_eventB' {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    eventA' n k 1 \ eventA n k 1 ⊂ (Finset.Icc 2 n).biUnion (eventB' n k) := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨sdiff_subset_biUnion_eventB', ?_⟩
  intro heq
  let b0 : Fin k := ⟨0, by omega⟩
  let σ : Config n k := (fun _ => Fin.last k, fun _ => b0)
  have hmem : σ ∈ (Finset.Icc 2 n).biUnion (eventB' n k) := by
    rw [Finset.mem_biUnion]
    refine ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, ?_⟩
    simp only [eventB', Finset.mem_filter, Finset.mem_univ, true_and]
    have hlast : busCount σ.1 (Fin.last k) = n := by
      simp [busCount, σ]
    have hcast : ∀ i : Fin k, busCount σ.1 i.castSucc = 0 := by
      intro i
      simp [busCount, σ, (Fin.castSucc_ne_last i).symm]
    exact ⟨hlast, fun i => by rw [hcast i]; omega, firstIdx hn, by simp [firstIdx]; omega, hcast b0⟩
  rw [← heq, Finset.mem_sdiff] at hmem
  have hA' := hmem.1
  simp only [eventA', Finset.mem_filter, Finset.mem_univ, true_and] at hA'
  have hreass : reassign σ = fun _ => b0 := by
    ext p
    unfold reassign
    simp [σ]
  rw [hreass] at hA'
  have hlone : lonelyCount (fun _ : Fin n => b0) = 0 := by
    unfold lonelyCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    by_cases hi : i = b0
    · subst hi; simp [busCount]; omega
    · simp [busCount, Ne.symm hi]
  omega

private lemma card_eventC_eq {n k m : ℕ} (hn : 2 ≤ n) {j : Fin n} (hj : j.val < m) :
    (eventC n k m j).card = (eventC n k m (firstIdx hn)).card := by
  have hm_pos : 0 < m := by omega
  let sw : Equiv.Perm (Fin n) := Equiv.swap j (firstIdx hn)
  have hsw_lt : ∀ x : Fin n, (sw x).val < m ↔ x.val < m := by
    intro x
    by_cases h1 : x = j
    · subst h1; simp [sw, firstIdx, hj, hm_pos]
    · by_cases h2 : x = firstIdx hn
      · subst h2; simp [sw, firstIdx, hj, hm_pos]
      · simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine Finset.card_bij
    (fun σ _ => (σ.1, σ.2 ∘ sw))
    ?_ ?_ ?_
  · intro σ hσ
    simp only [eventC, eventB', Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    refine ⟨⟨hσ.1.1, hσ.1.2.1, ?_⟩, ?_⟩
    · refine ⟨firstIdx hn, by simp [firstIdx]; omega, ?_⟩
      simpa [sw, Function.comp] using hσ.2
    · simpa [sw, Function.comp] using hσ.2
  · intro σ₁ _ σ₂ _ heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    refine Prod.ext h1 (funext fun p => ?_)
    have := congrFun h2 (sw.symm p)
    simpa [Function.comp] using this
  · intro τ hτ
    refine ⟨(τ.1, τ.2 ∘ sw), ?_, ?_⟩
    · simp only [eventC, eventB', Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      refine ⟨⟨hτ.1.1, hτ.1.2.1, ?_⟩, ?_⟩
      · refine ⟨j, hj, ?_⟩
        simpa [sw, Function.comp] using hτ.2
      · simpa [sw, Function.comp] using hτ.2
    · refine Prod.ext rfl (funext fun p => ?_)
      simp [sw, Function.comp]

private lemma card_eventB'_le {n k m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) :
    (eventB' n k m).card ≤ m * (eventC n k m (firstIdx hn)).card := by
  let idxSet := Finset.univ.filter (fun j : Fin n => j.val < m)
  have hcov : eventB' n k m ⊆ idxSet.biUnion (eventC n k m) := by
    intro σ hσ
    have hmem := hσ
    simp only [eventB', Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨_, _, j, hj, h0⟩ := hmem
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩,
      Finset.mem_filter.mpr ⟨hσ, h0⟩⟩
  calc
    (eventB' n k m).card
      ≤ (idxSet.biUnion (eventC n k m)).card := Finset.card_le_card hcov
    _ ≤ ∑ j ∈ idxSet, (eventC n k m j).card := Finset.card_biUnion_le
    _ = ∑ _j ∈ idxSet, (eventC n k m (firstIdx hn)).card := by
        refine Finset.sum_congr rfl fun j hj => ?_
        exact card_eventC_eq hn (Finset.mem_filter.mp hj).2
    _ = idxSet.card * (eventC n k m (firstIdx hn)).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = m * (eventC n k m (firstIdx hn)).card := by
        rw [card_fin_lt hm]

/-- Core bijection of Theorem 1: `|B_m| = m * |C_{m,1}|`. -/
private lemma card_eventB_eq {n k m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (eventB (k := k) hn m).card = m * (eventC n k m (firstIdx hn)).card := by
  let sigFin := (eventC n k m (firstIdx hn)).sigma (fun σ => lastBusPassengers σ.1)
  have hsig : sigFin.card = m * (eventC n k m (firstIdx hn)).card := by
    rw [Finset.card_sigma]
    have hconst : ∀ σ ∈ eventC n k m (firstIdx hn), (lastBusPassengers σ.1).card = m := by
      intro σ hσ
      simp only [eventC, eventB', Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact hσ.1.1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hsig]
  symm
  let fwd : (x : Σ _ : Config n k, Fin n) → Config n k := fun ⟨σ, p⟩ =>
    (fun q => if σ.1 q = Fin.last k ∧ q ≠ p then (σ.2 (firstIdx hn)).castSucc else σ.1 q, σ.2)
  refine Finset.card_bij (fun x _ => fwd x) ?_ ?_ ?_
  · rintro ⟨σ, p⟩ hx
    simp only [sigFin, Finset.mem_sigma, eventC, eventB', lastBusPassengers,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨⟨hlast, hne1, _⟩, hy0⟩, hfp⟩ := hx
    simp only [eventB, Finset.mem_filter, Finset.mem_univ, true_and, fwd]
    refine ⟨?_, ?_, ?_⟩
    · unfold busCount
      rw [Finset.card_eq_one]
      refine ⟨p, ?_⟩
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hq : q = p
      · subst hq; simp [hfp]
      · by_cases hql : σ.1 q = Fin.last k
        · simp [hql, hq, Fin.castSucc_ne_last]
        · simp [hql, hq]
    · unfold busCount at hy0 ⊢
      have hempty : ∀ q : Fin n, σ.1 q ≠ (σ.2 (firstIdx hn)).castSucc := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hy0
        exact fun q => hy0 (Finset.mem_univ q)
      have hset :
          Finset.univ.filter (fun q : Fin n =>
            (if σ.1 q = Fin.last k ∧ q ≠ p then (σ.2 (firstIdx hn)).castSucc else σ.1 q) =
              (σ.2 (firstIdx hn)).castSucc) =
          (lastBusPassengers σ.1).erase p := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          lastBusPassengers]
        by_cases hql : σ.1 q = Fin.last k
        · by_cases hqp : q = p
          · subst hqp; simp [hql, (Fin.castSucc_ne_last _).symm]
          · simp [hql, hqp]
        · simp [hql, hempty q]
      have hp_mem : p ∈ lastBusPassengers σ.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hfp⟩
      rw [hset, Finset.card_erase_of_mem hp_mem, card_lastBusPassengers, hlast]
    · intro i hi
      have hset :
          Finset.univ.filter (fun q : Fin n =>
            (if σ.1 q = Fin.last k ∧ q ≠ p then (σ.2 (firstIdx hn)).castSucc else σ.1 q) =
              i.castSucc) =
          Finset.univ.filter (fun q : Fin n => σ.1 q = i.castSucc) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hql : σ.1 q = Fin.last k
        · by_cases hqp : q = p
          · simp [hqp]
          · simp [hql, hqp, Ne.symm hi, (Fin.castSucc_ne_last i).symm]
        · simp [hql]
      unfold busCount
      rw [hset]
      exact hne1 i
  · rintro ⟨σ₁, p₁⟩ hx₁ ⟨σ₂, p₂⟩ hx₂ hfeq
    simp only [sigFin, Finset.mem_sigma, eventC, eventB', lastBusPassengers,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    obtain ⟨hf_raw, hy⟩ := Prod.mk.inj hfeq
    have hf : ∀ q : Fin n,
        (if σ₁.1 q = Fin.last k ∧ q ≠ p₁ then (σ₁.2 (firstIdx hn)).castSucc else σ₁.1 q) =
        (if σ₂.1 q = Fin.last k ∧ q ≠ p₂ then (σ₂.2 (firstIdx hn)).castSucc else σ₂.1 q) :=
      fun q => congrFun hf_raw q
    have hp : p₁ = p₂ := by
      have h1 := hf p₁
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, hx₁.2] at h1
      by_contra hne
      by_cases h2l : σ₂.1 p₁ = Fin.last k
      · simp only [h2l, hne, not_false_eq_true, and_self, ↓reduceIte] at h1
        exact Fin.castSucc_ne_last _ h1.symm
      · simp only [h2l, false_and, ↓reduceIte] at h1
        exact h2l h1.symm
    subst hp
    have hσ1 : σ₁.1 = σ₂.1 := by
      funext q
      have hq := hf q
      rw [hy] at hq
      have hempty₁ : σ₁.1 q ≠ (σ₂.2 (firstIdx hn)).castSucc := by
        have h0 := hx₁.1.2
        rw [hy] at h0
        unfold busCount at h0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
        exact h0 (Finset.mem_univ q)
      have hempty₂ : σ₂.1 q ≠ (σ₂.2 (firstIdx hn)).castSucc := by
        have h0 := hx₂.1.2
        unfold busCount at h0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
        exact h0 (Finset.mem_univ q)
      split_ifs at hq with h1 h2 h2
      · rw [h1.1, h2.1]
      · exact False.elim (hempty₂ hq.symm)
      · exact False.elim (hempty₁ hq)
      · exact hq
    have hσ : σ₁ = σ₂ := Prod.ext hσ1 hy
    subst hσ
    rfl
  · intro τ hτ
    simp only [eventB, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    obtain ⟨hlast, hy1, hother⟩ := hτ
    obtain ⟨p, hp_set⟩ := Finset.card_eq_one.mp hlast
    have hp_last : τ.1 p = Fin.last k := by
      have : p ∈ Finset.univ.filter (fun q : Fin n => τ.1 q = Fin.last k) := by
        rw [hp_set]; exact Finset.mem_singleton_self p
      exact (Finset.mem_filter.mp this).2
    have hp_uniq : ∀ q : Fin n, τ.1 q = Fin.last k → q = p := by
      intro q hq
      have : q ∈ Finset.univ.filter (fun x : Fin n => τ.1 x = Fin.last k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
      rw [hp_set, Finset.mem_singleton] at this
      exact this
    let σ : Config n k :=
      (fun q => if τ.1 q = (τ.2 (firstIdx hn)).castSucc then Fin.last k else τ.1 q, τ.2)
    refine ⟨⟨σ, p⟩, ?_, ?_⟩
    · simp only [sigFin, Finset.mem_sigma, eventC, eventB', lastBusPassengers,
        Finset.mem_filter, Finset.mem_univ, true_and]
      have hσ_y0 : busCount σ.1 (σ.2 (firstIdx hn)).castSucc = 0 := by
        unfold busCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro q _
        simp only [σ]
        split_ifs with hq
        · exact (Fin.castSucc_ne_last _).symm
        · exact hq
      have hσ_last : busCount σ.1 (Fin.last k) = m := by
        unfold busCount
        let Y1set := Finset.univ.filter (fun q : Fin n => τ.1 q = (τ.2 (firstIdx hn)).castSucc)
        have hset : Finset.univ.filter (fun q : Fin n => σ.1 q = Fin.last k) = insert p Y1set := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, σ, Y1set]
          by_cases hq : τ.1 q = (τ.2 (firstIdx hn)).castSucc
          · simp [hq]
          · simp only [hq, ↓reduceIte, or_false]
            exact ⟨hp_uniq q, fun h => h ▸ hp_last⟩
        have hp_not_in : p ∉ Y1set := by
          simp only [Y1set, Finset.mem_filter, Finset.mem_univ, true_and, hp_last]
          exact (Fin.castSucc_ne_last _).symm
        rw [hset, Finset.card_insert_of_notMem hp_not_in]
        have : Y1set.card = m - 1 := hy1
        omega
      refine ⟨⟨⟨hσ_last, ?_, firstIdx hn, by simp [firstIdx]; omega, hσ_y0⟩, hσ_y0⟩, ?_⟩
      · intro i
        by_cases hi : i = τ.2 (firstIdx hn)
        · subst hi; rw [hσ_y0]; omega
        · have hset : Finset.univ.filter (fun q : Fin n => σ.1 q = i.castSucc) =
              Finset.univ.filter (fun q : Fin n => τ.1 q = i.castSucc) := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ]
            split_ifs with hq
            · simp [hq, Ne.symm hi, (Fin.castSucc_ne_last i).symm]
            · rfl
          unfold busCount
          rw [hset]
          exact hother i hi
      · simp only [σ, hp_last, (Fin.castSucc_ne_last _).symm, ↓reduceIte]
    · refine Prod.ext (funext fun q => ?_) rfl
      simp only [fwd, σ]
      by_cases hq : τ.1 q = (τ.2 (firstIdx hn)).castSucc
      · have hqp : q ≠ p := by
          intro h; subst h; rw [hp_last] at hq; exact (Fin.castSucc_ne_last _).symm hq
        simp [hq, hqp]
      · by_cases hql : τ.1 q = Fin.last k
        · have hqp := hp_uniq q hql
          subst hqp; simp [hql]
        · simp [hq, hql]

public section

/-- **Theorem 1** (`arXiv:2503.05363v2`, Section 2, Theorem 1):
For every `n ≥ 2` and `k ≥ 1`, the probability of at least one lonely passenger is strictly
greater with `k + 1` buses than with `k` buses: `p_{n,k+1,1} > p_{n,k,1}`. -/
theorem theorem_one {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    lonelyProb n k 1 < lonelyProb n (k + 1) 1 := by
  rw [lonelyProb_lt_iff_card_sdiff hk]
  have hlt :
      (eventA' n k 1 \ eventA n k 1).card <
        ((Finset.Icc 2 n).biUnion (eventB' n k)).card :=
    Finset.card_lt_card (sdiff_ssubset_biUnion_eventB' hn hk)
  have hupper :
      ((Finset.Icc 2 n).biUnion (eventB' n k)).card ≤
        ∑ m ∈ Finset.Icc 2 n, (eventB (k := k) hn m).card := by
    calc
      ((Finset.Icc 2 n).biUnion (eventB' n k)).card
        ≤ ∑ m ∈ Finset.Icc 2 n, (eventB' n k m).card := Finset.card_biUnion_le
      _ ≤ ∑ m ∈ Finset.Icc 2 n, m * (eventC n k m (firstIdx hn)).card := by
          refine Finset.sum_le_sum fun m hm => card_eventB'_le hn (Finset.mem_Icc.mp hm).2
      _ = ∑ m ∈ Finset.Icc 2 n, (eventB (k := k) hn m).card := by
          refine Finset.sum_congr rfl fun m hm =>
            (card_eventB_eq hn (Finset.mem_Icc.mp hm).1).symm
  have hlower :
      ∑ m ∈ Finset.Icc 2 n, (eventB (k := k) hn m).card ≤
        (eventA n k 1 \ eventA' n k 1).card := by
    rw [← Finset.card_biUnion (eventB_pairwiseDisjoint hn)]
    refine Finset.card_le_card ?_
    rw [Finset.biUnion_subset]
    intro m hm
    exact eventB_subset_sdiff hn (Finset.mem_Icc.mp hm).1
  omega

end

end Papers.arxiv_2503_05363
