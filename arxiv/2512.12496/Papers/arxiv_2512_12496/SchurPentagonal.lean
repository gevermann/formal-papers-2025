module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Hays Whitlatch, "Counting
   Cholesky factorizations of the zero matrix over $\mathbb{F}_2$", arXiv:2512.12496,
   https://arxiv.org/abs/2512.12496. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Schur's Finite Pentagonal $q$-Identity via Franklin's Involution

This module proves Schur's finite pentagonal $q$-identity for
$\sum_{t \ge 0} (-1)^t q^{\binom{t}{2}} \binom{m - t}{t}_q$ using Franklin's involution on strict
partitions, supporting the Ekhad-Zeilberger total-count evaluation in
`Papers/arxiv_2512_12496/EkhadZeilberger.lean` under standard Lean axioms.

## Main declarations

- `schurPentagonalSum`: finite pentagonal alternating $q$-binomial sum $S_q(m)$.
- `schurPentagonalAux`: auxiliary sum $T_q(m)$ over strict subsets $B$ with $\max(B) + |B| \le m$.
- `schurPentagonalSum_three_mul`, `schurPentagonalSum_three_mul_add_one`,
  `schurPentagonalSum_three_mul_add_two`: evaluation of `schurPentagonalSum q m` modulo $3$.

## Source correspondence

- `main.tex` (arXiv:2512.12496):
  - Section 2, Theorem 2 proof (Ekhad-Zeilberger / Schur finite pentagonal identity step).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12496

section SchurPentagonalIdentity

/-- Schur's finite pentagonal $q$-polynomial
$S_q(m) = \sum_{t = 0}^{\lfloor m/2 \rfloor} (-1)^t q^{\binom{t}{2}} \binom{m - t}{t}_q$. -/
def schurPentagonalSum {R : Type*} [CommRing R] (q : R) (m : ℕ) : R :=
  ∑ t ∈ Finset.range (m / 2 + 1), (-1 : R) ^ t * q ^ t.choose 2 * qBinom q (m - t) t

/-- Definitional unfolding lemma for `schurPentagonalSum`. -/
theorem schurPentagonalSum_def {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    schurPentagonalSum q m =
      ∑ t ∈ Finset.range (m / 2 + 1), (-1 : R) ^ t * q ^ t.choose 2 * qBinom q (m - t) t := rfl

/-- Auxiliary $q$-polynomial
$T_q(m) = \sum_{t = 0}^{\lfloor m/2 \rfloor} (-1)^t q^{\binom{t+1}{2}} \binom{m - t}{t}_q$
corresponding to strict subsets $B \subseteq \{1, \dots, m\}$ with $\max(B) + |B| \le m$. -/
def schurPentagonalAux {R : Type*} [CommRing R] (q : R) (m : ℕ) : R :=
  ∑ t ∈ Finset.range (m / 2 + 1),
    (-1 : R) ^ t * q ^ (t + 1).choose 2 * qBinom q (m - t) t

/-- Definitional unfolding lemma for `schurPentagonalAux`. -/
theorem schurPentagonalAux_def {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    schurPentagonalAux q m =
      ∑ t ∈ Finset.range (m / 2 + 1),
        (-1 : R) ^ t * q ^ (t + 1).choose 2 * qBinom q (m - t) t := rfl

private lemma subset_sum_pow_range_succ {R : Type*} [CommRing R] (q : R) (N t : ℕ) :
    (∑ A ∈ (Finset.Icc 1 N).powersetCard t, q ^ (∑ x ∈ A, x)) =
      q ^ (t + 1).choose 2 * qBinom q N t := by
  induction N generalizing t with
  | zero =>
    cases t with
    | zero => simp
    | succ t =>
      have hcard : (Finset.Icc 1 0).powersetCard (t + 1) = ∅ := by
        rw [Finset.powersetCard_eq_empty]
        simp
      rw [hcard, Finset.sum_empty, qBinom_zero_left_succ, mul_zero]
  | succ N ih =>
    cases t with
    | zero => simp
    | succ t =>
      have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.powersetCard_succ_insert hnotmem, Finset.sum_union]
      · rw [Finset.sum_image]
        · have himg :
              (∑ A ∈ (Finset.Icc 1 N).powersetCard t,
                q ^ (∑ x ∈ insert (N + 1) A, x)) =
              q ^ (N + 1) * (∑ A ∈ (Finset.Icc 1 N).powersetCard t, q ^ (∑ x ∈ A, x)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A hA ↦ ?_
            rw [Finset.mem_powersetCard] at hA
            have hNA : N + 1 ∉ A := fun h ↦ hnotmem (hA.1 h)
            rw [Finset.sum_insert hNA, pow_add]
          rw [himg, ih (t + 1), ih t, qBinom_succ_succ_dual, mul_add]
          have hch : (t + 2).choose 2 = (t + 1).choose 2 + (t + 1) := by
            rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
          rcases lt_or_ge N t with hNt | htN
          · rw [qBinom_eq_zero_of_lt q (by omega : N < t + 1),
              qBinom_eq_zero_of_lt q hNt]
            simp
          · have hexp : N + 1 + (t + 1).choose 2 = (t + 2).choose 2 + (N - t) := by
              rw [hch]
              omega
            rw [← mul_assoc, ← pow_add, hexp, pow_add]
            ring
        · intro A hA B hB hAB
          have hNA : N + 1 ∉ A := fun h ↦ hnotmem ((Finset.mem_powersetCard.mp hA).1 h)
          have hNB : N + 1 ∉ B := fun h ↦ hnotmem ((Finset.mem_powersetCard.mp hB).1 h)
          ext x
          by_cases hx : x = N + 1
          · subst hx
            exact iff_of_false hNA hNB
          · have : x ∈ insert (N + 1) A ↔ x ∈ insert (N + 1) B := by rw [hAB]
            simpa [Finset.mem_insert, hx] using this
      · rw [Finset.disjoint_left]
        intro A hA1 hA2
        rw [Finset.mem_powersetCard] at hA1
        rw [Finset.mem_image] at hA2
        rcases hA2 with ⟨B, _, rfl⟩
        exact hnotmem (hA1.1 (Finset.mem_insert_self _ _))

private def strictSubsetsBounded (m : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 m).powerset.filter fun A ↦ A.sup id + A.card ≤ m

private def strictSubsetsExact (m : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 m).powerset.filter fun A ↦ A.Nonempty ∧ A.sup id + A.card = m

private lemma strictSubsetsBounded_eq_union (m : ℕ) :
    strictSubsetsBounded (m + 1) = strictSubsetsBounded m ∪ strictSubsetsExact (m + 1) := by
  ext A
  simp only [strictSubsetsBounded, strictSubsetsExact, Finset.mem_union, Finset.mem_filter,
    Finset.mem_powerset]
  constructor
  · intro ⟨hsub, hle⟩
    rcases eq_or_lt_of_le hle with heq | hlt
    · rcases A.eq_empty_or_nonempty with rfl | hne
      · simp at heq
      · exact Or.inr ⟨hsub, hne, heq⟩
    · left
      refine ⟨fun x hx ↦ ?_, by omega⟩
      have hxIcc := hsub hx
      rw [Finset.mem_Icc] at hxIcc ⊢
      have hsup : x ≤ A.sup id := Finset.le_sup (f := id) hx
      have hcard : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hx⟩
      exact ⟨hxIcc.1, by omega⟩
  · rintro (⟨hsub, hle⟩ | ⟨hsub, _, heq⟩)
    · refine ⟨fun x hx ↦ ?_, by omega⟩
      have hxIcc := hsub hx
      rw [Finset.mem_Icc] at hxIcc ⊢
      exact ⟨hxIcc.1, by omega⟩
    · exact ⟨hsub, le_of_eq heq⟩

private lemma disjoint_strictSubsetsBounded_exact (m : ℕ) :
    Disjoint (strictSubsetsBounded m) (strictSubsetsExact (m + 1)) := by
  rw [Finset.disjoint_left]
  intro A h1 h2
  simp only [strictSubsetsBounded, strictSubsetsExact, Finset.mem_filter] at h1 h2
  omega

private lemma schurPentagonalAux_eq_subsetSum {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    schurPentagonalAux q m =
      ∑ A ∈ strictSubsetsBounded m, (-1 : R) ^ A.card * q ^ (∑ x ∈ A, x) := by
  unfold schurPentagonalAux
  have hpart :
      strictSubsetsBounded m =
        (Finset.range (m / 2 + 1)).biUnion
          fun t ↦ (Finset.Icc 1 (m - t)).powersetCard t := by
    ext A
    simp only [strictSubsetsBounded, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro ⟨hsub, hle⟩
      refine ⟨A.card, ?_, fun x hx ↦ ?_, rfl⟩
      · have hcard2 : A.card ≤ m / 2 := by
          rcases A.eq_empty_or_nonempty with rfl | _
          · simp
          · have hmin : ∀ y ∈ A, 1 ≤ y := fun y hy ↦ (Finset.mem_Icc.mp (hsub hy)).1
            have hinj : A ⊆ Finset.Icc 1 (A.sup id) := fun y hy ↦
              Finset.mem_Icc.mpr ⟨hmin y hy, Finset.le_sup (f := id) hy⟩
            have hc := Finset.card_le_card hinj
            simp only [Nat.card_Icc] at hc
            omega
        omega
      · have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hsub hx)).1
        have hsup : x ≤ A.sup id := Finset.le_sup (f := id) hx
        rw [Finset.mem_Icc]
        exact ⟨hx1, by omega⟩
    · rintro ⟨t, ht, hsub, rfl⟩
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · have hxIcc := hsub hx
        rw [Finset.mem_Icc] at hxIcc ⊢
        exact ⟨hxIcc.1, by omega⟩
      · have hsup : A.sup id ≤ m - A.card := by
          rw [Finset.sup_le_iff]
          intro x hx
          exact (Finset.mem_Icc.mp (hsub hx)).2
        omega
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hconst :
        (∑ A ∈ (Finset.Icc 1 (m - t)).powersetCard t,
          (-1 : R) ^ A.card * q ^ (∑ x ∈ A, x)) =
        (-1 : R) ^ t * ∑ A ∈ (Finset.Icc 1 (m - t)).powersetCard t, q ^ (∑ x ∈ A, x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [(Finset.mem_powersetCard.mp hA).2]
    rw [hconst, subset_sum_pow_range_succ, mul_assoc]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A hi hj
    rw [Finset.mem_powersetCard] at hi hj
    exact hij (hi.2.symm.trans hj.2)

private lemma schurPentagonalSum_succ_succ_eq_aux {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    schurPentagonalSum q (m + 2) =
      schurPentagonalAux q (m + 1) - schurPentagonalAux q m := by
  have hS :
      schurPentagonalSum q (m + 2) =
        ∑ t ∈ Finset.range (m + 3),
          (-1 : R) ^ t * q ^ t.choose 2 * qBinom q (m + 2 - t) t := by
    unfold schurPentagonalSum
    refine Finset.sum_subset (Finset.range_subset.mpr fun _ hx ↦
      Finset.mem_range.mpr (by omega)) fun t ht hnot ↦ ?_
    simp only [Finset.mem_range, not_lt] at ht hnot
    rw [qBinom_eq_zero_of_lt q (by omega : m + 2 - t < t), mul_zero]
  have hT1 :
      schurPentagonalAux q (m + 1) =
        ∑ t ∈ Finset.range (m + 2),
          (-1 : R) ^ t * q ^ (t + 1).choose 2 * qBinom q (m + 1 - t) t := by
    unfold schurPentagonalAux
    refine Finset.sum_subset (Finset.range_subset.mpr fun _ hx ↦
      Finset.mem_range.mpr (by omega)) fun t ht hnot ↦ ?_
    simp only [Finset.mem_range, not_lt] at ht hnot
    rw [qBinom_eq_zero_of_lt q (by omega : m + 1 - t < t), mul_zero]
  have hT0 :
      schurPentagonalAux q m =
        ∑ t ∈ Finset.range (m + 2),
          (-1 : R) ^ t * q ^ (t + 1).choose 2 * qBinom q (m - t) t := by
    unfold schurPentagonalAux
    refine Finset.sum_subset (Finset.range_subset.mpr fun _ hx ↦
      Finset.mem_range.mpr (by omega)) fun t ht hnot ↦ ?_
    simp only [Finset.mem_range, not_lt] at ht hnot
    rw [qBinom_eq_zero_of_lt q (by omega : m - t < t), mul_zero]
  rw [hS, hT1, hT0, Finset.sum_range_succ']
  have h0ch : (0 : ℕ).choose 2 = 0 := by decide
  rw [pow_zero, one_mul, h0ch, pow_zero, one_mul, Nat.sub_zero, qBinom_zero_right]
  have hsplit :
      ∑ t ∈ Finset.range (m + 2),
        (-1 : R) ^ (t + 1) * q ^ (t + 1).choose 2 * qBinom q (m + 2 - (t + 1)) (t + 1) =
      (∑ t ∈ Finset.range (m + 2),
        (-1 : R) ^ (t + 1) * q ^ ((t + 1).choose 2 + (t + 1)) * qBinom q (m - t) (t + 1)) +
      (∑ t ∈ Finset.range (m + 2),
        (-1 : R) ^ (t + 1) * q ^ (t + 1).choose 2 * qBinom q (m - t) t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htm : t ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rcases eq_or_lt_of_le htm with rfl | hlt
    · have hz1 : m + 2 - (m + 1 + 1) = 0 := by omega
      have hz2 : m - (m + 1) = 0 := by omega
      rw [hz1, hz2, qBinom_zero_left_succ, qBinom_eq_zero_of_lt q (by omega : 0 < m + 1)]
      simp
    · have hsub1 : m + 2 - (t + 1) = (m - t) + 1 := by omega
      rw [hsub1, qBinom_succ_succ, mul_add, pow_add]
      ring
  rw [hsplit]
  have hA :
      (∑ t ∈ Finset.range (m + 2),
        (-1 : R) ^ (t + 1) * q ^ ((t + 1).choose 2 + (t + 1)) * qBinom q (m - t) (t + 1)) + 1 =
      ∑ t ∈ Finset.range (m + 2),
        (-1 : R) ^ t * q ^ (t + 1).choose 2 * qBinom q (m + 1 - t) t := by
    have hext :
        ∑ t ∈ Finset.range (m + 3),
          (-1 : R) ^ t * q ^ (t + 1).choose 2 * qBinom q (m + 1 - t) t =
        ∑ t ∈ Finset.range (m + 2),
          (-1 : R) ^ t * q ^ (t + 1).choose 2 * qBinom q (m + 1 - t) t := by
      rw [Finset.sum_range_succ, qBinom_eq_zero_of_lt q (by omega : m + 1 - (m + 2) < m + 2),
        mul_zero, add_zero]
    rw [← hext]
    conv_rhs => rw [Finset.sum_range_succ']
    have h1ch : (0 + 1 : ℕ).choose 2 = 0 := by decide
    have hm1 : m + 1 - 0 = m + 1 := by omega
    rw [pow_zero, one_mul, h1ch, pow_zero, one_mul, hm1, qBinom_zero_right]
    simp only [add_left_inj]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hch : (t + 1 + 1).choose 2 = (t + 1).choose 2 + (t + 1) := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    have hsub : m + 1 - (t + 1) = m - t := by omega
    rw [hch, hsub, pow_add]
  have hB :
      (∑ t ∈ Finset.range (m + 2),
        (-1 : R) ^ (t + 1) * q ^ (t + 1).choose 2 * qBinom q (m - t) t) =
      - ∑ t ∈ Finset.range (m + 2),
        (-1 : R) ^ t * q ^ (t + 1).choose 2 * qBinom q (m - t) t := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [pow_succ, mul_neg_one]
    ring
  rw [← hA, hB]
  ring

private lemma schurPentagonalSum_eq_sum_exact {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    schurPentagonalSum q (m + 2) =
      ∑ A ∈ strictSubsetsExact (m + 1), (-1 : R) ^ A.card * q ^ (∑ x ∈ A, x) := by
  rw [schurPentagonalSum_succ_succ_eq_aux, schurPentagonalAux_eq_subsetSum,
    schurPentagonalAux_eq_subsetSum, strictSubsetsBounded_eq_union,
    Finset.sum_union (disjoint_strictSubsetsBounded_exact m)]
  ring

private lemma topRunLen_exists (A : Finset ℕ) (M : ℕ) : ∃ k : ℕ, M - k ∉ A ∨ k = M :=
  ⟨M, Or.inr rfl⟩

private def topRunLen (A : Finset ℕ) (M : ℕ) : ℕ := by
  classical
  exact Nat.find (topRunLen_exists A M)

private lemma topRunLen_spec {A : Finset ℕ} {M : ℕ} (h0 : 0 ∉ A) (hM : M ∈ A) :
    let s := topRunLen A M
    1 ≤ s ∧ s ≤ M ∧ (∀ k < s, M - k ∈ A) ∧ M - s ∉ A := by
  classical
  have hfind : M - topRunLen A M ∉ A ∨ topRunLen A M = M :=
    Nat.find_spec (topRunLen_exists A M)
  have hle : topRunLen A M ≤ M := Nat.find_le (Or.inr rfl)
  have hlt : ∀ k < topRunLen A M, M - k ∈ A ∧ k ≠ M := fun k hk ↦ by
    simpa [not_or] using Nat.find_min (topRunLen_exists A M) hk
  have hpos : 1 ≤ topRunLen A M := by
    by_contra h0s
    have hs0 : topRunLen A M = 0 := by omega
    rcases hfind with hnot | hM0
    · rw [hs0, Nat.sub_zero] at hnot
      exact hnot hM
    · rw [hs0] at hM0
      subst hM0
      exact h0 hM
  have hnot_s : M - topRunLen A M ∉ A := by
    rcases hfind with hnot | heq
    · exact hnot
    · rw [heq, Nat.sub_self]
      exact h0
  exact ⟨hpos, hle, fun k hk ↦ (hlt k hk).1, hnot_s⟩

private lemma topRunLen_le_card {A : Finset ℕ} {M : ℕ} (h0 : 0 ∉ A) (hM : M ∈ A) :
    topRunLen A M ≤ A.card := by
  obtain ⟨_, hle, hmem, _⟩ := topRunLen_spec h0 hM
  let s := topRunLen A M
  have hinj : (Finset.range s).image (fun k ↦ M - k) ⊆ A := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨k, hk, rfl⟩
    exact hmem k (Finset.mem_range.mp hk)
  have hcard_img : ((Finset.range s).image (fun k ↦ M - k)).card = s := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    dsimp only at hab
    omega
  change s ≤ A.card
  rw [← hcard_img]
  exact Finset.card_le_card hinj

private lemma mem_strictSubsetsExact_props {N : ℕ} {A : Finset ℕ}
    (hA : A ∈ strictSubsetsExact N) :
    A.Nonempty ∧ (∀ x ∈ A, 1 ≤ x) ∧ 0 ∉ A ∧
      A.sup id ∈ A ∧ A.inf' (by
        simp only [strictSubsetsExact, Finset.mem_filter] at hA
        exact hA.2.1) id ∈ A ∧
      A.sup id + A.card = N := by
  simp only [strictSubsetsExact, Finset.mem_filter, Finset.mem_powerset] at hA
  rcases hA with ⟨hsub, hne, heq⟩
  have h1 : ∀ x ∈ A, 1 ≤ x := fun x hx ↦ (Finset.mem_Icc.mp (hsub hx)).1
  have h0 : 0 ∉ A := fun hmem ↦ by have := h1 0 hmem; omega
  have hsup_mem : A.sup id ∈ A := by
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup A hne id
    rwa [hmeq]
  have hinf_mem : A.inf' hne id ∈ A := by
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_inf' hne id
    rwa [hmeq]
  exact ⟨hne, h1, h0, hsup_mem, hinf_mem, heq⟩

private def isPentExc (A : Finset ℕ) : Prop :=
  ∃ h : A.Nonempty, topRunLen A (A.sup id) = A.card ∧
    (A.inf' h id = topRunLen A (A.sup id) ∨
      A.inf' h id = topRunLen A (A.sup id) + 1)

private noncomputable def franklinMap (A : Finset ℕ) : Finset ℕ := by
  classical
  exact
    if hne : A.Nonempty then
      let M := A.sup id
      let b := A.inf' hne id
      let s := topRunLen A M
      if isPentExc A then A
      else if b ≤ s then insert (M + 1) ((A.erase b).erase (M + 1 - b))
      else insert s (insert (M - s) (A.erase M))
    else A

private lemma Icc_sup_id {a b : ℕ} (hab : a ≤ b) : (Finset.Icc a b).sup id = b := by
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro x hx; exact (Finset.mem_Icc.mp hx).2
  · exact Finset.le_sup (f := id) (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)

private lemma Icc_inf'_id {a b : ℕ} (hab : a ≤ b)
    (hne : (Finset.Icc a b).Nonempty) : (Finset.Icc a b).inf' hne id = a := by
  apply le_antisymm
  · exact Finset.inf'_le (f := id) (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
  · rw [Finset.le_inf'_iff]; intro x hx; exact (Finset.mem_Icc.mp hx).1

private lemma franklinMap_props {N : ℕ} {A : Finset ℕ}
    (hA : A ∈ strictSubsetsExact N) (hnon : ¬ isPentExc A) :
    franklinMap A ∈ strictSubsetsExact N ∧
      (∑ x ∈ franklinMap A, x) = (∑ x ∈ A, x) ∧
      franklinMap (franklinMap A) = A ∧
      franklinMap A ≠ A ∧
      ((franklinMap A).card = A.card - 1 ∨ (franklinMap A).card = A.card + 1) := by
  classical
  obtain ⟨hne, h1, h0, hsupA, hinfA, hsum⟩ := mem_strictSubsetsExact_props hA
  set M := A.sup id
  set b := A.inf' hne id
  set s := topRunLen A M
  have hs_spec := topRunLen_spec h0 hsupA
  have hs_le_card : s ≤ A.card := topRunLen_le_card h0 hsupA
  have hexc_eq : ¬ (s = A.card ∧ (b = s ∨ b = s + 1)) := fun h ↦ hnon ⟨hne, h⟩
  have hmap_def : franklinMap A =
      if b ≤ s then insert (M + 1) ((A.erase b).erase (M + 1 - b))
      else insert s (insert (M - s) (A.erase M)) := by
    rw [franklinMap, dite_eq_left hne, ite_eq_right hnon]
  by_cases hbs : b ≤ s
  · have hb1 : 1 ≤ b := h1 b hinfA
    have hM1b_mem : M + 1 - b ∈ A := by
      have := hs_spec.2.2.1 (b - 1) (by omega)
      rwa [(by omega : M - (b - 1) = M + 1 - b)] at this
    have hb_ne_M1b : b ≠ M + 1 - b := by
      intro heq
      have hcard_le : A.card ≤ (Finset.Icc b M).card :=
        Finset.card_le_card fun x hx ↦ Finset.mem_Icc.mpr
          ⟨Finset.inf'_le (f := id) hx, Finset.le_sup (f := id) hx⟩
      rw [Nat.card_Icc] at hcard_le
      exact hexc_eq ⟨by omega, Or.inl (by omega)⟩
    have hcard2 : 2 ≤ A.card := by
      by_contra hc1
      have : A.card = 1 := by have := Finset.card_pos.mpr hne; omega
      exact hexc_eq ⟨by omega, Or.inl (by omega)⟩
    have hM1_not : M + 1 ∉ (A.erase b).erase (M + 1 - b) := fun h ↦ by
      have hle : id (M + 1) ≤ A.sup id :=
        Finset.le_sup (f := id) (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
      change M + 1 ≤ M at hle
      omega
    have hBeq : franklinMap A = insert (M + 1) ((A.erase b).erase (M + 1 - b)) := by
      rw [hmap_def, ite_eq_left hbs]
    have hcardB : (franklinMap A).card = A.card - 1 := by
      rw [hBeq, Finset.card_insert_of_notMem hM1_not, Finset.card_erase_of_mem,
        Finset.card_erase_of_mem hinfA]
      · omega
      · exact Finset.mem_erase.mpr ⟨hb_ne_M1b.symm, hM1b_mem⟩
    have hsupB : (franklinMap A).sup id = M + 1 := by
      rw [hBeq]
      apply le_antisymm
      · rw [Finset.sup_le_iff]; intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact le_rfl
        · have hle : id x ≤ A.sup id :=
            Finset.le_sup (f := id) (Finset.erase_subset _ _ (Finset.erase_subset _ _ hx))
          change x ≤ M at hle
          change x ≤ M + 1
          omega
      · exact Finset.le_sup (f := id) (Finset.mem_insert_self _ _)
    have hB_mem : franklinMap A ∈ strictSubsetsExact N := by
      simp only [strictSubsetsExact, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
      · rw [hBeq, Finset.mem_insert] at hx
        rw [Finset.mem_Icc]
        rcases hx with rfl | hx
        · have hle : id b ≤ A.sup id := Finset.le_sup (f := id) hinfA
          change b ≤ M at hle
          omega
        · have hxA := Finset.erase_subset _ _ (Finset.erase_subset _ _ hx)
          have hle : id x ≤ A.sup id := Finset.le_sup (f := id) hxA
          change x ≤ M at hle
          exact ⟨h1 x hxA, by omega⟩
      · rw [hBeq]; exact Finset.insert_nonempty _ _
      · rw [hsupB, hcardB]; omega
    have hsumB : (∑ x ∈ franklinMap A, x) = ∑ x ∈ A, x := by
      rw [hBeq, Finset.sum_insert hM1_not]
      have hs1 := Finset.add_sum_erase (A.erase b) id
        (Finset.mem_erase.mpr ⟨hb_ne_M1b.symm, hM1b_mem⟩)
      have hs2 := Finset.add_sum_erase A id hinfA
      have hle : id b ≤ A.sup id := Finset.le_sup (f := id) hinfA
      change b ≤ M at hle
      dsimp only [id] at hs1 hs2
      omega
    obtain ⟨hneB, _, h0B, _, _, _⟩ := mem_strictSubsetsExact_props hB_mem
    have hM1_memB : M + 1 ∈ franklinMap A := by rw [hBeq]; exact Finset.mem_insert_self _ _
    have hs_B : topRunLen (franklinMap A) (M + 1) = b := by
      have hspecB := topRunLen_spec h0B hM1_memB
      by_contra hne_sb
      rcases lt_or_gt_of_ne hne_sb with hlt | hgt
      · apply hspecB.2.2.2
        set k := topRunLen (franklinMap A) (M + 1)
        rcases eq_or_ne k 0 with hk0 | hk0
        · simpa [hk0] using hM1_memB
        · have hmemA := hs_spec.2.2.1 (k - 1) (by omega)
          have heq : M + 1 - k = M - (k - 1) := by omega
          rw [hBeq, heq]
          refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega,
            Finset.mem_erase.mpr ⟨?_, hmemA⟩⟩)
          intro heqb
          have hcard_le : A.card ≤ (Finset.Icc b M).card :=
            Finset.card_le_card fun x hx ↦ Finset.mem_Icc.mpr
              ⟨Finset.inf'_le (f := id) hx, Finset.le_sup (f := id) hx⟩
          rw [Nat.card_Icc] at hcard_le
          exact hexc_eq ⟨by omega, Or.inl (by omega)⟩
      · have hmemB := hspecB.2.2.1 b hgt
        rw [hBeq, Finset.mem_insert] at hmemB
        rcases hmemB with heq | h
        · omega
        · exact (Finset.mem_erase.mp h).1 rfl
    have hinf_B_gt : b < (franklinMap A).inf' hneB id := by
      rw [Finset.lt_inf'_iff]; intro x hx
      rw [hBeq, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · have hle : id b ≤ A.sup id := Finset.le_sup (f := id) hinfA
        change b ≤ M at hle
        change b < M + 1
        omega
      · rw [Finset.mem_erase, Finset.mem_erase] at hx
        have hge : A.inf' hne id ≤ id x := Finset.inf'_le (f := id) hx.2.2
        change b ≤ x at hge
        change b < x
        omega
    have hnonB : ¬ isPentExc (franklinMap A) := by
      rintro ⟨hneB', hcard_eq, hinf_eq⟩
      change topRunLen (franklinMap A) ((franklinMap A).sup id) = (franklinMap A).card at hcard_eq
      change (franklinMap A).inf' hneB' id = topRunLen (franklinMap A) ((franklinMap A).sup id) ∨
        (franklinMap A).inf' hneB' id =
          topRunLen (franklinMap A) ((franklinMap A).sup id) + 1 at hinf_eq
      rw [hsupB, hs_B, hcardB] at hcard_eq
      rw [hsupB, hs_B] at hinf_eq
      rcases hinf_eq with heq1 | heq2
      · omega
      · have hrunB : (Finset.range b).image (fun k ↦ M + 1 - k) ⊆ franklinMap A := by
          intro y hy; rw [Finset.mem_image] at hy; rcases hy with ⟨k, hk, rfl⟩
          exact (topRunLen_spec h0B hM1_memB).2.2.1 k (by rw [hs_B]; exact Finset.mem_range.mp hk)
        have hcard_img : ((Finset.range b).image (fun k ↦ M + 1 - k)).card = b := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro x hx y hy hxy
          simp only [Finset.coe_range, Set.mem_Iio] at hx hy
          have hle : id b ≤ A.sup id := Finset.le_sup (f := id) hinfA
          change b ≤ M at hle
          dsimp only at hxy; omega
        have hBeq_run : franklinMap A = (Finset.range b).image (fun k ↦ M + 1 - k) :=
          (Finset.eq_of_subset_of_card_le hrunB (by omega)).symm
        have hminB_ge : M + 2 - b ≤ (franklinMap A).inf' hneB' id := by
          rw [Finset.le_inf'_iff]; intro y hy
          rw [hBeq_run, Finset.mem_image] at hy
          rcases hy with ⟨k, hk, rfl⟩
          have hk' := Finset.mem_range.mp hk
          change M + 2 - b ≤ M + 1 - k
          omega
        have hlt_b : b < M + 1 - b := by
          have hge : A.inf' hne id ≤ id (M + 1 - b) := Finset.inf'_le (f := id) hM1b_mem
          change b ≤ M + 1 - b at hge
          omega
        omega
    have hBB : franklinMap (franklinMap A) = A := by
      rw [franklinMap, dite_eq_left hneB, ite_eq_right hnonB, hsupB, hs_B,
        ite_eq_right (by omega : ¬ (franklinMap A).inf' hneB id ≤ b), hBeq]
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl | ⟨hxM1, hx⟩)
        · exact hinfA
        · exact hM1b_mem
        · rcases hx with rfl | ⟨_, _, hxA⟩
          · exact absurd rfl hxM1
          · exact hxA
      · intro hxA
        rcases eq_or_ne x b with rfl | hxb
        · left; rfl
        · rcases eq_or_ne x (M + 1 - b) with rfl | hxM1b
          · right; left; rfl
          · right; right
            have hle : id x ≤ A.sup id := Finset.le_sup (f := id) hxA
            change x ≤ M at hle
            exact ⟨by omega, Or.inr ⟨hxM1b, hxb, hxA⟩⟩
    have hne : franklinMap A ≠ A := fun h ↦ by
      have := congr_arg Finset.card h; rw [hcardB] at this; omega
    exact ⟨hB_mem, hsumB, hBB, hne, Or.inl hcardB⟩
  · have hbs_gt : s < b := not_le.mp hbs
    have hs_pos : 1 ≤ s := hs_spec.1
    have hs_le_M : s ≤ M := hs_spec.2.1
    have hMs_not : M - s ∉ A := hs_spec.2.2.2
    have hs_not : s ∉ A := fun hmem ↦ by
      have hge : A.inf' hne id ≤ id s := Finset.inf'_le (f := id) hmem
      change b ≤ s at hge
      omega
    have hs_lt_Ms : s < M - s := by
      by_contra hge
      have hge' : A.inf' hne id ≤ id (M - (s - 1)) :=
        Finset.inf'_le (f := id) (hs_spec.2.2.1 (s - 1) (by omega))
      change b ≤ M - (s - 1) at hge'
      have hb_eq : b = s + 1 := by omega
      have hcard_le : A.card ≤ (Finset.Icc (s + 1) (2 * s)).card :=
        Finset.card_le_card fun x hx ↦ Finset.mem_Icc.mpr
          ⟨by have hg : A.inf' hne id ≤ id x := Finset.inf'_le (f := id) hx
              change b ≤ x at hg; omega,
           by have hl : id x ≤ A.sup id := Finset.le_sup (f := id) hx
              change x ≤ M at hl; omega⟩
      rw [Nat.card_Icc] at hcard_le
      exact hexc_eq ⟨by omega, Or.inr hb_eq⟩
    have hnot1 : M - s ∉ A.erase M := fun h ↦ hMs_not (Finset.erase_subset _ _ h)
    have hnot2 : s ∉ insert (M - s) (A.erase M) := by
      rw [Finset.mem_insert]
      rintro (heq | h)
      · omega
      · exact hs_not (Finset.erase_subset _ _ h)
    have hBeq : franklinMap A = insert s (insert (M - s) (A.erase M)) := by
      rw [hmap_def, ite_eq_right hbs]
    have hcardB : (franklinMap A).card = A.card + 1 := by
      rw [hBeq, Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot1,
        Finset.card_erase_of_mem hsupA]
      omega
    have hsupB : (franklinMap A).sup id = M - 1 := by
      rw [hBeq]
      apply le_antisymm
      · rw [Finset.sup_le_iff]; intro x hx
        rw [Finset.mem_insert, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · change s ≤ M - 1; omega
        · change M - s ≤ M - 1; omega
        · rw [Finset.mem_erase] at hx
          have hl : id x ≤ A.sup id := Finset.le_sup (f := id) hx.2
          change x ≤ M at hl
          change x ≤ M - 1
          omega
      · have hM1_mem : M - 1 ∈ insert s (insert (M - s) (A.erase M)) := by
          rcases eq_or_lt_of_le hs_pos with hs1 | hs2
          · rw [← hs1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨by omega, hs_spec.2.2.1 1 (by omega)⟩))
        exact Finset.le_sup (f := id) hM1_mem
    have hB_mem : franklinMap A ∈ strictSubsetsExact N := by
      simp only [strictSubsetsExact, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
      · rw [hBeq, Finset.mem_insert, Finset.mem_insert] at hx
        rw [Finset.mem_Icc]
        rcases hx with rfl | rfl | hx
        · exact ⟨hs_pos, by omega⟩
        · exact ⟨by omega, by omega⟩
        · have hxA := Finset.erase_subset _ _ hx
          have hl : id x ≤ A.sup id := Finset.le_sup (f := id) hxA
          change x ≤ M at hl
          exact ⟨h1 x hxA, by omega⟩
      · rw [hBeq]; exact Finset.insert_nonempty _ _
      · rw [hsupB, hcardB]; omega
    have hsumB : (∑ x ∈ franklinMap A, x) = ∑ x ∈ A, x := by
      rw [hBeq, Finset.sum_insert hnot2, Finset.sum_insert hnot1]
      have hs1 := Finset.add_sum_erase A id hsupA
      dsimp only [id] at hs1
      omega
    obtain ⟨hneB, _, h0B, hsupB_mem, _, _⟩ := mem_strictSubsetsExact_props hB_mem
    have hM1_memB : M - 1 ∈ franklinMap A := by
      have heq : (franklinMap A).sup id = M - 1 := hsupB
      rwa [← heq]
    have hinf_B : (franklinMap A).inf' hneB id = s := by
      apply le_antisymm
      · exact Finset.inf'_le (f := id) (by rw [hBeq]; exact Finset.mem_insert_self _ _)
      · rw [Finset.le_inf'_iff]; intro x hx
        rw [hBeq, Finset.mem_insert, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact le_rfl
        · change s ≤ M - s; omega
        · have hg : A.inf' hne id ≤ id x := Finset.inf'_le (f := id) (Finset.erase_subset _ _ hx)
          change b ≤ x at hg
          change s ≤ x
          omega
    have hs_B_ge : s ≤ topRunLen (franklinMap A) (M - 1) := by
      have hspecB := topRunLen_spec h0B hM1_memB
      by_contra hlt
      have hlt' : topRunLen (franklinMap A) (M - 1) < s := not_le.mp hlt
      set t := topRunLen (franklinMap A) (M - 1)
      apply hspecB.2.2.2
      rw [hBeq]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt') with heq | hlt2
      · rw [(by omega : M - 1 - t = M - s)]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rw [(by omega : M - 1 - t = M - (t + 1))]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨by omega, hs_spec.2.2.1 (t + 1) hlt2⟩))
    have hnonB : ¬ isPentExc (franklinMap A) := by
      rintro ⟨hneB', hcard_eq, hinf_eq⟩
      change topRunLen (franklinMap A) ((franklinMap A).sup id) = (franklinMap A).card at hcard_eq
      change (franklinMap A).inf' hneB' id = topRunLen (franklinMap A) ((franklinMap A).sup id) ∨
        (franklinMap A).inf' hneB' id =
          topRunLen (franklinMap A) ((franklinMap A).sup id) + 1 at hinf_eq
      rw [hsupB, hinf_B] at hinf_eq
      rw [hsupB, hcardB] at hcard_eq
      rcases hinf_eq with h1' | h1' <;> omega
    have hBB : franklinMap (franklinMap A) = A := by
      rw [franklinMap, dite_eq_left hneB, ite_eq_right hnonB, hsupB, hinf_B,
        ite_eq_left hs_B_ge, hBeq]
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hx1, hx2, hx3⟩)
        · rw [(by omega : M - 1 + 1 = M)]; exact hsupA
        · rcases hx3 with rfl | rfl | ⟨_, hxA⟩
          · exact absurd rfl hx2
          · exfalso; apply hx1; omega
          · exact hxA
      · intro hxA
        rcases eq_or_ne x M with rfl | hxM
        · left; omega
        · right
          have hx1 : x ≠ (M - 1) + 1 - s := by
            intro h; rw [(by omega : (M - 1) + 1 - s = M - s)] at h
            subst h; exact hMs_not hxA
          have hxs : x ≠ s := fun h ↦ by subst h; exact hs_not hxA
          exact ⟨hx1, hxs, Or.inr (Or.inr ⟨hxM, hxA⟩)⟩
    have hne : franklinMap A ≠ A := fun h ↦ by
      have := congr_arg Finset.card h; rw [hcardB] at this; omega
    exact ⟨hB_mem, hsumB, hBB, hne, Or.inr hcardB⟩

private lemma exact_exceptional_iff {N : ℕ} {A : Finset ℕ}
    (hA : A ∈ strictSubsetsExact N) :
    isPentExc A ↔
      (∃ j : ℕ, 1 ≤ j ∧ N = 3 * j - 1 ∧ A = Finset.Icc j (2 * j - 1)) ∨
      (∃ j : ℕ, 1 ≤ j ∧ N = 3 * j ∧ A = Finset.Icc (j + 1) (2 * j)) := by
  obtain ⟨hne, _, h0, hsupA, _, hsum⟩ := mem_strictSubsetsExact_props hA
  set M := A.sup id
  set s := topRunLen A M
  have hs_spec := topRunLen_spec h0 hsupA
  constructor
  · rintro ⟨hne', hcard, hb⟩
    have hrun_sub : (Finset.range s).image (fun k ↦ M - k) ⊆ A := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨k, hk, rfl⟩
      exact hs_spec.2.2.1 k (Finset.mem_range.mp hk)
    have hrun_card : ((Finset.range s).image (fun k ↦ M - k)).card = s := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      dsimp only at hab
      omega
    have hA_eq_run : A = (Finset.range s).image (fun k ↦ M - k) :=
      (Finset.eq_of_subset_of_card_le hrun_sub (by rw [hrun_card]; exact le_of_eq hcard.symm)).symm
    have hA_Icc : A = Finset.Icc (M + 1 - s) M := by
      rw [hA_eq_run]; ext x
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨k, hk, rfl⟩; omega
      · intro ⟨hx1, hx2⟩; exact ⟨M - x, by omega, by omega⟩
    have hb_eq : A.inf' hne' id = M + 1 - s := by
      apply le_antisymm
      · have hle := Finset.inf'_le (f := id) (show M + 1 - s ∈ A by
          rw [hA_Icc, Finset.mem_Icc]; omega)
        dsimp only [id] at hle; exact hle
      · rw [Finset.le_inf'_iff]; intro x hx
        rw [hA_Icc, Finset.mem_Icc] at hx
        exact hx.1
    change A.inf' hne' id = s ∨ A.inf' hne' id = s + 1 at hb
    change s = A.card at hcard
    rw [hb_eq] at hb
    rcases hb with hbs | hbs1
    · left; refine ⟨s, hs_spec.1, by omega, ?_⟩
      rw [hA_Icc]; congr 1; omega
    · right; refine ⟨s, hs_spec.1, by omega, ?_⟩
      rw [hA_Icc]; congr 1; omega
  · have htop_Icc : ∀ a B_top : ℕ, 1 ≤ a → a ≤ B_top →
        topRunLen (Finset.Icc a B_top) B_top = B_top + 1 - a := by
      intro a B_top ha hab
      have h0I : 0 ∉ Finset.Icc a B_top := by simp; omega
      have hBI : B_top ∈ Finset.Icc a B_top := Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
      have hsp := topRunLen_spec h0I hBI
      by_contra hne_l
      rcases lt_or_gt_of_ne hne_l with hlt | hgt
      · apply hsp.2.2.2
        rw [Finset.mem_Icc]
        omega
      · have := hsp.2.2.1 (B_top + 1 - a) hgt
        rw [Finset.mem_Icc] at this
        omega
    rintro (⟨j, hj, _, rfl⟩ | ⟨j, hj, _, rfl⟩)
    · refine ⟨hne, ?_⟩
      rw [Icc_sup_id (by omega), htop_Icc j (2 * j - 1) hj (by omega),
        Icc_inf'_id (by omega) hne, Nat.card_Icc]
      exact ⟨by omega, Or.inl (by omega)⟩
    · refine ⟨hne, ?_⟩
      rw [Icc_sup_id (by omega), htop_Icc (j + 1) (2 * j) (by omega) (by omega),
        Icc_inf'_id (by omega) hne, Nat.card_Icc]
      exact ⟨by omega, Or.inr (by omega)⟩

private lemma sum_Icc_typeA (j : ℕ) (hj : 1 ≤ j) :
    ∑ x ∈ Finset.Icc j (2 * j - 1), x = j * (3 * j - 1) / 2 := by
  have h1 : ∑ x ∈ Finset.Icc j (2 * j - 1), x = ∑ k ∈ Finset.range j, (j + k) := by
    have hinj : Finset.Icc j (2 * j - 1) = (Finset.range j).image (fun k ↦ j + k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx; exact ⟨x - j, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hinj, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_id, Finset.sum_range_id]
  obtain ⟨m, hm⟩ : 2 ∣ j * (j - 1) := by
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k * (2 * k - 1), ?_⟩
      cases k with
      | zero => simp
      | succ k =>
        rw [(by omega : (k + 1 + (k + 1)) - 1 = 2 * k + 1),
          (by omega : 2 * (k + 1) - 1 = 2 * k + 1)]
        ring
    · exact ⟨(2 * k + 1) * k, by rw [(by omega : 2 * k + 1 - 1 = 2 * k)]; ring⟩
  rw [hm, Nat.mul_div_right _ (by omega)]
  have hmul : j * (3 * j - 1) = 2 * (j * j + m) := by
    cases j with
    | zero => omega
    | succ j =>
      have hm' : (j + 1) * j = 2 * m := by simpa [Nat.succ_sub_one] using hm
      have h3 : 3 * (j + 1) - 1 = 2 * (j + 1) + j := by omega
      rw [h3, mul_add, hm']
      ring
  rw [hmul, Nat.mul_div_right _ (by omega)]

private lemma sum_Icc_typeB (j : ℕ) (hj : 1 ≤ j) :
    ∑ x ∈ Finset.Icc (j + 1) (2 * j), x = j * (3 * j + 1) / 2 := by
  have h1 : ∑ x ∈ Finset.Icc (j + 1) (2 * j), x = ∑ k ∈ Finset.range j, (j + 1 + k) := by
    have hinj : Finset.Icc (j + 1) (2 * j) = (Finset.range j).image (fun k ↦ j + 1 + k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx; exact ⟨x - (j + 1), by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hinj, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_id, Finset.sum_range_id]
  obtain ⟨m, hm⟩ : 2 ∣ j * (j - 1) := by
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k * (2 * k - 1), ?_⟩
      cases k with
      | zero => simp
      | succ k =>
        rw [(by omega : (k + 1 + (k + 1)) - 1 = 2 * k + 1),
          (by omega : 2 * (k + 1) - 1 = 2 * k + 1)]
        ring
    · exact ⟨(2 * k + 1) * k, by rw [(by omega : 2 * k + 1 - 1 = 2 * k)]; ring⟩
  rw [hm, Nat.mul_div_right _ (by omega)]
  have hmul : j * (3 * j + 1) = 2 * (j * (j + 1) + m) := by
    cases j with
    | zero => omega
    | succ j =>
      have hm' : (j + 1) * j = 2 * m := by simpa [Nat.succ_sub_one] using hm
      calc
        (j + 1) * (3 * (j + 1) + 1) = 2 * ((j + 1) * (j + 2)) + (j + 1) * j := by ring
        _ = 2 * ((j + 1) * (j + 2)) + 2 * m := by rw [hm']
        _ = 2 * ((j + 1) * (j + 2) + m) := by ring
  rw [hmul, Nat.mul_div_right _ (by omega)]

private lemma sum_exact_franklin_eval {R : Type*} [CommRing R] (q : R) (N : ℕ) (hN : 1 ≤ N) :
    (∑ A ∈ strictSubsetsExact N, (-1 : R) ^ A.card * q ^ (∑ x ∈ A, x)) =
      if N % 3 = 2 then
        let j := (N + 1) / 3
        (-1 : R) ^ j * q ^ (j * (3 * j - 1) / 2)
      else if N % 3 = 0 then
        let j := N / 3
        (-1 : R) ^ j * q ^ (j * (3 * j + 1) / 2)
      else 0 := by
  classical
  let f : Finset ℕ → R := fun A ↦ (-1 : R) ^ A.card * q ^ (∑ x ∈ A, x)
  have hsplit := Finset.sum_filter_add_sum_filter_not (strictSubsetsExact N) isPentExc f
  have hcancel :
      (∑ A ∈ (strictSubsetsExact N).filter (fun A ↦ ¬ isPentExc A), f A) = 0 := by
    apply Finset.sum_involution (fun A _ ↦ franklinMap A)
    · intro A hA
      rw [Finset.mem_filter] at hA
      obtain ⟨_, hsumB, _, _, hcard⟩ := franklinMap_props hA.1 hA.2
      dsimp only [f]
      rw [hsumB]
      rcases hcard with hc | hc
      · rw [hc]
        cases hcc : A.card with
        | zero =>
          have := Finset.card_pos.mpr (mem_strictSubsetsExact_props hA.1).1
          omega
        | succ c =>
          simp only [Nat.add_sub_cancel, pow_succ]
          ring
      · rw [hc, pow_succ]
        ring
    · intro A hA _
      rw [Finset.mem_filter] at hA
      exact (franklinMap_props hA.1 hA.2).2.2.2.1
    · intro A hA
      rw [Finset.mem_filter] at hA ⊢
      obtain ⟨hB, _, hBB, hne, _⟩ := franklinMap_props hA.1 hA.2
      refine ⟨hB, fun hBexc ↦ ?_⟩
      have hfix : franklinMap (franklinMap A) = franklinMap A := by
        rw [franklinMap, dite_eq_left (mem_strictSubsetsExact_props hB).1, ite_eq_left hBexc]
      rw [hBB] at hfix
      exact hne hfix.symm
    · intro A hA
      rw [Finset.mem_filter] at hA
      exact (franklinMap_props hA.1 hA.2).2.2.1
  rw [← hsplit, hcancel, add_zero]
  have hmemA : ∀ j : ℕ, 1 ≤ j → N = 3 * j - 1 →
      Finset.Icc j (2 * j - 1) ∈ strictSubsetsExact N := fun j hj hNj ↦ by
    simp only [strictSubsetsExact, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx ↦ ?_, ⟨j, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩, ?_⟩
    · rw [Finset.mem_Icc] at hx ⊢; omega
    · rw [Icc_sup_id (by omega), Nat.card_Icc]; omega
  have hmemB : ∀ j : ℕ, 1 ≤ j → N = 3 * j →
      Finset.Icc (j + 1) (2 * j) ∈ strictSubsetsExact N := fun j hj hNj ↦ by
    simp only [strictSubsetsExact, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx ↦ ?_, ⟨j + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩, ?_⟩
    · rw [Finset.mem_Icc] at hx ⊢; omega
    · rw [Icc_sup_id (by omega), Nat.card_Icc]; omega
  rcases Nat.lt_trichotomy (N % 3) 1 with h0 | h1 | h2
  · have hmod : N % 3 = 0 := by omega
    rw [ite_eq_right (by omega : N % 3 ≠ 2), ite_eq_left hmod]
    let j := N / 3
    have hj : 1 ≤ j := by omega
    have hNj : N = 3 * j := by omega
    have hfilt : (strictSubsetsExact N).filter isPentExc = {Finset.Icc (j + 1) (2 * j)} := by
      ext A; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hA, hexc⟩
        rw [exact_exceptional_iff hA] at hexc
        rcases hexc with ⟨j', _, hNj', rfl⟩ | ⟨j', _, hNj', rfl⟩
        · omega
        · have : j' = j := by omega
          subst this; rfl
      · rintro rfl
        have hB := hmemB j hj hNj
        exact ⟨hB, (exact_exceptional_iff hB).mpr (Or.inr ⟨j, hj, hNj, rfl⟩)⟩
    rw [hfilt, Finset.sum_singleton]
    dsimp only [f]
    have hcard : (Finset.Icc (j + 1) (2 * j)).card = j := by rw [Nat.card_Icc]; omega
    rw [hcard, sum_Icc_typeB j hj]
  · rw [ite_eq_right (by omega : N % 3 ≠ 2), ite_eq_right (by omega : N % 3 ≠ 0)]
    have hfilt : (strictSubsetsExact N).filter isPentExc = ∅ := by
      ext A; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro hA hexc
      rw [exact_exceptional_iff hA] at hexc
      rcases hexc with ⟨j', hj', hNj', _⟩ | ⟨j', hj', hNj', _⟩ <;> omega
    rw [hfilt, Finset.sum_empty]
  · have hmod : N % 3 = 2 := by omega
    rw [ite_eq_left hmod]
    let j := (N + 1) / 3
    have hj : 1 ≤ j := by omega
    have hNj : N = 3 * j - 1 := by omega
    have hfilt : (strictSubsetsExact N).filter isPentExc = {Finset.Icc j (2 * j - 1)} := by
      ext A; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hA, hexc⟩
        rw [exact_exceptional_iff hA] at hexc
        rcases hexc with ⟨j', _, hNj', rfl⟩ | ⟨j', _, hNj', rfl⟩
        · have : j' = j := by omega
          subst this; rfl
        · omega
      · rintro rfl
        have hA := hmemA j hj hNj
        exact ⟨hA, (exact_exceptional_iff hA).mpr (Or.inl ⟨j, hj, hNj, rfl⟩)⟩
    rw [hfilt, Finset.sum_singleton]
    dsimp only [f]
    have hcard : (Finset.Icc j (2 * j - 1)).card = j := by rw [Nat.card_Icc]; omega
    rw [hcard, sum_Icc_typeA j hj]

/-- Schur's finite pentagonal identity at multiples of $3$:
$S_q(3 j) = (-1)^j q^{j(3j-1)/2}$. -/
theorem schurPentagonalSum_three_mul {R : Type*} [CommRing R] (q : R) (j : ℕ) :
    schurPentagonalSum q (3 * j) = (-1 : R) ^ j * q ^ (j * (3 * j - 1) / 2) := by
  cases j with
  | zero => simp [schurPentagonalSum]
  | succ j =>
    have heq : 3 * (j + 1) = (3 * j + 1) + 2 := by omega
    rw [heq, schurPentagonalSum_eq_sum_exact, sum_exact_franklin_eval q (3 * j + 2) (by omega)]
    rw [ite_eq_left (by omega : (3 * j + 2) % 3 = 2),
      (by omega : (3 * j + 2 + 1) / 3 = j + 1),
      (by omega : 3 * j + 1 + 2 - 1 = 3 * (j + 1) - 1)]

/-- Schur's finite pentagonal identity at $3 j + 1$:
$S_q(3 j + 1) = (-1)^j q^{j(3j+1)/2}$. -/
theorem schurPentagonalSum_three_mul_add_one {R : Type*} [CommRing R] (q : R) (j : ℕ) :
    schurPentagonalSum q (3 * j + 1) = (-1 : R) ^ j * q ^ (j * (3 * j + 1) / 2) := by
  cases j with
  | zero => simp [schurPentagonalSum]
  | succ j =>
    have heq : 3 * (j + 1) + 1 = (3 * j + 2) + 2 := by omega
    rw [heq, schurPentagonalSum_eq_sum_exact, sum_exact_franklin_eval q (3 * j + 3) (by omega)]
    rw [ite_eq_right (by omega : (3 * j + 3) % 3 ≠ 2),
      ite_eq_left (by omega : (3 * j + 3) % 3 = 0),
      (by omega : (3 * j + 3) / 3 = j + 1),
      (by omega : 3 * j + 2 + 2 = 3 * (j + 1) + 1)]

/-- Schur's finite pentagonal identity at $3 j + 2$:
$S_q(3 j + 2) = 0$. -/
theorem schurPentagonalSum_three_mul_add_two {R : Type*} [CommRing R] (q : R) (j : ℕ) :
    schurPentagonalSum q (3 * j + 2) = 0 := by
  rw [schurPentagonalSum_eq_sum_exact, sum_exact_franklin_eval q (3 * j + 1) (by omega)]
  rw [ite_eq_right (by omega : (3 * j + 1) % 3 ≠ 2),
    ite_eq_right (by omega : (3 * j + 1) % 3 ≠ 0)]

end SchurPentagonalIdentity

end Papers.arxiv_2512_12496
