module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allison Beemer, Jessalyn Bolkema, "SASH:
   Decoding Community Structure in Graphs", arXiv:2507.16583 (v1),
   https://arxiv.org/abs/2507.16583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16583.MinimumDiscrepancyLower

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Minimum Discrepancy of Community Codes

This module formalizes the matching upper bound and exact minimum BAC discrepancy formulas
for the community codes `C_{n,m}` of Beemer and Bolkema (`arXiv:2507.16583v1`, Section III,
`Theorem 3.9`, `Corollary 3.10`, `Theorem 3.11`, and `Example 3.12`) under standard Lean axioms.

## Main declarations

* `bacMinDiscrepancy_communityCode_le`,
  `bacMinDiscrepancy_communityCode_eq_of_three_mul_add_one_le`: matching upper bound and exact
  identity `δ_{p,q}(C_{n,m}) = min (m ^ 2) ((1 + γ_{p,q}) * m)` for `n ≥ 3 * m + 1`
  (`Theorem 3.9` and `Corollary 3.10`).
* `bacMinDiscrepancy_communityCode_eq_zero_of_lt_two_mul`,
  `bacMinDiscrepancy_communityCode_eq_of_between`, `bacMinDiscrepancy_communityCode_two_mul`,
  `bacMinDiscrepancy_communityCode_three_mul`: exact minimum discrepancy formulas in the
  sub-threshold (`n < 2 * m`) and intermediate (`2 * m ≤ n ≤ 3 * m`) regimes (`Theorem 3.11`).
* `bacDiscrepancyWeight_one_tenth_three_tenths_bounds`,
  `bacMinDiscrepancy_communityCode_sixteen_one`,
  `bacMinDiscrepancy_communityCode_sixteen_two`,
  `bacMinDiscrepancy_communityCode_sixteen_three`,
  `bacMinDiscrepancy_communityCode_sixteen_four`,
  `bacMinDiscrepancy_communityCode_sixteen_five`,
  `bacMinDiscrepancy_communityCode_sixteen_six`,
  `bacMinDiscrepancy_communityCode_sixteen_seven`,
  `bacMinDiscrepancy_communityCode_sixteen_eight`,
  `bacMinDiscrepancy_communityCode_sixteen_of_nine_le`,
  `example_3_12_unique_sq_min_of_two_le`, and numerical enclosures at `p = 1 / 10`, `q = 3 / 10`
  (`Example 3.12`).

## Source correspondence

* Section III (`Theorem 3.9`, `Corollary 3.10`):
  `bacMinDiscrepancy_communityCode_le`,
  `bacMinDiscrepancy_communityCode_eq_of_three_mul_add_one_le`.
* Section III (`Theorem 3.11`): `bacMinDiscrepancy_communityCode_eq_zero_of_lt_two_mul`,
  `bacMinDiscrepancy_communityCode_eq_of_between`, `bacMinDiscrepancy_communityCode_two_mul`,
  `bacMinDiscrepancy_communityCode_three_mul`.
* Section III (`Example 3.12`): exact formulas, uniqueness of `m = 2` for
  the `m ^ 2` regime, and numerical enclosures for `n = 16`, `p = 0.1`, `q = 0.3`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2507_16583/Errata.lean` for the
omitted `2 ≤ m` hypothesis at `n = 2m, 3m` in `Theorem 3.11`.
-/

public section

namespace Papers.arxiv_2507_16583

open Finset Function InformationTheory

/-! ### Theorem 3.9 and Corollary 3.10: Minimum discrepancy for `n ≥ 3 * m + 1` -/

private lemma bacMinDiscrepancy_communityCode_le_sq {p q : ℝ} {n m : ℕ}
    (hm : 1 ≤ m) (h3m : 3 * m ≤ n) :
    (communityCode n m).bacMinDiscrepancy p q ≤ (m : ℝ) ^ 2 := by
  let x := graphUpperEquiv n (clusterGraph (buildPartition (intervalTwoLabel (2 * m))))
  let y := graphUpperEquiv n (clusterGraph (buildPartition (intervalThreeLabel m m)))
  have hx : x ∈ communityCode n m :=
    intervalTwoLabel_mem_communityCode (by omega) (by omega) (by omega)
  have hy : y ∈ communityCode n m :=
    intervalThreeLabel_mem_communityCode le_rfl le_rfl (Or.inr (by omega)) (by omega)
  have hdisc : InformationTheory.bacDiscrepancy p q y x = (m : ℝ) ^ 2 := by
    have h := bacDiscrepancy_intervalThree_split (p := p) (q := q) (n := n) (a := m) (b := m)
      (by omega)
    rw [show m + m = 2 * m by omega] at h
    linarith [show (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 by ring]
  have hxy : x ≠ y := by
    intro heq; rw [heq, InformationTheory.bacDiscrepancy_self] at hdisc
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    nlinarith [hmpos]
  exact hdisc ▸ Set.bacMinDiscrepancy_le p q hx hy hxy

private lemma bacMinDiscrepancy_communityCode_le_shift {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) {n m a b : ℕ} (hm : 1 ≤ m) (ha : m ≤ a) (hb : m + 1 ≤ b)
    (hc : m ≤ n - (a + b)) (hab : a + b ≤ n) :
    (communityCode n m).bacMinDiscrepancy p q ≤
      InformationTheory.bacDiscrepancyWeight p q * (a : ℝ) + ((b - 1 : ℕ) : ℝ) := by
  let x := graphUpperEquiv n (clusterGraph (buildPartition (intervalThreeLabel a b)))
  let y := graphUpperEquiv n (clusterGraph (buildPartition (intervalThreeLabel (a + 1) (b - 1))))
  have hx : x ∈ communityCode n m :=
    intervalThreeLabel_mem_communityCode ha (by omega) (Or.inr hc) hab
  have hc' : m ≤ n - (a + 1 + (b - 1)) := by rw [show a + 1 + (b - 1) = a + b by omega]; exact hc
  have hy : y ∈ communityCode n m :=
    intervalThreeLabel_mem_communityCode (by omega) (by omega) (Or.inr hc') (by omega)
  have hdisc : InformationTheory.bacDiscrepancy p q y x =
      InformationTheory.bacDiscrepancyWeight p q * (a : ℝ) + ((b - 1 : ℕ) : ℝ) :=
    bacDiscrepancy_intervalThree_shift (by omega) hab
  have hxy : x ≠ y := by
    intro heq; rw [heq, InformationTheory.bacDiscrepancy_self] at hdisc
    have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 (by omega)
    have hw : 1 ≤ InformationTheory.bacDiscrepancyWeight p q :=
      InformationTheory.one_le_bacDiscrepancyWeight hp hpq hpq1
    have hb0 : (0 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [hapos, hw, hb0]
  exact hdisc ▸ Set.bacMinDiscrepancy_le p q hx hy hxy

private lemma bacMinDiscrepancy_communityCode_le_swap {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) {n m : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ n)
    (hc : 2 * m = n ∨ m ≤ n - 2 * m) :
    (communityCode n m).bacMinDiscrepancy p q ≤
      2 * ((m - 1 : ℕ) : ℝ) * (1 + InformationTheory.bacDiscrepancyWeight p q) := by
  classical
  let x := graphUpperEquiv n (clusterGraph (buildPartition (intervalThreeLabel m m)))
  let y := graphUpperEquiv n (clusterGraph (buildPartition (swapTwoLabel m)))
  have h2mn : m + m ≤ n := by linarith
  have hx : x ∈ communityCode n m :=
    intervalThreeLabel_mem_communityCode le_rfl le_rfl (by rw [← two_mul]; exact hc) h2mn
  have hy : y ∈ communityCode n m := swapTwoLabel_mem_communityCode hm h2m hc
  have hdisc : InformationTheory.bacDiscrepancy p q y x =
      2 * ((m - 1 : ℕ) : ℝ) * (1 + InformationTheory.bacDiscrepancyWeight p q) :=
    bacDiscrepancy_swapTwo hm h2m
  have hxy : x ≠ y := by
    intro heq; rw [heq, InformationTheory.bacDiscrepancy_self] at hdisc
    have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hw : 1 ≤ InformationTheory.bacDiscrepancyWeight p q :=
      InformationTheory.one_le_bacDiscrepancyWeight hp hpq hpq1
    nlinarith [hm1, hw]
  exact hdisc ▸ Set.bacMinDiscrepancy_le p q hx hy hxy

/-- Upper bound on the minimum BAC discrepancy of `C_{n,m}` when `n ≥ 3 * m + 1`
(`Theorem 3.9`). -/
theorem bacMinDiscrepancy_communityCode_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) {n m : ℕ} (hm : 1 ≤ m) (hn : 3 * m + 1 ≤ n) :
    (communityCode n m).bacMinDiscrepancy p q ≤
      min ((m : ℝ) ^ 2) ((1 + InformationTheory.bacDiscrepancyWeight p q) * (m : ℝ)) := by
  refine le_min (bacMinDiscrepancy_communityCode_le_sq hm (by omega)) ?_
  have h := bacMinDiscrepancy_communityCode_le_shift hp hpq hpq1 hm (n := n) (a := m)
    (b := m + 1) le_rfl le_rfl (by omega) (by omega)
  rw [show m + 1 - 1 = m by omega] at h; linarith

/-- Exact minimum BAC discrepancy of `C_{n,m}` for `n ≥ 3 * m + 1` (`Corollary 3.10`). -/
theorem bacMinDiscrepancy_communityCode_eq_of_three_mul_add_one_le {p q : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) (hpq1 : p + q < 1) {n m : ℕ} (hm : 1 ≤ m) (hn : 3 * m + 1 ≤ n) :
    (communityCode n m).bacMinDiscrepancy p q =
      min ((m : ℝ) ^ 2) ((1 + InformationTheory.bacDiscrepancyWeight p q) * (m : ℝ)) :=
  le_antisymm (bacMinDiscrepancy_communityCode_le hp hpq hpq1 hm hn)
    (bacMinDiscrepancy_communityCode_ge hp hpq hpq1 hm (by omega))

/-! ### Theorem 3.11: Exact minimum discrepancy for `n < 2 * m` and `2 * m ≤ n ≤ 3 * m` -/

/-- When `1 ≤ m ≤ n < 2 * m`, `C_{n,m}` contains only the complete graph codeword, so its
minimum BAC discrepancy is `0`. -/
theorem bacMinDiscrepancy_communityCode_eq_zero_of_lt_two_mul {p q : ℝ} {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hn : n < 2 * m) :
    (communityCode n m).bacMinDiscrepancy p q = 0 := by
  rw [communityCode_eq_singleton_one hm hmn hn, Set.bacMinDiscrepancy_singleton]

private lemma single_part_discrepancy_ge {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) {n m : ℕ} (_hm : 1 ≤ m)
    {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    (hP : ∀ A ∈ P.parts, m ≤ A.card) (hQ : ∀ B ∈ Q.parts, m ≤ B.card)
    (hPQ : P ≠ Q) (h1 : P.parts.card = 1 ∨ Q.parts.card = 1) :
    (m : ℝ) * ((n - m : ℕ) : ℝ) ≤
      InformationTheory.bacDiscrepancy p q (graphUpperEquiv n (clusterGraph Q))
        (graphUpperEquiv n (clusterGraph P)) := by
  set γ := InformationTheory.bacDiscrepancyWeight p q
  have hγ : 1 ≤ γ := InformationTheory.one_le_bacDiscrepancyWeight hp hpq hpq1
  have hsingle : ∀ (R S : Finpartition (Finset.univ : Finset (Fin n))),
      (∀ B ∈ S.parts, m ≤ B.card) → R ≠ S → R.parts.card = 1 →
      m * (n - m) ≤
        InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv n (clusterGraph S))
          (graphUpperEquiv n (clusterGraph R)) := by
    intro R S hS hRS hR1
    obtain ⟨U, hU⟩ := Finset.card_eq_one.1 hR1
    have hUuniv : U = Finset.univ := by
      have hs := R.sup_parts; rw [hU, Finset.sup_singleton, id_eq] at hs; exact hs
    have hS2 : 2 ≤ S.parts.card := by
      have huniv_ne : (Finset.univ : Finset (Fin n)) ≠ ⊥ := by
        rw [← hUuniv]; exact R.ne_bot (hU ▸ mem_singleton_self U)
      have hpos := Finset.card_pos.2 (S.parts_nonempty huniv_ne)
      by_contra hlt
      obtain ⟨V, hV⟩ := Finset.card_eq_one.1 (by omega : S.parts.card = 1)
      have hVuniv : V = Finset.univ := by
        have hs := S.sup_parts; rw [hV, Finset.sup_singleton, id_eq] at hs; exact hs
      exact hRS (Finpartition.ext (by rw [hU, hV, hUuniv, hVuniv]))
    obtain ⟨B, hB⟩ := Finset.card_pos.1 (by omega : 0 < S.parts.card)
    have hBm := hS B hB
    obtain ⟨B', hB'⟩ := Finset.card_pos.1
      (by rw [Finset.card_erase_of_mem hB]; omega : 1 ≤ (S.parts.erase B).card)
    have hB'm := hS B' (Finset.mem_of_mem_erase hB')
    have hB'_le : B'.card ≤ n - B.card := by
      have hdisj : Disjoint B B' :=
        S.disjoint hB (Finset.mem_of_mem_erase hB') (Finset.ne_of_mem_erase hB').symm
      have hle : (B ∪ B').card ≤ n := by simpa using Finset.card_le_univ (B ∪ B')
      rw [Finset.card_union_of_disjoint hdisj] at hle; omega
    have hp0 := mismatch_zero_one_ge_piece (P := R) (Q := S) (hU ▸ mem_singleton_self U) hB
    rw [hUuniv, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hp0
    have hBn : B.card ≤ n := by simpa using Finset.card_le_univ B
    have hB_le_nm : B.card ≤ n - m := by omega
    have hprod : m * (n - m) ≤ B.card * (n - B.card) := by
      have hstep : (B.card - m) * m ≤ (B.card - m) * (n - B.card) :=
        Nat.mul_le_mul_left (B.card - m) (by omega)
      calc m * (n - m) = m * (n - B.card) + (B.card - m) * m := by
            rw [Nat.mul_comm (B.card - m) m, ← Nat.mul_add,
              show n - B.card + (B.card - m) = n - m by omega]
        _ ≤ m * (n - B.card) + (B.card - m) * (n - B.card) := Nat.add_le_add_left hstep _
        _ = B.card * (n - B.card) := by
            rw [← Nat.add_mul, show m + (B.card - m) = B.card by omega]
    exact hprod.trans hp0
  rw [InformationTheory.bacDiscrepancy_def]
  change γ * (InformationTheory.bacMismatchCount 1 0 _ _ : ℝ) +
    (InformationTheory.bacMismatchCount 0 1 _ _ : ℝ) ≥ _
  rcases h1 with hP1 | hQ1
  · have hgeR : (m : ℝ) * ((n - m : ℕ) : ℝ) ≤
        (InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv n (clusterGraph Q))
          (graphUpperEquiv n (clusterGraph P)) : ℝ) := by exact_mod_cast hsingle P Q hQ hPQ hP1
    have hd10 : (0 : ℝ) ≤ (InformationTheory.bacMismatchCount 1 0
        (graphUpperEquiv n (clusterGraph Q)) (graphUpperEquiv n (clusterGraph P)) : ℝ) :=
      Nat.cast_nonneg _
    nlinarith [hγ, hd10, hgeR]
  · rw [InformationTheory.bacMismatchCount_comm 1 0]
    have hgeR : (m : ℝ) * ((n - m : ℕ) : ℝ) ≤
        (InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv n (clusterGraph P))
          (graphUpperEquiv n (clusterGraph Q)) : ℝ) := by
      exact_mod_cast hsingle Q P hP hPQ.symm hQ1
    have hd01 : (0 : ℝ) ≤ (InformationTheory.bacMismatchCount 0 1
        (graphUpperEquiv n (clusterGraph P)) (graphUpperEquiv n (clusterGraph Q)) : ℝ) :=
      Nat.cast_nonneg _
    nlinarith [hγ, hd01, hgeR]

private lemma two_by_two_inter_matrix {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))} (hPQ : P ≠ Q)
    (hP2 : P.parts.card = 2) (hQ2 : Q.parts.card = 2) :
    ∃ A₁ A₂ B₁ B₂ : Finset (Fin n),
      A₁ ∈ P.parts ∧ A₂ ∈ P.parts ∧ B₁ ∈ Q.parts ∧ B₂ ∈ Q.parts ∧
      A₁.card + A₂.card = n ∧ B₁.card + B₂.card = n ∧
      (A₁ ∩ B₁).card + (A₁ ∩ B₂).card = A₁.card ∧
      (A₂ ∩ B₁).card + (A₂ ∩ B₂).card = A₂.card ∧
      (A₁ ∩ B₁).card + (A₂ ∩ B₁).card = B₁.card ∧
      (A₁ ∩ B₂).card + (A₂ ∩ B₂).card = B₂.card ∧
      ¬(((A₁ ∩ B₁).card = 0 ∧ (A₂ ∩ B₂).card = 0) ∨
        ((A₁ ∩ B₂).card = 0 ∧ (A₂ ∩ B₁).card = 0)) ∧
      InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv n (clusterGraph Q))
        (graphUpperEquiv n (clusterGraph P)) =
          (A₁ ∩ B₁).card * (A₁ ∩ B₂).card + (A₂ ∩ B₁).card * (A₂ ∩ B₂).card ∧
      InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv n (clusterGraph Q))
        (graphUpperEquiv n (clusterGraph P)) =
          (A₁ ∩ B₁).card * (A₂ ∩ B₁).card + (A₁ ∩ B₂).card * (A₂ ∩ B₂).card := by
  obtain ⟨A₁, A₂, hA12, hPparts⟩ := Finset.card_eq_two.1 hP2
  obtain ⟨B₁, B₂, hB12, hQparts⟩ := Finset.card_eq_two.1 hQ2
  have hA₁ : A₁ ∈ P.parts := by simp [hPparts]
  have hA₂ : A₂ ∈ P.parts := by simp [hPparts]
  have hB₁ : B₁ ∈ Q.parts := by simp [hQparts]
  have hB₂ : B₂ ∈ Q.parts := by simp [hQparts]
  have hA_sum : A₁.card + A₂.card = n := by
    have hs := P.sum_card_parts
    rw [hPparts, Finset.sum_pair hA12, Finset.card_univ, Fintype.card_fin] at hs; exact hs
  have hB_sum : B₁.card + B₂.card = n := by
    have hs := Q.sum_card_parts
    rw [hQparts, Finset.sum_pair hB12, Finset.card_univ, Fintype.card_fin] at hs; exact hs
  have hunivP : Finset.univ ⊆ A₁ ∪ A₂ := by
    have hs := P.biUnion_parts; rw [hPparts] at hs; simpa using hs.symm.subset
  have hunivQ : Finset.univ ⊆ B₁ ∪ B₂ := by
    have hs := Q.biUnion_parts; rw [hQparts] at hs; simpa using hs.symm.subset
  have hA₁_d : (A₁ ∩ B₁).card + (A₁ ∩ B₂).card = A₁.card :=
    card_inter_pair_eq (Q.disjoint hB₁ hB₂ hB12) (Finset.subset_univ A₁ |>.trans hunivQ)
  have hA₂_d : (A₂ ∩ B₁).card + (A₂ ∩ B₂).card = A₂.card :=
    card_inter_pair_eq (Q.disjoint hB₁ hB₂ hB12) (Finset.subset_univ A₂ |>.trans hunivQ)
  have hB₁_d : (A₁ ∩ B₁).card + (A₂ ∩ B₁).card = B₁.card := by
    rw [Finset.inter_comm A₁ B₁, Finset.inter_comm A₂ B₁]
    exact card_inter_pair_eq (P.disjoint hA₁ hA₂ hA12) (Finset.subset_univ B₁ |>.trans hunivP)
  have hB₂_d : (A₁ ∩ B₂).card + (A₂ ∩ B₂).card = B₂.card := by
    rw [Finset.inter_comm A₁ B₂, Finset.inter_comm A₂ B₂]
    exact card_inter_pair_eq (P.disjoint hA₁ hA₂ hA12) (Finset.subset_univ B₂ |>.trans hunivP)
  refine ⟨A₁, A₂, B₁, B₂, hA₁, hA₂, hB₁, hB₂, hA_sum, hB_sum,
    hA₁_d, hA₂_d, hB₁_d, hB₂_d, ?_, ?_, ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hPQ (eq_of_two_parts_inter_zero hPparts hQparts hA12 hB12 h1 h2)
    · exact hPQ (eq_of_two_parts_inter_zero hPparts (by rw [hQparts, Finset.pair_comm])
        hA12 hB12.symm h1 h2)
  · have h2 := two_mul_bacMismatchCount_zero_one_clusterGraph P Q
    rw [hPparts, Finset.sum_pair hA12, hQparts, Finset.sum_pair hB12, Finset.sum_pair hB12,
      show A₁.card - (A₁ ∩ B₁).card = (A₁ ∩ B₂).card by omega,
      show A₁.card - (A₁ ∩ B₂).card = (A₁ ∩ B₁).card by omega,
      show A₂.card - (A₂ ∩ B₁).card = (A₂ ∩ B₂).card by omega,
      show A₂.card - (A₂ ∩ B₂).card = (A₂ ∩ B₁).card by omega,
      mul_comm (A₁ ∩ B₂).card (A₁ ∩ B₁).card,
      mul_comm (A₂ ∩ B₂).card (A₂ ∩ B₁).card] at h2
    omega
  · have h2 := two_mul_bacMismatchCount_one_zero_clusterGraph P Q
    rw [hQparts, Finset.sum_pair hB12, hPparts, Finset.sum_pair hA12, Finset.sum_pair hA12,
      show B₁.card - (A₁ ∩ B₁).card = (A₂ ∩ B₁).card by omega,
      show B₁.card - (A₂ ∩ B₁).card = (A₁ ∩ B₁).card by omega,
      show B₂.card - (A₁ ∩ B₂).card = (A₂ ∩ B₂).card by omega,
      show B₂.card - (A₂ ∩ B₂).card = (A₁ ∩ B₂).card by omega,
      mul_comm (A₂ ∩ B₁).card (A₁ ∩ B₁).card,
      mul_comm (A₂ ∩ B₂).card (A₁ ∩ B₂).card] at h2
    omega

private lemma two_by_two_real_bound {γ d10 d01 : ℝ} {n m c a b : ℕ}
    (hγ : 1 ≤ γ) (hcm : m ≤ c) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hcab : c + a + b = n)
    (hab_le : ((a * b : ℕ) : ℝ) ≤ d01) (hc_le : (c : ℝ) ≤ d10) :
    (n : ℝ) - (m : ℝ) - 1 + γ * (m : ℝ) ≤ γ * d10 + d01 := by
  have hcmR : (m : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcm
  have hsub1 : a + b - 1 ≤ a * b := by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha1
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb1
    calc a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
      _ ≤ a' + b' + 1 + a' * b' := Nat.le_add_right _ _
      _ = (a' + 1) * (b' + 1) := by ring
  have hnat : n - m - 1 ≤ (c - m) + a * b := by omega
  have hreal : (n : ℝ) - (m : ℝ) - 1 ≤ (c : ℝ) - (m : ℝ) + ((a * b : ℕ) : ℝ) := by
    have h : ((n - m - 1 : ℕ) : ℝ) ≤ ((c - m + a * b : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one,
      Nat.cast_add, Nat.cast_sub hcm] at h
    exact h
  have hcm_nonneg : (0 : ℝ) ≤ (c : ℝ) - (m : ℝ) := by linarith
  have hγ_cm : (c : ℝ) - (m : ℝ) ≤ γ * ((c : ℝ) - (m : ℝ)) := by nlinarith
  have hγ_c : γ * (c : ℝ) ≤ γ * d10 := mul_le_mul_of_nonneg_left hc_le (by linarith)
  linarith

private lemma two_by_two_discrepancy_ge {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) {n m : ℕ} (hm : 1 ≤ m) (_hn : 2 * m < n)
    {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    (hP : ∀ A ∈ P.parts, m ≤ A.card) (hQ : ∀ B ∈ Q.parts, m ≤ B.card)
    (hPQ : P ≠ Q) (hP2 : P.parts.card = 2) (hQ2 : Q.parts.card = 2) :
    ((n : ℝ) - (m : ℝ) - 1) + InformationTheory.bacDiscrepancyWeight p q * (m : ℝ) ≤
      InformationTheory.bacDiscrepancy p q (graphUpperEquiv n (clusterGraph Q))
        (graphUpperEquiv n (clusterGraph P)) := by
  have hγ : 1 ≤ InformationTheory.bacDiscrepancyWeight p q :=
    InformationTheory.one_le_bacDiscrepancyWeight hp hpq hpq1
  obtain ⟨A₁, A₂, B₁, B₂, hA₁, hA₂, hB₁, hB₂, hA_sum, hB_sum,
    hA₁_d, hA₂_d, hB₁_d, hB₂_d, hnot_eq, hd01_eq, hd10_eq⟩ :=
    two_by_two_inter_matrix hPQ hP2 hQ2
  have hA₁m := hP A₁ hA₁; have hA₂m := hP A₂ hA₂
  have hB₁m := hQ B₁ hB₁; have hB₂m := hQ B₂ hB₂
  set x₁ := (A₁ ∩ B₁).card; set x₂ := (A₁ ∩ B₂).card
  set y₁ := (A₂ ∩ B₁).card; set y₂ := (A₂ ∩ B₂).card
  change x₁ + x₂ = A₁.card at hA₁_d; change y₁ + y₂ = A₂.card at hA₂_d
  change x₁ + y₁ = B₁.card at hB₁_d; change x₂ + y₂ = B₂.card at hB₂_d
  set d01 := InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv n (clusterGraph Q))
    (graphUpperEquiv n (clusterGraph P))
  set d10 := InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv n (clusterGraph Q))
    (graphUpperEquiv n (clusterGraph P))
  change d01 = x₁ * x₂ + y₁ * y₂ at hd01_eq
  change d10 = x₁ * y₁ + x₂ * y₂ at hd10_eq
  have hex : ∃ c a b : ℕ, m ≤ c ∧ 1 ≤ a ∧ 1 ≤ b ∧ c + a + b = n ∧ a * b ≤ d01 ∧ c ≤ d10 := by
    by_cases hx1 : x₁ = 0
    · have h10 := Nat.le_mul_of_pos_right x₂ (by omega : 0 < y₂)
      exact ⟨x₂, y₂, y₁, by omega, by omega, by omega, by omega,
        by rw [mul_comm]; omega, by omega⟩
    · by_cases hy2 : y₂ = 0
      · have h10 := Nat.le_mul_of_pos_left y₁ (by omega : 0 < x₁)
        exact ⟨y₁, x₁, x₂, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · by_cases hx2 : x₂ = 0
        · have h10 := Nat.le_mul_of_pos_right x₁ (by omega : 0 < y₁)
          exact ⟨x₁, y₁, y₂, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · by_cases hy1 : y₁ = 0
          · have h10 := Nat.le_mul_of_pos_left y₂ (by omega : 0 < x₂)
            exact ⟨y₂, x₂, x₁, by omega, by omega, by omega, by omega,
              by rw [mul_comm]; omega, by omega⟩
          · have h10a := Nat.le_mul_of_pos_right x₁ (by omega : 0 < y₁)
            have h10b := Nat.le_mul_of_pos_right x₂ (by omega : 0 < y₂)
            exact ⟨x₁ + x₂, y₁, y₂, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨c, a, b, hcm, ha1, hb1, hcab, hab_le, hc_le⟩ := hex
  rw [InformationTheory.bacDiscrepancy_def]
  exact two_by_two_real_bound hγ hcm ha1 hb1 hcab
    (by exact_mod_cast hab_le) (by exact_mod_cast hc_le)

private lemma bacMinDiscrepancy_communityCode_le_intervalTwo_shift {p q : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) (hpq1 : p + q < 1) {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m + 1 ≤ n) :
    (communityCode n m).bacMinDiscrepancy p q ≤
      ((n - m - 1 : ℕ) : ℝ) + InformationTheory.bacDiscrepancyWeight p q * (m : ℝ) := by
  let x := graphUpperEquiv n (clusterGraph (buildPartition (intervalTwoLabel m)))
  let y := graphUpperEquiv n (clusterGraph (buildPartition (intervalTwoLabel (m + 1))))
  have hx : x ∈ communityCode n m :=
    intervalTwoLabel_mem_communityCode le_rfl (by omega) (by omega)
  have hy : y ∈ communityCode n m :=
    intervalTwoLabel_mem_communityCode (by omega) (by omega) (by omega)
  have hdisc : InformationTheory.bacDiscrepancy p q y x =
      ((n - m - 1 : ℕ) : ℝ) + InformationTheory.bacDiscrepancyWeight p q * (m : ℝ) :=
    bacDiscrepancy_intervalTwo_shift (by omega)
  have hxy : x ≠ y := by
    intro heq; rw [heq, InformationTheory.bacDiscrepancy_self] at hdisc
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hw := InformationTheory.one_le_bacDiscrepancyWeight hp hpq hpq1
    have h0 : (0 : ℝ) ≤ ((n - m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [hmpos, hw, h0]
  exact hdisc ▸ Set.bacMinDiscrepancy_le p q hx hy hxy

private lemma bacMinDiscrepancy_communityCode_le_intervalTwo_all {p q : ℝ} {n m : ℕ}
    (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    (communityCode n m).bacMinDiscrepancy p q ≤ (m : ℝ) * ((n - m : ℕ) : ℝ) := by
  let x := graphUpperEquiv n (clusterGraph (buildPartition (fun _ : Fin n ↦ 0)))
  let y := graphUpperEquiv n (clusterGraph (buildPartition (intervalTwoLabel m)))
  have hx : x ∈ communityCode n m := by
    refine buildPartition_mem_communityCode _ fun _ ↦ ?_
    have hsub : (Finset.univ.filter fun _ : Fin n ↦ (0 : ℕ) = 0) = Finset.univ := by ext i; simp
    rw [hsub, Finset.card_univ, Fintype.card_fin]; omega
  have hy : y ∈ communityCode n m :=
    intervalTwoLabel_mem_communityCode le_rfl (by omega) (by omega)
  have hdisc : InformationTheory.bacDiscrepancy p q y x = (m : ℝ) * ((n - m : ℕ) : ℝ) :=
    bacDiscrepancy_intervalTwo_all (by omega)
  have hxy : x ≠ y := by
    intro heq; rw [heq, InformationTheory.bacDiscrepancy_self] at hdisc
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hnm : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    nlinarith [hmpos, hnm]
  exact hdisc ▸ Set.bacMinDiscrepancy_le p q hx hy hxy

private lemma one_le_parts_card {n : ℕ} (hn : 1 ≤ n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : 1 ≤ P.parts.card := by
  have huniv : (Finset.univ : Finset (Fin n)) ≠ ⊥ := by
    intro h; have := congrArg Finset.card h; simp at this; omega
  exact Finset.card_pos.2 (P.parts_nonempty huniv)

private lemma part_card_eq_m_of_three {m : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin (3 * m)))}
    (hP : ∀ A ∈ P.parts, m ≤ A.card) (hP3 : P.parts.card = 3) {A : Finset (Fin (3 * m))}
    (hA : A ∈ P.parts) : A.card = m := by
  have hs := P.sum_card_parts
  rw [Finset.card_univ, Fintype.card_fin, ← Finset.add_sum_erase _ _ hA] at hs
  have herase : (P.parts.erase A).card = 2 := by rw [Finset.card_erase_of_mem hA, hP3]
  have hrest : 2 * m ≤ ∑ A' ∈ P.parts.erase A, A'.card := by
    calc 2 * m = ∑ _ ∈ P.parts.erase A, m := by rw [Finset.sum_const, herase, smul_eq_mul]
      _ ≤ ∑ A' ∈ P.parts.erase A, A'.card :=
        Finset.sum_le_sum fun A' hA' ↦ hP A' (Finset.mem_of_mem_erase hA')
  have := hP A hA; omega

/-- Exact minimum BAC discrepancy of `C_{n,m}` for `2 * m < n < 3 * m` (`Theorem 3.11`). -/
theorem bacMinDiscrepancy_communityCode_eq_of_between {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) {n m : ℕ} (hm : 1 ≤ m) (hlo : 2 * m < n) (hhi : n < 3 * m) :
    (communityCode n m).bacMinDiscrepancy p q =
      min (((n : ℝ) - (m : ℝ) - 1) + InformationTheory.bacDiscrepancyWeight p q * (m : ℝ))
        ((m : ℝ) * ((n : ℝ) - (m : ℝ))) := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · have h := bacMinDiscrepancy_communityCode_le_intervalTwo_shift hp hpq hpq1 hm (n := n)
        (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at h
      exact h
    · have h := bacMinDiscrepancy_communityCode_le_intervalTwo_all (p := p) (q := q) (n := n) hm
        (by omega)
      rw [Nat.cast_sub (by omega)] at h
      exact h
  · refine le_bacMinDiscrepancy_communityCode_of_partition
      (communityCode_nontrivial hm (by omega)) fun P Q hP hQ hPQ ↦ ?_
    have hP3 := parts_card_lt_of_lt_mul hhi hP; have hQ3 := parts_card_lt_of_lt_mul hhi hQ
    have hPpos := one_le_parts_card (by omega) P; have hQpos := one_le_parts_card (by omega) Q
    by_cases h1 : P.parts.card = 1 ∨ Q.parts.card = 1
    · have hs := single_part_discrepancy_ge hp hpq hpq1 hm hP hQ hPQ h1
      rw [Nat.cast_sub (by omega)] at hs
      exact (min_le_right _ _).trans hs
    · exact (min_le_left _ _).trans
        (two_by_two_discrepancy_ge hp hpq hpq1 hm hlo hP hQ hPQ (by omega) (by omega))

/-- Exact minimum BAC discrepancy of `C_{2m, m}` for `m ≥ 2` (`Theorem 3.11`). -/
theorem bacMinDiscrepancy_communityCode_two_mul {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) {m : ℕ} (hm : 2 ≤ m) :
    (communityCode (2 * m) m).bacMinDiscrepancy p q =
      min (2 * ((m : ℝ) - 1) * (1 + InformationTheory.bacDiscrepancyWeight p q))
        ((m : ℝ) ^ 2) := by
  have hγ := InformationTheory.one_le_bacDiscrepancyWeight hp hpq hpq1
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · have h := bacMinDiscrepancy_communityCode_le_swap hp hpq hpq1 hm le_rfl (Or.inl rfl)
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h
      exact h
    · have h := bacMinDiscrepancy_communityCode_le_intervalTwo_all (p := p) (q := q) (n := 2 * m)
        (m := m) (by omega) le_rfl
      rw [show 2 * m - m = m by omega] at h
      exact h.trans_eq (by ring)
  · refine le_bacMinDiscrepancy_communityCode_of_partition
      (communityCode_nontrivial (by omega) le_rfl) fun P Q hP hQ hPQ ↦ ?_
    have hP3 := parts_card_lt_of_lt_mul (show 2 * m < 3 * m by omega) hP
    have hQ3 := parts_card_lt_of_lt_mul (show 2 * m < 3 * m by omega) hQ
    have hPpos := one_le_parts_card (by omega) P; have hQpos := one_le_parts_card (by omega) Q
    by_cases h1 : P.parts.card = 1 ∨ Q.parts.card = 1
    · have hs := single_part_discrepancy_ge hp hpq hpq1 (by omega) hP hQ hPQ h1
      rw [show 2 * m - m = m by omega] at hs
      exact (min_le_right _ _).trans (by linarith [show (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 by ring])
    · obtain ⟨A₁, A₂, B₁, B₂, hA₁, hA₂, hB₁, hB₂, hA_sum, hB_sum,
        hA₁_d, hA₂_d, hB₁_d, hB₂_d, hnot_eq, hd01_eq, hd10_eq⟩ :=
        two_by_two_inter_matrix hPQ (by omega) (by omega)
      have hA₁m := hP A₁ hA₁; have hA₂m := hP A₂ hA₂
      have hB₁m := hQ B₁ hB₁; have hB₂m := hQ B₂ hB₂
      set x₁ := (A₁ ∩ B₁).card; set x₂ := (A₁ ∩ B₂).card
      set y₁ := (A₂ ∩ B₁).card; set y₂ := (A₂ ∩ B₂).card
      have hprod := nat_m_sub_one_le_mul_sub (show 1 ≤ x₁ by omega) (show x₁ ≤ m - 1 by omega)
      have hd01R : 2 * ((m : ℝ) - 1) ≤
          (InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv (2 * m) (clusterGraph Q))
            (graphUpperEquiv (2 * m) (clusterGraph P)) : ℝ) := by
        have hnat : 2 * ((m - 1 : ℕ) : ℝ) ≤
            (InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv (2 * m) (clusterGraph Q))
              (graphUpperEquiv (2 * m) (clusterGraph P)) : ℝ) := by
          exact_mod_cast (show 2 * (m - 1) ≤ _ by
            rw [hd01_eq, show x₂ = m - x₁ by omega, show y₁ = m - x₁ by omega,
              show y₂ = x₁ by omega, mul_comm (m - x₁) x₁]; omega)
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at hnat
      have hd10R : 2 * ((m : ℝ) - 1) ≤
          (InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv (2 * m) (clusterGraph Q))
            (graphUpperEquiv (2 * m) (clusterGraph P)) : ℝ) := by
        have hnat : 2 * ((m - 1 : ℕ) : ℝ) ≤
            (InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv (2 * m) (clusterGraph Q))
              (graphUpperEquiv (2 * m) (clusterGraph P)) : ℝ) := by
          exact_mod_cast (show 2 * (m - 1) ≤ _ by
            rw [hd10_eq, show x₂ = m - x₁ by omega, show y₁ = m - x₁ by omega,
              show y₂ = x₁ by omega, mul_comm (m - x₁) x₁]; omega)
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at hnat
      rw [InformationTheory.bacDiscrepancy_def]
      refine (min_le_left _ _).trans ?_
      have hmul : InformationTheory.bacDiscrepancyWeight p q * (2 * ((m : ℝ) - 1)) ≤
          InformationTheory.bacDiscrepancyWeight p q *
            (InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv (2 * m) (clusterGraph Q))
              (graphUpperEquiv (2 * m) (clusterGraph P)) : ℝ) :=
        mul_le_mul_of_nonneg_left hd10R (by linarith)
      linarith

private lemma three_part_mismatch_zero_one_ge {m : ℕ} (hm : 2 ≤ m)
    {P Q : Finpartition (Finset.univ : Finset (Fin (3 * m)))}
    (hP : ∀ A ∈ P.parts, m ≤ A.card) (hQ : ∀ B ∈ Q.parts, m ≤ B.card)
    (hPQ : P ≠ Q) (hP3 : P.parts.card = 3) (hQ3 : Q.parts.card = 3) :
    2 * (m - 1) ≤
      InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv (3 * m) (clusterGraph Q))
        (graphUpperEquiv (3 * m) (clusterGraph P)) := by
  have hmem_Q : ∀ A ∈ P.parts,
      (∀ B ∈ Q.parts, 1 ≤ (A ∩ B).card → m ≤ (A ∩ B).card) → A ∈ Q.parts := by
    intro A hA hunsplit
    have hAm := part_card_eq_m_of_three hP hP3 hA
    have hsum := sum_inter_parts_eq A Q; rw [hAm] at hsum
    obtain ⟨B, hB, hb1⟩ : ∃ B ∈ Q.parts, 1 ≤ (A ∩ B).card := by
      by_contra hz; push Not at hz
      have : ∑ B ∈ Q.parts, (A ∩ B).card = 0 :=
        Finset.sum_eq_zero fun B hB ↦ by have := hz B hB; omega
      omega
    have hle : (A ∩ B).card ≤ m := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := B)); omega
    have hge := hunsplit B hB hb1
    have heq : A = B := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by omega)).symm.trans (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [part_card_eq_m_of_three hQ hQ3 hB]; omega))
    rwa [heq]
  have hsplit_ge : ∀ A ∈ P.parts, (∃ B ∈ Q.parts, 1 ≤ (A ∩ B).card ∧ (A ∩ B).card ≤ m - 1) →
      2 * (m - 1) ≤ ∑ B ∈ Q.parts, (A ∩ B).card * (A.card - (A ∩ B).card) := by
    intro A hA ⟨B, hB, hk1, hkm⟩
    have hAm := part_card_eq_m_of_three hP hP3 hA
    obtain ⟨B', hB', hB'B, hk1'⟩ :=
      exists_other_part_inter_pos (Q := Q) (by omega : (A ∩ B).card < A.card)
    have hsum_le : (A ∩ B).card + (A ∩ B').card ≤ A.card := by
      have := card_inter_pair_le hB hB' hB'B.symm A
      rwa [Finset.inter_comm B A, Finset.inter_comm B' A] at this
    have h1 := nat_m_sub_one_le_mul_sub hk1 hkm
    have h2' := nat_m_sub_one_le_mul_sub hk1' (by omega : (A ∩ B').card ≤ m - 1)
    rw [← Finset.add_sum_erase Q.parts _ hB,
      ← Finset.add_sum_erase (Q.parts.erase B) _ (Finset.mem_erase.2 ⟨hB'B, hB'⟩), hAm]
    omega
  obtain ⟨A₁, hA₁, B₁, hB₁, hk1, hkm⟩ :
      ∃ A ∈ P.parts, ∃ B ∈ Q.parts, 1 ≤ (A ∩ B).card ∧ (A ∩ B).card ≤ m - 1 := by
    by_contra hno; push Not at hno
    exact hPQ (Finpartition.ext (Finset.eq_of_subset_of_card_le
      (fun A hA ↦ hmem_Q A hA fun B hB hb1 ↦ by have := hno A hA B hB hb1; omega)
      (by rw [hP3, hQ3])))
  have hex2 : ∃ A₂ ∈ P.parts, A₂ ≠ A₁ ∧
      ∃ B₂ ∈ Q.parts, 1 ≤ (A₂ ∩ B₂).card ∧ (A₂ ∩ B₂).card ≤ m - 1 := by
    by_contra hno; push Not at hno
    have hsub : P.parts.erase A₁ ⊆ Q.parts := fun A hA ↦
      hmem_Q A (Finset.mem_of_mem_erase hA) fun B hB hb1 ↦ by
        have := hno A (Finset.mem_of_mem_erase hA) (Finset.ne_of_mem_erase hA) B hB hb1; omega
    obtain ⟨U, V, hUV, hUVeq⟩ := Finset.card_eq_two.1
      (by rw [Finset.card_erase_of_mem hA₁, hP3] : (P.parts.erase A₁).card = 2)
    have hUe : U ∈ P.parts.erase A₁ := by rw [hUVeq]; simp
    have hVe : V ∈ P.parts.erase A₁ := by rw [hUVeq]; simp
    have hdU : A₁ ∩ U = ∅ := by
      have hd := Finset.disjoint_iff_inter_eq_empty.1
        (P.disjoint hA₁ (Finset.mem_of_mem_erase hUe) (Finset.ne_of_mem_erase hUe).symm)
      simpa only [id_eq] using hd
    have hdV : A₁ ∩ V = ∅ := by
      have hd := Finset.disjoint_iff_inter_eq_empty.1
        (P.disjoint hA₁ (Finset.mem_of_mem_erase hVe) (Finset.ne_of_mem_erase hVe).symm)
      simpa only [id_eq] using hd
    have hB1U : B₁ ≠ U := by rintro rfl; rw [hdU, Finset.card_empty] at hk1; omega
    have hB1V : B₁ ≠ V := by rintro rfl; rw [hdV, Finset.card_empty] at hk1; omega
    have hQeq : Q.parts = {B₁, U, V} := (Finset.eq_of_subset_of_card_le (by
      intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact hB₁
      · exact hsub hUe
      · exact hsub hVe) (by
      rw [Finset.card_insert_of_notMem (by simp [hB1U, hB1V]),
        Finset.card_insert_of_notMem (by simp [hUV]), Finset.card_singleton, hQ3])).symm
    have hsum1 := sum_inter_parts_eq A₁ Q
    rw [part_card_eq_m_of_three hP hP3 hA₁, hQeq, Finset.sum_insert (by simp [hB1U, hB1V]),
      Finset.sum_insert (by simp [hUV]), Finset.sum_singleton, hdU, hdV, Finset.card_empty] at hsum1
    omega
  obtain ⟨A₂, hA₂, hA21, B₂, hB₂, hk2, hkm2⟩ := hex2
  have h2 := two_mul_bacMismatchCount_zero_one_clusterGraph P Q
  let g : Finset (Fin (3 * m)) → ℕ := fun A ↦
    ∑ B ∈ Q.parts, (A ∩ B).card * (A.card - (A ∩ B).card)
  have hsum_ge : g A₁ + g A₂ ≤ ∑ A ∈ P.parts, g A := by
    rw [← Finset.add_sum_erase P.parts g hA₁]
    have hs := Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.2 ⟨hA21, hA₂⟩)
    omega
  have hs1 := hsplit_ge A₁ hA₁ ⟨B₁, hB₁, hk1, hkm⟩
  have hs2 := hsplit_ge A₂ hA₂ ⟨B₂, hB₂, hk2, hkm2⟩
  have hcalc : 2 * (2 * (m - 1)) ≤
      2 * InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv (3 * m) (clusterGraph Q))
        (graphUpperEquiv (3 * m) (clusterGraph P)) := by
    calc 2 * (2 * (m - 1)) = 2 * (m - 1) + 2 * (m - 1) := by omega
      _ ≤ g A₁ + g A₂ := Nat.add_le_add hs1 hs2
      _ ≤ ∑ A ∈ P.parts, g A := hsum_ge
      _ = 2 * InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv (3 * m) (clusterGraph Q))
            (graphUpperEquiv (3 * m) (clusterGraph P)) := h2.symm
  exact Nat.le_of_mul_le_mul_left hcalc (by decide : 0 < 2)

private lemma two_three_part_discrepancy_ge {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) {m : ℕ} (hm : 2 ≤ m)
    {R S : Finpartition (Finset.univ : Finset (Fin (3 * m)))}
    (hR : ∀ A ∈ R.parts, m ≤ A.card) (hS : ∀ B ∈ S.parts, m ≤ B.card)
    (hR2 : R.parts.card = 2) (hS3 : S.parts.card = 3) :
    min (min (2 * ((m : ℝ) - 1) * (1 + InformationTheory.bacDiscrepancyWeight p q))
      ((m : ℝ) ^ 2))
      ((2 * (m : ℝ) - 1) + InformationTheory.bacDiscrepancyWeight p q * (m : ℝ)) ≤
      InformationTheory.bacDiscrepancy p q (graphUpperEquiv (3 * m) (clusterGraph S))
        (graphUpperEquiv (3 * m) (clusterGraph R)) ∧
    min (min (2 * ((m : ℝ) - 1) * (1 + InformationTheory.bacDiscrepancyWeight p q))
      ((m : ℝ) ^ 2))
      ((2 * (m : ℝ) - 1) + InformationTheory.bacDiscrepancyWeight p q * (m : ℝ)) ≤
      InformationTheory.bacDiscrepancy p q (graphUpperEquiv (3 * m) (clusterGraph R))
        (graphUpperEquiv (3 * m) (clusterGraph S)) := by
  have hγ := InformationTheory.one_le_bacDiscrepancyWeight hp hpq hpq1
  obtain ⟨U₁, U₂, hU12, hRparts⟩ := Finset.card_eq_two.1 hR2
  have hU₁ : U₁ ∈ R.parts := by simp [hRparts]
  have hU₂ : U₂ ∈ R.parts := by simp [hRparts]
  have hU_sum : U₁.card + U₂.card = 3 * m := by
    have hs := R.sum_card_parts
    rw [hRparts, Finset.sum_pair hU12, Finset.card_univ, Fintype.card_fin] at hs; exact hs
  have hunivR : Finset.univ ⊆ U₁ ∪ U₂ := by
    have hs := R.biUnion_parts; rw [hRparts] at hs; simpa using hs.symm.subset
  have hB_decomp : ∀ B ∈ S.parts, (U₁ ∩ B).card + (U₂ ∩ B).card = m := fun B hB ↦ by
    rw [Finset.inter_comm U₁ B, Finset.inter_comm U₂ B]
    have h := card_inter_pair_eq (R.disjoint hU₁ hU₂ hU12) (Finset.subset_univ B |>.trans hunivR)
    rwa [part_card_eq_m_of_three hS hS3 hB] at h
  set d01 := InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv (3 * m) (clusterGraph S))
    (graphUpperEquiv (3 * m) (clusterGraph R))
  set d10 := InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv (3 * m) (clusterGraph S))
    (graphUpperEquiv (3 * m) (clusterGraph R))
  have hm2_both : m ^ 2 ≤ d01 →
      min (min (2 * ((m : ℝ) - 1) * (1 + InformationTheory.bacDiscrepancyWeight p q))
        ((m : ℝ) ^ 2))
        ((2 * (m : ℝ) - 1) + InformationTheory.bacDiscrepancyWeight p q * (m : ℝ)) ≤
        InformationTheory.bacDiscrepancy p q (graphUpperEquiv (3 * m) (clusterGraph S))
          (graphUpperEquiv (3 * m) (clusterGraph R)) ∧
      min (min (2 * ((m : ℝ) - 1) * (1 + InformationTheory.bacDiscrepancyWeight p q))
        ((m : ℝ) ^ 2))
        ((2 * (m : ℝ) - 1) + InformationTheory.bacDiscrepancyWeight p q * (m : ℝ)) ≤
        InformationTheory.bacDiscrepancy p q (graphUpperEquiv (3 * m) (clusterGraph R))
          (graphUpperEquiv (3 * m) (clusterGraph S)) := by
    intro hd01_m2
    have hm2R : (m : ℝ) ^ 2 ≤ (d01 : ℝ) := by exact_mod_cast hd01_m2
    have hd10R : (0 : ℝ) ≤ (d10 : ℝ) := Nat.cast_nonneg d10
    refine ⟨(min_le_left _ _).trans ((min_le_right _ _).trans ?_),
      (min_le_left _ _).trans ((min_le_right _ _).trans ?_)⟩
    · rw [InformationTheory.bacDiscrepancy_def]
      change _ ≤ InformationTheory.bacDiscrepancyWeight p q * (d10 : ℝ) + (d01 : ℝ)
      nlinarith [hγ, hm2R, hd10R]
    · have hc1 : InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv (3 * m) (clusterGraph R))
          (graphUpperEquiv (3 * m) (clusterGraph S)) = d01 :=
        InformationTheory.bacMismatchCount_comm 1 0 _ _
      have hc2 : InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv (3 * m) (clusterGraph R))
          (graphUpperEquiv (3 * m) (clusterGraph S)) = d10 :=
        (InformationTheory.bacMismatchCount_comm 1 0 _ _).symm
      rw [InformationTheory.bacDiscrepancy_def, hc1, hc2]; nlinarith [hγ, hm2R, hd10R]
  by_cases hall_unsplit : ∀ B ∈ S.parts, (U₁ ∩ B).card = 0 ∨ (U₁ ∩ B).card = m
  · have htwo_ge : ∀ (U : Finset (Fin (3 * m))) (T : Finset (Finset (Fin (3 * m)))),
        T ⊆ S.parts → 2 ≤ T.card → (∀ B ∈ T, (U ∩ B).card = m) →
        ∃ B ∈ S.parts, (U ∩ B).card = m ∧ 2 * m ≤ U.card := by
      intro U T hTS hT2 hUT
      obtain ⟨B, hB⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
      obtain ⟨B', hB'⟩ := Finset.card_pos.1
        (by rw [Finset.card_erase_of_mem hB]; omega : 1 ≤ (T.erase B).card)
      have hBS := hTS hB; have hB'S := hTS (Finset.mem_of_mem_erase hB')
      have hdisj' : Disjoint (U ∩ B) (U ∩ B') :=
        (S.disjoint hBS hB'S (Finset.ne_of_mem_erase hB').symm).mono
          inter_subset_right inter_subset_right
      have hle : ((U ∩ B) ∪ (U ∩ B')).card ≤ U.card :=
        Finset.card_le_card (Finset.union_subset inter_subset_left inter_subset_left)
      rw [Finset.card_union_of_disjoint hdisj', hUT B hB,
        hUT B' (Finset.mem_of_mem_erase hB')] at hle
      exact ⟨B, hBS, hUT B hB, by omega⟩
    let S₁ := S.parts.filter fun B ↦ (U₁ ∩ B).card = m
    let S₂ := S.parts.filter fun B ↦ (U₁ ∩ B).card = 0
    have hunion : S.parts = S₁ ∪ S₂ := by
      ext B; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hB ↦ (hall_unsplit B hB).elim (fun h0 ↦ Or.inr ⟨hB, h0⟩)
        (fun hm' ↦ Or.inl ⟨hB, hm'⟩), fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro B h1 h2; simp only [S₁, S₂, mem_filter] at h1 h2; omega
    have hcard_sum := Finset.card_union_of_disjoint hdisj; rw [← hunion, hS3] at hcard_sum
    by_cases hS1_2 : 2 ≤ S₁.card
    · obtain ⟨B, hBS, hUB, hU1_2m⟩ := htwo_ge U₁ S₁ (Finset.filter_subset _ _) hS1_2
        fun _ hB ↦ (Finset.mem_filter.1 hB).2
      have hp0 := mismatch_zero_one_ge_piece (P := R) (Q := S) hU₁ hBS
      change (U₁ ∩ B).card * (U₁.card - (U₁ ∩ B).card) ≤ d01 at hp0
      exact hm2_both ((by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega) :
        m ^ 2 ≤ (U₁ ∩ B).card * (U₁.card - (U₁ ∩ B).card)).trans hp0)
    · obtain ⟨B, hBS, hUB, hU2_2m⟩ := htwo_ge U₂ S₂ (Finset.filter_subset _ _) (by omega)
        fun B hB ↦ by
          obtain ⟨hBS, h0⟩ := Finset.mem_filter.1 hB; have := hB_decomp B hBS; omega
      have hp0 := mismatch_zero_one_ge_piece (P := R) (Q := S) hU₂ hBS
      change (U₂ ∩ B).card * (U₂.card - (U₂ ∩ B).card) ≤ d01 at hp0
      exact hm2_both ((by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega) :
        m ^ 2 ≤ (U₂ ∩ B).card * (U₂.card - (U₂ ∩ B).card)).trans hp0)
  · push Not at hall_unsplit
    obtain ⟨B₁, hB₁, hk0, hkm⟩ := hall_unsplit
    have hB₁_sum := hB_decomp B₁ hB₁
    set k := (U₁ ∩ B₁).card
    have hU₁m := hR U₁ hU₁; have hU₂m := hR U₂ hU₂
    have hp0_both := mismatch_zero_one_ge_two_pieces (P := R) (Q := S) hU₁ hU₂ hU12 hB₁ hB₁
    change k * (U₁.card - k) + (U₂ ∩ B₁).card * (U₂.card - (U₂ ∩ B₁).card) ≤ d01 at hp0_both
    by_cases hex_other : ∃ B₂ ∈ S.parts, B₂ ≠ B₁ ∧
        1 ≤ (U₁ ∩ B₂).card ∧ (U₁ ∩ B₂).card ≤ m - 1
    · obtain ⟨B₂, hB₂, hB21, hk2, hkm2⟩ := hex_other
      have hp1_two := mismatch_one_zero_ge_two_pieces (P := R) (Q := S) hU₁ hU₁ hB₁ hB₂ hB21.symm
      change k * (B₁.card - k) + (U₁ ∩ B₂).card * (B₂.card - (U₁ ∩ B₂).card) ≤ d10 at hp1_two
      rw [part_card_eq_m_of_three hS hS3 hB₁, part_card_eq_m_of_three hS hS3 hB₂] at hp1_two
      have h1 := nat_m_sub_one_le_mul_sub (show 1 ≤ k by omega) (show k ≤ m - 1 by omega)
      have h2 := nat_m_sub_one_le_mul_sub hk2 hkm2
      have h3 : m - 1 ≤ (U₂ ∩ B₁).card * (U₂.card - (U₂ ∩ B₁).card) := by
        rw [show (U₂ ∩ B₁).card = m - k by omega]
        exact (nat_m_sub_one_le_mul_sub (by omega) (by omega)).trans
          (Nat.mul_le_mul_left (m - k) (by omega))
      have hd01R : 2 * ((m : ℝ) - 1) ≤ (d01 : ℝ) := by
        have hnat : 2 * ((m - 1 : ℕ) : ℝ) ≤ (d01 : ℝ) := by
          exact_mod_cast (show 2 * (m - 1) ≤ d01 by
            have := Nat.mul_le_mul_left k (show m - k ≤ U₁.card - k by omega); omega)
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at hnat
      have hd10R : 2 * ((m : ℝ) - 1) ≤ (d10 : ℝ) := by
        have hnat : 2 * ((m - 1 : ℕ) : ℝ) ≤ (d10 : ℝ) := by
          exact_mod_cast (by omega : 2 * (m - 1) ≤ d10)
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at hnat
      refine ⟨(min_le_left _ _).trans ((min_le_left _ _).trans ?_),
        (min_le_left _ _).trans ((min_le_left _ _).trans ?_)⟩
      · rw [InformationTheory.bacDiscrepancy_def]
        change _ ≤ InformationTheory.bacDiscrepancyWeight p q * (d10 : ℝ) + (d01 : ℝ)
        nlinarith [hγ, hd01R, hd10R]
      · have hc1 : InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv (3 * m) (clusterGraph R))
            (graphUpperEquiv (3 * m) (clusterGraph S)) = d01 :=
          InformationTheory.bacMismatchCount_comm 1 0 _ _
        have hc2 : InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv (3 * m) (clusterGraph R))
            (graphUpperEquiv (3 * m) (clusterGraph S)) = d10 :=
          (InformationTheory.bacMismatchCount_comm 1 0 _ _).symm
        rw [InformationTheory.bacDiscrepancy_def, hc1, hc2]; nlinarith [hγ, hd01R, hd10R]
    · push Not at hex_other
      obtain ⟨B₂, B₃, hB23, hB23eq⟩ := Finset.card_eq_two.1
        (by rw [Finset.card_erase_of_mem hB₁, hS3] : (S.parts.erase B₁).card = 2)
      have hB₂e : B₂ ∈ S.parts.erase B₁ := by rw [hB23eq]; simp
      have hB₃e : B₃ ∈ S.parts.erase B₁ := by rw [hB23eq]; simp
      have hB₂ := Finset.mem_of_mem_erase hB₂e; have hB₃ := Finset.mem_of_mem_erase hB₃e
      have hB21 := (Finset.mem_erase.1 hB₂e).1; have hB31 := (Finset.mem_erase.1 hB₃e).1
      have hSeq : S.parts = {B₁, B₂, B₃} := (Finset.eq_of_subset_of_card_le (by
        intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl <;> assumption) (by
        rw [Finset.card_insert_of_notMem (by simp [hB21.symm, hB31.symm]),
          Finset.card_insert_of_notMem (by simp [hB23]), Finset.card_singleton, hS3])).symm
      have hU1_sum := sum_inter_parts_eq U₁ S
      rw [hSeq, Finset.sum_insert (by simp [hB21.symm, hB31.symm]),
        Finset.sum_insert (by simp [hB23]), Finset.sum_singleton] at hU1_sum
      have hB2_u : (U₁ ∩ B₂).card = 0 ∨ (U₁ ∩ B₂).card = m := by
        by_cases h0 : 1 ≤ (U₁ ∩ B₂).card
        · have := hex_other B₂ hB₂ hB21 h0
          have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := U₁) (s₂ := B₂))
          rw [part_card_eq_m_of_three hS hS3 hB₂] at hle; exact Or.inr (by omega)
        · exact Or.inl (by omega)
      have hB3_u : (U₁ ∩ B₃).card = 0 ∨ (U₁ ∩ B₃).card = m := by
        by_cases h0 : 1 ≤ (U₁ ∩ B₃).card
        · have := hex_other B₃ hB₃ hB31 h0
          have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := U₁) (s₂ := B₃))
          rw [part_card_eq_m_of_three hS hS3 hB₃] at hle; exact Or.inr (by omega)
        · exact Or.inl (by omega)
      have hd01_m2 : m ^ 2 ≤ d01 := by
        rw [show U₁.card = m + k by omega, show U₂.card = 2 * m - k by omega,
          show (U₂ ∩ B₁).card = m - k by omega, show m + k - k = m by omega,
          show 2 * m - k - (m - k) = m by omega] at hp0_both
        have hsq : m ^ 2 = k * m + (m - k) * m := by
          rw [sq, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]
        omega
      exact hm2_both hd01_m2

/-- Exact minimum BAC discrepancy of `C_{3m, m}` for `m ≥ 2` (`Theorem 3.11`). -/
theorem bacMinDiscrepancy_communityCode_three_mul {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) {m : ℕ} (hm : 2 ≤ m) :
    (communityCode (3 * m) m).bacMinDiscrepancy p q =
      min (min (2 * ((m : ℝ) - 1) * (1 + InformationTheory.bacDiscrepancyWeight p q))
        ((m : ℝ) ^ 2))
        ((2 * (m : ℝ) - 1) + InformationTheory.bacDiscrepancyWeight p q * (m : ℝ)) := by
  refine le_antisymm ?_ ?_
  · refine le_min (le_min ?_ (bacMinDiscrepancy_communityCode_le_sq (by omega) le_rfl)) ?_
    · have h := bacMinDiscrepancy_communityCode_le_swap hp hpq hpq1 hm (n := 3 * m) (by omega)
        (Or.inr (by omega))
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h
      exact h
    · have h := bacMinDiscrepancy_communityCode_le_intervalTwo_shift hp hpq hpq1
        (n := 3 * m) (m := m) (by omega) (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one] at h
      exact h.trans_eq (by ring)
  · refine le_bacMinDiscrepancy_communityCode_of_partition
      (communityCode_nontrivial (by omega) (by omega)) fun P Q hP hQ hPQ ↦ ?_
    have hP4 := parts_card_lt_of_lt_mul (show 3 * m < 4 * m by omega) hP
    have hQ4 := parts_card_lt_of_lt_mul (show 3 * m < 4 * m by omega) hQ
    have hPpos := one_le_parts_card (by omega) P; have hQpos := one_le_parts_card (by omega) Q
    by_cases h1 : P.parts.card = 1 ∨ Q.parts.card = 1
    · have hs := single_part_discrepancy_ge hp hpq hpq1 (by omega) hP hQ hPQ h1
      rw [show 3 * m - m = 2 * m by omega] at hs
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
      rw [show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring] at hs
      exact (min_le_left _ _).trans ((min_le_right _ _).trans (by nlinarith [hmpos, hs]))
    · by_cases h22 : P.parts.card = 2 ∧ Q.parts.card = 2
      · have hs := two_by_two_discrepancy_ge hp hpq hpq1 (by omega) (by omega) hP hQ hPQ h22.1 h22.2
        push_cast at hs
        exact (min_le_right _ _).trans (hs.trans_eq' (by ring))
      · by_cases h33 : P.parts.card = 3 ∧ Q.parts.card = 3
        · have hd01R : 2 * ((m : ℝ) - 1) ≤
              (InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv (3 * m) (clusterGraph Q))
                (graphUpperEquiv (3 * m) (clusterGraph P)) : ℝ) := by
            have hnat : 2 * ((m - 1 : ℕ) : ℝ) ≤
                (InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv (3 * m) (clusterGraph Q))
                  (graphUpperEquiv (3 * m) (clusterGraph P)) : ℝ) := by
              exact_mod_cast three_part_mismatch_zero_one_ge hm hP hQ hPQ h33.1 h33.2
            rwa [Nat.cast_sub (by omega), Nat.cast_one] at hnat
          have hd10R : 2 * ((m : ℝ) - 1) ≤
              (InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv (3 * m) (clusterGraph Q))
                (graphUpperEquiv (3 * m) (clusterGraph P)) : ℝ) := by
            have hnat : 2 * ((m - 1 : ℕ) : ℝ) ≤
                (InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv (3 * m) (clusterGraph Q))
                  (graphUpperEquiv (3 * m) (clusterGraph P)) : ℝ) := by
              rw [InformationTheory.bacMismatchCount_comm 1 0]
              exact_mod_cast three_part_mismatch_zero_one_ge hm hQ hP hPQ.symm h33.2 h33.1
            rwa [Nat.cast_sub (by omega), Nat.cast_one] at hnat
          rw [InformationTheory.bacDiscrepancy_def]
          refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
          have hmul : InformationTheory.bacDiscrepancyWeight p q * (2 * ((m : ℝ) - 1)) ≤
              InformationTheory.bacDiscrepancyWeight p q *
                (InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv (3 * m) (clusterGraph Q))
                  (graphUpperEquiv (3 * m) (clusterGraph P)) : ℝ) :=
            mul_le_mul_of_nonneg_left hd10R
              (by linarith [InformationTheory.one_le_bacDiscrepancyWeight hp hpq hpq1])
          linarith
        · by_cases h23 : P.parts.card = 2 ∧ Q.parts.card = 3
          · exact (two_three_part_discrepancy_ge hp hpq hpq1 hm hP hQ h23.1 h23.2).1
          · exact (two_three_part_discrepancy_ge hp hpq hpq1 hm hQ hP
              (by omega) (by omega)).2

/-! ### Example 3.12: Minimum BAC discrepancy of `C_{16, m}` -/

/-- Exact rational enclosure `147 / 83 < γ_{1/10, 3/10} < 62 / 35` for the BAC discrepancy weight
at `p = 1/10, q = 3/10` (`Example 3.12`). -/
theorem bacDiscrepancyWeight_one_tenth_three_tenths_bounds :
    (147 / 83 : ℝ) < InformationTheory.bacDiscrepancyWeight (1 / 10) (3 / 10) ∧
      InformationTheory.bacDiscrepancyWeight (1 / 10) (3 / 10) < (62 / 35 : ℝ) := by
  rw [InformationTheory.bacDiscrepancyWeight_def]
  rw [show (1 / 10 : ℝ) / (1 - 3 / 10) = (7 : ℝ)⁻¹ by norm_num,
    show (3 / 10 : ℝ) / (1 - 1 / 10) = (3 : ℝ)⁻¹ by norm_num,
    Real.logb, Real.log_inv, Real.log_inv, neg_div_neg_eq]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · rw [lt_div_iff₀ hlog3]
    have hlog := Real.log_lt_log (by positivity) (show ((3 : ℝ) ^ 147) < ((7 : ℝ) ^ 83) by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
  · rw [div_lt_iff₀ hlog3]
    have hlog := Real.log_lt_log (by positivity) (show ((7 : ℝ) ^ 35) < ((3 : ℝ) ^ 62) by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith

/-- Minimum BAC discrepancy of `C_{16, 1}` (`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_one {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) :
    (communityCode 16 1).bacMinDiscrepancy p q = 1 := by
  rw [bacMinDiscrepancy_communityCode_eq_of_three_mul_add_one_le hp hpq hpq1 (by omega) (by omega)]
  have hγ := InformationTheory.one_le_bacDiscrepancyWeight hp hpq hpq1
  norm_num
  linarith

/-- Minimum BAC discrepancy of `C_{16, 2}` (`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_two {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) :
    (communityCode 16 2).bacMinDiscrepancy p q = 4 := by
  rw [bacMinDiscrepancy_communityCode_eq_of_three_mul_add_one_le hp hpq hpq1 (by omega) (by omega)]
  have hγ := InformationTheory.one_le_bacDiscrepancyWeight hp hpq hpq1
  norm_num
  linarith [show (1 + InformationTheory.bacDiscrepancyWeight p q) * 2 =
    2 + 2 * InformationTheory.bacDiscrepancyWeight p q by ring]

/-- Minimum BAC discrepancy of `C_{16, 3}` (`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_three {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) :
    (communityCode 16 3).bacMinDiscrepancy p q =
      min 9 ((1 + InformationTheory.bacDiscrepancyWeight p q) * 3) := by
  rw [bacMinDiscrepancy_communityCode_eq_of_three_mul_add_one_le hp hpq hpq1 (by omega) (by omega)]
  norm_num

/-- Minimum BAC discrepancy of `C_{16, 4}` (`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_four {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) :
    (communityCode 16 4).bacMinDiscrepancy p q =
      min 16 ((1 + InformationTheory.bacDiscrepancyWeight p q) * 4) := by
  rw [bacMinDiscrepancy_communityCode_eq_of_three_mul_add_one_le hp hpq hpq1 (by omega) (by omega)]
  norm_num

/-- Minimum BAC discrepancy of `C_{16, 5}` (`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_five {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) :
    (communityCode 16 5).bacMinDiscrepancy p q =
      min 25 ((1 + InformationTheory.bacDiscrepancyWeight p q) * 5) := by
  rw [bacMinDiscrepancy_communityCode_eq_of_three_mul_add_one_le hp hpq hpq1 (by omega) (by omega)]
  norm_num

/-- Minimum BAC discrepancy of `C_{16, 6}` (`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_six {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) :
    (communityCode 16 6).bacMinDiscrepancy p q =
      min (9 + InformationTheory.bacDiscrepancyWeight p q * 6) 60 := by
  rw [bacMinDiscrepancy_communityCode_eq_of_between hp hpq hpq1 (by omega) (by omega) (by omega)]
  norm_num

/-- Minimum BAC discrepancy of `C_{16, 7}` (`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_seven {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) :
    (communityCode 16 7).bacMinDiscrepancy p q =
      min (8 + InformationTheory.bacDiscrepancyWeight p q * 7) 63 := by
  rw [bacMinDiscrepancy_communityCode_eq_of_between hp hpq hpq1 (by omega) (by omega) (by omega)]
  norm_num

/-- Minimum BAC discrepancy of `C_{16, 8}` (`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_eight {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) :
    (communityCode 16 8).bacMinDiscrepancy p q =
      min (14 * (1 + InformationTheory.bacDiscrepancyWeight p q)) 64 := by
  rw [show (16 : ℕ) = 2 * 8 by norm_num,
    bacMinDiscrepancy_communityCode_two_mul hp hpq hpq1 (by omega)]
  norm_num

/-- Minimum BAC discrepancy of `C_{16, m}` for `9 ≤ m ≤ 16` (`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_of_nine_le {p q : ℝ} {m : ℕ}
    (hm : 9 ≤ m) (hm16 : m ≤ 16) :
    (communityCode 16 m).bacMinDiscrepancy p q = 0 :=
  bacMinDiscrepancy_communityCode_eq_zero_of_lt_two_mul (by omega) hm16 (by omega)

/-- Among `2 ≤ m ≤ 8`, `m = 2` is the unique value for which `m ^ 2` attains the minimum in
`min (m ^ 2) ((1 + γ_{1/10, 3/10}) * m)` (`Example 3.12`). -/
theorem example_3_12_unique_sq_min_of_two_le {m : ℕ} (hm2 : 2 ≤ m) (hm8 : m ≤ 8) :
    (m : ℝ) ^ 2 ≤ (1 + InformationTheory.bacDiscrepancyWeight (1 / 10) (3 / 10)) * (m : ℝ) ↔
      m = 2 := by
  obtain ⟨hlo, hhi⟩ := bacDiscrepancyWeight_one_tenth_three_tenths_bounds
  constructor
  · intro hle
    by_contra hne
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
    have hm8R : (m : ℝ) ≤ 8 := by exact_mod_cast hm8
    nlinarith
  · rintro rfl
    norm_num
    linarith

/-- Numerical value `(communityCode 16 1).bacMinDiscrepancy (1/10) (3/10) = 1` (`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_one_eval :
    (communityCode 16 1).bacMinDiscrepancy (1 / 10) (3 / 10) = 1 :=
  bacMinDiscrepancy_communityCode_sixteen_one (by norm_num) (by norm_num) (by norm_num)

/-- Numerical value `(communityCode 16 2).bacMinDiscrepancy (1/10) (3/10) = 4` (`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_two_eval :
    (communityCode 16 2).bacMinDiscrepancy (1 / 10) (3 / 10) = 4 :=
  bacMinDiscrepancy_communityCode_sixteen_two (by norm_num) (by norm_num) (by norm_num)

/-- Numerical enclosure `(communityCode 16 3).bacMinDiscrepancy (1/10) (3/10) ∈ (8.31, 8.32)`
(`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_three_eval :
    (831 / 100 : ℝ) < (communityCode 16 3).bacMinDiscrepancy (1 / 10) (3 / 10) ∧
      (communityCode 16 3).bacMinDiscrepancy (1 / 10) (3 / 10) < (832 / 100 : ℝ) := by
  rw [bacMinDiscrepancy_communityCode_sixteen_three (by norm_num) (by norm_num) (by norm_num)]
  obtain ⟨hlo, hhi⟩ := bacDiscrepancyWeight_one_tenth_three_tenths_bounds
  rw [min_eq_right (by linarith)]; constructor <;> linarith

/-- Numerical enclosure `(communityCode 16 4).bacMinDiscrepancy (1/10) (3/10) ∈ (11.08, 11.09)`
(`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_four_eval :
    (1108 / 100 : ℝ) < (communityCode 16 4).bacMinDiscrepancy (1 / 10) (3 / 10) ∧
      (communityCode 16 4).bacMinDiscrepancy (1 / 10) (3 / 10) < (1109 / 100 : ℝ) := by
  rw [bacMinDiscrepancy_communityCode_sixteen_four (by norm_num) (by norm_num) (by norm_num)]
  obtain ⟨hlo, hhi⟩ := bacDiscrepancyWeight_one_tenth_three_tenths_bounds
  rw [min_eq_right (by linarith)]; constructor <;> linarith

/-- Numerical enclosure `(communityCode 16 5).bacMinDiscrepancy (1/10) (3/10) ∈ (13.85, 13.86)`
(`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_five_eval :
    (1385 / 100 : ℝ) < (communityCode 16 5).bacMinDiscrepancy (1 / 10) (3 / 10) ∧
      (communityCode 16 5).bacMinDiscrepancy (1 / 10) (3 / 10) < (1386 / 100 : ℝ) := by
  rw [bacMinDiscrepancy_communityCode_sixteen_five (by norm_num) (by norm_num) (by norm_num)]
  obtain ⟨hlo, hhi⟩ := bacDiscrepancyWeight_one_tenth_three_tenths_bounds
  rw [min_eq_right (by linarith)]; constructor <;> linarith

/-- Numerical enclosure `(communityCode 16 6).bacMinDiscrepancy (1/10) (3/10) ∈ (19.62, 19.63)`
(`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_six_eval :
    (1962 / 100 : ℝ) < (communityCode 16 6).bacMinDiscrepancy (1 / 10) (3 / 10) ∧
      (communityCode 16 6).bacMinDiscrepancy (1 / 10) (3 / 10) < (1963 / 100 : ℝ) := by
  rw [bacMinDiscrepancy_communityCode_sixteen_six (by norm_num) (by norm_num) (by norm_num)]
  obtain ⟨hlo, hhi⟩ := bacDiscrepancyWeight_one_tenth_three_tenths_bounds
  rw [min_eq_left (by linarith)]; constructor <;> linarith

/-- Numerical enclosure `(communityCode 16 7).bacMinDiscrepancy (1/10) (3/10) ∈ (20.39, 20.40)`
(`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_seven_eval :
    (2039 / 100 : ℝ) < (communityCode 16 7).bacMinDiscrepancy (1 / 10) (3 / 10) ∧
      (communityCode 16 7).bacMinDiscrepancy (1 / 10) (3 / 10) < (2040 / 100 : ℝ) := by
  rw [bacMinDiscrepancy_communityCode_sixteen_seven (by norm_num) (by norm_num) (by norm_num)]
  obtain ⟨hlo, hhi⟩ := bacDiscrepancyWeight_one_tenth_three_tenths_bounds
  rw [min_eq_left (by linarith)]; constructor <;> linarith

/-- Numerical enclosure `(communityCode 16 8).bacMinDiscrepancy (1/10) (3/10) ∈ (38.79, 38.80)`
(`Example 3.12`). -/
theorem bacMinDiscrepancy_communityCode_sixteen_eight_eval :
    (3879 / 100 : ℝ) < (communityCode 16 8).bacMinDiscrepancy (1 / 10) (3 / 10) ∧
      (communityCode 16 8).bacMinDiscrepancy (1 / 10) (3 / 10) < (3880 / 100 : ℝ) := by
  rw [bacMinDiscrepancy_communityCode_sixteen_eight (by norm_num) (by norm_num) (by norm_num)]
  obtain ⟨hlo, hhi⟩ := bacDiscrepancyWeight_one_tenth_three_tenths_bounds
  rw [min_eq_left (by linarith)]; constructor <;> linarith

end Papers.arxiv_2507_16583
