module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haran Mouli, "The Index Problem for
   Subgroup Intersections", arXiv:2511.22750, https://arxiv.org/abs/2511.22750. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22750.Defs

import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_22750.GeometricTriples
import Papers.arxiv_2511_22750.PrimeCycleTriples
import Papers.arxiv_2511_22750.TwoRegularGraph

/-!
# Classification of Small Index-Realizable Triples

This module formalizes Section 4 of `arXiv:2511.22750` under
standard Lean axioms, classifying all index-realizable triples `(a, b, c)` of positive integers
with `min a b ≤ 10`.

Following the paper's procedure, we establish the four filtering criteria for triples `(a, b, db)`
with `a ∣ d * b` and `d ∤ a`, construct the sporadic small triples for `a ∈ {7, 8, 9, 10}`, deduce
the general and explicit classification theorems for `min a b ≤ 10`, and record the smallest
counterexamples `(5, 10, 30)`, `(7, 21, 105)`, and `(9, 36, 252)` refuting the Case (3) claim in
line 355 of the source paper for odd `a`.

## Main declarations

- `Papers.arxiv_2511_22750.indexRealizable_filter_sub_one`: filter Case (1), `d = a - 1`.
- `Papers.arxiv_2511_22750.indexRealizable_filter_dvd_totient`: filter Case (2), `d = p ∣ φ(a)`.
- `Papers.arxiv_2511_22750.indexRealizable_filter_even_sub_two`: filter Case (3), even `a` with
  `d = a - 2`.
- `Papers.arxiv_2511_22750.indexRealizable_filter_prime_cycle_iff`: filter Case (4), prime
  `p + 1 < a < 2 * p`.
- `Papers.arxiv_2511_22750.indexRealizable_seven_seven_twentyEight`,
  `Papers.arxiv_2511_22750.indexRealizable_eight_eight_twentyFour`,
  `Papers.arxiv_2511_22750.indexRealizable_nine_nine_thirtySix`,
  `Papers.arxiv_2511_22750.indexRealizable_nine_three_eighteen`,
  `Papers.arxiv_2511_22750.indexRealizable_ten_ten_thirty`,
  `Papers.arxiv_2511_22750.indexRealizable_ten_five_twenty`,
  `Papers.arxiv_2511_22750.indexRealizable_ten_five_thirty`: sporadic constructions for
  `a = 7, 8, 9, 10`.
- `Papers.arxiv_2511_22750.indexRealizable_iff_of_min_le_ten`: complete classification for
  `min a b ≤ 10`.
- `Papers.arxiv_2511_22750.indexRealizable_iff_explicit_of_min_le_ten`: explicit classification
  listing the six primitive obstruction families `(5, 3, 10)`, `(7, 5, 21)`, `(8, 5, 56)`,
  `(9, 5, 126)`, `(9, 7, 36)`, `(10, 7, 120)` and their swaps.
- `Papers.arxiv_2511_22750.indexRealizable_five_ten_thirty`,
  `Papers.arxiv_2511_22750.indexRealizable_seven_twentyOne_hundredFive`,
  `Papers.arxiv_2511_22750.indexRealizable_nine_thirtySix_twoHundredFiftyTwo`,
  `Papers.arxiv_2511_22750.not_case3_odd_claim`: counterexamples refuting the odd `a` Case (3)
  non-realizability claim.

## Source correspondence

- `main.tex` (`arXiv:2511.22750`, Section 4):
  - Cases (1)–(4) (lines 352–357): `indexRealizable_filter_sub_one`,
    `indexRealizable_filter_dvd_totient`, `indexRealizable_filter_even_sub_two`,
    `indexRealizable_filter_prime_cycle_iff`.
  - Small constructions `a = 7..10` (lines 360–374):
    `indexRealizable_seven_seven_twentyEight`, `indexRealizable_eight_eight_twentyFour`,
    `indexRealizable_nine_nine_thirtySix`, `indexRealizable_nine_three_eighteen`,
    `indexRealizable_ten_ten_thirty`, `indexRealizable_ten_five_twenty`,
    `indexRealizable_ten_five_thirty`.
  - Overall Section 4 classification (lines 347–375): `indexRealizable_iff_of_min_le_ten`,
    `indexRealizable_iff_explicit_of_min_le_ten`.

## Formalization Notes

In Case (3) of Section 4 (line 355 of `arXiv:2511.22750`), the paper asserts that for odd `a > 2`
and `b = a * e`, the triple `(a, a * e, a * (a - 2) * e)` is not index-realizable by
`\label{thm: (n, nl, n(n-2)l)}`. Part (2) of that theorem in fact shows that it is
index-realizable whenever `(a - 1) ∣ 2 * e`; the smallest counterexamples are `(5, 10, 30)`,
`(7, 21, 105)`, and `(9, 36, 252)` (formalized in `indexRealizable_five_ten_thirty`,
`indexRealizable_seven_twentyOne_hundredFive`,
`indexRealizable_nine_thirtySix_twoHundredFiftyTwo`, and `not_case3_odd_claim`). For `a ≤ 10`,
every odd `a > 3` has prime `p = a - 2` satisfying `p + 1 < a < 2 * p`, so Case (4) covers all
odd `a ≤ 10` instances completely.
-/

public section

namespace Papers.arxiv_2511_22750

open scoped Pointwise

section FilterLemmas

private theorem indexRealizable_mul_unit_right {a k c e : ℕ} (he : 0 < e)
    (h : IndexRealizable a k c) :
    IndexRealizable a (k * e) (c * e) := by
  have h1 : IndexRealizable 1 e (1 * e) := indexRealizable_mul_right one_pos he
  simpa only [mul_one, one_mul] using indexRealizable_mul h h1

/-- Filter Case (1): if `1 < a`, `0 < b`, and `a ∣ (a - 1) * b`, then `(a, b, (a - 1) * b)` is
index-realizable. -/
theorem indexRealizable_filter_sub_one {a b : ℕ} (ha : 1 < a) (hb : 0 < b)
    (hdvd : a ∣ (a - 1) * b) :
    IndexRealizable a b ((a - 1) * b) := by
  have hcop : Nat.Coprime a (a - 1) :=
    (Nat.coprime_self_sub_right (by omega : 1 ≤ a)).mpr (Nat.coprime_one_right a)
  obtain ⟨e, rfl⟩ := hcop.dvd_of_dvd_mul_left hdvd
  have he : 0 < e := Nat.pos_of_mul_pos_left hb
  have hprod := indexRealizable_mul_unit_right he (indexRealizable_sub_one_mul ha)
  simpa only [mul_comm a (a - 1), mul_assoc] using hprod

/-- Filter Case (2): if `0 < a`, `0 < b`, `p` is prime with `p ∣ φ(a)` and `¬ (p ∣ a)`, and
`a ∣ p * b`, then `(a, b, p * b)` is index-realizable. -/
theorem indexRealizable_filter_dvd_totient {a b p : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : p.Prime) (hphi : p ∣ Nat.totient a) (hndvd : ¬ p ∣ a) (hdvd : a ∣ p * b) :
    IndexRealizable a b (p * b) := by
  have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  obtain ⟨e, rfl⟩ := hcop.dvd_of_dvd_mul_left hdvd
  have he : 0 < e := Nat.pos_of_mul_pos_left hb
  have hprod :=
    indexRealizable_mul_unit_right he (indexRealizable_mul_prime_of_dvd_totient ha hp hphi)
  simpa only [mul_comm a p, mul_assoc] using hprod

/-- Filter Case (3) for even `a`: if `2 < a`, `a` is even, `0 < b`, and `a ∣ (a - 2) * b`, then
`(a, b, (a - 2) * b)` is index-realizable. -/
theorem indexRealizable_filter_even_sub_two {a b : ℕ} (ha : 2 < a) (heven : Even a)
    (hb : 0 < b) (hdvd : a ∣ (a - 2) * b) :
    IndexRealizable a b ((a - 2) * b) := by
  obtain ⟨e, rfl⟩ := even_iff_two_dvd.mp heven
  have he : 1 < e := by omega
  have hdvd' : 2 * e ∣ 2 * ((e - 1) * b) := by
    have hsub : 2 * e - 2 = 2 * (e - 1) := by omega
    rwa [hsub, mul_assoc] at hdvd
  have hedvd : e ∣ (e - 1) * b := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) hdvd'
  have hcop : Nat.Coprime e (e - 1) :=
    (Nat.coprime_self_sub_right (by omega : 1 ≤ e)).mpr (Nat.coprime_one_right e)
  obtain ⟨f, rfl⟩ := hcop.dvd_of_dvd_mul_left hedvd
  have hf : 0 < f := Nat.pos_of_mul_pos_left hb
  have hprod := indexRealizable_mul (indexRealizable_sub_one_mul he)
    (indexRealizable_mul_right (by omega : 0 < 2) hf)
  have ha_eq : e * 2 = 2 * e := by ring
  have hc_eq : e * (e - 1) * (2 * f) = (2 * e - 2) * (e * f) := by
    have hsub : 2 * e - 2 = 2 * (e - 1) := by omega
    rw [hsub]
    ring
  rwa [ha_eq, hc_eq] at hprod

private theorem not_dvd_of_lt_two_mul {a p : ℕ} (hpa : p < a) (ha2p : a < 2 * p) :
    ¬ p ∣ a := by
  rintro ⟨k, rfl⟩
  have hk1 : 1 < k := by nlinarith
  have hk2 : k < 2 := by nlinarith
  omega

/-- Filter Case (4): if `0 < b`, `p` is prime with `p + 1 < a < 2 * p`, and `a ∣ p * b`, then
`(a, b, p * b)` is index-realizable if and only if `a.choose p ∣ b`. -/
theorem indexRealizable_filter_prime_cycle_iff {a b p : ℕ} (hb : 0 < b) (hp : p.Prime)
    (hpa : p + 1 < a) (ha2p : a < 2 * p) (hdvd : a ∣ p * b) :
    IndexRealizable a b (p * b) ↔ a.choose p ∣ b := by
  have hndvd : ¬ p ∣ a := not_dvd_of_lt_two_mul (by omega) ha2p
  have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  obtain ⟨l, rfl⟩ := hcop.dvd_of_dvd_mul_left hdvd
  have hl : 0 < l := Nat.pos_of_mul_pos_left hb
  have hiff := indexRealizable_mul_prime_mul_iff hp hpa ha2p hl
  have hmul : a * p * l = p * (a * l) := by ring
  rwa [hmul] at hiff

end FilterLemmas

section SmallConstructions

/-- The triple `(7, 7, 28)` is index-realizable via complementary subspaces of `𝔽₂³`. -/
theorem indexRealizable_seven_seven_twentyEight : IndexRealizable 7 7 28 := by
  have h := indexRealizable_qBinom_of_isPrimePow Nat.prime_two.isPrimePow
    (by omega : 0 < 1) (by omega : 1 < 3)
  have hq : qBinom 2 3 1 = 7 := qBinom_two_three_one
  have hc : 2 ^ (1 * (3 - 1)) * 7 = 28 := by norm_num
  rwa [hq, hc] at h

section
open Equiv.Perm

/-- The triple `(8, 8, 24)` is index-realizable via two distinct Sylow `3`-subgroups of `S₄`. -/
theorem indexRealizable_eight_eight_twentyFour : IndexRealizable 8 8 24 := by
  let G := Equiv.Perm (Fin 4)
  let g : G := c[0, 1, 2]
  let k : G := c[0, 1, 3]
  have hg3 : g ^ 3 = 1 := by
    ext x
    fin_cases x <;> decide
  have hg_ne : g ≠ 1 := by decide
  have hk3 : k ^ 3 = 1 := by
    ext x
    fin_cases x <;> decide
  have hk_ne : k ≠ 1 := by decide
  have hcardG : Nat.card G = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  let H : Subgroup G := Subgroup.zpowers g
  let K : Subgroup G := Subgroup.zpowers k
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hord_g : orderOf g = 3 := orderOf_eq_prime hg3 hg_ne
  have hord_k : orderOf k = 3 := orderOf_eq_prime hk3 hk_ne
  have hcardH : Nat.card H = 3 := by rw [Nat.card_zpowers, hord_g]
  have hcardK : Nat.card K = 3 := by rw [Nat.card_zpowers, hord_k]
  have hHidx : H.index = 8 := by
    have hmul := H.index_mul_card
    rw [hcardH, hcardG] at hmul
    omega
  have hKidx : K.index = 8 := by
    have hmul := K.index_mul_card
    rw [hcardK, hcardG] at hmul
    omega
  have hK_stab : K ≤ MulAction.stabilizer G (2 : Fin 4) := by
    rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff]
    decide
  have hg_not_mem_K : g ∉ K := by
    intro hgK
    have hfix : g (2 : Fin 4) = 2 := hK_stab hgK
    revert hfix
    decide
  have hHK_bot : H ⊓ K = ⊥ := by
    by_contra hne
    have hcard_gt : 1 < Nat.card ↥(H ⊓ K) := by
      have : Finite ↥(H ⊓ K) := Subtype.finite
      rw [Nat.lt_iff_add_one_le, Nat.one_add]
      by_contra hle
      have hcard_pos : 0 < Nat.card ↥(H ⊓ K) := Nat.card_pos
      have hcard_one : Nat.card ↥(H ⊓ K) = 1 := by omega
      exact hne ((H ⊓ K).card_eq_one.mp hcard_one)
    have hdvd : Nat.card ↥(H ⊓ K) ∣ 3 := by
      simpa only [hcardH] using Subgroup.card_dvd_of_le (inf_le_left : H ⊓ K ≤ H)
    have hcard_eq : Nat.card ↥(H ⊓ K) = 3 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
      · omega
      · exact h3
    have hH_le : H ≤ H ⊓ K := by
      have heq := Subgroup.eq_of_le_of_card_ge (inf_le_left : H ⊓ K ≤ H)
        (by rw [hcardH, hcard_eq])
      exact heq.symm.le
    exact hg_not_mem_K ((hH_le (Subgroup.mem_zpowers g)).2)
  have hHKidx : (H ⊓ K).index = 24 := by
    rw [hHK_bot, Subgroup.index_bot, hcardG]
  exact indexRealizable_of_group (G := G) (H := H) (K := K) hHidx hKidx hHKidx

end

/-- The triple `(9, 9, 36)` is index-realizable as `(3, 3, 6) * (3, 3, 6)`. -/
theorem indexRealizable_nine_nine_thirtySix : IndexRealizable 9 9 36 := by
  have h := indexRealizable_sub_one_mul (n := 3) (by omega)
  simpa using indexRealizable_mul h h

/-- The triple `(9, 3, 18)` is index-realizable as `(3, 3, 6) * (3, 1, 3)`. -/
theorem indexRealizable_nine_three_eighteen : IndexRealizable 9 3 18 := by
  have h1 := indexRealizable_sub_one_mul (n := 3) (by omega)
  have h2 := indexRealizable_mul_right (by omega : 0 < 3) (by omega : 0 < 1)
  simpa using indexRealizable_mul h1 h2

private def pairStabPerm (b : Bool × Bool) : Equiv.Perm (Fin 5) :=
  (if b.1 then Equiv.swap 0 1 else 1) * (if b.2 then Equiv.swap 2 3 else 1)

private theorem pairStabPerm_mem_left (b : Bool × Bool) :
    pairStabPerm b • ({0, 1} : Finset (Fin 5)) = {0, 1} := by
  rcases b with ⟨_ | _, _ | _⟩ <;> ext x <;> fin_cases x <;> decide

private theorem pairStabPerm_mem_right (b : Bool × Bool) :
    pairStabPerm b • ({2, 3} : Finset (Fin 5)) = {2, 3} := by
  rcases b with ⟨_ | _, _ | _⟩ <;> ext x <;> fin_cases x <;> decide

private theorem mem_finset_pair_of_smul_eq {σ : Equiv.Perm (Fin 5)} {a b x : Fin 5}
    (hstab : σ • ({a, b} : Finset (Fin 5)) = {a, b}) (hx : x ∈ ({a, b} : Finset (Fin 5))) :
    σ x = a ∨ σ x = b := by
  have hmem : σ x ∈ σ • ({a, b} : Finset (Fin 5)) := Finset.smul_mem_smul_finset hx
  rw [hstab] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private theorem ne_pair_of_smul_eq {σ : Equiv.Perm (Fin 5)} {a b : Fin 5} (hab : a ≠ b)
    (hstab : σ • ({a, b} : Finset (Fin 5)) = {a, b}) (ha4 : a ≠ 4) (hb4 : b ≠ 4) :
    σ 4 ≠ a ∧ σ 4 ≠ b := by
  have ha := mem_finset_pair_of_smul_eq (x := a) hstab (by simp)
  have hb := mem_finset_pair_of_smul_eq (x := b) hstab (by simp)
  have hne : σ a ≠ σ b := σ.injective.ne hab
  rcases ha with ha' | ha' <;> rcases hb with hb' | hb'
  · exact absurd (ha'.trans hb'.symm) hne
  · exact ⟨fun h ↦ ha4 (σ.injective (ha'.trans h.symm)),
      fun h ↦ hb4 (σ.injective (hb'.trans h.symm))⟩
  · exact ⟨fun h ↦ hb4 (σ.injective (hb'.trans h.symm)),
      fun h ↦ ha4 (σ.injective (ha'.trans h.symm))⟩
  · exact absurd (ha'.trans hb'.symm) hne

/-- The triple `(10, 10, 30)` is index-realizable via `S₅` with `Stab({0, 1})` and
`Stab({2, 3})`. -/
theorem indexRealizable_ten_ten_thirty : IndexRealizable 10 10 30 := by
  let G := Equiv.Perm (Fin 5)
  let S₁ : Set.powersetCard (Fin 5) 2 :=
    Set.powersetCard.ofCard (s := ({0, 1} : Finset (Fin 5))) (by decide)
  let S₂ : Set.powersetCard (Fin 5) 2 :=
    Set.powersetCard.ofCard (s := ({2, 3} : Finset (Fin 5))) (by decide)
  let H : Subgroup G := MulAction.stabilizer G S₁
  let K : Subgroup G := MulAction.stabilizer G S₂
  have : MulAction.IsPretransitive G (Set.powersetCard (Fin 5) 2) :=
    Set.powersetCard.isPretransitive
  have hcardP : Nat.card (Set.powersetCard (Fin 5) 2) = 10 := by
    rw [Set.powersetCard.card, Nat.card_fin]
    decide
  have hHidx : H.index = 10 := by
    rw [MulAction.index_stabilizer_of_transitive G S₁, hcardP]
  have hKidx : K.index = 10 := by
    rw [MulAction.index_stabilizer_of_transitive G S₂, hcardP]
  have hcardG : Nat.card G = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  let e : Bool × Bool ≃ ↥(H ⊓ K) :=
    { toFun := fun b ↦ ⟨pairStabPerm b, by
        refine ⟨?_, ?_⟩
        · apply Subtype.ext
          rw [Set.powersetCard.coe_smul]
          exact pairStabPerm_mem_left b
        · apply Subtype.ext
          rw [Set.powersetCard.coe_smul]
          exact pairStabPerm_mem_right b⟩
      invFun := fun σ ↦ (decide ((σ : G) 0 = 1), decide ((σ : G) 2 = 3))
      left_inv := fun b ↦ by
        rcases b with ⟨_ | _, _ | _⟩ <;> decide
      right_inv := fun ⟨σ, hσH, hσK⟩ ↦ by
        apply Subtype.ext
        have hS₁ : σ • ({0, 1} : Finset (Fin 5)) = {0, 1} := by
          have h := congrArg Subtype.val hσH
          rwa [Set.powersetCard.coe_smul] at h
        have hS₂ : σ • ({2, 3} : Finset (Fin 5)) = {2, 3} := by
          have h := congrArg Subtype.val hσK
          rwa [Set.powersetCard.coe_smul] at h
        have h0 := mem_finset_pair_of_smul_eq hS₁ (by decide : (0 : Fin 5) ∈ ({0, 1} : Finset _))
        have h1 := mem_finset_pair_of_smul_eq hS₁ (by decide : (1 : Fin 5) ∈ ({0, 1} : Finset _))
        have h2 := mem_finset_pair_of_smul_eq hS₂ (by decide : (2 : Fin 5) ∈ ({2, 3} : Finset _))
        have h3 := mem_finset_pair_of_smul_eq hS₂ (by decide : (3 : Fin 5) ∈ ({2, 3} : Finset _))
        have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
        have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
        have h401 := ne_pair_of_smul_eq (by decide) hS₁ (by decide) (by decide)
        have h423 := ne_pair_of_smul_eq (by decide) hS₂ (by decide) (by decide)
        have h4 : σ 4 = 4 := by
          obtain ⟨v, hv⟩ : ∃ v : Fin 5, σ 4 = v := ⟨_, rfl⟩
          fin_cases v <;> simp_all
        apply Equiv.ext
        intro x
        have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by fin_cases x <;> simp
        rcases h0 with h0' | h0' <;> rcases h1 with h1' | h1' <;>
          rcases h2 with h2' | h2' <;> rcases h3 with h3' | h3' <;>
          first
          | exact absurd (h0'.trans h1'.symm) h01
          | exact absurd (h2'.trans h3'.symm) h23
          | (rcases hx with rfl | rfl | rfl | rfl | rfl <;>
              dsimp only <;>
              rw [h0', h2'] <;>
              (try rw [h1']) <;> (try rw [h3']) <;> (try rw [h4]) <;>
              decide) }
  have hcardHK : Nat.card ↥(H ⊓ K) = 4 := by
    rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hHKidx : (H ⊓ K).index = 30 := by
    have hmul := (H ⊓ K).index_mul_card
    rw [hcardHK, hcardG] at hmul
    omega
  exact indexRealizable_of_group (G := G) (H := H) (K := K) hHidx hKidx hHKidx

/-- The triple `(10, 5, 20)` is index-realizable as `(5, 5, 10) * (2, 1, 2)`. -/
theorem indexRealizable_ten_five_twenty : IndexRealizable 10 5 20 := by
  have h1 : IndexRealizable 5 5 (5 * 2) :=
    indexRealizable_mul_prime_of_dvd_totient (by omega) Nat.prime_two (by decide)
  have h2 := indexRealizable_mul_right (by omega : 0 < 2) (by omega : 0 < 1)
  simpa using indexRealizable_mul h1 h2

/-- The triple `(5, 10, 30)` is index-realizable via the family `(n, n * l, n * (n - 2) * l)`
at `n = 5` and `l = 2`. -/
theorem indexRealizable_five_ten_thirty : IndexRealizable 5 10 30 := by
  have h := (indexRealizable_mul_sub_two_mul_iff (n := 5) (l := 2) (by omega) (by omega)).mpr
    (Or.inr (by decide))
  simpa using h

/-- The triple `(10, 5, 30)` is index-realizable by symmetry from `(5, 10, 30)`. -/
theorem indexRealizable_ten_five_thirty : IndexRealizable 10 5 30 :=
  indexRealizable_comm.mp indexRealizable_five_ten_thirty

end SmallConstructions

section Classification

private theorem indexRealizable_of_prime_cycle_case {a b c p : ℕ}
    (hb : 0 < b) (hp : p.Prime) (hpa : p + 1 < a) (ha2p : a < 2 * p)
    (hadb : a ∣ p * b) (hc : c = p * b)
    (hno : ¬ (∃ q : ℕ, q.Prime ∧ q + 1 < a ∧ a < 2 * q ∧ a ∣ b ∧ c = q * b ∧
      ¬ (a.choose q ∣ b))) :
    IndexRealizable a b c := by
  have hndvd : ¬ p ∣ a := not_dvd_of_lt_two_mul (by omega) ha2p
  have hab : a ∣ b := (hp.coprime_iff_not_dvd.mpr hndvd).symm.dvd_of_dvd_mul_left hadb
  have hchoose : a.choose p ∣ b := by
    by_contra hnot
    exact hno ⟨p, hp, hpa, ha2p, hab, hc, hnot⟩
  rw [hc]
  exact (indexRealizable_filter_prime_cycle_iff hb hp hpa ha2p hadb).mpr hchoose

private theorem indexRealizable_of_le_ten_left {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ha10 : a ≤ 10)
    (hlcm : Nat.lcm a b ∣ c) (hle : c ≤ a * b)
    (hno : ¬ (∃ p : ℕ, p.Prime ∧ p + 1 < a ∧ a < 2 * p ∧ a ∣ b ∧ c = p * b ∧
      ¬ (a.choose p ∣ b))) :
    IndexRealizable a b c := by
  obtain ⟨d, hd⟩ := (Nat.dvd_lcm_right a b).trans hlcm
  have hc_eq : c = d * b := by rw [hd, mul_comm]
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at hc_eq; omega
    · exact h
  have hda_le : d ≤ a := by
    rw [hc_eq] at hle
    exact Nat.le_of_mul_le_mul_right hle hb
  by_cases hda : d ∣ a
  · have hcab : c ∣ a * b := by rw [hc_eq]; exact Nat.mul_dvd_mul_right hda b
    exact indexRealizable_of_lcm_dvd_of_dvd_mul ha hb hc hlcm hcab
  · have hd_gt1 : 1 < d := by
      rcases lt_trichotomy d 1 with hlt | rfl | hgt
      · omega
      · exact False.elim (hda (one_dvd a))
      · exact hgt
    have hd_lt : d < a := lt_of_le_of_ne hda_le (fun h ↦ hda (h ▸ dvd_refl a))
    have hadb : a ∣ d * b := by
      have ha_lcm := (Nat.dvd_lcm_left a b).trans hlcm
      rwa [hc_eq] at ha_lcm
    interval_cases a
    · omega
    · omega
    · have hd2 : d = 2 := by omega
      subst hd2
      rw [hc_eq]
      exact indexRealizable_filter_sub_one (by omega) hb hadb
    · interval_cases d
      · exact False.elim (hda (by decide))
      · rw [hc_eq]; exact indexRealizable_filter_sub_one (by omega) hb hadb
    · interval_cases d
      · rw [hc_eq]
        exact indexRealizable_filter_dvd_totient (by omega) hb Nat.prime_two
          (by decide) (by decide) hadb
      · exact indexRealizable_of_prime_cycle_case hb (by decide : Nat.Prime 3)
          (by omega) (by omega) hadb hc_eq hno
      · rw [hc_eq]; exact indexRealizable_filter_sub_one (by omega) hb hadb
    · interval_cases d
      · exact False.elim (hda (by decide))
      · exact False.elim (hda (by decide))
      · rw [hc_eq]; exact indexRealizable_filter_even_sub_two (by omega) ⟨3, rfl⟩ hb hadb
      · rw [hc_eq]; exact indexRealizable_filter_sub_one (by omega) hb hadb
    · interval_cases d
      · rw [hc_eq]
        exact indexRealizable_filter_dvd_totient (by omega) hb Nat.prime_two
          (by decide) (by decide) hadb
      · rw [hc_eq]
        exact indexRealizable_filter_dvd_totient (by omega) hb (by decide : Nat.Prime 3)
          (by decide) (by decide) hadb
      · obtain ⟨e, rfl⟩ := (by decide : Nat.Coprime 7 4).dvd_of_dvd_mul_left hadb
        have he : 0 < e := Nat.pos_of_mul_pos_left hb
        have h := indexRealizable_mul_unit_right he indexRealizable_seven_seven_twentyEight
        rwa [hc_eq, (by ring : 4 * (7 * e) = 28 * e)]
      · exact indexRealizable_of_prime_cycle_case hb (by decide : Nat.Prime 5)
          (by omega) (by omega) hadb hc_eq hno
      · rw [hc_eq]; exact indexRealizable_filter_sub_one (by omega) hb hadb
    · interval_cases d
      · exact False.elim (hda (by decide))
      · obtain ⟨e, rfl⟩ := (by decide : Nat.Coprime 8 3).dvd_of_dvd_mul_left hadb
        have he : 0 < e := Nat.pos_of_mul_pos_left hb
        have h := indexRealizable_mul_unit_right he indexRealizable_eight_eight_twentyFour
        rwa [hc_eq, (by ring : 3 * (8 * e) = 24 * e)]
      · exact False.elim (hda (by decide))
      · exact indexRealizable_of_prime_cycle_case hb (by decide : Nat.Prime 5)
          (by omega) (by omega) hadb hc_eq hno
      · rw [hc_eq]; exact indexRealizable_filter_even_sub_two (by omega) ⟨4, rfl⟩ hb hadb
      · rw [hc_eq]; exact indexRealizable_filter_sub_one (by omega) hb hadb
    · interval_cases d
      · rw [hc_eq]
        exact indexRealizable_filter_dvd_totient (by omega) hb Nat.prime_two
          (by decide) (by decide) hadb
      · exact False.elim (hda (by decide))
      · obtain ⟨e, rfl⟩ := (by decide : Nat.Coprime 9 4).dvd_of_dvd_mul_left hadb
        have he : 0 < e := Nat.pos_of_mul_pos_left hb
        have h := indexRealizable_mul_unit_right he indexRealizable_nine_nine_thirtySix
        rwa [hc_eq, (by ring : 4 * (9 * e) = 36 * e)]
      · exact indexRealizable_of_prime_cycle_case hb (by decide : Nat.Prime 5)
          (by omega) (by omega) hadb hc_eq hno
      · have hadb' : 3 * 3 ∣ 3 * (2 * b) := by
          rwa [show (9 : ℕ) = 3 * 3 from rfl, show 6 * b = 3 * (2 * b) by ring] at hadb
        have h3 : 3 ∣ 2 * b := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 3) hadb'
        obtain ⟨e, rfl⟩ := (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3
        have he : 0 < e := Nat.pos_of_mul_pos_left hb
        have h := indexRealizable_mul_unit_right he indexRealizable_nine_three_eighteen
        rwa [hc_eq, (by ring : 6 * (3 * e) = 18 * e)]
      · exact indexRealizable_of_prime_cycle_case hb (by decide : Nat.Prime 7)
          (by omega) (by omega) hadb hc_eq hno
      · rw [hc_eq]; exact indexRealizable_filter_sub_one (by omega) hb hadb
    · interval_cases d
      · exact False.elim (hda (by decide))
      · obtain ⟨e, rfl⟩ := (by decide : Nat.Coprime 10 3).dvd_of_dvd_mul_left hadb
        have he : 0 < e := Nat.pos_of_mul_pos_left hb
        have h := indexRealizable_mul_unit_right he indexRealizable_ten_ten_thirty
        rwa [hc_eq, (by ring : 3 * (10 * e) = 30 * e)]
      · have hadb' : 2 * 5 ∣ 2 * (2 * b) := by
          rwa [show (10 : ℕ) = 2 * 5 from rfl, show 4 * b = 2 * (2 * b) by ring] at hadb
        have h5 : 5 ∣ 2 * b := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) hadb'
        obtain ⟨e, rfl⟩ := (by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left h5
        have he : 0 < e := Nat.pos_of_mul_pos_left hb
        have h := indexRealizable_mul_unit_right he indexRealizable_ten_five_twenty
        rwa [hc_eq, (by ring : 4 * (5 * e) = 20 * e)]
      · exact False.elim (hda (by decide))
      · have hadb' : 2 * 5 ∣ 2 * (3 * b) := by
          rwa [show (10 : ℕ) = 2 * 5 from rfl, show 6 * b = 2 * (3 * b) by ring] at hadb
        have h5 : 5 ∣ 3 * b := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) hadb'
        obtain ⟨e, rfl⟩ := (by decide : Nat.Coprime 5 3).dvd_of_dvd_mul_left h5
        have he : 0 < e := Nat.pos_of_mul_pos_left hb
        have h := indexRealizable_mul_unit_right he indexRealizable_ten_five_thirty
        rwa [hc_eq, (by ring : 6 * (5 * e) = 30 * e)]
      · exact indexRealizable_of_prime_cycle_case hb (by decide : Nat.Prime 7)
          (by omega) (by omega) hadb hc_eq hno
      · rw [hc_eq]; exact indexRealizable_filter_even_sub_two (by omega) ⟨5, rfl⟩ hb hadb
      · rw [hc_eq]; exact indexRealizable_filter_sub_one (by omega) hb hadb

private theorem not_prime_cycle_obstruction_of_indexRealizable {a b c : ℕ}
    (hb : 0 < b) (h : IndexRealizable a b c) :
    ¬ (∃ p : ℕ, p.Prime ∧ p + 1 < a ∧ a < 2 * p ∧ a ∣ b ∧ c = p * b ∧
      ¬ (a.choose p ∣ b)) := by
  rintro ⟨p, hp, hpa, ha2p, hab, rfl, hndvd⟩
  have hiff := indexRealizable_filter_prime_cycle_iff hb hp hpa ha2p (dvd_mul_of_dvd_right hab p)
  exact hndvd (hiff.mp h)

/-- Complete classification of index-realizable triples `(a, b, c)` of positive integers with
`min a b ≤ 10`. -/
theorem indexRealizable_iff_of_min_le_ten {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hmin : min a b ≤ 10) :
    IndexRealizable a b c ↔
      Nat.lcm a b ∣ c ∧ c ≤ a * b ∧
        ¬ (∃ p : ℕ, p.Prime ∧ p + 1 < a ∧ a < 2 * p ∧ a ∣ b ∧ c = p * b ∧
          ¬ (a.choose p ∣ b)) ∧
        ¬ (∃ p : ℕ, p.Prime ∧ p + 1 < b ∧ b < 2 * p ∧ b ∣ a ∧ c = p * a ∧
          ¬ (b.choose p ∣ a)) := by
  constructor
  · intro h
    obtain ⟨hlcm, hle⟩ := necessary_conditions h
    refine ⟨hlcm, hle, not_prime_cycle_obstruction_of_indexRealizable hb h, ?_⟩
    exact not_prime_cycle_obstruction_of_indexRealizable ha (indexRealizable_comm.mp h)
  · rintro ⟨hlcm, hle, hno_a, hno_b⟩
    rcases min_le_iff.mp hmin with ha10 | hb10
    · exact indexRealizable_of_le_ten_left ha hb hc ha10 hlcm hle hno_a
    · exact indexRealizable_comm.mpr
        (indexRealizable_of_le_ten_left hb ha hc hb10
          (by rwa [Nat.lcm_comm]) (by rwa [mul_comm]) hno_b)

private theorem prime_cycle_obstruction_iff_explicit {a b c : ℕ}
    (hb : 0 < b) (hmin : min a b ≤ 10) :
    (∃ p : ℕ, p.Prime ∧ p + 1 < a ∧ a < 2 * p ∧ a ∣ b ∧ c = p * b ∧
        ¬ (a.choose p ∣ b)) ↔
      (a = 5 ∧ 5 ∣ b ∧ c = 3 * b ∧ ¬ 10 ∣ b) ∨
      (a = 7 ∧ 7 ∣ b ∧ c = 5 * b ∧ ¬ 21 ∣ b) ∨
      (a = 8 ∧ 8 ∣ b ∧ c = 5 * b ∧ ¬ 56 ∣ b) ∨
      (a = 9 ∧ 9 ∣ b ∧ c = 5 * b ∧ ¬ 126 ∣ b) ∨
      (a = 9 ∧ 9 ∣ b ∧ c = 7 * b ∧ ¬ 36 ∣ b) ∨
      (a = 10 ∧ 10 ∣ b ∧ c = 7 * b ∧ ¬ 120 ∣ b) := by
  constructor
  · rintro ⟨p, hp, hpa, ha2p, hab, rfl, hndvd⟩
    have hale : a ≤ b := Nat.le_of_dvd hb hab
    have ha10 : a ≤ 10 := by omega
    have hplt : p < 9 := by omega
    interval_cases a <;> interval_cases p <;>
      (try omega) <;>
      (try exact False.elim ((by decide : ¬ Nat.Prime _) hp))
    · rw [show Nat.choose 5 3 = 10 from by decide] at hndvd
      exact Or.inl ⟨rfl, hab, rfl, hndvd⟩
    · rw [show Nat.choose 7 5 = 21 from by decide] at hndvd
      exact Or.inr (Or.inl ⟨rfl, hab, rfl, hndvd⟩)
    · rw [show Nat.choose 8 5 = 56 from by decide] at hndvd
      exact Or.inr (Or.inr (Or.inl ⟨rfl, hab, rfl, hndvd⟩))
    · rw [show Nat.choose 9 5 = 126 from by decide] at hndvd
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hab, rfl, hndvd⟩)))
    · rw [show Nat.choose 9 7 = 36 from by decide] at hndvd
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hab, rfl, hndvd⟩))))
    · rw [show Nat.choose 10 7 = 120 from by decide] at hndvd
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hab, rfl, hndvd⟩))))
  · rintro (⟨rfl, hab, rfl, hndvd⟩ | ⟨rfl, hab, rfl, hndvd⟩ | ⟨rfl, hab, rfl, hndvd⟩ |
      ⟨rfl, hab, rfl, hndvd⟩ | ⟨rfl, hab, rfl, hndvd⟩ | ⟨rfl, hab, rfl, hndvd⟩)
    · refine ⟨3, by decide, by omega, by omega, hab, rfl, ?_⟩
      simpa only [show Nat.choose 5 3 = 10 from by decide] using hndvd
    · refine ⟨5, by decide, by omega, by omega, hab, rfl, ?_⟩
      simpa only [show Nat.choose 7 5 = 21 from by decide] using hndvd
    · refine ⟨5, by decide, by omega, by omega, hab, rfl, ?_⟩
      simpa only [show Nat.choose 8 5 = 56 from by decide] using hndvd
    · refine ⟨5, by decide, by omega, by omega, hab, rfl, ?_⟩
      simpa only [show Nat.choose 9 5 = 126 from by decide] using hndvd
    · refine ⟨7, by decide, by omega, by omega, hab, rfl, ?_⟩
      simpa only [show Nat.choose 9 7 = 36 from by decide] using hndvd
    · refine ⟨7, by decide, by omega, by omega, hab, rfl, ?_⟩
      simpa only [show Nat.choose 10 7 = 120 from by decide] using hndvd

/-- Explicit classification of index-realizable triples `(a, b, c)` of positive integers with
`min a b ≤ 10`, listing the six primitive obstruction families `(5, 3, 10)`, `(7, 5, 21)`,
`(8, 5, 56)`, `(9, 5, 126)`, `(9, 7, 36)`, `(10, 7, 120)` and their swaps. -/
theorem indexRealizable_iff_explicit_of_min_le_ten {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hmin : min a b ≤ 10) :
    IndexRealizable a b c ↔
      Nat.lcm a b ∣ c ∧ c ≤ a * b ∧
        ¬ (a = 5 ∧ 5 ∣ b ∧ c = 3 * b ∧ ¬ 10 ∣ b) ∧
        ¬ (a = 7 ∧ 7 ∣ b ∧ c = 5 * b ∧ ¬ 21 ∣ b) ∧
        ¬ (a = 8 ∧ 8 ∣ b ∧ c = 5 * b ∧ ¬ 56 ∣ b) ∧
        ¬ (a = 9 ∧ 9 ∣ b ∧ c = 5 * b ∧ ¬ 126 ∣ b) ∧
        ¬ (a = 9 ∧ 9 ∣ b ∧ c = 7 * b ∧ ¬ 36 ∣ b) ∧
        ¬ (a = 10 ∧ 10 ∣ b ∧ c = 7 * b ∧ ¬ 120 ∣ b) ∧
        ¬ (b = 5 ∧ 5 ∣ a ∧ c = 3 * a ∧ ¬ 10 ∣ a) ∧
        ¬ (b = 7 ∧ 7 ∣ a ∧ c = 5 * a ∧ ¬ 21 ∣ a) ∧
        ¬ (b = 8 ∧ 8 ∣ a ∧ c = 5 * a ∧ ¬ 56 ∣ a) ∧
        ¬ (b = 9 ∧ 9 ∣ a ∧ c = 5 * a ∧ ¬ 126 ∣ a) ∧
        ¬ (b = 9 ∧ 9 ∣ a ∧ c = 7 * a ∧ ¬ 36 ∣ a) ∧
        ¬ (b = 10 ∧ 10 ∣ a ∧ c = 7 * a ∧ ¬ 120 ∣ a) := by
  have h1 := not_congr (prime_cycle_obstruction_iff_explicit (a := a) (b := b) (c := c) hb hmin)
  have h2 := not_congr (prime_cycle_obstruction_iff_explicit (a := b) (b := a) (c := c) ha
    (by rwa [min_comm]))
  simp only [not_or] at h1 h2
  rw [indexRealizable_iff_of_min_le_ten ha hb hc hmin, h1, h2]
  simp only [and_assoc]

end Classification

section ErrataCounterexamples

/-- The triple `(7, 21, 105)` is index-realizable via the family `(n, n * l, n * (n - 2) * l)`
at `n = 7` and `l = 3`. -/
theorem indexRealizable_seven_twentyOne_hundredFive : IndexRealizable 7 21 105 := by
  have h := (indexRealizable_mul_sub_two_mul_iff (n := 7) (l := 3) (by omega) (by omega)).mpr
    (Or.inr (by decide))
  simpa using h

/-- The triple `(9, 36, 252)` is index-realizable via the family `(n, n * l, n * (n - 2) * l)`
at `n = 9` and `l = 4`. -/
theorem indexRealizable_nine_thirtySix_twoHundredFiftyTwo : IndexRealizable 9 36 252 := by
  have h := (indexRealizable_mul_sub_two_mul_iff (n := 9) (l := 4) (by omega) (by omega)).mpr
    (Or.inr (by decide))
  simpa using h

/-- Refutation of the universal odd-`a` non-realizability claim for `(a, a * e, a * (a - 2) * e)`:
`(5, 10, 30)` is index-realizable even though `a = 5` is odd. -/
theorem not_case3_odd_claim :
    ¬ (∀ a e : ℕ, 2 < a → Odd a → 0 < e → ¬ IndexRealizable a (a * e) (a * (a - 2) * e)) := by
  intro h
  exact h 5 2 (by omega) ⟨2, rfl⟩ (by omega) indexRealizable_five_ten_thirty

end ErrataCounterexamples

end Papers.arxiv_2511_22750
