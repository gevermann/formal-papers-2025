module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Chhajer, Sumana Hatui, Palash
   Sharma, "Finite groups with nearly half as many cyclic subgroups as elements",
   arXiv:2506.21163, https://arxiv.org/abs/2506.21163v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ElementOrderSum.CyclicSubgroupNum

import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_21163.KeyStep
import Papers.arxiv_2506_21163.TwoGroupUniqueInv

/-!
# Excess-Sum Dichotomy and Eliminations for $|C(G)| = |G| / 2$ and $\mathcal{O}_2(G) = 3$

This module formalizes Properties $(P_1)$ and $(P_2)$, the impossibility of $(P_1)$, and the
elimination of cyclic subgroups of orders $10$, $5$, and mixed $\{8, 12\}$ under $(P_2)$ from
Chhajer, Hatui, and Sharma (*Finite groups with nearly half as many cyclic subgroups as elements*,
`arXiv:2506.21163v2`), proved under standard Lean axioms:

* `PropertyP1`, `PropertyP2`, and `half_card_numInvolutions_three_iff_propertyP1_or_propertyP2`:
  the excess-sum dichotomy for $2 |C(G)| = |G|$ and $\mathcal{O}_2(G) = 3$.
* `lemma4`, `not_propertyP1`, and `half_card_numInvolutions_three_iff_propertyP2`: nonexistence
  of finite groups satisfying `PropertyP1`.
* `lemma5` and `cyclicSubgroupCount_eight_or_twelve_of_propertyP2`: elimination of cyclic
  subgroups of orders $10$, $5$, and mixed $\{8, 12\}$ under `PropertyP2`.

## Main declarations

* `Papers.arxiv_2506_21163.PropertyP1`, `Papers.arxiv_2506_21163.propertyP1_def`,
  `Papers.arxiv_2506_21163.PropertyP2`, `Papers.arxiv_2506_21163.propertyP2_def`
* `Papers.arxiv_2506_21163.cyclicSubgroupCount_eq_zero_of_propertyP1`,
  `Papers.arxiv_2506_21163.cyclicSubgroupCount_eq_zero_of_propertyP2`,
  `Papers.arxiv_2506_21163.orderOf_mem_of_propertyP2`
* `Papers.arxiv_2506_21163.half_card_numInvolutions_three_iff_propertyP1_or_propertyP2`,
  `Papers.arxiv_2506_21163.half_card_numInvolutions_three_iff_propertyP2`
* `Papers.arxiv_2506_21163.lemma4`, `Papers.arxiv_2506_21163.not_propertyP1`
* `Papers.arxiv_2506_21163.lemma5`,
  `Papers.arxiv_2506_21163.cyclicSubgroupCount_eight_or_twelve_of_propertyP2`

## Source correspondence

Citing `Classification.tex` (`arXiv:2506.21163v2`):
* Section 3.2 (`\label{o2(G)=3, |G|/2}`, lines 423–453): `PropertyP1`, `PropertyP2`,
  `half_card_numInvolutions_three_iff_propertyP1_or_propertyP2`.
* `\label{lemma4}` (lines 455–461): `lemma4`, `not_propertyP1`,
  `half_card_numInvolutions_three_iff_propertyP2`.
* `\label{lemma5}` (lines 463–495): `lemma5`, `cyclicSubgroupCount_eight_or_twelve_of_propertyP2`.
-/

public section

namespace Papers.arxiv_2506_21163

/-! ### 1. Properties $(P_1)$ and $(P_2)$ and Excess-Sum Dichotomy -/

section PropertyP1AndP2

/-- Property $(P_1)$ for a group $G$: $\mathcal{O}_2(G) = 3$, there is a unique cyclic
subgroup of order $d$ with $\varphi(d) = 6$, and $2(n_3(G) + n_4(G) + n_6(G) + 5) = |G|$. -/
@[expose] def PropertyP1 (G : Type*) [Group G] : Prop :=
  Group.numInvolutions G = 3 ∧
    (Group.cyclicSubgroupCount G 7 + Group.cyclicSubgroupCount G 9 +
      Group.cyclicSubgroupCount G 14 + Group.cyclicSubgroupCount G 18 = 1) ∧
    2 * (Group.cyclicSubgroupCount G 3 + Group.cyclicSubgroupCount G 4 +
      Group.cyclicSubgroupCount G 6 + 5) = Nat.card G

/-- Definitional unfolding of `PropertyP1`. -/
theorem propertyP1_def (G : Type*) [Group G] :
    PropertyP1 G ↔
      Group.numInvolutions G = 3 ∧
        (Group.cyclicSubgroupCount G 7 + Group.cyclicSubgroupCount G 9 +
          Group.cyclicSubgroupCount G 14 + Group.cyclicSubgroupCount G 18 = 1) ∧
        2 * (Group.cyclicSubgroupCount G 3 + Group.cyclicSubgroupCount G 4 +
          Group.cyclicSubgroupCount G 6 + 5) = Nat.card G :=
  Iff.rfl

/-- Property $(P_2)$ for a group $G$: $\mathcal{O}_2(G) = 3$, there are exactly two cyclic
subgroups of orders $d$ with $\varphi(d) = 4$, and $2(n_3(G) + n_4(G) + n_6(G) + 6) = |G|$. -/
@[expose] def PropertyP2 (G : Type*) [Group G] : Prop :=
  Group.numInvolutions G = 3 ∧
    (Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
      Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12 = 2) ∧
    2 * (Group.cyclicSubgroupCount G 3 + Group.cyclicSubgroupCount G 4 +
      Group.cyclicSubgroupCount G 6 + 6) = Nat.card G

/-- Definitional unfolding of `PropertyP2`. -/
theorem propertyP2_def (G : Type*) [Group G] :
    PropertyP2 G ↔
      Group.numInvolutions G = 3 ∧
        (Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
          Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12 = 2) ∧
        2 * (Group.cyclicSubgroupCount G 3 + Group.cyclicSubgroupCount G 4 +
          Group.cyclicSubgroupCount G 6 + 6) = Nat.card G :=
  Iff.rfl

private lemma cyclicSubgroupCount_eq_zero_of_not_dvd {G : Type*} [Group G]
    {d : ℕ} (hd : ¬ d ∣ Nat.card G) : Group.cyclicSubgroupCount G d = 0 := by
  rw [Group.cyclicSubgroupCount_def]
  have : IsEmpty {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
    ⟨fun ⟨H, _, hcard⟩ ↦ hd (hcard ▸ Subgroup.card_subgroup_dvd_card H)⟩
  exact Nat.card_of_isEmpty

private lemma cyclicSubgroupCount_pos_of_orderOf {G : Type*} [Group G] [Finite G] (x : G) :
    0 < Group.cyclicSubgroupCount G (orderOf x) := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have : Finite {H : Subgroup G // IsCyclic H ∧ Nat.card H = orderOf x} := Subtype.finite
  have : Nonempty {H : Subgroup G // IsCyclic H ∧ Nat.card H = orderOf x} :=
    ⟨⟨Subgroup.zpowers x, inferInstance, Nat.card_zpowers x⟩⟩
  rw [Group.cyclicSubgroupCount_def]; exact Nat.card_pos

private lemma sum_divisors_gt_two_decomp {G : Type*} [Group G] [Finite G] (c : ℕ → ℕ)
    (hc : ∀ d₁ d₂, d₁.totient = d₂.totient → c d₁ = c d₂) :
    ∑ d ∈ (Nat.card G).divisors.filter (2 < ·), c d * Group.cyclicSubgroupCount G d =
      c 3 * (Group.cyclicSubgroupCount G 3 + Group.cyclicSubgroupCount G 4 +
          Group.cyclicSubgroupCount G 6) +
        c 5 * (Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
          Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12) +
        c 7 * (Group.cyclicSubgroupCount G 7 + Group.cyclicSubgroupCount G 9 +
          Group.cyclicSubgroupCount G 14 + Group.cyclicSubgroupCount G 18) +
        ∑ d ∈ ((Nat.card G).divisors.filter (2 < ·)).filter
            (fun d ↦ d.totient ≠ 2 ∧ d.totient ≠ 4 ∧ d.totient ≠ 6),
          c d * Group.cyclicSubgroupCount G d := by
  classical
  let S := (Nat.card G).divisors.filter (2 < ·)
  have hsub : ∀ (A : Finset ℕ) (k : ℕ),
      (∀ x, (2 < x ∧ x.totient = k) ↔ x ∈ A) → ∀ a ∈ A, a.totient = k →
      ∑ x ∈ S.filter (fun x ↦ x.totient = k), c x * Group.cyclicSubgroupCount G x =
        c a * ∑ x ∈ A, Group.cyclicSubgroupCount G x := fun A k hiff a _ ha_tot ↦ by
    rw [Finset.sum_congr rfl fun x hx ↦ by
      rw [hc x a ((Finset.mem_filter.mp hx).2.trans ha_tot.symm)], ← Finset.mul_sum]
    exact congrArg (c a * ·) <| Finset.sum_subset_zero_on_sdiff
      (fun x hx ↦ by
        rw [Finset.mem_filter, Finset.mem_filter] at hx
        exact (hiff x).mp ⟨hx.1.2, hx.2⟩)
      (fun x hx ↦ by
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors] at hx
        have hxA := (hiff x).mpr hx.1
        exact cyclicSubgroupCount_eq_zero_of_not_dvd fun hdvd ↦
          hx.2 ⟨⟨⟨hdvd, Nat.card_pos.ne'⟩, hxA.1⟩, hxA.2⟩)
      fun _ _ ↦ rfl
  have hdisj24 : Disjoint (S.filter (fun d ↦ d.totient = 2)) (S.filter (fun d ↦ d.totient = 4)) :=
    Finset.disjoint_left.mpr fun d h2 h4 ↦ by rw [Finset.mem_filter] at h2 h4; omega
  have hdisj246 : Disjoint
      (S.filter (fun d ↦ d.totient = 2) ∪ S.filter (fun d ↦ d.totient = 4))
      (S.filter (fun d ↦ d.totient = 6)) :=
    Finset.disjoint_left.mpr fun d h24 h6 ↦ by
      have h6' := (Finset.mem_filter.mp h6).2
      rcases Finset.mem_union.mp h24 with h2 | h4
      · exact absurd ((Finset.mem_filter.mp h2).2.symm.trans h6') (by decide)
      · exact absurd ((Finset.mem_filter.mp h4).2.symm.trans h6') (by decide)
  have hunion :
      (S.filter (fun d ↦ d.totient = 2) ∪ S.filter (fun d ↦ d.totient = 4)) ∪
          S.filter (fun d ↦ d.totient = 6) =
        S.filter (fun d ↦ ¬ (d.totient ≠ 2 ∧ d.totient ≠ 4 ∧ d.totient ≠ 6)) := by
    ext d; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hsplit : ∑ d ∈ S, c d * Group.cyclicSubgroupCount G d =
      (∑ d ∈ S.filter (fun d ↦ d.totient = 2), c d * Group.cyclicSubgroupCount G d) +
        (∑ d ∈ S.filter (fun d ↦ d.totient = 4), c d * Group.cyclicSubgroupCount G d) +
        (∑ d ∈ S.filter (fun d ↦ d.totient = 6), c d * Group.cyclicSubgroupCount G d) +
        (∑ d ∈ S.filter (fun d ↦ d.totient ≠ 2 ∧ d.totient ≠ 4 ∧ d.totient ≠ 6),
          c d * Group.cyclicSubgroupCount G d) := by
    rw [← Finset.sum_union hdisj24, ← Finset.sum_union hdisj246, hunion,
      Finset.sum_filter_not_add_sum_filter]
  have hs2 := hsub {3, 4, 6} 2
    (fun x ↦ by rw [totient_eq_two_iff]; simp; omega) 3 (by simp) (by decide)
  have hs4 := hsub {5, 8, 10, 12} 4
    (fun x ↦ by rw [totient_eq_four_iff]; simp; omega) 5 (by simp) (by decide)
  have hs6 := hsub {7, 9, 14, 18} 6
    (fun x ↦ by rw [totient_eq_six_iff]; simp; omega) 7 (by simp) (by decide)
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), ← add_assoc] at hs2
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), ← add_assoc, ← add_assoc] at hs4
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), ← add_assoc, ← add_assoc] at hs6
  rw [hsplit, hs2, hs4, hs6]

private lemma cyclicSubgroupCount_eq_zero_of_rest {G : Type*} [Group G] [Finite G] {d : ℕ}
    (hd2 : 2 < d) (hdvd : d ∣ Nat.card G) (ht2 : d.totient ≠ 2) (ht4 : d.totient ≠ 4)
    (ht6 : d.totient ≠ 6)
    (hrest : ∑ x ∈ ((Nat.card G).divisors.filter (2 < ·)).filter
      (fun x ↦ x.totient ≠ 2 ∧ x.totient ≠ 4 ∧ x.totient ≠ 6),
      x.totient * Group.cyclicSubgroupCount G x = 0) : Group.cyclicSubgroupCount G d = 0 :=
  (mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hrest d (Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, Nat.card_pos.ne'⟩, hd2⟩,
      ht2, ht4, ht6⟩))).resolve_left (Nat.totient_pos.mpr (by omega)).ne'

/-- In a finite group $G$ satisfying `PropertyP1`, every divisor $d > 2$ with
$\varphi(d) \notin \{2, 6\}$ satisfies $n_d(G) = 0$. -/
theorem cyclicSubgroupCount_eq_zero_of_propertyP1 {G : Type*} [Group G] [Finite G]
    (hP1 : PropertyP1 G) {d : ℕ} (hd2 : 2 < d) (ht2 : d.totient ≠ 2) (ht6 : d.totient ≠ 6) :
    Group.cyclicSubgroupCount G d = 0 := by
  by_cases hdvd : d ∣ Nat.card G
  · obtain ⟨hinv, h6, h2⟩ := hP1
    have hnat := Group.natCard_eq_one_add_numInvolutions_add_sum G
    rw [sum_divisors_gt_two_decomp Nat.totient (fun _ _ h ↦ h)] at hnat
    simp only [show (3 : ℕ).totient = 2 by decide, show (5 : ℕ).totient = 4 by decide,
      show (7 : ℕ).totient = 6 by decide, hinv, h6] at hnat
    by_cases ht4 : d.totient = 4
    · rcases totient_eq_four_iff.mp ht4 with rfl | rfl | rfl | rfl <;> omega
    · exact cyclicSubgroupCount_eq_zero_of_rest hd2 hdvd ht2 ht4 ht6 (by omega)
  · exact cyclicSubgroupCount_eq_zero_of_not_dvd hdvd

/-- In a finite group $G$ satisfying `PropertyP2`, every divisor $d > 2$ with
$\varphi(d) \notin \{2, 4\}$ satisfies $n_d(G) = 0$. -/
theorem cyclicSubgroupCount_eq_zero_of_propertyP2 {G : Type*} [Group G] [Finite G]
    (hP2 : PropertyP2 G) {d : ℕ} (hd2 : 2 < d) (ht2 : d.totient ≠ 2) (ht4 : d.totient ≠ 4) :
    Group.cyclicSubgroupCount G d = 0 := by
  by_cases hdvd : d ∣ Nat.card G
  · obtain ⟨hinv, h4, h2⟩ := hP2
    have hnat := Group.natCard_eq_one_add_numInvolutions_add_sum G
    rw [sum_divisors_gt_two_decomp Nat.totient (fun _ _ h ↦ h)] at hnat
    simp only [show (3 : ℕ).totient = 2 by decide, show (5 : ℕ).totient = 4 by decide,
      show (7 : ℕ).totient = 6 by decide, hinv, h4] at hnat
    by_cases ht6 : d.totient = 6
    · rcases totient_eq_six_iff.mp ht6 with rfl | rfl | rfl | rfl <;> omega
    · exact cyclicSubgroupCount_eq_zero_of_rest hd2 hdvd ht2 ht4 ht6 (by omega)
  · exact cyclicSubgroupCount_eq_zero_of_not_dvd hdvd

/-- In a finite group $G$ satisfying `PropertyP2`, every element $x \in G$ has order in
$\{1, 2, 3, 4, 6, 5, 8, 10, 12\}$. -/
theorem orderOf_mem_of_propertyP2 {G : Type*} [Group G] [Finite G] (hP2 : PropertyP2 G) (x : G) :
    orderOf x ∈ ({1, 2, 3, 4, 6, 5, 8, 10, 12} : Finset ℕ) := by
  have hpos : 0 < orderOf x := orderOf_pos x
  by_cases hle : orderOf x ≤ 2
  · interval_cases h : orderOf x <;> simp
  · have h2lt : 2 < orderOf x := by omega
    have hc_pos := cyclicSubgroupCount_pos_of_orderOf x
    have h24 : (orderOf x).totient = 2 ∨ (orderOf x).totient = 4 := by
      by_contra hnot; push Not at hnot
      exact absurd (cyclicSubgroupCount_eq_zero_of_propertyP2 hP2 h2lt hnot.1 hnot.2) (by omega)
    rcases h24 with ht2 | ht4
    · rcases totient_eq_two_iff.mp ht2 with h | h | h <;> rw [h] <;> simp
    · rcases totient_eq_four_iff.mp ht4 with h | h | h | h <;> rw [h] <;> simp

/-- A finite group $G$ satisfies $2 |C(G)| = |G|$ and $\mathcal{O}_2(G) = 3$ if and only if $G$
satisfies `PropertyP1` or `PropertyP2`. -/
theorem half_card_numInvolutions_three_iff_propertyP1_or_propertyP2
    (G : Type*) [Group G] [Finite G] :
    (2 * Group.numCyclicSubgroups G = Nat.card G ∧ Group.numInvolutions G = 3) ↔
      PropertyP1 G ∨ PropertyP2 G := by
  let R := ((Nat.card G).divisors.filter (2 < ·)).filter
    (fun d ↦ d.totient ≠ 2 ∧ d.totient ≠ 4 ∧ d.totient ≠ 6)
  have hpart := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
  have h1 := sum_divisors_gt_two_decomp (G := G) (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
  simp only [one_mul] at h1; rw [h1] at hpart
  constructor
  · rintro ⟨hcyc, hinv⟩
    have hex := keyStep_excess_sum G
    rw [sum_divisors_gt_two_decomp (fun d ↦ d.totient - 2) (fun _ _ h ↦ by rw [h]),
      hcyc, hinv] at hex
    simp only [show (3 : ℕ).totient - 2 = 0 by decide, show (5 : ℕ).totient - 2 = 2 by decide,
      show (7 : ℕ).totient - 2 = 4 by decide, zero_mul, zero_add] at hex
    have hR_le : ∑ x ∈ R, (x.totient - 2) * Group.cyclicSubgroupCount G x ≤ 4 := by
      dsimp only [R]; omega
    have hR0 : ∀ d ∈ R, Group.cyclicSubgroupCount G d = 0 := fun d hd ↦ by
      have hd2 : 2 < d := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
      have ht := (Finset.mem_filter.mp hd).2
      obtain ⟨k, hk⟩ := totient_even_of_two_lt hd2
      have h6le : 6 ≤ d.totient - 2 := by have := two_le_totient_of_two_lt hd2; omega
      have hle4 : (d.totient - 2) * Group.cyclicSubgroupCount G d ≤ 4 :=
        (Finset.single_le_sum (f := fun x ↦ (x.totient - 2) * Group.cyclicSubgroupCount G x)
          (fun _ _ ↦ Nat.zero_le _) hd).trans hR_le
      have := (Nat.mul_le_mul_right _ h6le).trans hle4; omega
    rw [Finset.sum_eq_zero fun d hd ↦ by rw [hR0 d hd, mul_zero]] at hex
    rw [hinv, Finset.sum_eq_zero hR0] at hpart
    rcases (by omega :
        (Group.cyclicSubgroupCount G 7 + Group.cyclicSubgroupCount G 9 +
            Group.cyclicSubgroupCount G 14 + Group.cyclicSubgroupCount G 18 = 1 ∧
          Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
            Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12 = 0) ∨
        (Group.cyclicSubgroupCount G 7 + Group.cyclicSubgroupCount G 9 +
            Group.cyclicSubgroupCount G 14 + Group.cyclicSubgroupCount G 18 = 0 ∧
          Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
            Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12 = 2)) with
      ⟨h6, h4⟩ | ⟨h6, h4⟩
    · exact Or.inl ⟨hinv, h6, by omega⟩
    · exact Or.inr ⟨hinv, h4, by omega⟩
  · rintro (hP1 | hP2)
    · have h0 := fun d ↦ cyclicSubgroupCount_eq_zero_of_propertyP1 hP1 (d := d)
      have h40 : Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
          Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12 = 0 := by
        rw [h0 5 (by decide) (by decide) (by decide), h0 8 (by decide) (by decide) (by decide),
          h0 10 (by decide) (by decide) (by decide), h0 12 (by decide) (by decide) (by decide)]
      have hR : ∑ d ∈ R, Group.cyclicSubgroupCount G d = 0 := Finset.sum_eq_zero fun d hd ↦
        h0 d (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
          (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2.2
      obtain ⟨hinv, h6, h2⟩ := hP1; rw [hinv, h40, h6, hR] at hpart; exact ⟨by omega, hinv⟩
    · have h0 := fun d ↦ cyclicSubgroupCount_eq_zero_of_propertyP2 hP2 (d := d)
      have h60 : Group.cyclicSubgroupCount G 7 + Group.cyclicSubgroupCount G 9 +
          Group.cyclicSubgroupCount G 14 + Group.cyclicSubgroupCount G 18 = 0 := by
        rw [h0 7 (by decide) (by decide) (by decide), h0 9 (by decide) (by decide) (by decide),
          h0 14 (by decide) (by decide) (by decide), h0 18 (by decide) (by decide) (by decide)]
      have hR : ∑ d ∈ R, Group.cyclicSubgroupCount G d = 0 := Finset.sum_eq_zero fun d hd ↦
        h0 d (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
          (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2.1
      obtain ⟨hinv, h4, h2⟩ := hP2; rw [hinv, h4, h60, hR] at hpart; exact ⟨by omega, hinv⟩

end PropertyP1AndP2

/-! ### 2. Impossibility of Property $(P_1)$ -/

section EliminationOfPropertyP1

private lemma exists_orderOf_two_mul_or_le_numInvolutions_of_normalizes
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [IsCyclic N] {m : ℕ}
    (hm_odd : Odd m) (hm_pos : 1 < m) (hN : Nat.card N = m)
    (hsq_mod : ∀ u < m, u ≠ 0 → m ∣ u * u - 1 → u = 1 ∨ u = m - 1)
    {t : G} (ht : Group.IsInvolution t) (hnorm : ∀ x ∈ N, t * x * t⁻¹ ∈ N) :
    (∃ a ∈ N, orderOf (a * t) = 2 * m) ∨ m ≤ Group.numInvolutions G := by
  have ht2 : t ^ 2 = 1 := ht.sq_eq_one
  obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := N)
  let a : G := x.1
  have ha_ord : orderOf a = m := (Subgroup.orderOf_coe x).trans (hx.trans hN)
  have hN_eq : N = Subgroup.zpowers a :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.2)
      (by rw [Nat.card_zpowers, ha_ord, hN])).symm
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hN_eq ▸ hnorm a x.2)
  rw [← zpow_mod_orderOf a k, ha_ord] at hk
  have hm_int : (0 : ℤ) < (m : ℤ) := by omega
  obtain ⟨u, hu_eq⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k hm_int.ne')
  have hu_lt : u < m := by have := Int.emod_lt_of_pos k hm_int; omega
  have hconj : t * a * t⁻¹ = a ^ u := by rw [← hk, hu_eq, zpow_natCast]
  have hau2 : a ^ (u * u) = a := by
    calc a ^ (u * u) = (t * a * t⁻¹) ^ u := by rw [pow_mul, hconj]
      _ = t * a ^ u * t⁻¹ := by
          simpa only [MulAut.conj_apply] using (map_pow (MulAut.conj t) a u).symm
      _ = (t ^ 2) * a * (t ^ 2)⁻¹ := by rw [← hconj, sq, mul_inv_rev]; group
      _ = a := by rw [ht2, one_mul, inv_one, mul_one]
  have hu0 : u ≠ 0 := by
    rintro rfl; rw [mul_zero, pow_zero] at hau2
    exact absurd (orderOf_eq_one_iff.mpr hau2.symm) (by omega)
  have hu_ge1 : 1 ≤ u * u := Nat.mul_pos (Nat.pos_of_ne_zero hu0) (Nat.pos_of_ne_zero hu0)
  have hdvd_m : m ∣ u * u - 1 := by
    rw [← ha_ord, orderOf_dvd_iff_pow_eq_one]
    exact mul_right_cancel (b := a) (by rw [← pow_succ, Nat.sub_add_cancel hu_ge1, hau2, one_mul])
  rcases hsq_mod u hu_lt hu0 hdvd_m with rfl | rfl
  · left
    rw [pow_one] at hconj
    have hcomm : Commute a t := by
      calc a * t = t * a * t⁻¹ * t := by rw [hconj]
        _ = t * a := by rw [mul_assoc, inv_mul_cancel, mul_one]
    have hcop : (orderOf a).Coprime (orderOf t) := by
      rw [ha_ord, ht.orderOf_eq_two]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd.not_two_dvd_nat).symm
    exact ⟨a, x.2, by
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, ha_ord, ht.orderOf_eq_two, mul_comm]⟩
  · right
    have hta_pow : ∀ r : ℕ, t * a ^ r = a ^ ((m - 1) * r) * t := fun r ↦ by
      calc t * a ^ r = t * a ^ r * t⁻¹ * t := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = (t * a * t⁻¹) ^ r * t := by
            simpa only [MulAut.conj_apply] using congrArg (· * t) (map_pow (MulAut.conj t) a r)
        _ = a ^ ((m - 1) * r) * t := by rw [hconj, ← pow_mul]
    have hsq : ∀ r : ℕ, (a ^ r * t) ^ 2 = 1 := fun r ↦ by
      have hsum_m : r + (m - 1) * r = m * r := by
        calc r + (m - 1) * r = (1 + (m - 1)) * r := by ring
          _ = m * r := by rw [Nat.add_sub_of_le hm_pos.le]
      calc (a ^ r * t) ^ 2 = a ^ r * (t * a ^ r) * t := by rw [sq]; group
        _ = a ^ (m * r) * t ^ 2 := by
            rw [hta_pow r, ← mul_assoc, ← pow_add, hsum_m, mul_assoc, ← sq]
        _ = 1 := by rw [pow_mul, ht2, ← ha_ord, pow_orderOf_eq_one, one_pow, mul_one]
    have ht_notMem : t ∉ N := fun htN ↦ hm_odd.not_two_dvd_nat <| by
      rw [← ht.orderOf_eq_two, ← Nat.card_zpowers, ← hN]
      exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr htN)
    have hne : ∀ r : ℕ, a ^ r * t ≠ 1 := fun r hr ↦
      ht_notMem ((eq_inv_of_mul_eq_one_right hr) ▸ N.inv_mem (pow_mem x.2 r))
    let f : Fin m → {g : G // Group.IsInvolution g} := fun r ↦ ⟨a ^ r.val * t, hsq r.val, hne r.val⟩
    have hf_inj : Function.Injective f := fun r₁ r₂ hr ↦ by
      have hinj := pow_injOn_Iio_orderOf (x := a); rw [ha_ord] at hinj
      exact Fin.ext (hinj r₁.isLt r₂.isLt (mul_right_cancel (congrArg Subtype.val hr)))
    have : Finite {g : G // Group.IsInvolution g} := Subtype.finite
    rw [Group.numInvolutions_def]; simpa using Nat.card_le_card_of_injective f hf_inj

private lemma not_exists_cyclic_fourteen_of_propertyP1 {G : Type*} [Group G] [Finite G]
    (hP1 : PropertyP1 G) : ¬ ∃ H : Subgroup G, IsCyclic H ∧ Nat.card H = 14 := by
  rintro ⟨H, _, hH14⟩
  have := cyclicSubgroupCount_dvd_of_le H hH14 dvd_rfl
  have := cyclicSubgroupCount_dvd_of_le H hH14 (by decide : 7 ∣ 14)
  have := hP1.2.1; omega

private lemma not_exists_cyclic_eighteen_of_propertyP1 {G : Type*} [Group G] [Finite G]
    (hP1 : PropertyP1 G) : ¬ ∃ H : Subgroup G, IsCyclic H ∧ Nat.card H = 18 := by
  rintro ⟨H, _, hH18⟩
  have := cyclicSubgroupCount_dvd_of_le H hH18 dvd_rfl
  have := cyclicSubgroupCount_dvd_of_le H hH18 (by decide : 9 ∣ 18)
  have := hP1.2.1; omega

private lemma not_exists_cyclic_seven_of_propertyP1 {G : Type*} [Group G] [Finite G]
    (hP1 : PropertyP1 G) : ¬ ∃ H : Subgroup G, IsCyclic H ∧ Nat.card H = 7 := by
  rintro ⟨N, _, hN7⟩
  have := cyclicSubgroupCount_dvd_of_le N hN7 dvd_rfl
  have hNnorm : N.Normal :=
    normal_of_cyclicSubgroupCount_eq_one N (by rw [hN7]; have := hP1.2.1; omega)
  obtain ⟨⟨t, ht⟩⟩ := Nat.card_pos_iff.mp
    (by rw [← Group.numInvolutions_def, hP1.1]; decide :
      0 < Nat.card {t : G // Group.IsInvolution t})
  rcases exists_orderOf_two_mul_or_le_numInvolutions_of_normalizes N ⟨3, by decide⟩ (by decide) hN7
      (fun u hu hu0 hdvd ↦ by interval_cases u <;> simp_all) ht
      (fun x hx ↦ hNnorm.conj_mem x hx t) with ⟨a, _, hat14⟩ | hle7
  · exact not_exists_cyclic_fourteen_of_propertyP1 hP1
      ⟨Subgroup.zpowers (a * t), inferInstance, by rw [Nat.card_zpowers, hat14]⟩
  · have := hP1.1; omega

private lemma not_exists_cyclic_nine_of_propertyP1 {G : Type*} [Group G] [Finite G]
    (hP1 : PropertyP1 G) : ¬ ∃ H : Subgroup G, IsCyclic H ∧ Nat.card H = 9 := by
  rintro ⟨N, _, hN9⟩
  have := cyclicSubgroupCount_dvd_of_le N hN9 dvd_rfl
  have hNnorm : N.Normal :=
    normal_of_cyclicSubgroupCount_eq_one N (by rw [hN9]; have := hP1.2.1; omega)
  obtain ⟨⟨t, ht⟩⟩ := Nat.card_pos_iff.mp
    (by rw [← Group.numInvolutions_def, hP1.1]; decide :
      0 < Nat.card {t : G // Group.IsInvolution t})
  rcases exists_orderOf_two_mul_or_le_numInvolutions_of_normalizes N ⟨4, by decide⟩ (by decide) hN9
      (fun u hu hu0 hdvd ↦ by interval_cases u <;> simp_all) ht
      (fun x hx ↦ hNnorm.conj_mem x hx t) with ⟨a, _, hat18⟩ | hle9
  · exact not_exists_cyclic_eighteen_of_propertyP1 hP1
      ⟨Subgroup.zpowers (a * t), inferInstance, by rw [Nat.card_zpowers, hat18]⟩
  · have := hP1.1; omega

private lemma isCyclic_and_natCard_of_mulEquiv_zmod {G : Type*} [Group G] {m : ℕ}
    {H : Subgroup G} (e : H ≃* Multiplicative (ZMod m)) :
    IsCyclic H ∧ Nat.card H = m :=
  ⟨isCyclic_of_surjective e.symm e.symm.surjective,
    (Nat.card_congr e.toEquiv).trans
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod m))⟩

/-- A finite group $G$ satisfying `PropertyP1` cannot contain a subgroup isomorphic to
$\mathrm{Multiplicative}(\mathbb{Z}/18\mathbb{Z})$,
$\mathrm{Multiplicative}(\mathbb{Z}/14\mathbb{Z})$,
$\mathrm{Multiplicative}(\mathbb{Z}/9\mathbb{Z})$, or
$\mathrm{Multiplicative}(\mathbb{Z}/7\mathbb{Z})$. -/
theorem lemma4 {G : Type*} [Group G] [Finite G] (hP1 : PropertyP1 G) :
    (¬ ∃ H : Subgroup G, Nonempty (H ≃* Multiplicative (ZMod 18))) ∧
    (¬ ∃ H : Subgroup G, Nonempty (H ≃* Multiplicative (ZMod 14))) ∧
    (¬ ∃ H : Subgroup G, Nonempty (H ≃* Multiplicative (ZMod 9))) ∧
    (¬ ∃ H : Subgroup G, Nonempty (H ≃* Multiplicative (ZMod 7))) :=
  ⟨fun ⟨H, ⟨e⟩⟩ ↦ not_exists_cyclic_eighteen_of_propertyP1 hP1
      ⟨H, isCyclic_and_natCard_of_mulEquiv_zmod e⟩,
   fun ⟨H, ⟨e⟩⟩ ↦ not_exists_cyclic_fourteen_of_propertyP1 hP1
      ⟨H, isCyclic_and_natCard_of_mulEquiv_zmod e⟩,
   fun ⟨H, ⟨e⟩⟩ ↦ not_exists_cyclic_nine_of_propertyP1 hP1
      ⟨H, isCyclic_and_natCard_of_mulEquiv_zmod e⟩,
   fun ⟨H, ⟨e⟩⟩ ↦ not_exists_cyclic_seven_of_propertyP1 hP1
      ⟨H, isCyclic_and_natCard_of_mulEquiv_zmod e⟩⟩

/-- No finite group satisfies `PropertyP1`. -/
theorem not_propertyP1 {G : Type*} [Group G] [Finite G] : ¬ PropertyP1 G := by
  intro hP1
  have hc0 : ∀ d, (¬ ∃ H : Subgroup G, IsCyclic H ∧ Nat.card H = d) →
      Group.cyclicSubgroupCount G d = 0 := fun d hno ↦ by
    by_contra hne
    exact hno (exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (Nat.pos_of_ne_zero hne))
  have h7 := hc0 7 (not_exists_cyclic_seven_of_propertyP1 hP1)
  have h9 := hc0 9 (not_exists_cyclic_nine_of_propertyP1 hP1)
  have h14 := hc0 14 (not_exists_cyclic_fourteen_of_propertyP1 hP1)
  have h18 := hc0 18 (not_exists_cyclic_eighteen_of_propertyP1 hP1)
  have := hP1.2.1; omega

/-- A finite group $G$ satisfies $2 |C(G)| = |G|$ and $\mathcal{O}_2(G) = 3$ if and only if $G$
satisfies `PropertyP2`. -/
theorem half_card_numInvolutions_three_iff_propertyP2 (G : Type*) [Group G] [Finite G] :
    (2 * Group.numCyclicSubgroups G = Nat.card G ∧ Group.numInvolutions G = 3) ↔ PropertyP2 G := by
  rw [half_card_numInvolutions_three_iff_propertyP1_or_propertyP2]
  exact ⟨fun h ↦ h.resolve_left not_propertyP1, Or.inr⟩

end EliminationOfPropertyP1

/-! ### 3. Elimination of Orders $10$, $5$, and Mixed $\{8, 12\}$ under Property $(P_2)$ -/

section LemmaFiveSection

private lemma commute_of_normal_isCyclic_coprime {G : Type*} [Group G] [Finite G]
    (N H : Subgroup G) [N.Normal] [IsCyclic N]
    (hcop : (Nat.card H).Coprime (Nat.card N).totient) :
    ∀ n ∈ N, ∀ h ∈ H, Commute n h := by
  let ψ : H →* MulAut N := (MulAut.conjNormal (H := N)).comp H.subtype
  have hψ_one : ∀ h : H, ψ h = 1 := fun h ↦
    orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_one <| hcop.gcd_eq_one ▸ Nat.dvd_gcd
      ((orderOf_map_dvd ψ h).trans (orderOf_dvd_natCard h))
      (IsCyclic.card_mulAut N ▸ orderOf_dvd_natCard (ψ h))
  intro n hn h hh
  have hconj : MulAut.conjNormal (h : G) ⟨n, hn⟩ = ⟨n, hn⟩ := by
    simpa [ψ] using DFunLike.congr_fun (hψ_one ⟨h, hh⟩) ⟨n, hn⟩
  exact (mul_inv_eq_iff_eq_mul.mp
    (by simpa [MulAut.conjNormal_apply] using congrArg Subtype.val hconj)).symm

private lemma not_exists_orderOf_three_normalizing {G : Type*} [Group G] [Finite G]
    (hP2 : PropertyP2 G) (K : Subgroup G) [hKcyc : IsCyclic K] {m : ℕ}
    (hm : m = 5 ∨ m = 8) (hKm : Nat.card K = m) {y : G} (hy3 : orderOf y = 3)
    (hyM : y ∈ Subgroup.normalizer (K : Set G)) : False := by
  let M : Subgroup G := Subgroup.normalizer (K : Set G)
  have hKM : K ≤ M := Subgroup.le_normalizer
  let K_M : Subgroup M := K.subgroupOf M
  have hKM_card : Nat.card K_M = m :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKM).toEquiv).trans hKm
  have : IsCyclic K_M :=
    isCyclic_of_surjective (hH := hKcyc) _ (Subgroup.subgroupOfEquivOfLe hKM).symm.surjective
  have : K_M.Normal := ⟨fun n hn g ↦ (Subgroup.mem_normalizer_iff.mp g.2 n.1).mp hn⟩
  let y_M : M := ⟨y, hyM⟩
  let H_M : Subgroup M := Subgroup.zpowers y_M
  have hHM_card : Nat.card H_M = 3 := by
    rw [Nat.card_zpowers, ← Subgroup.orderOf_coe y_M, hy3]
  have hcomm_M := commute_of_normal_isCyclic_coprime K_M H_M
    (by rw [hHM_card, hKM_card]; rcases hm with rfl | rfl <;> decide)
  obtain ⟨a_M, ha_M⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K_M)
  have ha_ord : orderOf (a_M : G) = m := by
    rw [show (a_M : G) = ((a_M : M) : G) from rfl, Subgroup.orderOf_coe, Subgroup.orderOf_coe,
      ha_M, hKM_card]
  have hcommG : Commute (a_M : G) y :=
    congrArg Subtype.val (hcomm_M a_M.1 a_M.2 y_M (Subgroup.mem_zpowers y_M))
  have hmul_ord : orderOf ((a_M : G) * y) = m * 3 := by
    rw [hcommG.orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [ha_ord, hy3]; rcases hm with rfl | rfl <;> decide), ha_ord, hy3]
  have hmem := orderOf_mem_of_propertyP2 hP2 ((a_M : G) * y)
  rw [hmul_ord] at hmem; rcases hm with rfl | rfl <;> exact absurd hmem (by decide)

private lemma normalizer_index_le_cyclicSubgroupCount {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [hK : IsCyclic K] {d : ℕ} (hKd : Nat.card K = d) :
    (Subgroup.normalizer (K : Set G)).index ≤ Group.cyclicSubgroupCount G d := by
  classical
  have : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have : Finite {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} := Subtype.finite
  let φ : G → {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} := fun g ↦
    ⟨K.map (MulAut.conj g).toMonoidHom,
      isCyclic_of_surjective (hH := hK) _
        (Subgroup.equivMapOfInjective K _ (MulAut.conj g).injective).surjective,
      (Subgroup.card_map_of_injective (MulAut.conj g).injective).trans hKd⟩
  have hmem_φ : ∀ g y : G, g * y * g⁻¹ ∈ (φ g).1 ↔ y ∈ K := fun g y ↦
    ⟨fun ⟨z, hz, hz_eq⟩ ↦ (MulAut.conj g).injective hz_eq ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hiff : ∀ g₁ g₂ : G, φ g₁ = φ g₂ ↔ g₁⁻¹ * g₂ ∈ Subgroup.normalizer (K : Set G) := by
    intro g₁ g₂
    rw [Subtype.ext_iff, SetLike.ext_iff, Subgroup.mem_normalizer_iff]
    refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · have h1 := hmem_φ g₁ ((g₁⁻¹ * g₂) * y * (g₁⁻¹ * g₂)⁻¹)
      have h2 : g₁ * ((g₁⁻¹ * g₂) * y * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹ = g₂ * y * g₂⁻¹ := by group
      rw [h2, h (g₂ * y * g₂⁻¹), hmem_φ g₂ y] at h1; exact h1
    · obtain ⟨y, rfl⟩ := (MulAut.conj g₂).surjective x
      change g₂ * y * g₂⁻¹ ∈ (φ g₁).1 ↔ g₂ * y * g₂⁻¹ ∈ (φ g₂).1
      have h2 : g₂ * y * g₂⁻¹ = g₁ * ((g₁⁻¹ * g₂) * y * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹ := by group
      rw [hmem_φ g₂ y]; nth_rewrite 1 [h2]; rw [hmem_φ g₁, (h y).symm]
  let ψ : (G ⧸ Subgroup.normalizer (K : Set G)) →
      {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
    Quotient.lift φ fun g₁ g₂ hq ↦ (hiff g₁ g₂).mpr (QuotientGroup.leftRel_apply.mp hq)
  rw [Subgroup.index_eq_card, Group.cyclicSubgroupCount_def]
  refine Nat.card_le_card_of_injective ψ fun q₁ q₂ hq ↦ ?_
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  exact QuotientGroup.eq.mpr ((hiff g₁ g₂).mp hq)

private lemma exists_involution_notMem_of_lt {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hlt : Group.numInvolutions H < Group.numInvolutions G) :
    ∃ t : G, Group.IsInvolution t ∧ t ∉ H := by
  classical
  by_contra hall; push Not at hall
  have : Finite {x : H // Group.IsInvolution x} := Subtype.finite
  have hle : Group.numInvolutions G ≤ Group.numInvolutions H := by
    rw [Group.numInvolutions_def, Group.numInvolutions_def]
    exact Nat.card_le_card_of_injective
      (fun x ↦ (⟨⟨x.1, hall x.1 x.2⟩,
        ⟨Subtype.ext x.2.sq_eq_one, fun h1 ↦ x.2.ne_one (congrArg Subtype.val h1)⟩⟩ :
        {y : H // Group.IsInvolution y}))
      fun x y hxy ↦ Subtype.ext (congrArg (Subtype.val ∘ Subtype.val) hxy)
  omega

private lemma sq_mod_five : ∀ u < 5, u ≠ 0 → 5 ∣ u * u - 1 → u = 1 ∨ u = 4 := by
  intro u hu hu0 hdvd; interval_cases u <;> simp_all

private lemma nat_eq_prime_pow_of_prime_dvd {n p : ℕ} (hn0 : n ≠ 0)
    (hp_only : ∀ q : ℕ, q.Prime → q ∣ n → q = p) : ∃ k : ℕ, n = p ^ k := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · exact ⟨0, hm1⟩
    · have hminP : m.minFac.Prime := Nat.minFac_prime hm1
      have hminD : m.minFac ∣ m := Nat.minFac_dvd m
      have hmin_eq : m.minFac = p := hp_only m.minFac hminP hminD
      have hp_prime : p.Prime := hmin_eq ▸ hminP
      have hp_dvd : p ∣ m := hmin_eq ▸ hminD
      have hdiv_lt : m / p < m := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp_prime.one_lt
      have hdiv0 : m / p ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hp_dvd) hp_prime.pos).ne'
      obtain ⟨k, hk⟩ := ih (m / p) hdiv_lt hdiv0
        (fun q hq hqd ↦ hp_only q hq (hqd.trans (Nat.div_dvd_of_dvd hp_dvd)))
      exact ⟨k + 1, by rw [← Nat.mul_div_cancel' hp_dvd, hk, pow_succ']⟩

private lemma not_exists_cyclic_ten_of_propertyP2 {G : Type*} [Group G] [Finite G]
    (hP2 : PropertyP2 G) : ¬ ∃ K : Subgroup G, IsCyclic K ∧ Nat.card K = 10 := by
  rintro ⟨K₁, hK₁cyc, hK₁10⟩
  obtain ⟨K₂, hK₂_le, hK₂cyc, hK₂5⟩ :=
    exists_cyclicSubgroup_le_of_dvd K₁ hK₁10 (by decide : 5 ∣ 10)
  have := cyclicSubgroupCount_dvd_of_le K₁ hK₁10 dvd_rfl
  have := cyclicSubgroupCount_dvd_of_le K₂ hK₂5 dvd_rfl
  have h4 := hP2.2.1
  have hc10_eq : Group.cyclicSubgroupCount G 10 = 1 := by omega
  have hK₂norm : K₂.Normal := normal_of_cyclicSubgroupCount_eq_one K₂ (by rw [hK₂5]; omega)
  have hK₁_inv : Group.numInvolutions K₁ = 1 := by rw [IsCyclic.numInvolutions_eq, hK₁10]; decide
  obtain ⟨t, ht, ht_notK₁⟩ := exists_involution_notMem_of_lt K₁ (by rw [hK₁_inv, hP2.1]; decide)
  rcases exists_orderOf_two_mul_or_le_numInvolutions_of_normalizes K₂ ⟨2, by decide⟩
      (by decide) hK₂5 sq_mod_five ht (fun x hx ↦ hK₂norm.conj_mem x hx t) with
    ⟨a, haK₂, hat10⟩ | hle5
  · let L : Subgroup G := Subgroup.zpowers (a * t)
    have hL10 : Nat.card L = 10 := by rw [Nat.card_zpowers, hat10]
    have hLK₁ : L = K₁ :=
      eq_of_isCyclic_of_cyclicSubgroupCount_eq_one (hL10.trans hK₁10.symm) (hL10 ▸ hc10_eq)
    have hat_mem : a * t ∈ K₁ := hLK₁ ▸ (Subgroup.mem_zpowers (a * t) : a * t ∈ L)
    exact ht_notK₁ (by simpa [mul_assoc] using K₁.mul_mem (K₁.inv_mem (hK₂_le haK₂)) hat_mem)
  · have := hP2.1; omega

private lemma not_exists_cyclic_five_of_propertyP2 {G : Type*} [Group G] [Finite G]
    (hP2 : PropertyP2 G) : ¬ ∃ K : Subgroup G, IsCyclic K ∧ Nat.card K = 5 := by
  rintro ⟨K₁, hK₁cyc, hK₁5⟩
  let M : Subgroup G := Subgroup.normalizer (K₁ : Set G)
  have hK₁M : K₁ ≤ M := Subgroup.le_normalizer
  have hM_idx_le : M.index ≤ 2 :=
    (normalizer_index_le_cyclicSubgroupCount K₁ hK₁5).trans (by have := hP2.2.1; omega)
  have hno_inv_M : ∀ t ∈ M, ¬ Group.IsInvolution t := fun t htM ht ↦ by
    rcases exists_orderOf_two_mul_or_le_numInvolutions_of_normalizes K₁ ⟨2, by decide⟩
        (by decide) hK₁5 sq_mod_five ht
        (fun x hx ↦ (Subgroup.mem_normalizer_iff.mp htM x).mp hx) with ⟨a, _, hat10⟩ | hle5
    · exact not_exists_cyclic_ten_of_propertyP2 hP2
        ⟨Subgroup.zpowers (a * t), inferInstance, by rw [Nat.card_zpowers, hat10]⟩
    · have := hP2.1; omega
  have hM_ne_top : M ≠ ⊤ := fun htop ↦ by
    obtain ⟨⟨t, ht⟩⟩ := Nat.card_pos_iff.mp
      (by rw [← Group.numInvolutions_def, hP2.1]; decide :
        0 < Nat.card {t : G // Group.IsInvolution t})
    exact hno_inv_M t (htop ▸ Subgroup.mem_top t) ht
  have hM_idx2 : M.index = 2 := by
    have := Subgroup.index_pos (H := M); have := mt Subgroup.index_eq_one.mp hM_ne_top; omega
  have hn2M : ¬ 2 ∣ Nat.card M := fun h2 ↦ by
    obtain ⟨t, ht_ord⟩ := @exists_prime_orderOf_dvd_card' M _ _ 2 ⟨Nat.prime_two⟩ h2
    exact hno_inv_M t.1 t.2
      (Group.isInvolution_iff_orderOf_eq_two.mpr ((Subgroup.orderOf_coe t).trans ht_ord))
  have hn3M : ¬ 3 ∣ Nat.card M := fun h3 ↦ by
    obtain ⟨y, hy_ord⟩ := @exists_prime_orderOf_dvd_card' M _ _ 3 ⟨by decide⟩ h3
    exact not_exists_orderOf_three_normalizing hP2 K₁ (Or.inl rfl) hK₁5
      ((Subgroup.orderOf_coe y).trans hy_ord) y.2
  obtain ⟨k, hM_card⟩ := nat_eq_prime_pow_of_prime_dvd (Nat.card_pos (α := M)).ne'
    fun p hp_prime hp_dvd ↦ by
      obtain ⟨x, hx⟩ := @exists_prime_orderOf_dvd_card' M _ _ p ⟨hp_prime⟩ hp_dvd
      have hmem := orderOf_mem_of_propertyP2 hP2 (x : G)
      rw [Subgroup.orderOf_coe, hx] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h
      · exact absurd (h ▸ hp_prime) (by decide)
      · exact False.elim (hn2M (h ▸ hp_dvd))
      · exact False.elim (hn3M (h ▸ hp_dvd))
      · exact absurd (h ▸ hp_prime) (by decide)
      · exact absurd (h ▸ hp_prime) (by decide)
      · exact h
      · exact absurd (h ▸ hp_prime) (by decide)
      · exact absurd (h ▸ hp_prime) (by decide)
      · exact absurd (h ▸ hp_prime) (by decide)
  have hk_lt2 : k < 2 := by
    by_contra hk2
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨H_sub, hH_card⟩ :=
      exists_subgroup_natCard_eq_of_isPGroup (IsPGroup.of_card hM_card) hM_card (by omega : 2 ≤ k)
    let H : Subgroup G := H_sub.map M.subtype
    have hH25 : Nat.card H = 25 :=
      (Subgroup.card_map_of_injective M.subtype_injective).trans hH_card
    by_cases hHcyc : IsCyclic H
    · obtain ⟨z, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
      have hz25 : orderOf (z : G) = 25 := (Subgroup.orderOf_coe z).trans (hz.trans hH25)
      have hmem := orderOf_mem_of_propertyP2 hP2 (z : G)
      rw [hz25] at hmem; exact absurd hmem (by decide)
    · have hpartH := Group.natCard_eq_one_add_numInvolutions_add_sum H
      have hinvH : Group.numInvolutions H = 0 := by
        rw [Group.numInvolutions_def]
        have : IsEmpty {x : H // Group.IsInvolution x} := ⟨fun ⟨x, hx⟩ ↦ by
          have hdvd := hx.orderOf_eq_two ▸ orderOf_dvd_natCard x
          rw [hH25] at hdvd; exact absurd hdvd (by decide)⟩
        exact Nat.card_of_isEmpty
      have hc25H : Group.cyclicSubgroupCount H 25 = 0 := by
        rw [Group.cyclicSubgroupCount_def]
        have : IsEmpty {L : Subgroup H // IsCyclic L ∧ Nat.card L = 25} := ⟨fun ⟨L, hLc, hL25⟩ ↦
          hHcyc (by
            have htop : L = ⊤ := Subgroup.eq_top_of_card_eq L (hL25.trans hH25.symm)
            exact isCyclic_of_surjective (hH := hLc) L.subtype
              (fun x ↦ ⟨⟨x, htop ▸ Subgroup.mem_top x⟩, rfl⟩))⟩
        exact Nat.card_of_isEmpty
      have hdiv25 : (Nat.card H).divisors.filter (2 < ·) = {5, 25} := by rw [hH25]; decide
      rw [hdiv25, hH25, hinvH, Finset.sum_pair (by decide : (5 : ℕ) ≠ 25), hc25H, mul_zero,
        add_zero, show (5 : ℕ).totient = 4 by decide] at hpartH
      have hleH := cyclicSubgroupCount_subgroup_le H 5; have := hP2.2.1; omega
  have h5_le : 5 ≤ Nat.card M := Nat.le_of_dvd Nat.card_pos (hK₁5 ▸ Subgroup.card_dvd_of_le hK₁M)
  have hk_ne0 : k ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hM_card; omega
  have hM5 : Nat.card M = 5 := by rw [hM_card, show k = 1 by omega, pow_one]
  have hmul := M.card_mul_index; rw [hM5, hM_idx2] at hmul; have := hP2.2.2; omega

private lemma not_exists_cyclic_eight_and_twelve_of_propertyP2 {G : Type*} [Group G] [Finite G]
    (hP2 : PropertyP2 G) :
    ¬ ((∃ K₁ : Subgroup G, IsCyclic K₁ ∧ Nat.card K₁ = 8) ∧
      (∃ K₂ : Subgroup G, IsCyclic K₂ ∧ Nat.card K₂ = 12)) := by
  rintro ⟨⟨K₁, hK₁cyc, hK₁8⟩, ⟨K₂, hK₂cyc, hK₂12⟩⟩
  have := cyclicSubgroupCount_dvd_of_le K₁ hK₁8 dvd_rfl
  have := cyclicSubgroupCount_dvd_of_le K₂ hK₂12 dvd_rfl
  have hK₁norm : K₁.Normal :=
    normal_of_cyclicSubgroupCount_eq_one K₁ (by rw [hK₁8]; have := hP2.2.1; omega)
  obtain ⟨H, _, hHcyc, hH3⟩ := exists_cyclicSubgroup_le_of_dvd K₂ hK₂12 (by decide : 3 ∣ 12)
  obtain ⟨b, hb⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  exact not_exists_orderOf_three_normalizing hP2 K₁ (Or.inr rfl) hK₁8
    ((Subgroup.orderOf_coe b).trans (hb.trans hH3))
    ((Subgroup.normalizer_eq_top_iff.mpr hK₁norm) ▸ Subgroup.mem_top (b : G))

/-- Under `PropertyP2`, no finite group $G$ satisfies any of:
1. $G$ has a cyclic subgroup of order $10$;
2. $G$ has a cyclic subgroup of order $5$;
3. $G$ simultaneously has a cyclic subgroup of order $8$ and a cyclic subgroup of order $12$. -/
theorem lemma5 {G : Type*} [Group G] [Finite G] (hP2 : PropertyP2 G) :
    (¬ ∃ K : Subgroup G, IsCyclic K ∧ Nat.card K = 10) ∧
    (¬ ∃ K : Subgroup G, IsCyclic K ∧ Nat.card K = 5) ∧
    ¬ ((∃ K₁ : Subgroup G, IsCyclic K₁ ∧ Nat.card K₁ = 8) ∧
      (∃ K₂ : Subgroup G, IsCyclic K₂ ∧ Nat.card K₂ = 12)) :=
  ⟨not_exists_cyclic_ten_of_propertyP2 hP2,
   not_exists_cyclic_five_of_propertyP2 hP2,
   not_exists_cyclic_eight_and_twelve_of_propertyP2 hP2⟩

/-- Every finite group $G$ satisfying `PropertyP2` has $n_5(G) = 0$, $n_{10}(G) = 0$, and either
$(n_8(G), n_{12}(G)) = (2, 0)$ or $(n_8(G), n_{12}(G)) = (0, 2)$. -/
theorem cyclicSubgroupCount_eight_or_twelve_of_propertyP2 {G : Type*} [Group G] [Finite G]
    (hP2 : PropertyP2 G) :
    Group.cyclicSubgroupCount G 5 = 0 ∧
      Group.cyclicSubgroupCount G 10 = 0 ∧
      ((Group.cyclicSubgroupCount G 8 = 2 ∧ Group.cyclicSubgroupCount G 12 = 0) ∨
        (Group.cyclicSubgroupCount G 8 = 0 ∧ Group.cyclicSubgroupCount G 12 = 2)) := by
  have hc5 : Group.cyclicSubgroupCount G 5 = 0 := by
    by_contra hne
    exact not_exists_cyclic_five_of_propertyP2 hP2
      (exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (Nat.pos_of_ne_zero hne))
  have hc10 : Group.cyclicSubgroupCount G 10 = 0 := by
    by_contra hne
    exact not_exists_cyclic_ten_of_propertyP2 hP2
      (exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (Nat.pos_of_ne_zero hne))
  have hno_both : ¬ (0 < Group.cyclicSubgroupCount G 8 ∧ 0 < Group.cyclicSubgroupCount G 12) :=
    fun ⟨h8, h12⟩ ↦ not_exists_cyclic_eight_and_twelve_of_propertyP2 hP2
      ⟨exists_cyclicSubgroup_of_cyclicSubgroupCount_pos h8,
       exists_cyclicSubgroup_of_cyclicSubgroupCount_pos h12⟩
  have h4 := hP2.2.1; exact ⟨hc5, hc10, by omega⟩

end LemmaFiveSection

end Papers.arxiv_2506_21163

end
