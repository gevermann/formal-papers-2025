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

import Mathlib.Tactic.Linarith
import Papers.arxiv_2506_21163.KeyStep

/-!
# Near-Maximal Involutions for $|C(G)| = |G| / 2$, Odd-Order Half Cases, and Prime-Divisor Bounds

This module formalizes three parts of Chhajer, Hatui, and Sharma (*Finite groups with nearly half
as many cyclic subgroups as elements*, `arXiv:2506.21163v2`) under standard Lean axioms:

1. **Classification for $|C(G)| = |G| / 2$ with $\frac{|G|}{2} - 3 \le \mathcal{O}_2(G) \le
   \frac{|G|}{2} - 1$**:
   - `not_half_card_and_numInvolutions_eq_half_sub_one` and
     `not_half_card_and_numInvolutions_eq_half_sub_one_rat`: no finite group satisfies
     $|C(G)| = |G| / 2$ and $\mathcal{O}_2(G) = |G| / 2 - 1$.
   - `not_half_card_and_numInvolutions_eq_half_sub_two` and
     `not_half_card_and_numInvolutions_eq_half_sub_two_rat`: no finite group satisfies
     $|C(G)| = |G| / 2$ and $\mathcal{O}_2(G) = |G| / 2 - 2$.
   - `half_card_and_numInvolutions_eq_half_sub_three_iff`, `theorem_mainresult_2_part_three`, and
     `theorem_mainresult_2_part_three_rat`: a finite group with $|C(G)| = |G| / 2$ satisfies
     $\mathcal{O}_2(G) = |G| / 2 - 3$ if and only if
     $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/8\mathbb{Z})$.
   - `theorem_mainresult_2_part_four` and `theorem_mainresult_2_part_four_rat`: combined
     non-existence for $\mathcal{O}_2(G) \in \{|G| / 2 - 2, |G| / 2 - 1\}$ when
     $|C(G)| = |G| / 2$.
2. **Classification for $|C(G)| = \frac{|G| + (2r + 1)}{2}$ ($r \ge -1$)**:
   - `theorem_mainresult_5` and `theorem_mainresult_5_rat`:
     - $r = -1$ if and only if $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$;
     - $r = 0$ if and only if $G$ is trivial (`Subsingleton G`) or $\exp(G) = 3$;
     - there is no finite group with $r \ge 1$.
3. **Prime-divisor restrictions for $|G| = 2n$ and $|C(G)| = n + r$**:
   - `section4_lemma_part_one`: if $1 \le r \le n$ and $\mathcal{O}_2(G) = 2r - 1$, then every
     prime dividing $|G|$ is $2$ or $3$.
   - `section4_lemma_part_two` and `section4_lemma_part_two'`: if $r + 3 \le n$ (in particular,
     for $1 \le r \le n - 3$) and $\mathcal{O}_2(G) = 2r + 1$, then either every prime dividing
     $|G|$ lies in $\{2, 3\}$ or every prime dividing $|G|$ lies in $\{2, 5\}$ (in particular,
     every prime dividing $|G|$ lies in $\{2, 3, 5\}$).

## Main declarations

* `Papers.arxiv_2506_21163.not_half_card_and_numInvolutions_eq_half_sub_one`,
  `Papers.arxiv_2506_21163.not_half_card_and_numInvolutions_eq_half_sub_one_rat`
* `Papers.arxiv_2506_21163.not_half_card_and_numInvolutions_eq_half_sub_two`,
  `Papers.arxiv_2506_21163.not_half_card_and_numInvolutions_eq_half_sub_two_rat`
* `Papers.arxiv_2506_21163.half_card_and_numInvolutions_eq_half_sub_three_iff`
* `Papers.arxiv_2506_21163.theorem_mainresult_2_part_three`,
  `Papers.arxiv_2506_21163.theorem_mainresult_2_part_three_rat`
* `Papers.arxiv_2506_21163.theorem_mainresult_2_part_four`,
  `Papers.arxiv_2506_21163.theorem_mainresult_2_part_four_rat`
* `Papers.arxiv_2506_21163.theorem_mainresult_5`,
  `Papers.arxiv_2506_21163.theorem_mainresult_5_rat`
* `Papers.arxiv_2506_21163.section4_lemma_part_one`
* `Papers.arxiv_2506_21163.section4_lemma_part_two`,
  `Papers.arxiv_2506_21163.section4_lemma_part_two'`

## Source correspondence

Citing `Classification.tex` (`arXiv:2506.21163v2`):

* Section 3.3 (`\label{2.4}`, lines 514–555)
  and Theorem 1.2(3)–(4) (`\label{mainresult_2}`, lines 207–210 & 561–566):
  `not_half_card_and_numInvolutions_eq_half_sub_one`,
  `not_half_card_and_numInvolutions_eq_half_sub_one_rat`,
  `not_half_card_and_numInvolutions_eq_half_sub_two`,
  `not_half_card_and_numInvolutions_eq_half_sub_two_rat`,
  `half_card_and_numInvolutions_eq_half_sub_three_iff`, `theorem_mainresult_2_part_three`,
  `theorem_mainresult_2_part_three_rat`, `theorem_mainresult_2_part_four`,
  `theorem_mainresult_2_part_four_rat`.
* Theorem 1.5 (`\label{mainresult_5}`, lines 241–250 & 692–711):
  `theorem_mainresult_5`, `theorem_mainresult_5_rat`.
* Section 3 (Lemma 3.9, unlabelled lemma, lines 721–727):
  `section4_lemma_part_one`, `section4_lemma_part_two`, `section4_lemma_part_two'`.
-/

public section

namespace Papers.arxiv_2506_21163

/-! ### 1. Private Helpers for Excess-Sum Analysis and Subgroup Counting -/

section PrivateHelpers

private lemma cyclicSubgroupCount_eq_zero_of_not_dvd {G : Type*} [Group G]
    {d : ℕ} (hd : ¬ d ∣ Nat.card G) : Group.cyclicSubgroupCount G d = 0 := by
  rw [Group.cyclicSubgroupCount_def]
  have : IsEmpty {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
    ⟨fun ⟨H, _, hcard⟩ ↦ hd (hcard ▸ H.card_subgroup_dvd_card)⟩
  exact Nat.card_of_isEmpty

private lemma cyclicSubgroupCount_pos_of_exists_orderOf {G : Type*} [Group G] [Finite G]
    {d : ℕ} (h : ∃ x : G, orderOf x = d) : 0 < Group.cyclicSubgroupCount G d := by
  obtain ⟨x, hx⟩ := h
  have : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have : Finite {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} := Subtype.finite
  have : Nonempty {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
    ⟨⟨Subgroup.zpowers x, inferInstance, by rw [Nat.card_zpowers, hx]⟩⟩
  rw [Group.cyclicSubgroupCount_def]; exact Nat.card_pos

private lemma numInvolutions_eq_zero_of_not_two_dvd {G : Type*} [Group G]
    (h2 : ¬ 2 ∣ Nat.card G) : Group.numInvolutions G = 0 := by
  by_contra hne
  rw [Group.numInvolutions_eq_cyclicSubgroupCount_two] at hne
  obtain ⟨H, _, hH⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (Nat.pos_of_ne_zero hne)
  exact h2 (hH ▸ Subgroup.card_subgroup_dvd_card H)

private lemma exists_orderOf_eq_of_prime_dvd {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) : ∃ x : G, orderOf x = p := by
  let _ := Fintype.ofFinite G; have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card] at hdvd; exact exists_prime_orderOf_dvd_card p hdvd

private lemma excess_add_two_mul_sum (G : Type*) [Group G] :
    (∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
        (d.totient - 2) * Group.cyclicSubgroupCount G d) +
      2 * ∑ d ∈ (Nat.card G).divisors.filter (2 < ·), Group.cyclicSubgroupCount G d =
      ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
        d.totient * Group.cyclicSubgroupCount G d := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [← add_mul, Nat.sub_add_cancel (two_le_totient_of_two_lt (Finset.mem_filter.mp hd).2)]

private lemma orderOf_dvd_twelve_of_excess_sum_eq_zero {G : Type*} [Group G] [Finite G]
    (hsum : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      (d.totient - 2) * Group.cyclicSubgroupCount G d = 0)
    (x : G) : orderOf x ∣ 12 := by
  set d := orderOf x
  have hd_pos : 0 < d := orderOf_pos x
  by_cases hd2 : d ≤ 2
  · rcases (by omega : d = 1 ∨ d = 2) with h1 | h2 <;> [rw [h1]; rw [h2]] <;> decide
  · push Not at hd2
    have hd_mem : d ∈ (Nat.card G).divisors.filter (2 < ·) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨orderOf_dvd_natCard x, Nat.card_pos.ne'⟩, hd2⟩
    have hterm := (Finset.sum_eq_zero_iff.mp hsum) d hd_mem
    have hcnt_pos : 0 < Group.cyclicSubgroupCount G d :=
      cyclicSubgroupCount_pos_of_exists_orderOf ⟨x, rfl⟩
    have hsub0 : d.totient - 2 = 0 := (mul_eq_zero.mp hterm).resolve_right hcnt_pos.ne'
    have h2le : 2 ≤ d.totient := two_le_totient_of_two_lt hd2
    rcases totient_eq_two_iff.mp (by omega : d.totient = 2) with h3 | h4 | h6 <;>
      [rw [h3]; rw [h4]; rw [h6]] <;> decide

private lemma not_three_dvd_of_cyclicSubgroupCount_five_eq_one {G : Type*} [Group G] [Finite G]
    (h5 : Group.cyclicSubgroupCount G 5 = 1) (h15 : Group.cyclicSubgroupCount G 15 = 0) :
    ¬ 3 ∣ Nat.card G := by
  intro h3
  obtain ⟨y, hy_ord⟩ := exists_orderOf_eq_of_prime_dvd (by decide : Nat.Prime 3) h3
  obtain ⟨N, hN_cyc, hN_card⟩ :=
    exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (by omega : 0 < Group.cyclicSubgroupCount G 5)
  have hN_norm : N.Normal := normal_of_cyclicSubgroupCount_eq_one N (hN_card ▸ h5)
  have : Finite N := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite N
  let φ : G →* MulAut N := MulAut.conjNormal
  have hφ_pow3 : (φ y) ^ 3 = 1 := by rw [← map_pow, ← hy_ord, pow_orderOf_eq_one, map_one]
  have hdvd3 : orderOf (φ y) ∣ 3 := orderOf_dvd_of_pow_eq_one hφ_pow3
  have hcard_aut : Nat.card (MulAut N) = 4 := by rw [IsCyclic.card_mulAut, hN_card]; decide
  have hdvd4 : orderOf (φ y) ∣ 4 := hcard_aut ▸ orderOf_dvd_natCard (φ y)
  have hφ_one : φ y = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (Nat.dvd_gcd hdvd3 hdvd4))
  obtain ⟨x, hx_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := N)
  have hxG_ord : orderOf (x : G) = 5 := (Subgroup.orderOf_coe x).trans (hx_ord.trans hN_card)
  have hcomm : Commute (x : G) y := (mul_inv_eq_iff_eq_mul.mp
    (congrArg Subtype.val (by rw [hφ_one, MulAut.one_apply] : φ y x = x))).symm
  have hcop : (orderOf (x : G)).Coprime (orderOf y) := by rw [hxG_ord, hy_ord]; decide
  have hxy_ord : orderOf ((x : G) * y) = 15 := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hxG_ord, hy_ord]
  have := cyclicSubgroupCount_pos_of_exists_orderOf ⟨(x : G) * y, hxy_ord⟩; omega

private lemma excess_sum_eq_two_structure {G : Type*} [Group G] [Finite G]
    (hsum : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      (d.totient - 2) * Group.cyclicSubgroupCount G d = 2) :
    (∀ d ∈ (Nat.card G).divisors.filter (2 < ·), 0 < Group.cyclicSubgroupCount G d →
      d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 5 ∨ d = 8 ∨ d = 10 ∨ d = 12) ∧
    Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
      Group.cyclicSubgroupCount G 12 = 1 ∧
    Group.cyclicSubgroupCount G 10 = 0 ∧
    Group.cyclicSubgroupCount G 15 = 0 := by
  let S : Finset ℕ := (Nat.card G).divisors.filter (2 < ·)
  have hd_cases : ∀ d ∈ S, 0 < Group.cyclicSubgroupCount G d →
      d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 5 ∨ d = 8 ∨ d = 10 ∨ d = 12 := by
    intro d hdS hcnt
    have hd2 : 2 < d := (Finset.mem_filter.mp hdS).2
    have hle : (d.totient - 2) * Group.cyclicSubgroupCount G d ≤ 2 :=
      (Finset.single_le_sum (f := fun k ↦ (k.totient - 2) * Group.cyclicSubgroupCount G k)
        (fun _ _ ↦ Nat.zero_le _) hdS).trans_eq hsum
    have hsub_le : d.totient - 2 ≤ 2 := by nlinarith
    obtain ⟨m, hm⟩ := even_totient_sub_two hd2
    have h2le : 2 ≤ d.totient := two_le_totient_of_two_lt hd2
    rcases (by omega : d.totient = 2 ∨ d.totient = 4) with h2 | h4
    · rcases totient_eq_two_iff.mp h2 with rfl | rfl | rfl <;> tauto
    · rcases totient_eq_four_iff.mp h4 with rfl | rfl | rfl | rfl <;> tauto
  let T : Finset ℕ := {5, 8, 10, 12}
  have hsum_SU : ∑ d ∈ S, (d.totient - 2) * Group.cyclicSubgroupCount G d =
      ∑ d ∈ S ∪ T, (d.totient - 2) * Group.cyclicSubgroupCount G d := by
    refine Finset.sum_subset Finset.subset_union_left fun d hdU hdS ↦ ?_
    have hdT : d ∈ T := (Finset.mem_union.mp hdU).resolve_left hdS
    have h2lt : 2 < d := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hdT
      rcases hdT with rfl | rfl | rfl | rfl <;> decide
    have hndvd : ¬ d ∣ Nat.card G := fun hdvd ↦ hdS <|
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, Nat.card_pos.ne'⟩, h2lt⟩
    rw [cyclicSubgroupCount_eq_zero_of_not_dvd hndvd, mul_zero]
  have hsum_TU : ∑ d ∈ T, (d.totient - 2) * Group.cyclicSubgroupCount G d =
      ∑ d ∈ S ∪ T, (d.totient - 2) * Group.cyclicSubgroupCount G d := by
    refine Finset.sum_subset Finset.subset_union_right fun d hdU hdT ↦ ?_
    have hdS : d ∈ S := (Finset.mem_union.mp hdU).resolve_right hdT
    by_cases hcnt : Group.cyclicSubgroupCount G d = 0
    · simp [hcnt]
    · rcases hd_cases d hdS (Nat.pos_of_ne_zero hcnt) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show (3 : ℕ).totient - 2 = 0 by decide, zero_mul]
      · rw [show (4 : ℕ).totient - 2 = 0 by decide, zero_mul]
      · rw [show (6 : ℕ).totient - 2 = 0 by decide, zero_mul]
      · exact False.elim (hdT (by simp [T]))
      · exact False.elim (hdT (by simp [T]))
      · exact False.elim (hdT (by simp [T]))
      · exact False.elim (hdT (by simp [T]))
  have hT_eval : ∑ d ∈ T, (d.totient - 2) * Group.cyclicSubgroupCount G d =
      2 * (Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
        Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12) := by
    have h5 : (5 : ℕ).totient - 2 = 2 := by decide
    have h8 : (8 : ℕ).totient - 2 = 2 := by decide
    have h10 : (10 : ℕ).totient - 2 = 2 := by decide
    have h12 : (12 : ℕ).totient - 2 = 2 := by decide
    simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, or_self, not_false_eq_true, Nat.reduceEqDiff, h5, h8, h10, h12]
    ring
  have h2mul : 2 * (Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
      Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12) = 2 :=
    hT_eval.symm.trans (hsum_TU.trans (hsum_SU.symm.trans hsum))
  have h10_zero : Group.cyclicSubgroupCount G 10 = 0 := by
    by_contra h10
    obtain ⟨H, _, hH⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (Nat.pos_of_ne_zero h10)
    have h5_le : 1 ≤ Group.cyclicSubgroupCount G 5 :=
      cyclicSubgroupCount_dvd_of_le H hH (by decide : 5 ∣ 10)
    omega
  have h15_zero : Group.cyclicSubgroupCount G 15 = 0 := by
    by_contra h15_ne
    have h15_pos : 0 < Group.cyclicSubgroupCount G 15 := Nat.pos_of_ne_zero h15_ne
    obtain ⟨K, _, hK⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos h15_pos
    have h15_mem : 15 ∈ S := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hK ▸ Subgroup.card_subgroup_dvd_card K, Nat.card_pos.ne'⟩, by decide⟩
    rcases hd_cases 15 h15_mem h15_pos with h | h | h | h | h | h | h <;> revert h <;> decide
  exact ⟨hd_cases, by omega, h10_zero, h15_zero⟩

private lemma sum_eq_one_exists {S : Finset ℕ} {f : ℕ → ℕ} (h : ∑ x ∈ S, f x = 1) :
    ∃ d ∈ S, f d = 1 ∧ ∀ k ∈ S, k ≠ d → f k = 0 := by
  have hex : ∃ d ∈ S, f d ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ x ∈ S, f x = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨d, hdS, hfd⟩ := hex
  have herase := Finset.add_sum_erase S f hdS; rw [h] at herase
  have hrest : ∑ x ∈ S.erase d, f x = 0 := by omega
  exact ⟨d, hdS, by omega,
    fun k hkS hkd ↦ (Finset.sum_eq_zero_iff.mp hrest) k (Finset.mem_erase.mpr ⟨hkd, hkS⟩)⟩

private lemma sum_eq_two_cases {S : Finset ℕ} {f : ℕ → ℕ} (h : ∑ x ∈ S, f x = 2) :
    (∃ d ∈ S, f d = 2 ∧ ∀ k ∈ S, k ≠ d → f k = 0) ∨
      (∃ d₁ ∈ S, ∃ d₂ ∈ S, d₁ ≠ d₂ ∧ f d₁ = 1 ∧ f d₂ = 1 ∧
        ∀ k ∈ S, k ≠ d₁ → k ≠ d₂ → f k = 0) := by
  have hex : ∃ d₁ ∈ S, f d₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ x ∈ S, f x = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨d₁, hd₁S, hfd₁⟩ := hex
  have herase := Finset.add_sum_erase S f hd₁S; rw [h] at herase
  rcases (by omega : f d₁ = 2 ∨ (f d₁ = 1 ∧ ∑ x ∈ S.erase d₁, f x = 1)) with
    hfd2 | ⟨hfd1, hrest1⟩
  · have hrest0 : ∑ x ∈ S.erase d₁, f x = 0 := by omega
    exact Or.inl ⟨d₁, hd₁S, hfd2,
      fun k hkS hkd ↦ (Finset.sum_eq_zero_iff.mp hrest0) k (Finset.mem_erase.mpr ⟨hkd, hkS⟩)⟩
  · obtain ⟨d₂, hd₂_mem, hfd₂, hzero⟩ := sum_eq_one_exists hrest1
    obtain ⟨hd₂_ne, hd₂S⟩ := Finset.mem_erase.mp hd₂_mem
    exact Or.inr ⟨d₁, hd₁S, d₂, hd₂S, hd₂_ne.symm, hfd1, hfd₂,
      fun k hkS hk1 hk2 ↦ hzero k (Finset.mem_erase.mpr ⟨hk1, hkS⟩) hk2⟩

private lemma eq_four_or_odd_prime_of_no_proper_divisor_gt_two {d : ℕ} (hd : 2 < d)
    (hno : ∀ k : ℕ, 2 < k → k < d → ¬ k ∣ d) :
    d = 4 ∨ (d.Prime ∧ d ≠ 2) := by
  set p := d.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ d := Nat.minFac_dvd d
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  rcases eq_or_lt_of_le (Nat.minFac_le (n := d) (by omega)) with hp_eq | hp_lt
  · exact Or.inr ⟨hp_eq ▸ hp_prime, by omega⟩
  · by_cases hp2 : 2 < p
    · exact False.elim (hno p hp2 hp_lt hp_dvd)
    · obtain ⟨m, hm⟩ : 2 ∣ d := (show p = 2 by omega) ▸ hp_dvd
      rcases (by omega : m = 2 ∨ 2 < m) with rfl | hm2
      · exact Or.inl hm
      · exact False.elim (hno m hm2 (by omega) ⟨2, by rw [hm, mul_comm]⟩)

private lemma isCyclic_of_subgroup_natCard_eq {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [IsCyclic H] (hH : Nat.card H = Nat.card G) : IsCyclic G := by
  have : Finite H := Subtype.finite
  obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  exact isCyclic_of_orderOf_eq_card (x : G) ((Subgroup.orderOf_coe x).trans (hx.trans hH))

private lemma eq_two_mul_of_dvd_of_lt {d n : ℕ} (hn : 0 < n) (hdvd : d ∣ 2 * n) (hlt : n < d) :
    d = 2 * n := by
  obtain ⟨m, hm⟩ := hdvd
  rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm2 <;> [omega; omega; nlinarith]

private lemma one_add_totient_add_totient_le_of_dvd {d₁ d₂ : ℕ}
    (hd₁ : 1 < d₁) (hlt : d₁ < d₂) (hdvd : d₁ ∣ d₂) :
    1 + d₁.totient + d₂.totient ≤ d₂ := by
  let T : Finset ℕ := {1, d₁, d₂}
  have hsub : T ⊆ d₂.divisors := fun k hk ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd d₂, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have h1 : (1 : ℕ) ∉ ({d₁, d₂} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : d₁ ∉ ({d₂} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  have hsum_T : ∑ k ∈ T, k.totient = 1 + d₁.totient + d₂.totient := by
    rw [show T = insert 1 (insert d₁ {d₂}) from rfl, Finset.sum_insert h1,
      Finset.sum_insert h2, Finset.sum_singleton, Nat.totient_one, add_assoc]
  exact hsum_T ▸ (Finset.sum_le_sum_of_subset hsub).trans_eq (Nat.sum_totient d₂)

private lemma exists_orderOf_mul_of_unique_cyclic_primes {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcnt_p : Group.cyclicSubgroupCount G p = 1)
    (hcnt_q : Group.cyclicSubgroupCount G q = 1) :
    0 < Group.cyclicSubgroupCount G (p * q) := by
  obtain ⟨Hp, hHp_cyc, hHp_card⟩ :=
    exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (by omega : 0 < Group.cyclicSubgroupCount G p)
  obtain ⟨Hq, hHq_cyc, hHq_card⟩ :=
    exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (by omega : 0 < Group.cyclicSubgroupCount G q)
  have hHp_norm : Hp.Normal := normal_of_cyclicSubgroupCount_eq_one Hp (hHp_card ▸ hcnt_p)
  have hHq_norm : Hq.Normal := normal_of_cyclicSubgroupCount_eq_one Hq (hHq_card ▸ hcnt_q)
  have : Finite Hp := Subtype.finite
  have : Finite Hq := Subtype.finite
  obtain ⟨x, hx_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Hp)
  obtain ⟨y, hy_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Hq)
  have hxG : orderOf (x : G) = p := (Subgroup.orderOf_coe x).trans (hx_ord.trans hHp_card)
  have hyG : orderOf (y : G) = q := (Subgroup.orderOf_coe y).trans (hy_ord.trans hHq_card)
  set c : G := (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹
  have hc_Hp : c ∈ Hp := by
    simpa [c, mul_assoc] using
      Hp.mul_mem x.2 (hHp_norm.conj_mem (x : G)⁻¹ (Hp.inv_mem x.2) (y : G))
  have hc_Hq : c ∈ Hq :=
    Hq.mul_mem (hHq_norm.conj_mem (y : G) y.2 (x : G)) (Hq.inv_mem y.2)
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hc_dvd_p : orderOf c ∣ p := by
    rw [← hHp_card, show c = ((⟨c, hc_Hp⟩ : Hp) : G) from rfl, Subgroup.orderOf_coe]
    exact orderOf_dvd_natCard (⟨c, hc_Hp⟩ : Hp)
  have hc_dvd_q : orderOf c ∣ q := by
    rw [← hHq_card, show c = ((⟨c, hc_Hq⟩ : Hq) : G) from rfl, Subgroup.orderOf_coe]
    exact orderOf_dvd_natCard (⟨c, hc_Hq⟩ : Hq)
  have hc_one : c = 1 := orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hc_dvd_p hc_dvd_q))
  have hcomm : Commute (x : G) (y : G) := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hc_one)
  have hcop_ord : (orderOf (x : G)).Coprime (orderOf (y : G)) := by rw [hxG, hyG]; exact hcop
  exact cyclicSubgroupCount_pos_of_exists_orderOf
    ⟨(x : G) * (y : G), by rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop_ord, hxG, hyG]⟩

end PrivateHelpers

/-! ### 2. Groups with $|C(G)| = |G| / 2$ and $\frac{|G|}{2} - 3 \le \mathcal{O}_2(G) \le
\frac{|G|}{2} - 1$ -/

section HalfOrderNearMaxInvolutions

/-- No finite group $G$ satisfies both $2 |C(G)| = |G|$ and $2 \mathcal{O}_2(G) + 2 = |G|$. -/
theorem not_half_card_and_numInvolutions_eq_half_sub_one {G : Type*} [Group G] [Finite G] :
    ¬ (2 * Group.numCyclicSubgroups G = Nat.card G ∧
      2 * Group.numInvolutions G + 2 = Nat.card G) := by
  rintro ⟨hC, hO2⟩
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hcyc := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
  have hnat := Group.natCard_eq_one_add_numInvolutions_add_sum G
  have hsum0 : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      Group.cyclicSubgroupCount G d = 0 := by
    omega
  have htot0 : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      d.totient * Group.cyclicSubgroupCount G d = 0 :=
    Finset.sum_eq_zero fun d hd ↦ by
      rw [(Finset.sum_eq_zero_iff.mp hsum0) d hd, mul_zero]
  omega

/-- Rational-cast form of `not_half_card_and_numInvolutions_eq_half_sub_one`: no finite group $G$
satisfies $|C(G)| = |G| / 2$ and $\mathcal{O}_2(G) = |G| / 2 - 1$. -/
theorem not_half_card_and_numInvolutions_eq_half_sub_one_rat {G : Type*} [Group G] [Finite G] :
    ¬ ((Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2 ∧
      (Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 1) := by
  rintro ⟨hC, hO2⟩
  apply not_half_card_and_numInvolutions_eq_half_sub_one (G := G)
  refine ⟨?_, ?_⟩
  · exact Nat.cast_injective (R := ℚ) (by push_cast; linarith)
  · exact Nat.cast_injective (R := ℚ) (by push_cast; linarith)

/-- No finite group $G$ satisfies both $2 |C(G)| = |G|$ and $2 \mathcal{O}_2(G) + 4 = |G|$. -/
theorem not_half_card_and_numInvolutions_eq_half_sub_two {G : Type*} [Group G] [Finite G] :
    ¬ (2 * Group.numCyclicSubgroups G = Nat.card G ∧
      2 * Group.numInvolutions G + 4 = Nat.card G) := by
  rintro ⟨hC, hO2⟩
  set n := Group.numCyclicSubgroups G
  have hcard : Nat.card G = 2 * n := hC.symm
  have hn2 : 2 ≤ n := by omega
  have hcyc := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
  have hnat := Group.natCard_eq_one_add_numInvolutions_add_sum G
  have hsum1 : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      Group.cyclicSubgroupCount G d = 1 := by
    omega
  have htot_sum : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      d.totient * Group.cyclicSubgroupCount G d = n + 1 := by
    omega
  obtain ⟨d, hdS, hd_cnt, hd_zero⟩ := sum_eq_one_exists hsum1
  have htot_eq : d.totient = n + 1 := by
    rw [Finset.sum_eq_single d
      (fun k hkS hkd ↦ by rw [hd_zero k hkS hkd, mul_zero])
      (fun hnot ↦ False.elim (hnot hdS)), hd_cnt, mul_one] at htot_sum
    exact htot_sum
  obtain ⟨hd_div, hd_gt2⟩ := Finset.mem_filter.mp hdS
  have hd_dvd : d ∣ 2 * n := hcard ▸ (Nat.mem_divisors.mp hd_div).1
  have hd_lt_tot : d.totient < d := Nat.totient_lt d (by omega)
  have hd_eq : d = 2 * n := eq_two_mul_of_dvd_of_lt (by omega) hd_dvd (by omega)
  obtain ⟨H, _, hH⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
    (by omega : 0 < Group.cyclicSubgroupCount G d)
  have : IsCyclic G := isCyclic_of_subgroup_natCard_eq H (hH.trans (hd_eq.trans hcard.symm))
  have hO2_eq1 : Group.numInvolutions G = 1 := by
    rw [IsCyclic.numInvolutions_eq G, hcard, ite_eq_left_iff.mpr fun h ↦
      False.elim (h (dvd_mul_right 2 n))]
  have hn3 : n = 3 := by omega
  have hd6 : d = 6 := by omega
  rw [hd6, hn3] at htot_eq
  exact absurd htot_eq (by decide)

/-- Rational-cast form of `not_half_card_and_numInvolutions_eq_half_sub_two`: no finite group $G$
satisfies $|C(G)| = |G| / 2$ and $\mathcal{O}_2(G) = |G| / 2 - 2$. -/
theorem not_half_card_and_numInvolutions_eq_half_sub_two_rat {G : Type*} [Group G] [Finite G] :
    ¬ ((Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2 ∧
      (Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 2) := by
  rintro ⟨hC, hO2⟩
  apply not_half_card_and_numInvolutions_eq_half_sub_two (G := G)
  refine ⟨?_, ?_⟩
  · exact Nat.cast_injective (R := ℚ) (by push_cast; linarith)
  · exact Nat.cast_injective (R := ℚ) (by push_cast; linarith)

private lemma zmod_eight_of_two_unique_cyclic_gt_two {G : Type*} [Group G] [Finite G]
    {n d₁ d₂ : ℕ} (hcard : Nat.card G = 2 * n) (hO2 : Group.numInvolutions G + 3 = n)
    (hlt : d₁ < d₂) (hd₁S : d₁ ∈ (Nat.card G).divisors.filter (2 < ·))
    (hd₂S : d₂ ∈ (Nat.card G).divisors.filter (2 < ·))
    (hcnt₁ : Group.cyclicSubgroupCount G d₁ = 1) (hcnt₂ : Group.cyclicSubgroupCount G d₂ = 1)
    (hzero : ∀ k ∈ (Nat.card G).divisors.filter (2 < ·),
      k ≠ d₁ → k ≠ d₂ → Group.cyclicSubgroupCount G k = 0)
    (htot : d₁.totient + d₂.totient = n + 2) :
    Nonempty (G ≃* Multiplicative (ZMod 8)) := by
  have hd₁_gt2 : 2 < d₁ := (Finset.mem_filter.mp hd₁S).2
  have hd₂_gt2 : 2 < d₂ := (Finset.mem_filter.mp hd₂S).2
  have hd₂_dvd : d₂ ∣ 2 * n := hcard ▸ (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂S).1).1
  have hzero_all : ∀ k : ℕ, 2 < k → k ≠ d₁ → k ≠ d₂ → Group.cyclicSubgroupCount G k = 0 := by
    intro k hk2 hk1 hk2'
    by_cases hkdvd : k ∣ Nat.card G
    · exact hzero k (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hkdvd, Nat.card_pos.ne'⟩, hk2⟩)
        hk1 hk2'
    · exact cyclicSubgroupCount_eq_zero_of_not_dvd hkdvd
  by_cases hdvd : d₁ ∣ d₂
  · have hle_d₂ := one_add_totient_add_totient_le_of_dvd (by omega) hlt hdvd
    have hd₂_eq : d₂ = 2 * n := eq_two_mul_of_dvd_of_lt (by omega) hd₂_dvd (by omega)
    obtain ⟨H₂, _, hH₂⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
      (by omega : 0 < Group.cyclicSubgroupCount G d₂)
    have hcycG : IsCyclic G :=
      isCyclic_of_subgroup_natCard_eq H₂ (hH₂.trans (hd₂_eq.trans hcard.symm))
    have hO2_eq1 : Group.numInvolutions G = 1 := by
      rw [IsCyclic.numInvolutions_eq G, hcard, ite_eq_left_iff.mpr fun h ↦
        False.elim (h (dvd_mul_right 2 n))]
    have hcard8 : Nat.card G = 8 := by omega
    exact ⟨(zmodCyclicMulEquiv hcycG).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcard8).toAddEquiv)⟩
  · obtain ⟨H₁, _, hH₁⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
      (by omega : 0 < Group.cyclicSubgroupCount G d₁)
    obtain ⟨H₂, _, hH₂⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
      (by omega : 0 < Group.cyclicSubgroupCount G d₂)
    have hd₁_form : d₁ = 4 ∨ (d₁.Prime ∧ d₁ ≠ 2) := by
      refine eq_four_or_odd_prime_of_no_proper_divisor_gt_two hd₁_gt2 fun k hk2 hklt hkdvd ↦ ?_
      have := cyclicSubgroupCount_dvd_of_le H₁ hH₁ hkdvd
      have := hzero_all k hk2 (by omega) (by omega); omega
    have hd₂_form : d₂ = 4 ∨ (d₂.Prime ∧ d₂ ≠ 2) := by
      refine eq_four_or_odd_prime_of_no_proper_divisor_gt_two hd₂_gt2 fun k hk2 hklt hkdvd ↦ ?_
      have := cyclicSubgroupCount_dvd_of_le H₂ hH₂ hkdvd
      have := hzero_all k hk2 (fun hk_eq ↦ hdvd (hk_eq ▸ hkdvd)) (by omega); omega
    rcases hd₁_form with rfl | ⟨hp₁, hp₁_ne2⟩
    · rcases hd₂_form with rfl | ⟨hp₂, hp₂_ne2⟩
      · omega
      · have htot4 : (4 : ℕ).totient = 2 := by decide
        have htotp : d₂.totient = d₂ - 1 := Nat.totient_prime hp₂
        have hd₂_dvd2 : d₂ ∣ 2 := (Nat.dvd_add_right hd₂_dvd).mp ⟨2, by omega⟩
        have := Nat.le_of_dvd (by decide) hd₂_dvd2; omega
    · rcases hd₂_form with rfl | ⟨hp₂, hp₂_ne2⟩
      · rw [show d₁ = 3 by omega] at htot
        have : (3 : ℕ).totient + (4 : ℕ).totient = 4 := by decide
        omega
      · have := exists_orderOf_mul_of_unique_cyclic_primes hp₁ hp₂ hlt.ne hcnt₁ hcnt₂
        have := hzero_all (d₁ * d₂) (by nlinarith) (by nlinarith) (by nlinarith); omega

/-- A finite group $G$ satisfies both $2 |C(G)| = |G|$ and $2 \mathcal{O}_2(G) + 6 = |G|$ if and
only if $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/8\mathbb{Z})$. -/
theorem half_card_and_numInvolutions_eq_half_sub_three_iff {G : Type*} [Group G] [Finite G] :
    (2 * Group.numCyclicSubgroups G = Nat.card G ∧
      2 * Group.numInvolutions G + 6 = Nat.card G) ↔
      Nonempty (G ≃* Multiplicative (ZMod 8)) := by
  constructor
  · rintro ⟨hC, hO2⟩
    set n := Group.numCyclicSubgroups G
    have hcard : Nat.card G = 2 * n := hC.symm
    have hO2_n : Group.numInvolutions G + 3 = n := by omega
    have hcyc := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
    have hnat := Group.natCard_eq_one_add_numInvolutions_add_sum G
    let S : Finset ℕ := (Nat.card G).divisors.filter (2 < ·)
    have hsum2 : ∑ d ∈ S, Group.cyclicSubgroupCount G d = 2 := by dsimp only [S]; omega
    have htot_sum : ∑ d ∈ S, d.totient * Group.cyclicSubgroupCount G d = n + 2 := by
      dsimp only [S]; omega
    rcases sum_eq_two_cases hsum2 with
      ⟨d, hdS, hd_cnt, hd_zero⟩ | ⟨d₁, hd₁S, d₂, hd₂S, hd_ne, hcnt₁, hcnt₂, hzero⟩
    · exfalso
      have htot_eq : 2 * d.totient = n + 2 := by
        rw [Finset.sum_eq_single d
          (fun k hkS hkd ↦ by rw [hd_zero k hkS hkd, mul_zero])
          (fun hnot ↦ False.elim (hnot hdS)), hd_cnt, mul_comm] at htot_sum
        exact htot_sum
      obtain ⟨hd_div, hd_gt2⟩ := Finset.mem_filter.mp hdS
      have hd_dvd : d ∣ 2 * n := hcard ▸ (Nat.mem_divisors.mp hd_div).1
      obtain ⟨H, _, hH⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
        (by omega : 0 < Group.cyclicSubgroupCount G d)
      have hd_form : d = 4 ∨ (d.Prime ∧ d ≠ 2) := by
        refine eq_four_or_odd_prime_of_no_proper_divisor_gt_two hd_gt2 fun k hk2 hklt hkdvd ↦ ?_
        have hpos : 1 ≤ Group.cyclicSubgroupCount G k := cyclicSubgroupCount_dvd_of_le H hH hkdvd
        have hk_dvdG : k ∣ Nat.card G := dvd_trans hkdvd (Nat.mem_divisors.mp hd_div).1
        have hkS : k ∈ S :=
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hk_dvdG, Nat.card_pos.ne'⟩, hk2⟩
        have h0 : Group.cyclicSubgroupCount G k = 0 := hd_zero k hkS (by omega)
        omega
      rcases hd_form with rfl | ⟨hp, hp_ne2⟩
      · have htot4 : (4 : ℕ).totient = 2 := by decide
        omega
      · have htotp : d.totient = d - 1 := Nat.totient_prime hp
        have h4p : 2 * n + 8 = d * 4 := by omega
        have hd_dvd8 : d ∣ 8 := (Nat.dvd_add_right hd_dvd).mp ⟨4, h4p⟩
        have hd_le8 : d ≤ 8 := Nat.le_of_dvd (by decide) hd_dvd8
        exact hp_ne2 ((by decide : ∀ p ≤ 8, p ∣ 8 → p.Prime → p = 2) d hd_le8 hd_dvd8 hp)
    · have htot12 : d₁.totient + d₂.totient = n + 2 := by
        have her1 := Finset.add_sum_erase S
          (fun k ↦ k.totient * Group.cyclicSubgroupCount G k) hd₁S
        have her2 : ∑ k ∈ S.erase d₁, k.totient * Group.cyclicSubgroupCount G k =
            d₂.totient * Group.cyclicSubgroupCount G d₂ :=
          Finset.sum_eq_single d₂
            (fun k hk_mem hk2 ↦ by
              obtain ⟨hk1, hkS⟩ := Finset.mem_erase.mp hk_mem
              rw [hzero k hkS hk1 hk2, mul_zero])
            (fun hnot ↦ False.elim (hnot (Finset.mem_erase.mpr ⟨hd_ne.symm, hd₂S⟩)))
        rw [htot_sum, her2, hcnt₁, hcnt₂, mul_one, mul_one] at her1
        exact her1
      rcases lt_or_gt_of_ne hd_ne with hlt | hgt
      · exact zmod_eight_of_two_unique_cyclic_gt_two hcard hO2_n hlt hd₁S hd₂S hcnt₁ hcnt₂
          hzero htot12
      · exact zmod_eight_of_two_unique_cyclic_gt_two hcard hO2_n hgt hd₂S hd₁S hcnt₂ hcnt₁
          (fun k hkS hk2 hk1 ↦ hzero k hkS hk1 hk2) ((add_comm _ _).trans htot12)
  · rintro ⟨e⟩
    have hcard8 : Nat.card G = 8 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hcyc4 : Group.numCyclicSubgroups G = 4 := by
      rw [e.numCyclicSubgroups_eq, Group.numCyclicSubgroups_multiplicative_zmod_eight]
    have hinv1 : Group.numInvolutions G = 1 := by
      rw [e.numInvolutions_eq, Group.numInvolutions_multiplicative_zmod]
      decide
    omega

/-- **Classification for $|C(G)| = |G| / 2$ and $\mathcal{O}_2(G) = |G| / 2 - 3$ (integer form)**:
a finite group $G$ with $2 |C(G)| = |G|$ satisfies $2 \mathcal{O}_2(G) + 6 = |G|$ if and only if
$G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/8\mathbb{Z})$. -/
theorem theorem_mainresult_2_part_three {G : Type*} [Group G] [Finite G]
    (hC : 2 * Group.numCyclicSubgroups G = Nat.card G) :
    2 * Group.numInvolutions G + 6 = Nat.card G ↔
      Nonempty (G ≃* Multiplicative (ZMod 8)) :=
  ⟨fun hO2 ↦ half_card_and_numInvolutions_eq_half_sub_three_iff.mp ⟨hC, hO2⟩,
    fun h ↦ (half_card_and_numInvolutions_eq_half_sub_three_iff.mpr h).2⟩

/-- **Classification for $|C(G)| = |G| / 2$ and $\mathcal{O}_2(G) = |G| / 2 - 3$ (rational form)**:
a finite group $G$ with $|C(G)| = |G| / 2$ satisfies $\mathcal{O}_2(G) = |G| / 2 - 3$ if and only
if $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/8\mathbb{Z})$. -/
theorem theorem_mainresult_2_part_three_rat {G : Type*} [Group G] [Finite G]
    (hC : (Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2) :
    (Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 3 ↔
      Nonempty (G ≃* Multiplicative (ZMod 8)) := by
  have hC_nat : 2 * Group.numCyclicSubgroups G = Nat.card G :=
    Nat.cast_injective (R := ℚ) (by push_cast; linarith)
  rw [← theorem_mainresult_2_part_three hC_nat]
  constructor
  · intro hO2
    exact Nat.cast_injective (R := ℚ) (by push_cast; linarith)
  · intro hO2
    have hq : ((2 * Group.numInvolutions G + 6 : ℕ) : ℚ) = (Nat.card G : ℚ) :=
      congrArg Nat.cast hO2
    push_cast at hq
    linarith

/-- **Non-existence for $|C(G)| = |G| / 2$ and $\mathcal{O}_2(G) \in \{|G| / 2 - 2, |G| / 2 - 1\}$
(integer form)**: no finite group $G$ with $2 |C(G)| = |G|$ satisfies
$2 \mathcal{O}_2(G) + 4 = |G|$ or $2 \mathcal{O}_2(G) + 2 = |G|$. -/
theorem theorem_mainresult_2_part_four {G : Type*} [Group G] [Finite G]
    (hC : 2 * Group.numCyclicSubgroups G = Nat.card G) :
    ¬ (2 * Group.numInvolutions G + 4 = Nat.card G ∨
      2 * Group.numInvolutions G + 2 = Nat.card G) := by
  rintro (h4 | h2)
  · exact not_half_card_and_numInvolutions_eq_half_sub_two ⟨hC, h4⟩
  · exact not_half_card_and_numInvolutions_eq_half_sub_one ⟨hC, h2⟩

/-- **Non-existence for $|C(G)| = |G| / 2$ and $\mathcal{O}_2(G) \in \{|G| / 2 - 2, |G| / 2 - 1\}$
(rational form)**: no finite group $G$ with $|C(G)| = |G| / 2$ satisfies
$\mathcal{O}_2(G) = |G| / 2 - 2$ or $\mathcal{O}_2(G) = |G| / 2 - 1$. -/
theorem theorem_mainresult_2_part_four_rat {G : Type*} [Group G] [Finite G]
    (hC : (Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2) :
    ¬ ((Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 2 ∨
      (Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 1) := by
  rintro (h2 | h1)
  · exact not_half_card_and_numInvolutions_eq_half_sub_two_rat ⟨hC, h2⟩
  · exact not_half_card_and_numInvolutions_eq_half_sub_one_rat ⟨hC, h1⟩

end HalfOrderNearMaxInvolutions

/-! ### 3. Classification for $|C(G)| = \frac{|G| + (2r + 1)}{2}$ ($r \ge -1$) -/

section HalfOrderPlusHalf

private lemma card_five_mulEquiv_zmod_five {G : Type*} [Group G] (hcard : Nat.card G = 5) :
    Nonempty (G ≃* Multiplicative (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcyc : IsCyclic G := isCyclic_of_prime_card hcard
  exact ⟨(zmodCyclicMulEquiv hcyc).symm.trans
    (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcard).toAddEquiv)⟩

/-- **Classification for $|C(G)| = \frac{|G| + (2r + 1)}{2}$ ($r \ge -1$, integer form)**:
let $G$ be a finite group and $r \ge -1$ an integer such that $2 |C(G)| = |G| + (2r + 1)$. Then:
1. $r = -1$ if and only if $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$;
2. $r = 0$ if and only if $G$ is trivial (`Subsingleton G`) or $\exp(G) = 3$;
3. $1 \le r$ is impossible. -/
theorem theorem_mainresult_5 {G : Type*} [Group G] [Finite G] {r : ℤ} (hr : -1 ≤ r)
    (hC : 2 * (Group.numCyclicSubgroups G : ℤ) = (Nat.card G : ℤ) + (2 * r + 1)) :
    (r = -1 ↔ Nonempty (G ≃* Multiplicative (ZMod 5))) ∧
    (r = 0 ↔ Subsingleton G ∨ Monoid.exponent G = 3) ∧
    ¬ (1 ≤ r) := by
  set k : ℕ := (r + 1).toNat
  have hk_eq : (k : ℤ) = r + 1 := Int.toNat_of_nonneg (by omega)
  have hk_nat : 2 * Group.numCyclicSubgroups G + 1 = Nat.card G + 2 * k := by omega
  have hodd : ¬ 2 ∣ Nat.card G := fun ⟨m, hm⟩ ↦ by omega
  have hO2 : Group.numInvolutions G = 0 := numInvolutions_eq_zero_of_not_two_dvd hodd
  have hexcess : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      (d.totient - 2) * Group.cyclicSubgroupCount G d + 2 * k = 2 := by
    have hkey := keyStep_excess_sum G
    rw [hO2, add_zero] at hkey
    omega
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro rfl
      have hk0 : k = 0 := by omega
      have hsum2 : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
          (d.totient - 2) * Group.cyclicSubgroupCount G d = 2 := by
        omega
      obtain ⟨hd_cases, h5812, h10, h15⟩ := excess_sum_eq_two_structure hsum2
      have h8 : Group.cyclicSubgroupCount G 8 = 0 :=
        cyclicSubgroupCount_eq_zero_of_not_dvd fun h ↦ hodd (dvd_trans (by decide : 2 ∣ 8) h)
      have h12 : Group.cyclicSubgroupCount G 12 = 0 :=
        cyclicSubgroupCount_eq_zero_of_not_dvd fun h ↦ hodd (dvd_trans (by decide : 2 ∣ 12) h)
      have h5 : Group.cyclicSubgroupCount G 5 = 1 := by omega
      have h3_ndvd : ¬ 3 ∣ Nat.card G :=
        not_three_dvd_of_cyclicSubgroupCount_five_eq_one h5 h15
      have h3 : Group.cyclicSubgroupCount G 3 = 0 :=
        cyclicSubgroupCount_eq_zero_of_not_dvd h3_ndvd
      have h4 : Group.cyclicSubgroupCount G 4 = 0 :=
        cyclicSubgroupCount_eq_zero_of_not_dvd fun h ↦ hodd (dvd_trans (by decide : 2 ∣ 4) h)
      have h6 : Group.cyclicSubgroupCount G 6 = 0 :=
        cyclicSubgroupCount_eq_zero_of_not_dvd fun h ↦ hodd (dvd_trans (by decide : 2 ∣ 6) h)
      have hsum_card : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
          d.totient * Group.cyclicSubgroupCount G d = 4 := by
        obtain ⟨N, _, hN⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
          (by omega : 0 < Group.cyclicSubgroupCount G 5)
        have h5_mem : 5 ∈ (Nat.card G).divisors.filter (2 < ·) := Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hN ▸ Subgroup.card_subgroup_dvd_card N, Nat.card_pos.ne'⟩,
            by decide⟩
        rw [Finset.sum_eq_single 5]
        · rw [h5, mul_one]; decide
        · intro d hdS hd5
          by_cases hcnt : Group.cyclicSubgroupCount G d = 0
          · simp [hcnt]
          · rcases hd_cases d hdS (Nat.pos_of_ne_zero hcnt) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact False.elim (hd5 rfl) | simp [h3, h4, h6, h8, h10, h12]
        · exact fun hnot ↦ False.elim (hnot h5_mem)
      have hcard5 : Nat.card G = 5 := by
        have hpart := Group.natCard_eq_one_add_numInvolutions_add_sum G
        rw [hO2, hsum_card] at hpart
        omega
      exact card_five_mulEquiv_zmod_five hcard5
    · rintro ⟨e⟩
      have hcard5 : Nat.card G = 5 := by
        rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      have hcyc2 : Group.numCyclicSubgroups G = 2 := by
        rw [e.numCyclicSubgroups_eq, Group.numCyclicSubgroups_multiplicative_zmod]; decide
      omega
  · constructor
    · rintro rfl
      have hsum0 : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
          (d.totient - 2) * Group.cyclicSubgroupCount G d = 0 := by omega
      have hpow3 : ∀ x : G, x ^ 3 = 1 := fun x ↦ by
        have hdvd12 : orderOf x ∣ 12 := orderOf_dvd_twelve_of_excess_sum_eq_zero hsum0 x
        have hndvd2 : ¬ 2 ∣ orderOf x := fun h2 ↦ hodd (dvd_trans h2 (orderOf_dvd_natCard x))
        have hord13 : orderOf x = 1 ∨ orderOf x = 3 :=
          (by decide : ∀ m ≤ 12, m ∣ 12 → ¬ 2 ∣ m → 0 < m → m = 1 ∨ m = 3)
            (orderOf x) (Nat.le_of_dvd (by decide) hdvd12) hdvd12 hndvd2 (orderOf_pos x)
        rcases hord13 with h1 | h3
        · rw [orderOf_eq_one_iff.mp h1, one_pow]
        · rw [← h3, pow_orderOf_eq_one]
      rcases subsingleton_or_nontrivial G with hsub | hnontriv
      · exact Or.inl hsub
      · right
        refine Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hpow3) ?_
        obtain ⟨x, hx1⟩ := exists_ne (1 : G)
        exact (orderOf_eq_prime (hpow3 x) hx1) ▸ Monoid.order_dvd_exponent x
    · rintro (hsub | hexp)
      · have hcard1 : Nat.card G = 1 := Nat.card_unique
        have hcyc1 : Group.numCyclicSubgroups G = 1 := by
          rw [Group.numCyclicSubgroups_eq_sum_cyclicSubgroupCount, hcard1]
          simp [Group.cyclicSubgroupCount_one]
        omega
      · have hcyc_eq := numCyclicSubgroups_of_pow_three_eq_one (G := G) fun g ↦ by
          rw [← hexp, Monoid.pow_exponent_eq_one]
        omega
  · intro hr1; omega

/-- **Classification for $|C(G)| = \frac{|G| + (2r + 1)}{2}$ ($r \ge -1$, rational form)**:
rational-cast formulation of `theorem_mainresult_5`. -/
theorem theorem_mainresult_5_rat {G : Type*} [Group G] [Finite G] {r : ℤ} (hr : -1 ≤ r)
    (hC : (Group.numCyclicSubgroups G : ℚ) = ((Nat.card G : ℚ) + (2 * (r : ℚ) + 1)) / 2) :
    (r = -1 ↔ Nonempty (G ≃* Multiplicative (ZMod 5))) ∧
    (r = 0 ↔ Subsingleton G ∨ Monoid.exponent G = 3) ∧
    ¬ (1 ≤ r) := by
  have hq : ((2 * (Group.numCyclicSubgroups G : ℤ) : ℤ) : ℚ) =
      (((Nat.card G : ℤ) + (2 * r + 1) : ℤ) : ℚ) := by push_cast; linarith
  exact theorem_mainresult_5 hr (Int.cast_injective hq)

end HalfOrderPlusHalf

/-! ### 4. Prime-Divisor Restrictions for $|G| = 2n$ and $|C(G)| = n + r$ -/

section EvenOrderPrimeDivisors

/-- **Prime-divisor restriction for $\mathcal{O}_2(G) = 2r - 1$**: if $G$ is a finite group of
order $2n$ satisfying $|C(G)| = n + r$ and $\mathcal{O}_2(G) = 2r - 1$ with $1 \le r \le n$, then
every prime dividing $|G|$ is either $2$ or $3$ (i.e., $G$ is a $\{2\}$-group or a
$\{2, 3\}$-group). -/
theorem section4_lemma_part_one {G : Type*} [Group G] [Finite G] {n r : ℕ}
    (hcard : Nat.card G = 2 * n) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (hC : Group.numCyclicSubgroups G = n + r)
    (hO2 : Group.numInvolutions G = 2 * r - 1) :
    ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3 := by
  have hcyc := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
  have hrem : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      Group.cyclicSubgroupCount G d = n - r := by
    rw [hC, hO2, ← Nat.sub_add_cancel hrn] at hcyc; omega
  have htot : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      d.totient * Group.cyclicSubgroupCount G d = 2 * (n - r) := by
    let m := ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      d.totient * Group.cyclicSubgroupCount G d
    have hnat : Nat.card G = 1 + Group.numInvolutions G + m :=
      Group.natCard_eq_one_add_numInvolutions_add_sum G
    rw [hcard, hO2, ← Nat.sub_add_cancel hrn] at hnat; omega
  have hsum0 : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      (d.totient - 2) * Group.cyclicSubgroupCount G d = 0 := by
    have hex := excess_add_two_mul_sum G; rw [hrem, htot] at hex; omega
  intro p hp hp_dvd
  obtain ⟨x, hx_ord⟩ := exists_orderOf_eq_of_prime_dvd hp hp_dvd
  have hdvd12 : p ∣ 12 := hx_ord ▸ orderOf_dvd_twelve_of_excess_sum_eq_zero hsum0 x
  exact (by decide : ∀ p ≤ 12, p ∣ 12 → p.Prime → p = 2 ∨ p = 3) p
    (Nat.le_of_dvd (by decide) hdvd12) hdvd12 hp

/-- **Prime-divisor restriction for $\mathcal{O}_2(G) = 2r + 1$**: if $G$ is a finite group of
order $2n$ satisfying $|C(G)| = n + r$ and $\mathcal{O}_2(G) = 2r + 1$ with $r + 3 \le n$ (in
particular, for $1 \le r \le n - 3$), then either every prime dividing $|G|$ lies in $\{2, 3\}$ or
every prime dividing $|G|$ lies in $\{2, 5\}$. -/
theorem section4_lemma_part_two {G : Type*} [Group G] [Finite G] {n r : ℕ}
    (hcard : Nat.card G = 2 * n) (hrn : r + 3 ≤ n)
    (hC : Group.numCyclicSubgroups G = n + r)
    (hO2 : Group.numInvolutions G = 2 * r + 1) :
    (∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3) ∨
      (∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 5) := by
  have hcyc := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
  have hrem : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      Group.cyclicSubgroupCount G d = n - (r + 3) + 1 := by
    rw [hC, hO2, ← Nat.sub_add_cancel hrn] at hcyc; omega
  have htot : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      d.totient * Group.cyclicSubgroupCount G d = 2 * (n - (r + 3)) + 4 := by
    let m := ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      d.totient * Group.cyclicSubgroupCount G d
    have hnat : Nat.card G = 1 + Group.numInvolutions G + m :=
      Group.natCard_eq_one_add_numInvolutions_add_sum G
    rw [hcard, hO2, ← Nat.sub_add_cancel hrn] at hnat; omega
  have hsum2 : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      (d.totient - 2) * Group.cyclicSubgroupCount G d = 2 := by
    have hex := excess_add_two_mul_sum G; rw [hrem, htot] at hex; omega
  obtain ⟨hd_cases, h5812, h10, h15_eq0⟩ := excess_sum_eq_two_structure hsum2
  let S : Finset ℕ := (Nat.card G).divisors.filter (2 < ·)
  rcases Nat.eq_zero_or_pos (Group.cyclicSubgroupCount G 5) with h5_zero | h5_pos
  · left; intro p hp hp_dvd
    obtain ⟨x, hx_ord⟩ := exists_orderOf_eq_of_prime_dvd hp hp_dvd
    have hdvd24 : p ∣ 24 := by
      rw [← hx_ord]; set d := orderOf x
      have hd_pos : 0 < d := orderOf_pos x
      by_cases hd2 : d ≤ 2
      · rcases (by omega : d = 1 ∨ d = 2) with h1 | h2 <;> [rw [h1]; rw [h2]] <;> decide
      · push Not at hd2
        have hd_mem : d ∈ S := Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨orderOf_dvd_natCard x, Nat.card_pos.ne'⟩, hd2⟩
        have hcnt_pos : 0 < Group.cyclicSubgroupCount G d :=
          cyclicSubgroupCount_pos_of_exists_orderOf ⟨x, rfl⟩
        rcases hd_cases d hd_mem hcnt_pos with h | h | h | h | h | h | h <;>
          first | (rw [h]; decide) | (rw [h] at hcnt_pos; omega)
    exact (by decide : ∀ p ≤ 24, p ∣ 24 → p.Prime → p = 2 ∨ p = 3) p
      (Nat.le_of_dvd (by decide) hdvd24) hdvd24 hp
  · right
    have h5_eq1 : Group.cyclicSubgroupCount G 5 = 1 := by omega
    have h3_ndvd : ¬ 3 ∣ Nat.card G :=
      not_three_dvd_of_cyclicSubgroupCount_five_eq_one h5_eq1 h15_eq0
    intro p hp hp_dvd
    obtain ⟨x, hx_ord⟩ := exists_orderOf_eq_of_prime_dvd hp hp_dvd
    have hdvd20 : p ∣ 20 := by
      rw [← hx_ord]; set d := orderOf x
      have hd_pos : 0 < d := orderOf_pos x
      by_cases hd2 : d ≤ 2
      · rcases (by omega : d = 1 ∨ d = 2) with h1 | h2 <;> [rw [h1]; rw [h2]] <;> decide
      · push Not at hd2
        have hd_mem : d ∈ S := Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨orderOf_dvd_natCard x, Nat.card_pos.ne'⟩, hd2⟩
        have hcnt_pos : 0 < Group.cyclicSubgroupCount G d :=
          cyclicSubgroupCount_pos_of_exists_orderOf ⟨x, rfl⟩
        have hd_dvdG : d ∣ Nat.card G := orderOf_dvd_natCard x
        rcases hd_cases d hd_mem hcnt_pos with h | h | h | h | h | h | h
        · rw [h] at hd_dvdG; exact False.elim (h3_ndvd hd_dvdG)
        · rw [h]; decide
        · rw [h] at hd_dvdG; exact False.elim (h3_ndvd (dvd_trans (by decide : 3 ∣ 6) hd_dvdG))
        · rw [h]; decide
        · rw [h] at hcnt_pos; omega
        · rw [h] at hcnt_pos; omega
        · rw [h] at hcnt_pos; omega
    exact (by decide : ∀ p ≤ 20, p ∣ 20 → p.Prime → p = 2 ∨ p = 5) p
      (Nat.le_of_dvd (by decide) hdvd20) hdvd20 hp

/-- **Combined prime-divisor restriction for $\mathcal{O}_2(G) = 2r + 1$**: if $G$ is a finite
group of order $2n$ satisfying $|C(G)| = n + r$ and $\mathcal{O}_2(G) = 2r + 1$ with $r + 3 \le n$
(in particular, for $1 \le r \le n - 3$), then every prime dividing $|G|$ lies in $\{2, 3, 5\}$
(i.e., $G$ is a $\{2\}$-group, $\{2, 3\}$-group, or $\{2, 5\}$-group). -/
theorem section4_lemma_part_two' {G : Type*} [Group G] [Finite G] {n r : ℕ}
    (hcard : Nat.card G = 2 * n) (hrn : r + 3 ≤ n)
    (hC : Group.numCyclicSubgroups G = n + r)
    (hO2 : Group.numInvolutions G = 2 * r + 1) :
    ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3 ∨ p = 5 := by
  intro p hp hp_dvd
  rcases section4_lemma_part_two hcard hrn hC hO2 with h23 | h25
  · exact (h23 p hp hp_dvd).imp id Or.inl
  · exact (h25 p hp hp_dvd).imp id Or.inr

end EvenOrderPrimeDivisors

end Papers.arxiv_2506_21163

end
