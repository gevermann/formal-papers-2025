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
public import Papers.arxiv_2506_21163.ConcreteGroups

import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_21163.KeyStep
import Papers.arxiv_2506_21163.TwoGroupUniqueInv

/-!
# Classification of Finite Groups with $|C(G)| = |G| / 2 - 1$ and $\mathcal{O}_2(G) = 1$

This module formalizes Section 3.4 (`\label{o2G=1, |G|/2-1}`, Properties $(P_3)$ and $(P_4)$,
and `\label{lemma9}`) of Chhajer, Hatui, and Sharma (*Finite groups with nearly
half as many cyclic subgroups as elements*, `arXiv:2506.21163v2`) under standard Lean axioms:

1. **Excess-sum dichotomy for $|C(G)| = |G| / 2 - 1$ and $\mathcal{O}_2(G) = 1$**:
   - `PropertyP3` and `PropertyP4`, capturing the two even partitions of the excess sum $s = 4$
     when $2 |C(G)| + 2 = |G|$ and $\mathcal{O}_2(G) = 1$.
   - `not_propertyP3` and `half_sub_one_numInvolutions_one_iff_propertyP4`: no group satisfies
     `PropertyP3`, so $2 |C(G)| + 2 = |G| \wedge \mathcal{O}_2(G) = 1$ is equivalent to
     `PropertyP4 G`.
2. **Structural classification under `PropertyP4`**:
   - `lemma8` and `cyclicSubgroupCount_five_and_ten_of_propertyP4`: for the two distinct cyclic
     subgroups $K_1, K_2$ with $\varphi(|K_i|) = 4$, orders $8$ and $12$ cannot occur and
     $\{|K_1|, |K_2|\} = \{5, 10\}$ ($n_5(G) = n_{10}(G) = 1$, $n_8(G) = n_{12}(G) = 0$).
   - `lemma9`: every finite group satisfying `PropertyP4` is a $\{2, 5\}$-group isomorphic to
     $C_{10}$ or `SmallGroup20_1` ($\mathbb{Z}_5 \rtimes \mathbb{Z}_4$).

## Main declarations

* `Papers.arxiv_2506_21163.PropertyP3`, `Papers.arxiv_2506_21163.propertyP3_iff`,
  `Papers.arxiv_2506_21163.not_propertyP3`
* `Papers.arxiv_2506_21163.PropertyP4`, `Papers.arxiv_2506_21163.propertyP4_iff`,
  `Papers.arxiv_2506_21163.half_sub_one_numInvolutions_one_iff_propertyP3_or_propertyP4`,
  `Papers.arxiv_2506_21163.half_sub_one_numInvolutions_one_iff_propertyP4`
* `Papers.arxiv_2506_21163.lemma8`,
  `Papers.arxiv_2506_21163.cyclicSubgroupCount_five_and_ten_of_propertyP4`,
  `Papers.arxiv_2506_21163.lemma9`

## Source correspondence

Citing `Classification.tex` (`arXiv:2506.21163v2`):

* `\label{o2G=1, |G|/2-1}` (lines 569–597): `PropertyP3`, `PropertyP4`, `not_propertyP3`,
  `half_sub_one_numInvolutions_one_iff_propertyP3_or_propertyP4`,
  `half_sub_one_numInvolutions_one_iff_propertyP4`.
* `\label{lemma8}` (lines 599–621): `lemma8`, `cyclicSubgroupCount_five_and_ten_of_propertyP4`.
* `\label{lemma9}` (lines 623–629): `lemma9`.
-/

public section

namespace Papers.arxiv_2506_21163

/-! ### 1. Properties $(P_3)$ and $(P_4)$ and Elimination of $(P_3)$ -/

section PropertyP3AndP4

/-- `PropertyP3 G` holds when $\mathcal{O}_2(G) = 1$, there is a unique cyclic subgroup of order
$d$ with $\varphi(d) = 6$ ($n_7(G) + n_9(G) + n_{14}(G) + n_{18}(G) = 1$), and
$2(n_3(G) + n_4(G) + n_6(G) + 4) = |G|$. -/
def PropertyP3 (G : Type*) [Group G] : Prop :=
  Group.numInvolutions G = 1 ∧
    (Group.cyclicSubgroupCount G 7 + Group.cyclicSubgroupCount G 9 +
      Group.cyclicSubgroupCount G 14 + Group.cyclicSubgroupCount G 18 = 1) ∧
    2 * (Group.cyclicSubgroupCount G 3 + Group.cyclicSubgroupCount G 4 +
      Group.cyclicSubgroupCount G 6 + 4) = Nat.card G

/-- Equivalence characterizing `PropertyP3`. -/
@[grind =]
theorem propertyP3_iff (G : Type*) [Group G] :
    PropertyP3 G ↔
      Group.numInvolutions G = 1 ∧
        (Group.cyclicSubgroupCount G 7 + Group.cyclicSubgroupCount G 9 +
          Group.cyclicSubgroupCount G 14 + Group.cyclicSubgroupCount G 18 = 1) ∧
        2 * (Group.cyclicSubgroupCount G 3 + Group.cyclicSubgroupCount G 4 +
          Group.cyclicSubgroupCount G 6 + 4) = Nat.card G :=
  Iff.rfl

/-- `PropertyP4 G` holds when $\mathcal{O}_2(G) = 1$, there are exactly two cyclic subgroups of
orders $d$ with $\varphi(d) = 4$ ($n_5(G) + n_8(G) + n_{10}(G) + n_{12}(G) = 2$), and
$2(n_3(G) + n_4(G) + n_6(G) + 5) = |G|$. -/
def PropertyP4 (G : Type*) [Group G] : Prop :=
  Group.numInvolutions G = 1 ∧
    (Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
      Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12 = 2) ∧
    2 * (Group.cyclicSubgroupCount G 3 + Group.cyclicSubgroupCount G 4 +
      Group.cyclicSubgroupCount G 6 + 5) = Nat.card G

/-- Equivalence characterizing `PropertyP4`. -/
@[grind =]
theorem propertyP4_iff (G : Type*) [Group G] :
    PropertyP4 G ↔
      Group.numInvolutions G = 1 ∧
        (Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
          Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12 = 2) ∧
        2 * (Group.cyclicSubgroupCount G 3 + Group.cyclicSubgroupCount G 4 +
          Group.cyclicSubgroupCount G 6 + 5) = Nat.card G :=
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

private lemma commute_of_isInvolution_of_numInvolutions_eq_one {G : Type*} [Group G] [Finite G]
    (hinv : Group.numInvolutions G = 1) {t : G} (ht : Group.IsInvolution t) (g : G) :
    Commute g t := by
  have : Finite {x : G // Group.IsInvolution x} := Subtype.finite
  rw [Group.numInvolutions_def] at hinv
  have : Subsingleton {x : G // Group.IsInvolution x} :=
    Finite.card_le_one_iff_subsingleton.mp hinv.le
  have hgt : Group.IsInvolution (g * t * g⁻¹) :=
    ht.map_of_injective (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective
  exact mul_inv_eq_iff_eq_mul.mp <|
    congrArg Subtype.val
      (Subsingleton.elim (⟨g * t * g⁻¹, hgt⟩ : {x : G // Group.IsInvolution x}) ⟨t, ht⟩)

private lemma exists_involution_commute_all {G : Type*} [Group G] [Finite G]
    (hinv : Group.numInvolutions G = 1) :
    ∃ t : G, orderOf t = 2 ∧ ∀ g : G, Commute g t := by
  have hpos : 0 < Nat.card {t : G // Group.IsInvolution t} := by
    rw [← Group.numInvolutions_def, hinv]; decide
  obtain ⟨⟨t, ht⟩⟩ := Nat.card_pos_iff.mp hpos
  exact ⟨t, ht.orderOf_eq_two, commute_of_isInvolution_of_numInvolutions_eq_one hinv ht⟩

/-- No group satisfies `PropertyP3`. -/
theorem not_propertyP3 {G : Type*} [Group G] : ¬ PropertyP3 G := by
  intro hP3
  obtain ⟨hinv, h6, h2⟩ := (propertyP3_iff G).mp hP3
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨t, ht_ord, ht_comm⟩ := exists_involution_commute_all hinv
  have h2m_zero : ∀ {m : ℕ}, m = 7 ∨ m = 9 → Group.cyclicSubgroupCount G (2 * m) = 0 := by
    intro m hm; by_contra hne
    obtain ⟨H, _, hH⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (Nat.pos_of_ne_zero hne)
    have hm1 := cyclicSubgroupCount_dvd_of_le H hH (dvd_mul_left m 2)
    have hm2 := cyclicSubgroupCount_dvd_of_le H hH dvd_rfl
    rcases hm with rfl | rfl <;> simp only [Nat.reduceMul] at hm2 ⊢ <;> omega
  have h14 : Group.cyclicSubgroupCount G 14 = 0 := h2m_zero (Or.inl rfl)
  have h18 : Group.cyclicSubgroupCount G 18 = 0 := h2m_zero (Or.inr rfl)
  have hex_m : ∃ m : ℕ, (m = 7 ∨ m = 9) ∧ 0 < Group.cyclicSubgroupCount G m := by
    rcases (by omega : 0 < Group.cyclicSubgroupCount G 7 ∨ 0 < Group.cyclicSubgroupCount G 9) with
      h7 | h9
    · exact ⟨7, Or.inl rfl, h7⟩
    · exact ⟨9, Or.inr rfl, h9⟩
  obtain ⟨m, hm, hm_pos⟩ := hex_m
  obtain ⟨N, _, hNm⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos hm_pos
  have : Finite N := Subtype.finite
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := N)
  have ha_ord : orderOf (a : G) = m := (Subgroup.orderOf_coe a).trans (ha.trans hNm)
  have hat_ord : orderOf ((a : G) * t) = 2 * m := by
    rw [(ht_comm (a : G)).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [ha_ord, ht_ord]; rcases hm with rfl | rfl <;> decide), ha_ord, ht_ord, mul_comm]
  have hpos2m := cyclicSubgroupCount_pos_of_orderOf ((a : G) * t)
  rw [hat_ord, h2m_zero hm] at hpos2m; omega

private lemma sum_divisors_gt_two_eq_sum_finset {G : Type*} [Group G] [Finite G]
    (A : Finset ℕ) (hA : ∀ x ∈ A, 2 < x) (f : ℕ → ℕ)
    (hzero : ∀ d ∈ (Nat.card G).divisors.filter (2 < ·), d ∉ A →
      f d * Group.cyclicSubgroupCount G d = 0) :
    ∑ d ∈ (Nat.card G).divisors.filter (2 < ·), f d * Group.cyclicSubgroupCount G d =
      ∑ d ∈ A, f d * Group.cyclicSubgroupCount G d := by
  let S := (Nat.card G).divisors.filter (2 < ·)
  have hSA : ∑ d ∈ S, f d * Group.cyclicSubgroupCount G d =
      ∑ d ∈ S ∪ A, f d * Group.cyclicSubgroupCount G d :=
    Finset.sum_subset Finset.subset_union_left fun d hdU hdS ↦ by
      have hdA : d ∈ A := (Finset.mem_union.mp hdU).resolve_left hdS
      have hndvd : ¬ d ∣ Nat.card G := fun hdvd ↦ hdS <|
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, Nat.card_pos.ne'⟩, hA d hdA⟩
      rw [cyclicSubgroupCount_eq_zero_of_not_dvd hndvd, mul_zero]
  have hAS : ∑ d ∈ A, f d * Group.cyclicSubgroupCount G d =
      ∑ d ∈ S ∪ A, f d * Group.cyclicSubgroupCount G d :=
    Finset.sum_subset Finset.subset_union_right fun d hdU hdA ↦
      hzero d ((Finset.mem_union.mp hdU).resolve_right hdA) hdA
  exact hSA.trans hAS.symm

private lemma mem_seven_divisors_iff {d : ℕ} :
    (2 < d ∧ (d.totient = 2 ∨ d.totient = 4)) ↔ d ∈ ({3, 4, 6, 5, 8, 10, 12} : Finset ℕ) := by
  rw [totient_eq_two_iff, totient_eq_four_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

private lemma mem_eleven_divisors_iff {d : ℕ} :
    (2 < d ∧ (d.totient = 2 ∨ d.totient = 4 ∨ d.totient = 6)) ↔
      d ∈ ({3, 4, 6, 5, 8, 10, 12, 7, 9, 14, 18} : Finset ℕ) := by
  rw [totient_eq_two_iff, totient_eq_four_iff, totient_eq_six_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- In a finite group $G$ satisfying `PropertyP4`, every divisor $d > 2$ with
$\varphi(d) \notin \{2, 4\}$ satisfies $n_d(G) = 0$. -/
theorem cyclicSubgroupCount_eq_zero_of_propertyP4 {G : Type*} [Group G] [Finite G]
    (hP4 : PropertyP4 G) {d : ℕ} (hd2 : 2 < d) (ht2 : d.totient ≠ 2) (ht4 : d.totient ≠ 4) :
    Group.cyclicSubgroupCount G d = 0 := by
  by_cases hdvd : d ∣ Nat.card G
  · obtain ⟨hinv, h4, h2⟩ := (propertyP4_iff G).mp hP4
    let S : Finset ℕ := (Nat.card G).divisors.filter (2 < ·)
    let A : Finset ℕ := {3, 4, 6, 5, 8, 10, 12}
    have hnat := Group.natCard_eq_one_add_numInvolutions_add_sum G
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun x ↦ x ∈ A)
      (fun x ↦ x.totient * Group.cyclicSubgroupCount G x)
    have hA_eval : ∑ x ∈ A, x.totient * Group.cyclicSubgroupCount G x =
        2 * (Group.cyclicSubgroupCount G 3 + Group.cyclicSubgroupCount G 4 +
          Group.cyclicSubgroupCount G 6) + 8 := by
      have ht : (3 : ℕ).totient = 2 ∧ (4 : ℕ).totient = 2 ∧ (6 : ℕ).totient = 2 ∧
          (5 : ℕ).totient = 4 ∧ (8 : ℕ).totient = 4 ∧ (10 : ℕ).totient = 4 ∧
          (12 : ℕ).totient = 4 := by decide
      simp only [A, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, or_self, not_false_eq_true, Nat.reduceEqDiff,
        ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2]
      omega
    have hA_eq : ∑ x ∈ S.filter (fun x ↦ x ∈ A), x.totient * Group.cyclicSubgroupCount G x =
        ∑ x ∈ A, x.totient * Group.cyclicSubgroupCount G x := by
      refine Finset.sum_subset (fun x hx ↦ (Finset.mem_filter.mp hx).2) fun x hxA hxnot ↦ ?_
      have hx2 : 2 < x := (mem_seven_divisors_iff.mpr hxA).1
      have hnd : ¬ x ∣ Nat.card G := fun hd_x ↦ hxnot <|
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_x, Nat.card_pos.ne'⟩,
          hx2⟩, hxA⟩
      rw [cyclicSubgroupCount_eq_zero_of_not_dvd hnd, mul_zero]
    rw [← hsplit, hA_eq, hA_eval, hinv] at hnat
    have hrest : ∑ x ∈ S.filter (fun x ↦ x ∉ A), x.totient * Group.cyclicSubgroupCount G x = 0 :=
      by omega
    have hd_notA : d ∉ A := fun hdA ↦ by
      rcases (mem_seven_divisors_iff.mpr hdA).2 with h | h <;> contradiction
    have hd_mem : d ∈ S.filter (fun x ↦ x ∉ A) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, Nat.card_pos.ne'⟩, hd2⟩, hd_notA⟩
    exact (mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hrest d hd_mem)).resolve_left
      (Nat.totient_pos.mpr (by omega)).ne'
  · exact cyclicSubgroupCount_eq_zero_of_not_dvd hdvd

/-- In a finite group $G$ satisfying `PropertyP4`, every element $x \in G$ has order in
$\{1, 2, 3, 4, 6, 5, 8, 10, 12\}$. -/
theorem orderOf_mem_of_propertyP4 {G : Type*} [Group G] [Finite G] (hP4 : PropertyP4 G) (x : G) :
    orderOf x ∈ ({1, 2, 3, 4, 6, 5, 8, 10, 12} : Finset ℕ) := by
  have hpos : 0 < orderOf x := orderOf_pos x
  by_cases hle : orderOf x ≤ 2
  · interval_cases h : orderOf x <;> simp
  · have h2lt : 2 < orderOf x := by omega
    have hc_pos := cyclicSubgroupCount_pos_of_orderOf x
    have h24 : (orderOf x).totient = 2 ∨ (orderOf x).totient = 4 := by
      by_contra hnot; push Not at hnot
      have hc0 := cyclicSubgroupCount_eq_zero_of_propertyP4 hP4 h2lt hnot.1 hnot.2
      omega
    have hmem := mem_seven_divisors_iff.mp ⟨h2lt, h24⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; omega

/-- Excess-sum dichotomy for $2 |C(G)| + 2 = |G|$ and $\mathcal{O}_2(G) = 1$: a finite group $G$
satisfies $2 |C(G)| + 2 = |G|$ and $\mathcal{O}_2(G) = 1$ if and only if $G$ satisfies
`PropertyP3 G ∨ PropertyP4 G`. -/
theorem half_sub_one_numInvolutions_one_iff_propertyP3_or_propertyP4
    (G : Type*) [Group G] [Finite G] :
    (2 * Group.numCyclicSubgroups G + 2 = Nat.card G ∧ Group.numInvolutions G = 1) ↔
      PropertyP3 G ∨ PropertyP4 G := by
  let S : Finset ℕ := (Nat.card G).divisors.filter (2 < ·)
  let B : Finset ℕ := {3, 4, 6, 5, 8, 10, 12, 7, 9, 14, 18}
  have hB2 : ∀ x ∈ B, 2 < x := fun x hx ↦ (mem_eleven_divisors_iff.mpr hx).1
  constructor
  · rintro ⟨hC, hinv⟩
    have hex := keyStep_excess_sum G
    change ∑ d ∈ S, (d.totient - 2) * Group.cyclicSubgroupCount G d +
      2 * Group.numCyclicSubgroups G = Nat.card G + 1 + Group.numInvolutions G at hex
    have hsum4 : ∑ d ∈ S, (d.totient - 2) * Group.cyclicSubgroupCount G d = 4 := by omega
    have hzeroB : ∀ d ∈ S, d ∉ B → Group.cyclicSubgroupCount G d = 0 := by
      intro d hd hdB
      have hd2 : 2 < d := (Finset.mem_filter.mp hd).2
      have hnot : ¬ (d.totient = 2 ∨ d.totient = 4 ∨ d.totient = 6) :=
        fun h ↦ hdB (mem_eleven_divisors_iff.mp ⟨hd2, h⟩)
      obtain ⟨k, hk⟩ := totient_even_of_two_lt hd2
      have h2le : 2 ≤ d.totient := two_le_totient_of_two_lt hd2
      have hle4 : (d.totient - 2) * Group.cyclicSubgroupCount G d ≤ 4 :=
        (Finset.single_le_sum (f := fun x ↦ (x.totient - 2) * Group.cyclicSubgroupCount G x)
          (fun _ _ ↦ Nat.zero_le _) hd).trans_eq hsum4
      have hmul : 6 * Group.cyclicSubgroupCount G d ≤ 4 :=
        (Nat.mul_le_mul_right _ (by omega : 6 ≤ d.totient - 2)).trans hle4
      omega
    rw [sum_divisors_gt_two_eq_sum_finset B hB2 (fun d ↦ d.totient - 2)
      (fun d hd hdB ↦ by rw [hzeroB d hd hdB, mul_zero])] at hsum4
    have hcyc := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
    have hcycB : ∑ d ∈ S, Group.cyclicSubgroupCount G d =
        ∑ d ∈ B, Group.cyclicSubgroupCount G d := by
      simpa using sum_divisors_gt_two_eq_sum_finset (G := G) B hB2 (fun _ ↦ 1)
        (fun d hd hdB ↦ by simp [hzeroB d hd hdB])
    rw [hcycB, hinv] at hcyc
    have ht : (3 : ℕ).totient = 2 ∧ (4 : ℕ).totient = 2 ∧ (6 : ℕ).totient = 2 ∧
        (5 : ℕ).totient = 4 ∧ (8 : ℕ).totient = 4 ∧ (10 : ℕ).totient = 4 ∧
        (12 : ℕ).totient = 4 ∧ (7 : ℕ).totient = 6 ∧ (9 : ℕ).totient = 6 ∧
        (14 : ℕ).totient = 6 ∧ (18 : ℕ).totient = 6 := by decide
    simp only [B, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, or_self, not_false_eq_true, Nat.reduceEqDiff,
      ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.2.2.2] at hsum4 hcyc
    rcases (by omega :
        (Group.cyclicSubgroupCount G 7 + Group.cyclicSubgroupCount G 9 +
          Group.cyclicSubgroupCount G 14 + Group.cyclicSubgroupCount G 18 = 1 ∧
          Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
          Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12 = 0) ∨
        (Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
          Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12 = 2 ∧
          Group.cyclicSubgroupCount G 7 + Group.cyclicSubgroupCount G 9 +
          Group.cyclicSubgroupCount G 14 + Group.cyclicSubgroupCount G 18 = 0)) with
      ⟨hc6, _⟩ | ⟨hc4, _⟩
    · exact Or.inl ((propertyP3_iff G).mpr ⟨hinv, hc6, by omega⟩)
    · exact Or.inr ((propertyP4_iff G).mpr ⟨hinv, hc4, by omega⟩)
  · rintro (hP3 | hP4)
    · exact False.elim (not_propertyP3 hP3)
    · obtain ⟨hinv, h4, h2⟩ := (propertyP4_iff G).mp hP4
      let A : Finset ℕ := {3, 4, 6, 5, 8, 10, 12}
      have hcyc := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
      have hcycA : ∑ d ∈ S, Group.cyclicSubgroupCount G d =
          ∑ d ∈ A, Group.cyclicSubgroupCount G d := by
        simpa using sum_divisors_gt_two_eq_sum_finset (G := G) A
          (fun x hx ↦ (mem_seven_divisors_iff.mpr hx).1) (fun _ ↦ 1) fun d hd hdA ↦ by
            have hd2 : 2 < d := (Finset.mem_filter.mp hd).2
            have hnot : ¬ (d.totient = 2 ∨ d.totient = 4) :=
              fun h ↦ hdA (mem_seven_divisors_iff.mp ⟨hd2, h⟩)
            push Not at hnot
            simp [cyclicSubgroupCount_eq_zero_of_propertyP4 hP4 hd2 hnot.1 hnot.2]
      rw [hcycA, hinv] at hcyc
      simp only [A, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, or_self, not_false_eq_true, Nat.reduceEqDiff] at hcyc
      exact ⟨by omega, hinv⟩

/-- A finite group $G$ satisfies $2 |C(G)| + 2 = |G|$ and $\mathcal{O}_2(G) = 1$ if and only if $G$
satisfies `PropertyP4`. -/
theorem half_sub_one_numInvolutions_one_iff_propertyP4 (G : Type*) [Group G] [Finite G] :
    (2 * Group.numCyclicSubgroups G + 2 = Nat.card G ∧ Group.numInvolutions G = 1) ↔
      PropertyP4 G := by
  rw [half_sub_one_numInvolutions_one_iff_propertyP3_or_propertyP4]
  exact ⟨fun h ↦ h.resolve_left not_propertyP3, Or.inr⟩

end PropertyP3AndP4

/-! ### 2. Shared Group-Order, Sylow, and Centralizer Helpers -/

section SharedGroupHelpers

private lemma commute_of_normal_isCyclic_coprime {G : Type*} [Group G] [Finite G]
    (N H : Subgroup G) [N.Normal] [IsCyclic N]
    (hcop : (Nat.card H).Coprime (Nat.card N).totient) :
    ∀ n ∈ N, ∀ h ∈ H, Commute n h := by
  let ψ : H →* MulAut N := (MulAut.conjNormal (H := N)).comp H.subtype
  have hψ_one : ∀ h : H, ψ h = 1 := fun h ↦ by
    have hdvd1 : orderOf (ψ h) ∣ Nat.card H :=
      (orderOf_map_dvd ψ h).trans (orderOf_dvd_natCard h)
    have hdvd2 : orderOf (ψ h) ∣ (Nat.card N).totient :=
      IsCyclic.card_mulAut N ▸ orderOf_dvd_natCard (ψ h)
    exact orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd1 hdvd2))
  intro n hn h hh
  have hconj : MulAut.conjNormal (h : G) ⟨n, hn⟩ = ⟨n, hn⟩ := by
    simpa [ψ] using DFunLike.congr_fun (hψ_one ⟨h, hh⟩) ⟨n, hn⟩
  exact (mul_inv_eq_iff_eq_mul.mp
    (by simpa [MulAut.conjNormal_apply] using congrArg Subtype.val hconj)).symm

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
  have hmap_iff : ∀ g₁ g₂ : G, φ g₁ = φ g₂ ↔ g₁⁻¹ * g₂ ∈ Subgroup.normalizer (K : Set G) := by
    intro g₁ g₂
    rw [Subtype.ext_iff, SetLike.ext_iff, Subgroup.mem_normalizer_iff]
    refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · have hx := h (g₂ * y * g₂⁻¹)
      simp only [φ, Subgroup.mem_map_equiv, MulAut.conj_symm_apply] at hx
      simpa [mul_assoc] using hx.symm
    · have hy := h (g₂⁻¹ * x * g₂)
      simp only [φ, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
      simpa [mul_assoc] using hy.symm
  let ψ : (G ⧸ Subgroup.normalizer (K : Set G)) →
      {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
    Quotient.lift φ fun g₁ g₂ hq ↦ (hmap_iff g₁ g₂).mpr (QuotientGroup.leftRel_apply.mp hq)
  have hψ_inj : Function.Injective ψ := by
    intro q₁ q₂ hq
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    exact QuotientGroup.eq.mpr ((hmap_iff g₁ g₂).mp hq)
  rw [Subgroup.index_eq_card, Group.cyclicSubgroupCount_def]
  exact Nat.card_le_card_of_injective ψ hψ_inj

private lemma mem_of_index_le_two_of_cube_eq_one {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} (hidx : M.index ≤ 2) {y : G} (hy3 : y ^ 3 = 1) : y ∈ M := by
  classical
  let f : Fin 3 → G ⧸ M := fun i ↦ QuotientGroup.mk (y ^ i.val)
  have hnot_inj : ¬ Function.Injective f := fun hinj ↦ by
    have hle := Nat.card_le_card_of_injective f hinj
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← Subgroup.index_eq_card] at hle; omega
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
  wlog hij_lt : i.val < j.val generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm (by omega)
  have hmem : y ^ (j.val - i.val) ∈ M := by
    have hq : (y ^ i.val)⁻¹ * y ^ j.val ∈ M := QuotientGroup.eq.mp hij_eq
    have hsub : (y ^ i.val)⁻¹ * y ^ j.val = y ^ (j.val - i.val) := by
      conv_lhs => rw [← Nat.add_sub_of_le hij_lt.le]
      rw [pow_add, inv_mul_cancel_left]
    rwa [hsub] at hq
  have hj_lt : j.val < 3 := j.isLt
  rcases (by omega : j.val - i.val = 1 ∨ j.val - i.val = 2) with h1 | h2
  · rwa [h1, pow_one] at hmem
  · rw [h2] at hmem
    have hy4 : (y ^ 2) ^ 2 = y := by
      calc (y ^ 2) ^ 2 = y ^ 3 * y := by group
        _ = y := by rw [hy3, one_mul]
    exact hy4 ▸ pow_mem hmem 2

private lemma not_prime_sq_dvd_of_cyclicSubgroupCount_eq_one {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hcnt_q : Group.cyclicSubgroupCount G q = 1)
    (hcnt_sq : Group.cyclicSubgroupCount G (q ^ 2) = 0) :
    ¬ q ^ 2 ∣ Nat.card G := by
  intro hdvd
  have : Fact q.Prime := ⟨hq⟩
  let Q : Sylow q G := default
  have hQcard : Nat.card Q = q ^ (Nat.card G).factorization q := Q.card_eq_multiplicity
  have h2le : 2 ≤ (Nat.card G).factorization q :=
    (hq.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd
  have : Nontrivial Q :=
    Finite.one_lt_card_iff_nontrivial.mp (hQcard ▸ one_lt_pow₀ hq.one_lt (by omega))
  obtain ⟨H₀, hH₀⟩ := exists_subgroup_natCard_eq_of_isPGroup Q.isPGroup hQcard (by omega : 1 ≤ _)
  rw [pow_one] at hH₀
  have huniqQ : ∃! H : Subgroup Q, Nat.card H = q := by
    refine ⟨H₀, hH₀, fun H hH ↦ ?_⟩
    have hm1 : Nat.card (H.map Q.toSubgroup.subtype) = q :=
      (Subgroup.card_map_of_injective Q.toSubgroup.subtype_injective).trans hH
    have hm0 : Nat.card (H₀.map Q.toSubgroup.subtype) = q :=
      (Subgroup.card_map_of_injective Q.toSubgroup.subtype_injective).trans hH₀
    have : IsCyclic (H.map Q.toSubgroup.subtype) := isCyclic_of_prime_card hm1
    have : IsCyclic (H₀.map Q.toSubgroup.subtype) := isCyclic_of_prime_card hm0
    exact Subgroup.map_injective Q.toSubgroup.subtype_injective
      (eq_of_isCyclic_of_cyclicSubgroupCount_eq_one (hm1.trans hm0.symm)
        (by rw [hm1]; exact hcnt_q))
  have : IsCyclic Q :=
    ((IsPGroup.existsUnique_subgroup_card_eq_prime_iff Q.isPGroup).mp huniqQ).resolve_right
      fun ⟨h2_eq, _⟩ ↦ hq2 h2_eq
  have hsqQ : q ^ 2 ∣ Nat.card Q := by
    rw [hQcard, ← Nat.sub_add_cancel h2le, pow_add]; exact dvd_mul_left _ _
  obtain ⟨K, _, _, hK⟩ := exists_cyclicSubgroup_le_of_dvd Q.toSubgroup rfl hsqQ
  have := cyclicSubgroupCount_dvd_of_le K hK dvd_rfl; omega

private lemma nat_eq_two_pow {N : ℕ} (hN : N ≠ 0) (hp : ∀ p : ℕ, p.Prime → p ∣ N → p = 2) :
    N = 2 ^ N.factorization 2 := by
  rcases eq_or_ne N 1 with rfl | hN1
  · simp
  · have hpf : N.primeFactors = {2} := by
      ext p; rw [Finset.mem_singleton]
      refine ⟨fun h ↦ hp p (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h),
        fun h ↦ ?_⟩
      subst h
      obtain ⟨q, hq_pr, hq_d⟩ := Nat.exists_prime_and_dvd hN1
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hp q hq_pr hq_d ▸ hq_d, hN⟩
    have hprod := Nat.prod_primeFactors_pow_factorization hN
    rwa [hpf, Finset.prod_singleton] at hprod

private lemma nat_eq_two_pow_mul_prime {N q : ℕ} (hN : N ≠ 0) (hq : q.Prime) (hq2 : 2 ≠ q)
    (hq_dvd : q ∣ N) (hnot_sq : ¬ q ^ 2 ∣ N)
    (hp : ∀ p : ℕ, p.Prime → p ∣ N → p = 2 ∨ p = q) :
    N = 2 ^ N.factorization 2 * q := by
  have hb1 : N.factorization q = 1 := by
    have hge1 : 1 ≤ N.factorization q :=
      (hq.pow_dvd_iff_le_factorization hN).mp (by simpa using hq_dvd)
    have hlt2 : ¬ 2 ≤ N.factorization q := fun hge ↦
      hnot_sq ((hq.pow_dvd_iff_le_factorization hN).mpr hge)
    omega
  by_cases h2 : 2 ∣ N
  · have hpf : N.primeFactors = {2, q} := by
      ext p; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h ↦ hp p (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h), ?_⟩
      rintro (rfl | rfl)
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hN⟩
      · exact Nat.mem_primeFactors.mpr ⟨hq, hq_dvd, hN⟩
    have hprod := Nat.prod_primeFactors_pow_factorization hN
    rw [hpf, Finset.prod_pair hq2, hb1, pow_one] at hprod
    exact hprod
  · have ha0 : N.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2
    have hpf : N.primeFactors = {q} := by
      ext p; rw [Finset.mem_singleton]
      refine ⟨fun h ↦ (hp p (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h))
          |>.resolve_left fun hp2 ↦ h2 (hp2 ▸ Nat.dvd_of_mem_primeFactors h),
        fun h ↦ h ▸ Nat.mem_primeFactors.mpr ⟨hq, hq_dvd, hN⟩⟩
    have hprod := Nat.prod_primeFactors_pow_factorization hN
    rw [hpf, Finset.prod_singleton, hb1, pow_one] at hprod
    rw [ha0, pow_zero, one_mul]; exact hprod

private lemma numInvolutions_eq_one_of_two_dvd_subgroup {G : Type*} [Group G] [Finite G]
    (hinvG : Group.numInvolutions G = 1) (H : Subgroup G) (h2 : 2 ∣ Nat.card H) :
    Group.numInvolutions H = 1 := by
  have hle : Group.numInvolutions H ≤ 1 := (numInvolutions_subgroup_le H).trans_eq hinvG
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' 2 h2
  have : Finite {x : H // Group.IsInvolution x} := Subtype.finite
  have : Nonempty {x : H // Group.IsInvolution x} :=
    ⟨⟨t, Group.isInvolution_iff_orderOf_eq_two.mpr ht⟩⟩
  have hpos : 0 < Group.numInvolutions H := by rw [Group.numInvolutions_def]; exact Nat.card_pos
  omega

private lemma two_pow_ne_six (m : ℕ) : 2 ^ m ≠ 6 := by
  by_cases hm : m ≤ 2
  · interval_cases m <;> decide
  · have h8 : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega

private lemma centralizer_three_sylow_two_counts {G : Type*} [Group G] [Finite G]
    {a : ℕ} (hcard : Nat.card G = 2 ^ a * 3)
    (C : Subgroup G) [IsCyclic C] (hC3 : Nat.card C = 3)
    (hcnt3 : Group.cyclicSubgroupCount G 3 = 1)
    (hc8 : Group.cyclicSubgroupCount G 8 = 0)
    (h16 : ∀ x : G, orderOf x ≠ 16) :
    ∃ m : ℕ, 2 ^ m = 1 + Group.numInvolutions (Subgroup.centralizer (C : Set G)) +
      2 * Group.cyclicSubgroupCount G 12 := by
  let Z : Subgroup G := Subgroup.centralizer (C : Set G)
  have hCZ : C ≤ Z := Subgroup.le_centralizer_iff.mpr fun x hx y hy ↦
    (congrArg Subtype.val (‹IsCyclic C›.isMulCommutative.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)).symm
  let C' : Subgroup Z := C.subgroupOf Z
  have hC'3 : Nat.card C' = 3 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCZ).toEquiv).trans hC3
  have : IsCyclic C' :=
    isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hCZ).symm.surjective
  have hC'_center : C' ≤ Subgroup.center Z := fun x hx ↦
    Subgroup.mem_center_iff.mpr fun y ↦
      Subtype.ext ((Subgroup.mem_centralizer_iff.mp y.2) x.1 hx).symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Sylow 2 Z := default
  let m : ℕ := (Nat.card Z).factorization 2
  have hScard : Nat.card S = 2 ^ m := S.card_eq_multiplicity
  have hdvdG : Nat.card Z ∣ 2 ^ a * 3 := hcard ▸ Z.card_subgroup_dvd_card
  have hZcard : Nat.card Z = 2 ^ m * 3 :=
    nat_eq_two_pow_mul_prime Nat.card_pos.ne' (by decide) (by decide)
      (hC3 ▸ Subgroup.card_dvd_of_le hCZ)
      (fun h9Z ↦ absurd (((by decide : Nat.Coprime 9 2).pow_right a).dvd_of_dvd_mul_left
        (dvd_trans h9Z hdvdG)) (by decide))
      (fun p hp_pr hp_d ↦ by
        rcases hp_pr.dvd_mul.mp (dvd_trans hp_d hdvdG) with h2a | h3
        · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp
            (hp_pr.dvd_of_dvd_pow h2a) |>.resolve_left hp_pr.ne_one)
        · exact Or.inr ((Nat.dvd_prime (by decide)).mp h3 |>.resolve_left hp_pr.ne_one))
  let mulHom : C' × S.toSubgroup →* Z :=
    { toFun := fun p ↦ p.1.1 * p.2.1
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        have hcomm : (p.2.1 : Z) * q.1.1 = q.1.1 * p.2.1 :=
          Subgroup.mem_center_iff.mp (hC'_center q.1.2) p.2.1
        symm
        calc (p.1.1 : Z) * p.2.1 * (q.1.1 * q.2.1)
            = p.1.1 * (p.2.1 * q.1.1) * q.2.1 := by group
          _ = p.1.1 * q.1.1 * (p.2.1 * q.2.1) := by rw [hcomm]; group }
  have hmul_inj : Function.Injective mulHom := by
    rw [injective_iff_map_eq_one]
    rintro ⟨u, v⟩ huv
    change (u : Z) * (v : Z) = 1 at huv
    have hu_eq : (u : Z) = (v : Z)⁻¹ := eq_inv_of_mul_eq_one_left huv
    have hdvd3 : orderOf (u : Z) ∣ 3 := Subgroup.orderOf_coe u ▸ hC'3 ▸ orderOf_dvd_natCard u
    have hdvd2 : orderOf (u : Z) ∣ 2 ^ m := by
      rw [hu_eq, orderOf_inv, Subgroup.orderOf_coe]; exact hScard ▸ orderOf_dvd_natCard v
    have hcop : Nat.Coprime 3 (2 ^ m) := (by decide : Nat.Coprime 3 2).pow_right m
    have hu1 : (u : Z) = 1 :=
      orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd3 hdvd2))
    exact Prod.ext (Subtype.ext hu1) (Subtype.ext (by simpa [hu1] using huv))
  have hmul_bij : Function.Bijective mulHom := by
    let _ := Fintype.ofFinite (C' × S.toSubgroup)
    let _ := Fintype.ofFinite Z
    refine ⟨hmul_inj, (Fintype.bijective_iff_injective_and_card mulHom).mpr ⟨hmul_inj, ?_⟩ |>.2⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, hC'3, hScard,
      hZcard, mul_comm]
  let eZS : C' × S.toSubgroup ≃* Z := MulEquiv.ofBijective mulHom hmul_bij
  have hinvC' : Group.numInvolutions C' = 0 := by rw [IsCyclic.numInvolutions_eq, hC'3]; decide
  have hinvZ : Group.numInvolutions Z = Group.numInvolutions S.toSubgroup := by
    rw [← eZS.numInvolutions_eq, Group.numInvolutions_prod, hinvC', zero_add, zero_mul, add_zero]
  have hc12_Z : Group.cyclicSubgroupCount G 12 = Group.cyclicSubgroupCount Z 12 := by
    have hleZ : ∀ L : Subgroup G, IsCyclic L → Nat.card L = 12 → L ≤ Z := by
      intro L hLcyc hL12
      obtain ⟨C_L, hCL_le, _, hCL3⟩ := exists_cyclicSubgroup_le_of_dvd L hL12 (by decide : 3 ∣ 12)
      have hCL : C ≤ L :=
        (eq_of_isCyclic_of_cyclicSubgroupCount_eq_one (hCL3.trans hC3.symm) (hCL3 ▸ hcnt3)) ▸ hCL_le
      exact Subgroup.le_centralizer_iff.mpr fun c hc x hx ↦
        (congrArg Subtype.val (hLcyc.isMulCommutative.is_comm.comm ⟨c, hCL hc⟩ ⟨x, hx⟩)).symm
    have : Finite (Subgroup G) :=
      Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
    have : Finite (Subgroup Z) :=
      Finite.of_injective (SetLike.coe : Subgroup Z → Set Z) SetLike.coe_injective
    rw [Group.cyclicSubgroupCount_def, Group.cyclicSubgroupCount_def]
    refine Nat.card_congr
      { toFun := fun ⟨L, hLc, hL12⟩ ↦
          ⟨L.subgroupOf Z,
            isCyclic_of_surjective (hH := hLc) _
              (Subgroup.subgroupOfEquivOfLe (hleZ L hLc hL12)).symm.surjective,
            (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hleZ L hLc hL12)).toEquiv).trans hL12⟩
        invFun := fun ⟨L', hL'c, hL'12⟩ ↦
          ⟨L'.map Z.subtype,
            isCyclic_of_surjective (hH := hL'c) _
              (Subgroup.equivMapOfInjective L' _ Z.subtype_injective).surjective,
            (Subgroup.card_map_of_injective Z.subtype_injective).trans hL'12⟩
        left_inv := fun ⟨L, hLc, hL12⟩ ↦ Subtype.ext <| by
          simpa using Subgroup.map_subgroupOf_eq_of_le (hleZ L hLc hL12)
        right_inv := fun ⟨L', _, _⟩ ↦ Subtype.ext <| by
          ext x; rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ Z.subtype_injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩ }
  have hc12_S : Group.cyclicSubgroupCount (C' × S.toSubgroup) 12 =
      Group.cyclicSubgroupCount S.toSubgroup 4 := by
    have hslice_iff : ∀ p : C' × S.toSubgroup,
        orderOf p = 12 ↔ orderOf p.1 = 3 ∧ orderOf p.2 = 4 := fun ⟨u, v⟩ ↦ by
      dsimp only
      have hu3 : orderOf u ∣ 3 := hC'3 ▸ orderOf_dvd_natCard u
      have hv2 : orderOf v ∣ 2 ^ m := hScard ▸ orderOf_dvd_natCard v
      have hcop : (orderOf u).Coprime (orderOf v) :=
        (((by decide : Nat.Coprime 3 2).pow_right m).coprime_dvd_left hu3).coprime_dvd_right hv2
      rw [Prod.orderOf_mk, hcop.lcm_eq_mul]
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hu3 with hu1 | hu_eq3
      · rw [hu1, one_mul]
        refine ⟨fun h12 ↦ ?_, fun ⟨h13, _⟩ ↦ by omega⟩
        rw [h12] at hv2
        exact absurd ((by decide : Nat.Prime 3).dvd_of_dvd_pow (dvd_trans (by decide : 3 ∣ 12) hv2))
          (by decide)
      · rw [hu_eq3]; omega
    let eSlice : Monoid.orderSlice 12 (C' × S.toSubgroup) ≃
        Monoid.orderSlice 3 C' × Monoid.orderSlice 4 S.toSubgroup :=
      { toFun := fun ⟨p, hp⟩ ↦
          ⟨⟨p.1, (hslice_iff p).mp hp |>.1⟩, ⟨p.2, (hslice_iff p).mp hp |>.2⟩⟩
        invFun := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ⟨(u, v), (hslice_iff (u, v)).mpr ⟨hu, hv⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    have hcard_slice := Nat.card_congr eSlice
    rw [Nat.card_prod, Group.natCard_orderSlice_eq_totient_mul_cyclicSubgroupCount,
      Group.natCard_orderSlice_eq_totient_mul_cyclicSubgroupCount,
      Group.natCard_orderSlice_eq_totient_mul_cyclicSubgroupCount,
      IsCyclic.cyclicSubgroupCount_eq (G := C') 3, hC'3] at hcard_slice
    have ht : (12 : ℕ).totient = 4 ∧ (3 : ℕ).totient = 2 ∧ (4 : ℕ).totient = 2 := by decide
    rw [ht.1, ht.2.1, ht.2.2] at hcard_slice
    simp only [dvd_rfl, ↓reduceIte, mul_one] at hcard_slice; omega
  have hc4_eq : Group.cyclicSubgroupCount S.toSubgroup 4 = Group.cyclicSubgroupCount G 12 := by
    rw [hc12_Z, ← eZS.cyclicSubgroupCount_eq 12, hc12_S]
  have hc8_S : Group.cyclicSubgroupCount S.toSubgroup 8 = 0 := by
    have hle := (cyclicSubgroupCount_subgroup_le S.toSubgroup 8).trans
      (cyclicSubgroupCount_subgroup_le Z 8)
    omega
  have h16_S : ∀ x : S.toSubgroup, orderOf x ≠ 16 := fun x hx ↦
    h16 ((x : Z) : G) ((Subgroup.orderOf_coe (x : Z)).trans ((Subgroup.orderOf_coe x).trans hx))
  have hpartS := natCard_two_pow_eq_one_add_numInvolutions_add_four_eight hScard h16_S
  rw [hScard, ← hinvZ, hc4_eq, hc8_S, mul_zero, add_zero] at hpartS
  exact ⟨m, hpartS⟩

end SharedGroupHelpers

/-! ### 3. `{2, 5}`-Group Classification under `PropertyP4` -/

section PropertyP4Classification

private lemma cyclicSubgroupCount_quaternionGroup_eight_le_one {m : ℕ} (hm : 0 < m) :
    Group.cyclicSubgroupCount (QuaternionGroup m) 8 ≤ 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  let R := TauCeti.quaternionRotations m
  have : IsCyclic R :=
    isCyclic_of_surjective _ (TauCeti.quaternionRotationsMulEquiv m).symm.surjective
  have hle_R : ∀ H : Subgroup (QuaternionGroup m), IsCyclic H → Nat.card H = 8 → H ≤ R := by
    intro H _ hH8
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    have hg_ord : orderOf (g : QuaternionGroup m) = 8 :=
      (Subgroup.orderOf_coe g).trans (hg.trans hH8)
    have hH_eq : Subgroup.zpowers (g : QuaternionGroup m) = H :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr g.2)
        (by rw [Nat.card_zpowers, hg_ord, hH8])
    rw [← hH_eq, Subgroup.zpowers_le]
    rcases hg_case : (g : QuaternionGroup m) with i | i
    · exact TauCeti.a_mem_quaternionRotations i
    · rw [hg_case, QuaternionGroup.orderOf_xa] at hg_ord; omega
  have : Finite (Subgroup (QuaternionGroup m)) :=
    Finite.of_injective (SetLike.coe : Subgroup (QuaternionGroup m) → Set (QuaternionGroup m))
      SetLike.coe_injective
  have : Finite {H : Subgroup (QuaternionGroup m) // IsCyclic H ∧ Nat.card H = 8} := Subtype.finite
  have : Subsingleton {H : Subgroup (QuaternionGroup m) // IsCyclic H ∧ Nat.card H = 8} := by
    refine ⟨fun ⟨H₁, h1c, h18⟩ ⟨H₂, h2c, h28⟩ ↦ Subtype.ext ?_⟩
    have hle1 := hle_R H₁ h1c h18
    have hle2 := hle_R H₂ h2c h28
    have hsub : H₁.subgroupOf R = H₂.subgroupOf R :=
      IsCyclic.subgroup_eq_iff_card_eq.mpr <| by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle1).toEquiv,
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle2).toEquiv, h18, h28]
    have hinf := Subgroup.subgroupOf_inj.mp hsub
    rwa [inf_of_le_left hle1, inf_of_le_left hle2] at hinf
  rw [Group.cyclicSubgroupCount_def]
  exact Finite.card_le_one_iff_subsingleton.mpr inferInstance

private lemma not_cyclicSubgroupCount_eight_and_twelve_of_propertyP4 {G : Type*} [Group G]
    [Finite G] (hP4 : PropertyP4 G) :
    ¬ (1 ≤ Group.cyclicSubgroupCount G 8 ∧ 1 ≤ Group.cyclicSubgroupCount G 12) := by
  rintro ⟨hc8, hc12⟩
  have h4 := ((propertyP4_iff G).mp hP4).2.1
  obtain ⟨K₁, _, hK₁8⟩ :=
    exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (by omega : 0 < Group.cyclicSubgroupCount G 8)
  obtain ⟨K₂, _, hK₂12⟩ :=
    exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (by omega : 0 < Group.cyclicSubgroupCount G 12)
  have : K₁.Normal := normal_of_cyclicSubgroupCount_eq_one K₁ (by rw [hK₁8]; omega)
  obtain ⟨H, _, _, hH3⟩ := exists_cyclicSubgroup_le_of_dvd K₂ hK₂12 (by decide : 3 ∣ 12)
  have hcomm := commute_of_normal_isCyclic_coprime K₁ H (by rw [hH3, hK₁8]; decide)
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K₁)
  obtain ⟨b, hb⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  have ha_ord : orderOf (a : G) = 8 := (Subgroup.orderOf_coe a).trans (ha.trans hK₁8)
  have hb_ord : orderOf (b : G) = 3 := (Subgroup.orderOf_coe b).trans (hb.trans hH3)
  have h24 : orderOf ((a : G) * (b : G)) = 24 := by
    rw [(hcomm a.1 a.2 b.1 b.2).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [ha_ord, hb_ord]; decide), ha_ord, hb_ord]
  have hmem := orderOf_mem_of_propertyP4 hP4 ((a : G) * (b : G))
  rw [h24] at hmem; exact absurd hmem (by decide)

private lemma prime_dvd_of_propertyP4 {G : Type*} [Group G] [Finite G] (hP4 : PropertyP4 G)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) :
    p = 2 ∨ p = 3 ∨ (p = 5 ∧ 0 < Group.cyclicSubgroupCount G 5) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p hdvd
  have hmem := orderOf_mem_of_propertyP4 hP4 g
  have hc_pos := cyclicSubgroupCount_pos_of_orderOf g
  rw [hg] at hmem hc_pos; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr ⟨rfl, hc_pos⟩) |
      exact absurd hp (by decide)

private lemma not_cyclicSubgroupCount_eight_eq_two_of_propertyP4 {G : Type*} [Group G] [Finite G]
    (hP4 : PropertyP4 G) : Group.cyclicSubgroupCount G 8 ≠ 2 := by
  intro hc8
  have hP4' := (propertyP4_iff G).mp hP4
  have hc5 : Group.cyclicSubgroupCount G 5 = 0 := by omega
  obtain ⟨K₁, _, hK₁8⟩ :=
    exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (by omega : 0 < Group.cyclicSubgroupCount G 8)
  let M := Subgroup.normalizer (K₁ : Set G)
  have hM_idx : M.index ≤ 2 := (normalizer_index_le_cyclicSubgroupCount K₁ hK₁8).trans hc8.le
  have hK₁M : K₁ ≤ M := Subgroup.le_normalizer
  have hn3 : ¬ 3 ∣ Nat.card G := fun h3 ↦ by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card' 3 h3
    have hyM : y ∈ M := mem_of_index_le_two_of_cube_eq_one hM_idx (hy_ord ▸ pow_orderOf_eq_one y)
    let K₁_M : Subgroup M := K₁.subgroupOf M
    have hK₁M_card : Nat.card K₁_M = 8 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK₁M).toEquiv).trans hK₁8
    have : IsCyclic K₁_M :=
      isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hK₁M).symm.surjective
    have : K₁_M.Normal := ⟨fun n hn g ↦ (Subgroup.mem_normalizer_iff.mp g.2 n.1).mp hn⟩
    let H_M : Subgroup M := Subgroup.zpowers ⟨y, hyM⟩
    have hyM_ord : orderOf (⟨y, hyM⟩ : M) = 3 := (Subgroup.orderOf_coe _).symm.trans hy_ord
    have hHM3 : Nat.card H_M = 3 := by rw [Nat.card_zpowers, hyM_ord]
    have hcomm_M := commute_of_normal_isCyclic_coprime K₁_M H_M (by rw [hHM3, hK₁M_card]; decide)
    obtain ⟨a_M, ha_M⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K₁_M)
    have ha_ord : orderOf (a_M : G) = 8 := by
      rw [show (a_M : G) = ((a_M : M) : G) from rfl, Subgroup.orderOf_coe, Subgroup.orderOf_coe,
        ha_M, hK₁M_card]
    have hcommG : Commute (a_M : G) y :=
      congrArg Subtype.val (hcomm_M a_M.1 a_M.2 ⟨y, hyM⟩ (Subgroup.mem_zpowers _))
    have h24 : orderOf ((a_M : G) * y) = 24 := by
      rw [hcommG.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha_ord, hy_ord]; decide),
        ha_ord, hy_ord]
    have hmem := orderOf_mem_of_propertyP4 hP4 ((a_M : G) * y)
    rw [h24] at hmem; exact absurd hmem (by decide)
  have hcard := nat_eq_two_pow Nat.card_pos.ne' fun p hp_pr hp_d ↦ by
    rcases prime_dvd_of_propertyP4 hP4 hp_pr hp_d with rfl | rfl | ⟨rfl, _⟩
    · rfl
    · exact False.elim (hn3 hp_d)
    · omega
  rcases isCyclic_or_quaternion_of_natCard_eq_two_pow_of_numInvolutions_eq_one hcard hP4'.1 with
    ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩
  · have : IsCyclic G := isCyclic_of_surjective e.symm e.symm.surjective
    rw [IsCyclic.cyclicSubgroupCount_eq] at hc8; split_ifs at hc8; omega
  · have hle1 := cyclicSubgroupCount_quaternionGroup_eight_le_one
      (m := 2 ^ ((Nat.card G).factorization 2 - 2)) (by positivity)
    rw [← e.cyclicSubgroupCount_eq 8] at hle1; omega

private lemma unique_cyclic_three_of_index_le_two_twelve {G : Type*} [Group G] [Finite G]
    (hc12_le : Group.cyclicSubgroupCount G 12 ≤ 2)
    (K₁ : Subgroup G) [IsCyclic K₁] (hK₁12 : Nat.card K₁ = 12) :
    ∃ C : Subgroup G, C ≤ K₁ ∧ IsCyclic C ∧ Nat.card C = 3 ∧ Group.cyclicSubgroupCount G 3 = 1 := by
  let M := Subgroup.normalizer (K₁ : Set G)
  have hM_idx : M.index ≤ 2 := (normalizer_index_le_cyclicSubgroupCount K₁ hK₁12).trans hc12_le
  have hK₁M : K₁ ≤ M := Subgroup.le_normalizer
  obtain ⟨C, hCK₁, hCcyc, hC3⟩ := exists_cyclicSubgroup_le_of_dvd K₁ hK₁12 (by decide : 3 ∣ 12)
  have huniq3 : ∀ H : Subgroup G, IsCyclic H → Nat.card H = 3 → H = C := by
    intro H hHcyc hH3
    by_contra hne
    have hinf_bot : H ⊓ K₁ = ⊥ := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp
          (hH3 ▸ Subgroup.card_dvd_of_le inf_le_left) with h1 | h3
      · exact Subgroup.card_eq_one.mp h1
      · exfalso
        have hHK₁ : H ≤ K₁ :=
          (Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hH3, h3])) ▸ inf_le_right
        have hsub : H.subgroupOf K₁ = C.subgroupOf K₁ :=
          IsCyclic.subgroup_eq_iff_card_eq.mpr <| by
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK₁).toEquiv,
              Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCK₁).toEquiv, hH3, hC3]
        have hinf := Subgroup.subgroupOf_inj.mp hsub
        rw [inf_of_le_left hHK₁, inf_of_le_left hCK₁] at hinf; exact hne hinf
    have hHM : H ≤ M := fun y hy ↦ mem_of_index_le_two_of_cube_eq_one hM_idx <| by
      have hdvd : orderOf (⟨y, hy⟩ : H) ∣ 3 := hH3 ▸ orderOf_dvd_natCard (⟨y, hy⟩ : H)
      rw [← Subgroup.orderOf_coe] at hdvd; exact orderOf_dvd_iff_pow_eq_one.mp hdvd
    let K₁_M : Subgroup M := K₁.subgroupOf M
    have hK₁M_card : Nat.card K₁_M = 12 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK₁M).toEquiv).trans hK₁12
    have : IsCyclic K₁_M :=
      isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hK₁M).symm.surjective
    have : K₁_M.Normal := ⟨fun n hn g ↦ (Subgroup.mem_normalizer_iff.mp g.2 n.1).mp hn⟩
    let H_M : Subgroup M := H.subgroupOf M
    have hHM_card : Nat.card H_M = 3 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHM).toEquiv).trans hH3
    have hcomm_M :=
      commute_of_normal_isCyclic_coprime K₁_M H_M (by rw [hHM_card, hK₁M_card]; decide)
    obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K₁)
    obtain ⟨y, hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    have hx_ord : orderOf (x : G) = 12 := (Subgroup.orderOf_coe x).trans (hx.trans hK₁12)
    have hy_ord : orderOf (y : G) = 3 := (Subgroup.orderOf_coe y).trans (hy.trans hH3)
    let u : G := (x : G) ^ 3
    let c₀ : G := (x : G) ^ 4
    have hu_ord : orderOf u = 4 := by rw [orderOf_pow, hx_ord]; decide
    have hc₀_ord : orderOf c₀ = 3 := by rw [orderOf_pow, hx_ord]; decide
    have hu4 : u ^ 4 = 1 := hu_ord ▸ pow_orderOf_eq_one u
    have hc₀3 : c₀ ^ 3 = 1 := hc₀_ord ▸ pow_orderOf_eq_one c₀
    have hy3 : (y : G) ^ 3 = 1 := hy_ord ▸ pow_orderOf_eq_one (y : G)
    have huy_comm : Commute u (y : G) :=
      congrArg Subtype.val (hcomm_M ⟨u, hK₁M (pow_mem x.2 3)⟩ (pow_mem x.2 3) ⟨y.1, hHM y.2⟩ y.2)
    have hc₀y_comm : Commute c₀ (y : G) :=
      congrArg Subtype.val (hcomm_M ⟨c₀, hK₁M (pow_mem x.2 4)⟩ (pow_mem x.2 4) ⟨y.1, hHM y.2⟩ y.2)
    have huc₀_comm : Commute u c₀ := ((Commute.refl (x : G)).pow_left 3).pow_right 4
    have hc₀_ne1 : c₀ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hc₀_ord; omega
    have hw_ord : ∀ k : Fin 3, orderOf (c₀ * (y : G) ^ k.val) = 3 := fun k ↦ by
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      refine orderOf_eq_prime
        (by rw [(hc₀y_comm.pow_right k.val).mul_pow, hc₀3, ← pow_mul, mul_comm, pow_mul, hy3,
              one_pow, one_mul])
        fun h1 ↦ hc₀_ne1 <| Subgroup.mem_bot.mp <| hinf_bot ▸
          ⟨by rw [eq_inv_of_mul_eq_one_left h1]; exact H.inv_mem (pow_mem y.2 k.val),
           pow_mem x.2 4⟩
    have hg_ord : ∀ k : Fin 3, orderOf (u * (c₀ * (y : G) ^ k.val)) = 12 := fun k ↦ by
      have hcomm := huc₀_comm.mul_right (huy_comm.pow_right k.val)
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hu_ord, hw_ord k]; decide),
        hu_ord, hw_ord k]
    have hg_pow4 : ∀ k : Fin 3, (u * (c₀ * (y : G) ^ k.val)) ^ 4 = c₀ * (y : G) ^ k.val :=
      fun k ↦ by
        have hw3 : (c₀ * (y : G) ^ k.val) ^ 3 = 1 := by
          rw [(hc₀y_comm.pow_right k.val).mul_pow, hc₀3, ← pow_mul, mul_comm, pow_mul, hy3,
            one_pow, one_mul]
        rw [(huc₀_comm.mul_right (huy_comm.pow_right k.val)).mul_pow, hu4, one_mul,
          pow_succ _ 3, hw3, one_mul]
    let f : Fin 3 → {L : Subgroup G // IsCyclic L ∧ Nat.card L = 12} := fun k ↦
      ⟨Subgroup.zpowers (u * (c₀ * (y : G) ^ k.val)), inferInstance,
        by rw [Nat.card_zpowers, hg_ord k]⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne_ij
      have hval : Subgroup.zpowers (u * (c₀ * (y : G) ^ i.val)) =
          Subgroup.zpowers (u * (c₀ * (y : G) ^ j.val)) := congrArg Subtype.val hij
      have hz_mem : u * (c₀ * (y : G) ^ i.val) ∈
          Subgroup.zpowers (u * (c₀ * (y : G) ^ j.val)) := hval ▸ Subgroup.mem_zpowers _
      have hmem : (u * (c₀ * (y : G) ^ i.val)) ^ 4 ∈
          Subgroup.zpowers ((u * (c₀ * (y : G) ^ j.val)) ^ 4) := by
        obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hz_mem
        refine Subgroup.mem_zpowers_iff.mpr ⟨r, ?_⟩
        rw [← hr, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      rw [hg_pow4 i, hg_pow4 j] at hmem
      obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hmem
      rw [← zpow_mod_orderOf _ r, hw_ord j] at hr
      obtain ⟨m, hm_eq⟩ :=
        Int.eq_ofNat_of_zero_le (Int.emod_nonneg r (by decide : ((3 : ℕ) : ℤ) ≠ 0))
      have hm_lt : m < 3 := by
        have := Int.emod_lt_of_pos r (by decide : (0 : ℤ) < ((3 : ℕ) : ℤ)); omega
      rw [hm_eq, zpow_natCast] at hr
      interval_cases m
      · rw [pow_zero] at hr
        have h1 := hw_ord i; rw [← hr, orderOf_one] at h1; omega
      · rw [pow_one] at hr
        have hy_eq : (y : G) ^ i.val = (y : G) ^ j.val := mul_left_cancel hr.symm
        have hmod := pow_eq_pow_iff_modEq.mp hy_eq; rw [hy_ord] at hmod
        change i.val % 3 = j.val % 3 at hmod
        exact hne_ij (Fin.ext (by have := i.isLt; have := j.isLt; omega))
      · rw [(hc₀y_comm.pow_right j.val).mul_pow] at hr
        have hc₀_eq : c₀ = (y : G) ^ i.val * (((y : G) ^ j.val) ^ 2)⁻¹ := by
          calc c₀ = c₀ ^ 2 * c₀⁻¹ := by rw [sq, mul_inv_cancel_right]
            _ = (c₀ ^ 2 * ((y : G) ^ j.val) ^ 2) * (((y : G) ^ j.val) ^ 2)⁻¹ * c₀⁻¹ := by group
            _ = (c₀ * (y : G) ^ i.val) * (((y : G) ^ j.val) ^ 2)⁻¹ * c₀⁻¹ := by rw [hr]
            _ = (y : G) ^ i.val * (((y : G) ^ j.val) ^ 2)⁻¹ := by
                have hc1 := (hc₀y_comm.pow_right i.val).eq
                have hc2 := (((hc₀y_comm.pow_right j.val).pow_right 2).inv_right).eq
                calc c₀ * (y : G) ^ i.val * (((y : G) ^ j.val) ^ 2)⁻¹ * c₀⁻¹
                    = (y : G) ^ i.val * (c₀ * (((y : G) ^ j.val) ^ 2)⁻¹) * c₀⁻¹ := by
                        rw [hc1]; group
                  _ = (y : G) ^ i.val * (((y : G) ^ j.val) ^ 2)⁻¹ := by rw [hc2]; group
        have hc₀_H : c₀ ∈ H :=
          hc₀_eq ▸ H.mul_mem (pow_mem y.2 _) (H.inv_mem (pow_mem (pow_mem y.2 _) 2))
        exact hc₀_ne1 (Subgroup.mem_bot.mp (hinf_bot ▸ ⟨hc₀_H, pow_mem x.2 4⟩))
    have : Finite (Subgroup G) :=
      Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
    have : Finite {L : Subgroup G // IsCyclic L ∧ Nat.card L = 12} := Subtype.finite
    have hle3 : 3 ≤ Group.cyclicSubgroupCount G 12 := by
      rw [Group.cyclicSubgroupCount_def]; simpa using Nat.card_le_card_of_injective f hf_inj
    omega
  have hcnt3 : Group.cyclicSubgroupCount G 3 = 1 := by
    have : Unique {H : Subgroup G // IsCyclic H ∧ Nat.card H = 3} :=
      { default := ⟨C, hCcyc, hC3⟩
        uniq := fun ⟨H, hHc, hH3⟩ ↦ Subtype.ext (huniq3 H hHc hH3) }
    rw [Group.cyclicSubgroupCount_def]; exact Nat.card_unique
  exact ⟨C, hCK₁, hCcyc, hC3, hcnt3⟩

private lemma not_cyclicSubgroupCount_twelve_eq_two_of_propertyP4 {G : Type*} [Group G] [Finite G]
    (hP4 : PropertyP4 G) : Group.cyclicSubgroupCount G 12 ≠ 2 := by
  intro hc12
  have hP4' := (propertyP4_iff G).mp hP4
  have hc5 : Group.cyclicSubgroupCount G 5 = 0 := by omega
  have hc8 : Group.cyclicSubgroupCount G 8 = 0 := by omega
  obtain ⟨K₁, hK₁cyc, hK₁12⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
    (by omega : 0 < Group.cyclicSubgroupCount G 12)
  obtain ⟨C, hCK₁, _, hC3, hcnt3⟩ :=
    unique_cyclic_three_of_index_le_two_twelve hc12.le K₁ hK₁12
  have hn9 : ¬ 3 ^ 2 ∣ Nat.card G :=
    not_prime_sq_dvd_of_cyclicSubgroupCount_eq_one (by decide) (by decide) hcnt3
      (cyclicSubgroupCount_eq_zero_of_propertyP4 hP4 (d := 9) (by decide) (by decide) (by decide))
  have h12_dvd : 12 ∣ Nat.card G := hK₁12 ▸ Subgroup.card_subgroup_dvd_card K₁
  have hcard := nat_eq_two_pow_mul_prime Nat.card_pos.ne' (by decide) (by decide)
    (dvd_trans (by decide : 3 ∣ 12) h12_dvd) hn9 fun p hp_pr hp_d ↦ by
      rcases prime_dvd_of_propertyP4 hP4 hp_pr hp_d with rfl | rfl | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
  have h16 : ∀ x : G, orderOf x ≠ 16 := fun x hx ↦ by
    have hmem := orderOf_mem_of_propertyP4 hP4 x; rw [hx] at hmem; exact absurd hmem (by decide)
  obtain ⟨m, hm_eq⟩ := centralizer_three_sylow_two_counts hcard C hC3 hcnt3 hc8 h16
  let Z : Subgroup G := Subgroup.centralizer (C : Set G)
  have hK₁Z : K₁ ≤ Z := Subgroup.le_centralizer_iff.mpr fun c hc x hx ↦
    (congrArg Subtype.val (hK₁cyc.isMulCommutative.is_comm.comm ⟨c, hCK₁ hc⟩ ⟨x, hx⟩)).symm
  have hinvZ : Group.numInvolutions Z = 1 :=
    numInvolutions_eq_one_of_two_dvd_subgroup hP4'.1 Z
      (dvd_trans (by decide : 2 ∣ 12) (hK₁12 ▸ Subgroup.card_dvd_of_le hK₁Z))
  rw [hinvZ, hc12] at hm_eq
  exact two_pow_ne_six m hm_eq

/-- In any finite group $G$ satisfying `PropertyP4`, the exact cyclic-subgroup counts of orders in
$\{5, 8, 10, 12\}$ are $n_5(G) = 1$, $n_{10}(G) = 1$, $n_8(G) = 0$, and $n_{12}(G) = 0$. -/
theorem cyclicSubgroupCount_five_and_ten_of_propertyP4 {G : Type*} [Group G] [Finite G]
    (hP4 : PropertyP4 G) :
    Group.cyclicSubgroupCount G 5 = 1 ∧
      Group.cyclicSubgroupCount G 10 = 1 ∧
      Group.cyclicSubgroupCount G 8 = 0 ∧
      Group.cyclicSubgroupCount G 12 = 0 := by
  have hP4' := (propertyP4_iff G).mp hP4
  have h4 := hP4'.2.1
  have h10_imp_5 : 1 ≤ Group.cyclicSubgroupCount G 10 → 1 ≤ Group.cyclicSubgroupCount G 5 := by
    intro h10
    obtain ⟨H, _, hH10⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
      (by omega : 0 < Group.cyclicSubgroupCount G 10)
    exact cyclicSubgroupCount_dvd_of_le H hH10 (by decide : 5 ∣ 10)
  have h5_imp_10 : 1 ≤ Group.cyclicSubgroupCount G 5 → 1 ≤ Group.cyclicSubgroupCount G 5 ∧
      1 ≤ Group.cyclicSubgroupCount G 10 := by
    intro h5
    obtain ⟨H, _, hH5⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
      (by omega : 0 < Group.cyclicSubgroupCount G 5)
    obtain ⟨t, ht_ord, ht_comm⟩ := exists_involution_commute_all hP4'.1
    obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    have ha_ord : orderOf (a : G) = 5 := (Subgroup.orderOf_coe a).trans (ha.trans hH5)
    have hat_ord : orderOf ((a : G) * t) = 10 := by
      rw [(ht_comm (a : G)).orderOf_mul_eq_mul_orderOf_of_coprime
        (by rw [ha_ord, ht_ord]; decide), ha_ord, ht_ord]
    have h10_pos := cyclicSubgroupCount_pos_of_orderOf ((a : G) * t)
    rw [hat_ord] at h10_pos; exact ⟨h5, h10_pos⟩
  by_cases h5 : 1 ≤ Group.cyclicSubgroupCount G 5
  · obtain ⟨_, h10⟩ := h5_imp_10 h5; omega
  · exfalso
    have hc10_0 : Group.cyclicSubgroupCount G 10 = 0 := by
      by_contra hne; exact h5 (h10_imp_5 (by omega))
    rcases (by omega :
        Group.cyclicSubgroupCount G 8 = 2 ∨
        Group.cyclicSubgroupCount G 12 = 2 ∨
        (Group.cyclicSubgroupCount G 8 = 1 ∧ Group.cyclicSubgroupCount G 12 = 1)) with
      hc8_2 | hc12_2 | ⟨hc8_1, hc12_1⟩
    · exact not_cyclicSubgroupCount_eight_eq_two_of_propertyP4 hP4 hc8_2
    · exact not_cyclicSubgroupCount_twelve_eq_two_of_propertyP4 hP4 hc12_2
    · exact not_cyclicSubgroupCount_eight_and_twelve_of_propertyP4 hP4 ⟨by omega, by omega⟩

private lemma nonempty_mulEquiv_zmod_iff_natCard_eq {H : Type*} [Group H] [IsCyclic H]
    {m : ℕ} :
    Nonempty (H ≃* Multiplicative (ZMod m)) ↔ Nat.card H = m :=
  ⟨fun ⟨e⟩ ↦ (Nat.card_congr e.toEquiv).trans
    ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod m)),
   fun hm ↦ ⟨(zmodCyclicMulEquiv ‹IsCyclic H›).symm.trans
    (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hm).toAddEquiv)⟩⟩

/-- For any finite group $G$ satisfying `PropertyP4` and any two distinct cyclic subgroups
$K_1, K_2 \le G$ with $\varphi(|K_1|) = \varphi(|K_2|) = 4$:
1. it is impossible that $K_1 \simeq^* C_{10}$ and $K_2 \not\simeq^* C_5$;
2. it is impossible that $K_1 \simeq^* C_5$ and $K_2 \not\simeq^* C_{10}$;
3. it is impossible that both $K_1$ and $K_2$ are isomorphic to $C_8$ or $C_{12}$. -/
theorem lemma8 {G : Type*} [Group G] [Finite G] (hP4 : PropertyP4 G)
    (K₁ K₂ : Subgroup G) [IsCyclic K₁] [IsCyclic K₂] (hne : K₁ ≠ K₂)
    (hφ₁ : (Nat.card K₁).totient = 4) (hφ₂ : (Nat.card K₂).totient = 4) :
    ¬ (Nonempty (K₁ ≃* Multiplicative (ZMod 10)) ∧
        ¬ Nonempty (K₂ ≃* Multiplicative (ZMod 5))) ∧
    ¬ (Nonempty (K₁ ≃* Multiplicative (ZMod 5)) ∧
        ¬ Nonempty (K₂ ≃* Multiplicative (ZMod 10))) ∧
    ¬ ((Nonempty (K₁ ≃* Multiplicative (ZMod 8)) ∨
          Nonempty (K₁ ≃* Multiplicative (ZMod 12))) ∧
       (Nonempty (K₂ ≃* Multiplicative (ZMod 8)) ∨
          Nonempty (K₂ ≃* Multiplicative (ZMod 12)))) := by
  obtain ⟨hc5, hc10, hc8, hc12⟩ := cyclicSubgroupCount_five_and_ten_of_propertyP4 hP4
  have hcard_5_or_10 : ∀ K : Subgroup G, [IsCyclic K] → (Nat.card K).totient = 4 →
      Nat.card K = 5 ∨ Nat.card K = 10 := by
    intro K _ hφ
    rcases totient_eq_four_iff.mp hφ with h5 | h8 | h10 | h12
    · exact Or.inl h5
    · exfalso; have := cyclicSubgroupCount_dvd_of_le K h8 dvd_rfl; omega
    · exact Or.inr h10
    · exfalso; have := cyclicSubgroupCount_dvd_of_le K h12 dvd_rfl; omega
  have hK₁_510 := hcard_5_or_10 K₁ hφ₁
  have hK₂_510 := hcard_5_or_10 K₂ hφ₂
  have hcard_ne : Nat.card K₁ ≠ Nat.card K₂ := fun heq ↦ hne <| by
    rcases hK₁_510 with h5 | h10
    · exact eq_of_isCyclic_of_cyclicSubgroupCount_eq_one heq (by rw [h5]; exact hc5)
    · exact eq_of_isCyclic_of_cyclicSubgroupCount_eq_one heq (by rw [h10]; exact hc10)
  rw [nonempty_mulEquiv_zmod_iff_natCard_eq (H := K₁) (m := 10),
    nonempty_mulEquiv_zmod_iff_natCard_eq (H := K₂) (m := 5),
    nonempty_mulEquiv_zmod_iff_natCard_eq (H := K₁) (m := 5),
    nonempty_mulEquiv_zmod_iff_natCard_eq (H := K₂) (m := 10),
    nonempty_mulEquiv_zmod_iff_natCard_eq (H := K₁) (m := 8),
    nonempty_mulEquiv_zmod_iff_natCard_eq (H := K₁) (m := 12),
    nonempty_mulEquiv_zmod_iff_natCard_eq (H := K₂) (m := 8),
    nonempty_mulEquiv_zmod_iff_natCard_eq (H := K₂) (m := 12)]
  refine ⟨?_, ?_, ?_⟩ <;> omega

private lemma conj_eq_self_or_inv_of_orderOf_five {G : Type*} [Group G] {c g : G}
    (hc5 : orderOf c = 5) (hnorm : g * c * g⁻¹ ∈ Subgroup.zpowers c)
    (hg2_comm : Commute (g ^ 2) c) :
    Commute g c ∨ g * c * g⁻¹ = c⁻¹ := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hnorm
  rw [← zpow_mod_orderOf c k, hc5] at hk
  obtain ⟨u, hu_eq⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k (by decide : ((5 : ℕ) : ℤ) ≠ 0))
  have hu_lt : u < 5 := by
    have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < ((5 : ℕ) : ℤ)); omega
  have hconj : g * c * g⁻¹ = c ^ u := by rw [← hk, hu_eq, zpow_natCast]
  have hcu2 : c ^ (u * u) = c := by
    calc c ^ (u * u) = (c ^ u) ^ u := pow_mul c u u
      _ = (g * c * g⁻¹) ^ u := by rw [hconj]
      _ = g * c ^ u * g⁻¹ := by
          simpa only [MulAut.conj_apply] using (map_pow (MulAut.conj g) c u).symm
      _ = (g ^ 2) * c * (g ^ 2)⁻¹ := by rw [← hconj, sq, mul_inv_rev]; group
      _ = c := by rw [hg2_comm.eq, mul_inv_cancel_right]
  have hu0 : u ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul, pow_zero] at hcu2
    have := orderOf_eq_one_iff.mpr hcu2.symm; omega
  have hu_ge1 : 1 ≤ u * u := Nat.mul_pos (Nat.pos_of_ne_zero hu0) (Nat.pos_of_ne_zero hu0)
  have hdvd5 : 5 ∣ u * u - 1 := by
    rw [← hc5, orderOf_dvd_iff_pow_eq_one]
    exact mul_right_cancel (b := c) (by rw [← pow_succ, Nat.sub_add_cancel hu_ge1, hcu2, one_mul])
  interval_cases u
  · contradiction
  · exact Or.inl (mul_inv_eq_iff_eq_mul.mp (by simpa using hconj))
  · exact absurd hdvd5 (by decide)
  · exact absurd hdvd5 (by decide)
  · right
    have hc_inv : c⁻¹ = c ^ 4 := inv_eq_of_mul_eq_one_right
      (by rw [← pow_succ', show 4 + 1 = 5 by decide, ← hc5, pow_orderOf_eq_one])
    rw [hconj, hc_inv]

private lemma not_three_dvd_of_unique_cyclic {G : Type*} [Group G] [Finite G] {d : ℕ}
    (hc_d : Group.cyclicSubgroupCount G d = 1) (hcop : Nat.Coprime 3 d.totient)
    (hcop_mul : d.Coprime 3) (hc_3d : Group.cyclicSubgroupCount G (d * 3) = 0) :
    ¬ 3 ∣ Nat.card G := fun h3 ↦ by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 h3
  obtain ⟨C, _, hCd⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
    (by omega : 0 < Group.cyclicSubgroupCount G d)
  have : C.Normal := normal_of_cyclicSubgroupCount_eq_one C (hCd ▸ hc_d)
  let H : Subgroup G := Subgroup.zpowers y
  have hH3 : Nat.card H = 3 := by rw [Nat.card_zpowers, hy_ord]
  have hcomm := commute_of_normal_isCyclic_coprime C H (by rw [hH3, hCd]; exact hcop)
  obtain ⟨c, hc⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  have hc_ord : orderOf (c : G) = d := (Subgroup.orderOf_coe c).trans (hc.trans hCd)
  have h3d : orderOf ((c : G) * y) = d * 3 := by
    rw [(hcomm c.1 c.2 y (Subgroup.mem_zpowers y)).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [hc_ord, hy_ord]; exact hcop_mul), hc_ord, hy_ord]
  have hpos := cyclicSubgroupCount_pos_of_orderOf ((c : G) * y)
  rw [h3d, hc_3d] at hpos; omega

/-- Every finite group $G$ satisfying `PropertyP4` is a $\{2, 5\}$-group and is isomorphic to
either $C_{10}$ (`Multiplicative (ZMod 10)`) or `SmallGroup20_1`
($\mathbb{Z}_5 \rtimes \mathbb{Z}_4$). -/
theorem lemma9 {G : Type*} [Group G] [Finite G] (hP4 : PropertyP4 G) :
    (∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 5) ∧
      (Nonempty (G ≃* Multiplicative (ZMod 10)) ∨ Nonempty (G ≃* SmallGroup20_1)) := by
  have hP4' := (propertyP4_iff G).mp hP4
  obtain ⟨hc5, hc10, hc8, _⟩ := cyclicSubgroupCount_five_and_ten_of_propertyP4 hP4
  obtain ⟨C, _, hC5⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
    (by omega : 0 < Group.cyclicSubgroupCount G 5)
  have hCnorm : C.Normal := normal_of_cyclicSubgroupCount_eq_one C (hC5 ▸ hc5)
  have hn3 : ¬ 3 ∣ Nat.card G :=
    not_three_dvd_of_unique_cyclic hc5 (by decide) (by decide)
      (cyclicSubgroupCount_eq_zero_of_propertyP4 hP4 (d := 15) (by decide) (by decide) (by decide))
  have hp_25 : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 5 := fun p hp_pr hp_d ↦ by
    rcases prime_dvd_of_propertyP4 hP4 hp_pr hp_d with rfl | rfl | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact False.elim (hn3 hp_d)
    · exact Or.inr rfl
  refine ⟨hp_25, ?_⟩
  have hn25 : ¬ 5 ^ 2 ∣ Nat.card G :=
    not_prime_sq_dvd_of_cyclicSubgroupCount_eq_one (by decide) (by decide) hc5
      (cyclicSubgroupCount_eq_zero_of_propertyP4 hP4 (d := 25) (by decide) (by decide) (by decide))
  obtain ⟨N₁₀, _, hN10⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
    (by omega : 0 < Group.cyclicSubgroupCount G 10)
  have h10_dvd : 10 ∣ Nat.card G := hN10 ▸ Subgroup.card_subgroup_dvd_card N₁₀
  have h2_dvd : 2 ∣ Nat.card G := dvd_trans (by decide : 2 ∣ 10) h10_dvd
  let a : ℕ := (Nat.card G).factorization 2
  have ha1 : 1 ≤ a :=
    (Nat.prime_two.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (by simpa using h2_dvd)
  have hcard : Nat.card G = 2 ^ a * 5 :=
    nat_eq_two_pow_mul_prime Nat.card_pos.ne' (by decide) (by decide)
      (dvd_trans (by decide : 5 ∣ 10) h10_dvd) hn25 hp_25
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  have hPcard : Nat.card P = 2 ^ a := P.card_eq_multiplicity
  have hinvP : Group.numInvolutions P = 1 :=
    numInvolutions_eq_one_of_two_dvd_subgroup hP4'.1 P.toSubgroup
      (by rw [hPcard, ← Nat.sub_add_cancel ha1, pow_add]; simp)
  obtain ⟨c_sub, hc_gen⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  let c₀ : G := c_sub.1
  have hc₀_ord : orderOf c₀ = 5 := (Subgroup.orderOf_coe c_sub).trans (hc_gen.trans hC5)
  have hC_eq : C = Subgroup.zpowers c₀ :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr c_sub.2)
      (by rw [Nat.card_zpowers, hc₀_ord, hC5])).symm
  rcases isCyclic_or_quaternion_of_natCard_eq_two_pow_of_numInvolutions_eq_one hPcard hinvP with
    ⟨_, ⟨eP⟩⟩ | ⟨ha3, ⟨eP⟩⟩
  · have ha_lt3 : a < 3 := by
      by_contra hge
      have h8_dvd : 8 ∣ 2 ^ a := (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_dvd_pow 2 (by omega)
      have : IsCyclic P.toSubgroup := isCyclic_of_surjective eP.symm eP.symm.surjective
      have := cyclicSubgroupCount_dvd_of_le P.toSubgroup hPcard h8_dvd; omega
    rcases (by omega : a = 1 ∨ a = 2) with ha_eq1 | ha_eq2
    · left
      have hcard10 : Nat.card G = 10 := by rw [hcard, ha_eq1]; rfl
      have htop : N₁₀ = ⊤ := Subgroup.eq_top_of_card_eq N₁₀ (hN10.trans hcard10.symm)
      have hGcyc : IsCyclic G :=
        isCyclic_of_surjective N₁₀.subtype fun g ↦ ⟨⟨g, htop ▸ Subgroup.mem_top g⟩, rfl⟩
      exact (nonempty_mulEquiv_zmod_iff_natCard_eq (H := G) (m := 10)).mpr hcard10
    · right
      have hcard20 : Nat.card G = 20 := by rw [hcard, ha_eq2]; rfl
      have : IsCyclic P.toSubgroup := isCyclic_of_surjective eP.symm eP.symm.surjective
      obtain ⟨x_sub, hx_gen⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P.toSubgroup)
      let x : G := x_sub.1
      have hx_ord : orderOf x = 4 :=
        (Subgroup.orderOf_coe x_sub).trans (hx_gen.trans (by rw [hPcard, ha_eq2]; rfl))
      have hx2_ord : orderOf (x ^ 2) = 2 := by rw [orderOf_pow, hx_ord]; decide
      have hx2_inv : Group.IsInvolution (x ^ 2) :=
        Group.isInvolution_iff_orderOf_eq_two.mpr hx2_ord
      have hx2_comm_c₀ : Commute (x ^ 2) c₀ :=
        (commute_of_isInvolution_of_numInvolutions_eq_one hP4'.1 hx2_inv c₀).symm
      rcases conj_eq_self_or_inv_of_orderOf_five hc₀_ord
          (hC_eq ▸ hCnorm.conj_mem c₀ c_sub.2 x) hx2_comm_c₀ with hxc₀_comm | hxc₀_inv
      · exfalso
        have h20 : orderOf (x * c₀) = 20 := by
          rw [hxc₀_comm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx_ord, hc₀_ord]; decide),
            hx_ord, hc₀_ord]
        have hmem := orderOf_mem_of_propertyP4 hP4 (x * c₀)
        rw [h20] at hmem; exact absurd hmem (by decide)
      · let c : G := c₀ * x ^ 2
        have hc_ord : orderOf c = 2 * 5 := by
          rw [hx2_comm_c₀.symm.orderOf_mul_eq_mul_orderOf_of_coprime
            (by rw [hc₀_ord, hx2_ord]; decide), hc₀_ord, hx2_ord]
        have hc₀5 : c₀ ^ 5 = 1 := hc₀_ord ▸ pow_orderOf_eq_one c₀
        have hx_sq : x ^ 2 = c ^ 5 := by
          rw [hx2_comm_c₀.symm.mul_pow, hc₀5, one_mul,
            show (x ^ 2) ^ 5 = ((x ^ 2) ^ 2) ^ 2 * x ^ 2 by group, hx2_inv.sq_eq_one, one_pow,
            one_mul]
        have hconj : x * c * x⁻¹ = c⁻¹ := by
          calc x * (c₀ * x ^ 2) * x⁻¹ = (x * c₀ * x⁻¹) * (x * x ^ 2 * x⁻¹) := by group
            _ = c₀⁻¹ * x ^ 2 := by
                rw [hxc₀_inv, ((Commute.refl x).pow_right 2).eq, mul_inv_cancel_right]
            _ = (c₀ * x ^ 2)⁻¹ := by
                rw [(hx2_comm_c₀.inv_right).symm.eq, mul_inv_rev,
                  inv_eq_of_mul_eq_one_right hx2_inv.mul_self]
        have hx_notMem : x ∉ Subgroup.zpowers c := fun hx_mem ↦ by
          have hdvd : 4 ∣ 10 := by
            rw [← hx_ord, ← Nat.card_zpowers, show 10 = Nat.card (Subgroup.zpowers c) by
              rw [Nat.card_zpowers, hc_ord]]
            exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hx_mem)
          exact absurd hdvd (by decide)
        have hgen : Subgroup.closure ({c, x} : Set G) = ⊤ := by
          let L : Subgroup G := Subgroup.closure ({c, x} : Set G)
          have hCL : Subgroup.zpowers c ≤ L :=
            Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
          have h10_lt : 10 < Nat.card L := by
            rw [show 10 = Nat.card (Subgroup.zpowers c) by rw [Nat.card_zpowers, hc_ord]]
            exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hCL))
              fun heq ↦ hx_notMem ((Subgroup.eq_of_le_of_card_ge hCL heq.ge) ▸
                Subgroup.subset_closure (by simp))
          have hdvd20 : Nat.card L ∣ 20 := hcard20 ▸ Subgroup.card_subgroup_dvd_card L
          have hle20 : Nat.card L ≤ 20 := Nat.le_of_dvd (by decide) hdvd20
          have hL20 : Nat.card L = 20 := by
            interval_cases hL : Nat.card L <;> first | exact absurd hdvd20 (by decide) | rfl
          exact Subgroup.eq_top_of_card_eq L (hL20.trans hcard20.symm)
        exact ⟨(QuaternionGroup.liftMulEquiv hc_ord hx_sq hconj hx_notMem hgen).symm.trans
          quaternionGroupFiveMulEquiv⟩
  · exfalso
    have ha_eq3 : a = 3 := by
      by_contra hne; have hge : 4 ≤ a := by omega
      let yP : P := eP.symm (QuaternionGroup.a 1)
      have hy_ord : orderOf (yP : G) = 2 ^ (a - 1) :=
        (Subgroup.orderOf_coe yP).trans <|
          (orderOf_injective eP.symm.toMonoidHom eP.symm.injective (QuaternionGroup.a 1)).trans
            (by rw [QuaternionGroup.orderOf_a_one, ← pow_succ', show a - 2 + 1 = a - 1 by omega])
      have h8_dvd : 8 ∣ 2 ^ (a - 1) := (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_dvd_pow 2 (by omega)
      have := cyclicSubgroupCount_dvd_of_le (Subgroup.zpowers (yP : G))
        (by rw [Nat.card_zpowers, hy_ord]) h8_dvd
      omega
    let eP2 : P.toSubgroup ≃* QuaternionGroup 2 :=
      eP.trans (by rw [ha_eq3]; exact MulEquiv.refl (QuaternionGroup 2))
    let f : QuaternionGroup 2 →* G := P.toSubgroup.subtype.comp eP2.symm.toMonoidHom
    have hf_inj : Function.Injective f := P.toSubgroup.subtype_injective.comp eP2.symm.injective
    have hz_ord : orderOf (f (QuaternionGroup.a 2)) = 2 :=
      (orderOf_injective f hf_inj _).trans
        ((QuaternionGroup.orderOf_eq_two_iff (n := 2) (by decide)).mpr rfl)
    have hz_comm : Commute (f (QuaternionGroup.a 2)) c₀ :=
      (commute_of_isInvolution_of_numInvolutions_eq_one hP4'.1
        (Group.isInvolution_iff_orderOf_eq_two.mpr hz_ord) c₀).symm
    have hno_comm4 : ∀ q : QuaternionGroup 2, orderOf q = 4 → ¬ Commute (f q) c₀ := by
      intro q hq4 hcomm
      have hfq4 : orderOf (f q) = 4 := (orderOf_injective f hf_inj q).trans hq4
      have h20 : orderOf (f q * c₀) = 20 := by
        rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hfq4, hc₀_ord]; decide),
          hfq4, hc₀_ord]
      have hmem := orderOf_mem_of_propertyP4 hP4 (f q * c₀)
      rw [h20] at hmem; exact absurd hmem (by decide)
    have hq_inv : ∀ q : QuaternionGroup 2, orderOf q = 4 → q ^ 2 = QuaternionGroup.a 2 →
        f q * c₀ * (f q)⁻¹ = c₀⁻¹ := fun q hq4 hq2 ↦
      (conj_eq_self_or_inv_of_orderOf_five hc₀_ord (hC_eq ▸ hCnorm.conj_mem c₀ c_sub.2 _)
        (by rw [← map_pow, hq2]; exact hz_comm)).resolve_left (hno_comm4 q hq4)
    have hq1_inv := hq_inv (QuaternionGroup.xa 0) (QuaternionGroup.orderOf_xa 0) rfl
    have hq2_inv := hq_inv (QuaternionGroup.a 1) (by simp [QuaternionGroup.orderOf_a_one]) rfl
    have hq3_prod : f (QuaternionGroup.xa 1) =
        f (QuaternionGroup.xa 0) * f (QuaternionGroup.a 1) := by rw [← map_mul]; rfl
    refine hno_comm4 (QuaternionGroup.xa 1) (QuaternionGroup.orderOf_xa 1)
      (mul_inv_eq_iff_eq_mul.mp ?_)
    calc f (QuaternionGroup.xa 1) * c₀ * (f (QuaternionGroup.xa 1))⁻¹
        = f (QuaternionGroup.xa 0) * (f (QuaternionGroup.a 1) * c₀ *
            (f (QuaternionGroup.a 1))⁻¹) * (f (QuaternionGroup.xa 0))⁻¹ := by
            rw [hq3_prod]; group
      _ = (f (QuaternionGroup.xa 0) * c₀ * (f (QuaternionGroup.xa 0))⁻¹)⁻¹ := by
            rw [hq2_inv]; group
      _ = c₀ := by rw [hq1_inv, inv_inv]

end PropertyP4Classification

end Papers.arxiv_2506_21163

end
