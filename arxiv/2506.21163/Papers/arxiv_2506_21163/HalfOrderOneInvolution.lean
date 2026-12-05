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
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2506_21163.ConcreteGroups
public import Papers.arxiv_2506_21163.KeyStep
public import Papers.arxiv_2506_21163.TwoGroupUniqueInv

import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of Finite Groups with $|C(G)| = |G| / 2$ and $\mathcal{O}_2(G) = 1$

This module formalizes Section 3.1 (`\label{o2(G)=1, |G|/2}`, Property `(P)`) and Theorem 1.2(1)
(`\label{mainresult_2}` item (1)) of Chhajer, Hatui, and
Sharma (*Finite groups with nearly half as many cyclic subgroups as elements*,
`arXiv:2506.21163v2`):

1. **Property $(P)$ and order restrictions**:
   - `PropertyP`: $\mathcal{O}_2(G) = 1$, $n_5(G) + n_8(G) + n_{10}(G) + n_{12}(G) = 1$, and
     $2(n_3(G) + n_4(G) + n_6(G) + 3) = |G|$.
   - `propertyP_iff`: equivalence between `PropertyP G` and the combined condition
     $2 |C(G)| = |G| \wedge \mathcal{O}_2(G) = 1$.
   - `cyclicSubgroupCount_eq_zero_of_propertyP` and `orderOf_mem_of_propertyP`: every element of
     a group satisfying $(P)$ has order in $\{1, 2, 3, 4, 6, 5, 8, 10, 12\}$.
2. **Elimination of order-$5$, order-$10$, and mixed $\{8, 3\}$ / $\{8, 6\}$ configurations**:
   - `lemma1`: under Property $(P)$, $G$ has no cyclic subgroup of order $10$ or $5$, and cannot
     simultaneously contain a cyclic subgroup of order $8$ and one of order $3$ or $6$.
3. **Order and isomorphism classification for $|N| \in \{8, 12\}$**:
   - `lemma2_part_one`: if $|N| = 8$, then $|G| \in \{2^3, 2^4\}$ and $G \simeq^* C_8$ or
     $G \simeq^* Q_{16}$.
   - `lemma2_part_two`: if $|N| = 12$, then $|G| \in \{2^2 \cdot 3, 2^3 \cdot 3\}$ and
     $G \simeq^* C_{12}$ or $G \simeq^* \mathbb{Z}_3 \rtimes Q_8$.
   - `lemma2`: combined statement.
4. **Main classification theorem**:
   - `theorem_mainresult_2_part_one` and `theorem_mainresult_2_part_one_rat`: a finite group $G$
     satisfies $|C(G)| = |G| / 2$ and $\mathcal{O}_2(G) = 1$ if and only if $G$ is isomorphic to
     $C_8$, $C_{12}$, $Q_{16}$, or $\mathbb{Z}_3 \rtimes Q_8$.

## Main declarations

* `Papers.arxiv_2506_21163.PropertyP`, `Papers.arxiv_2506_21163.propertyP_def`,
  `Papers.arxiv_2506_21163.propertyP_iff`,
  `Papers.arxiv_2506_21163.cyclicSubgroupCount_eq_zero_of_propertyP`,
  `Papers.arxiv_2506_21163.orderOf_mem_of_propertyP`
* `Papers.arxiv_2506_21163.lemma1`
* `Papers.arxiv_2506_21163.lemma2_part_one`, `Papers.arxiv_2506_21163.lemma2_part_two`,
  `Papers.arxiv_2506_21163.lemma2`
* `Papers.arxiv_2506_21163.half_card_and_numInvolutions_eq_one_iff`,
  `Papers.arxiv_2506_21163.theorem_mainresult_2_part_one`,
  `Papers.arxiv_2506_21163.theorem_mainresult_2_part_one_rat`,
  `Papers.arxiv_2506_21163.propertyP_zmod8`

## Source correspondence

Citing `Classification.tex` (`arXiv:2506.21163v2`):

* Section 3.1 (`\label{o2(G)=1, |G|/2}`, lines 352-367, Property `(P)`): `PropertyP`,
  `propertyP_def`, `propertyP_iff`, `cyclicSubgroupCount_eq_zero_of_propertyP`,
  `orderOf_mem_of_propertyP`, `propertyP_zmod8`.
* `\label{lemma1}` (lines 368-391): `lemma1`.
* `\label{Lemma2}` (lines 393-417): `lemma2_part_one`, `lemma2_part_two`, `lemma2`.
* `\label{mainresult_2}` item (1) (Theorem 1.2(1), line 201):
  `half_card_and_numInvolutions_eq_one_iff`, `theorem_mainresult_2_part_one`,
  `theorem_mainresult_2_part_one_rat`.
-/

public section

namespace Papers.arxiv_2506_21163

/-! ### 1. Property $(P)$ and Element-Order Restrictions -/

section PropertyPSection

/-- Property $(P)$ for a group $G$: $\mathcal{O}_2(G) = 1$, there is a unique cyclic subgroup of
order $d$ with $\varphi(d) = 4$ ($n_5(G) + n_8(G) + n_{10}(G) + n_{12}(G) = 1$), and all remaining
elements of order $> 2$ belong to cyclic subgroups of orders with $\varphi(d) = 2$
($2(n_3(G) + n_4(G) + n_6(G) + 3) = |G|$, forcing $|G| \ge 6$ and $G$ finite). -/
@[expose] def PropertyP (G : Type*) [Group G] : Prop :=
  Group.numInvolutions G = 1 ∧
    (Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
      Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12 = 1) ∧
    2 * (Group.cyclicSubgroupCount G 3 + Group.cyclicSubgroupCount G 4 +
      Group.cyclicSubgroupCount G 6 + 3) = Nat.card G

/-- Definitional unfolding of `PropertyP`. -/
lemma propertyP_def (G : Type*) [Group G] :
    PropertyP G ↔
      Group.numInvolutions G = 1 ∧
        (Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
          Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12 = 1) ∧
        2 * (Group.cyclicSubgroupCount G 3 + Group.cyclicSubgroupCount G 4 +
          Group.cyclicSubgroupCount G 6 + 3) = Nat.card G :=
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
  rw [Group.cyclicSubgroupCount_def]
  exact Nat.card_pos

private lemma sum_filter_mul_cyclicSubgroupCount_eq {G : Type*} [Group G] [Finite G]
    (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hiff : ∀ x, (2 < x ∧ P x) ↔ x ∈ A) (f : ℕ → ℕ) :
    ∑ x ∈ ((Nat.card G).divisors.filter (2 < ·)).filter P,
        f x * Group.cyclicSubgroupCount G x =
      ∑ x ∈ A, f x * Group.cyclicSubgroupCount G x := by
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ fun _ _ ↦ rfl
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_filter] at hx
    exact (hiff x).mp ⟨hx.1.2, hx.2⟩
  · intro x hx
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors] at hx
    have hxA := (hiff x).mpr hx.1
    have hndvd : ¬ x ∣ Nat.card G := fun hdvd ↦
      hx.2 ⟨⟨⟨hdvd, Nat.card_pos.ne'⟩, hxA.1⟩, hxA.2⟩
    rw [cyclicSubgroupCount_eq_zero_of_not_dvd hndvd, mul_zero]

private lemma sum_totient_eq_two_cyclicSubgroupCount {G : Type*} [Group G] [Finite G]
    (f : ℕ → ℕ) :
    ∑ d ∈ ((Nat.card G).divisors.filter (2 < ·)).filter (fun d ↦ d.totient = 2),
        f d * Group.cyclicSubgroupCount G d =
      f 3 * Group.cyclicSubgroupCount G 3 + f 4 * Group.cyclicSubgroupCount G 4 +
        f 6 * Group.cyclicSubgroupCount G 6 := by
  have hiff : ∀ x, (2 < x ∧ x.totient = 2) ↔ x ∈ ({3, 4, 6} : Finset ℕ) := fun x ↦ by
    rw [totient_eq_two_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [sum_filter_mul_cyclicSubgroupCount_eq {3, 4, 6} (fun d ↦ d.totient = 2) hiff f,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide : (4 : ℕ) ≠ 6), add_assoc]

private lemma sum_totient_eq_four_cyclicSubgroupCount {G : Type*} [Group G] [Finite G]
    (f : ℕ → ℕ) :
    ∑ d ∈ ((Nat.card G).divisors.filter (2 < ·)).filter (fun d ↦ d.totient = 4),
        f d * Group.cyclicSubgroupCount G d =
      f 5 * Group.cyclicSubgroupCount G 5 + f 8 * Group.cyclicSubgroupCount G 8 +
        f 10 * Group.cyclicSubgroupCount G 10 + f 12 * Group.cyclicSubgroupCount G 12 := by
  have hiff : ∀ x, (2 < x ∧ x.totient = 4) ↔ x ∈ ({5, 8, 10, 12} : Finset ℕ) := fun x ↦ by
    rw [totient_eq_four_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [sum_filter_mul_cyclicSubgroupCount_eq {5, 8, 10, 12} (fun d ↦ d.totient = 4) hiff f,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide : (10 : ℕ) ≠ 12), add_assoc, add_assoc]

private lemma sum_split_totient_two_four {S : Finset ℕ} (g : ℕ → ℕ) :
    ∑ d ∈ S, g d =
      (∑ d ∈ S.filter (fun d ↦ d.totient = 2), g d) +
        (∑ d ∈ S.filter (fun d ↦ d.totient = 4), g d) +
        (∑ d ∈ S.filter (fun d ↦ d.totient ≠ 2 ∧ d.totient ≠ 4), g d) := by
  classical
  have hdisj : Disjoint (S.filter (fun d ↦ d.totient = 2))
      (S.filter (fun d ↦ d.totient = 4)) := by
    rw [Finset.disjoint_left]
    intro d h2 h4
    rw [Finset.mem_filter] at h2 h4
    omega
  have hunion :
      (S.filter (fun d ↦ d.totient = 2) ∪ S.filter (fun d ↦ d.totient = 4)) =
        S.filter (fun d ↦ ¬ (d.totient ≠ 2 ∧ d.totient ≠ 4)) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter, not_and_or, not_not]
    tauto
  rw [← Finset.sum_union hdisj, hunion, Finset.sum_filter_not_add_sum_filter]

/-- In a finite group $G$ satisfying property $(P)$, every divisor $d > 2$ with
$\varphi(d) \notin \{2, 4\}$ satisfies $n_d(G) = 0$. -/
theorem cyclicSubgroupCount_eq_zero_of_propertyP {G : Type*} [Group G] [Finite G]
    (hP : PropertyP G) {d : ℕ} (hd2 : 2 < d) (ht2 : d.totient ≠ 2) (ht4 : d.totient ≠ 4) :
    Group.cyclicSubgroupCount G d = 0 := by
  by_cases hdvd : d ∣ Nat.card G
  · obtain ⟨hinv, h4, h2⟩ := hP
    let S : Finset ℕ := (Nat.card G).divisors.filter (2 < ·)
    have hnat := Group.natCard_eq_one_add_numInvolutions_add_sum G
    rw [sum_split_totient_two_four (S := S)] at hnat
    have hs2 :
        ∑ x ∈ S.filter (fun x ↦ x.totient = 2),
            x.totient * Group.cyclicSubgroupCount G x =
          2 * (Group.cyclicSubgroupCount G 3 + Group.cyclicSubgroupCount G 4 +
            Group.cyclicSubgroupCount G 6) := by
      have hcongr :
          ∑ x ∈ S.filter (fun x ↦ x.totient = 2),
              x.totient * Group.cyclicSubgroupCount G x =
            ∑ x ∈ S.filter (fun x ↦ x.totient = 2), 2 * Group.cyclicSubgroupCount G x :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      rw [hcongr, sum_totient_eq_two_cyclicSubgroupCount (fun _ ↦ 2)]
      ring
    have hs4 :
        ∑ x ∈ S.filter (fun x ↦ x.totient = 4),
            x.totient * Group.cyclicSubgroupCount G x = 4 := by
      have hcongr :
          ∑ x ∈ S.filter (fun x ↦ x.totient = 4),
              x.totient * Group.cyclicSubgroupCount G x =
            ∑ x ∈ S.filter (fun x ↦ x.totient = 4), 4 * Group.cyclicSubgroupCount G x :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      rw [hcongr, sum_totient_eq_four_cyclicSubgroupCount (fun _ ↦ 4)]
      omega
    rw [hinv, hs2, hs4] at hnat
    have hrest :
        ∑ x ∈ S.filter (fun x ↦ x.totient ≠ 2 ∧ x.totient ≠ 4),
            x.totient * Group.cyclicSubgroupCount G x = 0 := by
      omega
    have hd_mem : d ∈ S.filter (fun x ↦ x.totient ≠ 2 ∧ x.totient ≠ 4) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, Nat.card_pos.ne'⟩,
        hd2⟩, ht2, ht4⟩
    have hd_zero : d.totient * Group.cyclicSubgroupCount G d = 0 :=
      Finset.sum_eq_zero_iff.mp hrest d hd_mem
    have hpos : 0 < d.totient := Nat.totient_pos.mpr (by omega)
    exact (mul_eq_zero.mp hd_zero).resolve_left hpos.ne'
  · exact cyclicSubgroupCount_eq_zero_of_not_dvd hdvd

/-- A finite group $G$ satisfies property $(P)$ if and only if $2 |C(G)| = |G|$ and
$\mathcal{O}_2(G) = 1$. -/
theorem propertyP_iff (G : Type*) [Group G] [Finite G] :
    PropertyP G ↔ 2 * Group.numCyclicSubgroups G = Nat.card G ∧ Group.numInvolutions G = 1 := by
  let S : Finset ℕ := (Nat.card G).divisors.filter (2 < ·)
  constructor
  · intro hP
    obtain ⟨hinv, h4, h2⟩ := hP
    have hcyc := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
    rw [sum_split_totient_two_four (S := S)] at hcyc
    have hs2 :
        ∑ d ∈ S.filter (fun d ↦ d.totient = 2), Group.cyclicSubgroupCount G d =
          Group.cyclicSubgroupCount G 3 + Group.cyclicSubgroupCount G 4 +
            Group.cyclicSubgroupCount G 6 := by
      simpa using sum_totient_eq_two_cyclicSubgroupCount (G := G) (fun _ ↦ 1)
    have hs4 :
        ∑ d ∈ S.filter (fun d ↦ d.totient = 4), Group.cyclicSubgroupCount G d = 1 := by
      have h := sum_totient_eq_four_cyclicSubgroupCount (G := G) (fun _ ↦ 1)
      simp only [one_mul] at h
      rw [h, h4]
    have hs_rest :
        ∑ d ∈ S.filter (fun d ↦ d.totient ≠ 2 ∧ d.totient ≠ 4),
            Group.cyclicSubgroupCount G d = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [Finset.mem_filter, Finset.mem_filter] at hd
      exact cyclicSubgroupCount_eq_zero_of_propertyP ⟨hinv, h4, h2⟩ hd.1.2 hd.2.1 hd.2.2
    rw [hinv, hs2, hs4, hs_rest] at hcyc
    exact ⟨by omega, hinv⟩
  · rintro ⟨hcyc, hinv⟩
    have hex := keyStep_excess_sum G
    change ∑ d ∈ S, (d.totient - 2) * Group.cyclicSubgroupCount G d +
      2 * Group.numCyclicSubgroups G = Nat.card G + 1 + Group.numInvolutions G at hex
    rw [hcyc, hinv] at hex
    have hsum2 : ∑ d ∈ S, (d.totient - 2) * Group.cyclicSubgroupCount G d = 2 := by omega
    have hrest_zero : ∀ d ∈ S, d.totient ≠ 2 → d.totient ≠ 4 →
        Group.cyclicSubgroupCount G d = 0 := by
      intro d hd ht2 ht4
      have hd2 : 2 < d := (Finset.mem_filter.mp hd).2
      obtain ⟨k, hk⟩ := totient_even_of_two_lt hd2
      have h2le : 2 ≤ d.totient := two_le_totient_of_two_lt hd2
      have h4le : 4 ≤ d.totient - 2 := by omega
      have hle2 : (d.totient - 2) * Group.cyclicSubgroupCount G d ≤ 2 :=
        (Finset.single_le_sum (f := fun x ↦ (x.totient - 2) * Group.cyclicSubgroupCount G x)
          (fun _ _ ↦ Nat.zero_le _) hd).trans_eq hsum2
      have hmul : 4 * Group.cyclicSubgroupCount G d ≤ 2 :=
        (Nat.mul_le_mul_right _ h4le).trans hle2
      omega
    have h4 :
        Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
          Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12 = 1 := by
      have hsum_eq :
          ∑ d ∈ S, (d.totient - 2) * Group.cyclicSubgroupCount G d =
            ∑ d ∈ S.filter (fun d ↦ d.totient = 4), 2 * Group.cyclicSubgroupCount G d := by
        rw [sum_split_totient_two_four (S := S)]
        have h1 :
            ∑ d ∈ S.filter (fun d ↦ d.totient = 2),
                (d.totient - 2) * Group.cyclicSubgroupCount G d = 0 :=
          Finset.sum_eq_zero fun d hd ↦ by
            rw [(Finset.mem_filter.mp hd).2, Nat.sub_self, zero_mul]
        have h2 :
            ∑ d ∈ S.filter (fun d ↦ d.totient = 4),
                (d.totient - 2) * Group.cyclicSubgroupCount G d =
              ∑ d ∈ S.filter (fun d ↦ d.totient = 4), 2 * Group.cyclicSubgroupCount G d :=
          Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
        have h3 :
            ∑ d ∈ S.filter (fun d ↦ d.totient ≠ 2 ∧ d.totient ≠ 4),
                (d.totient - 2) * Group.cyclicSubgroupCount G d = 0 :=
          Finset.sum_eq_zero fun d hd ↦ by
            rw [Finset.mem_filter] at hd
            rw [hrest_zero d hd.1 hd.2.1 hd.2.2, mul_zero]
        rw [h1, h2, h3, zero_add, add_zero]
      rw [hsum_eq, sum_totient_eq_four_cyclicSubgroupCount (fun _ ↦ 2)] at hsum2
      omega
    have hpart := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
    rw [sum_split_totient_two_four (S := S)] at hpart
    have hs2 :
        ∑ d ∈ S.filter (fun d ↦ d.totient = 2), Group.cyclicSubgroupCount G d =
          Group.cyclicSubgroupCount G 3 + Group.cyclicSubgroupCount G 4 +
            Group.cyclicSubgroupCount G 6 := by
      simpa using sum_totient_eq_two_cyclicSubgroupCount (G := G) (fun _ ↦ 1)
    have hs4 :
        ∑ d ∈ S.filter (fun d ↦ d.totient = 4), Group.cyclicSubgroupCount G d = 1 := by
      have h := sum_totient_eq_four_cyclicSubgroupCount (G := G) (fun _ ↦ 1)
      simp only [one_mul] at h
      rw [h, h4]
    have hs_rest :
        ∑ d ∈ S.filter (fun d ↦ d.totient ≠ 2 ∧ d.totient ≠ 4),
            Group.cyclicSubgroupCount G d = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by
        rw [Finset.mem_filter] at hd
        exact hrest_zero d hd.1 hd.2.1 hd.2.2
    rw [hinv, hs2, hs4, hs_rest] at hpart
    exact ⟨hinv, h4, by omega⟩

/-- In a finite group $G$ satisfying property $(P)$, every element $x \in G$ has order in
$\{1, 2, 3, 4, 6, 5, 8, 10, 12\}$. -/
theorem orderOf_mem_of_propertyP {G : Type*} [Group G] [Finite G] (hP : PropertyP G) (x : G) :
    orderOf x ∈ ({1, 2, 3, 4, 6, 5, 8, 10, 12} : Finset ℕ) := by
  have hpos : 0 < orderOf x := orderOf_pos x
  by_cases hle : orderOf x ≤ 2
  · interval_cases h : orderOf x <;> simp
  · have h2lt : 2 < orderOf x := by omega
    have hc_pos : 0 < Group.cyclicSubgroupCount G (orderOf x) :=
      cyclicSubgroupCount_pos_of_orderOf x
    have h24 : (orderOf x).totient = 2 ∨ (orderOf x).totient = 4 := by
      by_contra hnot
      push Not at hnot
      have hc0 := cyclicSubgroupCount_eq_zero_of_propertyP hP h2lt hnot.1 hnot.2
      omega
    rcases h24 with ht2 | ht4
    · rcases totient_eq_two_iff.mp ht2 with h | h | h <;> rw [h] <;> simp
    · rcases totient_eq_four_iff.mp ht4 with h | h | h | h <;> rw [h] <;> simp

end PropertyPSection

/-! ### 2. Elimination of Order-$5$, Order-$10$, and Mixed $\{8, 3\}$ / $\{8, 6\}$ Subgroups -/

section LemmaOneSection

private lemma orderOf_mul_eq_mul_of_commute_of_coprime {G : Type*} [Group G] {a b : G}
    (hcomm : Commute a b) (hcop : (orderOf a).Coprime (orderOf b)) :
    orderOf (a * b) = orderOf a * orderOf b := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [orderOf_dvd_iff_pow_eq_one, hcomm.mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul,
      mul_comm (orderOf a), pow_mul, pow_orderOf_eq_one, one_pow]
  · have h1 : (a * b) ^ orderOf (a * b) = 1 := pow_orderOf_eq_one _
    have ha : orderOf a ∣ orderOf (a * b) := by
      have ha_pow : a ^ (orderOf b * orderOf (a * b)) = 1 := by
        calc a ^ (orderOf b * orderOf (a * b))
            = a ^ (orderOf b * orderOf (a * b)) *
                (b ^ orderOf b) ^ orderOf (a * b) := by rw [pow_orderOf_eq_one, one_pow, mul_one]
          _ = a ^ (orderOf b * orderOf (a * b)) *
                b ^ (orderOf b * orderOf (a * b)) := by rw [← pow_mul]
          _ = (a * b) ^ (orderOf b * orderOf (a * b)) := (hcomm.mul_pow _).symm
          _ = ((a * b) ^ orderOf (a * b)) ^ orderOf b := by rw [mul_comm, pow_mul]
          _ = 1 := by rw [h1, one_pow]
      exact hcop.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one ha_pow)
    have hb : orderOf b ∣ orderOf (a * b) := by
      have hb_pow : b ^ (orderOf a * orderOf (a * b)) = 1 := by
        calc b ^ (orderOf a * orderOf (a * b))
            = (a ^ orderOf a) ^ orderOf (a * b) *
                b ^ (orderOf a * orderOf (a * b)) := by rw [pow_orderOf_eq_one, one_pow, one_mul]
          _ = a ^ (orderOf a * orderOf (a * b)) *
                b ^ (orderOf a * orderOf (a * b)) := by rw [← pow_mul]
          _ = (a * b) ^ (orderOf a * orderOf (a * b)) := (hcomm.mul_pow _).symm
          _ = ((a * b) ^ orderOf (a * b)) ^ orderOf a := by rw [mul_comm, pow_mul]
          _ = 1 := by rw [h1, one_pow]
      exact hcop.symm.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one hb_pow)
    exact hcop.mul_dvd_of_dvd_of_dvd ha hb

private lemma normal_of_propertyP_of_card {G : Type*} [Group G] [Finite G] (hP : PropertyP G)
    (N : Subgroup G) [IsCyclic N] {m : ℕ} (hm : m ∈ ({5, 8, 10, 12} : Finset ℕ))
    (hN : Nat.card N = m) :
    N.Normal ∧ Group.cyclicSubgroupCount G m = 1 := by
  have h1 : 1 ≤ Group.cyclicSubgroupCount G m := cyclicSubgroupCount_dvd_of_le N hN dvd_rfl
  have h4 := hP.2.1
  have hcnt : Group.cyclicSubgroupCount G m = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> omega
  exact ⟨normal_of_cyclicSubgroupCount_eq_one N (hN ▸ hcnt), hcnt⟩

private lemma not_exists_cyclic_ten_of_propertyP {G : Type*} [Group G] [Finite G]
    (hP : PropertyP G) : ¬ ∃ N : Subgroup G, IsCyclic N ∧ Nat.card N = 10 := by
  rintro ⟨N, _, hN10⟩
  have h10 : 1 ≤ Group.cyclicSubgroupCount G 10 := cyclicSubgroupCount_dvd_of_le N hN10 dvd_rfl
  have h5 : 1 ≤ Group.cyclicSubgroupCount G 5 :=
    cyclicSubgroupCount_dvd_of_le N hN10 (by decide : 5 ∣ 10)
  have h4 := hP.2.1
  omega

private lemma not_exists_cyclic_five_of_propertyP {G : Type*} [Group G] [Finite G]
    (hP : PropertyP G) : ¬ ∃ N : Subgroup G, IsCyclic N ∧ Nat.card N = 5 := by
  rintro ⟨N, _, hN5⟩
  obtain ⟨hNnorm, hcnt5⟩ := normal_of_propertyP_of_card hP N (by simp) hN5
  have h4 := hP.2.1
  have hcnt10 : Group.cyclicSubgroupCount G 10 = 0 := by omega
  have hinv_pos : 0 < Nat.card {t : G // Group.IsInvolution t} := by
    rw [← Group.numInvolutions_def, hP.1]
    decide
  obtain ⟨⟨t, ht⟩⟩ := Nat.card_pos_iff.mp hinv_pos
  have ht2 : t ^ 2 = 1 := ht.sq_eq_one
  have ht_inv : t⁻¹ = t := inv_eq_of_mul_eq_one_right (by simpa [sq] using ht2)
  obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := N)
  let a : G := x.1
  have ha_ord : orderOf a = 5 := (Subgroup.orderOf_coe x).trans (hx.trans hN5)
  have hN_eq : N = Subgroup.zpowers a := by
    refine (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.2) ?_).symm
    rw [Nat.card_zpowers, ha_ord, hN5]
  have hconj_mem : t * a * t⁻¹ ∈ Subgroup.zpowers a := hN_eq ▸ hNnorm.conj_mem a x.2 t
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj_mem
  rw [← zpow_mod_orderOf a k, ha_ord] at hk
  have hk_nonneg : 0 ≤ k % ((5 : ℕ) : ℤ) := Int.emod_nonneg k (by decide)
  have hk_lt : k % ((5 : ℕ) : ℤ) < 5 := Int.emod_lt_of_pos k (by decide)
  obtain ⟨u, hu_eq⟩ := Int.eq_ofNat_of_zero_le hk_nonneg
  have hu_lt : u < 5 := by omega
  have hconj : t * a * t⁻¹ = a ^ u := by
    rw [← hk, hu_eq, zpow_natCast]
  have hau2 : a ^ (u * u) = a := by
    calc a ^ (u * u) = (a ^ u) ^ u := pow_mul a u u
      _ = (t * a * t⁻¹) ^ u := by rw [hconj]
      _ = t * a ^ u * t⁻¹ := by
          simpa only [MulAut.conj_apply] using (map_pow (MulAut.conj t) a u).symm
      _ = t * (t * a * t⁻¹) * t⁻¹ := by rw [hconj]
      _ = (t ^ 2) * a * (t ^ 2)⁻¹ := by rw [sq, mul_inv_rev]; group
      _ = a := by rw [ht2, one_mul, inv_one, mul_one]
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero, pow_zero] at hau2
    have h1 : orderOf a = 1 := orderOf_eq_one_iff.mpr hau2.symm
    omega
  have hu_ge1 : 1 ≤ u * u := Nat.mul_pos (by omega) (by omega)
  have hdvd5 : 5 ∣ u * u - 1 := by
    rw [← ha_ord, orderOf_dvd_iff_pow_eq_one]
    have hmul : a ^ (u * u - 1) * a = 1 * a := by
      rw [← pow_succ, Nat.sub_add_cancel hu_ge1, hau2, one_mul]
    exact mul_right_cancel hmul
  interval_cases u
  · contradiction
  · rw [pow_one] at hconj
    have hcomm : Commute a t := by
      calc a * t = t * a * t⁻¹ * t := by rw [hconj]
        _ = t * a := by rw [mul_assoc, inv_mul_cancel, mul_one]
    have hcop : (orderOf a).Coprime (orderOf t) := by
      rw [ha_ord, ht.orderOf_eq_two]
      decide
    have hat_ord : orderOf (a * t) = 10 := by
      rw [orderOf_mul_eq_mul_of_commute_of_coprime hcomm hcop, ha_ord, ht.orderOf_eq_two]
    have hc10 : 1 ≤ Group.cyclicSubgroupCount G 10 :=
      cyclicSubgroupCount_dvd_of_le (Subgroup.zpowers (a * t))
        (by rw [Nat.card_zpowers, hat_ord]) dvd_rfl
    omega
  · exact absurd hdvd5 (by decide)
  · exact absurd hdvd5 (by decide)
  · have hta : t * a = a ^ 4 * t := by
      calc t * a = (t * a * t⁻¹) * t := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = a ^ 4 * t := by rw [hconj]
    have hta_pow : ∀ m : ℕ, t * a ^ m = a ^ (4 * m) * t := fun m ↦ by
      calc t * a ^ m = t * a ^ m * t⁻¹ * t := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = (t * a * t⁻¹) ^ m * t := by
            simpa only [MulAut.conj_apply] using congrArg (· * t) (map_pow (MulAut.conj t) a m)
        _ = (a ^ 4) ^ m * t := by rw [hconj]
        _ = a ^ (4 * m) * t := by rw [← pow_mul]
    have hsq : ∀ m : ℕ, (a ^ m * t) ^ 2 = 1 := fun m ↦ by
      calc (a ^ m * t) ^ 2 = a ^ m * (t * a ^ m) * t := by rw [sq]; group
        _ = a ^ m * (a ^ (4 * m) * t) * t := by rw [hta_pow m]
        _ = a ^ (5 * m) * t ^ 2 := by
            rw [← mul_assoc, ← pow_add, show m + 4 * m = 5 * m by ring, mul_assoc, ← sq]
        _ = (a ^ 5) ^ m * 1 := by rw [pow_mul, ht2]
        _ = 1 := by rw [← ha_ord, pow_orderOf_eq_one, one_pow, mul_one]
    have ht_notMem : t ∉ N := fun htN ↦ by
      have hdvd : 2 ∣ 5 := by
        rw [← ht.orderOf_eq_two, ← Nat.card_zpowers, ← hN5]
        exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr htN)
      exact absurd hdvd (by decide)
    have hne : ∀ m : ℕ, a ^ m * t ≠ 1 := fun m hm ↦ by
      have ht_eq : t = (a ^ m)⁻¹ := eq_inv_of_mul_eq_one_right hm
      exact ht_notMem (ht_eq ▸ N.inv_mem (pow_mem x.2 m))
    let f : Fin 5 → {g : G // Group.IsInvolution g} :=
      fun m ↦ ⟨a ^ m.val * t, hsq m.val, hne m.val⟩
    have hf_inj : Function.Injective f := fun m₁ m₂ hm ↦ by
      have hmul : a ^ m₁.val * t = a ^ m₂.val * t := congrArg Subtype.val hm
      have hpow : a ^ m₁.val = a ^ m₂.val := mul_right_cancel hmul
      have hinj := pow_injOn_Iio_orderOf (x := a)
      rw [ha_ord] at hinj
      exact Fin.ext (hinj m₁.isLt m₂.isLt hpow)
    have hle : 5 ≤ Group.numInvolutions G := by
      have : Finite {g : G // Group.IsInvolution g} := Subtype.finite
      rw [Group.numInvolutions_def]
      simpa using Nat.card_le_card_of_injective f hf_inj
    have hinv1 := hP.1
    omega

private lemma commute_of_normal_isCyclic_coprime {G : Type*} [Group G] [Finite G]
    (N H : Subgroup G) [N.Normal] [IsCyclic N]
    (hcop : (Nat.card H).Coprime (Nat.card N).totient) :
    ∀ n ∈ N, ∀ h ∈ H, Commute n h := by
  let ψ : H →* MulAut N := (MulAut.conjNormal (H := N)).comp H.subtype
  have hψ_one : ∀ h : H, ψ h = 1 := fun h ↦ by
    have hdvd1 : orderOf (ψ h) ∣ Nat.card H :=
      (orderOf_map_dvd ψ h).trans (orderOf_dvd_natCard h)
    have hdvd2 : orderOf (ψ h) ∣ (Nat.card N).totient := by
      rw [← IsCyclic.card_mulAut N]
      exact orderOf_dvd_natCard (ψ h)
    have hdvd : orderOf (ψ h) ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd1 hdvd2
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd)
  intro n hn h hh
  have hconj : MulAut.conjNormal (h : G) ⟨n, hn⟩ = ⟨n, hn⟩ := by
    have h1 := DFunLike.congr_fun (hψ_one ⟨h, hh⟩) ⟨n, hn⟩
    simpa [ψ] using h1
  have hval : h * n * h⁻¹ = n := by
    simpa [MulAut.conjNormal_apply] using congrArg Subtype.val hconj
  exact (mul_inv_eq_iff_eq_mul.mp hval).symm

private lemma not_exists_cyclic_eight_three_of_propertyP {G : Type*} [Group G] [Finite G]
    (hP : PropertyP G) :
    ¬ ∃ (N H : Subgroup G), IsCyclic N ∧ Nat.card N = 8 ∧ IsCyclic H ∧ Nat.card H = 3 := by
  rintro ⟨N, H, _, hN8, _, hH3⟩
  obtain ⟨hNnorm, _⟩ := normal_of_propertyP_of_card hP N (by simp) hN8
  have : N.Normal := hNnorm
  have hcop_aut : (Nat.card H).Coprime (Nat.card N).totient := by
    rw [hH3, hN8]
    decide
  have hcomm_all := commute_of_normal_isCyclic_coprime N H hcop_aut
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := N)
  obtain ⟨b, hb⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  have ha_ord : orderOf (a : G) = 8 := (Subgroup.orderOf_coe a).trans (ha.trans hN8)
  have hb_ord : orderOf (b : G) = 3 := (Subgroup.orderOf_coe b).trans (hb.trans hH3)
  have hcomm : Commute (a : G) (b : G) := hcomm_all a.1 a.2 b.1 b.2
  have hcop_ab : (orderOf (a : G)).Coprime (orderOf (b : G)) := by
    rw [ha_ord, hb_ord]
    decide
  have hab_ord : orderOf ((a : G) * (b : G)) = 24 := by
    rw [orderOf_mul_eq_mul_of_commute_of_coprime hcomm hcop_ab, ha_ord, hb_ord]
  have hmem := orderOf_mem_of_propertyP hP ((a : G) * (b : G))
  rw [hab_ord] at hmem
  exact absurd hmem (by decide)

private lemma not_exists_cyclic_eight_six_of_propertyP {G : Type*} [Group G] [Finite G]
    (hP : PropertyP G) :
    ¬ ∃ (N H : Subgroup G), IsCyclic N ∧ Nat.card N = 8 ∧ IsCyclic H ∧ Nat.card H = 6 := by
  rintro ⟨N, H, hNcyc, hN8, hHcyc, hH6⟩
  obtain ⟨K, _, hKcyc, hK3⟩ := exists_cyclicSubgroup_le_of_dvd H hH6 (by decide : 3 ∣ 6)
  exact not_exists_cyclic_eight_three_of_propertyP hP ⟨N, K, hNcyc, hN8, hKcyc, hK3⟩

/-- In a finite group $G$ satisfying property $(P)$:
1. $G$ has no cyclic subgroup of order $10$;
2. $G$ has no cyclic subgroup of order $5$;
3. $G$ cannot contain both a cyclic subgroup of order $8$ and a cyclic subgroup of order $3$;
4. $G$ cannot contain both a cyclic subgroup of order $8$ and a cyclic subgroup of order $6$. -/
theorem lemma1 {G : Type*} [Group G] [Finite G] (hP : PropertyP G) :
    (¬ ∃ N : Subgroup G, IsCyclic N ∧ Nat.card N = 10) ∧
    (¬ ∃ N : Subgroup G, IsCyclic N ∧ Nat.card N = 5) ∧
    (¬ ∃ (N H : Subgroup G), IsCyclic N ∧ Nat.card N = 8 ∧ IsCyclic H ∧ Nat.card H = 3) ∧
    (¬ ∃ (N H : Subgroup G), IsCyclic N ∧ Nat.card N = 8 ∧ IsCyclic H ∧ Nat.card H = 6) :=
  ⟨not_exists_cyclic_ten_of_propertyP hP,
   not_exists_cyclic_five_of_propertyP hP,
   not_exists_cyclic_eight_three_of_propertyP hP,
   not_exists_cyclic_eight_six_of_propertyP hP⟩

end LemmaOneSection

/-! ### 3. Classification for Unique Cyclic Subgroup of Order $8$ or $12$ -/

section LemmaTwoSection

private lemma sigma_zero_two_pow (m : ℕ) : ArithmeticFunction.sigma 0 (2 ^ m) = m + 1 := by
  rw [ArithmeticFunction.sigma_zero_apply, Nat.divisors_prime_pow Nat.prime_two,
    Finset.card_map, Finset.card_range]

private lemma two_mul_add_one_lt_two_pow {k : ℕ} (hk : 4 ≤ k) : 2 * (k + 1) < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      have hpos : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
      rw [pow_succ']
      omega

private lemma add_two_lt_two_pow {m : ℕ} (hm : 3 ≤ m) : m + 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
      have hpos : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
      rw [pow_succ']
      omega

/-- If a finite group $G$ satisfies property $(P)$ and has a cyclic subgroup $N$ of order $8$,
then $|G| = 2^k$ for $k \in \{3, 4\}$, and $G \simeq^* C_8$ or $G \simeq^* Q_{16}$. -/
theorem lemma2_part_one {G : Type*} [Group G] [Finite G] (hP : PropertyP G)
    (N : Subgroup G) [IsCyclic N] (hN : Nat.card N = 8) :
    (∃ k : ℕ, (k = 3 ∨ k = 4) ∧ Nat.card G = 2 ^ k) ∧
      (Nonempty (G ≃* Multiplicative (ZMod 8)) ∨ Nonempty (G ≃* QuaternionGroup 4)) := by
  have h4 := hP.2.1
  have hc8 : 1 ≤ Group.cyclicSubgroupCount G 8 := cyclicSubgroupCount_dvd_of_le N hN dvd_rfl
  have hc5 : Group.cyclicSubgroupCount G 5 = 0 := by omega
  have hp_only : ∀ p ∈ (Nat.card G).primeFactors, p = 2 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp_prime⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hp_dvd
    have hmem := orderOf_mem_of_propertyP hP g
    rw [hg] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h
    · exact absurd (h ▸ hp_prime) (by decide)
    · exact h
    · exfalso
      exact (lemma1 hP).2.2.1 ⟨N, Subgroup.zpowers g, inferInstance, hN, inferInstance,
        by rw [Nat.card_zpowers, hg, h]⟩
    · exact absurd (h ▸ hp_prime) (by decide)
    · exact absurd (h ▸ hp_prime) (by decide)
    · exfalso
      have hc5_pos := cyclicSubgroupCount_pos_of_orderOf g
      rw [hg, h] at hc5_pos
      omega
    · exact absurd (h ▸ hp_prime) (by decide)
    · exact absurd (h ▸ hp_prime) (by decide)
    · exact absurd (h ▸ hp_prime) (by decide)
  have h2_dvd : 2 ∣ Nat.card G :=
    dvd_trans (by decide : 2 ∣ 8) (hN ▸ Subgroup.card_subgroup_dvd_card N)
  have hpf : (Nat.card G).primeFactors = {2} := by
    ext p
    rw [Finset.mem_singleton]
    refine ⟨hp_only p, ?_⟩
    rintro rfl
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, Nat.card_pos.ne'⟩
  let k : ℕ := (Nat.card G).factorization 2
  have hcard : Nat.card G = 2 ^ k := by
    have hprod := Nat.prod_primeFactors_pow_factorization (n := Nat.card G) Nat.card_pos.ne'
    rw [hpf, Finset.prod_singleton] at hprod
    exact hprod
  have hcycG : 2 * Group.numCyclicSubgroups G = 2 ^ k := by
    rw [← hcard]
    exact ((propertyP_iff G).mp hP).1
  rcases isCyclic_or_quaternion_of_natCard_eq_two_pow_of_numInvolutions_eq_one hcard hP.1 with
    ⟨hk1, ⟨e⟩⟩ | ⟨hk3, ⟨e⟩⟩
  · have hnum : Group.numCyclicSubgroups G = k + 1 := by
      rw [e.numCyclicSubgroups_eq, Group.numCyclicSubgroups_multiplicative_zmod,
        sigma_zero_two_pow]
    rw [hnum] at hcycG
    have hk_lt4 : k < 4 := by
      by_contra hge
      exact absurd hcycG (two_mul_add_one_lt_two_pow (by omega)).ne
    interval_cases k
    · exact absurd hcycG (by decide)
    · exact absurd hcycG (by decide)
    · exact ⟨⟨3, Or.inl rfl, hcard⟩, Or.inl ⟨e⟩⟩
  · have hne0 : 2 ^ (k - 2) ≠ 0 := pow_ne_zero (k - 2) (by decide)
    have : NeZero (2 ^ (k - 2)) := ⟨hne0⟩
    have h2mul : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    have hnum : Group.numCyclicSubgroups G = k + 2 ^ (k - 2) := by
      rw [e.numCyclicSubgroups_eq, QuaternionGroup.numCyclicSubgroups_eq, h2mul,
        sigma_zero_two_pow, show k - 1 + 1 = k by omega]
    have h4mul : 2 ^ k = 4 * 2 ^ (k - 2) := by
      rw [show 4 = 2 ^ 2 by decide, ← pow_add, show 2 + (k - 2) = k by omega]
    rw [hnum, h4mul] at hcycG
    have hk_eq : k = 2 ^ (k - 2) := by omega
    have hk_lt5 : k < 5 := by
      by_contra hge
      have hm_eq : (k - 2) + 2 = 2 ^ (k - 2) := by omega
      exact absurd hm_eq (add_two_lt_two_pow (by omega)).ne
    interval_cases hk_val : k
    · exact absurd hk_eq (by decide)
    · exact ⟨⟨4, Or.inr rfl, hcard⟩, Or.inr ⟨e⟩⟩

private lemma unique_cyclic_three_of_propertyP_twelve {G : Type*} [Group G] [Finite G]
    (hP : PropertyP G) (N : Subgroup G) [IsCyclic N] (hN : Nat.card N = 12) :
    ∃ C : Subgroup G, C ≤ N ∧ C.Normal ∧ IsCyclic C ∧ Nat.card C = 3 ∧
      Group.cyclicSubgroupCount G 3 = 1 := by
  obtain ⟨hNnorm, hcnt12⟩ := normal_of_propertyP_of_card hP N (by simp) hN
  have : N.Normal := hNnorm
  obtain ⟨C, hCN, hCcyc, hC3⟩ := exists_cyclicSubgroup_le_of_dvd N hN (by decide : 3 ∣ 12)
  have huniq : ∀ H : Subgroup G, IsCyclic H → Nat.card H = 3 → H = C := by
    intro H hHcyc hH3
    by_contra hne
    have hinf_dvd : Nat.card ↥(H ⊓ N) ∣ 3 := by
      rw [← hH3]
      exact Subgroup.card_dvd_of_le inf_le_left
    have hinf_bot : H ⊓ N = ⊥ := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hinf_dvd with h1 | h3
      · exact Subgroup.card_eq_one.mp h1
      · exfalso
        have hHN_eq : H ⊓ N = H := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hH3, h3])
        have hHN : H ≤ N := hHN_eq ▸ inf_le_right
        have hsub_eq : H.subgroupOf N = C.subgroupOf N := by
          refine IsCyclic.subgroup_eq_iff_card_eq.mpr ?_
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHN).toEquiv,
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCN).toEquiv, hH3, hC3]
        have hinf_eq := Subgroup.subgroupOf_inj.mp hsub_eq
        rw [inf_of_le_left hHN, inf_of_le_left hCN] at hinf_eq
        exact hne hinf_eq
    have hcop_aut : (Nat.card H).Coprime (Nat.card N).totient := by
      rw [hH3, hN]
      decide
    have hcomm_all := commute_of_normal_isCyclic_coprime N H hcop_aut
    obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := N)
    obtain ⟨y, hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    have hx_ord : orderOf (x : G) = 12 := (Subgroup.orderOf_coe x).trans (hx.trans hN)
    have hy_ord : orderOf (y : G) = 3 := (Subgroup.orderOf_coe y).trans (hy.trans hH3)
    have hx3_ord : orderOf ((x : G) ^ 3) = 4 := by
      rw [orderOf_pow, hx_ord]
      decide
    have hcomm : Commute ((x : G) ^ 3) (y : G) :=
      hcomm_all ((x : G) ^ 3) (pow_mem x.2 3) y.1 y.2
    have hcop_xy : (orderOf ((x : G) ^ 3)).Coprime (orderOf (y : G)) := by
      rw [hx3_ord, hy_ord]
      decide
    have hxy_ord : orderOf ((x : G) ^ 3 * (y : G)) = 12 := by
      rw [orderOf_mul_eq_mul_of_commute_of_coprime hcomm hcop_xy, hx3_ord, hy_ord]
    let K : Subgroup G := Subgroup.zpowers ((x : G) ^ 3 * (y : G))
    have hK12 : Nat.card K = 12 := by rw [Nat.card_zpowers, hxy_ord]
    have hKN : K = N :=
      eq_of_isCyclic_of_cyclicSubgroupCount_eq_one (hK12.trans hN.symm)
        (by rw [hK12]; exact hcnt12)
    have hmemN : (x : G) ^ 3 * (y : G) ∈ N := hKN.le (Subgroup.mem_zpowers _)
    have hyN : (y : G) ∈ N := by
      have hmul := N.mul_mem (N.inv_mem (pow_mem x.2 3)) hmemN
      simpa [mul_assoc] using hmul
    have hy_bot : (y : G) ∈ (⊥ : Subgroup G) := hinf_bot ▸ ⟨y.2, hyN⟩
    rw [Subgroup.mem_bot] at hy_bot
    rw [hy_bot, orderOf_one] at hy_ord
    exact absurd hy_ord (by decide)
  have hCnorm : C.Normal :=
    normal_of_unique_cyclic C fun K hK hKcard ↦ huniq K hK (hKcard.trans hC3)
  have hcnt3 : Group.cyclicSubgroupCount G 3 = 1 := by
    have : Unique {H : Subgroup G // IsCyclic H ∧ Nat.card H = 3} :=
      { default := ⟨C, hCcyc, hC3⟩
        uniq := fun ⟨H, hHcyc, hH3⟩ ↦ Subtype.ext (huniq H hHcyc hH3) }
    rw [Group.cyclicSubgroupCount_def]
    exact Nat.card_unique
  exact ⟨C, hCN, hCnorm, hCcyc, hC3, hcnt3⟩

private lemma not_nine_dvd_card_of_propertyP_twelve {G : Type*} [Group G] [Finite G]
    (hP : PropertyP G) (hcnt3 : Group.cyclicSubgroupCount G 3 = 1) :
    ¬ 9 ∣ Nat.card G := by
  intro h9
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let Q : Sylow 3 G := default
  have hQcard : Nat.card Q = 3 ^ (Nat.card G).factorization 3 := Q.card_eq_multiplicity
  have h2le : 2 ≤ (Nat.card G).factorization 3 :=
    (Nat.Prime.pow_dvd_iff_le_factorization (by decide) Nat.card_pos.ne').mp
      (by simpa using h9)
  have hQ_gt : 1 < Nat.card Q := by
    rw [hQcard]
    exact one_lt_pow₀ (by decide : 1 < 3) (by omega)
  have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp hQ_gt
  obtain ⟨H₀, hH₀⟩ := exists_subgroup_natCard_eq_of_isPGroup Q.isPGroup hQcard (by omega : 1 ≤ _)
  rw [pow_one] at hH₀
  have huniqQ : ∃! H : Subgroup Q, Nat.card H = 3 := by
    refine ⟨H₀, hH₀, fun H hH ↦ ?_⟩
    have hm1 : Nat.card (H.map Q.toSubgroup.subtype) = 3 :=
      (Subgroup.card_map_of_injective Q.toSubgroup.subtype_injective).trans hH
    have hm0 : Nat.card (H₀.map Q.toSubgroup.subtype) = 3 :=
      (Subgroup.card_map_of_injective Q.toSubgroup.subtype_injective).trans hH₀
    have : IsCyclic (H.map Q.toSubgroup.subtype) := isCyclic_of_prime_card hm1
    have : IsCyclic (H₀.map Q.toSubgroup.subtype) := isCyclic_of_prime_card hm0
    have hmap_eq : H.map Q.toSubgroup.subtype = H₀.map Q.toSubgroup.subtype :=
      eq_of_isCyclic_of_cyclicSubgroupCount_eq_one (hm1.trans hm0.symm)
        (by rw [hm1]; exact hcnt3)
    exact Subgroup.map_injective Q.toSubgroup.subtype_injective hmap_eq
  have hQcyc : IsCyclic Q := by
    rcases (IsPGroup.existsUnique_subgroup_card_eq_prime_iff Q.isPGroup).mp huniqQ with
      hcyc | ⟨h32, -⟩
    · exact hcyc
    · exact absurd h32 (by decide)
  have h9Q : 9 ∣ Nat.card Q := by
    rw [hQcard, ← Nat.sub_add_cancel h2le, pow_add]
    exact dvd_mul_left _ _
  obtain ⟨K, _, hKcyc, hK9⟩ := exists_cyclicSubgroup_le_of_dvd Q.toSubgroup rfl h9Q
  have hc9_pos : 1 ≤ Group.cyclicSubgroupCount G 9 := cyclicSubgroupCount_dvd_of_le K hK9 dvd_rfl
  have hc9_zero : Group.cyclicSubgroupCount G 9 = 0 :=
    cyclicSubgroupCount_eq_zero_of_propertyP hP (by decide) (by decide) (by decide)
  omega

private lemma quaternionGroup_two_relations_of_ne_pow
    (u q : QuaternionGroup 2) (hu4 : u ^ 4 = 1) (hu2 : u ^ 2 ≠ 1)
    (hq0 : q ≠ 1) (hq1 : q ≠ u) (hq2 : q ≠ u ^ 2) (hq3 : q ≠ u ^ 3) :
    q ^ 2 = u ^ 2 ∧ q * u * q⁻¹ = u⁻¹ := by
  rcases u with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;>
    revert hu4 hu2 hq0 hq1 hq2 hq3 <;> decide

private lemma orderOf_eq_four_of_sq {G : Type*} [Group G] {x : G}
    (h4 : x ^ 4 = 1) (h2 : x ^ 2 ≠ 1) : orderOf x = 4 := by
  have hdvd : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf x
  · exact absurd (by rw [orderOf_eq_one_iff.mp h, one_pow] : x ^ 2 = 1) h2
  · exact absurd (h ▸ pow_orderOf_eq_one x) h2
  · exact absurd hdvd (by decide)
  · rfl

/-- If a finite group $G$ satisfies property $(P)$ and has a cyclic subgroup $N$ of order $12$,
then $|G| = 2^a \cdot 3$ for $a \in \{2, 3\}$, and $G \simeq^* C_{12}$ or
$G \simeq^* \mathbb{Z}_3 \rtimes Q_8$. -/
theorem lemma2_part_two {G : Type*} [Group G] [Finite G] (hP : PropertyP G)
    (N : Subgroup G) [IsCyclic N] (hN : Nat.card N = 12) :
    (∃ a : ℕ, (a = 2 ∨ a = 3) ∧ Nat.card G = 2 ^ a * 3) ∧
      (Nonempty (G ≃* Multiplicative (ZMod 12)) ∨ Nonempty (G ≃* Z3SemidirectQ8)) := by
  obtain ⟨hNnorm, hcnt12⟩ := normal_of_propertyP_of_card hP N (by simp) hN
  obtain ⟨_, _, _, _, _, hcnt3⟩ := unique_cyclic_three_of_propertyP_twelve hP N hN
  have hnot9 : ¬ 9 ∣ Nat.card G := not_nine_dvd_card_of_propertyP_twelve hP hcnt3
  have h4 := hP.2.1
  have hc5 : Group.cyclicSubgroupCount G 5 = 0 := by omega
  have hc8 : Group.cyclicSubgroupCount G 8 = 0 := by omega
  have hp_23 : ∀ p ∈ (Nat.card G).primeFactors, p = 2 ∨ p = 3 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp_prime⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hp_dvd
    have hmem := orderOf_mem_of_propertyP hP g
    rw [hg] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h
    · exact absurd (h ▸ hp_prime) (by decide)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h ▸ hp_prime) (by decide)
    · exact absurd (h ▸ hp_prime) (by decide)
    · exfalso
      have hc5_pos := cyclicSubgroupCount_pos_of_orderOf g
      rw [hg, h] at hc5_pos
      omega
    · exact absurd (h ▸ hp_prime) (by decide)
    · exact absurd (h ▸ hp_prime) (by decide)
    · exact absurd (h ▸ hp_prime) (by decide)
  have h12_dvd : 12 ∣ Nat.card G := hN ▸ Subgroup.card_subgroup_dvd_card N
  have h4_dvd : 4 ∣ Nat.card G := dvd_trans (by decide : 4 ∣ 12) h12_dvd
  have h2_dvd : 2 ∣ Nat.card G := dvd_trans (by decide : 2 ∣ 4) h4_dvd
  have h3_dvd : 3 ∣ Nat.card G := dvd_trans (by decide : 3 ∣ 12) h12_dvd
  have hpf : (Nat.card G).primeFactors = {2, 3} := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨hp_23 p, ?_⟩
    rintro (rfl | rfl)
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, Nat.card_pos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide, h3_dvd, Nat.card_pos.ne'⟩
  let a : ℕ := (Nat.card G).factorization 2
  let b : ℕ := (Nat.card G).factorization 3
  have ha2 : 2 ≤ a :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').mp
      (by simpa using h4_dvd)
  have hb1 : b = 1 := by
    have hb_ge : 1 ≤ b :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide) Nat.card_pos.ne').mp
        (by simpa using h3_dvd)
    have hb_lt : b < 2 := by
      by_contra hge
      have h9 : 3 ^ 2 ∣ Nat.card G :=
        (Nat.Prime.pow_dvd_iff_le_factorization (by decide) Nat.card_pos.ne').mpr (by omega)
      exact hnot9 (by simpa using h9)
    omega
  have hcard : Nat.card G = 2 ^ a * 3 := by
    have hprod := Nat.prod_primeFactors_pow_factorization (n := Nat.card G) Nat.card_pos.ne'
    rw [hpf, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)] at hprod
    change Nat.card G = 2 ^ a * 3 ^ b at hprod
    rw [hb1, pow_one] at hprod
    exact hprod
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  have hPcard : Nat.card P = 2 ^ a := P.card_eq_multiplicity
  have hinvP : Group.numInvolutions P = 1 := by
    have hle : Group.numInvolutions P ≤ 1 :=
      (numInvolutions_subgroup_le P.toSubgroup).trans_eq hP.1
    have h2P : 2 ∣ Nat.card P := by
      rw [hPcard, ← Nat.sub_add_cancel (by omega : 1 ≤ a), pow_add]
      simp
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' 2 h2P
    have ht_inv : Group.IsInvolution t :=
      ⟨by have hp := pow_orderOf_eq_one t; rwa [ht] at hp,
       fun h1 ↦ by rw [h1, orderOf_one] at ht; omega⟩
    have : Finite {x : P // Group.IsInvolution x} := Subtype.finite
    have : Nonempty {x : P // Group.IsInvolution x} := ⟨⟨t, ht_inv⟩⟩
    have hpos : 0 < Group.numInvolutions P := by
      rw [Group.numInvolutions_def]
      exact Nat.card_pos
    omega
  rcases isCyclic_or_quaternion_of_natCard_eq_two_pow_of_numInvolutions_eq_one hPcard hinvP with
    ⟨_, ⟨eP⟩⟩ | ⟨ha3, ⟨eP⟩⟩
  · have ha_lt3 : a < 3 := by
      by_contra hge
      have h8_dvd : 8 ∣ 2 ^ a := by
        change 2 ^ 3 ∣ 2 ^ a
        exact Nat.pow_dvd_pow 2 (by omega)
      have : IsCyclic P.toSubgroup := isCyclic_of_surjective eP.symm eP.symm.surjective
      have hc8_pos : 1 ≤ Group.cyclicSubgroupCount G 8 :=
        cyclicSubgroupCount_dvd_of_le P.toSubgroup hPcard h8_dvd
      omega
    have ha_eq2 : a = 2 := by omega
    have hcard12 : Nat.card G = 12 := by rw [hcard, ha_eq2]; rfl
    have hN_top : N = ⊤ := Subgroup.eq_top_of_card_eq N (hN.trans hcard12.symm)
    have hGcyc : IsCyclic G :=
      isCyclic_of_surjective N.subtype fun g ↦ ⟨⟨g, hN_top.symm ▸ Subgroup.mem_top g⟩, rfl⟩
    let eG : G ≃* Multiplicative (ZMod 12) :=
      (zmodCyclicMulEquiv hGcyc).symm.trans
        (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcard12).toAddEquiv)
    exact ⟨⟨2, Or.inl rfl, ha_eq2 ▸ hcard⟩, Or.inl ⟨eG⟩⟩
  · have ha_lt4 : a < 4 := by
      by_contra hge
      let yP : P := eP.symm (QuaternionGroup.a 1)
      have hy_ord : orderOf (yP : G) = 2 ^ (a - 1) := by
        rw [Subgroup.orderOf_coe, show orderOf yP = orderOf (QuaternionGroup.a 1 :
          QuaternionGroup (2 ^ (a - 2))) from
            orderOf_injective eP.symm.toMonoidHom eP.symm.injective _,
          QuaternionGroup.orderOf_a_one, ← pow_succ', show a - 2 + 1 = a - 1 by omega]
      have h8_dvd : 8 ∣ 2 ^ (a - 1) := by
        change 2 ^ 3 ∣ 2 ^ (a - 1)
        exact Nat.pow_dvd_pow 2 (by omega)
      have hc8_pos : 1 ≤ Group.cyclicSubgroupCount G 8 :=
        cyclicSubgroupCount_dvd_of_le (Subgroup.zpowers (yP : G))
          (by rw [Nat.card_zpowers, hy_ord]) h8_dvd
      omega
    have ha_eq3 : a = 3 := by omega
    have hcard24 : Nat.card G = 24 := by rw [hcard, ha_eq3]; rfl
    have hP8 : Nat.card P.toSubgroup = 8 := by rw [hPcard, ha_eq3]; rfl
    let eP2 : P.toSubgroup ≃* QuaternionGroup 2 :=
      eP.trans (by rw [ha_eq3]; exact MulEquiv.refl (QuaternionGroup 2))
    have : N.Normal := hNnorm
    have hN_idx : N.index = 2 := by
      have hmul := N.card_mul_index
      rw [hN, hcard24] at hmul
      omega
    have hcardQ : Nat.card (G ⧸ N) = 2 := by rw [← Subgroup.index_eq_card, hN_idx]
    let φ : P.toSubgroup →* G ⧸ N := (QuotientGroup.mk' N).comp P.toSubgroup.subtype
    let M : Subgroup G := φ.ker.map P.toSubgroup.subtype
    have hMN : M ≤ N := by
      rintro _ ⟨y, hy, rfl⟩
      exact (QuotientGroup.eq_one_iff (y : G)).mp hy
    have hM_card_eq : Nat.card M = Nat.card φ.ker :=
      Subgroup.card_map_of_injective P.toSubgroup.subtype_injective
    have hker4 : Nat.card φ.ker = 4 := by
      have hmul := φ.ker.card_mul_index
      rw [hP8] at hmul
      have hidx_dvd : φ.ker.index ∣ 2 := by
        rw [Subgroup.index_eq_card,
          Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
        have hdvdQ : Nat.card φ.range ∣ Nat.card (G ⧸ N) :=
          Subgroup.card_subgroup_dvd_card φ.range
        rwa [hcardQ] at hdvdQ
      have hidx_pos : 0 < φ.ker.index := Nat.pos_of_dvd_of_pos hidx_dvd (by decide)
      have hidx_le : φ.ker.index ≤ 2 := Nat.le_of_dvd (by decide) hidx_dvd
      interval_cases hidx : φ.ker.index
      · exfalso
        have hM8 : Nat.card M = 8 := by rw [hM_card_eq]; omega
        have hdvd12 : Nat.card M ∣ 12 := hN ▸ Subgroup.card_dvd_of_le hMN
        rw [hM8] at hdvd12
        exact absurd hdvd12 (by decide)
      · omega
    have hM4 : Nat.card M = 4 := hM_card_eq.trans hker4
    obtain ⟨cN, hcN⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := N)
    let c : G := cN.1
    have hc_ord : orderOf c = 12 := (Subgroup.orderOf_coe cN).trans (hcN.trans hN)
    have hN_eq : Subgroup.zpowers c = N :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr cN.2)
        (by rw [Nat.card_zpowers, hc_ord, hN])
    let U : Subgroup G := Subgroup.zpowers (c ^ 3)
    have hUN : U ≤ N := Subgroup.zpowers_le.mpr (pow_mem cN.2 3)
    have hu_ord : orderOf (c ^ 3) = 4 := by
      rw [orderOf_pow, hc_ord]
      decide
    have hU4 : Nat.card U = 4 := by rw [Nat.card_zpowers, hu_ord]
    have hMU : M = U := by
      have hsub_eq : M.subgroupOf N = U.subgroupOf N := by
        refine IsCyclic.subgroup_eq_iff_card_eq.mpr ?_
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hMN).toEquiv,
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hUN).toEquiv, hM4, hU4]
      have hinf_eq := Subgroup.subgroupOf_inj.mp hsub_eq
      rwa [inf_of_le_left hMN, inf_of_le_left hUN] at hinf_eq
    have hc3_memP : c ^ 3 ∈ P.toSubgroup := by
      have hmemM : c ^ 3 ∈ M := hMU ▸ Subgroup.mem_zpowers (c ^ 3)
      rcases hmemM with ⟨y, _, hy⟩
      exact hy ▸ y.2
    let uP : P.toSubgroup := ⟨c ^ 3, hc3_memP⟩
    obtain ⟨xP, hxP_ker⟩ : ∃ xP : P.toSubgroup, xP ∉ φ.ker := by
      by_contra hall
      push Not at hall
      have htop : φ.ker = ⊤ := eq_top_iff.mpr fun y _ ↦ hall y
      rw [htop, Subgroup.card_top, hP8] at hker4
      omega
    let x : G := xP.1
    have hx_notMemN : x ∉ N := fun hxN ↦ hxP_ker ((QuotientGroup.eq_one_iff x).mpr hxN)
    have hx_notMem : x ∉ Subgroup.zpowers c := hN_eq.symm ▸ hx_notMemN
    have huP4 : (eP2 uP) ^ 4 = 1 := by
      rw [← map_pow]
      have h1 : uP ^ 4 = 1 := Subtype.ext (by
        change (c ^ 3) ^ 4 = 1
        rw [← pow_mul, show 3 * 4 = 12 by decide, ← hc_ord, pow_orderOf_eq_one])
      rw [h1, map_one]
    have huP2 : (eP2 uP) ^ 2 ≠ 1 := fun h2 ↦ by
      rw [← map_pow] at h2
      have hval : (c ^ 3) ^ 2 = 1 :=
        congrArg Subtype.val (eP2.injective (h2.trans (map_one _).symm))
      have hdvd : orderOf (c ^ 3) ∣ 2 := orderOf_dvd_of_pow_eq_one hval
      rw [hu_ord] at hdvd
      exact absurd hdvd (by decide)
    have hne_pow : ∀ m : ℕ, eP2 xP ≠ (eP2 uP) ^ m := fun m hm ↦ by
      rw [← map_pow] at hm
      have hval : x = (c ^ 3) ^ m := congrArg Subtype.val (eP2.injective hm)
      exact hx_notMemN (hval ▸ pow_mem (pow_mem cN.2 3) m)
    obtain ⟨hq_sq, hq_conj⟩ := quaternionGroup_two_relations_of_ne_pow (eP2 uP) (eP2 xP)
      huP4 huP2 (by simpa using hne_pow 0) (by simpa using hne_pow 1) (hne_pow 2) (hne_pow 3)
    have hx : x ^ 2 = c ^ 6 := by
      have hsub : xP ^ 2 = uP ^ 2 :=
        eP2.injective (by rw [map_pow, map_pow, hq_sq])
      have hval : x ^ 2 = (c ^ 3) ^ 2 := congrArg Subtype.val hsub
      rwa [← pow_mul] at hval
    have hx_u : x * c ^ 3 * x⁻¹ = (c ^ 3)⁻¹ := by
      have hsub : xP * uP * xP⁻¹ = uP⁻¹ :=
        eP2.injective (by rw [map_mul, map_mul, map_inv, map_inv, hq_conj])
      exact congrArg Subtype.val hsub
    have hc3_inv : (c ^ 3)⁻¹ = c ^ 9 :=
      inv_eq_of_mul_eq_one_right
        (by rw [← pow_add, show 3 + 9 = 12 by decide, ← hc_ord, pow_orderOf_eq_one])
    have hconj_mem : x * c * x⁻¹ ∈ Subgroup.zpowers c := hN_eq.symm ▸ hNnorm.conj_mem c cN.2 x
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj_mem
    rw [← zpow_mod_orderOf c k, hc_ord] at hk
    have hk_nonneg : 0 ≤ k % ((12 : ℕ) : ℤ) := Int.emod_nonneg k (by decide)
    have hk_lt : k % ((12 : ℕ) : ℤ) < 12 := Int.emod_lt_of_pos k (by decide)
    obtain ⟨r, hr_eq⟩ := Int.eq_ofNat_of_zero_le hk_nonneg
    have hr_lt : r < 12 := by omega
    have hcr : x * c * x⁻¹ = c ^ r := by rw [← hk, hr_eq, zpow_natCast]
    have hinj := pow_injOn_Iio_orderOf (x := c)
    rw [hc_ord] at hinj
    have hr_mod3 : (3 * r) % 12 = 9 := by
      have hpow3 : c ^ (3 * r) = c ^ 9 := by
        calc c ^ (3 * r) = (c ^ r) ^ 3 := by rw [mul_comm, pow_mul]
          _ = (x * c * x⁻¹) ^ 3 := by rw [hcr]
          _ = x * c ^ 3 * x⁻¹ := by
              simpa only [MulAut.conj_apply] using (map_pow (MulAut.conj x) c 3).symm
          _ = c ^ 9 := by rw [hx_u, hc3_inv]
      rw [← pow_mod_orderOf c (3 * r), hc_ord] at hpow3
      exact hinj (Nat.mod_lt _ (by decide)) (by decide : 9 < 12) hpow3
    have hr_mod_sq : (r * r) % 12 = 1 := by
      have hpow_sq : c ^ (r * r) = c ^ 1 := by
        calc c ^ (r * r) = (c ^ r) ^ r := pow_mul c r r
          _ = (x * c * x⁻¹) ^ r := by rw [hcr]
          _ = x * c ^ r * x⁻¹ := by
              simpa only [MulAut.conj_apply] using (map_pow (MulAut.conj x) c r).symm
          _ = x * (x * c * x⁻¹) * x⁻¹ := by rw [hcr]
          _ = (x ^ 2) * c * (x ^ 2)⁻¹ := by rw [sq, mul_inv_rev]; group
          _ = c ^ 6 * c * (c ^ 6)⁻¹ := by rw [hx]
          _ = c ^ 1 := by rw [((Commute.refl c).pow_left 6).eq, mul_inv_cancel_right, pow_one]
      rw [← pow_mod_orderOf c (r * r), hc_ord] at hpow_sq
      exact hinj (Nat.mod_lt _ (by decide)) (by decide : 1 < 12) hpow_sq
    have hr11 : r = 11 := by
      interval_cases r
      · exact absurd hr_mod3 (by decide)
      · exact absurd hr_mod3 (by decide)
      · exact absurd hr_mod3 (by decide)
      · exact absurd hr_mod_sq (by decide)
      · exact absurd hr_mod3 (by decide)
      · exact absurd hr_mod3 (by decide)
      · exact absurd hr_mod3 (by decide)
      · exfalso
        have hxc4 : x * c ^ 4 * x⁻¹ = c ^ 4 := by
          calc x * c ^ 4 * x⁻¹
              = (x * c * x⁻¹) ^ 4 := by
                  simpa only [MulAut.conj_apply] using map_pow (MulAut.conj x) c 4
            _ = (c ^ 7) ^ 4 := by rw [hcr]
            _ = (c ^ 12) ^ 2 * c ^ 4 := by group
            _ = c ^ 4 := by rw [← hc_ord, pow_orderOf_eq_one, one_pow, one_mul]
        have hcomm4 : Commute (c ^ 4) x := (mul_inv_eq_iff_eq_mul.mp hxc4).symm
        have hc4_ord : orderOf (c ^ 4) = 3 := by
          rw [orderOf_pow, hc_ord]
          decide
        have hc6_ord : orderOf (c ^ 6) = 2 := by
          rw [orderOf_pow, hc_ord]
          decide
        have hx_ord : orderOf x = 4 := by
          refine orderOf_eq_four_of_sq ?_ ?_
          · rw [show x ^ 4 = (x ^ 2) ^ 2 by group, hx, ← pow_mul, show 6 * 2 = 12 by decide,
              ← hc_ord, pow_orderOf_eq_one]
          · rw [hx]
            intro h1
            rw [h1, orderOf_one] at hc6_ord
            omega
        have hcop4 : (orderOf (c ^ 4)).Coprime (orderOf x) := by
          rw [hc4_ord, hx_ord]
          decide
        have hprod_ord : orderOf (c ^ 4 * x) = 12 := by
          rw [orderOf_mul_eq_mul_of_commute_of_coprime hcomm4 hcop4, hc4_ord, hx_ord]
        let K : Subgroup G := Subgroup.zpowers (c ^ 4 * x)
        have hK12 : Nat.card K = 12 := by rw [Nat.card_zpowers, hprod_ord]
        have hKN : K = N :=
          eq_of_isCyclic_of_cyclicSubgroupCount_eq_one (hK12.trans hN.symm)
            (by rw [hK12]; exact hcnt12)
        have hmemN : c ^ 4 * x ∈ N := hKN ▸ Subgroup.mem_zpowers _
        have hxN : x ∈ N := by
          have hmul := N.mul_mem (N.inv_mem (pow_mem cN.2 4)) hmemN
          simpa [c, mul_assoc] using hmul
        exact hx_notMemN hxN
      · exact absurd hr_mod3 (by decide)
      · exact absurd hr_mod_sq (by decide)
      · exact absurd hr_mod3 (by decide)
      · rfl
    have hc_inv : c⁻¹ = c ^ 11 :=
      inv_eq_of_mul_eq_one_right
        (by rw [← pow_succ', show 11 + 1 = 12 by decide, ← hc_ord, pow_orderOf_eq_one])
    have hconj : x * c * x⁻¹ = c⁻¹ := by rw [hcr, hr11, hc_inv]
    have hgen : Subgroup.closure ({c, x} : Set G) = ⊤ := by
      let L : Subgroup G := Subgroup.closure ({c, x} : Set G)
      have hNL : N ≤ L :=
        hN_eq ▸ Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
      have hNL_lt : N < L := lt_of_le_of_ne hNL fun heq ↦
        hx_notMemN (heq ▸ Subgroup.subset_closure (by simp))
      have hltL : 12 < Nat.card L := by
        rw [← hN]
        exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hNL))
          fun heq ↦ hNL_lt.ne (Subgroup.eq_of_le_of_card_ge hNL heq.ge)
      have hdvd24 : Nat.card L ∣ 24 := hcard24 ▸ Subgroup.card_subgroup_dvd_card L
      have hle24 : Nat.card L ≤ 24 := Nat.le_of_dvd (by decide) hdvd24
      have hL24 : Nat.card L = 24 := by
        interval_cases hL : Nat.card L <;> first | exact absurd hdvd24 (by decide) | rfl
      exact Subgroup.eq_top_of_card_eq L (hL24.trans hcard24.symm)
    let eQ6 : QuaternionGroup 6 ≃* G :=
      QuaternionGroup.liftMulEquiv hc_ord hx hconj hx_notMem hgen
    exact ⟨⟨3, Or.inr rfl, ha_eq3 ▸ hcard⟩,
      Or.inr ⟨eQ6.symm.trans quaternionGroupSixMulEquiv⟩⟩

/-- In a finite group $G$ satisfying property $(P)$, a cyclic subgroup $N$ of order $8$ forces
$|G| \in \{2^3, 2^4\}$ and $G \simeq^* C_8$ or $Q_{16}$, while a cyclic subgroup $N$ of order $12$
forces $|G| \in \{2^2 \cdot 3, 2^3 \cdot 3\}$ and $G \simeq^* C_{12}$ or
$\mathbb{Z}_3 \rtimes Q_8$. -/
theorem lemma2 {G : Type*} [Group G] [Finite G] (hP : PropertyP G) :
    (∀ N : Subgroup G, IsCyclic N → Nat.card N = 8 →
      (∃ k : ℕ, (k = 3 ∨ k = 4) ∧ Nat.card G = 2 ^ k) ∧
        (Nonempty (G ≃* Multiplicative (ZMod 8)) ∨ Nonempty (G ≃* QuaternionGroup 4))) ∧
    (∀ N : Subgroup G, IsCyclic N → Nat.card N = 12 →
      (∃ a : ℕ, (a = 2 ∨ a = 3) ∧ Nat.card G = 2 ^ a * 3) ∧
        (Nonempty (G ≃* Multiplicative (ZMod 12)) ∨ Nonempty (G ≃* Z3SemidirectQ8))) :=
  ⟨fun N _ hN ↦ lemma2_part_one hP N hN, fun N _ hN ↦ lemma2_part_two hP N hN⟩

end LemmaTwoSection

/-! ### 4. Main Classification for $|C(G)| = |G| / 2$ and $\mathcal{O}_2(G) = 1$ -/

section MainClassification

/-- A finite group $G$ satisfies $2 |C(G)| = |G|$ and $\mathcal{O}_2(G) = 1$ if and only if $G$ is
isomorphic to $C_8$, $C_{12}$, $Q_{16}$, or $\mathbb{Z}_3 \rtimes Q_8$. -/
theorem half_card_and_numInvolutions_eq_one_iff {G : Type*} [Group G] [Finite G] :
    (2 * Group.numCyclicSubgroups G = Nat.card G ∧ Group.numInvolutions G = 1) ↔
      Nonempty (G ≃* Multiplicative (ZMod 8)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 12)) ∨
        Nonempty (G ≃* QuaternionGroup 4) ∨
        Nonempty (G ≃* Z3SemidirectQ8) := by
  constructor
  · intro h
    have hP : PropertyP G := (propertyP_iff G).mpr h
    have h4 := hP.2.1
    have hc10 : Group.cyclicSubgroupCount G 10 = 0 := by
      by_contra hne
      obtain ⟨N, hNcyc, hN10⟩ :=
        exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (Nat.pos_of_ne_zero hne)
      exact (lemma1 hP).1 ⟨N, hNcyc, hN10⟩
    have hc5 : Group.cyclicSubgroupCount G 5 = 0 := by
      by_contra hne
      obtain ⟨N, hNcyc, hN5⟩ :=
        exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (Nat.pos_of_ne_zero hne)
      exact (lemma1 hP).2.1 ⟨N, hNcyc, hN5⟩
    have h8_or_12 : 0 < Group.cyclicSubgroupCount G 8 ∨ 0 < Group.cyclicSubgroupCount G 12 := by
      omega
    rcases h8_or_12 with h8 | h12
    · obtain ⟨N, _, hN8⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos h8
      rcases (lemma2_part_one hP N hN8).2 with hZ8 | hQ16
      · exact Or.inl hZ8
      · exact Or.inr (Or.inr (Or.inl hQ16))
    · obtain ⟨N, _, hN12⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos h12
      rcases (lemma2_part_two hP N hN12).2 with hZ12 | hZ3Q8
      · exact Or.inr (Or.inl hZ12)
      · exact Or.inr (Or.inr (Or.inr hZ3Q8))
  · intro h
    rcases h with h1 | h2 | h3 | h4
    · obtain ⟨e⟩ := h1
      rw [e.numCyclicSubgroups_eq, e.numInvolutions_eq, Nat.card_congr e.toEquiv,
        Group.numCyclicSubgroups_multiplicative_zmod_eight,
        Group.numInvolutions_multiplicative_zmod 8, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod]
      decide
    · obtain ⟨e⟩ := h2
      rw [e.numCyclicSubgroups_eq, e.numInvolutions_eq, Nat.card_congr e.toEquiv,
        Group.numCyclicSubgroups_multiplicative_zmod, ArithmeticFunction.sigma_zero_apply,
        Group.numInvolutions_multiplicative_zmod 12, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod]
      decide
    · obtain ⟨e⟩ := h3
      rw [e.numCyclicSubgroups_eq, e.numInvolutions_eq, Nat.card_congr e.toEquiv,
        Group.numCyclicSubgroups_quaternionGroup_four, QuaternionGroup.numInvolutions_eq 4,
        QuaternionGroup.nat_card 4]
      decide
    · obtain ⟨e⟩ := h4
      rw [e.numCyclicSubgroups_eq, e.numInvolutions_eq, Nat.card_congr e.toEquiv,
        numCyclicSubgroups_z3SemidirectQ8, numInvolutions_z3SemidirectQ8, natCard_z3SemidirectQ8]
      decide

/-- For a finite group $G$ satisfying $2 |C(G)| = |G|$, $\mathcal{O}_2(G) = 1$ if and only if $G$
is isomorphic to $C_8$, $C_{12}$, $Q_{16}$, or $\mathbb{Z}_3 \rtimes Q_8$. -/
theorem theorem_mainresult_2_part_one {G : Type*} [Group G] [Finite G]
    (hC : 2 * Group.numCyclicSubgroups G = Nat.card G) :
    Group.numInvolutions G = 1 ↔
      Nonempty (G ≃* Multiplicative (ZMod 8)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 12)) ∨
        Nonempty (G ≃* QuaternionGroup 4) ∨
        Nonempty (G ≃* Z3SemidirectQ8) :=
  ⟨fun hinv ↦ half_card_and_numInvolutions_eq_one_iff.mp ⟨hC, hinv⟩,
   fun h ↦ (half_card_and_numInvolutions_eq_one_iff.mpr h).2⟩

/-- Rational-division form of `theorem_mainresult_2_part_one`: for a finite group $G$ satisfying
$|C(G)| = |G| / 2$ in $\mathbb{Q}$, $\mathcal{O}_2(G) = 1$ if and only if $G$ is isomorphic to
$C_8$, $C_{12}$, $Q_{16}$, or $\mathbb{Z}_3 \rtimes Q_8$. -/
theorem theorem_mainresult_2_part_one_rat {G : Type*} [Group G] [Finite G]
    (hC : (Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2) :
    Group.numInvolutions G = 1 ↔
      Nonempty (G ≃* Multiplicative (ZMod 8)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 12)) ∨
        Nonempty (G ≃* QuaternionGroup 4) ∨
        Nonempty (G ≃* Z3SemidirectQ8) := by
  refine theorem_mainresult_2_part_one ?_
  exact_mod_cast (by linarith : 2 * (Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ))

/-- Non-vacuity witness: $C_8 = \mathrm{Multiplicative}(\mathbb{Z}/8\mathbb{Z})$ satisfies
`PropertyP`. -/
theorem propertyP_zmod8 : PropertyP (Multiplicative (ZMod 8)) :=
  (propertyP_iff (Multiplicative (ZMod 8))).mpr
    (half_card_and_numInvolutions_eq_one_iff.mpr (Or.inl ⟨MulEquiv.refl _⟩))

end MainClassification

end Papers.arxiv_2506_21163

end
