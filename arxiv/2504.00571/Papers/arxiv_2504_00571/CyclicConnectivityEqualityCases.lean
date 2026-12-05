module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ramesh Prasad Panda, "On finite groups whose power graphs satisfy certain connectivity
conditions", arXiv:2504.00571 (v1), https://arxiv.org/abs/2504.00571v1. Original paper copyright
(c) 2025 Ramesh Prasad Panda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See Papers/arxiv_2504_00571/README.md.
-/

public import Papers.arxiv_2504_00571.CyclicCutsets

import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necessary Conditions and Counterexample Families for Connectivity Equality in Cyclic Power Graphs

This module formalizes the exact vertex connectivity and cyclic vertex connectivity for cyclic
groups of order $4p$ ($p \ge 5$ prime), Lemma 2.9, and the omitted family $n = 6 p^k$ ($p \ge 5$
prime, $k \ge 1$) with its concrete counterexample $C_{30}$ refuting the literal statement of
Theorem 2.10 in Section 2.1 of Ramesh Prasad Panda, *"On finite groups whose power graphs satisfy
certain connectivity conditions"* (`arXiv:2504.00571v1`).

## Main declarations

- **Exact connectivity for $n = 4p$ and Lemma 2.9**:
  `vertexConnectivity_powerGraph_four_mul_prime`,
  `cyclicVertexConnectivity_powerGraph_four_mul_prime`,
  `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_four_mul_odd_prime`,
  `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_isPrimePow`,
  `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_lem3`.
- **Missing family $n = 6 p^k$ ($p \ge 5$ prime, $k \ge 1$) and $C_{30}$ counterexample**:
  `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_six_mul_prime_pow`,
  `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_zmod_thirty`,
  `not_literal_cyclic_connectivity_equality_zmod_thirty`.

## Source correspondence

- `main.tex` (`arXiv:2504.00571v1`):
  - Section 2.1, Lemma 2.9 (`\label{lem3}`, lines 344–377):
    `vertexConnectivity_powerGraph_four_mul_prime`,
    `cyclicVertexConnectivity_powerGraph_four_mul_prime`,
    `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_four_mul_odd_prime`,
    `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_isPrimePow`,
    `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_lem3`.
  - Section 2.1, Theorem 2.10 (lines 381–574, Case 4 refutation):
    `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_six_mul_prime_pow`,
    `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_zmod_thirty`,
    `not_literal_cyclic_connectivity_equality_zmod_thirty`.

## Formalization notes

- In `arXiv:2504.00571v1`, Section 2.1, Theorem 2.10 (`main.tex`, lines 381–574) omits the
  infinite family $n = 6 p^k$ ($p \ge 5$ prime, $k \ge 1$) because Case 4 (`main.tex`, line 546)
  assumes $(2^{\alpha_1} - 1)(3^{\alpha_2} - 1) - \phi(2^{\alpha_1} 3^{\alpha_2}) > 0$, which
  fails when $\alpha_1 = \alpha_2 = 1$. Every cyclic group of order $6 p^k$ ($p \ge 5$ prime,
  $k \ge 1$) satisfies $\kappa(\mathcal{P}(C_n)) \neq c\kappa(\mathcal{P}(C_n))$
  (`vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_six_mul_prime_pow`), giving a
  concrete counterexample at $n = 30$
  (`not_literal_cyclic_connectivity_equality_zmod_thirty`). All proofs use only standard Lean
  axioms.
-/

public section

namespace Papers.arxiv_2504_00571

open Group

/-! ### 1. Arithmetic and Counting Helpers -/

section Helpers

private lemma natCard_multiplicative_zmod {n : ℕ} [NeZero n] :
    Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]

private lemma finite_multiplicative_zmod (n : ℕ) [NeZero n] :
    Finite (Multiplicative (ZMod n)) :=
  Finite.of_equiv (ZMod n) Multiplicative.ofAdd

private lemma isCyclic_multiplicative_zmod (n : ℕ) [NeZero n] :
    IsCyclic (Multiplicative (ZMod n)) := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨Multiplicative.ofAdd (1 : ZMod n), (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_⟩
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨(Multiplicative.toAdd x).val, ?_⟩
  change Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℤ) • (1 : ZMod n)) = x
  simp

private lemma reachable_induce_of_orderOf_dvd {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {S : Set G} {a b : (Sᶜ : Set G)} (hdvd : orderOf a.1 ∣ orderOf b.1) :
    ((powerGraph G).induce Sᶜ).Reachable a b := by
  rcases eq_or_ne a b with rfl | hne
  · exact .rfl
  · exact SimpleGraph.Adj.reachable (powerGraph_adj.mpr ⟨Subtype.coe_ne_coe.mpr hne,
      Or.inl (mem_zpowers_iff_orderOf_dvd.mpr hdvd)⟩)

private lemma ncard_biUnion_finset {ι α : Type*} [Finite α] (s : Finset ι) (f : ι → Set α)
    (hdisj : (s : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hunion : (⋃ i ∈ insert a t, f i) = f a ∪ ⋃ i ∈ t, f i := by ext x; simp
    have hdisj_at : Disjoint (f a) (⋃ i ∈ t, f i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hit ↦
        hdisj (by simp) (by simp [hit]) (fun h ↦ hat (h ▸ hit))
    rw [hunion, Set.ncard_union_eq hdisj_at, Finset.sum_insert hat,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t)))]

private lemma prime_factorization_ne {p r : ℕ} (hp : p.Prime) (hrp : r ≠ p) :
    p.factorization r = 0 := by
  rw [← Finsupp.notMem_support_iff, Nat.support_factorization, hp.primeFactors,
    Finset.mem_singleton]
  exact hrp

private lemma sum_range_totient_prime_pow {p k : ℕ} (hp : p.Prime) :
    ∑ j ∈ Finset.range (k + 1), (p ^ j).totient = p ^ k := by
  rw [← Nat.sum_divisors_prime_pow hp, Nat.sum_totient]

private lemma sum_range_totient_prime_pow_of_pos {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    ∑ j ∈ Finset.range α, (p ^ j).totient = p ^ (α - 1) := by
  conv_lhs => rw [show α = (α - 1) + 1 by omega]
  exact sum_range_totient_prime_pow hp

private lemma sum_Icc_one_totient_prime_pow {p j : ℕ} (hp : p.Prime) :
    ∑ i ∈ Finset.Icc 1 j, (p ^ i).totient = p ^ j - 1 := by
  have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 j) :=
    Finset.disjoint_singleton_left.mpr (by simp)
  have hunion : ({0} : Finset ℕ) ∪ Finset.Icc 1 j = Finset.range (j + 1) := by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc, Finset.mem_range]
    omega
  have hsum : (∑ i ∈ ({0} : Finset ℕ), (p ^ i).totient) +
      ∑ i ∈ Finset.Icc 1 j, (p ^ i).totient = ∑ i ∈ Finset.range (j + 1), (p ^ i).totient := by
    rw [← Finset.sum_union hdisj, hunion]
  rw [Finset.sum_singleton, pow_zero, Nat.totient_one, sum_range_totient_prime_pow hp] at hsum
  omega

private lemma sum_Ioo_totient_prime_pow {p j₀ α : ℕ} (hp : p.Prime) (hj₀ : j₀ < α) :
    ∑ j ∈ Finset.Ioo j₀ α, (p ^ j).totient = p ^ (α - 1) - p ^ j₀ := by
  have hdisj : Disjoint (Finset.range (j₀ + 1)) (Finset.Ioo j₀ α) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [Finset.mem_range] at hx₁; rw [Finset.mem_Ioo] at hx₂; omega
  have hunion : Finset.range (j₀ + 1) ∪ Finset.Ioo j₀ α = Finset.range α := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioo]; omega
  have hsum : (∑ j ∈ Finset.range (j₀ + 1), (p ^ j).totient) +
      ∑ j ∈ Finset.Ioo j₀ α, (p ^ j).totient = ∑ j ∈ Finset.range α, (p ^ j).totient := by
    rw [← Finset.sum_union hdisj, hunion]
  rw [sum_range_totient_prime_pow hp, sum_range_totient_prime_pow_of_pos hp (by omega)] at hsum
  omega

end Helpers

/-! ### 2. Exact Connectivity for `n = 4p` and Lemma 2.9 -/

section FourMulPrimeAndLemma29

variable {G : Type*} [Group G] [Finite G] [IsCyclic G]

private lemma dvd_four_mul_prime_cases {p d : ℕ} (hp : p.Prime) (hd : d ∣ 4 * p) :
    d = 1 ∨ d = 2 ∨ d = 4 ∨ d = p ∨ d = 2 * p ∨ d = 4 * p := by
  have hd_eq : 4 * p = 2 ^ 2 * p ^ 1 := by ring
  rw [hd_eq] at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
  interval_cases i <;> interval_cases j <;> simp

/-- For a finite cyclic group `G` of order `4 * p` with prime `p ≥ 5`, the vertex connectivity of
`Group.powerGraph G` equals `(4 * p).totient + 2`. -/
theorem vertexConnectivity_powerGraph_four_mul_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcard : Nat.card G = 4 * p) :
    (powerGraph G).vertexConnectivity = ((4 * p).totient + 2 : ℕ) := by
  have hp2 : p ≠ 2 := by omega
  have hcard' : Nat.card G = 2 ^ 2 * p ^ 1 := by rw [hcard]; ring
  have h := vertexConnectivity_powerGraph_of_two_primes (G := G) Nat.prime_two hp hp2.symm
    (by decide) (by decide) hcard'
  simpa [hcard] using h

/-- For a finite cyclic group `G` of order `4 * p` with prime `p ≥ 5`, the cyclic vertex
connectivity of `Group.powerGraph G` equals `(4 * p).totient + p`. -/
theorem cyclicVertexConnectivity_powerGraph_four_mul_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcard : Nat.card G = 4 * p) :
    (powerGraph G).cyclicVertexConnectivity = ((4 * p).totient + p : ℕ) := by
  have hp2 : p ≠ 2 := by omega
  let A : Set G := orderSet G 4 ∪ orderSet G 2
  let B : Set G := orderSet G p
  let S₀ : Set G := orderSet G (4 * p) ∪ orderSet G 1 ∪ orderSet G (2 * p)
  have hS₀_eq : S₀ = (A ∪ B)ᶜ := by
    ext x
    simp only [S₀, A, B, Set.mem_compl_iff, Set.mem_union, mem_orderSet_iff, not_or]
    have hcases := dvd_four_mul_prime_cases hp (hcard ▸ orderOf_dvd_natCard x)
    rcases hcases with h | h | h | h | h | h <;> rw [h] <;> omega
  have hA_clique : (powerGraph G).IsClique A := by
    intro u hu v hv huv
    rcases hu with hu4 | hu2 <;> rcases hv with hv4 | hv2
    · exact isClique_powerGraph_orderSet 4 hu4 hv4 huv
    · exact (powerGraph_adj_of_mem_orderSet_of_dvd (by decide) (by decide : 2 ∣ 4) hv2 hu4).symm
    · exact powerGraph_adj_of_mem_orderSet_of_dvd (by decide) (by decide : 2 ∣ 4) hu2 hv4
    · exact isClique_powerGraph_orderSet 2 hu2 hv2 huv
  have hB_clique : (powerGraph G).IsClique B := isClique_powerGraph_orderSet p
  have hA_encard : 3 ≤ A.encard := by
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite A),
      Set.ncard_union_eq (disjoint_orderSet_of_ne (by decide : (4 : ℕ) ≠ 2)),
      ncard_orderSet_eq_totient (hcard ▸ dvd_mul_right 4 p),
      ncard_orderSet_eq_totient (hcard ▸ ⟨2 * p, by ring⟩)]
    have h42 : (4 : ℕ).totient + (2 : ℕ).totient = 3 := by decide
    rw [h42]
    rfl
  have hB_encard : 3 ≤ B.encard := by
    rw [encard_orderSet_eq_totient (hcard ▸ dvd_mul_left p 4), Nat.totient_prime hp]
    exact_mod_cast (show 3 ≤ p - 1 by omega)
  have hnoedge : ∀ a ∈ A, ∀ b ∈ B, ¬ (powerGraph G).Adj a b := by
    intro a ha b hb hadj
    rcases ha with ha4 | ha2
    · have hne : (4 : ℕ) ≠ p := by omega
      rcases (powerGraph_adj_iff_dvd_of_mem_orderSet ha4 hb hne).mp hadj with h4p | hp4
      · exact hp2 ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp ((by decide : 2 ∣ 4).trans h4p))
      · have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hp4
        omega
    · have hne : (2 : ℕ) ≠ p := by omega
      rcases (powerGraph_adj_iff_dvd_of_mem_orderSet ha2 hb hne).mp hadj with h2p | hp2'
      · exact hp2 ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp h2p)
      · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2'
        omega
  have hS₀_cyc : (powerGraph G).IsCyclicVertexCutset S₀ :=
    hS₀_eq ▸ SimpleGraph.isCyclicVertexCutset_compl_union_of_isClique
      hA_clique hB_clique hA_encard hB_encard hnoedge
  have hS₀_encard : S₀.encard = ((4 * p).totient + p : ℕ) := by
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite S₀)]
    have hd1 : Disjoint (orderSet G (4 * p)) (orderSet G 1) :=
      disjoint_orderSet_of_ne (by omega)
    have hd2 : Disjoint (orderSet G (4 * p) ∪ orderSet G 1) (orderSet G (2 * p)) :=
      Set.disjoint_union_left.mpr
        ⟨disjoint_orderSet_of_ne (by omega), disjoint_orderSet_of_ne (by omega)⟩
    have h2p_tot : (2 * p).totient = p - 1 := by
      rw [Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm),
        Nat.totient_prime Nat.prime_two, Nat.totient_prime hp]
      omega
    rw [Set.ncard_union_eq hd2, Set.ncard_union_eq hd1,
      ncard_orderSet_eq_totient (hcard ▸ dvd_rfl),
      ncard_orderSet_eq_totient (one_dvd _),
      ncard_orderSet_eq_totient (hcard ▸ ⟨2, by ring⟩),
      Nat.totient_one, h2p_tot]
    congr 1
    omega
  apply le_antisymm
  · exact hS₀_cyc.cyclicVertexConnectivity_le.trans_eq hS₀_encard
  · have hsep : (powerGraph G).IsCyclicallySeparable := ⟨S₀, hS₀_cyc⟩
    obtain ⟨X, hX_cyc, hX_card⟩ := SimpleGraph.exists_isCyclicVertexCutset_encard_eq hsep
    rw [← hX_card, ← hS₀_encard]
    refine Set.encard_le_encard ?_
    have hD_sub : orderSet G (4 * p) ∪ orderSet G 1 ⊆ X :=
      hcard ▸ orderSet_card_union_one_subset_of_isVertexCutset hX_cyc.isVertexCutset
    have h2p_sub : orderSet G (2 * p) ⊆ X := by
      rcases SimpleGraph.subset_or_disjoint_of_isMinimumCyclicVertexCutset_of_twin_clique
          (isClique_powerGraph_orderSet (2 * p))
          (fun _ hx _ hy _ hz ↦ powerGraph_adj_iff_of_mem_orderSet hx hy hz)
          hX_cyc hX_card with hsub | hdisj
      · exact hsub
      · exfalso
        obtain ⟨w₀, hw₀⟩ := orderSet_nonempty_of_dvd (G := G) (d := 2 * p) (hcard ▸ ⟨2, by ring⟩)
        have hw₀_notX : w₀ ∉ X := Set.disjoint_left.mp hdisj hw₀
        have hw₀_ord : orderOf w₀ = 2 * p := mem_orderSet_iff.mp hw₀
        let U : Set (Xᶜ : Set G) :=
          {v | ((powerGraph G).induce Xᶜ).Reachable ⟨w₀, hw₀_notX⟩ v}
        have hnotU_ord : ∀ v : (Xᶜ : Set G), v ∉ U → orderOf v.1 = 4 := by
          intro v hv
          have hcases := dvd_four_mul_prime_cases hp (hcard ▸ orderOf_dvd_natCard v.1)
          rcases hcases with h1 | h2 | h4 | hp' | h2p | h4p
          · exact absurd (hD_sub (Or.inr (mem_orderSet_iff.mpr h1))) v.2
          · exact absurd (reachable_induce_of_orderOf_dvd (a := v) (b := ⟨w₀, hw₀_notX⟩)
              (by rw [h2, hw₀_ord]; exact dvd_mul_right 2 p)).symm hv
          · exact h4
          · exact absurd (reachable_induce_of_orderOf_dvd (a := v) (b := ⟨w₀, hw₀_notX⟩)
              (by rw [hp', hw₀_ord]; exact dvd_mul_left p 2)).symm hv
          · exact absurd (reachable_induce_of_orderOf_dvd (a := v) (b := ⟨w₀, hw₀_notX⟩)
              (by rw [h2p, hw₀_ord])).symm hv
          · exact absurd (hD_sub (Or.inl (mem_orderSet_iff.mpr h4p))) v.2
        refine SimpleGraph.not_isCyclicVertexCutset_of_at_most_one_cyclic_set (U := U)
          (fun _ hx _ hy ↦ hx.symm.trans hy) (fun v hv ↦ ?_) hX_cyc
        refine SimpleGraph.not_exists_isCycle_of_encard_le_two ?_
        have hsub_O4 : (Subtype.val : (Xᶜ : Set G) → G) ''
            {u : (Xᶜ : Set G) | ((powerGraph G).induce Xᶜ).Reachable v u} ⊆ orderSet G 4 := by
          rintro _ ⟨u, hvu, rfl⟩
          exact mem_orderSet_iff.mpr (hnotU_ord u fun huU ↦ hv (huU.trans hvu.symm))
        calc ({u : (Xᶜ : Set G) | ((powerGraph G).induce Xᶜ).Reachable v u}).encard
            = ((Subtype.val : (Xᶜ : Set G) → G) ''
                {u : (Xᶜ : Set G) | ((powerGraph G).induce Xᶜ).Reachable v u}).encard :=
              (Subtype.val_injective.encard_image _).symm
          _ ≤ (orderSet G 4).encard := Set.encard_le_encard hsub_O4
          _ = ((4 : ℕ).totient : ℕ∞) := encard_orderSet_eq_totient (hcard ▸ dvd_mul_right 4 p)
          _ = 2 := by decide
    exact Set.union_subset hD_sub h2p_sub

/-- For any odd prime `p` and finite cyclic group `G` of order `4 * p`, the vertex connectivity
and cyclic vertex connectivity of `Group.powerGraph G` are unequal. -/
theorem vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_four_mul_odd_prime {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card G = 4 * p) :
    (powerGraph G).vertexConnectivity ≠ (powerGraph G).cyclicVertexConnectivity := by
  by_cases hp3 : p = 3
  · subst hp3
    refine SimpleGraph.vertexConnectivity_ne_cyclicVertexConnectivity_of_not_isCyclicallySeparable
      ?_
    rw [isCyclicallySeparable_powerGraph_iff_of_isCyclic']
    omega
  · have hp5 : 5 ≤ p := by
      have := hp.two_le
      have hp4 : p ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp (by decide)
      omega
    rw [vertexConnectivity_powerGraph_four_mul_prime hp hp5 hcard,
      cyclicVertexConnectivity_powerGraph_four_mul_prime hp hp5 hcard]
    intro heq
    have hnat : (4 * p).totient + 2 = (4 * p).totient + p := by exact_mod_cast heq
    omega

/-- If a finite cyclic group `G` has prime-power order, then `Group.powerGraph G` has unequal
vertex connectivity and cyclic vertex connectivity. -/
theorem vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_isPrimePow
    (hpp : IsPrimePow (Nat.card G)) :
    (powerGraph G).vertexConnectivity ≠ (powerGraph G).cyclicVertexConnectivity := by
  refine SimpleGraph.vertexConnectivity_ne_cyclicVertexConnectivity_of_not_isCyclicallySeparable ?_
  rw [isCyclicallySeparable_powerGraph_iff_of_isCyclic']
  rintro ⟨h2, -, -⟩
  obtain ⟨p, k, hp_prime, hk, hcard⟩ := hpp
  rw [← hcard, Nat.primeFactors_pow _ hk.ne', (Nat.prime_iff.mpr hp_prime).primeFactors,
    Finset.card_singleton] at h2
  omega

/-- If a finite cyclic group `G` has order `n` with fewer than two distinct prime factors, or
`n = p₁ * p₂` for primes `p₁ < p₂` with `p₁ ≤ 3`, or `n = 4 * p` for an odd prime `p`, then the
vertex connectivity and cyclic vertex connectivity of `Group.powerGraph G` are unequal. -/
theorem vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_lem3
    (h : (Nat.card G).primeFactors.card < 2 ∨
      (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ ≤ 3 ∧ Nat.card G = p₁ * p₂) ∨
      (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ Nat.card G = 4 * p)) :
    (powerGraph G).vertexConnectivity ≠ (powerGraph G).cyclicVertexConnectivity := by
  rcases h with hlt | ⟨p₁, p₂, hp₁, hp₂, hlt, hle3, hcard⟩ | ⟨p, hp, hp2, hcard⟩
  · refine SimpleGraph.vertexConnectivity_ne_cyclicVertexConnectivity_of_not_isCyclicallySeparable
      ?_
    rw [isCyclicallySeparable_powerGraph_iff_of_isCyclic']
    omega
  · refine SimpleGraph.vertexConnectivity_ne_cyclicVertexConnectivity_of_not_isCyclicallySeparable
      ?_
    rw [isCyclicallySeparable_powerGraph_iff_of_isCyclic']
    rintro ⟨-, hno, -⟩
    exact hno p₁ p₂ hp₁ hp₂ hlt hle3 hcard
  · exact vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_four_mul_odd_prime
      hp hp2 hcard

end FourMulPrimeAndLemma29

/-! ### 3. Exceptional Family `n = 6 * p ^ k` and Concrete `C_30` Witness -/

section SixMulPrimePow

private lemma factorization_six_mul_prime_pow_two {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (6 * p ^ k).factorization 2 = 1 := by
  have h6 : (6 : ℕ) = 2 * 3 := by decide
  rw [Nat.factorization_mul (by decide) (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply,
    h6, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.prime_two.factorization_self, prime_factorization_ne Nat.prime_three (by decide),
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    prime_factorization_ne hp (by omega)]
  simp

private lemma factorization_six_mul_prime_pow_three {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (6 * p ^ k).factorization 3 = 1 := by
  have h6 : (6 : ℕ) = 2 * 3 := by decide
  rw [Nat.factorization_mul (by decide) (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply,
    h6, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    prime_factorization_ne Nat.prime_two (by decide), Nat.prime_three.factorization_self,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    prime_factorization_ne hp (by omega)]
  simp

private lemma dvd_six_mul_prime_pow_cases {p k d : ℕ} (hp : p.Prime)
    (hd : d ∣ 6 * p ^ k) :
    d ∣ 2 * p ^ k ∨ d ∣ 3 * p ^ k ∨ ∃ j ≤ k, d = 6 * p ^ j := by
  by_cases h2d : 2 ∣ d
  · by_cases h3d : 3 ∣ d
    · have h6d : 6 ∣ d := (by decide : (2 : ℕ).Coprime 3).mul_dvd_of_dvd_of_dvd h2d h3d
      obtain ⟨t, rfl⟩ := h6d
      have ht : t ∣ p ^ k := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 6) hd
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp ht
      exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
    · left
      have hcop : d.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3d).symm
      exact hcop.dvd_of_dvd_mul_left (show d ∣ 3 * (2 * p ^ k) by ring_nf at hd ⊢; exact hd)
  · right; left
    have hcop : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm
    exact hcop.dvd_of_dvd_mul_left (show d ∣ 2 * (3 * p ^ k) by ring_nf at hd ⊢; exact hd)

/-- For every prime `p ≥ 5` and exponent `k ≥ 1`, any finite cyclic group `G` of order `6 * p ^ k`
satisfies `(Group.powerGraph G).vertexConnectivity ≠ (Group.powerGraph G).cyclicVertexConnectivity`:
every cyclic vertex cutset has cardinality strictly greater than the vertex cutset `N([x])` for an
element `x` of order `6`. -/
theorem vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_six_mul_prime_pow
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {p k : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 1 ≤ k) (hcard : Nat.card G = 6 * p ^ k) :
    (powerGraph G).vertexConnectivity ≠ (powerGraph G).cyclicVertexConnectivity := by
  classical
  by_cases hsep : (powerGraph G).IsCyclicallySeparable
  · intro heq
    have hcop6 : (6 : ℕ).Coprime (p ^ k) :=
      ((by decide : 6 = 2 * 3) ▸
        ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_left
          ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))).pow_right k
    have hcop2 : ∀ i : ℕ, (2 : ℕ).Coprime (p ^ i) := fun i ↦
      ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_right i
    have hcop3 : ∀ i : ℕ, (3 : ℕ).Coprime (p ^ i) := fun i ↦
      ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)).pow_right i
    have hpk_ge5 : 5 ≤ p ^ k := by
      calc 5 ≤ p := hp5
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    have hpk_pred : p ^ (k - 1) * p = p ^ k := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    have hne6 : Nat.card G ≠ 6 := by rw [hcard]; omega
    obtain ⟨x₆, hx₆⟩ := orderSet_nonempty_of_dvd (G := G) (hcard ▸ dvd_mul_right 6 (p ^ k))
    have hx₆_ord : orderOf x₆ = 6 := mem_orderSet_iff.mp hx₆
    have hS₆_cut := isVertexCutset_externalNeighborSet_orderOf_six hne6 hx₆_ord
    have hS₆_ncard :
        ((powerGraph G).externalNeighborSet (generatorSet x₆)).ncard = 2 + 2 * p ^ k := by
      rw [ncard_externalNeighborSet_orderOf_six hx₆_ord, hcard,
        factorization_six_mul_prime_pow_two hp hp5, factorization_six_mul_prime_pow_three hp hp5]
      have hdiv : 6 * p ^ k / (2 ^ 1 * 3 ^ 1) = p ^ k := by simp
      rw [hdiv]
      ring
    have hκ_le : (powerGraph G).vertexConnectivity ≤ ((2 + 2 * p ^ k : ℕ) : ℕ∞) := by
      calc (powerGraph G).vertexConnectivity
          ≤ ((powerGraph G).externalNeighborSet (generatorSet x₆)).encard :=
            SimpleGraph.vertexConnectivity_le_encard_of_isVertexCutset hS₆_cut
        _ = ((2 + 2 * p ^ k : ℕ) : ℕ∞) := by
            rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), hS₆_ncard]
    obtain ⟨X, hX_cyc, hX_card⟩ := SimpleGraph.exists_isCyclicVertexCutset_encard_eq hsep
    have hX_ncard_le : X.ncard ≤ 2 + 2 * p ^ k := by
      have h1 : (X.ncard : ℕ∞) ≤ ((2 + 2 * p ^ k : ℕ) : ℕ∞) := by
        rw [Set.Finite.cast_ncard_eq (Set.toFinite X), hX_card, ← heq]
        exact hκ_le
      exact_mod_cast h1
    have hsat : ∀ d : ℕ, orderSet G d ⊆ X ∨ Disjoint (orderSet G d) X := fun d ↦
      SimpleGraph.subset_or_disjoint_of_isMinimumCyclicVertexCutset_of_twin_clique
        (isClique_powerGraph_orderSet d)
        (fun _ hx _ hy _ hz ↦ powerGraph_adj_iff_of_mem_orderSet hx hy hz) hX_cyc hX_card
    let D : Set G := orderSet G (Nat.card G) ∪ orderSet G 1
    have hD_sub : D ⊆ X := orderSet_card_union_one_subset_of_isVertexCutset hX_cyc.isVertexCutset
    have hD_ncard : D.ncard = 2 * (p ^ (k - 1) * (p - 1)) + 1 := by
      rw [Set.ncard_union_eq (disjoint_orderSet_of_ne (by rw [hcard]; omega)),
        ncard_orderSet_eq_totient dvd_rfl, ncard_orderSet_eq_totient (one_dvd _),
        Nat.totient_one, hcard, Nat.totient_mul hcop6, show (6 : ℕ).totient = 2 by decide,
        Nat.totient_prime_pow hp hk]
    let X' : Set G := X \ D
    have hX'_ncard_le : X'.ncard ≤ 2 * p ^ (k - 1) + 1 := by
      have hsub : X'.ncard = X.ncard - D.ncard := Set.ncard_sdiff hD_sub
      have heq_tot : 2 * (p ^ (k - 1) * (p - 1)) + 1 + (2 * p ^ (k - 1) + 1) = 2 + 2 * p ^ k := by
        have hp1 : 1 ≤ p := hp.pos
        zify [hp1]
        have hpk_z : ((p ^ (k - 1) : ℕ) : ℤ) * (p : ℤ) = ((p ^ k : ℕ) : ℤ) := by
          exact_mod_cast hpk_pred
        linarith
      omega
    have hdisj_of_big : ∀ d : ℕ, d ∣ Nat.card G → d ≠ Nat.card G → d ≠ 1 →
        2 * p ^ (k - 1) + 1 < d.totient → Disjoint (orderSet G d) X := by
      intro d hd_dvd hd_ne_n hd_ne_1 hbig
      rcases hsat d with hsub | hdisj
      · exfalso
        have hsubX' : orderSet G d ⊆ X' := fun x hx ↦
          ⟨hsub hx, fun hxD ↦ by
            rcases hxD with hxN | hx1
            · exact hd_ne_n ((mem_orderSet_iff.mp hx).symm.trans (mem_orderSet_iff.mp hxN))
            · exact hd_ne_1 ((mem_orderSet_iff.mp hx).symm.trans (mem_orderSet_iff.mp hx1))⟩
        have hle := Set.ncard_le_ncard hsubX'
        rw [ncard_orderSet_eq_totient hd_dvd] at hle
        omega
      · exact hdisj
    have hpk_pos : 1 ≤ p ^ (k - 1) := pow_pos hp.pos _
    have h4pk : 4 * p ^ (k - 1) ≤ p ^ (k - 1) * (p - 1) := by
      calc 4 * p ^ (k - 1) = p ^ (k - 1) * 4 := mul_comm _ _
        _ ≤ p ^ (k - 1) * (p - 1) := Nat.mul_le_mul_left _ (by omega)
    have hdisj_pk : Disjoint (orderSet G (p ^ k)) X := by
      refine hdisj_of_big (p ^ k) (hcard ▸ dvd_mul_left _ 6) (by rw [hcard]; omega) (by omega) ?_
      rw [Nat.totient_prime_pow hp hk]
      omega
    have hdisj_2pk : Disjoint (orderSet G (2 * p ^ k)) X := by
      refine hdisj_of_big (2 * p ^ k) (hcard ▸ ⟨3, by ring⟩) (by rw [hcard]; omega) (by omega) ?_
      rw [Nat.totient_mul (hcop2 k), Nat.totient_prime Nat.prime_two, Nat.totient_prime_pow hp hk]
      omega
    have hdisj_3pk : Disjoint (orderSet G (3 * p ^ k)) X := by
      refine hdisj_of_big (3 * p ^ k) (hcard ▸ ⟨2, by ring⟩) (by rw [hcard]; omega) (by omega) ?_
      rw [Nat.totient_mul (hcop3 k), Nat.totient_prime Nat.prime_three,
        Nat.totient_prime_pow hp hk]
      omega
    obtain ⟨v₁, hv₁⟩ := orderSet_nonempty_of_dvd (G := G) (hcard ▸ dvd_mul_left (p ^ k) 6)
    obtain ⟨v₂, hv₂⟩ := orderSet_nonempty_of_dvd (G := G) (d := 2 * p ^ k) (hcard ▸ ⟨3, by ring⟩)
    obtain ⟨v₃, hv₃⟩ := orderSet_nonempty_of_dvd (G := G) (d := 3 * p ^ k) (hcard ▸ ⟨2, by ring⟩)
    have hv₁_notX : v₁ ∉ X := Set.disjoint_left.mp hdisj_pk hv₁
    have hv₂_notX : v₂ ∉ X := Set.disjoint_left.mp hdisj_2pk hv₂
    have hv₃_notX : v₃ ∉ X := Set.disjoint_left.mp hdisj_3pk hv₃
    have hv₁₂ : ((powerGraph G).induce Xᶜ).Reachable ⟨v₁, hv₁_notX⟩ ⟨v₂, hv₂_notX⟩ :=
      reachable_induce_of_orderOf_dvd (by
        rw [mem_orderSet_iff.mp hv₁, mem_orderSet_iff.mp hv₂]; exact dvd_mul_left _ 2)
    have hv₁₃ : ((powerGraph G).induce Xᶜ).Reachable ⟨v₁, hv₁_notX⟩ ⟨v₃, hv₃_notX⟩ :=
      reachable_induce_of_orderOf_dvd (by
        rw [mem_orderSet_iff.mp hv₁, mem_orderSet_iff.mp hv₃]; exact dvd_mul_left _ 3)
    have hreach_of_dvd23 : ∀ u : (Xᶜ : Set G),
        orderOf u.1 ∣ 2 * p ^ k ∨ orderOf u.1 ∣ 3 * p ^ k →
          ((powerGraph G).induce Xᶜ).Reachable ⟨v₁, hv₁_notX⟩ u := by
      rintro u (h2u | h3u)
      · exact hv₁₂.trans (reachable_induce_of_orderOf_dvd (a := u) (b := ⟨v₂, hv₂_notX⟩)
          (by rw [mem_orderSet_iff.mp hv₂]; exact h2u)).symm
      · exact hv₁₃.trans (reachable_induce_of_orderOf_dvd (a := u) (b := ⟨v₃, hv₃_notX⟩)
          (by rw [mem_orderSet_iff.mp hv₃]; exact h3u)).symm
    have hreach_six_pow : ∀ j, 1 ≤ j → j < k →
        ∀ u : (Xᶜ : Set G), orderOf u.1 = 6 * p ^ j →
          ((powerGraph G).induce Xᶜ).Reachable ⟨v₁, hv₁_notX⟩ u := by
      by_contra hnot
      push Not at hnot
      set Bad : Finset ℕ := (Finset.Ioo 0 k).filter fun j ↦
        ∃ u : (Xᶜ : Set G), orderOf u.1 = 6 * p ^ j ∧
          ¬ ((powerGraph G).induce Xᶜ).Reachable ⟨v₁, hv₁_notX⟩ u
      have hBad_ne : Bad.Nonempty := by
        obtain ⟨j, hj1, hjk, u, hu_ord, hu_nr⟩ := hnot
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hjk⟩, u, hu_ord, hu_nr⟩⟩
      set j₁ := Bad.max' hBad_ne
      have hj₁_mem := Finset.mem_filter.mp (Finset.max'_mem Bad hBad_ne)
      have hj₁_pos : 1 ≤ j₁ := by have := (Finset.mem_Ioo.mp hj₁_mem.1).1; omega
      have hj₁_lt : j₁ < k := (Finset.mem_Ioo.mp hj₁_mem.1).2
      obtain ⟨z, hz_ord, hz_nr⟩ := hj₁_mem.2
      have hsub_of_bridge : ∀ d : ℕ, d ∣ Nat.card G → d ≠ Nat.card G → d ≠ 1 →
          (d ∣ 2 * p ^ k ∨ d ∣ 3 * p ^ k) → d ∣ 6 * p ^ j₁ → orderSet G d ⊆ X' := by
        intro d hd_dvd hd_ne_n hd_ne_1 hd23 hd6
        rcases hsat d with hsub | hdisj
        · intro x hx
          refine ⟨hsub hx, fun hxD ↦ ?_⟩
          rcases hxD with hxN | hx1
          · exact hd_ne_n ((mem_orderSet_iff.mp hx).symm.trans (mem_orderSet_iff.mp hxN))
          · exact hd_ne_1 ((mem_orderSet_iff.mp hx).symm.trans (mem_orderSet_iff.mp hx1))
        · exfalso
          obtain ⟨u, hu⟩ := orderSet_nonempty_of_dvd (G := G) hd_dvd
          have hu_notX : u ∉ X := Set.disjoint_left.mp hdisj hu
          have hu_ord : orderOf u = d := mem_orderSet_iff.mp hu
          have h1u := hreach_of_dvd23 ⟨u, hu_notX⟩ (hu_ord ▸ hd23)
          have huz : ((powerGraph G).induce Xᶜ).Reachable ⟨u, hu_notX⟩ z :=
            reachable_induce_of_orderOf_dvd (by rw [hu_ord, hz_ord]; exact hd6)
          exact hz_nr (h1u.trans huz)
      have hsub_upper : ∀ i ∈ Finset.Ioo j₁ k, orderSet G (6 * p ^ i) ⊆ X' := by
        intro i hi
        have hij₁ : j₁ < i := (Finset.mem_Ioo.mp hi).1
        have hik : i < k := (Finset.mem_Ioo.mp hi).2
        have hd_dvd : 6 * p ^ i ∣ Nat.card G :=
          hcard ▸ Nat.mul_dvd_mul_left 6 (Nat.pow_dvd_pow p (le_of_lt hik))
        rcases hsat (6 * p ^ i) with hsub | hdisj
        · intro x hx
          refine ⟨hsub hx, fun hxD ↦ ?_⟩
          rcases hxD with hxN | hx1
          · have heq' : 6 * p ^ i = 6 * p ^ k :=
              (mem_orderSet_iff.mp hx).symm.trans ((mem_orderSet_iff.mp hxN).trans hcard)
            exact absurd (Nat.pow_right_injective hp.two_le
              (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) heq')) (by omega)
          · have heq' : 6 * p ^ i = 1 :=
              (mem_orderSet_iff.mp hx).symm.trans (mem_orderSet_iff.mp hx1)
            have hge : 6 ≤ 6 * p ^ i := Nat.le_mul_of_pos_right 6 (pow_pos hp.pos _)
            omega
        · exfalso
          obtain ⟨u, hu⟩ := orderSet_nonempty_of_dvd (G := G) hd_dvd
          have hu_notX : u ∉ X := Set.disjoint_left.mp hdisj hu
          have hu_ord : orderOf u = 6 * p ^ i := mem_orderSet_iff.mp hu
          have hi_notBad : i ∉ Bad := fun hiB ↦
            not_le_of_gt hij₁ (Finset.le_max' Bad i hiB)
          have h1u : ((powerGraph G).induce Xᶜ).Reachable ⟨v₁, hv₁_notX⟩ ⟨u, hu_notX⟩ := by
            by_contra hnr
            exact hi_notBad (Finset.mem_filter.mpr
              ⟨Finset.mem_Ioo.mpr ⟨by omega, hik⟩, ⟨u, hu_notX⟩, hu_ord, hnr⟩)
          have hzu : ((powerGraph G).induce Xᶜ).Reachable z ⟨u, hu_notX⟩ :=
            reachable_induce_of_orderOf_dvd (by
              rw [hz_ord, hu_ord]; exact Nat.mul_dvd_mul_left 6 (Nat.pow_dvd_pow p (le_of_lt hij₁)))
          exact hz_nr (h1u.trans hzu.symm)
      let F₀ : Finset ℕ := {2, 3}
      let F₁ : Finset ℕ := (Finset.Icc 1 j₁).image (fun i ↦ p ^ i)
      let F₂ : Finset ℕ := (Finset.Icc 1 j₁).image (fun i ↦ 2 * p ^ i)
      let F₃ : Finset ℕ := (Finset.Icc 1 j₁).image (fun i ↦ 3 * p ^ i)
      let F₆ : Finset ℕ := (Finset.Ioo j₁ k).image (fun i ↦ 6 * p ^ i)
      let F : Finset ℕ := F₀ ∪ F₁ ∪ F₂ ∪ F₃ ∪ F₆
      have hF_sub : (⋃ d ∈ F, orderSet G d) ⊆ X' := by
        refine Set.iUnion₂_subset fun d hd ↦ ?_
        simp only [F, F₀, F₁, F₂, F₃, F₆, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ioo] at hd
        rcases hd with ((((rfl | rfl) | ⟨i, ⟨hi1, hij⟩, rfl⟩) | ⟨i, ⟨hi1, hij⟩, rfl⟩) |
            ⟨i, ⟨hi1, hij⟩, rfl⟩) | ⟨i, ⟨hij, hik⟩, rfl⟩
        · exact hsub_of_bridge 2 (hcard ▸ ⟨3 * p ^ k, by ring⟩) (by rw [hcard]; omega) (by decide)
            (Or.inl (dvd_mul_right 2 _)) ⟨3 * p ^ j₁, by ring⟩
        · exact hsub_of_bridge 3 (hcard ▸ ⟨2 * p ^ k, by ring⟩) (by rw [hcard]; omega) (by decide)
            (Or.inr (dvd_mul_right 3 _)) ⟨2 * p ^ j₁, by ring⟩
        · have hpi_ge5 : 5 ≤ p ^ i := by
            calc 5 ≤ p := hp5
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi1
          have hpi_lt : p ^ i < 6 * p ^ k := by
            have := Nat.pow_le_pow_right hp.pos (show i ≤ k by omega)
            omega
          exact hsub_of_bridge (p ^ i)
            (hcard ▸ dvd_trans (Nat.pow_dvd_pow p (by omega)) (dvd_mul_left _ 6))
            (by rw [hcard]; omega) (by omega)
            (Or.inl (dvd_trans (Nat.pow_dvd_pow p (by omega)) (dvd_mul_left _ 2)))
            (dvd_trans (Nat.pow_dvd_pow p hij) (dvd_mul_left _ 6))
        · have hpi_pos : 1 ≤ p ^ i := pow_pos hp.pos _
          have hpi_le : p ^ i ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
          exact hsub_of_bridge (2 * p ^ i)
            (hcard ▸ dvd_trans (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p (show i ≤ k by omega)))
              ⟨3, by ring⟩)
            (by rw [hcard]; omega) (by omega)
            (Or.inl (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p (show i ≤ k by omega))))
            (dvd_trans (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p hij)) ⟨3, by ring⟩)
        · have hpi_pos : 1 ≤ p ^ i := pow_pos hp.pos _
          have hpi_le : p ^ i ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
          exact hsub_of_bridge (3 * p ^ i)
            (hcard ▸ dvd_trans (Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow p (show i ≤ k by omega)))
              ⟨2, by ring⟩)
            (by rw [hcard]; omega) (by omega)
            (Or.inr (Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow p (show i ≤ k by omega))))
            (dvd_trans (Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow p hij)) ⟨2, by ring⟩)
        · exact hsub_upper i (Finset.mem_Ioo.mpr ⟨hij, hik⟩)
      have hF_dvd : ∀ d ∈ F, d ∣ Nat.card G := by
        intro d hd
        simp only [F, F₀, F₁, F₂, F₃, F₆, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ioo] at hd
        rcases hd with ((((rfl | rfl) | ⟨i, ⟨-, hij⟩, rfl⟩) | ⟨i, ⟨-, hij⟩, rfl⟩) |
            ⟨i, ⟨-, hij⟩, rfl⟩) | ⟨i, ⟨-, hik⟩, rfl⟩
        · exact hcard ▸ ⟨3 * p ^ k, by ring⟩
        · exact hcard ▸ ⟨2 * p ^ k, by ring⟩
        · exact hcard ▸ dvd_trans (Nat.pow_dvd_pow p (show i ≤ k by omega)) (dvd_mul_left _ 6)
        · exact hcard ▸ dvd_trans
            (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p (show i ≤ k by omega))) ⟨3, by ring⟩
        · exact hcard ▸ dvd_trans
            (Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow p (show i ≤ k by omega))) ⟨2, by ring⟩
        · exact hcard ▸ Nat.mul_dvd_mul_left 6 (Nat.pow_dvd_pow p (le_of_lt hik))
      have hF_ncard : (⋃ d ∈ F, orderSet G d).ncard = ∑ d ∈ F, d.totient := by
        rw [ncard_biUnion_finset _ _ (fun a _ b _ hab ↦ disjoint_orderSet_of_ne hab)]
        exact Finset.sum_congr rfl fun d hd ↦ ncard_orderSet_eq_totient (hF_dvd d hd)
      have h2_ndvd_p : ∀ i, ¬ 2 ∣ p ^ i := fun i h ↦
        (by omega : p ≠ 2) ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp (Nat.prime_two.dvd_of_dvd_pow h))
      have h3_ndvd_p : ∀ i, ¬ 3 ∣ p ^ i := fun i h ↦
        (by omega : p ≠ 3)
          ((hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.prime_three.dvd_of_dvd_pow h))
      have hp_ndvd2 : ¬ p ∣ 2 := fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
      have hp_ndvd3 : ¬ p ∣ 3 := fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
      have h2_ndvd_3p : ∀ i, ¬ 2 ∣ 3 * p ^ i := fun i h ↦
        (h2_ndvd_p i) ((by decide : (2 : ℕ).Coprime 3).dvd_of_dvd_mul_left h)
      have h3_ndvd_2p : ∀ i, ¬ 3 ∣ 2 * p ^ i := fun i h ↦
        (h3_ndvd_p i) ((by decide : (3 : ℕ).Coprime 2).dvd_of_dvd_mul_left h)
      have hd01 : Disjoint F₀ F₁ := Finset.disjoint_left.mpr fun d hd0 hd1 ↦ by
        simp only [F₀, F₁, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_Icc] at hd0 hd1
        obtain ⟨i, ⟨hi1, -⟩, rfl⟩ := hd1
        have hp_dvd : p ∣ p ^ i := dvd_pow_self p (by omega)
        rcases hd0 with h | h <;> rw [h] at hp_dvd
        · exact hp_ndvd2 hp_dvd
        · exact hp_ndvd3 hp_dvd
      have hd01_2 : Disjoint (F₀ ∪ F₁) F₂ := Finset.disjoint_left.mpr fun d hd01' hd2 ↦ by
        simp only [F₀, F₁, F₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_Icc] at hd01' hd2
        obtain ⟨i, ⟨hi1, -⟩, rfl⟩ := hd2
        have hp_dvd : p ∣ 2 * p ^ i := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) 2
        rcases hd01' with (h | h) | ⟨m, -, hm⟩
        · exact hp_ndvd2 (h ▸ hp_dvd)
        · exact hp_ndvd3 (h ▸ hp_dvd)
        · exact h2_ndvd_p m (hm ▸ dvd_mul_right 2 _)
      have hd012_3 : Disjoint (F₀ ∪ F₁ ∪ F₂) F₃ := Finset.disjoint_left.mpr fun d hd' hd3 ↦ by
        simp only [F₀, F₁, F₂, F₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_Icc] at hd' hd3
        obtain ⟨i, ⟨hi1, -⟩, rfl⟩ := hd3
        have hp_dvd : p ∣ 3 * p ^ i := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) 3
        rcases hd' with ((h | h) | ⟨m, -, hm⟩) | ⟨m, -, hm⟩
        · exact hp_ndvd2 (h ▸ hp_dvd)
        · exact hp_ndvd3 (h ▸ hp_dvd)
        · exact h3_ndvd_p m (hm ▸ dvd_mul_right 3 _)
        · exact h3_ndvd_2p m (hm ▸ dvd_mul_right 3 _)
      have hd0123_6 : Disjoint (F₀ ∪ F₁ ∪ F₂ ∪ F₃) F₆ :=
          Finset.disjoint_left.mpr fun d hd' hd6 ↦ by
        simp only [F₀, F₁, F₂, F₃, F₆, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_Icc, Finset.mem_Ioo] at hd' hd6
        obtain ⟨i, ⟨hij, -⟩, rfl⟩ := hd6
        have hp_dvd : p ∣ 6 * p ^ i := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) 6
        rcases hd' with (((h | h) | ⟨m, -, hm⟩) | ⟨m, -, hm⟩) | ⟨m, -, hm⟩
        · exact hp_ndvd2 (h ▸ hp_dvd)
        · exact hp_ndvd3 (h ▸ hp_dvd)
        · exact h2_ndvd_p m (hm ▸ ⟨3 * p ^ i, by ring⟩)
        · exact h3_ndvd_2p m (hm ▸ ⟨2 * p ^ i, by ring⟩)
        · exact h2_ndvd_3p m (hm ▸ ⟨3 * p ^ i, by ring⟩)
      have hsum0 : ∑ d ∈ F₀, d.totient = 3 := by decide
      have hsum1 : ∑ d ∈ F₁, d.totient = p ^ j₁ - 1 := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.pow_right_injective hp.two_le hab),
          sum_Icc_one_totient_prime_pow hp]
      have hsum2 : ∑ d ∈ F₂, d.totient = p ^ j₁ - 1 := by
        rw [Finset.sum_image (fun a _ b _ hab ↦
          Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hab))]
        have hcongr : ∑ i ∈ Finset.Icc 1 j₁, (2 * p ^ i).totient =
            ∑ i ∈ Finset.Icc 1 j₁, (p ^ i).totient :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Nat.totient_mul (hcop2 i), Nat.totient_prime Nat.prime_two]; simp
        rw [hcongr, sum_Icc_one_totient_prime_pow hp]
      have hsum3 : ∑ d ∈ F₃, d.totient = 2 * (p ^ j₁ - 1) := by
        rw [Finset.sum_image (fun a _ b _ hab ↦
          Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hab))]
        have hcongr : ∑ i ∈ Finset.Icc 1 j₁, (3 * p ^ i).totient =
            ∑ i ∈ Finset.Icc 1 j₁, 2 * (p ^ i).totient :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Nat.totient_mul (hcop3 i), Nat.totient_prime Nat.prime_three]
        rw [hcongr, ← Finset.mul_sum, sum_Icc_one_totient_prime_pow hp]
      have hsum6 : ∑ d ∈ F₆, d.totient = 2 * (p ^ (k - 1) - p ^ j₁) := by
        rw [Finset.sum_image (fun a _ b _ hab ↦
          Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) hab))]
        have hcongr : ∑ i ∈ Finset.Ioo j₁ k, (6 * p ^ i).totient =
            ∑ i ∈ Finset.Ioo j₁ k, 2 * (p ^ i).totient :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hcop6i : (6 : ℕ).Coprime (p ^ i) :=
              ((by decide : 6 = 2 * 3) ▸ (hcop2 i).mul_left (hcop3 i))
            rw [Nat.totient_mul hcop6i, show (6 : ℕ).totient = 2 by decide]
        rw [hcongr, ← Finset.mul_sum, sum_Ioo_totient_prime_pow hp hj₁_lt]
      have hsumF : ∑ d ∈ F, d.totient =
          3 + (p ^ j₁ - 1) + (p ^ j₁ - 1) + 2 * (p ^ j₁ - 1) + 2 * (p ^ (k - 1) - p ^ j₁) := by
        simp only [F]
        rw [Finset.sum_union hd0123_6, Finset.sum_union hd012_3, Finset.sum_union hd01_2,
          Finset.sum_union hd01, hsum0, hsum1, hsum2, hsum3, hsum6]
      have hle_X' := Set.ncard_le_ncard hF_sub
      rw [hF_ncard, hsumF] at hle_X'
      have hpj₁_ge5 : 5 ≤ p ^ j₁ := by
        calc 5 ≤ p := hp5
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j₁ := Nat.pow_le_pow_right hp.pos hj₁_pos
      have hpj₁_le : p ^ j₁ ≤ p ^ (k - 1) := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    let U : Set (Xᶜ : Set G) := {v | ((powerGraph G).induce Xᶜ).Reachable ⟨v₁, hv₁_notX⟩ v}
    have hnotU_ord : ∀ v : (Xᶜ : Set G), v ∉ U → orderOf v.1 = 6 := by
      intro v hv
      rcases dvd_six_mul_prime_pow_cases hp (hcard ▸ orderOf_dvd_natCard v.1) with
          h2v | h3v | ⟨j, hjk, hj_eq⟩
      · exact absurd (hreach_of_dvd23 v (Or.inl h2v)) hv
      · exact absurd (hreach_of_dvd23 v (Or.inr h3v)) hv
      · rcases eq_or_ne j 0 with rfl | hj0
        · simpa using hj_eq
        · rcases eq_or_ne j k with rfl | hjk_ne
          · exact absurd (hD_sub (Or.inl (mem_orderSet_iff.mpr (hj_eq.trans hcard.symm)))) v.2
          · exact absurd (hreach_six_pow j (by omega) (by omega) v hj_eq) hv
    refine SimpleGraph.not_isCyclicVertexCutset_of_at_most_one_cyclic_set (U := U)
      (fun _ hx _ hy ↦ hx.symm.trans hy) (fun v hv ↦ ?_) hX_cyc
    refine SimpleGraph.not_exists_isCycle_of_encard_le_two ?_
    have hsub_O6 : (Subtype.val : (Xᶜ : Set G) → G) ''
        {u : (Xᶜ : Set G) | ((powerGraph G).induce Xᶜ).Reachable v u} ⊆ orderSet G 6 := by
      rintro _ ⟨u, hvu, rfl⟩
      exact mem_orderSet_iff.mpr (hnotU_ord u fun huU ↦ hv (huU.trans hvu.symm))
    calc ({u : (Xᶜ : Set G) | ((powerGraph G).induce Xᶜ).Reachable v u}).encard
        = ((Subtype.val : (Xᶜ : Set G) → G) ''
            {u : (Xᶜ : Set G) | ((powerGraph G).induce Xᶜ).Reachable v u}).encard :=
          (Subtype.val_injective.encard_image _).symm
      _ ≤ (orderSet G 6).encard := Set.encard_le_encard hsub_O6
      _ = ((6 : ℕ).totient : ℕ∞) := encard_orderSet_eq_totient (hcard ▸ dvd_mul_right 6 (p ^ k))
      _ = 2 := by decide
  · exact SimpleGraph.vertexConnectivity_ne_cyclicVertexConnectivity_of_not_isCyclicallySeparable
      hsep

/-- Explicit counterexample on `C_30`: `Group.powerGraph (Multiplicative (ZMod 30))` has unequal
vertex connectivity and cyclic vertex connectivity. -/
theorem vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_zmod_thirty :
    (powerGraph (Multiplicative (ZMod 30))).vertexConnectivity ≠
      (powerGraph (Multiplicative (ZMod 30))).cyclicVertexConnectivity := by
  have : Finite (Multiplicative (ZMod 30)) := finite_multiplicative_zmod 30
  have : IsCyclic (Multiplicative (ZMod 30)) := isCyclic_multiplicative_zmod 30
  exact vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_six_mul_prime_pow
    (G := Multiplicative (ZMod 30)) (p := 5) (k := 1) (by decide) (by decide) (by decide)
    (by rw [natCard_multiplicative_zmod]; decide)

/-- Concrete witness at `n = 30`: `30` has at least two distinct prime factors, is not `p₁ * p₂`
for primes `p₁ < p₂` with `p₁ ≤ 3`, and is not `4 * p` for any odd prime `p`, yet
`Group.powerGraph (Multiplicative (ZMod 30))` has unequal vertex connectivity and cyclic vertex
connectivity. -/
theorem not_literal_cyclic_connectivity_equality_zmod_thirty :
    2 ≤ (30 : ℕ).primeFactors.card ∧
    (∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → p₁ < p₂ → p₁ ≤ 3 → 30 ≠ p₁ * p₂) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → 30 ≠ 4 * p) ∧
    (powerGraph (Multiplicative (ZMod 30))).vertexConnectivity ≠
      (powerGraph (Multiplicative (ZMod 30))).cyclicVertexConnectivity := by
  refine ⟨?_, ?_, ?_, vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_zmod_thirty⟩
  · have hsub : ({2, 3} : Finset ℕ) ⊆ (30 : ℕ).primeFactors := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
    exact (Finset.card_pair (by decide : (2 : ℕ) ≠ 3)).symm.le.trans (Finset.card_le_card hsub)
  · intro p₁ p₂ hp₁ hp₂ hlt hle3 h30
    have h21 : 2 ≤ p₁ := hp₁.two_le
    interval_cases p₁
    · have hp₂_eq : p₂ = 15 := by omega
      subst hp₂_eq
      exact absurd hp₂ (by decide)
    · have hp₂_eq : p₂ = 10 := by omega
      subst hp₂_eq
      exact absurd hp₂ (by decide)
  · intro p _ _ h30
    omega

end SixMulPrimePow

end Papers.arxiv_2504_00571
