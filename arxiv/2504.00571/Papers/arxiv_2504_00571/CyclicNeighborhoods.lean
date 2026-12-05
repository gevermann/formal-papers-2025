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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_2504_00571.CyclicSeparability

import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex Degrees and Generator-Class Neighborhoods in Power Graphs of Finite Cyclic Groups

This module formalizes the vertex degree formula and the external neighborhood theory of generator
equivalence classes $[x]$ (`generatorSet x`) in power graphs of finite cyclic groups from
Sections 1 and 2.1 of Ramesh Prasad Panda, *"On finite groups whose power graphs satisfy certain
connectivity conditions"* (`arXiv:2504.00571v1`):

1. **Vertex degree formula in $\mathcal{P}(C_n)$**: proves that for every element $x$ of a finite
   cyclic group $G$ of order $n = |G|$,
   $$|N(x)| = \mathrm{o}(x) + \sum_{d \mid \frac{n}{\mathrm{o}(x)}} \phi\!\left(\frac{n}{d}\right)
     - \phi(\mathrm{o}(x)) - 1,$$
   with `Set.ncard`, `SimpleGraph.degree`, and `Multiplicative (ZMod n)` formulations.
2. **External neighborhood cardinality of $[x]$**: decomposes $N(x) = N([x]) \sqcup ([x] \setminus
   \{x\})$ via the true-twin clique structure of `generatorSet x`, and deduces both the
   integer-cast and exact natural-number forms of
   $$|N([x])| = \mathrm{o}(x) - 2\,\phi(\mathrm{o}(x)) +
     \sum_{d \mid \frac{n}{\mathrm{o}(x)}} \phi\!\left(\frac{n}{d}\right).$$
3. **Prime-power order neighborhood formulas**: establishes the coprime divisor-totient
   factorization identity and deduces the closed-form cardinality of $N([x])$ when
   $\mathrm{o}(x) = p^\beta$ ($p$ prime, $\beta \ge 1$) in both $\mathbb{Z}$ and $\mathbb{N}$,
   together with the $p = 2$ specialization $|N([x])| = (2^\alpha - 2^{\beta - 1})(n / 2^\alpha)$.
4. **Strict antimonotonicity of prime-power neighborhoods**: proves $|N([y])| < |N([x])|$ and the
   exact difference formula $(p^{\gamma - 1} - p^{\beta - 1})(p - 2 + n / p^\alpha)$ whenever
   $x, y \in G$ have orders $p^\beta$ and $p^\gamma$ with $0 < \beta < \gamma$.
5. **External-neighborhood vertex cutset criteria and $\{2, 3\}$-order formulas**: proves that
   $N([x])$ is a vertex cutset whenever some $z \notin [x]$ is non-adjacent to $x$ (in particular
   for prime-power orders when $\omega(n) \ge 2$, for order $6$ when $n \neq 6$, and for order
   $2^{\alpha_1} 3^{\alpha_2}$ when $6 \mid n$ and $\omega(n) \ge 3$), and computes $|N([x])|$ for
   $\mathrm{o}(x) = 6$ and $\mathrm{o}(y) = 2^{\alpha_1} 3^{\alpha_2}$.

## Main declarations

- **Vertex degree formula in $\mathcal{P}(C_n)$**:
  `ncard_neighborSet_powerGraph_of_isCyclic`, `degree_powerGraph_of_isCyclic`,
  `ncard_neighborSet_powerGraph_zmod`.
- **External neighborhood cardinality of $[x]$**:
  `neighborSet_powerGraph_eq_externalNeighborSet_union`,
  `ncard_neighborSet_eq_ncard_externalNeighborSet_add`,
  `intCast_ncard_externalNeighborSet_generatorSet`,
  `ncard_externalNeighborSet_generatorSet`,
  `intCast_ncard_externalNeighborSet_generatorSet_zmod`,
  `ncard_externalNeighborSet_generatorSet_zmod`.
- **Divisor-totient factorization and prime-power neighborhoods**:
  `nat_div_prime_pow_factorization_eq_prod_erase`,
  `sum_divisors_div_prime_pow_totient`,
  `intCast_ncard_externalNeighborSet_prime_pow`,
  `ncard_externalNeighborSet_prime_pow`,
  `ncard_externalNeighborSet_two_pow`,
  `intCast_ncard_externalNeighborSet_prime_pow_zmod`,
  `ncard_externalNeighborSet_prime_pow_zmod`.
- **Monotonicity of prime-power neighborhoods**:
  `ncard_externalNeighborSet_sub_of_prime_pow_lt`,
  `ncard_externalNeighborSet_lt_of_prime_pow_lt`,
  `ncard_externalNeighborSet_lt_of_prime_pow_lt_zmod`.
- **External-neighborhood cutsets and $\{2, 3\}$-order formulas**:
  `isVertexCutset_externalNeighborSet_generatorSet`,
  `isVertexCutset_externalNeighborSet_prime_pow`,
  `isVertexCutset_externalNeighborSet_orderOf_six`,
  `isVertexCutset_externalNeighborSet_two_pow_mul_three_pow`,
  `nat_div_two_pow_mul_three_pow_eq_prod_erase`,
  `ncard_externalNeighborSet_orderOf_six`,
  `ncard_externalNeighborSet_two_pow_mul_three_pow`.

## Source correspondence

- `main.tex` (`arXiv:2504.00571v1`):
  - Section 1, Equation (1) (`\label{eqn-1}`, lines 86–90):
    `ncard_neighborSet_powerGraph_of_isCyclic`, `degree_powerGraph_of_isCyclic`,
    `ncard_neighborSet_powerGraph_zmod`.
  - Section 2.1, Lemma 2.5 (`\label{lem0}`, lines 237–255):
    `neighborSet_powerGraph_eq_externalNeighborSet_union`,
    `ncard_neighborSet_eq_ncard_externalNeighborSet_add`,
    `intCast_ncard_externalNeighborSet_generatorSet`,
    `ncard_externalNeighborSet_generatorSet`,
    `intCast_ncard_externalNeighborSet_generatorSet_zmod`,
    `ncard_externalNeighborSet_generatorSet_zmod`.
  - Section 2.1, Lemma 2.6 (`\label{lem_deg_prime_power}`, lines 258–284) and Case 1/2
    specializations (lines 438–446):
    `nat_div_prime_pow_factorization_eq_prod_erase`,
    `sum_divisors_div_prime_pow_totient`,
    `intCast_ncard_externalNeighborSet_prime_pow`,
    `ncard_externalNeighborSet_prime_pow`,
    `ncard_externalNeighborSet_two_pow`,
    `intCast_ncard_externalNeighborSet_prime_pow_zmod`,
    `ncard_externalNeighborSet_prime_pow_zmod`.
  - Section 2.1, Lemma 2.7 (`\label{compare_nbd}`, lines 286–295):
    `ncard_externalNeighborSet_sub_of_prime_pow_lt`,
    `ncard_externalNeighborSet_lt_of_prime_pow_lt`,
    `ncard_externalNeighborSet_lt_of_prime_pow_lt_zmod`.
  - Section 2.1, Theorem 2.10 cutset steps and Case 4 neighborhood formulas (lines 436, 474, 495,
    521–538):
    `isVertexCutset_externalNeighborSet_generatorSet`,
    `isVertexCutset_externalNeighborSet_prime_pow`,
    `isVertexCutset_externalNeighborSet_orderOf_six`,
    `isVertexCutset_externalNeighborSet_two_pow_mul_three_pow`,
    `nat_div_two_pow_mul_three_pow_eq_prod_erase`,
    `ncard_externalNeighborSet_orderOf_six`,
    `ncard_externalNeighborSet_two_pow_mul_three_pow`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_00571

open Group

/-! ### 1. Vertex Degree Formula in Power Graphs of Finite Cyclic Groups -/

section DegreeHelpers

private lemma ncard_biUnion_finset {ι α : Type*} [Finite α] (s : Finset ι) (f : ι → Set α)
    (hdisj : (s : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hunion : (⋃ i ∈ insert a t, f i) = f a ∪ ⋃ i ∈ t, f i := by
      ext x
      simp
    have hdisj_at : Disjoint (f a) (⋃ i ∈ t, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hit
      exact hdisj (by simp) (by simp [hit]) (fun h ↦ hat (h ▸ hit))
    have hdisj_t : (t : Set ι).PairwiseDisjoint f :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t))
    rw [hunion, Set.ncard_union_eq hdisj_at, Finset.sum_insert hat, ih hdisj_t]

private lemma insert_neighborSet_powerGraph_eq_union {G : Type*} [Group G] (x : G) :
    insert x ((powerGraph G).neighborSet x) =
      (Subgroup.zpowers x : Set G) ∪ {y : G | x ∈ Subgroup.zpowers y} := by
  ext y
  simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, powerGraph_adj, Set.mem_union,
    SetLike.mem_coe, Set.mem_ofPred_eq]
  by_cases hyx_eq : y = x
  · subst hyx_eq
    exact ⟨fun _ ↦ Or.inl (Subgroup.mem_zpowers y), fun _ ↦ Or.inl rfl⟩
  · refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨-, hxy | hyx⟩)
      · exact (hyx_eq rfl).elim
      · exact Or.inr hxy
      · exact Or.inl hyx
    · rintro (hyx | hxy)
      · exact Or.inr ⟨Ne.symm hyx_eq, Or.inr hyx⟩
      · exact Or.inr ⟨Ne.symm hyx_eq, Or.inl hxy⟩

private lemma zpowers_inter_over_eq_generatorSet {G : Type*} [Group G] (x : G) :
    (Subgroup.zpowers x : Set G) ∩ {y : G | x ∈ Subgroup.zpowers y} = generatorSet x := by
  ext y
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, mem_generatorSet_iff,
    le_antisymm_iff, Subgroup.zpowers_le]

private lemma setOf_mem_zpowers_eq_biUnion_orderSet {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (x : G) :
    {y : G | x ∈ Subgroup.zpowers y} =
      ⋃ d ∈ (Nat.card G / orderOf x).divisors, orderSet G (Nat.card G / d) := by
  set n := Nat.card G
  set m := orderOf x
  have hn : 0 < n := Nat.card_pos
  have hm : 0 < m := orderOf_pos x
  have hmn : m ∣ n := orderOf_dvd_natCard x
  have hq_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hmn) hm
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_zpowers_iff_orderOf_dvd]
  constructor
  · intro hmy
    have hyn : orderOf y ∣ n := orderOf_dvd_natCard y
    set d := n / orderOf y
    obtain ⟨t, ht⟩ := hmy
    have hyd : orderOf y * d = n := Nat.mul_div_cancel' hyn
    have hmq : m * (n / m) = n := Nat.mul_div_cancel' hmn
    have hd_dvd : d ∣ n / m := by
      refine ⟨t, (Nat.eq_of_mul_eq_mul_left hm ?_).symm⟩
      calc m * (d * t) = (m * t) * d := by ring
        _ = m * (n / m) := by rw [← ht, hyd, hmq]
    have hd_mem : d ∈ (n / m).divisors := Nat.mem_divisors.mpr ⟨hd_dvd, hq_pos.ne'⟩
    have hnd : n / d = orderOf y :=
      hyd ▸ Nat.mul_div_left (orderOf y) (Nat.pos_of_mem_divisors hd_mem)
    exact ⟨d, hd_mem, mem_orderSet_iff.mpr hnd.symm⟩
  · rintro ⟨d, hd_mem, hy_ord⟩
    obtain ⟨t, ht⟩ := (Nat.mem_divisors.mp hd_mem).1
    have hn_eq : n = (m * t) * d := by
      calc n = m * (n / m) := (Nat.mul_div_cancel' hmn).symm
        _ = (m * t) * d := by rw [ht]; ring
    have hnd : n / d = m * t := hn_eq ▸ Nat.mul_div_left (m * t) (Nat.pos_of_mem_divisors hd_mem)
    rw [mem_orderSet_iff.mp hy_ord, hnd]
    exact dvd_mul_right m t

private lemma ncard_setOf_mem_zpowers_eq_sum {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (x : G) :
    {y : G | x ∈ Subgroup.zpowers y}.ncard =
      ∑ d ∈ (Nat.card G / orderOf x).divisors, (Nat.card G / d).totient := by
  set n := Nat.card G
  have hn : 0 < n := Nat.card_pos
  have hqn : n / orderOf x ∣ n := Nat.div_dvd_of_dvd (orderOf_dvd_natCard x)
  rw [setOf_mem_zpowers_eq_biUnion_orderSet x, ncard_biUnion_finset]
  · refine Finset.sum_congr rfl fun d hd ↦
      ncard_orderSet_eq_totient (Nat.div_dvd_of_dvd ((Nat.mem_divisors.mp hd).1.trans hqn))
  · intro d₁ hd₁ d₂ hd₂ hne
    rw [Finset.mem_coe] at hd₁ hd₂
    have hd₁_n : d₁ ∣ n := (Nat.mem_divisors.mp hd₁).1.trans hqn
    have hd₂_n : d₂ ∣ n := (Nat.mem_divisors.mp hd₂).1.trans hqn
    refine disjoint_orderSet_of_ne fun heq ↦ hne ?_
    have hq_pos : 0 < n / d₁ := Nat.div_pos (Nat.le_of_dvd hn hd₁_n) (Nat.pos_of_mem_divisors hd₁)
    refine Nat.eq_of_mul_eq_mul_left hq_pos ?_
    rw [Nat.div_mul_cancel hd₁_n, heq, Nat.div_mul_cancel hd₂_n]

private lemma ncard_neighborSet_powerGraph_add_totient_add_one {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (x : G) :
    ((powerGraph G).neighborSet x).ncard + 1 + (orderOf x).totient =
      orderOf x + ∑ d ∈ (Nat.card G / orderOf x).divisors, (Nat.card G / d).totient := by
  let B : Set G := {y : G | x ∈ Subgroup.zpowers y}
  have hx_notMem : x ∉ (powerGraph G).neighborSet x := (powerGraph G).loopless.irrefl x
  have hins : (insert x ((powerGraph G).neighborSet x)).ncard =
      ((powerGraph G).neighborSet x).ncard + 1 := Set.ncard_insert_of_notMem hx_notMem
  have hie : ((Subgroup.zpowers x : Set G) ∪ B).ncard +
      ((Subgroup.zpowers x : Set G) ∩ B).ncard =
      (Subgroup.zpowers x : Set G).ncard + B.ncard :=
    Set.ncard_union_add_ncard_inter (Subgroup.zpowers x : Set G) B
  have hA : (Subgroup.zpowers x : Set G).ncard = orderOf x := by
    rw [zpowers_eq_cyclicOrderSubgroup x, ncard_coe_cyclicOrderSubgroup (orderOf_dvd_natCard x)]
  have hAB_inter : ((Subgroup.zpowers x : Set G) ∩ B).ncard = (orderOf x).totient := by
    rw [zpowers_inter_over_eq_generatorSet x, ncard_generatorSet_eq_totient_orderOf]
  rw [← insert_neighborSet_powerGraph_eq_union x, hins, hAB_inter, hA,
    ncard_setOf_mem_zpowers_eq_sum x] at hie
  exact hie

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

end DegreeHelpers

section DegreeFormula

/-- In a finite cyclic group `G`, the open neighborhood of any element `x : G` in
`Group.powerGraph G` has cardinality
`orderOf x + (∑ d ∈ (Nat.card G / orderOf x).divisors, (Nat.card G / d).totient) -
  (orderOf x).totient - 1`. -/
theorem ncard_neighborSet_powerGraph_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (x : G) :
    ((powerGraph G).neighborSet x).ncard =
      orderOf x + (∑ d ∈ (Nat.card G / orderOf x).divisors, (Nat.card G / d).totient) -
        (orderOf x).totient - 1 := by
  have h := ncard_neighborSet_powerGraph_add_totient_add_one x
  omega

/-- In a finite cyclic group `G`, the vertex degree of `x : G` in `Group.powerGraph G` equals
`orderOf x + (∑ d ∈ (Nat.card G / orderOf x).divisors, (Nat.card G / d).totient) -
  (orderOf x).totient - 1`. -/
theorem degree_powerGraph_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G] (x : G)
    [Fintype ((powerGraph G).neighborSet x)] :
    (powerGraph G).degree x =
      orderOf x + (∑ d ∈ (Nat.card G / orderOf x).divisors, (Nat.card G / d).totient) -
        (orderOf x).totient - 1 := by
  rw [← SimpleGraph.ncard_neighborSet, ncard_neighborSet_powerGraph_of_isCyclic]

/-- For every positive integer `n`, the open neighborhood of `x : Multiplicative (ZMod n)` in
`Group.powerGraph (Multiplicative (ZMod n))` has cardinality
`orderOf x + (∑ d ∈ (n / orderOf x).divisors, (n / d).totient) - (orderOf x).totient - 1`. -/
theorem ncard_neighborSet_powerGraph_zmod {n : ℕ} (hn : 0 < n) (x : Multiplicative (ZMod n)) :
    ((powerGraph (Multiplicative (ZMod n))).neighborSet x).ncard =
      orderOf x + (∑ d ∈ (n / orderOf x).divisors, (n / d).totient) -
        (orderOf x).totient - 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  have := finite_multiplicative_zmod n
  have := isCyclic_multiplicative_zmod n
  simpa [natCard_multiplicative_zmod] using ncard_neighborSet_powerGraph_of_isCyclic x

end DegreeFormula

/-! ### 2. External Neighborhood Cardinality of Generator Classes `[x]` -/

section ExternalNeighborGeneral

/-- For any group `G` and element `x : G`, the open neighborhood of `x` in `Group.powerGraph G`
decomposes into the external neighborhood of `generatorSet x` together with
`generatorSet x \ {x}`. -/
theorem neighborSet_powerGraph_eq_externalNeighborSet_union {G : Type*} [Group G] (x : G) :
    (powerGraph G).neighborSet x =
      (powerGraph G).externalNeighborSet (generatorSet x) ∪ (generatorSet x \ {x}) :=
  SimpleGraph.neighborSet_eq_externalNeighborSet_union_sdiff_of_twin_clique
    (isClique_powerGraph_generatorSet x)
    (fun _ hu _ hv _ hz ↦ powerGraph_adj_iff_of_mem_generatorSet hu hv hz)
    (self_mem_generatorSet x)

/-- For any finite group `G` and element `x : G`, the neighborhood cardinality of `x` in
`Group.powerGraph G` equals the external neighborhood cardinality of `generatorSet x` plus
`(orderOf x).totient - 1`. -/
theorem ncard_neighborSet_eq_ncard_externalNeighborSet_add {G : Type*} [Group G] [Finite G]
    (x : G) :
    ((powerGraph G).neighborSet x).ncard =
      ((powerGraph G).externalNeighborSet (generatorSet x)).ncard + (orderOf x).totient - 1 := by
  rw [neighborSet_powerGraph_eq_externalNeighborSet_union x,
    Set.ncard_union_eq
      (SimpleGraph.disjoint_externalNeighborSet_sdiff_singleton (powerGraph G) (generatorSet x) x)]
  have hins : insert x (generatorSet x \ {x}) = generatorSet x := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (self_mem_generatorSet x)]
  have hsdiff : (generatorSet x \ {x}).ncard + 1 = (orderOf x).totient := by
    rw [← Set.ncard_insert_of_notMem (by simp : x ∉ generatorSet x \ {x}), hins,
      ncard_generatorSet_eq_totient_orderOf]
  omega

end ExternalNeighborGeneral

section ExternalNeighborCyclic

private lemma ncard_externalNeighborSet_add_two_mul_totient {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (x : G) :
    ((powerGraph G).externalNeighborSet (generatorSet x)).ncard + 2 * (orderOf x).totient =
      orderOf x + ∑ d ∈ (Nat.card G / orderOf x).divisors, (Nat.card G / d).totient := by
  have hdeg := ncard_neighborSet_powerGraph_add_totient_add_one x
  have hsplit := ncard_neighborSet_eq_ncard_externalNeighborSet_add x
  have htot_pos : 0 < (orderOf x).totient := Nat.totient_pos.mpr (orderOf_pos x)
  omega

/-- In a finite cyclic group `G`, the integer-cast cardinality of the external neighborhood of
`generatorSet x` in `Group.powerGraph G` equals
`(orderOf x : ℤ) - 2 * ((orderOf x).totient : ℤ) +
  ∑ d ∈ (Nat.card G / orderOf x).divisors, ((Nat.card G / d).totient : ℤ)`. -/
theorem intCast_ncard_externalNeighborSet_generatorSet {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (x : G) :
    (((powerGraph G).externalNeighborSet (generatorSet x)).ncard : ℤ) =
      (orderOf x : ℤ) - 2 * ((orderOf x).totient : ℤ) +
        ∑ d ∈ (Nat.card G / orderOf x).divisors, ((Nat.card G / d).totient : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (ncard_externalNeighborSet_add_two_mul_totient x)
  push_cast at h
  linarith

/-- In a finite cyclic group `G`, the cardinality of the external neighborhood of
`generatorSet x` in `Group.powerGraph G` equals
`orderOf x + (∑ d ∈ (Nat.card G / orderOf x).divisors, (Nat.card G / d).totient) -
  2 * (orderOf x).totient`. -/
theorem ncard_externalNeighborSet_generatorSet {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (x : G) :
    ((powerGraph G).externalNeighborSet (generatorSet x)).ncard =
      orderOf x + (∑ d ∈ (Nat.card G / orderOf x).divisors, (Nat.card G / d).totient) -
        2 * (orderOf x).totient := by
  have h := ncard_externalNeighborSet_add_two_mul_totient x
  omega

/-- For every positive integer `n` and `x : Multiplicative (ZMod n)`, the integer-cast cardinality
of the external neighborhood of `generatorSet x` in
`Group.powerGraph (Multiplicative (ZMod n))` equals
`(orderOf x : ℤ) - 2 * ((orderOf x).totient : ℤ) + ∑ d ∈ (n / orderOf x).divisors,
  ((n / d).totient : ℤ)`. -/
theorem intCast_ncard_externalNeighborSet_generatorSet_zmod {n : ℕ} (hn : 0 < n)
    (x : Multiplicative (ZMod n)) :
    (((powerGraph (Multiplicative (ZMod n))).externalNeighborSet (generatorSet x)).ncard : ℤ) =
      (orderOf x : ℤ) - 2 * ((orderOf x).totient : ℤ) +
        ∑ d ∈ (n / orderOf x).divisors, ((n / d).totient : ℤ) := by
  have : NeZero n := ⟨hn.ne'⟩
  have := finite_multiplicative_zmod n
  have := isCyclic_multiplicative_zmod n
  simpa [natCard_multiplicative_zmod] using intCast_ncard_externalNeighborSet_generatorSet x

/-- For every positive integer `n` and `x : Multiplicative (ZMod n)`, the cardinality of the
external neighborhood of `generatorSet x` in `Group.powerGraph (Multiplicative (ZMod n))`
equals `orderOf x + (∑ d ∈ (n / orderOf x).divisors, (n / d).totient) - 2 * (orderOf x).totient`. -/
theorem ncard_externalNeighborSet_generatorSet_zmod {n : ℕ} (hn : 0 < n)
    (x : Multiplicative (ZMod n)) :
    ((powerGraph (Multiplicative (ZMod n))).externalNeighborSet (generatorSet x)).ncard =
      orderOf x + (∑ d ∈ (n / orderOf x).divisors, (n / d).totient) -
        2 * (orderOf x).totient := by
  have : NeZero n := ⟨hn.ne'⟩
  have := finite_multiplicative_zmod n
  have := isCyclic_multiplicative_zmod n
  simpa [natCard_multiplicative_zmod] using ncard_externalNeighborSet_generatorSet x

end ExternalNeighborCyclic

/-! ### 3. Divisor-Totient Factorization and Prime-Power Order Neighborhoods -/

section DivisorTotientHelpers

private lemma sum_divisors_div_totient_eq_sum_mul {n m : ℕ} (hm : m ∣ n) :
    ∑ d ∈ (n / m).divisors, (n / d).totient = ∑ e ∈ (n / m).divisors, (m * e).totient := by
  have hn_eq : n = m * (n / m) := (Nat.mul_div_cancel' hm).symm
  have hcongr :
      ∑ d ∈ (n / m).divisors, (n / d).totient =
        ∑ d ∈ (n / m).divisors, (m * ((n / m) / d)).totient :=
    Finset.sum_congr rfl fun d hd ↦ by
      have hdvd : d ∣ n / m := (Nat.mem_divisors.mp hd).1
      conv_lhs => rw [hn_eq]
      rw [Nat.mul_div_assoc m hdvd]
  rw [hcongr, Nat.sum_div_divisors (n / m) (fun e ↦ (m * e).totient)]

private lemma sum_divisors_div_mul_totient {a b m₁ m₂ : ℕ} (hcop : a.Coprime b)
    (hm₁ : m₁ ∣ a) (hm₂ : m₂ ∣ b) :
    ∑ d ∈ ((a * b) / (m₁ * m₂)).divisors, ((a * b) / d).totient =
      (∑ d ∈ (a / m₁).divisors, (a / d).totient) *
        (∑ d ∈ (b / m₂).divisors, (b / d).totient) := by
  rw [sum_divisors_div_totient_eq_sum_mul (mul_dvd_mul hm₁ hm₂),
    sum_divisors_div_totient_eq_sum_mul hm₁, sum_divisors_div_totient_eq_sum_mul hm₂,
    Nat.mul_div_mul_comm hm₁ hm₂]
  have hq_cop : (a / m₁).Coprime (b / m₂) :=
    (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hm₁)).coprime_dvd_right (Nat.div_dvd_of_dvd hm₂)
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image hq_cop.mul_injOn_divisors,
    Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun e₁ he₁ ↦ Finset.sum_congr rfl fun e₂ he₂ ↦ ?_
  have he₁_a : m₁ * e₁ ∣ a := by
    rw [← Nat.mul_div_cancel' hm₁]
    exact Nat.mul_dvd_mul_left m₁ (Nat.mem_divisors.mp he₁).1
  have he₂_b : m₂ * e₂ ∣ b := by
    rw [← Nat.mul_div_cancel' hm₂]
    exact Nat.mul_dvd_mul_left m₂ (Nat.mem_divisors.mp he₂).1
  have hme_cop : (m₁ * e₁).Coprime (m₂ * e₂) :=
    (hcop.coprime_dvd_left he₁_a).coprime_dvd_right he₂_b
  have hmul : (m₁ * m₂) * (e₁ * e₂) = (m₁ * e₁) * (m₂ * e₂) := by ring
  rw [hmul, Nat.totient_mul hme_cop]

private lemma sum_divisors_div_one_totient (m : ℕ) :
    ∑ d ∈ (m / 1).divisors, (m / d).totient = m := by
  rw [Nat.div_one, Nat.sum_div_divisors, Nat.sum_totient]

private lemma sum_divisors_div_self_totient {a : ℕ} (ha : 0 < a) :
    ∑ d ∈ (a / a).divisors, (a / d).totient = a.totient := by
  rw [Nat.div_self ha, Nat.divisors_one, Finset.sum_singleton, Nat.div_one]

private lemma sum_divisors_prime_pow_div_prime_pow_totient {p α β : ℕ} (hp : p.Prime)
    (hβ : 0 < β) (hβα : β ≤ α) :
    ∑ d ∈ (p ^ α / p ^ β).divisors, (p ^ α / d).totient = p ^ α - p ^ (β - 1) := by
  have hdvd : p ^ β ∣ p ^ α := Nat.pow_dvd_pow p hβα
  rw [sum_divisors_div_totient_eq_sum_mul hdvd, Nat.pow_div hβα hp.pos,
    Nat.sum_divisors_prime_pow hp]
  have hpow :
      ∑ x ∈ Finset.range (α - β + 1), (p ^ β * p ^ x).totient =
        ∑ x ∈ Finset.range (α - β + 1), (p ^ (β + x)).totient :=
    Finset.sum_congr rfl fun x _ ↦ by rw [← pow_add]
  rw [hpow]
  have hα_sum : ∑ j ∈ Finset.range (α + 1), (p ^ j).totient = p ^ α := by
    rw [← Nat.sum_divisors_prime_pow hp, Nat.sum_totient]
  have hβ_sum : ∑ j ∈ Finset.range β, (p ^ j).totient = p ^ (β - 1) := by
    have hβ_eq : β = (β - 1) + 1 := by omega
    conv_lhs => rw [hβ_eq]
    rw [← Nat.sum_divisors_prime_pow hp, Nat.sum_totient]
  have hsplit : β + (α - β + 1) = α + 1 := by omega
  have hrange := Finset.sum_range_add (fun j ↦ (p ^ j).totient) β (α - β + 1)
  rw [hsplit, hα_sum, hβ_sum] at hrange
  omega

private lemma prime_pow_factor_sub_bound {p α β m : ℕ} (hp : p.Prime) (hβ : 0 < β)
    (hβα : β ≤ α) (hm : 1 ≤ m) :
    p ^ (β - 1) * (p - 2) ≤ (p ^ α - p ^ (β - 1)) * m := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpow_le : p ^ (β - 1) ≤ p ^ (α - 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hα_eq : p ^ α = p ^ (α - 1) * p := by
    conv_lhs => rw [show α = (α - 1) + 1 by omega, pow_succ]
  have hstep₁ : p ^ (β - 1) * (p - 2) ≤ p ^ (α - 1) * (p - 1) :=
    Nat.mul_le_mul hpow_le (by omega)
  have hstep₂ : p ^ (α - 1) * (p - 1) ≤ p ^ α - p ^ (β - 1) := by
    rw [hα_eq, Nat.mul_sub_left_distrib, mul_one]
    exact Nat.sub_le_sub_left hpow_le _
  have hstep₃ : p ^ α - p ^ (β - 1) ≤ (p ^ α - p ^ (β - 1)) * m := by
    simpa using Nat.mul_le_mul_left (p ^ α - p ^ (β - 1)) hm
  exact (hstep₁.trans hstep₂).trans hstep₃

end DivisorTotientHelpers

section PrimePowNeighborhoods

/-- For any positive integer `n` and natural number `p`, dividing `n` by `p ^ (n.factorization p)`
yields the product of `q ^ (n.factorization q)` over `q ∈ n.primeFactors.erase p`. -/
theorem nat_div_prime_pow_factorization_eq_prod_erase {n p : ℕ} (hn : 0 < n) :
    n / p ^ (n.factorization p) =
      ∏ q ∈ n.primeFactors.erase p, q ^ (n.factorization q) := by
  have hprod : ∏ q ∈ n.primeFactors, q ^ (n.factorization q) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  by_cases hp : p ∈ n.primeFactors
  · have hmul := Finset.mul_prod_erase n.primeFactors (fun q ↦ q ^ (n.factorization q)) hp
    rw [hprod] at hmul
    have hp_pos : 0 < p ^ (n.factorization p) := pow_pos (Nat.pos_of_mem_primeFactors hp) _
    have hdiv : n / p ^ (n.factorization p) =
        (p ^ (n.factorization p) *
          ∏ q ∈ n.primeFactors.erase p, q ^ (n.factorization q)) /
          p ^ (n.factorization p) :=
      congrArg (· / p ^ (n.factorization p)) hmul.symm
    rw [hdiv, Nat.mul_div_cancel_left _ hp_pos]
  · have h0 : n.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hp
    rw [h0, pow_zero, Nat.div_one, Finset.erase_eq_of_notMem hp, hprod]

/-- Divisor-totient factorization identity at a prime-power divisor: for `0 < n`, `p.Prime`,
`0 < β`, and `p ^ β ∣ n`,
`∑ d ∈ (n / p ^ β).divisors, (n / d).totient =
  (p ^ (n.factorization p) - p ^ (β - 1)) * (n / p ^ (n.factorization p))`. -/
theorem sum_divisors_div_prime_pow_totient {n p β : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hβ : 0 < β) (hdvd : p ^ β ∣ n) :
    ∑ d ∈ (n / p ^ β).divisors, (n / d).totient =
      (p ^ (n.factorization p) - p ^ (β - 1)) * (n / p ^ (n.factorization p)) := by
  set α := n.factorization p
  set m := n / p ^ α
  have hpα_dvd : p ^ α ∣ n := Nat.ordProj_dvd n p
  have hn_eq : p ^ α * m = n := Nat.mul_div_cancel' hpα_dvd
  have hβα : β ≤ α := (hp.pow_dvd_iff_le_factorization hn.ne').mp hdvd
  have hcop : (p ^ α).Coprime m :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_ordCompl hp hn.ne')).pow_left α
  have hmul : p ^ β * 1 = p ^ β := mul_one _
  rw [← hn_eq, ← hmul, sum_divisors_div_mul_totient hcop (Nat.pow_dvd_pow p hβα) (one_dvd m),
    sum_divisors_prime_pow_div_prime_pow_totient hp hβ hβα, sum_divisors_div_one_totient]

/-- In a finite cyclic group `G`, if `x : G` has prime-power order `p ^ β` (`p.Prime`, `0 < β`),
then the integer-cast cardinality of the external neighborhood of `generatorSet x` in
`Group.powerGraph G` equals
`p ^ β - 2 * (p ^ β).totient + (p ^ α - p ^ (β - 1)) *
  ∏ q ∈ (Nat.card G).primeFactors.erase p, q ^ ((Nat.card G).factorization q)`,
where `α = (Nat.card G).factorization p`. -/
theorem intCast_ncard_externalNeighborSet_prime_pow {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p β : ℕ} (hp : p.Prime) (hβ : 0 < β) {x : G} (hx : orderOf x = p ^ β) :
    (((powerGraph G).externalNeighborSet (generatorSet x)).ncard : ℤ) =
      (p ^ β : ℤ) - 2 * ((p ^ β).totient : ℤ) +
        ((p ^ ((Nat.card G).factorization p) : ℤ) - (p ^ (β - 1) : ℤ)) *
          ∏ q ∈ (Nat.card G).primeFactors.erase p,
            (q ^ ((Nat.card G).factorization q) : ℤ) := by
  set n := Nat.card G
  have hn : 0 < n := Nat.card_pos
  have hdvd : p ^ β ∣ n := hx ▸ orderOf_dvd_natCard x
  have hβα : β ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn.ne').mp hdvd
  have hpow_le : p ^ (β - 1) ≤ p ^ (n.factorization p) :=
    Nat.pow_le_pow_right hp.pos (by omega)
  rw [intCast_ncard_externalNeighborSet_generatorSet x, hx, ← Nat.cast_sum,
    sum_divisors_div_prime_pow_totient hn hp hβ hdvd,
    nat_div_prime_pow_factorization_eq_prod_erase hn]
  push_cast [Nat.cast_sub hpow_le]
  ring

/-- In a finite cyclic group `G`, if `x : G` has prime-power order `p ^ β` (`p.Prime`, `0 < β`),
then the cardinality of the external neighborhood of `generatorSet x` in
`Group.powerGraph G` equals
`(p ^ ((Nat.card G).factorization p) - p ^ (β - 1)) *
  (Nat.card G / p ^ ((Nat.card G).factorization p)) - p ^ (β - 1) * (p - 2)`. -/
theorem ncard_externalNeighborSet_prime_pow {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p β : ℕ} (hp : p.Prime) (hβ : 0 < β) {x : G} (hx : orderOf x = p ^ β) :
    ((powerGraph G).externalNeighborSet (generatorSet x)).ncard =
      (p ^ ((Nat.card G).factorization p) - p ^ (β - 1)) *
        (Nat.card G / p ^ ((Nat.card G).factorization p)) -
        p ^ (β - 1) * (p - 2) := by
  have hn : 0 < Nat.card G := Nat.card_pos
  have hdvd : p ^ β ∣ Nat.card G := hx ▸ orderOf_dvd_natCard x
  have hsum := sum_divisors_div_prime_pow_totient hn hp hβ hdvd
  have hadd := ncard_externalNeighborSet_add_two_mul_totient x
  rw [hx, hsum, Nat.totient_prime_pow hp hβ] at hadd
  have hβα : β ≤ (Nat.card G).factorization p :=
    (hp.pow_dvd_iff_le_factorization hn.ne').mp hdvd
  have hm_pos : 1 ≤ Nat.card G / p ^ ((Nat.card G).factorization p) :=
    Nat.div_pos (Nat.le_of_dvd hn (Nat.ordProj_dvd _ _)) (pow_pos hp.pos _)
  have hle := prime_pow_factor_sub_bound hp hβ hβα hm_pos
  have hpow_le : p ^ (β - 1) ≤ p ^ ((Nat.card G).factorization p) :=
    Nat.pow_le_pow_right hp.pos (by omega)
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p := hp.pos
  have hpβ_eq : p ^ β = p ^ (β - 1) * p := by
    conv_lhs => rw [show β = (β - 1) + 1 by omega, pow_succ]
  rw [hpβ_eq] at hadd
  generalize Nat.card G / p ^ ((Nat.card G).factorization p) = m at hadd hle ⊢
  generalize (Nat.card G).factorization p = α at hadd hle hpow_le ⊢
  have hcast := congrArg (Nat.cast (R := ℤ)) hadd
  push_cast [Nat.cast_sub hpow_le, Nat.cast_sub hp1] at hcast
  rw [← Nat.cast_inj (R := ℤ), Nat.cast_sub hle]
  push_cast [Nat.cast_sub hpow_le, Nat.cast_sub hp2]
  linarith

/-- In a finite cyclic group `G`, if `x : G` has `2`-power order `2 ^ β` (`0 < β`), then the
cardinality of the external neighborhood of `generatorSet x` in `Group.powerGraph G` equals
`(2 ^ ((Nat.card G).factorization 2) - 2 ^ (β - 1)) *
  (Nat.card G / 2 ^ ((Nat.card G).factorization 2))`. -/
theorem ncard_externalNeighborSet_two_pow {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {β : ℕ} (hβ : 0 < β) {x : G} (hx : orderOf x = 2 ^ β) :
    ((powerGraph G).externalNeighborSet (generatorSet x)).ncard =
      (2 ^ ((Nat.card G).factorization 2) - 2 ^ (β - 1)) *
        (Nat.card G / 2 ^ ((Nat.card G).factorization 2)) := by
  rw [ncard_externalNeighborSet_prime_pow Nat.prime_two hβ hx]
  simp

/-- Specialization of `intCast_ncard_externalNeighborSet_prime_pow` to
`Multiplicative (ZMod n)` for `0 < n`. -/
theorem intCast_ncard_externalNeighborSet_prime_pow_zmod {n p β : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hβ : 0 < β) {x : Multiplicative (ZMod n)} (hx : orderOf x = p ^ β) :
    (((powerGraph (Multiplicative (ZMod n))).externalNeighborSet (generatorSet x)).ncard : ℤ) =
      (p ^ β : ℤ) - 2 * ((p ^ β).totient : ℤ) +
        ((p ^ (n.factorization p) : ℤ) - (p ^ (β - 1) : ℤ)) *
          ∏ q ∈ n.primeFactors.erase p, (q ^ (n.factorization q) : ℤ) := by
  have : NeZero n := ⟨hn.ne'⟩
  have := finite_multiplicative_zmod n
  have := isCyclic_multiplicative_zmod n
  simpa [natCard_multiplicative_zmod] using intCast_ncard_externalNeighborSet_prime_pow hp hβ hx

/-- Specialization of `ncard_externalNeighborSet_prime_pow` to `Multiplicative (ZMod n)` for
`0 < n`. -/
theorem ncard_externalNeighborSet_prime_pow_zmod {n p β : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hβ : 0 < β) {x : Multiplicative (ZMod n)} (hx : orderOf x = p ^ β) :
    ((powerGraph (Multiplicative (ZMod n))).externalNeighborSet (generatorSet x)).ncard =
      (p ^ (n.factorization p) - p ^ (β - 1)) * (n / p ^ (n.factorization p)) -
        p ^ (β - 1) * (p - 2) := by
  have : NeZero n := ⟨hn.ne'⟩
  have := finite_multiplicative_zmod n
  have := isCyclic_multiplicative_zmod n
  simpa [natCard_multiplicative_zmod] using ncard_externalNeighborSet_prime_pow hp hβ hx

end PrimePowNeighborhoods

/-! ### 4. Monotonicity of Prime-Power Neighborhoods -/

section PrimePowMonotonicity

/-- In a finite cyclic group `G`, if `x` and `y` have prime-power orders `p ^ β` and `p ^ γ` with
`0 < β < γ`, then the external neighborhood cardinalities satisfy the exact difference formula
`((powerGraph G).externalNeighborSet (generatorSet x)).ncard -
  ((powerGraph G).externalNeighborSet (generatorSet y)).ncard =
  (p ^ (γ - 1) - p ^ (β - 1)) * (p - 2 + Nat.card G / p ^ ((Nat.card G).factorization p))`. -/
theorem ncard_externalNeighborSet_sub_of_prime_pow_lt {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p β γ : ℕ} (hp : p.Prime) (hβ : 0 < β) (hβγ : β < γ) {x y : G}
    (hx : orderOf x = p ^ β) (hy : orderOf y = p ^ γ) :
    ((powerGraph G).externalNeighborSet (generatorSet x)).ncard -
      ((powerGraph G).externalNeighborSet (generatorSet y)).ncard =
        (p ^ (γ - 1) - p ^ (β - 1)) *
          (p - 2 + Nat.card G / p ^ ((Nat.card G).factorization p)) := by
  have hn : 0 < Nat.card G := Nat.card_pos
  have hγ : 0 < γ := lt_trans hβ hβγ
  have hγα : γ ≤ (Nat.card G).factorization p :=
    (hp.pow_dvd_iff_le_factorization hn.ne').mp (hy ▸ orderOf_dvd_natCard y)
  have hβα : β ≤ (Nat.card G).factorization p := le_of_lt (lt_of_lt_of_le hβγ hγα)
  have hm_pos : 1 ≤ Nat.card G / p ^ ((Nat.card G).factorization p) :=
    Nat.div_pos (Nat.le_of_dvd hn (Nat.ordProj_dvd _ _)) (pow_pos hp.pos _)
  have hle_x := prime_pow_factor_sub_bound hp hβ hβα hm_pos
  have hle_y := prime_pow_factor_sub_bound hp hγ hγα hm_pos
  have hpow_βγ : p ^ (β - 1) ≤ p ^ (γ - 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hpow_γα : p ^ (γ - 1) ≤ p ^ ((Nat.card G).factorization p) :=
    Nat.pow_le_pow_right hp.pos (by omega)
  have hpow_βα : p ^ (β - 1) ≤ p ^ ((Nat.card G).factorization p) := hpow_βγ.trans hpow_γα
  have hp2 : 2 ≤ p := hp.two_le
  have hx_eq := ncard_externalNeighborSet_prime_pow hp hβ hx
  have hy_eq := ncard_externalNeighborSet_prime_pow hp hγ hy
  generalize Nat.card G / p ^ ((Nat.card G).factorization p) = m at hx_eq hy_eq hle_x hle_y ⊢
  generalize (Nat.card G).factorization p = α at hx_eq hy_eq hle_x hle_y hpow_γα hpow_βα ⊢
  have hadd :
      ((powerGraph G).externalNeighborSet (generatorSet y)).ncard +
        (p ^ (γ - 1) - p ^ (β - 1)) * (p - 2 + m) =
        ((powerGraph G).externalNeighborSet (generatorSet x)).ncard := by
    rw [← Nat.cast_inj (R := ℤ), hx_eq, hy_eq]
    push_cast [Nat.cast_sub hle_x, Nat.cast_sub hle_y, Nat.cast_sub hpow_βγ,
      Nat.cast_sub hpow_γα, Nat.cast_sub hpow_βα, Nat.cast_sub hp2]
    ring
  omega

/-- In a finite cyclic group `G`, if `x` and `y` have prime-power orders `p ^ β` and `p ^ γ` with
`0 < β < γ`, then the external neighborhood of `generatorSet y` is strictly smaller than the
external neighborhood of `generatorSet x`. -/
theorem ncard_externalNeighborSet_lt_of_prime_pow_lt {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p β γ : ℕ} (hp : p.Prime) (hβ : 0 < β) (hβγ : β < γ) {x y : G}
    (hx : orderOf x = p ^ β) (hy : orderOf y = p ^ γ) :
    ((powerGraph G).externalNeighborSet (generatorSet y)).ncard <
      ((powerGraph G).externalNeighborSet (generatorSet x)).ncard := by
  have hsub := ncard_externalNeighborSet_sub_of_prime_pow_lt hp hβ hβγ hx hy
  have hpow_lt : p ^ (β - 1) < p ^ (γ - 1) :=
    Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hm_pos : 1 ≤ Nat.card G / p ^ ((Nat.card G).factorization p) :=
    Nat.div_pos (Nat.le_of_dvd Nat.card_pos (Nat.ordProj_dvd _ _)) (pow_pos hp.pos _)
  have hprod_pos :
      0 < (p ^ (γ - 1) - p ^ (β - 1)) *
        (p - 2 + Nat.card G / p ^ ((Nat.card G).factorization p)) :=
    Nat.mul_pos (by omega) (by omega)
  omega

/-- Specialization of `ncard_externalNeighborSet_lt_of_prime_pow_lt` to
`Multiplicative (ZMod n)` for `0 < n`. -/
theorem ncard_externalNeighborSet_lt_of_prime_pow_lt_zmod {n p β γ : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hβ : 0 < β) (hβγ : β < γ) {x y : Multiplicative (ZMod n)}
    (hx : orderOf x = p ^ β) (hy : orderOf y = p ^ γ) :
    ((powerGraph (Multiplicative (ZMod n))).externalNeighborSet (generatorSet y)).ncard <
      ((powerGraph (Multiplicative (ZMod n))).externalNeighborSet (generatorSet x)).ncard := by
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite (Multiplicative (ZMod n)) := finite_multiplicative_zmod n
  have : IsCyclic (Multiplicative (ZMod n)) := isCyclic_multiplicative_zmod n
  exact ncard_externalNeighborSet_lt_of_prime_pow_lt hp hβ hβγ hx hy

end PrimePowMonotonicity

/-! ### 5. External-Neighborhood Cutset Criteria and `{2, 3}`-Order Neighborhood Formulas -/

section ExternalNeighborCutsetGeneral

/-- In any group `G`, if some element `z ∉ generatorSet x` is non-adjacent to `x` in
`Group.powerGraph G`, then the external neighborhood of `generatorSet x` is a vertex cutset
of `Group.powerGraph G` (separating `generatorSet x` from `z`). -/
theorem isVertexCutset_externalNeighborSet_generatorSet {G : Type*} [Group G] {x z : G}
    (hz : z ∉ generatorSet x) (hnadj : ¬ (powerGraph G).Adj x z) :
    (powerGraph G).IsVertexCutset ((powerGraph G).externalNeighborSet (generatorSet x)) := by
  let S : Set G := (powerGraph G).externalNeighborSet (generatorSet x)
  have hxS : x ∉ S := fun hxS ↦
    (((powerGraph G).mem_externalNeighborSet_iff).mp hxS).1 (self_mem_generatorSet x)
  have hzS : z ∉ S := by
    intro hzS
    obtain ⟨-, y, hy, hyz⟩ := ((powerGraph G).mem_externalNeighborSet_iff).mp hzS
    exact hnadj ((powerGraph_adj_iff_of_mem_generatorSet (self_mem_generatorSet x) hy hz).mpr hyz)
  refine (SimpleGraph.isVertexCutset_iff_exists_not_reachable (powerGraph G) S).mpr
    ⟨⟨x, hxS⟩, ⟨z, hzS⟩, ?_⟩
  rintro ⟨q⟩
  have hstay : ∀ {a b : (Sᶜ : Set G)},
      ((powerGraph G).induce Sᶜ).Walk a b → a.1 ∈ generatorSet x → b.1 ∈ generatorSet x := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons u v c huv w' ih =>
      intro hu
      have hadj : (powerGraph G).Adj u.1 v.1 := huv
      refine ih (by_contra fun hv ↦ ?_)
      exact v.2 (((powerGraph G).mem_externalNeighborSet_iff).mpr ⟨hv, u.1, hu, hadj⟩)
  exact hz (hstay q (self_mem_generatorSet x))

end ExternalNeighborCutsetGeneral

section CaseFourAndCutsetCyclic

private lemma isVertexCutset_externalNeighborSet_of_exists_order {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {x : G} {d : ℕ} (hd_dvd : d ∣ Nat.card G) (hne : orderOf x ≠ d)
    (hnd₁ : ¬ orderOf x ∣ d) (hnd₂ : ¬ d ∣ orderOf x) :
    (powerGraph G).IsVertexCutset ((powerGraph G).externalNeighborSet (generatorSet x)) := by
  obtain ⟨z, hz⟩ := orderSet_nonempty_of_dvd (G := G) hd_dvd
  have hz_notMem : z ∉ generatorSet x := by
    rw [generatorSet_eq_orderSet x, mem_orderSet_iff]
    exact fun h ↦ hne (h.symm.trans (mem_orderSet_iff.mp hz))
  have hnadj : ¬ (powerGraph G).Adj x z := by
    intro hadj
    rcases (powerGraph_adj_iff_dvd_of_mem_orderSet (mem_orderSet_iff.mpr rfl) hz hne).mp hadj
      with h | h
    · exact hnd₁ h
    · exact hnd₂ h
  exact isVertexCutset_externalNeighborSet_generatorSet hz_notMem hnadj

/-- In a finite cyclic group `G` whose order has at least two distinct prime factors, for any
element `x : G` of prime-power order `p ^ β` (`p.Prime`, `0 < β`), the external neighborhood of
`generatorSet x` is a vertex cutset of `Group.powerGraph G`. -/
theorem isVertexCutset_externalNeighborSet_prime_pow {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (h2 : 2 ≤ (Nat.card G).primeFactors.card) {p β : ℕ} (hp : p.Prime) (hβ : 0 < β) {x : G}
    (hx : orderOf x = p ^ β) :
    (powerGraph G).IsVertexCutset ((powerGraph G).externalNeighborSet (generatorSet x)) := by
  set s := (Nat.card G).primeFactors
  have herase_pos : 0 < (s.erase p).card := by
    by_cases hp_mem : p ∈ s
    · rw [Finset.card_erase_of_mem hp_mem]; omega
    · rw [Finset.erase_eq_of_notMem hp_mem]; omega
  obtain ⟨q, hq_erase⟩ := Finset.card_pos.mp herase_pos
  have hqp : q ≠ p := Finset.ne_of_mem_erase hq_erase
  obtain ⟨hq, hq_dvd, -⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hq_erase)
  have hnd₁ : ¬ p ^ β ∣ q := fun h ↦
    hqp ((hq.dvd_iff_eq hp.ne_one).mp ((dvd_pow_self p hβ.ne').trans h))
  have hnd₂ : ¬ q ∣ p ^ β := fun h ↦
    hqp ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow h)).symm
  exact isVertexCutset_externalNeighborSet_of_exists_order hq_dvd
    (by rw [hx]; exact fun heq ↦ hnd₂ (heq ▸ dvd_rfl)) (hx ▸ hnd₁) (hx ▸ hnd₂)

/-- In a finite cyclic group `G` with `Nat.card G ≠ 6`, for any element `x : G` of order `6`, the
external neighborhood of `generatorSet x` is a vertex cutset of `Group.powerGraph G`. -/
theorem isVertexCutset_externalNeighborSet_orderOf_six {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (hne6 : Nat.card G ≠ 6) {x : G} (hx : orderOf x = 6) :
    (powerGraph G).IsVertexCutset ((powerGraph G).externalNeighborSet (generatorSet x)) := by
  have hn_pos : 0 < Nat.card G := Nat.card_pos
  obtain ⟨k, hk⟩ := (hx ▸ orderOf_dvd_natCard x : 6 ∣ Nat.card G)
  have hk_ge2 : 2 ≤ k := by omega
  by_cases h2k : 2 ∣ k
  · obtain ⟨t, rfl⟩ := h2k
    exact isVertexCutset_externalNeighborSet_of_exists_order (⟨3 * t, by omega⟩ : 4 ∣ Nat.card G)
      (by rw [hx]; decide) (by rw [hx]; decide) (by rw [hx]; decide)
  · by_cases h3k : 3 ∣ k
    · obtain ⟨t, rfl⟩ := h3k
      exact isVertexCutset_externalNeighborSet_of_exists_order (⟨2 * t, by omega⟩ : 9 ∣ Nat.card G)
        (by rw [hx]; decide) (by rw [hx]; decide) (by rw [hx]; decide)
    · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
      have hp2 : p ≠ 2 := fun h ↦ h2k (h ▸ hpk)
      have hp3 : p ≠ 3 := fun h ↦ h3k (h ▸ hpk)
      have hp4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hp (by decide)
      have hp_ge5 : 5 ≤ p := by have := hp.two_le; omega
      have hnd₁ : ¬ 6 ∣ p := fun h ↦
        hp2 ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp ((by decide : 2 ∣ 6).trans h))
      have hnd₂ : ¬ p ∣ 6 := by
        intro h
        have hle6 : p ≤ 6 := Nat.le_of_dvd (by decide) h
        have hp6 : p ≠ 6 := fun h6 ↦ by subst h6; exact absurd hp (by decide)
        have hp5 : p = 5 := by omega
        subst hp5
        exact absurd h (by decide)
      exact isVertexCutset_externalNeighborSet_of_exists_order (hpk.trans ⟨6, by omega⟩)
        (by rw [hx]; omega) (hx ▸ hnd₁) (hx ▸ hnd₂)

/-- In a finite cyclic group `G` with `6 ∣ Nat.card G` and at least three distinct prime factors,
for any element `y : G` of order `2 ^ α₁ * 3 ^ α₂` (where `α₁ = (Nat.card G).factorization 2` and
`α₂ = (Nat.card G).factorization 3`), the external neighborhood of `generatorSet y` is a
vertex cutset of `Group.powerGraph G`. -/
theorem isVertexCutset_externalNeighborSet_two_pow_mul_three_pow {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (h6 : 6 ∣ Nat.card G) (h3 : 3 ≤ (Nat.card G).primeFactors.card) {y : G}
    (hy : orderOf y =
      2 ^ ((Nat.card G).factorization 2) * 3 ^ ((Nat.card G).factorization 3)) :
    (powerGraph G).IsVertexCutset ((powerGraph G).externalNeighborSet (generatorSet y)) := by
  set n := Nat.card G
  set s := n.primeFactors
  have hn : 0 < n := Nat.card_pos
  have hc₁ : 2 ≤ (s.erase 2).card := by
    have hle := Finset.card_erase_le (s := s) (a := 2)
    by_cases h2s : 2 ∈ s
    · rw [Finset.card_erase_of_mem h2s]; omega
    · rw [Finset.erase_eq_of_notMem h2s]; omega
  have hc₂ : 0 < ((s.erase 2).erase 3).card := by
    by_cases h3s : 3 ∈ s.erase 2
    · rw [Finset.card_erase_of_mem h3s]; omega
    · rw [Finset.erase_eq_of_notMem h3s]; omega
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hc₂
  have hp3 : p ≠ 3 := Finset.ne_of_mem_erase hp_mem
  have hp_e2 : p ∈ s.erase 2 := Finset.mem_of_mem_erase hp_mem
  have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp_e2
  obtain ⟨hp, hp_dvd, -⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp_e2)
  have hα₁ : 1 ≤ n.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn.ne' ((by decide : 2 ∣ 6).trans h6)
  have h2_ord : 2 ∣ orderOf y := by
    rw [hy]
    exact (dvd_pow_self 2 (by omega)).trans (dvd_mul_right _ _)
  have hnd₁ : ¬ orderOf y ∣ p := fun h ↦
    hp2 ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp (h2_ord.trans h))
  have hnd₂ : ¬ p ∣ orderOf y := by
    rw [hy]
    intro h
    rcases hp.dvd_mul.mp h with h2 | h3'
    · exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h2)).symm
    · exact hp3 ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h3')).symm
  exact isVertexCutset_externalNeighborSet_of_exists_order hp_dvd
    (fun heq ↦ hnd₁ (heq ▸ dvd_rfl)) hnd₁ hnd₂

/-- For any positive integer `n`, dividing `n` by
`2 ^ (n.factorization 2) * 3 ^ (n.factorization 3)` yields the product of
`q ^ (n.factorization q)` over `q ∈ (n.primeFactors.erase 2).erase 3`. -/
theorem nat_div_two_pow_mul_three_pow_eq_prod_erase {n : ℕ} (hn : 0 < n) :
    n / (2 ^ (n.factorization 2) * 3 ^ (n.factorization 3)) =
      ∏ q ∈ (n.primeFactors.erase 2).erase 3, q ^ (n.factorization q) := by
  rw [← Nat.div_div_eq_div_mul, nat_div_prime_pow_factorization_eq_prod_erase hn]
  by_cases h3 : 3 ∈ n.primeFactors.erase 2
  · have hmul := Finset.mul_prod_erase (n.primeFactors.erase 2)
      (fun q ↦ q ^ (n.factorization q)) h3
    have hpos : 0 < 3 ^ (n.factorization 3) := pow_pos (by decide) _
    rw [← hmul, Nat.mul_div_cancel_left _ hpos]
  · have h3_notMem : 3 ∉ n.primeFactors := fun h3n ↦
      h3 (Finset.mem_erase.mpr ⟨by decide, h3n⟩)
    have h0 : n.factorization 3 = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact h3_notMem
    rw [h0, pow_zero, Nat.div_one, Finset.erase_eq_of_notMem h3]

private lemma two_three_part_coprime_compl {n : ℕ} (hn : 0 < n) :
    (2 ^ (n.factorization 2) * 3 ^ (n.factorization 3)).Coprime
      (n / (2 ^ (n.factorization 2) * 3 ^ (n.factorization 3))) ∧
    (2 ^ (n.factorization 2) * 3 ^ (n.factorization 3)) *
      (n / (2 ^ (n.factorization 2) * 3 ^ (n.factorization 3))) = n := by
  set α₁ := n.factorization 2
  set α₂ := n.factorization 3
  set m' := n / (2 ^ α₁ * 3 ^ α₂)
  have h2_dvd : 2 ^ α₁ ∣ n := Nat.ordProj_dvd n 2
  have h3_dvd : 3 ^ α₂ ∣ n := Nat.ordProj_dvd n 3
  have hcop23 : (2 ^ α₁).Coprime (3 ^ α₂) := (by decide : (2 : ℕ).Coprime 3).pow α₁ α₂
  have h23_dvd : 2 ^ α₁ * 3 ^ α₂ ∣ n := hcop23.mul_dvd_of_dvd_of_dvd h2_dvd h3_dvd
  have hmul : (2 ^ α₁ * 3 ^ α₂) * m' = n := Nat.mul_div_cancel' h23_dvd
  have h2_not_dvd : ¬ 2 ∣ m' := fun h2m ↦ by
    have hm_dvd : m' ∣ n / 2 ^ α₁ := by
      change n / (2 ^ α₁ * 3 ^ α₂) ∣ n / 2 ^ α₁
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_dvd_of_dvd ((Nat.dvd_div_iff_mul_dvd h2_dvd).mpr h23_dvd)
    exact Nat.not_dvd_ordCompl Nat.prime_two hn.ne' (h2m.trans hm_dvd)
  have h3_not_dvd : ¬ 3 ∣ m' := fun h3m ↦ by
    have hm_dvd : m' ∣ n / 3 ^ α₂ := by
      change n / (2 ^ α₁ * 3 ^ α₂) ∣ n / 3 ^ α₂
      rw [mul_comm, ← Nat.div_div_eq_div_mul]
      exact Nat.div_dvd_of_dvd
        ((Nat.dvd_div_iff_mul_dvd h3_dvd).mpr (mul_comm (2 ^ α₁) _ ▸ h23_dvd))
    exact Nat.not_dvd_ordCompl Nat.prime_three hn.ne' (h3m.trans hm_dvd)
  exact ⟨(((Nat.prime_two.coprime_iff_not_dvd).mpr h2_not_dvd).pow_left α₁).mul_left
    (((Nat.prime_three.coprime_iff_not_dvd).mpr h3_not_dvd).pow_left α₂), hmul⟩

/-- In a finite cyclic group `G`, for any element `x : G` of order `6`, the cardinality of the
external neighborhood of `generatorSet x` in `Group.powerGraph G` equals
`2 + (2 ^ α₁ - 1) * (3 ^ α₂ - 1) * (Nat.card G / (2 ^ α₁ * 3 ^ α₂))`, where
`α₁ = (Nat.card G).factorization 2` and `α₂ = (Nat.card G).factorization 3`. -/
theorem ncard_externalNeighborSet_orderOf_six {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {x : G} (hx : orderOf x = 6) :
    ((powerGraph G).externalNeighborSet (generatorSet x)).ncard =
      2 + (2 ^ ((Nat.card G).factorization 2) - 1) *
        (3 ^ ((Nat.card G).factorization 3) - 1) *
        (Nat.card G / (2 ^ ((Nat.card G).factorization 2) *
          3 ^ ((Nat.card G).factorization 3))) := by
  set n := Nat.card G
  set α₁ := n.factorization 2
  set α₂ := n.factorization 3
  set m' := n / (2 ^ α₁ * 3 ^ α₂)
  have hn : 0 < n := Nat.card_pos
  have h6 : 6 ∣ n := hx ▸ orderOf_dvd_natCard x
  have hα₁ : 1 ≤ α₁ :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn.ne' ((by decide : 2 ∣ 6).trans h6)
  have hα₂ : 1 ≤ α₂ :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn.ne' ((by decide : 3 ∣ 6).trans h6)
  obtain ⟨hcop_m, hmul_n⟩ := two_three_part_coprime_compl hn
  have hcop23 : (2 ^ α₁).Coprime (3 ^ α₂) := (by decide : (2 : ℕ).Coprime 3).pow α₁ α₂
  have h2_dvd : 2 ^ 1 ∣ 2 ^ α₁ := Nat.pow_dvd_pow 2 hα₁
  have h3_dvd : 3 ^ 1 ∣ 3 ^ α₂ := Nat.pow_dvd_pow 3 hα₂
  have hsum :
      ∑ d ∈ (n / 6).divisors, (n / d).totient =
        (2 ^ α₁ - 1) * (3 ^ α₂ - 1) * m' := by
    have h6_eq : (2 ^ 1 * 3 ^ 1) * 1 = 6 := by decide
    rw [← hmul_n, ← h6_eq, sum_divisors_div_mul_totient hcop_m (mul_dvd_mul h2_dvd h3_dvd)
      (one_dvd m'), sum_divisors_div_mul_totient hcop23 h2_dvd h3_dvd,
      sum_divisors_prime_pow_div_prime_pow_totient Nat.prime_two (by decide) hα₁,
      sum_divisors_prime_pow_div_prime_pow_totient Nat.prime_three (by decide) hα₂,
      sum_divisors_div_one_totient]
    rfl
  have htot6 : (6 : ℕ).totient = 2 := by decide
  rw [ncard_externalNeighborSet_generatorSet x, hx, hsum, htot6]
  omega

/-- In a finite cyclic group `G` with `6 ∣ Nat.card G`, for any element `y : G` of order
`2 ^ α₁ * 3 ^ α₂` (where `α₁ = (Nat.card G).factorization 2` and
`α₂ = (Nat.card G).factorization 3`), the cardinality of the external neighborhood of
`generatorSet y` in `Group.powerGraph G` equals
`2 ^ α₁ * 3 ^ (α₂ - 1) + (2 ^ α₁ * 3 ^ α₂).totient * (Nat.card G / (2 ^ α₁ * 3 ^ α₂))`. -/
theorem ncard_externalNeighborSet_two_pow_mul_three_pow {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (h6 : 6 ∣ Nat.card G) {y : G}
    (hy : orderOf y =
      2 ^ ((Nat.card G).factorization 2) * 3 ^ ((Nat.card G).factorization 3)) :
    ((powerGraph G).externalNeighborSet (generatorSet y)).ncard =
      2 ^ ((Nat.card G).factorization 2) * 3 ^ ((Nat.card G).factorization 3 - 1) +
        (2 ^ ((Nat.card G).factorization 2) * 3 ^ ((Nat.card G).factorization 3)).totient *
          (Nat.card G / (2 ^ ((Nat.card G).factorization 2) *
            3 ^ ((Nat.card G).factorization 3))) := by
  set n := Nat.card G
  set α₁ := n.factorization 2
  set α₂ := n.factorization 3
  set a := 2 ^ α₁ * 3 ^ α₂
  set m' := n / a
  have hn : 0 < n := Nat.card_pos
  have hα₁ : 1 ≤ α₁ :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn.ne' ((by decide : 2 ∣ 6).trans h6)
  have hα₂ : 1 ≤ α₂ :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn.ne' ((by decide : 3 ∣ 6).trans h6)
  obtain ⟨hcop_m, hmul_n⟩ := two_three_part_coprime_compl hn
  have ha_pos : 0 < a := Nat.mul_pos (pow_pos (by decide) α₁) (pow_pos (by decide) α₂)
  have hsum : ∑ d ∈ (n / a).divisors, (n / d).totient = a.totient * m' := by
    have ha_one : a * 1 = a := mul_one a
    rw [← hmul_n, ← ha_one, sum_divisors_div_mul_totient hcop_m dvd_rfl (one_dvd m'),
      ha_one, sum_divisors_div_self_totient ha_pos, sum_divisors_div_one_totient]
  have hcop23 : (2 ^ α₁).Coprime (3 ^ α₂) := (by decide : (2 : ℕ).Coprime 3).pow α₁ α₂
  have htot_a : a.totient = 2 ^ α₁ * 3 ^ (α₂ - 1) := by
    have h2_pow : 2 ^ (α₁ - 1) * 2 = 2 ^ α₁ := by
      rw [← pow_succ, show α₁ - 1 + 1 = α₁ by omega]
    rw [Nat.totient_mul hcop23, Nat.totient_prime_pow Nat.prime_two hα₁,
      Nat.totient_prime_pow Nat.prime_three hα₂]
    calc (2 ^ (α₁ - 1) * (2 - 1)) * (3 ^ (α₂ - 1) * (3 - 1))
        = (2 ^ (α₁ - 1) * 2) * 3 ^ (α₂ - 1) := by ring
      _ = 2 ^ α₁ * 3 ^ (α₂ - 1) := by rw [h2_pow]
  have ha_eq : a = 3 * (2 ^ α₁ * 3 ^ (α₂ - 1)) := by
    have h3_pow : 3 ^ (α₂ - 1) * 3 = 3 ^ α₂ := by
      rw [← pow_succ, show α₂ - 1 + 1 = α₂ by omega]
    calc a = 2 ^ α₁ * (3 ^ (α₂ - 1) * 3) := by rw [h3_pow]
      _ = 3 * (2 ^ α₁ * 3 ^ (α₂ - 1)) := by ring
  rw [ncard_externalNeighborSet_generatorSet y, hy, hsum, htot_a]
  omega

end CaseFourAndCutsetCyclic

end Papers.arxiv_2504_00571
