module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Teng Liu, Aleksa Milojević,
   Benny Sudakov, "Cyclic Subsets of Tournaments", arXiv:2508.03634,
   https://arxiv.org/abs/2508.03634v1, DOI: https://doi.org/10.1002/rsa.70056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.Digraph.TournamentSemidegree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2508_03634.Defs

import Papers.arxiv_2508_03634.DegreeConcentration

/-!
# Good Partitions, Connectors, and Almost-Directed Cuts in Tournaments (`arXiv:2508.03634`)

This module formalizes the structural cleaning procedure, deterministic Hamiltonicity criterion,
bad-event probability bounds, connector and arc-matching Hamiltonicity bounds, and extremal
3-part rotational-tournament non-vacuity witness for tournaments containing almost-directed cuts
from Hunter, Liu, Milojević, and Sudakov, *Cyclic subsets of tournaments*
(`arXiv:2508.03634`, Section 2 and Section 4):

1. **Cleaning almost-directed cuts into `ε ^ (1 / 3)`-good partitions**:
   quantitative finiteness-threshold-free existence
   `IsTournament.exists_isEpsGoodPartition_rpow` (valid on every finite vertex type `V`
   without any `N ≤ Fintype.card V` lower bound, since strong connectivity under
   `(Fintype.card V + 2) / 4 ≤ T.minSemidegree` forces at least `1` backward arc across any
   balanced bipartition and hence `2 ≤ √ε * Fintype.card V`) together with the existential
   small-constant formulation `IsTournament.exists_eps_goodPartition`.
2. **Deterministic Hamiltonicity away from bad events**:
   `IsTournament.isHamiltonian_induce_of_not_badEvents`, proving that if `S : Set V`
   avoids `badEvent1`–`badEvent4` relative to an `ε`-good partition `(A, B, X)` of a finite
   tournament `T`, then `T.induce S` is Hamiltonian via Moon–Camion and `3 / 10`-semidegree
   Hamiltonicity on `A ∩ S` and `B ∩ S`.
3. **Bad-event tail bounds and Hamiltonicity via connectors or backward matchings**:
   reusable set-Bernoulli upper bounds `eventually_setBernoulli_badEvent1_le`,
   `eventually_setBernoulli_badEvent2_le`, and
   `eventually_setBernoulli_badEvent3_le`, the backward arc-matching bound
   `IsTournament.eventually_setBernoulli_isHamiltonian_of_hasArcMatchingBetween`, and the
   `k`-connector bounds `IsTournament.eventually_setBernoulli_isHamiltonian_of_connectors`,
   `IsTournament.eventually_setBernoulli_isHamiltonian_of_ncard_isConnector`, and
   `IsTournament.exists_sigma_eventually_setBernoulli_isHamiltonian_of_isConnector`.
4. **Extremal cyclic 3-part rotational tournament witness**:
   `cyclicConnectorTournament` on `Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit` (`4 * k + 3`
   vertices, `minSemidegree = k + 1 = ((4 * k + 3) + 2) / 4`), with
   `exists_cyclicConnectorTournament_goodPartition_witness` jointly inhabiting the
   hypotheses of the good-partition, deterministic Hamiltonicity, and connector theorems.

## Main declarations

- `IsTournament.exists_isEpsGoodPartition_rpow`,
  `IsTournament.exists_eps_goodPartition`
- `IsTournament.isHamiltonian_induce_of_not_badEvents`
- `eventually_setBernoulli_badEvent1_le`,
  `eventually_setBernoulli_badEvent2_le`,
  `eventually_setBernoulli_badEvent3_le`
- `IsTournament.eventually_setBernoulli_isHamiltonian_of_hasArcMatchingBetween`,
  `IsTournament.eventually_setBernoulli_isHamiltonian_of_connectors`,
  `IsTournament.eventually_setBernoulli_isHamiltonian_of_ncard_isConnector`,
  `IsTournament.exists_sigma_eventually_setBernoulli_isHamiltonian_of_isConnector`
- `cyclicConnectorTournament`, `isTournament_cyclicConnectorTournament`,
  `minSemidegree_cyclicConnectorTournament`,
  `exists_cyclicConnectorTournament_goodPartition_witness`

## Source correspondence

- `main.tex`:
  - `\label{lemma:good partitions exist}` (lines 325–327 and 428–447):
    `IsTournament.exists_isEpsGoodPartition_rpow`,
    `IsTournament.exists_eps_goodPartition`.
  - `\label{claim:proving hamiltonicity}` (lines 451–472):
    `IsTournament.isHamiltonian_induce_of_not_badEvents`.
  - `\label{lemma:using connectors}` (lines 332–339 and 476–516):
    `eventually_setBernoulli_badEvent1_le`,
    `eventually_setBernoulli_badEvent2_le`,
    `eventually_setBernoulli_badEvent3_le`,
    `IsTournament.eventually_setBernoulli_isHamiltonian_of_hasArcMatchingBetween`,
    `IsTournament.eventually_setBernoulli_isHamiltonian_of_connectors`,
    `IsTournament.eventually_setBernoulli_isHamiltonian_of_ncard_isConnector`,
    `IsTournament.exists_sigma_eventually_setBernoulli_isHamiltonian_of_isConnector`.
  - Section 1 extremal construction (lines 105–130, `t = 1`):
    `cyclicConnectorTournament`, `isTournament_cyclicConnectorTournament`,
    `minSemidegree_cyclicConnectorTournament`,
    `exists_cyclicConnectorTournament_goodPartition_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03634

open Digraph Finset Function MeasureTheory ProbabilityTheory Relation Set
open scoped ProbabilityTheory

/-! ### 1. Existence of `ε ^ (1 / 3)`-Good Partitions from Almost-Directed Cuts -/

section GoodPartitionsExist

private lemma ncard_inter_le_add_sdiff {V : Type*} [DecidableEq V]
    (U : Set V) (A A₀ : Finset V) :
    (U ∩ (A₀ : Set V)).ncard ≤ (U ∩ (A : Set V)).ncard + (A₀ \ A).card := by
  have hsub : U ∩ (A₀ : Set V) ⊆ (U ∩ (A : Set V)) ∪ ((A₀ \ A : Finset V) : Set V) := by
    intro x ⟨hxU, hxA₀⟩
    by_cases hxA : x ∈ A
    · exact .inl ⟨hxU, Finset.mem_coe.mpr hxA⟩
    · exact .inr (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hxA₀, hxA⟩))
  have hfin : ((U ∩ (A : Set V)) ∪ ((A₀ \ A : Finset V) : Set V)).Finite :=
    (A.finite_toSet.subset Set.inter_subset_right).union (A₀ \ A).finite_toSet
  calc
    (U ∩ (A₀ : Set V)).ncard
      ≤ ((U ∩ (A : Set V)) ∪ ((A₀ \ A : Finset V) : Set V)).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (U ∩ (A : Set V)).ncard + ((A₀ \ A : Finset V) : Set V).ncard := Set.ncard_union_le _ _
    _ = (U ∩ (A : Set V)).ncard + (A₀ \ A).card := by rw [Set.ncard_coe_finset]

private lemma two_le_sqrt_mul_card_of_balanced {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hdeg : (Fintype.card V + 2) / 4 ≤ D.minSemidegree)
    {ε : ℝ} (hε₀ : 0 < ε) {A₀ B₀ : Finset V} (hbal : IsBalancedBipartition A₀ B₀)
    (hBA : (D.arcCountBetween B₀ A₀ : ℝ) ≤ ε * (A₀.card : ℝ) * (B₀.card : ℝ)) :
    2 ≤ Real.sqrt ε * (Fintype.card V : ℝ) ∧
      4 * ((A₀.card : ℝ) * (B₀.card : ℝ)) ≤ (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨hA₀_ne, hB₀_ne, hdisj, huniv, -, -⟩ := isBalancedBipartition_iff.mp hbal
  have hstrong : D.IsStronglyConnected := hD.isStronglyConnected_of_div_four_le_minSemidegree hdeg
  have hBA_pos : 1 ≤ D.arcCountBetween B₀ A₀ := by
    by_contra hlt
    exact (isDirectedCut_iff.mpr ⟨hA₀_ne, hB₀_ne, hdisj, huniv, by omega⟩).not_isStronglyConnected
      hstrong
  have hsum_r : (A₀.card : ℝ) + (B₀.card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast hbal.card_add_card
  have hprod_le : 4 * ((A₀.card : ℝ) * (B₀.card : ℝ)) ≤ (Fintype.card V : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((A₀.card : ℝ) - (B₀.card : ℝ)), hsum_r]
  have hBA_one : (1 : ℝ) ≤ (D.arcCountBetween B₀ A₀ : ℝ) := by exact_mod_cast hBA_pos
  have hδn_nn : 0 ≤ Real.sqrt ε * (Fintype.card V : ℝ) := by positivity
  have hδn_sq : 4 ≤ (Real.sqrt ε * (Fintype.card V : ℝ)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left
      (show (A₀.card : ℝ) * (B₀.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 4 by linarith) hε₀.le
    nlinarith [Real.sq_sqrt hε₀.le]
  exact ⟨by nlinarith, hprod_le⟩

/-- One-sided vertex-cleaning step for a balanced bipartition `(A₀, B₀)` of a tournament `D` with
`(Fintype.card V + 2) / 4 ≤ D.minSemidegree` and `e_D(B₀, A₀) ≤ ε * |A₀| * |B₀|`: removing low
internal-indegree and low internal-outdegree vertices from `A₀` removes at most
`53 * √ε * Fintype.card V` vertices and leaves a nonempty subset `A ⊆ A₀` satisfying
`Fintype.card V / 6 ≤ ((D.induce A).minSemidegree : ℝ)`. -/
private lemma clean_balanced_part {V : Type*} [Fintype V] {D : Digraph V} (hD : D.IsTournament)
    (hdeg : (Fintype.card V + 2) / 4 ≤ D.minSemidegree)
    {ε : ℝ} (hε₀ : 0 < ε) (hδ_le : Real.sqrt ε ≤ 1 / 1600)
    {A₀ B₀ : Finset V} (hbal : IsBalancedBipartition A₀ B₀)
    (hBA : (D.arcCountBetween B₀ A₀ : ℝ) ≤ ε * (A₀.card : ℝ) * (B₀.card : ℝ)) :
    2 ≤ Real.sqrt ε * (Fintype.card V : ℝ) ∧
      ∃ A : Finset V, A ⊆ A₀ ∧
        (A₀.card : ℝ) - 53 * Real.sqrt ε * (Fintype.card V : ℝ) ≤ (A.card : ℝ) ∧
        (Fintype.card V : ℝ) / 6 ≤ ((D.induce (A : Set V)).minSemidegree : ℝ) := by
  classical
  obtain ⟨h2_le_δn, hprod_le⟩ := two_le_sqrt_mul_card_of_balanced hD hdeg hε₀ hbal hBA
  refine ⟨h2_le_δn, ?_⟩
  obtain ⟨hA₀_ne, -, hdisj, huniv, hAB_bal, hBA_bal⟩ := isBalancedBipartition_iff.mp hbal
  have hsum_nat : A₀.card + B₀.card = Fintype.card V := hbal.card_add_card
  set n : ℝ := (Fintype.card V : ℝ)
  set δ : ℝ := Real.sqrt ε
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hε₀
  have hδ_sq : δ ^ 2 = ε := Real.sq_sqrt hε₀.le
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by have := hbal.two_le_card; omega)
  let A_minus : Finset V :=
    A₀.filter fun v ↦ ((D.inNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) ≤ (1 / 4 - 2 * δ) * n
  let A_plus : Finset V :=
    A₀.filter fun v ↦ ((D.outNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) ≤ n / 5
  have hin_split : ∀ v : V, D.inDegree v =
      (D.inNeighborSet v ∩ (A₀ : Set V)).ncard + (D.inNeighborSet v ∩ (B₀ : Set V)).ncard := by
    intro v
    have heq : D.inNeighborSet v =
        (D.inNeighborSet v ∩ (A₀ : Set V)) ∪ (D.inNeighborSet v ∩ (B₀ : Set V)) := by
      rw [← Set.inter_union_distrib_left, huniv, Set.inter_univ]
    have hd : Disjoint (D.inNeighborSet v ∩ (A₀ : Set V)) (D.inNeighborSet v ∩ (B₀ : Set V)) :=
      (Finset.disjoint_coe.mpr hdisj).mono Set.inter_subset_right Set.inter_subset_right
    conv_lhs => rw [inDegree_eq_ncard, heq]
    exact Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)
  have hA_minus_inB : ∀ v ∈ A_minus, δ * n ≤ ((D.inNeighborSet v ∩ (B₀ : Set V)).ncard : ℝ) := by
    intro v hv
    have hdeg_v : Fintype.card V ≤ 4 * D.inDegree v + 1 := by
      have := hdeg.trans (D.minSemidegree_le_inDegree v); omega
    have hin_r : (Fintype.card V : ℝ) ≤ 4 * (D.inDegree v : ℝ) + 1 := by exact_mod_cast hdeg_v
    have hsp : (D.inDegree v : ℝ) = ((D.inNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) +
        ((D.inNeighborSet v ∩ (B₀ : Set V)).ncard : ℝ) := by exact_mod_cast hin_split v
    linarith [(Finset.mem_filter.mp hv).2]
  have hA_minus_card : (A_minus.card : ℝ) ≤ δ * n / 4 := by
    have hsum_in : (A_minus.card : ℝ) * (δ * n) ≤ (D.arcCountBetween B₀ A₀ : ℝ) := by
      calc
        (A_minus.card : ℝ) * (δ * n) = ∑ _v ∈ A_minus, δ * n := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ A_minus, ((D.inNeighborSet v ∩ (B₀ : Set V)).ncard : ℝ) :=
          Finset.sum_le_sum hA_minus_inB
        _ ≤ ∑ v ∈ A₀, ((D.inNeighborSet v ∩ (B₀ : Set V)).ncard : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A₀)
            (fun _ _ _ ↦ Nat.cast_nonneg _)
        _ = (D.arcCountBetween B₀ A₀ : ℝ) := by
          exact_mod_cast (D.arcCountBetween_eq_sum_inNeighbor B₀ A₀).symm
    have hmul := mul_le_mul_of_nonneg_left
      (show (A₀.card : ℝ) * (B₀.card : ℝ) ≤ n ^ 2 / 4 by linarith) hε₀.le
    have hBA_bound : (D.arcCountBetween B₀ A₀ : ℝ) ≤ (δ * n / 4) * (δ * n) := by
      nlinarith [hδ_sq]
    exact le_of_mul_le_mul_right (hsum_in.trans hBA_bound) (mul_pos hδ_pos hn_pos)
  have hA₀_lo : n / 2 - 1 / 2 ≤ (A₀.card : ℝ) := by
    have hr : (Fintype.card V : ℝ) ≤ 2 * (A₀.card : ℝ) + 1 := by exact_mod_cast (by omega)
    linarith
  have hA₀_hi : (A₀.card : ℝ) ≤ n / 2 + 1 / 2 := by
    have hr : 2 * (A₀.card : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by exact_mod_cast (by omega)
    linarith
  have hA₀_deg_sum : ∀ v ∈ A₀, ((D.outNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) +
      ((D.inNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) = (A₀.card : ℝ) - 1 := by
    intro v hv
    have hsum_u := (hD.induce (A₀ : Set V)).outDegree_add_inDegree ⟨v, Finset.mem_coe.mpr hv⟩
    rw [outDegree_induce_eq_ncard, inDegree_induce_eq_ncard, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Set.ncard_coe_finset] at hsum_u
    have hreal : ((D.outNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) +
        ((D.inNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) = ((A₀.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast hsum_u
    rw [hreal, Nat.cast_sub (Finset.one_le_card.mpr hA₀_ne), Nat.cast_one]
  have hptwise : ∀ v ∈ A₀,
      ((D.outNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) + (if v ∈ A_plus then n / 20 else 0) ≤
        (1 / 4 + 2 * δ) * n + (if v ∈ A_minus then n / 4 else 0) := by
    intro v hv
    by_cases hvp : v ∈ A_plus
    · have hnn : (0 : ℝ) ≤ if v ∈ A_minus then n / 4 else 0 := by split_ifs <;> positivity
      simp only [hvp, ↓reduceIte]
      linarith [(Finset.mem_filter.mp hvp).2, mul_pos hδ_pos hn_pos]
    · simp only [hvp, ↓reduceIte, add_zero]
      by_cases hvm : v ∈ A_minus
      · simp only [hvm, ↓reduceIte]
        linarith [hA₀_deg_sum v hv, mul_pos hδ_pos hn_pos,
          (Nat.cast_nonneg (D.inNeighborSet v ∩ (A₀ : Set V)).ncard : (0 : ℝ) ≤ _)]
      · simp only [hvm, ↓reduceIte, add_zero]
        have hin_gt : (1 / 4 - 2 * δ) * n < ((D.inNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) :=
          lt_of_not_ge fun hle ↦ hvm (Finset.mem_filter.mpr ⟨hv, hle⟩)
        linarith [hA₀_deg_sum v hv]
  have hA_plus_card : (A_plus.card : ℝ) ≤ 52 * δ * n := by
    have hsum_pt := Finset.sum_le_sum hptwise
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ A₀), Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ A₀), Finset.sum_const,
      nsmul_eq_mul] at hsum_pt
    have hsum_out : ∑ v ∈ A₀, ((D.outNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) =
        (A₀.card : ℝ) * ((A₀.card : ℝ) - 1) / 2 := by
      have hnat : ∑ v ∈ A₀, (D.outNeighborSet v ∩ (A₀ : Set V)).ncard = A₀.card.choose 2 := by
        rw [← D.arcCountBetween_eq_sum_outNeighbor A₀ A₀, hD.arcCountBetween_self_eq_choose_two A₀]
      have h2 : 2 * A₀.card.choose 2 = A₀.card * (A₀.card - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self A₀.card)
      have hr1 : (∑ v ∈ A₀, ((D.outNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ)) =
          (A₀.card.choose 2 : ℝ) := by exact_mod_cast hnat
      have hcast : ((2 * A₀.card.choose 2 : ℕ) : ℝ) = ((A₀.card * (A₀.card - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub (Finset.one_le_card.mpr hA₀_ne), Nat.cast_one] at hcast
      linarith
    rw [hsum_out] at hsum_pt
    have hA₀_le_n : (A₀.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Finset.card_le_univ A₀
    have hgap : (1 / 4 + 2 * δ) * n - ((A₀.card : ℝ) - 1) / 2 ≤ (5 / 2) * δ * n := by linarith
    have hmul_gap : (A₀.card : ℝ) * ((1 / 4 + 2 * δ) * n - ((A₀.card : ℝ) - 1) / 2) ≤
        n * ((5 / 2) * δ * n) := by
      by_cases hnn : 0 ≤ (1 / 4 + 2 * δ) * n - ((A₀.card : ℝ) - 1) / 2
      · exact mul_le_mul hA₀_le_n hgap hnn hn_pos.le
      · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.mp hnn).le).trans
          (by positivity)
    have hminus_term : (A_minus.card : ℝ) * (n / 4) ≤ (δ * n / 4) * (n / 4) :=
      mul_le_mul_of_nonneg_right hA_minus_card (by positivity)
    exact le_of_mul_le_mul_right (show (A_plus.card : ℝ) * (n / 20) ≤ (52 * δ * n) * (n / 20) by
      nlinarith) (by positivity)
  let A : Finset V := A₀ \ (A_minus ∪ A_plus)
  have hA_sub : A ⊆ A₀ := Finset.sdiff_subset
  have hsdiff_eq : A₀ \ A = A_minus ∪ A_plus := by
    ext v; simp only [A, Finset.mem_sdiff, Finset.mem_union, A_minus, A_plus, Finset.mem_filter]
    tauto
  have hsdiff_card : ((A₀ \ A).card : ℝ) ≤ 53 * δ * n := by
    rw [hsdiff_eq]
    have hle_u : ((A_minus ∪ A_plus).card : ℝ) ≤ (A_minus.card : ℝ) + (A_plus.card : ℝ) := by
      exact_mod_cast Finset.card_union_le A_minus A_plus
    linarith [mul_pos hδ_pos hn_pos]
  have hcard_split : ((A₀ \ A).card : ℝ) + (A.card : ℝ) = (A₀.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hA_sub
  have hA_card_lb : (A₀.card : ℝ) - 53 * δ * n ≤ (A.card : ℝ) := by linarith
  have hA_ne : (A : Set V).Nonempty := by
    have hA_pos_r : (0 : ℝ) < (A.card : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hδ_le hn_pos.le]
    exact Finset.coe_nonempty.mpr (Finset.card_pos.mp (Nat.cast_pos.mp hA_pos_r))
  refine ⟨A, hA_sub, hA_card_lb, ?_⟩
  rw [← induceMinSemidegree_coe, real_le_induceMinSemidegree_iff hA_ne]
  intro v hvA
  have hv_mem : v ∈ A := Finset.mem_coe.mp hvA
  have hvA₀ : v ∈ A₀ := hA_sub hv_mem
  have houtA₀_gt : n / 5 < ((D.outNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) :=
    lt_of_not_ge fun hle ↦ (Finset.mem_sdiff.mp hv_mem).2
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvA₀, hle⟩))
  have hinA₀_gt : (1 / 4 - 2 * δ) * n < ((D.inNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) :=
    lt_of_not_ge fun hle ↦ (Finset.mem_sdiff.mp hv_mem).2
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvA₀, hle⟩))
  have hout_r : ((D.outNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) ≤
      ((D.outNeighborSet v ∩ (A : Set V)).ncard : ℝ) + ((A₀ \ A).card : ℝ) := by
    exact_mod_cast ncard_inter_le_add_sdiff (D.outNeighborSet v) A A₀
  have hin_r : ((D.inNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) ≤
      ((D.inNeighborSet v ∩ (A : Set V)).ncard : ℝ) + ((A₀ \ A).card : ℝ) := by
    exact_mod_cast ncard_inter_le_add_sdiff (D.inNeighborSet v) A A₀
  have hδn_le : δ * n ≤ (1 / 1600) * n := mul_le_mul_of_nonneg_right hδ_le hn_pos.le
  exact ⟨by linarith, by linarith⟩

/-- **Quantitative good-partition existence**: for every `0 < ε ≤ (1 / 200) ^ 6` and every finite
tournament `T` satisfying `(Fintype.card V + 2) / 4 ≤ T.minSemidegree`, any balanced bipartition
`(A₀, B₀)` with `(1 - ε) * |A₀| * |B₀| ≤ e_T(A₀, B₀)` can be cleaned into an
`ε ^ (1 / 3 : ℝ)`-good partition `(A, B, X)` satisfying `|V| / 6 ≤ δ^0(T[A])` and
`|V| / 6 ≤ δ^0(T[B])` (with no lower-bound threshold `N ≤ Fintype.card V` required). -/
theorem IsTournament.exists_isEpsGoodPartition_rpow
    {V : Type*} [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    (hdeg : (Fintype.card V + 2) / 4 ≤ T.minSemidegree)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ (1 / 200 : ℝ) ^ 6)
    {A₀ B₀ : Finset V} (hbal : IsBalancedBipartition A₀ B₀)
    (harc : (1 - ε) * (A₀.card : ℝ) * (B₀.card : ℝ) ≤ (T.arcCountBetween A₀ B₀ : ℝ)) :
    ∃ A B X : Finset V, IsEpsGoodPartition T (ε ^ (1 / 3 : ℝ)) A B X ∧
      (Fintype.card V : ℝ) / 6 ≤ ((T.induce (A : Set V)).minSemidegree : ℝ) ∧
      (Fintype.card V : ℝ) / 6 ≤ ((T.induce (B : Set V)).minSemidegree : ℝ) := by
  classical
  set η : ℝ := ε ^ (1 / 6 : ℝ)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hε₀ (1 / 6 : ℝ)
  have hη_le : η ≤ 1 / 200 :=
    (Real.rpow_le_rpow hε₀.le hε₁ (by norm_num)).trans_eq (by
      rw [← Real.rpow_natCast (1 / 200 : ℝ) 6, ← Real.rpow_mul (by norm_num)]; norm_num)
  have hη2 : η ^ 2 = ε ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast η 2, ← Real.rpow_mul hε₀.le]; norm_num
  have hη3 : η ^ 3 = Real.sqrt ε := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast η 3, ← Real.rpow_mul hε₀.le]; norm_num
  have hη6 : η ^ 6 = ε := by
    rw [← Real.rpow_natCast η 6, ← Real.rpow_mul hε₀.le]; norm_num
  have hδ_le : Real.sqrt ε ≤ 1 / 1600 := by
    rw [← hη3]
    linarith [pow_le_pow_left₀ hη_pos.le hη_le 3, show (1 / 200 : ℝ) ^ 3 ≤ 1 / 1600 by norm_num]
  obtain ⟨hA₀_ne, hB₀_ne, hdisj₀, -, hAB_bal, hBA_bal⟩ := isBalancedBipartition_iff.mp hbal
  have hsum_nat : A₀.card + B₀.card = Fintype.card V := hbal.card_add_card
  have htot₀ : (T.arcCountBetween A₀ B₀ : ℝ) + (T.arcCountBetween B₀ A₀ : ℝ) =
      (A₀.card : ℝ) * (B₀.card : ℝ) := by
    exact_mod_cast hT.arcCountBetween_add_symm_eq_mul hdisj₀
  have hBA : (T.arcCountBetween B₀ A₀ : ℝ) ≤ ε * (A₀.card : ℝ) * (B₀.card : ℝ) := by linarith
  obtain ⟨h2_le_δn, A, hA_sub, hA_lb, hdegA⟩ := clean_balanced_part hT hdeg hε₀ hδ_le hbal hBA
  have hTrev : T.reverse.IsTournament := isTournament_reverse_iff.mpr hT
  have hdeg_rev : (Fintype.card V + 2) / 4 ≤ T.reverse.minSemidegree := by
    simpa [minSemidegree_reverse] using hdeg
  have hBA_rev : (T.reverse.arcCountBetween A₀ B₀ : ℝ) ≤ ε * (B₀.card : ℝ) * (A₀.card : ℝ) := by
    rw [arcCountBetween_reverse]
    linarith [show ε * (A₀.card : ℝ) * (B₀.card : ℝ) = ε * (B₀.card : ℝ) * (A₀.card : ℝ) by ring]
  obtain ⟨-, B, hB_sub, hB_lb, hdegB_rev⟩ :=
    clean_balanced_part hTrev hdeg_rev hε₀ hδ_le hbal.symm hBA_rev
  have hdegB : (Fintype.card V : ℝ) / 6 ≤ ((T.induce (B : Set V)).minSemidegree : ℝ) := by
    simpa only [← reverse_induce, minSemidegree_reverse] using hdegB_rev
  let X : Finset V := Finset.univ \ (A ∪ B)
  have hAB : Disjoint A B := hdisj₀.mono hA_sub hB_sub
  have hAX : Disjoint A X := disjoint_sdiff_self_right.mono_left Finset.subset_union_left
  have hBX : Disjoint B X := disjoint_sdiff_self_right.mono_left Finset.subset_union_right
  have huniv : (A : Set V) ∪ (B : Set V) ∪ (X : Set V) = Set.univ := by
    ext v; simp only [Set.mem_union, Finset.mem_coe, X, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_union, Set.mem_univ, iff_true]; tauto
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by have := hbal.two_le_card; omega)
  have hA₀_lo : n / 2 - 1 / 2 ≤ (A₀.card : ℝ) := by
    have hr : (Fintype.card V : ℝ) ≤ 2 * (A₀.card : ℝ) + 1 := by exact_mod_cast (by omega)
    linarith
  have hB₀_lo : n / 2 - 1 / 2 ≤ (B₀.card : ℝ) := by
    have hr : (Fintype.card V : ℝ) ≤ 2 * (B₀.card : ℝ) + 1 := by exact_mod_cast (by omega)
    linarith
  have hA₀_hi : (A₀.card : ℝ) ≤ (2 / 3) * n := by
    have hA1 : 1 ≤ A₀.card := Finset.one_le_card.mpr hA₀_ne
    have hB1 : 1 ≤ B₀.card := Finset.one_le_card.mpr hB₀_ne
    have hr : 3 * (A₀.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by exact_mod_cast (by omega)
    linarith
  have hB₀_hi : (B₀.card : ℝ) ≤ (2 / 3) * n := by
    have hA1 : 1 ≤ A₀.card := Finset.one_le_card.mpr hA₀_ne
    have hB1 : 1 ≤ B₀.card := Finset.one_le_card.mpr hB₀_ne
    have hr : 3 * (B₀.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by exact_mod_cast (by omega)
    linarith
  have h108 : 108 * Real.sqrt ε ≤ ε ^ (1 / 3 : ℝ) := by
    rw [← hη3, ← hη2]
    calc
      108 * η ^ 3 = (108 * η) * η ^ 2 := by ring
      _ ≤ 1 * η ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg η)
      _ = η ^ 2 := one_mul _
  have hA_card_ge : (1 - ε ^ (1 / 3 : ℝ)) * n / 2 ≤ (A.card : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right h108 hn_pos.le]
  have hB_card_ge : (1 - ε ^ (1 / 3 : ℝ)) * n / 2 ≤ (B.card : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right h108 hn_pos.le]
  have hε_rpow_nn : 0 ≤ ε ^ (1 / 3 : ℝ) := by rw [← hη2]; positivity
  have hdegA' : (1 / 6 - ε ^ (1 / 3 : ℝ)) * n ≤ ((T.induce (A : Set V)).minSemidegree : ℝ) := by
    linarith [mul_nonneg hε_rpow_nn hn_pos.le]
  have hdegB' : (1 / 6 - ε ^ (1 / 3 : ℝ)) * n ≤ ((T.induce (B : Set V)).minSemidegree : ℝ) := by
    linarith [mul_nonneg hε_rpow_nn hn_pos.le]
  have hη2_le : ε ^ (1 / 3 : ℝ) ≤ 1 / 3 := by
    rw [← hη2]
    linarith [pow_le_pow_left₀ hη_pos.le hη_le 2, show (1 / 200 : ℝ) ^ 2 ≤ 1 / 3 by norm_num]
  have hη2_n : ε ^ (1 / 3 : ℝ) * n ≤ n / 3 := by
    linarith [mul_le_mul_of_nonneg_right hη2_le hn_pos.le]
  have hA0_le_2A : (A₀.card : ℝ) ≤ 2 * (A.card : ℝ) := by linarith
  have hB0_le_2B : (B₀.card : ℝ) ≤ 2 * (B.card : ℝ) := by linarith
  have harcAB : (1 - ε ^ (1 / 3 : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ≤
      (T.arcCountBetween A B : ℝ) := by
    have htotAB : (T.arcCountBetween A B : ℝ) + (T.arcCountBetween B A : ℝ) =
        (A.card : ℝ) * (B.card : ℝ) := by
      exact_mod_cast hT.arcCountBetween_add_symm_eq_mul hAB
    have hBA_mono : (T.arcCountBetween B A : ℝ) ≤ (T.arcCountBetween B₀ A₀ : ℝ) := by
      exact_mod_cast (T.arcCountBetween_mono_left hB_sub A).trans
        (T.arcCountBetween_mono_right B₀ hA_sub)
    have hprod_4 : (A₀.card : ℝ) * (B₀.card : ℝ) ≤ 4 * ((A.card : ℝ) * (B.card : ℝ)) := by
      linarith [mul_le_mul hA0_le_2A hB0_le_2B (Nat.cast_nonneg _) (by positivity)]
    have h4ε : 4 * ε ≤ ε ^ (1 / 3 : ℝ) := by
      rw [← hη2, ← hη6]
      have hη4 : 4 * η ^ 4 ≤ 1 := by
        linarith [pow_le_pow_left₀ hη_pos.le hη_le 4, show 4 * (1 / 200 : ℝ) ^ 4 ≤ 1 by norm_num]
      calc
        4 * η ^ 6 = (4 * η ^ 4) * η ^ 2 := by ring
        _ ≤ 1 * η ^ 2 := mul_le_mul_of_nonneg_right hη4 (sq_nonneg η)
        _ = η ^ 2 := one_mul _
    have hBA_le : (T.arcCountBetween B A : ℝ) ≤
        ε ^ (1 / 3 : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) :=
      calc
        (T.arcCountBetween B A : ℝ) ≤ (T.arcCountBetween B₀ A₀ : ℝ) := hBA_mono
        _ ≤ ε * ((A₀.card : ℝ) * (B₀.card : ℝ)) := by linarith
        _ ≤ ε * (4 * ((A.card : ℝ) * (B.card : ℝ))) := mul_le_mul_of_nonneg_left hprod_4 hε₀.le
        _ = (4 * ε) * ((A.card : ℝ) * (B.card : ℝ)) := by ring
        _ ≤ ε ^ (1 / 3 : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) :=
          mul_le_mul_of_nonneg_right h4ε (by positivity)
    linarith
  exact ⟨A, B, X,
    isEpsGoodPartition_iff.mpr ⟨hAB, hAX, hBX, huniv, hA_card_ge, hB_card_ge, hdegA', hdegB',
      harcAB⟩,
    hdegA, hdegB⟩

/-- **Existence of `ε ^ (1 / 3)`-good partitions**: there exists an absolute constant `ε₀ > 0` such
that for every `0 < ε < ε₀` and every finite tournament `T` satisfying
`(Fintype.card V + 2) / 4 ≤ T.minSemidegree`, if `T` admits a balanced bipartition `(A₀, B₀)` with
`(1 - ε) * |A₀| * |B₀| ≤ e_T(A₀, B₀)`, then `T` admits an `ε ^ (1 / 3 : ℝ)`-good partition. -/
theorem IsTournament.exists_eps_goodPartition :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∀ {V : Type*} [Fintype V] {T : Digraph V}, T.IsTournament →
        (Fintype.card V + 2) / 4 ≤ T.minSemidegree →
        (∃ A₀ B₀ : Finset V, IsBalancedBipartition A₀ B₀ ∧
          (1 - ε) * (A₀.card : ℝ) * (B₀.card : ℝ) ≤ (T.arcCountBetween A₀ B₀ : ℝ)) →
        ∃ A B X : Finset V, IsEpsGoodPartition T (ε ^ (1 / 3 : ℝ)) A B X := by
  refine ⟨(1 / 200 : ℝ) ^ 6, by positivity,
    fun {ε} hε₀ hε₁ {V} _ {T} hT hdeg ⟨A₀, B₀, hbal, harc⟩ ↦ ?_⟩
  obtain ⟨A, B, X, hgood, -, -⟩ :=
    IsTournament.exists_isEpsGoodPartition_rpow hT hdeg hε₀ hε₁.le hbal harc
  exact ⟨A, B, X, hgood⟩

end GoodPartitionsExist

/-! ### 2. Deterministic Hamiltonicity Away from Bad Events -/

section DeterministicHamiltonicity

private lemma reflTransGen_induce_of_subset {V : Type*} {D : Digraph V} {U S : Set V}
    (hUS : U ⊆ S) {x y : U} (h : ReflTransGen (D.induce U).Adj x y) :
    ReflTransGen (D.induce S).Adj ⟨x.1, hUS x.2⟩ ⟨y.1, hUS y.2⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih =>
    have hadj : D.Adj _ _ := induce_adj.mp hxy
    exact ih.tail (induce_adj.mpr hadj)

private lemma induce_part_strong_and_three_le_card {V : Type*} [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {W : Finset V} {S : Set V} (hWS : ((W : Set V) ∩ S).Nonempty)
    (hdeg : (3 / 10 : ℝ) * (((W : Set V) ∩ S).ncard : ℝ) ≤
      (induceMinSemidegree T ((W : Set V) ∩ S) : ℝ)) :
    3 ≤ S.ncard ∧ ∀ u w : S, u.1 ∈ W → w.1 ∈ W → ReflTransGen (T.induce S).Adj u w := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set U : Set V := (W : Set V) ∩ S
  have hneU : Nonempty U := hWS.to_subtype
  have hTU : (T.induce U).IsTournament := hT.induce U
  have hcardU_eq : U.ncard = Fintype.card U := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hdegU : (3 / 10 : ℝ) * (Fintype.card U : ℝ) ≤ ((T.induce U).minSemidegree : ℝ) := by
    rwa [← hcardU_eq, ← induceMinSemidegree_eq_minSemidegree T U]
  have hHamU : (T.induce U).IsHamiltonian :=
    hTU.isHamiltonian_of_three_div_ten_le_minSemidegree hdegU
  have hcard3U : 3 ≤ Fintype.card U := by
    by_contra hlt
    exact hTU.not_isHamiltonian_of_card_le_two (by omega) hHamU
  have h3S : 3 ≤ S.ncard := by
    have hle : U.ncard ≤ S.ncard := Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite S)
    omega
  refine ⟨h3S, fun u w huW hwW ↦ reflTransGen_induce_of_subset Set.inter_subset_right
    (hHamU.isStronglyConnected.reflTransGen
      ⟨u.1, Finset.mem_coe.mpr huW, u.2⟩ ⟨w.1, Finset.mem_coe.mpr hwW, w.2⟩)⟩

/-- **Deterministic Hamiltonicity away from bad events**: if `(A, B, X)` is an `ε`-good partition
of a finite tournament `T` and `S : Set V` avoids `badEvent1`, `badEvent2`, `badEvent3`, and
`badEvent4`, then the induced subtournament `T.induce S` is Hamiltonian. -/
theorem IsTournament.isHamiltonian_induce_of_not_badEvents
    {V : Type*} [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {ε : ℝ} {A B X : Finset V} (hpart : IsEpsGoodPartition T ε A B X)
    {S : Set V}
    (hb1 : ¬ badEvent1 X S)
    (hb2 : ¬ badEvent2 T A B S)
    (hb3 : ¬ badEvent3 T A B S)
    (hb4 : ¬ badEvent4 T A B S) :
    (T.induce S).IsHamiltonian := by
  classical
  rw [badEvent1_iff, not_le] at hb1
  rw [badEvent2_iff] at hb2; push Not at hb2
  obtain ⟨hdegAS, hdegBS, hdegS⟩ := hb2
  obtain ⟨a₀, b₀, ha₀A, hb₀B, hwalkAB⟩ := not_not.mp (badEvent3_iff.not.mp hb3)
  obtain ⟨b₁, a₁, hb₁B, ha₁A, hwalkBA⟩ := not_not.mp (badEvent4_iff.not.mp hb4)
  obtain ⟨h3S, hreachA⟩ :=
    induce_part_strong_and_three_le_card hT ⟨a₀.1, Finset.mem_coe.mpr ha₀A, a₀.2⟩ hdegAS
  obtain ⟨-, hreachB⟩ :=
    induce_part_strong_and_three_le_card hT ⟨b₀.1, Finset.mem_coe.mpr hb₀B, b₀.2⟩ hdegBS
  have hcardS : 3 ≤ Fintype.card S := by
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  refine ((hT.induce S).isHamiltonian_iff_isStronglyConnected hcardS).mpr ?_
  rw [isStronglyConnected_iff_forall_reflTransGen]
  have huniv : (A : Set V) ∪ (B : Set V) ∪ (X : Set V) = Set.univ :=
    (isEpsGoodPartition_iff.mp hpart).2.2.2.1
  have hreachAB : ∀ u w : S, u.1 ∈ (A : Set V) ∪ (B : Set V) →
      w.1 ∈ (A : Set V) ∪ (B : Set V) → ReflTransGen (T.induce S).Adj u w := by
    intro u w hu hw
    rcases hu with huA | huB <;> rcases hw with hwA | hwB
    · exact hreachA u w (Finset.mem_coe.mp huA) (Finset.mem_coe.mp hwA)
    · exact (hreachA u a₀ (Finset.mem_coe.mp huA) ha₀A).trans
        (hwalkAB.trans (hreachB b₀ w hb₀B (Finset.mem_coe.mp hwB)))
    · exact (hreachB u b₁ (Finset.mem_coe.mp huB) hb₁B).trans
        (hwalkBA.trans (hreachA a₁ w ha₁A (Finset.mem_coe.mp hwA)))
    · exact hreachB u w (Finset.mem_coe.mp huB) (Finset.mem_coe.mp hwB)
  have hSX_lt : (S ∩ (X : Set V)).ncard < induceMinSemidegree T S := by
    exact_mod_cast hb1.trans_le hdegS
  intro u w
  have hout_gt := hSX_lt.trans_le (induceMinSemidegree_le_ncard_outNeighborSet T u.2)
  have hin_gt := hSX_lt.trans_le (induceMinSemidegree_le_ncard_inNeighborSet T w.2)
  obtain ⟨y, ⟨huy, hyS⟩, hy_notSX⟩ : ∃ y ∈ T.outNeighborSet u.1 ∩ S, y ∉ S ∩ (X : Set V) := by
    by_contra hsub; push Not at hsub
    exact hout_gt.not_ge (Set.ncard_le_ncard hsub (Set.toFinite _))
  obtain ⟨z, ⟨hzw, hzS⟩, hz_notSX⟩ : ∃ z ∈ T.inNeighborSet w.1 ∩ S, z ∉ S ∩ (X : Set V) := by
    by_contra hsub; push Not at hsub
    exact hin_gt.not_ge (Set.ncard_le_ncard hsub (Set.toFinite _))
  have hyAB : y ∈ (A : Set V) ∪ (B : Set V) :=
    (huniv ▸ Set.mem_univ y).resolve_right fun hyX ↦ hy_notSX ⟨hyS, hyX⟩
  have hzAB : z ∈ (A : Set V) ∪ (B : Set V) :=
    (huniv ▸ Set.mem_univ z).resolve_right fun hzX ↦ hz_notSX ⟨hzS, hzX⟩
  exact (ReflTransGen.single (induce_adj.mpr huy)).trans
    ((hreachAB ⟨y, hyS⟩ ⟨z, hzS⟩ hyAB hzAB).tail (induce_adj.mpr hzw))

end DeterministicHamiltonicity

/-! ### 3. Bad-Event Tail Bounds and Connector / Matching Hamiltonicity -/

section BadEventsAndConnectors

private lemma exists_nat_exp_neg_le {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → Real.exp (-c * (n : ℝ)) ≤ σ := by
  let N : ℕ := max 1 (Nat.ceil (1 / (c * σ)))
  refine ⟨N, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_left 1 _).trans hn)
  have hn_ceil : 1 / (c * σ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hn))
  have hexp_ge : c * (n : ℝ) ≤ Real.exp (c * (n : ℝ)) := by
    linarith [Real.add_one_le_exp (c * (n : ℝ))]
  have hexp_inv : Real.exp (-c * (n : ℝ)) * (c * (n : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, show -c * (n : ℝ) + c * (n : ℝ) = 0 by ring, Real.exp_zero])
  have hcn_ge : 1 ≤ σ * (c * (n : ℝ)) := by
    have hmul := (div_le_iff₀ (mul_pos hc hσ)).mp hn_ceil
    linarith [show (n : ℝ) * (c * σ) = σ * (c * (n : ℝ)) by ring]
  exact le_of_mul_le_mul_right (hexp_inv.trans hcn_ge) (mul_pos hc hn_pos)

/-- **Bad-event `B₁` probability bound**: for `p ∈ (0, 1)`, `ε ∈ (0, 1 / 100)`, and `σ > 0`, there
exists `N : ℕ` such that for every finite vertex type `V` with `N ≤ Fintype.card V` and every
`ε`-good partition `(A, B, X)` of `D : Digraph V`, the `setBer(Set.univ, p)` probability of
`badEvent1 X S` is at most `σ`. -/
theorem eventually_setBernoulli_badEvent1_le
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 100)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (D : Digraph V) {A B X : Finset V},
        IsEpsGoodPartition D ε A B X →
        (setBer((Set.univ : Set V), p)).real {S : Set V | badEvent1 X S} ≤ σ := by
  let c : ℝ := min (2 * ((p : ℝ) / 2) ^ 2) (2 * (ε * (p : ℝ)) ^ 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  obtain ⟨N, hN₁, hN_exp⟩ := exists_nat_exp_neg_le hc (half_pos hσ)
  refine ⟨N, fun V _ hcard D {A B X} hpart ↦ ?_⟩
  set μ := setBer((Set.univ : Set V), p)
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (hN₁.trans hcard)
  have hX_le : (X.card : ℝ) ≤ ε * n := hpart.card_X_le
  let wU : Finset V := Finset.univ
  let E_S : Set (Set V) :=
    {S : Set V | ((S ∩ (Set.univ : Set V)).ncard : ℝ) ≤
      (p : ℝ) * ((Set.univ : Set V).ncard : ℝ) - ((p : ℝ) / 2) * (wU.card : ℝ)}
  let E_X : Set (Set V) :=
    {S : Set V | (p : ℝ) * ((X : Set V).ncard : ℝ) + (ε * (p : ℝ)) * (wU.card : ℝ) ≤
      ((S ∩ (X : Set V)).ncard : ℝ)}
  have hsub : {S : Set V | badEvent1 X S} ⊆ E_S ∪ E_X := by
    intro S hS
    by_contra hnot
    simp only [Set.mem_union, E_S, E_X, Set.mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨hS_gt, hX_lt⟩ := hnot
    have huniv_nc : ((Set.univ : Set V).ncard : ℝ) = n := by
      simp [n, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hwU_card : (wU.card : ℝ) = n := by simp [wU, n]
    rw [Set.inter_univ, huniv_nc, hwU_card] at hS_gt
    rw [Set.ncard_coe_finset, hwU_card] at hX_lt
    have hpX : (p : ℝ) * (X.card : ℝ) ≤ (p : ℝ) * (ε * n) :=
      mul_le_mul_of_nonneg_left hX_le hp₀.le
    have hεpn : ε * ((p : ℝ) * n) < (1 / 100) * ((p : ℝ) * n) :=
      mul_lt_mul_of_pos_right hε₁ (mul_pos hp₀ hn_pos)
    linarith [badEvent1_iff.mp hS]
  have hES_prob : μ.real E_S ≤ σ / 2 := by
    have h1 := setBernoulli_real_ncard_inter_le_sub_le_exp hp₀ hp₁
      (W := wU) (U := Set.univ) (by simp [wU]) (ε := (p : ℝ) / 2) (half_pos hp₀)
    have hc_le : c * n ≤ 2 * ((p : ℝ) / 2) ^ 2 * (wU.card : ℝ) := by
      rw [show (wU.card : ℝ) = n by simp [wU, n]]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le
    exact (h1.trans (Real.exp_le_exp.mpr (by linarith))).trans (hN_exp (Fintype.card V) hcard)
  have hEX_prob : μ.real E_X ≤ σ / 2 := by
    have h1 := setBernoulli_real_ncard_inter_ge_add_le_exp hp₀ hp₁
      (W := wU) (U := (X : Set V)) (by simp [wU]) (ε := ε * (p : ℝ)) (mul_pos hε₀ hp₀)
    have hc_le : c * n ≤ 2 * (ε * (p : ℝ)) ^ 2 * (wU.card : ℝ) := by
      rw [show (wU.card : ℝ) = n by simp [wU, n]]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le
    exact (h1.trans (Real.exp_le_exp.mpr (by linarith))).trans (hN_exp (Fintype.card V) hcard)
  calc
    μ.real {S : Set V | badEvent1 X S}
      ≤ μ.real (E_S ∪ E_X) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ μ.real E_S + μ.real E_X := measureReal_union_le _ _
    _ ≤ σ / 2 + σ / 2 := add_le_add hES_prob hEX_prob
    _ = σ := add_halves σ

private lemma induceMinSemidegree_part_ge_of_degree_ratio {V : Type*} [Fintype V]
    {D : Digraph V} {ε τ : ℝ} (hε₁ : ε < 1 / 100) (hτ : τ ≤ 1 / 100)
    {W W' : Finset V} (hW_pos : 1 ≤ W.card)
    (hsum_le : (W.card : ℝ) + (W'.card : ℝ) ≤ (Fintype.card V : ℝ))
    (hW'_lo : (1 - ε) * (Fintype.card V : ℝ) / 2 ≤ (W'.card : ℝ))
    (hdegW : (1 / 6 - ε) * (Fintype.card V : ℝ) ≤ ((D.induce (W : Set V)).minSemidegree : ℝ))
    {S : Set V} (hne : ((W : Set V) ∩ S).Nonempty)
    (hratio : ∀ v ∈ (W : Set V) ∩ S,
      |(((D.inNeighborSet v ∩ ((W : Set V) ∩ S)).ncard : ℝ) / (((W : Set V) ∩ S).ncard : ℝ)) -
        ((D.inNeighborSet v ∩ (W : Set V)).ncard : ℝ) / (W.card : ℝ)| ≤ τ ∧
      |(((D.outNeighborSet v ∩ ((W : Set V) ∩ S)).ncard : ℝ) / (((W : Set V) ∩ S).ncard : ℝ)) -
        ((D.outNeighborSet v ∩ (W : Set V)).ncard : ℝ) / (W.card : ℝ)| ≤ τ) :
    (3 / 10 : ℝ) * (((W : Set V) ∩ S).ncard : ℝ) ≤
      (induceMinSemidegree D ((W : Set V) ∩ S) : ℝ) := by
  rw [real_le_induceMinSemidegree_iff hne]
  have hw_pos : 0 < (W.card : ℝ) := Nat.cast_pos.mpr hW_pos
  have hs_pos : 0 < (((W : Set V) ∩ S).ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hne)
  have hw_le_n : (W.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ W
  have hεn : ε * (Fintype.card V : ℝ) ≤ (1 / 100) * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right hε₁.le (hw_pos.trans_le hw_le_n).le
  have hdeg_lo : (31 / 100) * (W.card : ℝ) ≤ ((D.induce (W : Set V)).minSemidegree : ℝ) := by
    linarith
  intro v hvWS
  obtain ⟨hin_abs, hout_abs⟩ := hratio v hvWS
  have houtW_ge : (31 / 100) * (W.card : ℝ) ≤ ((D.outNeighborSet v ∩ (W : Set V)).ncard : ℝ) :=
    hdeg_lo.trans (by
      rw [← induceMinSemidegree_coe]
      exact_mod_cast induceMinSemidegree_le_ncard_outNeighborSet D hvWS.1)
  have hinW_ge : (31 / 100) * (W.card : ℝ) ≤ ((D.inNeighborSet v ∩ (W : Set V)).ncard : ℝ) :=
    hdeg_lo.trans (by
      rw [← induceMinSemidegree_coe]
      exact_mod_cast induceMinSemidegree_le_ncard_inNeighborSet D hvWS.1)
  have hout_div := (le_div_iff₀ hw_pos).mpr houtW_ge
  have hin_div := (le_div_iff₀ hw_pos).mpr hinW_ge
  exact ⟨(le_div_iff₀ hs_pos).mp (by linarith [(abs_le.mp hout_abs).1]),
    (le_div_iff₀ hs_pos).mp (by linarith [(abs_le.mp hin_abs).1])⟩

/-- **Bad-event `B₂` probability bound**: for `p ∈ (0, 1)`, `ε < 1 / 100`, and `σ > 0`, there
exists `N : ℕ` such that for every finite vertex type `V` with `N ≤ Fintype.card V`, every digraph
`D : Digraph V` with `(Fintype.card V + 2) / 4 ≤ D.minSemidegree`, and every `ε`-good partition
`(A, B, X)` of `D`, the `setBer(Set.univ, p)` probability of `badEvent2 D A B S` is at most `σ`. -/
theorem eventually_setBernoulli_badEvent2_le
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {ε : ℝ} (hε₁ : ε < 1 / 100)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (D : Digraph V), (Fintype.card V + 2) / 4 ≤ D.minSemidegree →
        ∀ {A B X : Finset V},
          IsEpsGoodPartition D ε A B X →
          (setBer((Set.univ : Set V), p)).real {S : Set V | badEvent2 D A B S} ≤ σ := by
  let τ : ℝ := min (1 / 100) (σ / 3)
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_setBernoulli_induce_degree_ratio_sub_le hp₀ hp₁ hτ_pos
  obtain ⟨N₂, hN₂⟩ := eventually_setBernoulli_degree_ratio_sub_le hp₀ hp₁ hτ_pos
  refine ⟨max 100 (max (3 * N₁) N₂), fun V _ hcard D hdeg {A B X} hpart ↦ ?_⟩
  have h100 : 100 ≤ Fintype.card V := (le_max_left 100 _).trans hcard
  have h3N₁ : 3 * N₁ ≤ Fintype.card V :=
    ((le_max_left _ _).trans (le_max_right 100 _)).trans hcard
  have hN₂_le : N₂ ≤ Fintype.card V :=
    ((le_max_right _ _).trans (le_max_right 100 _)).trans hcard
  set μ := setBer((Set.univ : Set V), p)
  have hn100 : (100 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr h100
  have hn_pos : 0 < (Fintype.card V : ℝ) := by linarith
  obtain ⟨-, -, -, -, hA_lo, hB_lo, hdegA, hdegB, -⟩ := isEpsGoodPartition_iff.mp hpart
  have hsum_AB : (A.card : ℝ) + (B.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    have htot : ((A.card + B.card + X.card : ℕ) : ℝ) = (Fintype.card V : ℝ) :=
      congrArg Nat.cast hpart.card_add_card_add_card
    push_cast at htot
    linarith [(Nat.cast_nonneg X.card : (0 : ℝ) ≤ (X.card : ℝ))]
  have hεn : ε * (Fintype.card V : ℝ) ≤ (1 / 100) * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right hε₁.le hn_pos.le
  have h3N₁_r : 3 * (N₁ : ℝ) ≤ (Fintype.card V : ℝ) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr h3N₁; push_cast at hc; exact hc
  have hA_ge_N₁ : N₁ ≤ A.card := Nat.cast_le.mp (show (N₁ : ℝ) ≤ (A.card : ℝ) by linarith)
  have hB_ge_N₁ : N₁ ≤ B.card := Nat.cast_le.mp (show (N₁ : ℝ) ≤ (B.card : ℝ) by linarith)
  have hA_pos : 1 ≤ A.card := Nat.one_le_cast.mp (show (1 : ℝ) ≤ (A.card : ℝ) by linarith)
  have hB_pos : 1 ≤ B.card := Nat.one_le_cast.mp (show (1 : ℝ) ≤ (B.card : ℝ) by linarith)
  let G_part (W : Finset V) : Set (Set V) :=
    {S : Set V | ((W : Set V) ∩ S).Nonempty ∧ ∀ v ∈ (W : Set V) ∩ S,
      |(((D.inNeighborSet v ∩ ((W : Set V) ∩ S)).ncard : ℝ) / (((W : Set V) ∩ S).ncard : ℝ)) -
        ((D.inNeighborSet v ∩ (W : Set V)).ncard : ℝ) / (W.card : ℝ)| ≤ τ ∧
      |(((D.outNeighborSet v ∩ ((W : Set V) ∩ S)).ncard : ℝ) / (((W : Set V) ∩ S).ncard : ℝ)) -
        ((D.outNeighborSet v ∩ (W : Set V)).ncard : ℝ) / (W.card : ℝ)| ≤ τ}
  let G_V : Set (Set V) :=
    {S : Set V | S.Nonempty ∧ ∀ v ∈ S,
      |(((D.inNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ)) -
        (D.inDegree v : ℝ) / (Fintype.card V : ℝ)| ≤ τ ∧
      |(((D.outNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ)) -
        (D.outDegree v : ℝ) / (Fintype.card V : ℝ)| ≤ τ}
  have hτ_σ3 : τ ≤ σ / 3 := min_le_right _ _
  have hGA_c : μ.real (G_part A)ᶜ ≤ σ / 3 := by
    rw [probReal_compl_eq_one_sub (measurableSet_set_of_finite _)]
    linarith [hN₁ V D A hA_ge_N₁]
  have hGB_c : μ.real (G_part B)ᶜ ≤ σ / 3 := by
    rw [probReal_compl_eq_one_sub (measurableSet_set_of_finite _)]
    linarith [hN₁ V D B hB_ge_N₁]
  have hGV_c : μ.real G_Vᶜ ≤ σ / 3 := by
    rw [probReal_compl_eq_one_sub (measurableSet_set_of_finite _)]
    linarith [hN₂ V hN₂_le D]
  have hsub : {S : Set V | badEvent2 D A B S} ⊆ (G_part A)ᶜ ∪ ((G_part B)ᶜ ∪ G_Vᶜ) := by
    intro S hS; by_contra hgood
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hgood
    obtain ⟨⟨hAS_ne, hAS_rat⟩, ⟨hBS_ne, hBS_rat⟩, ⟨hS_ne, hS_rat⟩⟩ := hgood
    have hτ_100 : τ ≤ 1 / 100 := min_le_left _ _
    have hA_ok := induceMinSemidegree_part_ge_of_degree_ratio hε₁ hτ_100 hA_pos hsum_AB
      hB_lo hdegA hAS_ne hAS_rat
    have hB_ok := induceMinSemidegree_part_ge_of_degree_ratio hε₁ hτ_100 hB_pos
      (by linarith) hA_lo hdegB hBS_ne hBS_rat
    have hS_ok : (S.ncard : ℝ) / 5 ≤ (induceMinSemidegree D S : ℝ) := by
      rw [real_le_induceMinSemidegree_iff hS_ne]
      have hs_pos : 0 < (S.ncard : ℝ) :=
        Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite S)).mpr hS_ne)
      intro v hvS
      obtain ⟨hin_abs, hout_abs⟩ := hS_rat v hvS
      have hout_r : (Fintype.card V : ℝ) ≤ 4 * (D.outDegree v : ℝ) + 1 := by
        have := hdeg.trans (D.minSemidegree_le_outDegree v)
        have hc := (Nat.cast_le (α := ℝ)).mpr (show Fintype.card V ≤ 4 * D.outDegree v + 1 by omega)
        push_cast at hc; exact hc
      have hin_r : (Fintype.card V : ℝ) ≤ 4 * (D.inDegree v : ℝ) + 1 := by
        have := hdeg.trans (D.minSemidegree_le_inDegree v)
        have hc := (Nat.cast_le (α := ℝ)).mpr (show Fintype.card V ≤ 4 * D.inDegree v + 1 by omega)
        push_cast at hc; exact hc
      have hout_div := (le_div_iff₀ hn_pos).mpr
        (show (21 / 100) * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) by linarith)
      have hin_div := (le_div_iff₀ hn_pos).mpr
        (show (21 / 100) * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ) by linarith)
      have houtS : 1 / 5 ≤ ((D.outNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ) := by
        linarith [(abs_le.mp hout_abs).1]
      have hinS : 1 / 5 ≤ ((D.inNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ) := by
        linarith [(abs_le.mp hin_abs).1]
      exact ⟨by linarith [(le_div_iff₀ hs_pos).mp houtS],
        by linarith [(le_div_iff₀ hs_pos).mp hinS]⟩
    rcases badEvent2_iff.mp hS with hltA | hltB | hltS
    exacts [hltA.not_ge hA_ok, hltB.not_ge hB_ok, hltS.not_ge hS_ok]
  calc
    μ.real {S : Set V | badEvent2 D A B S}
      ≤ μ.real ((G_part A)ᶜ ∪ ((G_part B)ᶜ ∪ G_Vᶜ)) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ μ.real (G_part A)ᶜ + (μ.real (G_part B)ᶜ + μ.real G_Vᶜ) :=
        (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
    _ ≤ σ / 3 + (σ / 3 + σ / 3) := add_le_add hGA_c (add_le_add hGB_c hGV_c)
    _ = σ := by ring

/-- **Bad-event `B₃` probability bound**: for `p ∈ (0, 1)`, `ε < 1 / 100`, and `σ > 0`, there
exists `N : ℕ` such that for every finite vertex type `V` with `N ≤ Fintype.card V` and every
`ε`-good partition `(A, B, X)` of `D : Digraph V`, the `setBer(Set.univ, p)` probability of
`badEvent3 D A B S` is at most `σ`. -/
theorem eventually_setBernoulli_badEvent3_le
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {ε : ℝ} (hε₁ : ε < 1 / 100)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (D : Digraph V) {A B X : Finset V},
        IsEpsGoodPartition D ε A B X →
        (setBer((Set.univ : Set V), p)).real {S : Set V | badEvent3 D A B S} ≤ σ := by
  classical
  obtain ⟨M, hM₁, hM_exp⟩ := exists_nat_exp_neg_le hp₀ (half_pos hσ)
  refine ⟨6 * (M + 1), fun V _ hcard D {A B X} hpart ↦ ?_⟩
  obtain ⟨hAB, -, -, -, hA_lo, hB_lo, -, -, harc⟩ := isEpsGoodPartition_iff.mp hpart
  have hn12 : (12 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  have hεn : ε * (Fintype.card V : ℝ) ≤ (1 / 100) * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right hε₁.le (by linarith)
  have hB_pos_r : 0 < (B.card : ℝ) := by linarith
  let A' : Finset V :=
    A.filter fun a ↦ (B.card : ℝ) / 2 ≤ ((D.outNeighborSet a ∩ (B : Set V)).ncard : ℝ)
  have hpt : ∀ a ∈ A, ((D.outNeighborSet a ∩ (B : Set V)).ncard : ℝ) ≤
      (B.card : ℝ) / 2 + (if a ∈ A' then (B.card : ℝ) / 2 else 0) := by
    intro a ha
    by_cases ha' : a ∈ A'
    · simp only [ha', ↓reduceIte]
      have hle_B : (D.outNeighborSet a ∩ (B : Set V)).ncard ≤ B.card := by
        rw [← Set.ncard_coe_finset B]
        exact Set.ncard_le_ncard Set.inter_subset_right B.finite_toSet
      have hr : ((D.outNeighborSet a ∩ (B : Set V)).ncard : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast hle_B
      linarith
    · simp only [ha', ↓reduceIte, add_zero]
      exact le_of_not_gt fun hgt ↦ ha' (Finset.mem_filter.mpr ⟨ha, hgt.le⟩)
  have hA'_card : (A.card : ℝ) / 2 ≤ (A'.card : ℝ) := by
    have hsum_pt := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ A),
      Finset.sum_const, nsmul_eq_mul] at hsum_pt
    have hsum_arc : ∑ a ∈ A, ((D.outNeighborSet a ∩ (B : Set V)).ncard : ℝ) =
        (D.arcCountBetween A B : ℝ) := by
      exact_mod_cast (D.arcCountBetween_eq_sum_outNeighbor A B).symm
    rw [hsum_arc] at hsum_pt
    have hεAB : ε * ((A.card : ℝ) * (B.card : ℝ)) ≤
        (1 / 100) * ((A.card : ℝ) * (B.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hε₁.le (by positivity)
    exact le_of_mul_le_mul_right
      (show ((A.card : ℝ) / 2) * (B.card : ℝ) ≤ (A'.card : ℝ) * (B.card : ℝ) by linarith) hB_pos_r
  let m : ℕ := Fintype.card V / 6
  have hm_ge_M : M ≤ m := by omega
  have hm_le_n6 : (m : ℝ) ≤ (Fintype.card V : ℝ) / 6 := by
    have hc := (Nat.cast_le (α := ℝ)).mpr (Nat.mul_div_le (Fintype.card V) 6)
    push_cast at hc; linarith
  have hm_le_A' : m ≤ A'.card := Nat.cast_le.mp (show (m : ℝ) ≤ (A'.card : ℝ) by linarith)
  have houtA' : ∀ a ∈ A', m ≤ (D.outNeighborSet a ∩ (B : Set V)).ncard := fun a ha ↦
    Nat.cast_le.mp ((show (m : ℝ) ≤ (B.card : ℝ) / 2 by linarith).trans
      (Finset.mem_filter.mp ha).2)
  have hsub_ev : {S : Set V | badEvent3 D A B S} ⊆
      {S : Set V | ∀ a ∈ A, ∀ b ∈ B, a ∈ S → b ∈ S → ¬ D.Adj a b} :=
    fun S hS a haA b hbB haS hbS h ↦
      badEvent3_iff.mp hS ⟨⟨a, haS⟩, ⟨b, hbS⟩, haA, hbB, .single (induce_adj.mpr h)⟩
  have hpow_m_le : (1 - (p : ℝ)) ^ m ≤ σ / 2 :=
    calc
      (1 - (p : ℝ)) ^ m ≤ (Real.exp (-(p : ℝ))) ^ m :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(p : ℝ))]) m
      _ = Real.exp (-(p : ℝ) * (m : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ σ / 2 := hM_exp m hm_ge_M
  have hpow_A'_le : (1 - (p : ℝ)) ^ A'.card ≤ (1 - (p : ℝ)) ^ m :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hm_le_A'
  calc
    (setBer((Set.univ : Set V), p)).real {S : Set V | badEvent3 D A B S}
      ≤ (1 - (p : ℝ)) ^ A'.card + (1 - (p : ℝ)) ^ m :=
        (measureReal_mono hsub_ev (measure_ne_top _ _)).trans
          (setBernoulli_real_not_adj_of_outNeighbor_ge p hAB
            (Finset.filter_subset _ A) houtA')
    _ ≤ σ / 2 + σ / 2 := add_le_add (hpow_A'_le.trans hpow_m_le) hpow_m_le
    _ = σ := add_halves σ

/-- **Hamiltonicity via a backward arc matching**: for every `p ∈ (0, 1)`, `ε ∈ (0, 1 / 100)`, and
`σ > 0`, there exists `N : ℕ` such that for every finite tournament `T` on `N ≤ Fintype.card V`
vertices with `(Fintype.card V + 2) / 4 ≤ T.minSemidegree`, every `ε`-good partition `(A, B, X)` of
`T`, and every arc matching of size at least `k` from `B` to `A`, `T.induce S` is Hamiltonian with
`setBer(Set.univ, p)` probability at least `1 - (1 - p ^ 2) ^ k - σ`. -/
theorem IsTournament.eventually_setBernoulli_isHamiltonian_of_hasArcMatchingBetween
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 100)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (T : Digraph V), T.IsTournament →
        (Fintype.card V + 2) / 4 ≤ T.minSemidegree →
        ∀ {A B X : Finset V} {k : ℕ},
          IsEpsGoodPartition T ε A B X →
          HasArcMatchingBetween T B A k →
          1 - (1 - (p : ℝ) ^ 2) ^ k - σ ≤
            (setBer((Set.univ : Set V), p)).real {S : Set V | (T.induce S).IsHamiltonian} := by
  have hσ4 : 0 < σ / 4 := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_setBernoulli_badEvent1_le hp₀ hp₁ hε₀ hε₁ hσ4
  obtain ⟨N₂, hN₂⟩ := eventually_setBernoulli_badEvent2_le hp₀ hp₁ hε₁ hσ4
  obtain ⟨N₃, hN₃⟩ := eventually_setBernoulli_badEvent3_le hp₀ hp₁ hε₁ hσ4
  refine ⟨max N₁ (max N₂ N₃), fun V _ hcard T hT hdeg {A B X k} hpart hM ↦ ?_⟩
  set μ := setBer((Set.univ : Set V), p)
  let H : Set (Set V) := {S : Set V | (T.induce S).IsHamiltonian}
  have hb1 := hN₁ V ((le_max_left _ _).trans hcard) T hpart
  have hb2 := hN₂ V (((le_max_left _ _).trans (le_max_right _ _)).trans hcard) T hdeg hpart
  have hb3 := hN₃ V (((le_max_right _ _).trans (le_max_right _ _)).trans hcard) T hpart
  have hb4_sub : {S : Set V | badEvent4 T A B S} ⊆
      {S : Set V | ∀ b ∈ B, ∀ a ∈ A, b ∈ S → a ∈ S → ¬ T.Adj b a} :=
    fun S hS b hbB a haA hbS haS h ↦
      badEvent4_iff.mp hS ⟨⟨b, hbS⟩, ⟨a, haS⟩, hbB, haA, .single (induce_adj.mpr h)⟩
  have hb4 : μ.real {S : Set V | badEvent4 T A B S} ≤ (1 - (p : ℝ) ^ 2) ^ k :=
    (measureReal_mono hb4_sub (measure_ne_top _ _)).trans
      (setBernoulli_real_not_adj_of_hasArcMatchingBetween p
        (isEpsGoodPartition_iff.mp hpart).1.symm hM)
  have hHc_sub : Hᶜ ⊆ {S : Set V | badEvent1 X S} ∪
      ({S : Set V | badEvent2 T A B S} ∪
        ({S : Set V | badEvent3 T A B S} ∪ {S : Set V | badEvent4 T A B S})) := by
    intro S hnotH; by_contra hnone
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnone
    exact hnotH (IsTournament.isHamiltonian_induce_of_not_badEvents hT hpart
      hnone.1 hnone.2.1 hnone.2.2.1 hnone.2.2.2)
  have hHc_le : μ.real Hᶜ ≤ (1 - (p : ℝ) ^ 2) ^ k + 3 * (σ / 4) :=
    calc
      μ.real Hᶜ ≤ μ.real {S : Set V | badEvent1 X S} +
          (μ.real {S : Set V | badEvent2 T A B S} +
            (μ.real {S : Set V | badEvent3 T A B S} + μ.real {S : Set V | badEvent4 T A B S})) :=
        (measureReal_mono hHc_sub (measure_ne_top _ _)).trans
          ((measureReal_union_le _ _).trans (add_le_add le_rfl
            ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))))
      _ ≤ σ / 4 + (σ / 4 + (σ / 4 + (1 - (p : ℝ) ^ 2) ^ k)) :=
        add_le_add hb1 (add_le_add hb2 (add_le_add hb3 hb4))
      _ = (1 - (p : ℝ) ^ 2) ^ k + 3 * (σ / 4) := by ring
  linarith [probReal_compl_eq_one_sub (μ := μ) (measurableSet_set_of_finite H)]

private lemma two_mul_one_sub_pow_le_of_logb_le {p σ : ℝ} {s k : ℕ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1 / 8) (hs : 1 ≤ s)
    (hk : 2 * Real.logb (1 / (1 - p)) ((s : ℝ) / σ) ≤ (k : ℝ)) :
    2 * (1 - p) ^ k ≤ σ / (4 * (s : ℝ)) := by
  have h1p_pos : 0 < 1 - p := by linarith
  have hlogb_pos : 0 < Real.log (1 / (1 - p)) :=
    Real.log_pos ((one_lt_div h1p_pos).mpr (by linarith))
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  have hdiv : 2 * Real.log ((s : ℝ) / σ) / Real.log (1 / (1 - p)) ≤ (k : ℝ) := by
    have h0 : 2 * (Real.log ((s : ℝ) / σ) / Real.log (1 / (1 - p))) ≤ (k : ℝ) := by
      simpa only [Real.logb] using hk
    linarith [show 2 * (Real.log ((s : ℝ) / σ) / Real.log (1 / (1 - p))) =
      2 * Real.log ((s : ℝ) / σ) / Real.log (1 / (1 - p)) by ring]
  have hmul_log := (div_le_iff₀ hlogb_pos).mp hdiv
  have hlog_ineq : (k : ℝ) * Real.log (1 - p) ≤ 2 * Real.log (σ / (s : ℝ)) := by
    rw [one_div, Real.log_inv] at hmul_log
    have hinv : Real.log (σ / (s : ℝ)) = -Real.log ((s : ℝ) / σ) := by rw [← inv_div, Real.log_inv]
    linarith
  have hpow_le_sq : (1 - p) ^ k ≤ (σ / (s : ℝ)) ^ 2 := by
    rw [← Real.exp_log (pow_pos h1p_pos k), Real.log_pow,
      ← Real.exp_log (pow_pos (div_pos hσ₀ hs_pos) 2), Real.log_pow, Nat.cast_ofNat]
    exact Real.exp_le_exp.mpr hlog_ineq
  have h2σs : 2 * (σ / (s : ℝ)) ≤ 1 / 4 := by
    linarith [div_le_div_of_nonneg_left hσ₀.le one_pos hs_ge1]
  calc
    2 * (1 - p) ^ k ≤ 2 * (σ / (s : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hpow_le_sq two_pos.le
    _ = (2 * (σ / (s : ℝ))) * (σ / (s : ℝ)) := by ring
    _ ≤ (1 / 4) * (σ / (s : ℝ)) := mul_le_mul_of_nonneg_right h2σs (div_pos hσ₀ hs_pos).le
    _ = σ / (4 * (s : ℝ)) := by ring

private lemma setBernoulli_real_mem_and_badEvent4_le {V : Type*} {T : Digraph V}
    (hT : T.IsTournament) (p : unitInterval) {A B : Finset V} {k : ℕ} {v : V}
    (hconn : IsConnector T A B k v) :
    (setBer((Set.univ : Set V), p)).real {S : Set V | v ∈ S ∧ badEvent4 T A B S} ≤
      2 * (1 - (p : ℝ)) ^ k := by
  classical
  obtain ⟨hout_k, hin_k⟩ := isConnector_iff.mp hconn
  let NA : Finset V := A.filter (T.Adj v)
  let NB : Finset V := B.filter (fun b ↦ T.Adj b v)
  have hNA_card : k ≤ NA.card := by
    rw [← Set.ncard_coe_finset NA, show (NA : Set V) = T.outNeighborSet v ∩ (A : Set V) by
      ext a; simp [NA, and_comm]]; exact hout_k
  have hNB_card : k ≤ NB.card := by
    rw [← Set.ncard_coe_finset NB, show (NB : Set V) = T.inNeighborSet v ∩ (B : Set V) by
      ext b; simp [NB, and_comm]]; exact hin_k
  have hdisj_vNA : Disjoint ({v} : Finset V) NA := Finset.disjoint_singleton_left.mpr fun hv ↦
    hT.isLoopless.not_adj_self v (Finset.mem_filter.mp hv).2
  have hdisj_vNB : Disjoint ({v} : Finset V) NB := Finset.disjoint_singleton_left.mpr fun hv ↦
    hT.isLoopless.not_adj_self v (Finset.mem_filter.mp hv).2
  let E_A : Set (Set V) := {S : Set V | (({v} : Finset V) : Set V) ⊆ S ∧ Disjoint (NA : Set V) S}
  let E_B : Set (Set V) := {S : Set V | (({v} : Finset V) : Set V) ⊆ S ∧ Disjoint (NB : Set V) S}
  have hsub : {S : Set V | v ∈ S ∧ badEvent4 T A B S} ⊆ E_A ∪ E_B := by
    intro S ⟨hvS, hb4⟩; by_contra hnot
    simp only [Set.mem_union, E_A, E_B, Set.mem_ofPred_eq, Finset.coe_singleton,
      Set.singleton_subset_iff, hvS, true_and, not_or] at hnot
    obtain ⟨a, haNA, haS⟩ := Set.not_disjoint_iff.mp hnot.1
    obtain ⟨b, hbNB, hbS⟩ := Set.not_disjoint_iff.mp hnot.2
    obtain ⟨haA, hva⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp haNA)
    obtain ⟨hbB, hbv⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hbNB)
    have hwalk : ReflTransGen (T.induce S).Adj ⟨b, hbS⟩ ⟨a, haS⟩ :=
      (ReflTransGen.single (b := (⟨v, hvS⟩ : S)) (induce_adj.mpr hbv)).tail (induce_adj.mpr hva)
    exact badEvent4_iff.mp hb4 ⟨⟨b, hbS⟩, ⟨a, haS⟩, hbB, haA, hwalk⟩
  have h1p_nn : 0 ≤ 1 - (p : ℝ) := by linarith [p.2.2]
  have hEA_le : (setBer((Set.univ : Set V), p)).real E_A ≤ (1 - (p : ℝ)) ^ k := by
    rw [ProbabilityTheory.setBernoulli_real_subset_inter_disjoint_finset p
      (Set.subset_univ _) (Set.subset_univ _) hdisj_vNA, Finset.card_singleton, pow_one]
    exact (mul_le_mul_of_nonneg_right p.2.2 (pow_nonneg h1p_nn _)).trans
      (by rw [one_mul]; exact pow_le_pow_of_le_one h1p_nn (by linarith [p.2.1]) hNA_card)
  have hEB_le : (setBer((Set.univ : Set V), p)).real E_B ≤ (1 - (p : ℝ)) ^ k := by
    rw [ProbabilityTheory.setBernoulli_real_subset_inter_disjoint_finset p
      (Set.subset_univ _) (Set.subset_univ _) hdisj_vNB, Finset.card_singleton, pow_one]
    exact (mul_le_mul_of_nonneg_right p.2.2 (pow_nonneg h1p_nn _)).trans
      (by rw [one_mul]; exact pow_le_pow_of_le_one h1p_nn (by linarith [p.2.1]) hNB_card)
  calc
    (setBer((Set.univ : Set V), p)).real {S : Set V | v ∈ S ∧ badEvent4 T A B S}
      ≤ (setBer((Set.univ : Set V), p)).real E_A + (setBer((Set.univ : Set V), p)).real E_B :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    _ ≤ (1 - (p : ℝ)) ^ k + (1 - (p : ℝ)) ^ k := add_le_add hEA_le hEB_le
    _ = 2 * (1 - (p : ℝ)) ^ k := (two_mul _).symm

/-- **Hamiltonicity via `k`-connectors (`Finset` quantitative form)**: for every `p ∈ (0, 1)`,
`ε ∈ (0, 1 / 100)`, and `0 < σ ≤ 1 / 8`, there exists `N : ℕ` (depending only on `p`, `ε`, and `σ`)
such that for every finite tournament `T` on `N ≤ Fintype.card V` vertices satisfying
`(Fintype.card V + 2) / 4 ≤ T.minSemidegree`, every `ε`-good partition `(A, B, X)` of `T`, every
`1 ≤ s`, every `k` with `2 * Real.logb (1 / (1 - p)) (s / σ) ≤ k`, and every `C : Finset V` of size
`s ≤ C.card` consisting of `k`-connectors, `T.induce S` is Hamiltonian with `setBer(Set.univ, p)`
probability at least `1 - (1 - p) ^ s - σ`. -/
theorem IsTournament.eventually_setBernoulli_isHamiltonian_of_connectors
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 100)
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1 / 8) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (T : Digraph V), T.IsTournament →
        (Fintype.card V + 2) / 4 ≤ T.minSemidegree →
        ∀ {A B X C : Finset V} {s k : ℕ},
          1 ≤ s →
          2 * Real.logb (1 / (1 - (p : ℝ))) ((s : ℝ) / σ) ≤ (k : ℝ) →
          IsEpsGoodPartition T ε A B X →
          s ≤ C.card →
          (∀ v ∈ C, IsConnector T A B k v) →
          1 - (1 - (p : ℝ)) ^ s - σ ≤
            (setBer((Set.univ : Set V), p)).real {S : Set V | (T.induce S).IsHamiltonian} := by
  have hσ4 : 0 < σ / 4 := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_setBernoulli_badEvent1_le hp₀ hp₁ hε₀ hε₁ hσ4
  obtain ⟨N₂, hN₂⟩ := eventually_setBernoulli_badEvent2_le hp₀ hp₁ hε₁ hσ4
  obtain ⟨N₃, hN₃⟩ := eventually_setBernoulli_badEvent3_le hp₀ hp₁ hε₁ hσ4
  refine ⟨max N₁ (max N₂ N₃),
    fun V _ hcard T hT hdeg {A B X C s k} hs hk hpart hCcard hconn ↦ ?_⟩
  classical
  obtain ⟨C', hC'sub, hC'card⟩ := Finset.exists_subset_card_eq hCcard
  set μ := setBer((Set.univ : Set V), p)
  let H : Set (Set V) := {S : Set V | (T.induce S).IsHamiltonian}
  let E_hit : Set (Set V) := ({S : Set V | Disjoint (C' : Set V) S})ᶜ
  let U₄ : Set (Set V) := ⋃ v ∈ C', {S : Set V | v ∈ S ∧ badEvent4 T A B S}
  have hhit_prob : μ.real E_hit = 1 - (1 - (p : ℝ)) ^ s := by
    rw [probReal_compl_eq_one_sub (ProbabilityTheory.measurableSet_disjoint_finset C'),
      ProbabilityTheory.setBernoulli_real_disjoint_finset p (Set.subset_univ _), hC'card]
  have hb1 := hN₁ V ((le_max_left _ _).trans hcard) T hpart
  have hb2 := hN₂ V (((le_max_left _ _).trans (le_max_right _ _)).trans hcard) T hdeg hpart
  have hb3 := hN₃ V (((le_max_right _ _).trans (le_max_right _ _)).trans hcard) T hpart
  have hsingle_le : ∀ v ∈ C',
      μ.real {S : Set V | v ∈ S ∧ badEvent4 T A B S} ≤ σ / (4 * (s : ℝ)) := fun v hv ↦
    (setBernoulli_real_mem_and_badEvent4_le hT p (hconn v (hC'sub hv))).trans
      (two_mul_one_sub_pow_le_of_logb_le hp₀ hp₁ hσ₀ hσ₁ hs hk)
  have hU₄_prob : μ.real U₄ ≤ σ / 4 := by
    have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
    calc
      μ.real U₄ ≤ ∑ v ∈ C', μ.real {S : Set V | v ∈ S ∧ badEvent4 T A B S} :=
        measureReal_biUnion_finset_le C' _
      _ ≤ ∑ _v ∈ C', σ / (4 * (s : ℝ)) := Finset.sum_le_sum hsingle_le
      _ = (s : ℝ) * (σ / (4 * (s : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul, hC'card]
      _ = σ / 4 := by field_simp [hs_ne]
  have hbad_sub : E_hit ∩ Hᶜ ⊆ {S : Set V | badEvent1 X S} ∪
      ({S : Set V | badEvent2 T A B S} ∪ ({S : Set V | badEvent3 T A B S} ∪ U₄)) := by
    rintro S ⟨hhit, hnotH⟩; by_contra hnone
    simp only [U₄, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists] at hnone
    obtain ⟨v, hvC', hvS⟩ := Set.not_disjoint_iff.mp hhit
    exact hnotH (IsTournament.isHamiltonian_induce_of_not_badEvents hT hpart hnone.1 hnone.2.1
      hnone.2.2.1
      fun hb4 ↦ hnone.2.2.2 v (Finset.mem_coe.mp hvC') ⟨hvS, hb4⟩)
  have hbad_prob : μ.real (E_hit ∩ Hᶜ) ≤ σ :=
    calc
      μ.real (E_hit ∩ Hᶜ)
        ≤ μ.real {S : Set V | badEvent1 X S} +
            (μ.real {S : Set V | badEvent2 T A B S} +
              (μ.real {S : Set V | badEvent3 T A B S} + μ.real U₄)) :=
          (measureReal_mono hbad_sub (measure_ne_top _ _)).trans
            ((measureReal_union_le _ _).trans (add_le_add le_rfl
              ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))))
      _ ≤ σ / 4 + (σ / 4 + (σ / 4 + σ / 4)) :=
          add_le_add hb1 (add_le_add hb2 (add_le_add hb3 hU₄_prob))
      _ = σ := by ring
  have hcov : E_hit ⊆ H ∪ (E_hit ∩ Hᶜ) := fun S hS ↦
    by_cases (fun hH : S ∈ H ↦ .inl hH) (fun hH ↦ .inr ⟨hS, hH⟩)
  have hhit_le := (measureReal_mono hcov (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  linarith

/-- **Hamiltonicity via `k`-connectors (`Set.ncard` quantitative form)**: for `p ∈ (0, 1)`,
`ε ∈ (0, 1 / 100)`, and `0 < σ ≤ 1 / 8`, there exists `N : ℕ` (depending only on `p`, `ε`, and `σ`)
such that whenever `N ≤ Fintype.card V`, `(Fintype.card V + 2) / 4 ≤ T.minSemidegree`, `(A, B, X)`
is an `ε`-good partition of `T`, `1 ≤ s ≤ {v : V | IsConnector T A B k v}.ncard`, and
`2 * Real.logb (1 / (1 - p)) (s / σ) ≤ k`, `T.induce S` is Hamiltonian with `setBer(Set.univ, p)`
probability at least `1 - (1 - p) ^ s - σ`. -/
theorem IsTournament.eventually_setBernoulli_isHamiltonian_of_ncard_isConnector
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 100)
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1 / 8) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (T : Digraph V), T.IsTournament →
        (Fintype.card V + 2) / 4 ≤ T.minSemidegree →
        ∀ {A B X : Finset V} {s k : ℕ},
          1 ≤ s →
          2 * Real.logb (1 / (1 - (p : ℝ))) ((s : ℝ) / σ) ≤ (k : ℝ) →
          IsEpsGoodPartition T ε A B X →
          s ≤ {v : V | IsConnector T A B k v}.ncard →
          1 - (1 - (p : ℝ)) ^ s - σ ≤
            (setBer((Set.univ : Set V), p)).real {S : Set V | (T.induce S).IsHamiltonian} := by
  obtain ⟨N, hN⟩ :=
    IsTournament.eventually_setBernoulli_isHamiltonian_of_connectors hp₀ hp₁ hε₀ hε₁ hσ₀ hσ₁
  refine ⟨N, fun V _ hcard T hT hdeg {A B X s k} hs hk hpart hncard ↦ ?_⟩
  let hfin := Set.toFinite {v : V | IsConnector T A B k v}
  have hCcard : s ≤ hfin.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card _ hfin]
  exact hN V hcard T hT hdeg hs hk hpart hCcard fun v hv ↦ hfin.mem_toFinset.mp hv

/-- **Hamiltonicity via `k`-connectors (existential small-constant form)**: for every `p ∈ (0, 1)`
and `ε ∈ (0, 1 / 100)`, there exists `σ₀ > 0` such that for every `0 < σ < σ₀` and every `1 ≤ s`,
there exists `N : ℕ` for which every finite tournament `T` on `N ≤ Fintype.card V` vertices with
`(Fintype.card V + 2) / 4 ≤ T.minSemidegree`, an `ε`-good partition `(A, B, X)`, and at least `s`
`k`-connectors (`2 * Real.logb (1 / (1 - p)) (s / σ) ≤ k`) satisfies
`1 - (1 - p) ^ s - σ ≤ (setBer(Set.univ, p)).real {S | (T.induce S).IsHamiltonian}`. -/
theorem IsTournament.exists_sigma_eventually_setBernoulli_isHamiltonian_of_isConnector
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 100) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ {σ : ℝ}, 0 < σ → σ < σ₀ → ∀ {s : ℕ}, 1 ≤ s →
      ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
        ∀ (T : Digraph V), T.IsTournament →
          (Fintype.card V + 2) / 4 ≤ T.minSemidegree →
          ∀ {A B X : Finset V} {k : ℕ},
            2 * Real.logb (1 / (1 - (p : ℝ))) ((s : ℝ) / σ) ≤ (k : ℝ) →
            IsEpsGoodPartition T ε A B X →
            s ≤ {v : V | IsConnector T A B k v}.ncard →
            1 - (1 - (p : ℝ)) ^ s - σ ≤
              (setBer((Set.univ : Set V), p)).real {S : Set V | (T.induce S).IsHamiltonian} := by
  refine ⟨1 / 8, by norm_num, fun {σ} hσ₀ hσ₁ {s} hs ↦ ?_⟩
  obtain ⟨N, hN⟩ := IsTournament.eventually_setBernoulli_isHamiltonian_of_ncard_isConnector
    hp₀ hp₁ hε₀ hε₁ hσ₀ hσ₁.le
  exact ⟨N, fun V _ hcard T hT hdeg {A B X k} hk hpart hncard ↦
    hN V hcard T hT hdeg hs hk hpart hncard⟩

end BadEventsAndConnectors

/-! ### 4. Extremal Cyclic 3-Part Rotational Tournament Non-Vacuity Witness -/

section CyclicConnectorWitness

/-- The extremal `4 * k + 3`-vertex cyclic 3-part tournament on
`Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit`, formed by two regular rotational tournaments
`rotationalTournament k` on `A` and `B` and a single connector vertex `x` (`Unit`), with all cross
arcs directed cyclically `A → B → {x} → A`. -/
def cyclicConnectorTournament (k : ℕ) :
    Digraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit) where
  Adj u v :=
    match u, v with
    | .inl a₁, .inl a₂ => (rotationalTournament k).Adj a₁ a₂
    | .inr (.inl b₁), .inr (.inl b₂) => (rotationalTournament k).Adj b₁ b₂
    | .inl _, .inr (.inl _) => True
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inl _ => True
    | _, _ => False

/-- Definitional unfolding of `Digraph.cyclicConnectorTournament`. -/
lemma cyclicConnectorTournament_def (k : ℕ) :
    cyclicConnectorTournament k =
      ⟨fun u v ↦
        match u, v with
        | .inl a₁, .inl a₂ => (rotationalTournament k).Adj a₁ a₂
        | .inr (.inl b₁), .inr (.inl b₂) => (rotationalTournament k).Adj b₁ b₂
        | .inl _, .inr (.inl _) => True
        | .inr (.inl _), .inr (.inr _) => True
        | .inr (.inr _), .inl _ => True
        | _, _ => False⟩ := by rfl

/-- Adjacency characterization for `Digraph.cyclicConnectorTournament`. -/
@[simp, grind =]
theorem cyclicConnectorTournament_adj (k : ℕ)
    (u v : Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit) :
    (cyclicConnectorTournament k).Adj u v ↔
      match u, v with
      | .inl a₁, .inl a₂ => (rotationalTournament k).Adj a₁ a₂
      | .inr (.inl b₁), .inr (.inl b₂) => (rotationalTournament k).Adj b₁ b₂
      | .inl _, .inr (.inl _) => True
      | .inr (.inl _), .inr (.inr _) => True
      | .inr (.inr _), .inl _ => True
      | _, _ => False := .rfl

/-- For every `k : ℕ`, `cyclicConnectorTournament k` is a tournament on `4 * k + 3` vertices. -/
theorem isTournament_cyclicConnectorTournament (k : ℕ) :
    (cyclicConnectorTournament k).IsTournament := by
  have hrot := isTournament_rotationalTournament k
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨?_, ?_⟩
  · rintro (a | b | ⟨⟩)
    exacts [hrot.isLoopless.not_adj_self a, hrot.isLoopless.not_adj_self b, by simp]
  · rintro (a₁ | b₁ | ⟨⟩) (a₂ | b₂ | ⟨⟩) hne
    exacts [hrot.adj_iff_not_adj fun h ↦ hne (congrArg Sum.inl h), by simp, by simp, by simp,
      hrot.adj_iff_not_adj fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inl) h),
      by simp, by simp, by simp, (hne rfl).elim]

private lemma outDegree_cyclicConnectorTournament_inl (k : ℕ) (a : Fin (2 * k + 1)) :
    (cyclicConnectorTournament k).outDegree (.inl a) = 3 * k + 1 := by
  rw [outDegree_eq_ncard]
  let S₁ : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit) :=
    Sum.inl '' (rotationalTournament k).outNeighborSet a
  let S₂ : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit) :=
    Set.range (Sum.inr ∘ Sum.inl : Fin (2 * k + 1) → _)
  have heq : (cyclicConnectorTournament k).outNeighborSet (.inl a) = S₁ ∪ S₂ := by
    ext x; rcases x with a' | b | ⟨⟩ <;> simp [S₁, S₂]
  have hd : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, h2⟩ ↦
    Sum.inr_ne_inl (h2.trans h1.symm)
  rw [heq, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective, ← outDegree_eq_ncard,
    outDegree_rotationalTournament,
    Set.ncard_range_of_injective (Sum.inr_injective.comp Sum.inl_injective),
    Nat.card_eq_fintype_card, Fintype.card_fin]; omega

private lemma inDegree_cyclicConnectorTournament_inl (k : ℕ) (a : Fin (2 * k + 1)) :
    (cyclicConnectorTournament k).inDegree (.inl a) = k + 1 := by
  have hsum := (isTournament_cyclicConnectorTournament k).outDegree_add_inDegree (.inl a)
  rw [outDegree_cyclicConnectorTournament_inl, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unit] at hsum; omega

private lemma inDegree_cyclicConnectorTournament_inr_inl (k : ℕ) (b : Fin (2 * k + 1)) :
    (cyclicConnectorTournament k).inDegree (.inr (.inl b)) = 3 * k + 1 := by
  rw [inDegree_eq_ncard]
  let S₁ : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit) :=
    Set.range (Sum.inl : Fin (2 * k + 1) → _)
  let S₂ : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit) :=
    (Sum.inr ∘ Sum.inl) '' (rotationalTournament k).inNeighborSet b
  have heq : (cyclicConnectorTournament k).inNeighborSet (.inr (.inl b)) = S₁ ∪ S₂ := by
    ext x; rcases x with a | b' | ⟨⟩ <;> simp [S₁, S₂]
  have hd : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, _, h2⟩ ↦
    Sum.inr_ne_inl (h2.trans h1.symm)
  rw [heq, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, Fintype.card_fin,
    Set.ncard_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective),
    ← inDegree_eq_ncard, inDegree_rotationalTournament]; omega

private lemma outDegree_cyclicConnectorTournament_inr_inl (k : ℕ) (b : Fin (2 * k + 1)) :
    (cyclicConnectorTournament k).outDegree (.inr (.inl b)) = k + 1 := by
  have hsum := (isTournament_cyclicConnectorTournament k).outDegree_add_inDegree (.inr (.inl b))
  rw [inDegree_cyclicConnectorTournament_inr_inl, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unit] at hsum; omega

private lemma outDegree_cyclicConnectorTournament_unit (k : ℕ) :
    (cyclicConnectorTournament k).outDegree (.inr (.inr ())) = 2 * k + 1 := by
  rw [outDegree_eq_ncard, show (cyclicConnectorTournament k).outNeighborSet (.inr (.inr ())) =
    Set.range (Sum.inl : Fin (2 * k + 1) → _) by ext x; rcases x with a | b | ⟨⟩ <;> simp,
    Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma inDegree_cyclicConnectorTournament_unit (k : ℕ) :
    (cyclicConnectorTournament k).inDegree (.inr (.inr ())) = 2 * k + 1 := by
  have hsum := (isTournament_cyclicConnectorTournament k).outDegree_add_inDegree (.inr (.inr ()))
  rw [outDegree_cyclicConnectorTournament_unit, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unit] at hsum; omega

/-- For every `k : ℕ`, `cyclicConnectorTournament k` has minimum semidegree `k + 1`, matching
`(Fintype.card (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit) + 2) / 4` with equality. -/
@[simp]
theorem minSemidegree_cyclicConnectorTournament (k : ℕ) :
    (cyclicConnectorTournament k).minSemidegree = k + 1 := by
  refine le_antisymm ?_ (le_minSemidegree_iff.mpr ?_)
  · rw [minSemidegree_def]
    exact (min_le_right _ _).trans
      (((cyclicConnectorTournament k).minInDegree_le (.inl ⟨0, by omega⟩)).trans_eq
        (inDegree_cyclicConnectorTournament_inl k ⟨0, by omega⟩))
  · rintro (a | b | ⟨⟩)
    · rw [outDegree_cyclicConnectorTournament_inl, inDegree_cyclicConnectorTournament_inl]; omega
    · rw [outDegree_cyclicConnectorTournament_inr_inl,
        inDegree_cyclicConnectorTournament_inr_inl]; omega
    · rw [outDegree_cyclicConnectorTournament_unit, inDegree_cyclicConnectorTournament_unit]; omega

private lemma minSemidegree_induce_map_eq {W V : Type*} [Fintype W]
    (E : Digraph W) (D : Digraph V) (f : W ↪ V)
    (hadj : ∀ x y : W, D.Adj (f x) (f y) ↔ E.Adj x y) :
    (D.induce ((Finset.univ.map f : Finset V) : Set V)).minSemidegree = E.minSemidegree := by
  classical
  set U : Set V := ((Finset.univ.map f : Finset V) : Set V)
  have hmem : ∀ w : W, f w ∈ U := fun w ↦ Finset.mem_coe.mpr (Finset.mem_map_of_mem f (mem_univ w))
  have hsurj : ∀ u : U, ∃ w : W, f w = u.1 := fun u ↦ by
    obtain ⟨w, -, hw⟩ := Finset.mem_map.mp (Finset.mem_coe.mp u.2); exact ⟨w, hw⟩
  let e : W ≃ U := Equiv.ofBijective (fun w ↦ ⟨f w, hmem w⟩)
    ⟨fun w₁ w₂ h ↦ f.injective (Subtype.ext_iff.mp h),
      fun u ↦ let ⟨w, hw⟩ := hsurj u; ⟨w, Subtype.ext hw⟩⟩
  let φ : E.Iso (D.induce U) :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        change (D.induce U).Adj ⟨f x, hmem x⟩ ⟨f y, hmem y⟩ ↔ E.Adj x y
        rw [induce_adj]; exact hadj x y }
  have hout : Set.range (D.induce U).outDegree = Set.range E.outDegree :=
    ((φ.toEquiv.surjective.range_comp (D.induce U).outDegree).symm).trans
      (congrArg Set.range (funext fun w ↦ φ.outDegree_eq w))
  have hin : Set.range (D.induce U).inDegree = Set.range E.inDegree :=
    ((φ.toEquiv.surjective.range_comp (D.induce U).inDegree).symm).trans
      (congrArg Set.range (funext fun w ↦ φ.inDegree_eq w))
  rw [minSemidegree_def, minOutDegree_def, minInDegree_def, hout, hin, ← minOutDegree_def,
    ← minInDegree_def, ← minSemidegree_def]

/-- **Joint extremal non-vacuity witness** on `cyclicConnectorTournament k` (`4 * k + 3` vertices):
there exists `k ≥ 2` such that `T = cyclicConnectorTournament k` simultaneously inhabits all
hypotheses of `exists_isEpsGoodPartition_rpow`, `isHamiltonian_induce_of_not_badEvents`, and
`eventually_setBernoulli_isHamiltonian_of_connectors` (at `p = 1 / 2`, `ε = 1 / 200`, `s = 1`,
`σ = 1 / 8`), with unique `k`-connector `.inr (.inr ())` and random induced Hamiltonicity
probability at least `3 / 8`. -/
theorem exists_cyclicConnectorTournament_goodPartition_witness :
    ∃ (k : ℕ), 2 ≤ k ∧
      let T := cyclicConnectorTournament k
      let V := Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit
      T.IsTournament ∧
      Fintype.card V = 4 * k + 3 ∧
      (Fintype.card V + 2) / 4 = T.minSemidegree ∧
      (∃ A₀ B₀ : Finset V, IsBalancedBipartition A₀ B₀ ∧
        (1 - (1 / 200 : ℝ) ^ 6) * (A₀.card : ℝ) * (B₀.card : ℝ) ≤
          (T.arcCountBetween A₀ B₀ : ℝ)) ∧
      (∃ A B X : Finset V,
        IsEpsGoodPartition T (1 / 200 : ℝ) A B X ∧
        IsConnector T A B k (.inr (.inr ())) ∧
        ¬ badEvent1 X (Set.univ : Set V) ∧
        ¬ badEvent2 T A B (Set.univ : Set V) ∧
        ¬ badEvent3 T A B (Set.univ : Set V) ∧
        ¬ badEvent4 T A B (Set.univ : Set V) ∧
        (T.induce (Set.univ : Set V)).IsHamiltonian ∧
        (3 / 8 : ℝ) ≤
          (setBer((Set.univ : Set V), ⟨1 / 2, by norm_num⟩)).real
            {S : Set V | (T.induce S).IsHamiltonian}) := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp₀ : 0 < (p : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hp₁ : (p : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨N_conn, hN_conn⟩ := IsTournament.eventually_setBernoulli_isHamiltonian_of_connectors
    hp₀ hp₁ (ε := 1 / 200) (by norm_num) (by norm_num) (σ := 1 / 8) (by norm_num) (by norm_num)
  let k_log : ℕ := Nat.ceil (2 * Real.logb (1 / (1 - (p : ℝ))) ((1 : ℝ) / (1 / 8 : ℝ)))
  let k_eps : ℕ := 200 ^ 6
  let k : ℕ := max 200 (max N_conn (max k_log k_eps))
  have hk2 : 2 ≤ k := by omega
  have hk200 : 200 ≤ k := le_max_left _ _
  have hkN : N_conn ≤ 4 * k + 3 := by
    have : N_conn ≤ k := (le_max_left _ _).trans (le_max_right _ _); omega
  have hk_log_le : k_log ≤ k :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hk_eps_le : k_eps ≤ k :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  set V := Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit
  set T := cyclicConnectorTournament k
  have hT : T.IsTournament := isTournament_cyclicConnectorTournament k
  have hcardV : Fintype.card V = 4 * k + 3 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
  have hmin_eq : (Fintype.card V + 2) / 4 = T.minSemidegree := by
    rw [hcardV, minSemidegree_cyclicConnectorTournament]; omega
  let fA : Fin (2 * k + 1) ↪ V := ⟨Sum.inl, Sum.inl_injective⟩
  let fB : Fin (2 * k + 1) ↪ V := ⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩
  let A : Finset V := Finset.univ.map fA
  let B : Finset V := Finset.univ.map fB
  let x₀ : V := .inr (.inr ())
  let X : Finset V := {x₀}
  have hA_card : A.card = 2 * k + 1 := by simp [A]
  have hB_card : B.card = 2 * k + 1 := by simp [B]
  have hX_card : X.card = 1 := by simp [X]
  have hmemA : ∀ v : V, v ∈ A ↔ ∃ a, v = .inl a := fun v ↦ by simp [A, fA, eq_comm]
  have hmemB : ∀ v : V, v ∈ B ↔ ∃ b, v = .inr (.inl b) := fun v ↦ by
    simp [B, fB, Function.comp_apply, eq_comm]
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
    obtain ⟨a, rfl⟩ := (hmemA v).mp hvA; obtain ⟨b, hb⟩ := (hmemB _).mp hvB; exact Sum.inl_ne_inr hb
  have hAX : Disjoint A X := Finset.disjoint_singleton_right.mpr fun hvA ↦ by
    obtain ⟨a, ha⟩ := (hmemA x₀).mp hvA; exact Sum.inr_ne_inl ha
  have hBX : Disjoint B X := Finset.disjoint_singleton_right.mpr fun hvB ↦ by
    obtain ⟨b, hb⟩ := (hmemB x₀).mp hvB; exact Sum.inr_ne_inl (Sum.inr.inj hb)
  have huniv_ABX : (A : Set V) ∪ (B : Set V) ∪ (X : Set V) = Set.univ := by
    ext v; rcases v with a | b | ⟨⟩
    exacts [iff_of_true (.inl (.inl (Finset.mem_coe.mpr ((hmemA _).mpr ⟨a, rfl⟩)))) trivial,
      iff_of_true (.inl (.inr (Finset.mem_coe.mpr ((hmemB _).mpr ⟨b, rfl⟩)))) trivial,
      iff_of_true (.inr (by simp [X, x₀])) trivial]
  have hdeg_indA : (T.induce (A : Set V)).minSemidegree = k := by
    rw [minSemidegree_induce_map_eq (rotationalTournament k) T fA (fun _ _ ↦ by simp [T, fA]),
      minSemidegree_rotationalTournament]
  have hdeg_indB : (T.induce (B : Set V)).minSemidegree = k := by
    rw [minSemidegree_induce_map_eq (rotationalTournament k) T fB (fun _ _ ↦ by simp [T, fB]),
      minSemidegree_rotationalTournament]
  have harc_AB : T.arcCountBetween A B = (2 * k + 1) * (2 * k + 1) := by
    have hBA_zero : T.arcCountBetween B A = 0 :=
      arcCountBetween_eq_zero_iff.mpr fun u huB v hvA ↦ by
        obtain ⟨b, rfl⟩ := (hmemB u).mp huB; obtain ⟨a, rfl⟩ := (hmemA v).mp hvA; simp [T]
    have hsum := hT.arcCountBetween_add_symm_eq_mul hAB
    rw [hBA_zero, add_zero, hA_card, hB_card] at hsum; exact hsum
  have hpart : IsEpsGoodPartition T (1 / 200 : ℝ) A B X := by
    rw [isEpsGoodPartition_iff, hcardV, hA_card, hB_card, hdeg_indA, hdeg_indB, harc_AB]
    have hk_r : (200 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk200
    refine ⟨hAB, hAX, hBX, huniv_ABX, ?_, ?_, ?_, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
    · push_cast
      have hsq_nn : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by positivity
      linarith
  have hbal_ex : ∃ A₀ B₀ : Finset V, IsBalancedBipartition A₀ B₀ ∧
      (1 - (1 / 200 : ℝ) ^ 6) * (A₀.card : ℝ) * (B₀.card : ℝ) ≤
        (T.arcCountBetween A₀ B₀ : ℝ) := by
    classical
    let B₀ : Finset V := B ∪ X
    have hB₀_card : B₀.card = 2 * k + 2 := by
      rw [Finset.card_union_of_disjoint hBX, hB_card, hX_card]
    have hbal : IsBalancedBipartition A B₀ :=
      (isBalancedBipartition_iff_of_two_le_card (by rw [hcardV]; omega)).mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hAB, hAX⟩,
          by simpa [B₀, Finset.coe_union, Set.union_assoc] using huniv_ABX,
          by rw [hA_card, hB₀_card]; omega, by rw [hA_card, hB₀_card]⟩
    have harc_r : (((2 * k + 1) * (2 * k + 1) : ℕ) : ℝ) ≤ (T.arcCountBetween A B₀ : ℝ) := by
      exact_mod_cast harc_AB ▸ T.arcCountBetween_mono_right A Finset.subset_union_left
    have hk_eps_r : (200 : ℝ) ^ 6 ≤ (k : ℝ) := by
      have hc : ((200 ^ 6 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_eps_le
      rwa [Nat.cast_pow, Nat.cast_ofNat] at hc
    have h1_le : (1 : ℝ) ≤ (1 / 200 : ℝ) ^ 6 * (k : ℝ) := by
      calc
        (1 : ℝ) = (1 / 200 : ℝ) ^ 6 * (200 : ℝ) ^ 6 := by rw [← mul_pow]; norm_num
        _ ≤ (1 / 200 : ℝ) ^ 6 * (k : ℝ) := mul_le_mul_of_nonneg_left hk_eps_r (by positivity)
    have hlin : (1 - (1 / 200 : ℝ) ^ 6) * (2 * (k : ℝ) + 2) ≤ 2 * (k : ℝ) + 1 := by
      have hc_nn : (0 : ℝ) ≤ (1 / 200 : ℝ) ^ 6 := by positivity
      linarith
    have hprod_le : (1 - (1 / 200 : ℝ) ^ 6) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) ≤
        (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hlin (show (0 : ℝ) ≤ 2 * (k : ℝ) + 1 by positivity)
      linarith [show (2 * (k : ℝ) + 1) * ((1 - (1 / 200 : ℝ) ^ 6) * (2 * (k : ℝ) + 2)) =
        (1 - (1 / 200 : ℝ) ^ 6) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) by ring]
    refine ⟨A, B₀, hbal, ?_⟩
    rw [hA_card, hB₀_card]; push_cast at harc_r ⊢; linarith
  have hconn_x₀ : IsConnector T A B k x₀ := by
    rw [isConnector_iff,
      Set.inter_eq_right.mpr fun v hvA ↦ by
        obtain ⟨a, rfl⟩ := (hmemA v).mp (Finset.mem_coe.mp hvA); simp [T, x₀],
      Set.inter_eq_right.mpr fun v hvB ↦ by
        obtain ⟨b, rfl⟩ := (hmemB v).mp (Finset.mem_coe.mp hvB); simp [T, x₀],
      Set.ncard_coe_finset, Set.ncard_coe_finset, hA_card, hB_card]; omega
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
  have hnb1 : ¬ badEvent1 X (Set.univ : Set V) := by
    rw [badEvent1_iff, Set.univ_inter, Set.ncard_coe_finset, hX_card, Set.ncard_univ,
      Nat.card_eq_fintype_card, hcardV]; push_cast; linarith
  have hnb2 : ¬ badEvent2 T A B (Set.univ : Set V) := by
    rw [badEvent2_iff, Set.inter_univ, Set.inter_univ, induceMinSemidegree_coe,
      induceMinSemidegree_coe, induceMinSemidegree_univ, hdeg_indA, hdeg_indB,
      minSemidegree_cyclicConnectorTournament, Set.ncard_coe_finset, Set.ncard_coe_finset,
      Set.ncard_univ, Nat.card_eq_fintype_card, hA_card, hB_card, hcardV]
    push Not; refine ⟨?_, ?_, ?_⟩ <;> { push_cast; linarith }
  let aU : (Set.univ : Set V) := ⟨.inl ⟨0, by omega⟩, trivial⟩
  let bU : (Set.univ : Set V) := ⟨.inr (.inl ⟨0, by omega⟩), trivial⟩
  let xU : (Set.univ : Set V) := ⟨x₀, trivial⟩
  have hnb3 : ¬ badEvent3 T A B (Set.univ : Set V) :=
    badEvent3_iff.not.mpr (not_not.mpr ⟨aU, bU, (hmemA _).mpr ⟨_, rfl⟩, (hmemB _).mpr ⟨_, rfl⟩,
      .single (induce_adj.mpr (by simp [T, aU, bU]))⟩)
  have hnb4 : ¬ badEvent4 T A B (Set.univ : Set V) :=
    badEvent4_iff.not.mpr (not_not.mpr ⟨bU, aU, (hmemB _).mpr ⟨_, rfl⟩, (hmemA _).mpr ⟨_, rfl⟩,
      (ReflTransGen.single (b := xU) (induce_adj.mpr (by simp [T, bU, xU, x₀]))).tail
        (induce_adj.mpr (by simp [T, xU, aU, x₀]))⟩)
  have hHam_univ := IsTournament.isHamiltonian_induce_of_not_badEvents hT hpart hnb1 hnb2 hnb3 hnb4
  have hlog_le : 2 * Real.logb (1 / (1 - (p : ℝ))) ((1 : ℝ) / (1 / 8 : ℝ)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hk_log_le)
  have hprob := hN_conn V (hcardV ▸ hkN) T hT hmin_eq.le (C := {x₀}) (s := 1) (k := k)
    le_rfl (by simpa using hlog_le) hpart (by simp)
    (fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; exact hconn_x₀)
  have h38 : (3 / 8 : ℝ) = 1 - (1 - (p : ℝ)) ^ 1 - 1 / 8 := by
    change (3 / 8 : ℝ) = 1 - (1 - (1 / 2 : ℝ)) ^ 1 - 1 / 8; norm_num
  exact ⟨k, hk2, hT, hcardV, hmin_eq, hbal_ex, A, B, X, hpart, hconn_x₀,
    hnb1, hnb2, hnb3, hnb4, hHam_univ, h38 ▸ hprob⟩

end CyclicConnectorWitness

end Papers.arxiv_2508_03634
