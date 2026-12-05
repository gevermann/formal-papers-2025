module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Riazanov, Anastasia Sofronova, Dmitry
   Sokolov, Weiqiang Yuan, "Searching for Falsified Clause in Random (log n)-CNFs is Hard for
   Randomized Communication", arXiv:2507.12124, https://arxiv.org/abs/2507.12124. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12124.RandomExpansion
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic unique-neighbor decomposition and good random variable partitions

This module proves Section 3.1 and Appendix A of arXiv:2507.12124:

## Main definitions

* `randomCNFWithPartition`: joint distribution sampling a random `Δ`-CNF `φ ~ 𝔉(m, n, Δ)` and
  an independent uniformly random variable subset `A ⊆ Fin n`.

## Main results

* `exists_disjoint_private_neighbors`: deterministic unique-neighbor private-set decomposition of
  any small vertex set in an `(r, Δ, (1 - η) Δ)`-expander (`appendix.tex:51-63`).
* `partition_expander_of_isExpander`: deleting `Err_A ∪ Err_{Aᶜ}` from `G_A` in a `(1 - η)`-expander
  deterministically yields an `(r, Δ, (δ - 2 η) Δ)`-expander (`appendix.tex:46-84`).
* `expected_card_errClauses_le`, `prob_exists_errClause_unsat_le`: expected size of `Err_A` and
  union bound for `Err_A` unsatisfiability (`appendix.tex:8-36`).
* `random_partition_isGood_prob_le`, `random_partition_isGood_whp`: a uniformly random variable
  partition `(A, Aᶜ)` is `δ`-good w.h.p. for all `0 < δ ≤ 1 / 10` (`lem:partition`).
-/

public section

namespace Papers.arxiv_2507_12124

open Cslib Cslib.Probability Filter Topology

/-! ### Joint distribution of a random CNF and an independent uniform variable partition -/

/-- Joint distribution sampling `φ ~ randomCNF m n Δ` and an independent uniformly random variable
subset `A ⊆ Fin n`. -/
noncomputable def randomCNFWithPartition (m n Δ : ℕ) (hΔ : Δ ≤ n) :
    PMF (KCNF m n Δ × Finset (Fin n)) :=
  (randomCNF m n Δ hΔ).bind fun φ ↦
    (PMF.uniformOfFintype (Finset (Fin n))).map fun A ↦ (φ, A)

/-- Pointwise mass of `randomCNFWithPartition` factors as the product of the two marginals. -/
theorem randomCNFWithPartition_apply {m n Δ : ℕ} (hΔ : Δ ≤ n) (φ : KCNF m n Δ)
    (A : Finset (Fin n)) :
    randomCNFWithPartition m n Δ hΔ (φ, A) =
      randomCNF m n Δ hΔ φ * PMF.uniformOfFintype (Finset (Fin n)) A := by
  rw [randomCNFWithPartition]
  exact PMF.bind_pair_apply (randomCNF m n Δ hΔ)
    (fun _ ↦ PMF.uniformOfFintype (Finset (Fin n))) φ A

/-! ### Deterministic unique-neighbor partition and expansion (`appendix.tex:46-84`) -/

section DeterministicPartitionExpansion

/-- **Unique-neighbor private-set decomposition (`appendix.tex:51-63`)**:
In any `(r, Δ, (1 - η) Δ)`-expander `G`, every left subset `U` of size at most `r` admits
pairwise-disjoint private neighbor sets `N_i ⊆ G.neighbors i` (`i ∈ U`) of cardinality at least
`(1 - 2 * η) * Δ`. -/
theorem exists_disjoint_private_neighbors {L R : Type*} [DecidableEq R]
    {G : BipartiteGraph L R} {r Δ : ℕ} {η : ℝ} (hG : G.IsExpander r Δ (1 - η))
    {U : Finset L} (hU : U.card ≤ r) :
    ∃ N : L → Finset R,
      (∀ i ∈ U, N i ⊆ G.neighbors i ∧ (1 - 2 * η) * Δ ≤ (N i).card) ∧
      (U : Set L).PairwiseDisjoint N := by
  classical
  suffices h : ∀ k (U : Finset L), U.card = k → U.card ≤ r →
      ∃ N : L → Finset R,
        (∀ i ∈ U, N i ⊆ G.neighbors i ∧ (1 - 2 * η) * Δ ≤ (N i).card) ∧
        (∀ i ∈ U, N i ⊆ G.neighborsSet U) ∧
        (U : Set L).PairwiseDisjoint N by
    obtain ⟨N, h1, _, h3⟩ := h U.card U rfl hU
    exact ⟨N, h1, h3⟩
  intro k
  induction k with
  | zero =>
    intro U hUk _
    have hUe : U = ∅ := Finset.card_eq_zero.mp hUk
    subst hUe
    exact ⟨fun _ ↦ ∅, by simp, by simp, by simp⟩
  | succ k ih =>
    intro U hUk hUr
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    let degIn : R → ℕ := fun v ↦ (U.filter fun u ↦ v ∈ G.neighbors u).card
    let uniq : Finset R := (G.neighborsSet U).filter fun v ↦ degIn v = 1
    have hdouble : ∑ u ∈ U, (G.neighbors u).card = ∑ v ∈ G.neighborsSet U, degIn v := by
      have hlhs : ∑ u ∈ U, (G.neighbors u).card =
          ∑ u ∈ U, ∑ v ∈ G.neighborsSet U, if v ∈ G.neighbors u then 1 else 0 := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [← Finset.card_filter]
        congr 1
        ext v
        simp only [Finset.mem_filter, iff_and_self]
        intro hv
        exact (BipartiteGraph.mem_neighborsSet_iff G).mpr ⟨u, hu, hv⟩
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [degIn]
      rw [Finset.card_filter]
    have hsum_le : ∑ u ∈ U, (G.neighbors u).card ≤ Δ * U.card := by
      calc ∑ u ∈ U, (G.neighbors u).card
          ≤ ∑ _u ∈ U, Δ := Finset.sum_le_sum fun u _ ↦ hG.card_neighbors_le u
        _ = U.card * Δ := by simp
        _ = Δ * U.card := Nat.mul_comm _ _
    have hsum_ge : uniq.card + 2 * ((G.neighborsSet U).card - uniq.card) ≤
        ∑ v ∈ G.neighborsSet U, degIn v := by
      have hsplit : ∑ v ∈ G.neighborsSet U, degIn v =
          (∑ v ∈ uniq, degIn v) + ∑ v ∈ G.neighborsSet U \ uniq, degIn v := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      rw [hsplit]
      have h1 : ∑ v ∈ uniq, degIn v = uniq.card := by
        calc ∑ v ∈ uniq, degIn v = ∑ _v ∈ uniq, 1 :=
              Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
          _ = uniq.card := by simp
      have h2 : 2 * ((G.neighborsSet U).card - uniq.card) ≤
          ∑ v ∈ G.neighborsSet U \ uniq, degIn v := by
        have hge2 : ∀ v ∈ G.neighborsSet U \ uniq, 2 ≤ degIn v := by
          intro v hv
          obtain ⟨hvN, hvNot⟩ := Finset.mem_sdiff.mp hv
          obtain ⟨u, huU, hvu⟩ := (BipartiteGraph.mem_neighborsSet_iff G).mp hvN
          have hpos : 0 < degIn v := Finset.card_pos.mpr
            ⟨u, Finset.mem_filter.mpr ⟨huU, hvu⟩⟩
          have hne1 : degIn v ≠ 1 := fun h1' ↦
            hvNot (Finset.mem_filter.mpr ⟨hvN, h1'⟩)
          omega
        calc 2 * ((G.neighborsSet U).card - uniq.card)
            = 2 * (G.neighborsSet U \ uniq).card := by
              rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
          _ = ∑ _v ∈ G.neighborsSet U \ uniq, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ v ∈ G.neighborsSet U \ uniq, degIn v := Finset.sum_le_sum hge2
      omega
    have huniq_sub : uniq.card ≤ (G.neighborsSet U).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have huniq_ge : (1 - 2 * η) * Δ * U.card ≤ uniq.card := by
      have hexp := hG.card_neighborsSet_ge hUr
      have hcomb : (uniq.card : ℝ) + 2 * (((G.neighborsSet U).card : ℝ) - uniq.card) ≤
          Δ * U.card := by
        have hnat : uniq.card + 2 * ((G.neighborsSet U).card - uniq.card) ≤ Δ * U.card :=
          hsum_ge.trans (hdouble ▸ hsum_le)
        have hcast : ((uniq.card + 2 * ((G.neighborsSet U).card - uniq.card) : ℕ) : ℝ) ≤
            ((Δ * U.card : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub huniq_sub,
          Nat.cast_mul] at hcast
        exact hcast
      linarith
    have huniq_sum : ∑ u ∈ U, (uniq ∩ G.neighbors u).card = uniq.card := by
      have h1 : ∑ u ∈ U, (uniq ∩ G.neighbors u).card =
          ∑ u ∈ U, ∑ v ∈ uniq, if v ∈ G.neighbors u then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.card_filter]
        rfl
      rw [h1, Finset.sum_comm]
      calc ∑ v ∈ uniq, ∑ u ∈ U, (if v ∈ G.neighbors u then 1 else 0)
          = ∑ v ∈ uniq, degIn v :=
            Finset.sum_congr rfl fun v _ ↦ by dsimp only [degIn]; rw [Finset.card_filter]
        _ = ∑ _v ∈ uniq, 1 := Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = uniq.card := by simp
    have hex_i : ∃ i ∈ U, (1 - 2 * η) * Δ ≤ ((uniq ∩ G.neighbors i).card : ℝ) := by
      by_contra hall
      push Not at hall
      have hlt : ∑ u ∈ U, ((uniq ∩ G.neighbors u).card : ℝ) <
          ∑ _u ∈ U, (1 - 2 * η) * Δ :=
        Finset.sum_lt_sum_of_nonempty hUne hall
      rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, huniq_sum] at hlt
      linarith
    obtain ⟨i, hiU, hi_ge⟩ := hex_i
    have herase_card : (U.erase i).card = k := by
      rw [Finset.card_erase_of_mem hiU, hUk]; rfl
    have herase_le : (U.erase i).card ≤ r :=
      (Finset.card_le_card (Finset.erase_subset i U)).trans hUr
    obtain ⟨N', hN'1, hN'2, hN'3⟩ := ih (U.erase i) herase_card herase_le
    let N : L → Finset R := fun u ↦ if u = i then uniq ∩ G.neighbors i else N' u
    have hdisj_i : Disjoint (uniq ∩ G.neighbors i) (G.neighborsSet (U.erase i)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨hv_uniq, hvi⟩ := Finset.mem_inter.mp hv1
      obtain ⟨j, hj_er, hvj⟩ := (BipartiteGraph.mem_neighborsSet_iff G).mp hv2
      obtain ⟨hji, hjU⟩ := Finset.mem_erase.mp hj_er
      have hdeg1 : degIn v = 1 := (Finset.mem_filter.mp hv_uniq).2
      have hsub2 : ({i, j} : Finset L) ⊆ U.filter fun u ↦ v ∈ G.neighbors u := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_filter.mpr ⟨hiU, hvi⟩
        · rw [Finset.mem_singleton.mp hu']
          exact Finset.mem_filter.mpr ⟨hjU, hvj⟩
      have hcard2 := Finset.card_le_card hsub2
      rw [Finset.card_pair (Ne.symm hji)] at hcard2
      change 2 ≤ degIn v at hcard2
      omega
    refine ⟨N, ?_, ?_, ?_⟩
    · intro u hu
      by_cases hui : u = i
      · subst hui
        simp only [N, ↓reduceIte]
        exact ⟨Finset.inter_subset_right, hi_ge⟩
      · simp only [N, hui, ↓reduceIte]
        exact hN'1 u (Finset.mem_erase.mpr ⟨hui, hu⟩)
    · intro u hu
      by_cases hui : u = i
      · subst hui
        simp only [N, ↓reduceIte]
        exact Finset.inter_subset_left.trans (Finset.filter_subset _ _)
      · simp only [N, hui, ↓reduceIte]
        exact (hN'2 u (Finset.mem_erase.mpr ⟨hui, hu⟩)).trans
          (G.neighborsSet_mono (Finset.erase_subset i U))
    · intro u hu v hv huv
      change Disjoint (N u) (N v)
      dsimp only [N]
      by_cases hui : u = i
      · subst hui
        have hvi : v ≠ u := huv.symm
        simp only [↓reduceIte, hvi]
        exact Finset.disjoint_of_subset_right (hN'2 v (Finset.mem_erase.mpr ⟨hvi, hv⟩)) hdisj_i
      · by_cases hvi : v = i
        · subst hvi
          simp only [hui, ↓reduceIte]
          exact (Finset.disjoint_of_subset_right
            (hN'2 u (Finset.mem_erase.mpr ⟨hui, hu⟩)) hdisj_i).symm
        · simp only [hui, hvi, ↓reduceIte]
          exact hN'3 (Finset.mem_erase.mpr ⟨hui, hu⟩) (Finset.mem_erase.mpr ⟨hvi, hv⟩) huv

/-- **Deterministic partition expansion (`appendix.tex:46-84`)**:
If `φ.graph` is an `(r, Δ, (1 - η) Δ)`-expander, then for *every* variable subset `A ⊆ Fin n` and
*every* `δ : ℝ`, deleting `Err_A ∪ Err_{Aᶜ}` from `G_A` yields an `(r, Δ, (δ - 2 η) Δ)`-expander.
Setting `η = δ / 4` yields `(r, Δ, (δ / 2) Δ)`-expansion unconditionally. -/
theorem partition_expander_of_isExpander {m n r Δ : ℕ} {η δ : ℝ}
    {φ : KCNF m n Δ} (hG : φ.graph.IsExpander r Δ (1 - η)) (A : Finset (Fin n)) :
    ((φ.graph.restrictRight A).deleteLeft (errClauses φ A δ ∪ errClauses φ Aᶜ δ)).IsExpander
      r Δ (δ - 2 * η) := by
  classical
  set E : Finset (Fin m) := errClauses φ A δ ∪ errClauses φ Aᶜ δ
  rw [BipartiteGraph.isExpander_iff]
  refine ⟨fun u ↦ ?_, fun U hU ↦ ?_⟩
  · simp only [BipartiteGraph.deleteLeft_neighbors, BipartiteGraph.restrictRight_neighbors,
      KCNF.graph_neighbors]
    exact (Finset.card_le_card Finset.inter_subset_left).trans (φ u.1).card_vars.le
  set U' : Finset (Fin m) := U.map ⟨Subtype.val, Subtype.val_injective⟩
  have hU'_card : U'.card = U.card := Finset.card_map _
  obtain ⟨N, hN_prop, hN_disj⟩ := exists_disjoint_private_neighbors hG (hU'_card ▸ hU)
  have hNiA_ge : ∀ i ∈ U', (δ - 2 * η) * Δ ≤ ((N i ∩ A).card : ℝ) := by
    intro i hi
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hi
    dsimp only [Function.Embedding.coeFn_mk]
    have hnot_Ac : u.1 ∉ errClauses φ Aᶜ δ := fun h ↦ u.2 (Finset.mem_union_right _ h)
    rw [mem_errClauses_iff] at hnot_Ac
    push Not at hnot_Ac
    have hpart_vars : ((φ u.1).vars ∩ A).card + ((φ u.1).vars ∩ Aᶜ).card = Δ := by
      have hdisj : Disjoint ((φ u.1).vars ∩ A) ((φ u.1).vars ∩ Aᶜ) :=
        Finset.disjoint_left.mpr fun v h1 h2 ↦
          Finset.mem_compl.mp (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).2
      have hunion : ((φ u.1).vars ∩ A) ∪ ((φ u.1).vars ∩ Aᶜ) = (φ u.1).vars := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, (φ u.1).card_vars]
    have hvarsA_ge : δ * Δ ≤ (((φ u.1).vars ∩ A).card : ℝ) := by
      have hcast : (((φ u.1).vars ∩ A).card : ℝ) + (((φ u.1).vars ∩ Aᶜ).card : ℝ) = Δ := by
        exact_mod_cast hpart_vars
      linarith
    obtain ⟨hNi_sub, hNi_ge⟩ := hN_prop u.1 hi
    rw [KCNF.graph_neighbors] at hNi_sub
    have hcov : ((φ u.1).vars ∩ A).card ≤ (N u.1 ∩ A).card + ((φ u.1).vars \ N u.1).card := by
      have hsub : (φ u.1).vars ∩ A ⊆ (N u.1 ∩ A) ∪ ((φ u.1).vars \ N u.1) := by
        intro v hv
        obtain ⟨hvv, hvA⟩ := Finset.mem_inter.mp hv
        by_cases hvN : v ∈ N u.1
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvN, hvA⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvv, hvN⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hsdiff_eq : ((φ u.1).vars \ N u.1).card = Δ - (N u.1).card := by
      rw [Finset.card_sdiff_of_subset hNi_sub, (φ u.1).card_vars]
    have hNi_le_Δ : (N u.1).card ≤ Δ :=
      (Finset.card_le_card hNi_sub).trans (φ u.1).card_vars.le
    have hcovR : (((φ u.1).vars ∩ A).card : ℝ) ≤
        ((N u.1 ∩ A).card : ℝ) + ((Δ : ℝ) - (N u.1).card) := by
      have h1 : (((φ u.1).vars ∩ A).card : ℝ) ≤
          ((N u.1 ∩ A).card : ℝ) + (((φ u.1).vars \ N u.1).card : ℝ) := by exact_mod_cast hcov
      rwa [hsdiff_eq, Nat.cast_sub hNi_le_Δ] at h1
    linarith
  have hsub_nb : U'.biUnion (fun i ↦ N i ∩ A) ⊆
      ((φ.graph.restrictRight A).deleteLeft E).neighborsSet U := by
    intro v hv
    obtain ⟨i, hiU', hvNiA⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨u, huU, rfl⟩ := Finset.mem_map.mp hiU'
    obtain ⟨hvN, hvA⟩ := Finset.mem_inter.mp hvNiA
    rw [BipartiteGraph.mem_neighborsSet_iff]
    refine ⟨u, huU, ?_⟩
    simp only [BipartiteGraph.deleteLeft_neighbors, BipartiteGraph.restrictRight_neighbors,
      KCNF.graph_neighbors, Finset.mem_inter]
    exact ⟨(KCNF.graph_neighbors φ u.1 ▸ (hN_prop u.1 hiU').1) hvN, hvA⟩
  have hdisj_A : (U' : Set (Fin m)).PairwiseDisjoint (fun i ↦ N i ∩ A) :=
    fun i hi j hj hij ↦
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hN_disj hi hj hij)
  calc (δ - 2 * η) * Δ * U.card
      = ∑ _i ∈ U', (δ - 2 * η) * Δ := by simp [hU'_card, mul_comm]
    _ ≤ ∑ i ∈ U', ((N i ∩ A).card : ℝ) := Finset.sum_le_sum hNiA_ge
    _ = ((U'.biUnion fun i ↦ N i ∩ A).card : ℝ) := by
        rw [Finset.card_biUnion hdisj_A, Nat.cast_sum]
    _ ≤ ((((φ.graph.restrictRight A).deleteLeft E).neighborsSet U).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub_nb)

end DeterministicPartitionExpansion

/-! ### Good random variable partitions (`lem:partition`) -/

section GoodPartition

/-- For any `s : Finset (Fin n)` of size `Δ` and any `k : ℕ`, exactly `Δ.choose k * 2 ^ (n - Δ)`
subsets `A ⊆ Fin n` satisfy `|s ∩ A| = k`. -/
private theorem card_finset_inter_eq {n Δ : ℕ} {s : Finset (Fin n)} (hs : s.card = Δ) (k : ℕ) :
    (Finset.univ.filter fun A : Finset (Fin n) ↦ (s ∩ A).card = k).card =
      Δ.choose k * 2 ^ (n - Δ) := by
  classical
  have heq : (Finset.univ.filter fun A : Finset (Fin n) ↦ (s ∩ A).card = k).card =
      Fintype.card ((s.powersetCard k) × (sᶜ.powerset)) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun A ↦
          (⟨s ∩ A.1, Finset.mem_powersetCard.mpr
              ⟨Finset.inter_subset_left, (Finset.mem_filter.mp A.2).2⟩⟩,
           ⟨A.1 \ s, Finset.mem_powerset.mpr fun v hv ↦
              Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2⟩)
        invFun := fun p ↦
          ⟨p.1.1 ∪ p.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h1 : s ∩ (p.1.1 ∪ p.2.1) = p.1.1 := by
              ext v
              simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hvs, hv1 | hv2⟩
                · exact hv1
                · exact (Finset.mem_compl.mp (Finset.mem_powerset.mp p.2.2 hv2) hvs).elim
              · intro hv1
                exact ⟨(Finset.mem_powersetCard.mp p.1.2).1 hv1, Or.inl hv1⟩
            rw [h1, (Finset.mem_powersetCard.mp p.1.2).2]⟩⟩
        left_inv := fun ⟨A, _⟩ ↦ by
          apply Subtype.ext
          ext v
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
        right_inv := fun ⟨⟨t, ht⟩, ⟨u, hu⟩⟩ ↦ by
          ext v
          · simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hvs, hvt | hvu⟩
              · exact hvt
              · exact (Finset.mem_compl.mp (Finset.mem_powerset.mp hu hvu) hvs).elim
            · intro hvt
              exact ⟨(Finset.mem_powersetCard.mp ht).1 hvt, Or.inl hvt⟩
          · simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hvt | hvu, hvns⟩
              · exact (hvns ((Finset.mem_powersetCard.mp ht).1 hvt)).elim
              · exact hvu
            · intro hvu
              exact ⟨Or.inr hvu, Finset.mem_compl.mp (Finset.mem_powerset.mp hu hvu)⟩ }
  rw [heq, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_powerset, Finset.card_compl, Fintype.card_fin, hs]

/-- Expected number of error clauses `Err_A` under a uniformly random variable subset
`A : Finset (Fin n)` (`appendix.tex:8-16`):
`𝔼_A[|Err_A|] ≤ m * 2 ^ (-(1 - binEntropyTwo δ) * Δ)` for `0 < δ ≤ 1 / 2`. -/
theorem expected_card_errClauses_le {m n Δ : ℕ} (φ : KCNF m n Δ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∑ A : Finset (Fin n),
        ((PMF.uniformOfFintype (Finset (Fin n)) A).toReal * ((errClauses φ A δ).card : ℝ)) ≤
      m * (2 : ℝ) ^ (-(1 - binEntropyTwo δ) * Δ) := by
  classical
  have hcard_univ : (Fintype.card (Finset (Fin n)) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hswap : (∑ A : Finset (Fin n),
        (PMF.uniformOfFintype (Finset (Fin n)) A).toReal * ((errClauses φ A δ).card : ℝ)) =
      ∑ i : Fin m,
        ((PMF.uniformOfFintype (Finset (Fin n))).toOuterMeasure
          { A | i ∈ errClauses φ A δ }).toReal := by
    have h1 : ∀ A : Finset (Fin n),
        ((errClauses φ A δ).card : ℝ) = ∑ i : Fin m, if i ∈ errClauses φ A δ then 1 else 0 := by
      intro A
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases h : i ∈ errClauses φ A δ <;> simp [h]
  rw [hswap]
  have hclause : ∀ i : Fin m,
      ((PMF.uniformOfFintype (Finset (Fin n))).toOuterMeasure
        { A | i ∈ errClauses φ A δ }).toReal ≤ (2 : ℝ) ^ (-(1 - binEntropyTwo δ) * Δ) := by
    intro i
    rw [PMF.toOuterMeasure_uniformOfFintype_toReal, hcard_univ]
    set k : ℕ := Nat.floor (δ * Δ)
    have hsub : (Finset.univ.filter fun A : Finset (Fin n) ↦ A ∈ { A | i ∈ errClauses φ A δ }) ⊆
        (Finset.range (k + 1)).biUnion fun j ↦
          Finset.univ.filter fun A : Finset (Fin n) ↦ ((φ i).vars ∩ A).card = Δ - j := by
      intro A hA
      have hgt : (1 - δ) * Δ < (((φ i).vars ∩ A).card : ℝ) :=
        (mem_errClauses_iff φ A δ i).mp (Finset.mem_filter.mp hA).2
      have hle_Δ : ((φ i).vars ∩ A).card ≤ Δ :=
        (Finset.card_le_card Finset.inter_subset_left).trans (φ i).card_vars.le
      let j : ℕ := Δ - ((φ i).vars ∩ A).card
      have hj_le : (j : ℝ) < δ * Δ := by
        have h1 : (j : ℝ) = (Δ : ℝ) - ((φ i).vars ∩ A).card := by
          dsimp only [j]; exact Nat.cast_sub hle_Δ
        linarith
      have hj_lt : j < k + 1 := by
        have : j ≤ k := Nat.le_floor hj_le.le
        omega
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp only [j]
      omega
    have hΔn : Δ ≤ n := by
      have h1 := Finset.card_le_univ (φ i).vars
      rw [(φ i).card_vars, Fintype.card_fin] at h1
      exact h1
    have hcard_le :
        ((Finset.univ.filter fun A : Finset (Fin n) ↦
            A ∈ { A | i ∈ errClauses φ A δ }).card : ℝ) ≤
          (∑ j ∈ Finset.range (k + 1), (Δ.choose j : ℝ)) * (2 : ℝ) ^ (n - Δ) := by
      have h1 : ((Finset.univ.filter fun A : Finset (Fin n) ↦
            A ∈ { A | i ∈ errClauses φ A δ }).card : ℝ) ≤
          ∑ j ∈ Finset.range (k + 1),
            ((Finset.univ.filter fun A : Finset (Fin n) ↦
              ((φ i).vars ∩ A).card = Δ - j).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      calc _ ≤ ∑ j ∈ Finset.range (k + 1),
              ((Finset.univ.filter fun A : Finset (Fin n) ↦
                ((φ i).vars ∩ A).card = Δ - j).card : ℝ) := h1
        _ = ∑ j ∈ Finset.range (k + 1), (Δ.choose j : ℝ) * (2 : ℝ) ^ (n - Δ) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_le_Δ : j ≤ Δ := by
              have hj1 : (j : ℝ) ≤ k :=
                Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
              have hk1 : (k : ℝ) ≤ δ * Δ := Nat.floor_le (by positivity)
              have h2 : (j : ℝ) ≤ Δ := hj1.trans (hk1.trans (by
                nlinarith [Nat.cast_nonneg (α := ℝ) Δ]))
              exact_mod_cast h2
            rw [card_finset_inter_eq (φ i).card_vars (Δ - j), Nat.choose_symm hj_le_Δ,
              Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = (∑ j ∈ Finset.range (k + 1), (Δ.choose j : ℝ)) * (2 : ℝ) ^ (n - Δ) := by
            rw [Finset.sum_mul]
    have hpow_div : (2 : ℝ) ^ (n - Δ) / (2 : ℝ) ^ n = (2 : ℝ) ^ (-(Δ : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (n - Δ), ← Real.rpow_natCast (2 : ℝ) n,
        ← Real.rpow_sub two_pos, Nat.cast_sub hΔn]
      congr 1; ring
    calc ((Finset.univ.filter fun A : Finset (Fin n) ↦
            A ∈ { A | i ∈ errClauses φ A δ }).card : ℝ) / (2 : ℝ) ^ n
        ≤ ((∑ j ∈ Finset.range (k + 1), (Δ.choose j : ℝ)) * (2 : ℝ) ^ (n - Δ)) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right hcard_le (by positivity)
      _ = (∑ j ∈ Finset.range (k + 1), (Δ.choose j : ℝ)) * (2 : ℝ) ^ (-(Δ : ℝ)) := by
          rw [mul_div_assoc, hpow_div]
      _ ≤ (2 : ℝ) ^ (binEntropyTwo δ * Δ) * (2 : ℝ) ^ (-(Δ : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (sum_choose_le_rpow_binEntropyTwo hδ0 hδhalf (Nat.floor_le (by positivity)))
            (Real.rpow_nonneg zero_le_two _)
      _ = (2 : ℝ) ^ (-(1 - binEntropyTwo δ) * Δ) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
  calc ∑ i : Fin m,
        ((PMF.uniformOfFintype (Finset (Fin n))).toOuterMeasure
          { A | i ∈ errClauses φ A δ }).toReal
      ≤ ∑ _i : Fin m, (2 : ℝ) ^ (-(1 - binEntropyTwo δ) * Δ) :=
        Finset.sum_le_sum fun i _ ↦ hclause i
    _ = m * (2 : ℝ) ^ (-(1 - binEntropyTwo δ) * Δ) := by simp

/-- For a fixed formula `φ` and variable subset `A`, a uniform assignment `x : A → Bool` fails to
satisfy every clause in `Err_A` with probability at most `|Err_A| * 2 ^ (-(1 - δ) * Δ)`
(`appendix.tex:18-27`). -/
theorem prob_exists_errClause_unsat_le {m n Δ : ℕ} (φ : KCNF m n Δ) (A : Finset (Fin n))
    (δ : ℝ) :
    ((PMF.uniformOfFintype (A → Bool)).toOuterMeasure
        { x | ¬∀ i ∈ errClauses φ A δ, (φ i).satOn A x }).toReal ≤
      (errClauses φ A δ).card * (2 : ℝ) ^ (-((1 - δ) * Δ)) := by
  classical
  have hsingle : ∀ i ∈ errClauses φ A δ,
      ((PMF.uniformOfFintype (A → Bool)).toOuterMeasure { x | ¬(φ i).satOn A x }).toReal ≤
        (2 : ℝ) ^ (-((1 - δ) * Δ)) := by
    intro i hi
    rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
    let sA : Finset { v : Fin n // v ∈ A } := Finset.univ.filter fun v ↦ v.1 ∈ (φ i).vars
    have hsA_card : sA.card = ((φ i).vars ∩ A).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun v ↦ ⟨v.1.1, Finset.mem_inter.mpr
            ⟨(Finset.mem_filter.mp v.2).2, v.1.2⟩⟩
          invFun := fun v ↦ ⟨⟨v.1, (Finset.mem_inter.mp v.2).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp v.2).1⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hfilt_card :
        (Finset.univ.filter fun x : A → Bool ↦ x ∈ { x | ¬(φ i).satOn A x }).card =
          2 ^ (A.card - sA.card) := by
      have heq : (Finset.univ.filter fun x : A → Bool ↦ x ∈ { x | ¬(φ i).satOn A x }).card =
          Fintype.card ((sAᶜ : Finset { v : Fin n // v ∈ A }) → Bool) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun x v ↦ x.1 v.1
            invFun := fun y ↦
              ⟨fun v ↦ if hv : v ∈ sA then !(φ i).sign v.1 else y ⟨v, Finset.mem_compl.mpr hv⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  rw [Set.mem_ofPred_eq, KClause.satOn_iff]
                  rintro ⟨v, hvA, hvc, hx⟩
                  have hvsA : ⟨v, hvA⟩ ∈ sA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩
                  simp only [hvsA, ↓reduceDIte] at hx
                  cases hs : (φ i).sign v <;> simp [hs] at hx⟩⟩
            left_inv := fun ⟨x, hx⟩ ↦ by
              apply Subtype.ext
              funext v
              by_cases hvsA : v ∈ sA
              · simp only [hvsA, ↓reduceDIte]
                have hnot : ¬(φ i).satOn A x := (Finset.mem_filter.mp hx).2
                rw [KClause.satOn_iff] at hnot
                push Not at hnot
                have hne := hnot v.1 v.2 (Finset.mem_filter.mp hvsA).2
                cases hx' : x v <;> cases hs' : (φ i).sign v.1 <;> simp_all
              · simp [hvsA]
            right_inv := fun y ↦ by
              funext ⟨v, hv⟩
              simp [Finset.mem_compl.mp hv] }
      rw [heq, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_compl,
        Fintype.card_coe]
    have hsA_le : sA.card ≤ A.card := by
      rw [hsA_card]; exact Finset.card_le_card Finset.inter_subset_right
    have hgt : (1 - δ) * Δ < (sA.card : ℝ) := by
      rw [hsA_card]; exact (mem_errClauses_iff φ A δ i).mp hi
    rw [hfilt_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hdiv : (2 : ℝ) ^ (A.card - sA.card) / (2 : ℝ) ^ A.card = (2 : ℝ) ^ (-(sA.card : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (A.card - sA.card), ← Real.rpow_natCast (2 : ℝ) A.card,
        ← Real.rpow_sub two_pos, Nat.cast_sub hsA_le]
      congr 1; ring
    rw [hdiv]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hunion : { x : A → Bool | ¬∀ i ∈ errClauses φ A δ, (φ i).satOn A x } =
      ⋃ i ∈ (errClauses φ A δ : Set (Fin m)), { x : A → Bool | ¬(φ i).satOn A x } := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, not_forall, exists_prop]
  rw [hunion]
  have hmeas : ((PMF.uniformOfFintype (A → Bool)).toOuterMeasure
        (⋃ i ∈ (errClauses φ A δ : Set (Fin m)), { x | ¬(φ i).satOn A x })).toReal ≤
      ∑ i ∈ errClauses φ A δ,
        ((PMF.uniformOfFintype (A → Bool)).toOuterMeasure { x | ¬(φ i).satOn A x }).toReal := by
    have h1 := MeasureTheory.measure_biUnion_finset_le
      (μ := (PMF.uniformOfFintype (A → Bool)).toOuterMeasure)
      (errClauses φ A δ) (fun i ↦ { x | ¬(φ i).satOn A x })
    have h2 := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _) h1
    rwa [ENNReal.toReal_sum fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _] at h2
  calc ((PMF.uniformOfFintype (A → Bool)).toOuterMeasure
          (⋃ i ∈ (errClauses φ A δ : Set (Fin m)), { x | ¬(φ i).satOn A x })).toReal
      ≤ ∑ i ∈ errClauses φ A δ,
          ((PMF.uniformOfFintype (A → Bool)).toOuterMeasure { x | ¬(φ i).satOn A x }).toReal :=
        hmeas
    _ ≤ ∑ _i ∈ errClauses φ A δ, (2 : ℝ) ^ (-((1 - δ) * Δ)) := Finset.sum_le_sum hsingle
    _ = (errClauses φ A δ).card * (2 : ℝ) ^ (-((1 - δ) * Δ)) := by simp

/-- Markov bound on the failure of condition (1) of `IsGoodPartition` for a fixed `φ` over a
uniformly random subset `A : Finset (Fin n)`. -/
private theorem random_subset_bad_satA_prob_le {m n Δ : ℕ} (φ : KCNF m n Δ) {δ c_sat : ℝ}
    (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ((PMF.uniformOfFintype (Finset (Fin n))).toOuterMeasure
      { A | ¬(1 - (2 : ℝ) ^ (-c_sat * Δ) ≤
          ((PMF.uniformOfFintype (A → Bool)).toOuterMeasure
            { x | ∀ i ∈ errClauses φ A δ, (φ i).satOn A x }).toReal) }).toReal ≤
      m * (2 : ℝ) ^ (-(2 - δ - binEntropyTwo δ - c_sat) * Δ) := by
  classical
  let μ := PMF.uniformOfFintype (Finset (Fin n))
  let thresh : ℝ := (2 : ℝ) ^ ((1 - δ - c_sat) * Δ)
  have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos two_pos _
  have hsub : { A : Finset (Fin n) | ¬(1 - (2 : ℝ) ^ (-c_sat * Δ) ≤
          ((PMF.uniformOfFintype (A → Bool)).toOuterMeasure
            { x | ∀ i ∈ errClauses φ A δ, (φ i).satOn A x }).toReal) } ⊆
      { A : Finset (Fin n) | thresh ≤ ((errClauses φ A δ).card : ℝ) } := by
    intro A hA
    rw [Set.mem_ofPred_eq] at hA ⊢
    push Not at hA
    have hcompl := PMF.toOuterMeasure_toReal_add_compl (PMF.uniformOfFintype (A → Bool))
      { x | ∀ i ∈ errClauses φ A δ, (φ i).satOn A x }
    have hfail := prob_exists_errClause_unsat_le φ A δ
    have hceq : { x : A → Bool | ¬∀ i ∈ errClauses φ A δ, (φ i).satOn A x } =
        { x | ∀ i ∈ errClauses φ A δ, (φ i).satOn A x }ᶜ := rfl
    rw [hceq] at hfail
    have hgt : (2 : ℝ) ^ (-c_sat * Δ) < (errClauses φ A δ).card * (2 : ℝ) ^ (-((1 - δ) * Δ)) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hgt.le (Real.rpow_pos_of_pos two_pos ((1 - δ) * Δ)).le
    have hlhs : (2 : ℝ) ^ (-c_sat * Δ) * (2 : ℝ) ^ ((1 - δ) * Δ) = thresh := by
      dsimp only [thresh]
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have hrhs : (errClauses φ A δ).card * (2 : ℝ) ^ (-((1 - δ) * Δ)) *
        (2 : ℝ) ^ ((1 - δ) * Δ) = (errClauses φ A δ).card := by
      rw [mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    linarith
  have hmarkov : thresh * (μ.toOuterMeasure
        { A | thresh ≤ ((errClauses φ A δ).card : ℝ) }).toReal ≤
      ∑ A : Finset (Fin n), (μ A).toReal * ((errClauses φ A δ).card : ℝ) := by
    rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun A _ ↦ ?_
    by_cases hA : thresh ≤ ((errClauses φ A δ).card : ℝ)
    · simp only [Set.mem_ofPred_eq, hA, ↓reduceIte]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hA ENNReal.toReal_nonneg
    · simp only [Set.mem_ofPred_eq, hA, ↓reduceIte, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hexp := expected_card_errClauses_le φ hδ0 hδhalf
  have hbound : (μ.toOuterMeasure { A | thresh ≤ ((errClauses φ A δ).card : ℝ) }).toReal ≤
      m * (2 : ℝ) ^ (-(2 - δ - binEntropyTwo δ - c_sat) * Δ) := by
    rw [← le_div_iff₀' hthresh_pos] at hmarkov
    refine hmarkov.trans ?_
    rw [div_le_iff₀ hthresh_pos]
    calc ∑ A : Finset (Fin n), (μ A).toReal * ((errClauses φ A δ).card : ℝ)
        ≤ m * (2 : ℝ) ^ (-(1 - binEntropyTwo δ) * Δ) := hexp
      _ = m * (2 : ℝ) ^ (-(2 - δ - binEntropyTwo δ - c_sat) * Δ) * thresh := by
          dsimp only [thresh]
          rw [mul_assoc, ← Real.rpow_add two_pos]
          congr 2; ring
  exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono hsub)).trans hbound

/-- Finite failure bound for **`lem:partition` (Section 3.1 & Appendix A)**:
under `randomCNFWithPartition m n Δ hΔn`, for any `0 < δ ≤ 1 / 10`, `0 < α`, `1 ≤ Δ ≤ n`,
`8 ≤ δ * Δ`, `40 * log₂ n ≤ Δ`, `m ≤ α * n * 2 ^ Δ`, and
`r ≤ expanderRadiusConst (δ / 4) * n / Δ`, the probability that `(A, Aᶜ)` fails to be
`(δ, 1 / 4, r)`-good for `φ` is at most
`2 * α * 2 ^ (-(1 / 8) * Δ) + ∑_{s=1}^r (e * α * (1 / 4) ^ Δ) ^ s`. -/
theorem random_partition_isGood_prob_le {m n r Δ : ℕ} {δ α : ℝ}
    (hδ0 : 0 < δ) (hδ10 : δ ≤ 1 / 10) (hα : 0 < α)
    (hΔ1 : 1 ≤ Δ) (hΔn : Δ ≤ n) (hδΔ : 8 ≤ δ * Δ)
    (hΔ_log : 40 * Real.logb 2 n ≤ Δ)
    (hm : (m : ℝ) ≤ α * n * (2 : ℝ) ^ Δ)
    (hr : (r : ℝ) ≤ expanderRadiusConst (δ / 4) * n / Δ) :
    ((randomCNFWithPartition m n Δ hΔn).toOuterMeasure
        { p | ¬IsGoodPartition p.1 p.2 δ (1 / 4) r }).toReal ≤
      2 * α * (2 : ℝ) ^ (-(1 / 8 : ℝ) * Δ) +
        ∑ s ∈ Finset.Icc 1 r, (Real.exp 1 * α * (1 / 4 : ℝ) ^ Δ) ^ s := by
  classical
  let μφ := randomCNF m n Δ hΔn
  let μA := PMF.uniformOfFintype (Finset (Fin n))
  let μ := randomCNFWithPartition m n Δ hΔn
  have hη0 : 0 < δ / 4 := by linarith
  have hη1 : δ / 4 < 1 := by linarith
  have hηΔ : 2 ≤ (δ / 4) * Δ := by linarith
  let badExp : Set (KCNF m n Δ × Finset (Fin n)) :=
    { p | ¬p.1.graph.IsExpander r Δ (1 - δ / 4) }
  let badA : Set (KCNF m n Δ × Finset (Fin n)) :=
    { p | ¬(1 - (2 : ℝ) ^ (-(1 / 4 : ℝ) * Δ) ≤
        ((PMF.uniformOfFintype (p.2 → Bool)).toOuterMeasure
          { x | ∀ i ∈ errClauses p.1 p.2 δ, (p.1 i).satOn p.2 x }).toReal) }
  let badB : Set (KCNF m n Δ × Finset (Fin n)) :=
    { p | ¬(1 - (2 : ℝ) ^ (-(1 / 4 : ℝ) * Δ) ≤
        ((PMF.uniformOfFintype ((p.2ᶜ : Finset (Fin n)) → Bool)).toOuterMeasure
          { y | ∀ i ∈ errClauses p.1 p.2ᶜ δ, (p.1 i).satOn p.2ᶜ y }).toReal) }
  have hcover : { p : KCNF m n Δ × Finset (Fin n) | ¬IsGoodPartition p.1 p.2 δ (1 / 4) r } ⊆
      badExp ∪ (badA ∪ badB) := by
    intro ⟨φ, A⟩ hnot
    by_cases hE : φ.graph.IsExpander r Δ (1 - δ / 4)
    · by_cases hA : 1 - (2 : ℝ) ^ (-(1 / 4 : ℝ) * Δ) ≤
          ((PMF.uniformOfFintype (A → Bool)).toOuterMeasure
            { x | ∀ i ∈ errClauses φ A δ, (φ i).satOn A x }).toReal
      · by_cases hB : 1 - (2 : ℝ) ^ (-(1 / 4 : ℝ) * Δ) ≤
            ((PMF.uniformOfFintype ((Aᶜ : Finset (Fin n)) → Bool)).toOuterMeasure
              { y | ∀ i ∈ errClauses φ Aᶜ δ, (φ i).satOn Aᶜ y }).toReal
        · exfalso
          apply hnot
          have hexpA := partition_expander_of_isExpander (δ := δ) hE A
          have hexpB := partition_expander_of_isExpander (δ := δ) hE Aᶜ
          have hcoef : δ - 2 * (δ / 4) = δ / 2 := by ring
          rw [hcoef] at hexpA hexpB
          have hsym : errClauses φ Aᶜ δ ∪ errClauses φ Aᶜᶜ δ =
              errClauses φ A δ ∪ errClauses φ Aᶜ δ := by
            rw [compl_compl, Finset.union_comm]
          rw [hsym] at hexpB
          exact ⟨hA, hB, hexpA, hexpB⟩
        · exact Or.inr (Or.inr hB)
      · exact Or.inr (Or.inl hA)
    · exact Or.inl hE
  have hprod_sum : ∀ E : Set (KCNF m n Δ × Finset (Fin n)),
      (μ.toOuterMeasure E).toReal =
        ∑ φ : KCNF m n Δ, (μφ φ).toReal *
          (μA.toOuterMeasure { A | (φ, A) ∈ E }).toReal := by
    intro E
    rw [PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hpa : (μ (φ, A)).toReal = (μφ φ).toReal * (μA A).toReal := by
      simp [μ, μφ, μA, randomCNFWithPartition_apply, ENNReal.toReal_mul]
    by_cases h : (φ, A) ∈ E <;> simp [h, hpa]
  have hbadExp : (μ.toOuterMeasure badExp).toReal ≤
      ∑ s ∈ Finset.Icc 1 r, (Real.exp 1 * α * (1 / 4 : ℝ) ^ Δ) ^ s := by
    rw [hprod_sum]
    have h1 : (∑ φ : KCNF m n Δ, (μφ φ).toReal *
          (μA.toOuterMeasure { A | (φ, A) ∈ badExp }).toReal) =
        (μφ.toOuterMeasure { φ | ¬φ.graph.IsExpander r Δ (1 - δ / 4) }).toReal := by
      rw [PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      by_cases h : ¬φ.graph.IsExpander r Δ (1 - δ / 4)
      · have huniv : { A : Finset (Fin n) | (φ, A) ∈ badExp } = Set.univ := by
          ext A; simp [badExp, h]
        have hu1 : (μA.toOuterMeasure Set.univ).toReal = 1 := by
          simpa using PMF.toOuterMeasure_toReal_add_compl μA Set.univ
        rw [huniv, hu1, mul_one]
        simp [h]
      · have hemp : { A : Finset (Fin n) | (φ, A) ∈ badExp } = ∅ := by
          ext A; simp [badExp, h]
        simp [h, hemp]
    rw [h1]
    exact randomCNF_not_expander_prob_le hη0 hη1 hα hΔ1 hΔn hηΔ hm hr
  have hsat_bound : (m : ℝ) * (2 : ℝ) ^ (-(2 - δ - binEntropyTwo δ - (1 / 4 : ℝ)) * Δ) ≤
      α * (2 : ℝ) ^ (-(1 / 8 : ℝ) * Δ) := by
    have hH_le : binEntropyTwo δ ≤ 1 / 2 := by
      have h1 : binEntropyTwo δ ≤ binEntropyTwo (1 / 10 : ℝ) := by
        rcases hδ10.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (binEntropyTwo_strictMonoOn ⟨hδ0.le, by linarith⟩
            ⟨by norm_num, by norm_num⟩ hlt).le
      linarith [binEntropyTwo_one_tenth_lt_half]
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ ((1 / 40 : ℝ) * Δ) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog : Real.logb 2 n ≤ (1 / 40 : ℝ) * Δ := by linarith
      calc (n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) :=
            (Real.rpow_logb two_pos one_lt_two.ne' hn_pos).symm
        _ ≤ (2 : ℝ) ^ ((1 / 40 : ℝ) * Δ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hlog
    calc (m : ℝ) * (2 : ℝ) ^ (-(2 - δ - binEntropyTwo δ - (1 / 4 : ℝ)) * Δ)
        ≤ (α * n * (2 : ℝ) ^ Δ) *
            (2 : ℝ) ^ (-(2 - δ - binEntropyTwo δ - (1 / 4 : ℝ)) * Δ) :=
          mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg zero_le_two _)
      _ ≤ (α * (2 : ℝ) ^ ((1 / 40 : ℝ) * Δ) * (2 : ℝ) ^ Δ) *
            (2 : ℝ) ^ (-(2 - δ - binEntropyTwo δ - (1 / 4 : ℝ)) * Δ) := by
          gcongr
      _ = α * (2 : ℝ) ^ ((1 / 40 : ℝ) * Δ + Δ - (2 - δ - binEntropyTwo δ - (1 / 4 : ℝ)) * Δ) := by
          rw [← Real.rpow_natCast (2 : ℝ) Δ, mul_assoc α, mul_assoc α,
            ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 2; ring
      _ ≤ α * (2 : ℝ) ^ (-(1 / 8 : ℝ) * Δ) := by
          apply mul_le_mul_of_nonneg_left _ hα.le
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
          nlinarith
  have hbadA : (μ.toOuterMeasure badA).toReal ≤ α * (2 : ℝ) ^ (-(1 / 8 : ℝ) * Δ) := by
    rw [hprod_sum]
    calc ∑ φ : KCNF m n Δ, (μφ φ).toReal * (μA.toOuterMeasure { A | (φ, A) ∈ badA }).toReal
        ≤ ∑ φ : KCNF m n Δ, (μφ φ).toReal * (α * (2 : ℝ) ^ (-(1 / 8 : ℝ) * Δ)) :=
          Finset.sum_le_sum fun φ _ ↦ mul_le_mul_of_nonneg_left
            ((random_subset_bad_satA_prob_le φ hδ0 (by linarith)).trans hsat_bound)
            ENNReal.toReal_nonneg
      _ = (∑ φ : KCNF m n Δ, (μφ φ).toReal) * (α * (2 : ℝ) ^ (-(1 / 8 : ℝ) * Δ)) := by
          rw [Finset.sum_mul]
      _ = α * (2 : ℝ) ^ (-(1 / 8 : ℝ) * Δ) := by rw [PMF.sum_toReal, one_mul]
  have hbadB : (μ.toOuterMeasure badB).toReal ≤ α * (2 : ℝ) ^ (-(1 / 8 : ℝ) * Δ) := by
    rw [hprod_sum]
    have hsym : ∀ φ : KCNF m n Δ,
        (μA.toOuterMeasure { A | (φ, A) ∈ badB }).toReal =
          (μA.toOuterMeasure { A | (φ, A) ∈ badA }).toReal := by
      intro φ
      rw [PMF.toOuterMeasure_uniformOfFintype_toReal, PMF.toOuterMeasure_uniformOfFintype_toReal]
      congr 1
      have hcard : (Finset.univ.filter fun A : Finset (Fin n) ↦ A ∈ { A | (φ, A) ∈ badB }).card =
          (Finset.univ.filter fun A : Finset (Fin n) ↦ A ∈ { A | (φ, A) ∈ badA }).card := by
        refine Finset.card_bij (fun A _ ↦ Aᶜ) (fun A hA ↦ ?_) (fun A₁ _ A₂ _ h ↦ compl_injective h)
          (fun B hB ↦ ⟨Bᶜ, ?_, compl_compl B⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hmem : (φ, B) ∈ badA := (Finset.mem_filter.mp hB).2
            change ¬1 - (2 : ℝ) ^ (-(1 / 4 : ℝ) * Δ) ≤ _
            have hcc : Bᶜᶜ = B := compl_compl B
            exact hcc.symm ▸ hmem⟩
      exact_mod_cast hcard
    simp_rw [hsym]
    calc ∑ φ : KCNF m n Δ, (μφ φ).toReal * (μA.toOuterMeasure { A | (φ, A) ∈ badA }).toReal
        ≤ ∑ φ : KCNF m n Δ, (μφ φ).toReal * (α * (2 : ℝ) ^ (-(1 / 8 : ℝ) * Δ)) :=
          Finset.sum_le_sum fun φ _ ↦ mul_le_mul_of_nonneg_left
            ((random_subset_bad_satA_prob_le φ hδ0 (by linarith)).trans hsat_bound)
            ENNReal.toReal_nonneg
      _ = (∑ φ : KCNF m n Δ, (μφ φ).toReal) * (α * (2 : ℝ) ^ (-(1 / 8 : ℝ) * Δ)) := by
          rw [Finset.sum_mul]
      _ = α * (2 : ℝ) ^ (-(1 / 8 : ℝ) * Δ) := by rw [PMF.sum_toReal, one_mul]
  have hmeas_cov :
      (μ.toOuterMeasure { p | ¬IsGoodPartition p.1 p.2 δ (1 / 4) r }).toReal ≤
        (μ.toOuterMeasure badExp).toReal +
          ((μ.toOuterMeasure badA).toReal + (μ.toOuterMeasure badB).toReal) := by
    have h1 := (μ.toOuterMeasure.mono hcover).trans
      ((MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _).trans
        (add_le_add le_rfl (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _)))
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _,
        ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩⟩) h1
    rwa [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _)
      (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩),
      ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)] at h2
  linarith

/-- **Good random partition lemma (`lem:partition`, Section 3.1 & Appendix A)**:
For any `0 < δ ≤ 1 / 10`, `0 < α`, `c ≥ 40`, asymptotic width `c * log₂ n ≤ Δ n ≤ n`, and clause
count `m n ≤ α * n * 2 ^ (Δ n)`, a uniformly random variable partition `(A, Aᶜ)` is
`(δ, 1 / 4, ⌊expanderRadiusConst (δ / 4) * n / Δ n⌋₊)`-good for `φ ~ 𝔉(m n, n, Δ n)` with
probability tending to `1` as `n → ∞`. -/
theorem random_partition_isGood_whp {δ α c : ℝ} (hδ0 : 0 < δ) (hδ10 : δ ≤ 1 / 10)
    (hα : 0 < α) (hc : 40 ≤ c) (Δ m : ℕ → ℕ)
    (hΔ_lo : ∀ᶠ n : ℕ in atTop, c * Real.logb 2 (n : ℝ) ≤ Δ n)
    (hΔ_hi : ∀ n, Δ n ≤ n)
    (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ α * n * (2 : ℝ) ^ (Δ n)) :
    Tendsto
      (fun n : ℕ ↦
        ((randomCNFWithPartition (m n) n (Δ n) (hΔ_hi n)).toOuterMeasure
            { p | IsGoodPartition p.1 p.2 δ (1 / 4)
              (Nat.floor (expanderRadiusConst (δ / 4) * n / Δ n)) }).toReal)
      atTop (𝓝 1) := by
  have hc_pos : 0 < c := by linarith
  have hΔ_atTop : Tendsto (fun n : ℕ ↦ (Δ n : ℝ)) atTop atTop := by
    have hlog : Tendsto (fun n : ℕ ↦ c * Real.logb 2 (n : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.log x / Real.log 2) atTop atTop :=
        Tendsto.atTop_div_const (Real.log_pos one_lt_two) Real.tendsto_log_atTop
      exact Tendsto.const_mul_atTop hc_pos (h1.comp tendsto_natCast_atTop_atTop)
    exact tendsto_atTop_mono' atTop hΔ_lo hlog
  have hΔ_nat : Tendsto Δ atTop atTop := by
    rw [tendsto_atTop_atTop] at hΔ_atTop ⊢
    intro b
    obtain ⟨N, hN⟩ := hΔ_atTop b
    exact ⟨N, fun n hn ↦ by exact_mod_cast hN n hn⟩
  have hterm1 : Tendsto (fun n : ℕ ↦ 2 * α * (2 : ℝ) ^ (-(1 / 8 : ℝ) * (Δ n : ℝ))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ (-(1 / 8 : ℝ))) ^ k) atTop (𝓝 0) := by
      refine tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg zero_le_two _) ?_
      rw [Real.rpow_neg zero_le_two]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by norm_num))
    have heq : (fun n : ℕ ↦ 2 * α * (2 : ℝ) ^ (-(1 / 8 : ℝ) * (Δ n : ℝ))) =
        fun n : ℕ ↦ 2 * α * ((2 : ℝ) ^ (-(1 / 8 : ℝ))) ^ (Δ n) := by
      funext n
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    rw [heq]
    simpa using (hbase.comp hΔ_nat).const_mul (2 * α)
  have hterm2 : Tendsto (fun n : ℕ ↦ 2 * Real.exp 1 * α * (1 / 4 : ℝ) ^ (Δ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (h1.comp hΔ_nat).const_mul (2 * Real.exp 1 * α)
  have hlower : Tendsto
      (fun n : ℕ ↦ 1 - (2 * α * (2 : ℝ) ^ (-(1 / 8 : ℝ) * Δ n) +
        2 * Real.exp 1 * α * (1 / 4 : ℝ) ^ (Δ n)))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hterm1.add hterm2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · have hev1 : ∀ᶠ n : ℕ in atTop, max 1 (8 / δ) ≤ (Δ n : ℝ) :=
      hΔ_atTop.eventually_ge_atTop (max 1 (8 / δ))
    have hev2 : ∀ᶠ n : ℕ in atTop, 2 * Real.exp 1 * α * (1 / 4 : ℝ) ^ (Δ n) ≤ 1 :=
      hterm2.eventually (Iic_mem_nhds zero_lt_one)
    filter_upwards [hev1, hev2, eventually_ge_atTop 2, hΔ_lo, hm] with
      n hΔbig hqsmall hn2 hΔn_lo hmn
    have hΔ1 : 1 ≤ Δ n := by
      have : (1 : ℝ) ≤ Δ n := (le_max_left _ _).trans hΔbig
      exact_mod_cast this
    have hδΔ : 8 ≤ δ * Δ n := by
      have : 8 / δ ≤ Δ n := (le_max_right _ _).trans hΔbig
      rwa [div_le_iff₀ hδ0, mul_comm] at this
    have hΔ_log : 40 * Real.logb 2 n ≤ Δ n := by
      have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
      exact (mul_le_mul_of_nonneg_right hc hlog_nonneg).trans hΔn_lo
    have hr : (Nat.floor (expanderRadiusConst (δ / 4) * n / Δ n) : ℝ) ≤
        expanderRadiusConst (δ / 4) * n / Δ n :=
      Nat.floor_le (div_nonneg (mul_nonneg expanderRadiusConst_pos.le (Nat.cast_nonneg n))
        (Nat.cast_nonneg _))
    have hfail := random_partition_isGood_prob_le hδ0 hδ10 hα hΔ1 (hΔ_hi n) hδΔ hΔ_log hmn hr
    have hq_le : Real.exp 1 * α * (1 / 4 : ℝ) ^ (Δ n) ≤ 1 / 2 := by linarith
    have hsum_le : ∑ s ∈ Finset.Icc 1 (Nat.floor (expanderRadiusConst (δ / 4) * n / Δ n)),
        (Real.exp 1 * α * (1 / 4 : ℝ) ^ (Δ n)) ^ s ≤
        2 * Real.exp 1 * α * (1 / 4 : ℝ) ^ (Δ n) := by
      calc _ ≤ 2 * (Real.exp 1 * α * (1 / 4 : ℝ) ^ (Δ n)) :=
            sum_Icc_pow_le_two_mul (by positivity) hq_le
        _ = 2 * Real.exp 1 * α * (1 / 4 : ℝ) ^ (Δ n) := by ring
    have hcompl := PMF.toOuterMeasure_toReal_add_compl
      (randomCNFWithPartition (m n) n (Δ n) (hΔ_hi n))
      { p | IsGoodPartition p.1 p.2 δ (1 / 4)
        (Nat.floor (expanderRadiusConst (δ / 4) * n / Δ n)) }
    have hceq : { p : KCNF (m n) n (Δ n) × Finset (Fin n) |
          ¬IsGoodPartition p.1 p.2 δ (1 / 4)
            (Nat.floor (expanderRadiusConst (δ / 4) * n / Δ n)) } =
        { p | IsGoodPartition p.1 p.2 δ (1 / 4)
          (Nat.floor (expanderRadiusConst (δ / 4) * n / Δ n)) }ᶜ := rfl
    rw [hceq] at hfail
    linarith
  · refine Eventually.of_forall fun n ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact PMF.toOuterMeasure_le_one _ _)

end GoodPartition

end Papers.arxiv_2507_12124
