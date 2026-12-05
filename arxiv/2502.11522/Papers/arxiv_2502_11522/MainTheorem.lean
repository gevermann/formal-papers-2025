module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ma, Junqing Cai, "Fan's condition for
   completely independent spanning trees", arXiv:2502.11522v1, https://arxiv.org/abs/2502.11522v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11522.ArakiEquivalence
public import Papers.arxiv_2502_11522.FanHamiltonian
public import Papers.arxiv_2502_11522.CaseOne
public import Papers.arxiv_2502_11522.CaseTwoDomination
public import Mathlib.Basic.Real.Basic

/-!
# Fan's Condition for Two Completely Independent Spanning Trees and Corollaries

This module assembles the main theorems of Ma and Cai's paper under standard Lean axioms: Fan's
distance-two degree-sum theorem for two completely independent spanning trees (Theorem 1.7), its
Hamiltonian corollary (Corollary 1.1), Araki's minimum-degree theorem (Theorem 1.2), Fan–Hong–Liu's
nonadjacent degree-sum theorem (Theorem 1.4), and the spanning-tree form of Lemma 2.3.

## Main declarations

* `Papers.arxiv_2502_11522.hasCISTs_two_of_vertexConnectivity_eq_two`:
  spanning-tree form of Lemma 2.3 ($\kappa(G) = 2$).
* `Papers.arxiv_2502_11522.hasCISTPartition_two_of_muTwo_ge`,
  `Papers.arxiv_2502_11522.hasCISTs_two_of_muTwo_ge`,
  `Papers.arxiv_2502_11522.hasCISTs_two_of_forall_edist_eq_two`:
  Theorem 1.7: every finite connected graph $G$ of order $n \ge 7$ with
  $\mu_2(G) \ge n$ admits a $2$-CIST-partition and two completely independent spanning trees.
* `Papers.arxiv_2502_11522.isHamiltonian_of_muTwo_ge`:
  Corollary 1.1: every finite connected graph $G$ of order $n \ge 3$ with $\mu_2(G) \ge n$ has a
  Hamiltonian cycle.
* `Papers.arxiv_2502_11522.hasCISTs_two_of_minDegree_ge_half`,
  `Papers.arxiv_2502_11522.hasCISTs_two_of_minDegree_ge_half_nat`:
  Theorem 1.2 (Araki): every finite graph of order $n \ge 7$ with $\delta(G) \ge n / 2$ has two
  completely independent spanning trees.
* `Papers.arxiv_2502_11522.hasCISTs_two_of_sigmaTwo_ge`,
  `Papers.arxiv_2502_11522.hasCISTs_two_of_forall_nonadj_degree_sum`:
  Theorem 1.4 (Fan–Hong–Liu): every finite graph of order $n \ge 8$ with $\sigma_2(G) \ge n$ has
  two completely independent spanning trees.

## Source correspondence

* Lemma 2.3, Theorem 1.7, Corollary 1.1, Theorem 1.2, and
  Theorem 1.4 (`CIST.tex`, lines 106–118, 134–142, 173–213, and Section 3) of Jie Ma and Junqing
  Cai, *Fan's condition for completely independent spanning trees*, `arXiv:2502.11522v1`.

## Formalization Notes

None.
-/

public section

open Finset Function Set SimpleGraph

namespace Papers.arxiv_2502_11522

/-! ### Spanning-tree form of Lemma 2.3 -/

/-- Spanning-tree form of Lemma 2.3: every finite connected graph of order at least `7` with
`muTwo G ≥ |V|` and `G.vertexConnectivity = 2` has two completely independent spanning trees. -/
theorem hasCISTs_two_of_vertexConnectivity_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 7 ≤ Fintype.card V)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) (hkap : G.vertexConnectivity = 2) :
    HasCISTs G 2 :=
  hasCISTs_of_hasCISTPartition hconn (by decide)
    (hasCISTPartition_two_of_vertexConnectivity_eq_two
      hconn hn hmu hkap)

/-! ### Main Theorem 1.7: Fan's distance-two condition for two CISTs -/

/-- Partition form of Theorem 1.7: every finite connected graph `G` of order at
least `7` satisfying `(Fintype.card V : ℕ∞) ≤ muTwo G` admits a `2`-CIST-partition. -/
theorem hasCISTPartition_two_of_muTwo_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 7 ≤ Fintype.card V)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) :
    HasCISTPartition G 2 := by
  classical
  by_cases htop : G = ⊤
  · subst htop
    exact hasCISTPartition_top_two (by omega)
  · rcases vertexConnectivity_eq_two_or_isVertexConnected_three hconn (by omega) hmu with
        hkap | h3conn
    · exact hasCISTPartition_two_of_vertexConnectivity_eq_two hconn hn hmu hkap
    · obtain ⟨x, y, hxy⟩ := exists_isExtremalDistTwoPair hconn htop
      have hM2 : 2 ≤ (partM G x y).card := two_le_card_partM hmu hxy.edist_eq_two
      rcases eq_or_lt_of_le hM2 with hM_eq | hM_gt
      · exact hasCISTPartition_two_of_card_partM_eq_two hn hmu h3conn hxy hM_eq.symm
      · exact hasCISTPartition_two_of_three_le_card_partM hn hmu h3conn hxy hM_gt

/-- **Theorem 1.7**: every finite connected graph `G` of order at least `7` with
`muTwo G ≥ |V|` has two completely independent spanning trees. -/
theorem hasCISTs_two_of_muTwo_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 7 ≤ Fintype.card V)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) :
    HasCISTs G 2 :=
  hasCISTs_of_hasCISTPartition hconn (by decide)
    (hasCISTPartition_two_of_muTwo_ge hconn hn hmu)

/-- Explicit pairwise distance-two degree-sum version of Theorem 1.7. -/
theorem hasCISTs_two_of_forall_edist_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 7 ≤ Fintype.card V)
    (hfan : ∀ ⦃u v : V⦄, G.edist u v = 2 → Fintype.card V ≤ G.degree u + G.degree v) :
    HasCISTs G 2 :=
  hasCISTs_two_of_muTwo_ge hconn hn (le_muTwo_iff.mpr hfan)

/-! ### Corollary 1.1: Hamiltonicity under Fan's degree-sum condition -/

/-- **Corollary 1.1**: every finite connected graph `G` of order at least `3` with `muTwo G ≥ |V|`
is Hamiltonian. -/
theorem isHamiltonian_of_muTwo_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) :
    G.IsHamiltonian := by
  have h2conn : G.IsVertexConnected 2 := isVertexConnected_two_of_muTwo_ge hconn hn hmu
  refine isHamiltonian_of_fan G hn h2conn fun u v hd => ?_
  have hsum : Fintype.card V ≤ G.degree u + G.degree v := le_muTwo_iff.mp hmu hd
  have htwo : Fintype.card V ≤ 2 * max (G.degree u) (G.degree v) := by omega
  have hreal : (Fintype.card V : ℝ) ≤ ((2 * max (G.degree u) (G.degree v) : ℕ) : ℝ) :=
    Nat.cast_le.mpr htwo
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  simpa [Nat.cast_mul, Nat.cast_ofNat] using hreal

/-! ### Theorems 1.2 and 1.4: Araki's Dirac Theorem and Fan–Hong–Liu's Ore Theorem -/

private lemma connected_of_two_mul_minDegree_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hdirac : Fintype.card V ≤ 2 * G.minDegree) :
    G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun u v => ?_⟩
  by_contra hnr
  let C₁ := G.connectedComponentMk u
  let C₂ := G.connectedComponentMk v
  have hne : C₁ ≠ C₂ := fun h => hnr (ConnectedComponent.exact h)
  have hdisj : Disjoint C₁.supp C₂.supp := G.pairwise_disjoint_supp_connectedComponent hne
  have hsum_le : C₁.supp.ncard + C₂.supp.ncard ≤ Fintype.card V := by
    calc C₁.supp.ncard + C₂.supp.ncard
        = (C₁.supp ∪ C₂.supp).ncard :=
          (Set.ncard_union_eq hdisj C₁.supp.toFinite C₂.supp.toFinite).symm
      _ ≤ Nat.card V := Set.ncard_le_card (C₁.supp ∪ C₂.supp)
      _ = Fintype.card V := Nat.card_eq_fintype_card
  have deg_bound : ∀ {C : G.ConnectedComponent} {w : V}, w ∈ C.supp →
      G.degree w + 1 ≤ C.supp.ncard := by
    intro C w hw
    have hsub : G.neighborSet w ⊆ C.supp \ {w} := fun z hz => by
      rw [mem_neighborSet] at hz
      exact ⟨C.mem_supp_of_adj_mem_supp hw hz, hz.ne.symm⟩
    have hcard : G.degree w ≤ (C.supp \ {w}).ncard := by
      calc G.degree w = (G.neighborSet w).ncard := (G.ncard_neighborSet w).symm
        _ ≤ (C.supp \ {w}).ncard := Set.ncard_le_ncard hsub C.supp.toFinite.sdiff
    rw [Set.ncard_sdiff_singleton_of_mem hw] at hcard
    have hpos : 1 ≤ C.supp.ncard := (Set.ncard_pos C.supp.toFinite).mpr ⟨w, hw⟩
    omega
  have h1 : G.degree u + 1 ≤ C₁.supp.ncard := deg_bound (rfl : u ∈ C₁.supp)
  have h2 : G.degree v + 1 ≤ C₂.supp.ncard := deg_bound (rfl : v ∈ C₂.supp)
  have hm1 := G.minDegree_le_degree u
  have hm2 := G.minDegree_le_degree v
  omega

/-- Natural-number form of **Theorem 1.2** (Araki): if `7 ≤ |V|` and `|V| ≤ 2 * G.minDegree`,
then `G` has two completely independent spanning trees. -/
theorem hasCISTs_two_of_minDegree_ge_half_nat {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V)
    (hdirac : Fintype.card V ≤ 2 * G.minDegree) :
    HasCISTs G 2 := by
  have hconn : G.Connected := connected_of_two_mul_minDegree_ge (by omega) hdirac
  refine hasCISTs_two_of_forall_edist_eq_two hconn hn fun u v _ => ?_
  have hu := G.minDegree_le_degree u
  have hv := G.minDegree_le_degree v
  omega

/-- **Theorem 1.2** (Araki): if `7 ≤ |V|` and `(Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ)`,
then `G` has two completely independent spanning trees. -/
theorem hasCISTs_two_of_minDegree_ge_half {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V)
    (hdirac : (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ)) :
    HasCISTs G 2 := by
  refine hasCISTs_two_of_minDegree_ge_half_nat hn ?_
  have hreal : (Fintype.card V : ℝ) ≤ ((2 * G.minDegree : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm] at hdirac
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hdirac
  exact Nat.cast_le.mp hreal

private lemma connected_of_sigmaTwo_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hsigma : (Fintype.card V : ℕ∞) ≤ sigmaTwo G) :
    G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun u v => ?_⟩
  by_contra hnr
  let C₁ := G.connectedComponentMk u
  let C₂ := G.connectedComponentMk v
  have hne_c : C₁ ≠ C₂ := fun h => hnr (ConnectedComponent.exact h)
  have huv : u ≠ v := fun h => hnr (h ▸ Reachable.rfl)
  have hnadj : ¬ G.Adj u v := fun h => hnr h.reachable
  have hsum := le_sigmaTwo_iff.mp hsigma huv hnadj
  have hdisj : Disjoint C₁.supp C₂.supp := G.pairwise_disjoint_supp_connectedComponent hne_c
  have hsum_le : C₁.supp.ncard + C₂.supp.ncard ≤ Fintype.card V := by
    calc C₁.supp.ncard + C₂.supp.ncard
        = (C₁.supp ∪ C₂.supp).ncard :=
          (Set.ncard_union_eq hdisj C₁.supp.toFinite C₂.supp.toFinite).symm
      _ ≤ Nat.card V := Set.ncard_le_card (C₁.supp ∪ C₂.supp)
      _ = Fintype.card V := Nat.card_eq_fintype_card
  have deg_bound : ∀ {C : G.ConnectedComponent} {w : V}, w ∈ C.supp →
      G.degree w + 1 ≤ C.supp.ncard := by
    intro C w hw
    have hsub : G.neighborSet w ⊆ C.supp \ {w} := fun z hz => by
      rw [mem_neighborSet] at hz
      exact ⟨C.mem_supp_of_adj_mem_supp hw hz, hz.ne.symm⟩
    have hcard : G.degree w ≤ (C.supp \ {w}).ncard := by
      calc G.degree w = (G.neighborSet w).ncard := (G.ncard_neighborSet w).symm
        _ ≤ (C.supp \ {w}).ncard := Set.ncard_le_ncard hsub C.supp.toFinite.sdiff
    rw [Set.ncard_sdiff_singleton_of_mem hw] at hcard
    have hpos : 1 ≤ C.supp.ncard := (Set.ncard_pos C.supp.toFinite).mpr ⟨w, hw⟩
    omega
  have h1 : G.degree u + 1 ≤ C₁.supp.ncard := deg_bound (rfl : u ∈ C₁.supp)
  have h2 : G.degree v + 1 ≤ C₂.supp.ncard := deg_bound (rfl : v ∈ C₂.supp)
  omega

/-- **Theorem 1.4** (Fan–Hong–Liu): every finite graph of order at least `8` satisfying
`sigmaTwo G ≥ |V|` has two completely independent spanning trees. -/
theorem hasCISTs_two_of_sigmaTwo_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 8 ≤ Fintype.card V)
    (hsigma : (Fintype.card V : ℕ∞) ≤ sigmaTwo G) :
    HasCISTs G 2 :=
  hasCISTs_two_of_muTwo_ge (connected_of_sigmaTwo_ge (by omega) hsigma) (by omega)
    (hsigma.trans (sigmaTwo_le_muTwo G))

/-- Explicit pairwise nonadjacent degree-sum version of Theorem 1.4 (Fan–Hong–Liu). -/
theorem hasCISTs_two_of_forall_nonadj_degree_sum {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 8 ≤ Fintype.card V)
    (hore : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    HasCISTs G 2 :=
  hasCISTs_two_of_sigmaTwo_ge hn (le_sigmaTwo_iff.mpr hore)

end Papers.arxiv_2502_11522
