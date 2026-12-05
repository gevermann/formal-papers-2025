module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehyun Lee, Melissa Keranen, "Uniformly
   resolvable decompositions of $K_v$ into $1$-factors and odd $n$-star factors",
   arXiv:2504.15148, https://arxiv.org/abs/2504.15148v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AlspachCycleDecomposition
public import Papers.arxiv_2504_15148.Defs

import Mathlib.Tactic.Ring

/-!
# Preliminary Cycle Decompositions of $K_n$, $K_n \setminus I$, and Weighted Complete Graphs

This module formalizes the preliminary cycle-decomposition criteria for complete graphs and
complete graphs minus a $1$-factor, together with their specializations to Hamiltonian $m$-cycle
decompositions of $K_m$ (odd $m \ge 3$) and $K_m \setminus I$ (even $m \ge 4$) and the resulting
weighted-cycle decompositions of $K_{m(n + 1)}$ and $K_v$, under standard Lean axioms using
`PaperLib.Combinatorics.SimpleGraph.AlspachCycleDecomposition`.

## Main declarations

- `Papers.arxiv_2504_15148.odd_cycle_decomposition_completeGraph_iff`,
  `Papers.arxiv_2504_15148.odd_cycle_decomposition_completeGraph_iff_of_card_eq`:
  necessary and sufficient edge-divisibility condition for decomposing $K_n$ into $m$-cycles for
  odd integers $3 \le m \le n$.
- `Papers.arxiv_2504_15148.even_cycle_decomposition_completeGraph_sdiff_iff`,
  `Papers.arxiv_2504_15148.even_cycle_decomposition_completeGraph_sdiff_iff_of_card_eq`:
  necessary and sufficient edge-divisibility condition for decomposing $K_n \setminus I$ into
  $m$-cycles for even integers $4 \le m \le n$ and a $1$-factor $I$ of $K_n$.
- `Papers.arxiv_2504_15148.dvd_card_edgeFinset_completeGraph_fin_odd`,
  `Papers.arxiv_2504_15148.card_edgeFinset_completeGraph_fin_div_odd`,
  `Papers.arxiv_2504_15148.hasHDecomposition_completeGraph_fin_odd`,
  `Papers.arxiv_2504_15148.hasExactHDecomposition_completeGraph_fin_odd`:
  divisibility $m \mid |E(K_m)|$, exact quotient $|E(K_m)| / m = (m - 1) / 2$, and exact
  $((m - 1) / 2)$-piece $m$-cycle decomposition of $K_m$ for odd $m \ge 3$.
- `Papers.arxiv_2504_15148.dvd_card_edgeFinset_completeGraph_sdiff_fin_even`,
  `Papers.arxiv_2504_15148.card_edgeFinset_completeGraph_sdiff_fin_div_even`,
  `Papers.arxiv_2504_15148.hasHDecomposition_completeGraph_sdiff_fin_even`,
  `Papers.arxiv_2504_15148.hasExactHDecomposition_completeGraph_sdiff_fin_even`:
  divisibility $m \mid |E(K_m \setminus I)|$, exact quotient $|E(K_m \setminus I)| / m =
  (m - 2) / 2$, and exact $((m - 2) / 2)$-piece $m$-cycle decomposition of $K_m \setminus I$ for
  even $m \ge 4$.
- `Papers.arxiv_2504_15148.exists_spanning_cycles_completeGraph_fin_odd`,
  `Papers.arxiv_2504_15148.exists_oneFactor_and_spanning_cycles_completeGraph_fin_even`,
  `Papers.arxiv_2504_15148.exists_weighted_cycles_completeGraph_odd`,
  `Papers.arxiv_2504_15148.exists_weighted_cycles_completeGraph_even`:
  spanning $m$-cycle families and weighted-cycle decompositions of $K_{m(t)}$ and
  $K_{\mathrm{Fin}\, m \times \mathbb{Z}_t}$.

## Source correspondence

- Section 3, Lemma 3.1 (`\label{oddC}`, lines 177--181), Lemma 3.2 (`\label{evenC}`,
  lines 183--187), and preliminary $K_m$ and weighted-cycle decompositions (lines 189--209,
  Equation (2)) of `main.tex` (`arXiv:2504.15148`).
-/

public section

namespace Papers.arxiv_2504_15148

open SimpleGraph PaperLib.SimpleGraph

/-! ### Cycle Decomposition Criteria for $K_n$ and $K_n \setminus I$ -/

/-- For odd integers `m` and `n` with `3 ≤ m ≤ n`, `completeGraph (Fin n)` admits a decomposition
into `m`-cycles (`cycleGraph m`) if and only if `m` divides
`(completeGraph (Fin n)).edgeFinset.card`. -/
theorem odd_cycle_decomposition_completeGraph_iff {m n : ℕ}
    (hm_odd : Odd m) (hn_odd : Odd n) (hm3 : 3 ≤ m) (hmn : m ≤ n) :
    (completeGraph (Fin n)).HasHDecomposition (cycleGraph m) ↔
      m ∣ (completeGraph (Fin n)).edgeFinset.card :=
  hasHDecomposition_completeGraph_cycleGraph_odd_iff_dvd_card_edgeFinset
    hm_odd (by simpa using hn_odd) hm3 (by simpa using hmn)

/-- Universe-polymorphic form of `odd_cycle_decomposition_completeGraph_iff` on any finite vertex
type `V` of odd cardinality `n = Fintype.card V` with `3 ≤ m ≤ n`. -/
theorem odd_cycle_decomposition_completeGraph_iff_of_card_eq {V : Type*}
    [Fintype V] [DecidableEq V] {m n : ℕ} (hcard : Fintype.card V = n)
    (hm_odd : Odd m) (hn_odd : Odd n) (hm3 : 3 ≤ m) (hmn : m ≤ n) :
    (completeGraph V).HasHDecomposition (cycleGraph m) ↔
      m ∣ (completeGraph V).edgeFinset.card := by
  subst hcard
  exact hasHDecomposition_completeGraph_cycleGraph_odd_iff_dvd_card_edgeFinset
    hm_odd hn_odd hm3 hmn

/-- For even integers `m` and `n` with `4 ≤ m ≤ n` and any `1`-factor `I` of
`completeGraph (Fin n)`, `completeGraph (Fin n) \ I` admits a decomposition into `m`-cycles
(`cycleGraph m`) if and only if `m` divides `(completeGraph (Fin n) \ I).edgeFinset.card`. -/
theorem even_cycle_decomposition_completeGraph_sdiff_iff {m n : ℕ}
    {I : SimpleGraph (Fin n)} [DecidableRel (completeGraph (Fin n) \ I).Adj]
    (hm_even : Even m) (hn_even : Even n) (hm4 : 4 ≤ m) (hmn : m ≤ n)
    (hI : (completeGraph (Fin n)).IsKFactor I 1) :
    (completeGraph (Fin n) \ I).HasHDecomposition (cycleGraph m) ↔
      m ∣ (completeGraph (Fin n) \ I).edgeFinset.card :=
  hasHDecomposition_completeGraph_sdiff_cycleGraph_even_iff_dvd_card_edgeFinset
    hI hm_even (by simpa using hn_even) hm4 (by simpa using hmn)

/-- Universe-polymorphic form of `even_cycle_decomposition_completeGraph_sdiff_iff` on any finite
vertex type `V` of even cardinality `n = Fintype.card V` with `4 ≤ m ≤ n`. -/
theorem even_cycle_decomposition_completeGraph_sdiff_iff_of_card_eq {V : Type*}
    [Fintype V] {m n : ℕ} {I : SimpleGraph V}
    [DecidableRel (completeGraph V \ I).Adj] (hcard : Fintype.card V = n)
    (hm_even : Even m) (hn_even : Even n) (hm4 : 4 ≤ m) (hmn : m ≤ n)
    (hI : (completeGraph V).IsKFactor I 1) :
    (completeGraph V \ I).HasHDecomposition (cycleGraph m) ↔
      m ∣ (completeGraph V \ I).edgeFinset.card := by
  subst hcard
  exact hasHDecomposition_completeGraph_sdiff_cycleGraph_even_iff_dvd_card_edgeFinset
    hI hm_even hn_even hm4 hmn

/-! ### Specializations to $K_m$ (Odd $m \ge 3$) and $K_m \setminus I$ (Even $m \ge 4$) -/

/-- For every odd integer `m`, `m` divides `(completeGraph (Fin m)).edgeFinset.card`. -/
theorem dvd_card_edgeFinset_completeGraph_fin_odd {m : ℕ} (hm_odd : Odd m) :
    m ∣ (completeGraph (Fin m)).edgeFinset.card := by
  rw [card_edgeFinset_completeGraph (Fin m), Fintype.card_fin]
  obtain ⟨k, rfl⟩ := hm_odd
  refine ⟨k, ?_⟩
  rw [Nat.add_sub_cancel]
  have h : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
  rw [h, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- For every odd integer `m`, `(completeGraph (Fin m)).edgeFinset.card / m = (m - 1) / 2`. -/
theorem card_edgeFinset_completeGraph_fin_div_odd {m : ℕ} (hm_odd : Odd m) :
    (completeGraph (Fin m)).edgeFinset.card / m = (m - 1) / 2 := by
  rw [card_edgeFinset_completeGraph (Fin m), Fintype.card_fin]
  obtain ⟨k, rfl⟩ := hm_odd
  rw [Nat.add_sub_cancel]
  have h : (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) := by ring
  rw [h, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_div_cancel _ (by omega)]
  omega

/-- For every odd integer `m ≥ 3`, `completeGraph (Fin m)` decomposes into `m`-cycles. -/
theorem hasHDecomposition_completeGraph_fin_odd {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    (completeGraph (Fin m)).HasHDecomposition (cycleGraph m) :=
  (odd_cycle_decomposition_completeGraph_iff hm_odd hm_odd hm3 le_rfl).mpr
    (dvd_card_edgeFinset_completeGraph_fin_odd hm_odd)

/-- For every odd integer `m ≥ 3`, `completeGraph (Fin m)` admits an exact `((m - 1) / 2)`-piece
decomposition into `m`-cycles. -/
theorem hasExactHDecomposition_completeGraph_fin_odd {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    (completeGraph (Fin m)).HasExactHDecomposition (cycleGraph m) ((m - 1) / 2) := by
  have hdvd : m ∣ Fintype.card (Fin m) * (Fintype.card (Fin m) - 1) / 2 := by
    rw [← card_edgeFinset_completeGraph (Fin m)]
    exact dvd_card_edgeFinset_completeGraph_fin_odd hm_odd
  have hex := hasExactHDecomposition_completeGraph_cycleGraph_odd
    hm_odd (by simpa using hm_odd) hm3 (by simp) hdvd
  rwa [← card_edgeFinset_completeGraph (Fin m),
    card_edgeFinset_completeGraph_fin_div_odd hm_odd] at hex

/-- For every even integer `m` and every `1`-factor `I` of `completeGraph (Fin m)`, `m` divides
`(completeGraph (Fin m) \ I).edgeFinset.card`. -/
theorem dvd_card_edgeFinset_completeGraph_sdiff_fin_even {m : ℕ}
    {I : SimpleGraph (Fin m)} [DecidableRel (completeGraph (Fin m) \ I).Adj]
    (hm_even : Even m) (hI : (completeGraph (Fin m)).IsKFactor I 1) :
    m ∣ (completeGraph (Fin m) \ I).edgeFinset.card := by
  rw [card_edgeFinset_completeGraph_sdiff_of_isKFactor_one hI, Fintype.card_fin]
  obtain ⟨k, rfl⟩ := hm_even
  rcases k with _ | k
  · exact ⟨0, by simp⟩
  · refine ⟨k, ?_⟩
    have hsub : k + 1 + (k + 1) - 2 = 2 * k := by omega
    rw [hsub]
    have hmul : (k + 1 + (k + 1)) * (2 * k) = 2 * ((k + 1 + (k + 1)) * k) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- For every even integer `m` and every `1`-factor `I` of `completeGraph (Fin m)`,
`(completeGraph (Fin m) \ I).edgeFinset.card / m = (m - 2) / 2`. -/
theorem card_edgeFinset_completeGraph_sdiff_fin_div_even {m : ℕ}
    {I : SimpleGraph (Fin m)} [DecidableRel (completeGraph (Fin m) \ I).Adj]
    (hm_even : Even m) (hI : (completeGraph (Fin m)).IsKFactor I 1) :
    (completeGraph (Fin m) \ I).edgeFinset.card / m = (m - 2) / 2 := by
  rw [card_edgeFinset_completeGraph_sdiff_of_isKFactor_one hI, Fintype.card_fin]
  obtain ⟨k, rfl⟩ := hm_even
  rcases k with _ | k
  · simp
  · have hsub : k + 1 + (k + 1) - 2 = 2 * k := by omega
    rw [hsub]
    have hmul : (k + 1 + (k + 1)) * (2 * k) = 2 * (k * (k + 1 + (k + 1))) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_div_cancel _ (by omega)]
    omega

/-- For every even integer `m ≥ 4` and every `1`-factor `I` of `completeGraph (Fin m)`,
`completeGraph (Fin m) \ I` decomposes into `m`-cycles. -/
theorem hasHDecomposition_completeGraph_sdiff_fin_even {m : ℕ} {I : SimpleGraph (Fin m)}
    (hm_even : Even m) (hm4 : 4 ≤ m) (hI : (completeGraph (Fin m)).IsKFactor I 1) :
    (completeGraph (Fin m) \ I).HasHDecomposition (cycleGraph m) := by
  classical
  exact (even_cycle_decomposition_completeGraph_sdiff_iff hm_even hm_even hm4 le_rfl hI).mpr
    (dvd_card_edgeFinset_completeGraph_sdiff_fin_even hm_even hI)

/-- For every even integer `m ≥ 4` and every `1`-factor `I` of `completeGraph (Fin m)`,
`completeGraph (Fin m) \ I` admits an exact `((m - 2) / 2)`-piece decomposition into `m`-cycles. -/
theorem hasExactHDecomposition_completeGraph_sdiff_fin_even {m : ℕ} {I : SimpleGraph (Fin m)}
    (hm_even : Even m) (hm4 : 4 ≤ m) (hI : (completeGraph (Fin m)).IsKFactor I 1) :
    (completeGraph (Fin m) \ I).HasExactHDecomposition (cycleGraph m) ((m - 2) / 2) := by
  classical
  have hdvd : m ∣ Fintype.card (Fin m) * (Fintype.card (Fin m) - 2) / 2 := by
    rw [← card_edgeFinset_completeGraph_sdiff_of_isKFactor_one hI]
    exact dvd_card_edgeFinset_completeGraph_sdiff_fin_even hm_even hI
  have hex := hasExactHDecomposition_completeGraph_sdiff_cycleGraph_even
    hI hm_even (by simpa using hm_even) hm4 (by simp) hdvd
  rwa [← card_edgeFinset_completeGraph_sdiff_of_isKFactor_one hI,
    card_edgeFinset_completeGraph_sdiff_fin_div_even hm_even hI] at hex

/-! ### Spanning Cycle Families and Weighted Complete-Graph Decompositions -/

/-- For odd `m ≥ 3`, `completeGraph (Fin m)` decomposes into `(m - 1) / 2` pairwise edge-disjoint
spanning `m`-cycles. -/
theorem exists_spanning_cycles_completeGraph_fin_odd {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    ∃ C : Fin ((m - 1) / 2) → SimpleGraph (Fin m),
      (∀ k, Nonempty (C k ≃g cycleGraph m)) ∧
      Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧
      (⨆ k, C k) = completeGraph (Fin m) := by
  obtain ⟨B, hB⟩ := hasExactHDecomposition_iff.mp
    (hasExactHDecomposition_completeGraph_fin_odd hm_odd hm3)
  exact ⟨fun k ↦ (B k).spanningCoe,
    fun k ↦ (hB.exists_spanning_iso (by simp) k).2, hB.pairwise_disjoint, hB.iSup_eq⟩

/-- For even `m ≥ 4`, `completeGraph (Fin m)` decomposes into a `1`-factor `I` and `(m - 2) / 2`
pairwise edge-disjoint spanning `m`-cycles disjoint from `I`. -/
theorem exists_oneFactor_and_spanning_cycles_completeGraph_fin_even {m : ℕ}
    (hm_even : Even m) (hm4 : 4 ≤ m) :
    ∃ (I : SimpleGraph (Fin m)) (C : Fin ((m - 2) / 2) → SimpleGraph (Fin m)),
      (completeGraph (Fin m)).IsKFactor I 1 ∧
      (∀ k, Nonempty (C k ≃g cycleGraph m)) ∧
      Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧
      (∀ k, Disjoint (C k) I) ∧
      (⨆ k, C k) ⊔ I = completeGraph (Fin m) := by
  obtain ⟨F, hF⟩ := exists_isKFactorization_top_of_even_card (V := Fin m) (by simpa using hm_even)
  let I : SimpleGraph (Fin m) := F ⟨0, by simp; omega⟩
  have hI : (completeGraph (Fin m)).IsKFactor I 1 := hF.isKFactor ⟨0, by simp; omega⟩
  obtain ⟨B, hB⟩ := hasExactHDecomposition_iff.mp
    (hasExactHDecomposition_completeGraph_sdiff_fin_even hm_even hm4 hI)
  refine ⟨I, fun k ↦ (B k).spanningCoe, hI,
    fun k ↦ (hB.exists_spanning_iso (by simp) k).2, hB.pairwise_disjoint, fun k ↦ ?_, ?_⟩
  · have hle : (B k).spanningCoe ≤ completeGraph (Fin m) \ I :=
      (le_iSup (fun j ↦ (B j).spanningCoe) k).trans (le_of_eq hB.iSup_eq)
    exact disjoint_sdiff_self_left.mono_left hle
  · rw [hB.iSup_eq, sdiff_sup_cancel hI.le]

/-- Decomposition of `completeGraph (Fin m × ZMod t)` for odd `m ≥ 3` into `(m - 1) / 2` weighted
spanning `m`-cycles `weightedGraph (C k) t` together with the inner fiber cliques
`innerCliquesUnion (Fin m) t`. -/
theorem exists_weighted_cycles_completeGraph_odd {m : ℕ} (t : ℕ) (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    ∃ C : Fin ((m - 1) / 2) → SimpleGraph (Fin m),
      (∀ k, Nonempty (C k ≃g cycleGraph m)) ∧
      Pairwise (fun i j ↦ Disjoint (weightedGraph (C i) t) (weightedGraph (C j) t)) ∧
      Disjoint (⨆ k, weightedGraph (C k) t) (innerCliquesUnion (Fin m) t) ∧
      (⨆ k, weightedGraph (C k) t) ⊔ innerCliquesUnion (Fin m) t =
        completeGraph (Fin m × ZMod t) := by
  obtain ⟨C, hiso, hdisj, hsup⟩ := exists_spanning_cycles_completeGraph_fin_odd hm_odd hm3
  refine ⟨C, hiso, fun _ _ hij ↦ weightedGraph_disjoint_of_disjoint (hdisj hij), ?_, ?_⟩
  · rw [← weightedGraph_iSup, hsup]
    exact disjoint_weightedGraph_innerCliquesUnion
  · rw [← weightedGraph_iSup, hsup, weightedGraph_sup_innerCliquesUnion]

/-- Decomposition of `completeGraph (Fin m × ZMod t)` for even `m ≥ 4` into `(m - 2) / 2` weighted
spanning `m`-cycles `weightedGraph (C k) t`, the inner fiber cliques `innerCliquesUnion (Fin m) t`,
and the weighted `1`-factor `weightedGraph I t`. -/
theorem exists_weighted_cycles_completeGraph_even {m : ℕ} (t : ℕ) (hm_even : Even m)
    (hm4 : 4 ≤ m) :
    ∃ (I : SimpleGraph (Fin m)) (C : Fin ((m - 2) / 2) → SimpleGraph (Fin m)),
      (completeGraph (Fin m)).IsKFactor I 1 ∧
      (∀ k, Nonempty (C k ≃g cycleGraph m)) ∧
      Pairwise (fun i j ↦ Disjoint (weightedGraph (C i) t) (weightedGraph (C j) t)) ∧
      (∀ k, Disjoint (weightedGraph (C k) t) (weightedGraph I t)) ∧
      Disjoint ((⨆ k, weightedGraph (C k) t) ⊔ weightedGraph I t)
        (innerCliquesUnion (Fin m) t) ∧
      (⨆ k, weightedGraph (C k) t) ⊔ innerCliquesUnion (Fin m) t ⊔ weightedGraph I t =
        completeGraph (Fin m × ZMod t) := by
  obtain ⟨I, C, hI, hiso, hdisj, hdI, hsup⟩ :=
    exists_oneFactor_and_spanning_cycles_completeGraph_fin_even hm_even hm4
  have hw_eq : (⨆ k, weightedGraph (C k) t) ⊔ weightedGraph I t =
      weightedGraph (completeGraph (Fin m)) t := by
    rw [← weightedGraph_iSup, ← weightedGraph_sup, hsup]
  refine ⟨I, C, hI, hiso,
    fun _ _ hij ↦ weightedGraph_disjoint_of_disjoint (hdisj hij),
    fun k ↦ weightedGraph_disjoint_of_disjoint (hdI k), ?_, ?_⟩
  · rw [hw_eq]
    exact disjoint_weightedGraph_innerCliquesUnion
  · have hcomm : (⨆ k, weightedGraph (C k) t) ⊔ innerCliquesUnion (Fin m) t ⊔ weightedGraph I t =
        ((⨆ k, weightedGraph (C k) t) ⊔ weightedGraph I t) ⊔ innerCliquesUnion (Fin m) t := by
      ac_rfl
    rw [hcomm, hw_eq, weightedGraph_sup_innerCliquesUnion]

end Papers.arxiv_2504_15148
