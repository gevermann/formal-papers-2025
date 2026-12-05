module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco D'Elia, Irene Finocchi, Maurizio
   Patrignani, "Engineering Algorithms for $\ell$-Isolated Maximal Clique Enumeration",
   arXiv:2511.03525, https://arxiv.org/abs/2511.03525. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03525.Tomita
public import Papers.arxiv_2511_03525.UpperBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Correctness of Pruning Strategies for $\ell$-Isolated Maximal Clique Enumeration

This module formalizes Section 3 (`sec:enumeration`, `main.tex:363-475`) and the pruning-power
equivalence of `combo` and `softcore` (`main.tex:481, 698`) from M. D'Elia, I. Finocchi, and
M. Patrignani, *Engineering Algorithms for $\ell$-Isolated Maximal Clique Enumeration*
(`arXiv:2511.03525`).

## Main definitions

* `Papers.arxiv_2511_03525.PruningCondition`: Equation (2) / Equation (4)
  (`eq:omega-equation`, `eq:upper-bound-pruning`), expressed over `ℤ` to avoid natural-number
  truncation:
  $\delta_e(C, P) + |C| |P| - \ell |C| \ge b \cdot (\ell + |C|)$.
* `Papers.arxiv_2511_03525.ComboPruningCondition`: the combined `size` + `softcore` pruning
  test (`main.tex:481, 698`).
* `Papers.arxiv_2511_03525.pruneSearchTree` and
  `Papers.arxiv_2511_03525.prunedIsolatedCliques`: pruning a search tree of Algorithm 1 and
  filtering enumerated leaves by $\ell$-isolation.

## Main results

* `Papers.arxiv_2511_03525.externalDegree_union_ge` and
  `Papers.arxiv_2511_03525.not_isLIsolated_union_of_necessary`: Equation (1) (`eq:necessary`).
* `Papers.arxiv_2511_03525.pruning_preliminary`: Lemma 1 (`le:pruning-preliminary`).
* `Papers.arxiv_2511_03525.pruning_omega`: Lemma 2 (`le:pruning-omega`).
* `Papers.arxiv_2511_03525.pruning_avg`: Theorem 3 (`th:pruning-avg`).
* `Papers.arxiv_2511_03525.pruning_size`, `Papers.arxiv_2511_03525.pruning_degree`,
  `Papers.arxiv_2511_03525.pruning_softcore`, `Papers.arxiv_2511_03525.pruning_degeneracy`,
  `Papers.arxiv_2511_03525.pruning_combo`: soundness for each individual heuristic and `combo`.
* `Papers.arxiv_2511_03525.pruning_power_hierarchy`,
  `Papers.arxiv_2511_03525.comboPruningCondition_iff_softcore`,
  `Papers.arxiv_2511_03525.pruneSearchTree_combo_eq_softcore`, and
  `Papers.arxiv_2511_03525.nodeCount_pruneSearchTree_hierarchy`: theoretical pruning-power
  order and exact search-tree equality of `combo` and `softcore`.
* `Papers.arxiv_2511_03525.prunedIsolatedCliques_correct`: end-to-end exact enumeration of
  all $\ell$-isolated maximal cliques without duplicates.
* `Papers.arxiv_2511_03525.diamondGraph_tomita_witness` and
  `Papers.arxiv_2511_03525.pruning_joint_nonvacuity_witness`: concrete non-degenerate
  intended-domain witnesses (including the Figure 1 running example).
-/

public section

open Finset

namespace Papers.arxiv_2511_03525

section NecessaryCondition

private lemma disjoint_of_forall_adj {V : Type*} {G : SimpleGraph V} {C P : Finset V}
    (hCP : ∀ c ∈ C, ∀ p ∈ P, G.Adj c p) : Disjoint C P := by
  rw [Finset.disjoint_left]
  intro v hvC hvP
  exact G.loopless.irrefl v (hCP v hvC v hvP)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- External-degree lower bound (`main.tex:374`): whenever every vertex in `C` is adjacent to
every vertex in `P`, extending `C` by any subset `T ⊆ P` produces a vertex set `C ∪ T` with
at least $\delta_e(C, P) + |C|(|P| - |T|)$ outgoing edges. -/
theorem externalDegree_union_ge {G : SimpleGraph V} [DecidableRel G.Adj]
    {C P T : Finset V} (hCP : ∀ c ∈ C, ∀ p ∈ P, G.Adj c p) (hTP : T ⊆ P) :
    externalDegreeNeglecting G C P + C.card * (P.card - T.card) ≤ externalDegree G (C ∪ T) := by
  have hdisjCP : Disjoint C P := disjoint_of_forall_adj hCP
  have hdisjCT : Disjoint C T := hdisjCP.mono_right hTP
  rw [externalDegree_eq_sum, Finset.sum_union hdisjCT, externalDegreeNeglecting_eq_sum]
  have hCsum :
      ∑ v ∈ C, externalDegreeAt G v (C ∪ T) =
        ∑ v ∈ C, #(G.neighborFinset v \ (C ∪ P)) + C.card * (P.card - T.card) := by
    have hpt : ∀ v ∈ C,
        externalDegreeAt G v (C ∪ T) = #(G.neighborFinset v \ (C ∪ P)) + (P.card - T.card) := by
      intro v hvC
      rw [externalDegreeAt_eq_card_sdiff]
      have hsplit :
          G.neighborFinset v \ (C ∪ T) = (G.neighborFinset v \ (C ∪ P)) ∪ (P \ T) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hadj, hxCT⟩
          by_cases hxP : x ∈ P
          · exact Or.inr ⟨hxP, fun hxT ↦ hxCT (Or.inr hxT)⟩
          · exact Or.inl ⟨hadj, fun h ↦ by
              rcases h with hxC | hxP'
              · exact hxCT (Or.inl hxC)
              · exact hxP hxP'⟩
        · rintro (⟨hadj, hxCP⟩ | ⟨hxP, hxT⟩)
          · exact ⟨hadj, fun h ↦ by
              rcases h with hxC | hxT
              · exact hxCP (Or.inl hxC)
              · exact hxCP (Or.inr (hTP hxT))⟩
          · exact ⟨hCP v hvC x hxP, fun h ↦ by
              rcases h with hxC | hxT'
              · exact Finset.disjoint_left.mp hdisjCP hxC hxP
              · exact hxT hxT'⟩
      have hdisj_parts : Disjoint (G.neighborFinset v \ (C ∪ P)) (P \ T) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_union_right C (Finset.mem_sdiff.mp hx2).1)
      rw [hsplit, Finset.card_union_of_disjoint hdisj_parts, Finset.card_sdiff_of_subset hTP]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  rw [hCsum]
  exact Nat.le_add_right _ _

/-- Equation (1) (`eq:necessary`, `main.tex:376-379`): if every vertex in `C` is adjacent to
every vertex in `P`, `T ⊆ P`, and $\delta_e(C, P) + |C|(|P| - |T|) \ge \ell(|C| + |T|)$, then
`C ∪ T` is not `ℓ`-isolated. -/
theorem not_isLIsolated_union_of_necessary {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ : ℕ} {C P T : Finset V} (hCP : ∀ c ∈ C, ∀ p ∈ P, G.Adj c p) (hTP : T ⊆ P)
    (hineq : ℓ * (C.card + T.card) ≤
      externalDegreeNeglecting G C P + C.card * (P.card - T.card)) :
    ¬ IsLIsolated G ℓ (C ∪ T) := by
  have hdisjCT : Disjoint C T := (disjoint_of_forall_adj hCP).mono_right hTP
  rw [isLIsolated_iff, Finset.card_union_of_disjoint hdisjCT, not_lt]
  exact hineq.trans (externalDegree_union_ge hCP hTP)

end NecessaryCondition

section CorePruningTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lemma 1 (`le:pruning-preliminary`, `main.tex:386-403`): let `r` be a node in the search
tree $\mathcal{T}_G$ of Algorithm 1 associated to a candidate set `C` and perspective set `P`,
and let `P₁, P₂ ⊆ P` satisfy `|P₁| ≤ |P₂|`. If
$\delta_e(C, P) + |C|(|P| - |P_2|) \ge \ell(|C| + |P_2|)$, then neither `C ∪ P₂` nor
`C ∪ P₁` is `ℓ`-isolated. -/
theorem pruning_preliminary {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    {t r : SearchTree V} (ht : IsTomitaRootTree G t) (hr : IsSubtree r t)
    {C P P₁ P₂ : Finset V} (hC : r.rootC = C) (hP : r.rootP = P)
    (hP₁ : P₁ ⊆ P) (hP₂ : P₂ ⊆ P) (hcard : P₁.card ≤ P₂.card)
    (hineq : ℓ * (C.card + P₂.card) ≤
      externalDegreeNeglecting G C P + C.card * (P.card - P₂.card)) :
    ¬ IsLIsolated G ℓ (C ∪ P₂) ∧ ¬ IsLIsolated G ℓ (C ∪ P₁) := by
  have hinv : ProcMCEInv G C P r.rootX := by
    have h := ht.inv_of_isSubtree hr
    rwa [hC, hP] at h
  have hCP : ∀ c ∈ C, ∀ p ∈ P, G.Adj c p := fun c hc p hp ↦ hinv.adj_of_mem_P hc hp
  have hnot2 : ¬ IsLIsolated G ℓ (C ∪ P₂) :=
    not_isLIsolated_union_of_necessary hCP hP₂ hineq
  have hineq1 :
      ℓ * (C.card + P₁.card) ≤
        externalDegreeNeglecting G C P + C.card * (P.card - P₁.card) := by
    calc ℓ * (C.card + P₁.card)
        ≤ ℓ * (C.card + P₂.card) := Nat.mul_le_mul_left ℓ (Nat.add_le_add_left hcard _)
      _ ≤ externalDegreeNeglecting G C P + C.card * (P.card - P₂.card) := hineq
      _ ≤ externalDegreeNeglecting G C P + C.card * (P.card - P₁.card) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left C.card (Nat.sub_le_sub_left hcard P.card)) _
  exact ⟨hnot2, not_isLIsolated_union_of_necessary hCP hP₁ hineq1⟩

/-- The pruning test from Equation (2) (`eq:omega-equation`, `main.tex:410`) and Equation (4)
(`eq:upper-bound-pruning`, `main.tex:454`), stated in `ℤ` so subtraction is exact:
$$\delta_e(C, P) + |C| |P| - \ell |C| \ge b \cdot (\ell + |C|).$$ -/
def PruningCondition (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ b : ℕ)
    (C P : Finset V) : Prop :=
  (b : ℤ) * ((ℓ : ℤ) + (C.card : ℤ)) ≤
    (externalDegreeNeglecting G C P : ℤ) + (C.card : ℤ) * (P.card : ℤ) -
      (ℓ : ℤ) * (C.card : ℤ)

/-- Unfolding characterization of `PruningCondition`. -/
theorem pruningCondition_iff (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ b : ℕ)
    (C P : Finset V) :
    PruningCondition G ℓ b C P ↔
      (b : ℤ) * ((ℓ : ℤ) + (C.card : ℤ)) ≤
        (externalDegreeNeglecting G C P : ℤ) + (C.card : ℤ) * (P.card : ℤ) -
          (ℓ : ℤ) * (C.card : ℤ) := by
  rfl

/-- Decidability of `PruningCondition`. -/
instance instDecidablePruningCondition (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ b : ℕ)
    (C P : Finset V) : Decidable (PruningCondition G ℓ b C P) :=
  decidable_of_iff _ (pruningCondition_iff G ℓ b C P).symm

/-- Subtraction-free `ℕ` characterization of `PruningCondition`. -/
theorem pruningCondition_iff_nat (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ b : ℕ)
    (C P : Finset V) :
    PruningCondition G ℓ b C P ↔
      ℓ * C.card + b * (ℓ + C.card) ≤ externalDegreeNeglecting G C P + C.card * P.card := by
  rw [pruningCondition_iff]
  have hcast : (b : ℤ) * ((ℓ + C.card : ℕ) : ℤ) = (b : ℤ) * ((ℓ : ℤ) + (C.card : ℤ)) := by
    rw [Nat.cast_add]
  constructor
  · intro h
    have hZ : ((ℓ * C.card + b * (ℓ + C.card) : ℕ) : ℤ) ≤
        ((externalDegreeNeglecting G C P + C.card * P.card : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul]
      rw [← Nat.cast_add, hcast]
      omega
    exact Nat.cast_le.mp hZ
  · intro h
    have hZ : ((ℓ * C.card + b * (ℓ + C.card) : ℕ) : ℤ) ≤
        ((externalDegreeNeglecting G C P + C.card * P.card : ℕ) : ℤ) := Nat.cast_le.mpr h
    simp only [Nat.cast_add, Nat.cast_mul] at hZ
    rw [← Nat.cast_add, hcast] at hZ
    omega

/-- Equivalence between Equation (2) and Equation (1) whenever `b ≤ |P|` (`main.tex:421`). -/
theorem pruningCondition_iff_necessary (G : SimpleGraph V) [DecidableRel G.Adj]
    {ℓ b : ℕ} {C P : Finset V} (hb : b ≤ P.card) :
    PruningCondition G ℓ b C P ↔
      ℓ * (C.card + b) ≤ externalDegreeNeglecting G C P + C.card * (P.card - b) := by
  rw [pruningCondition_iff_nat, Nat.mul_sub_left_distrib, Nat.mul_add, Nat.mul_add]
  have hmul : C.card * b ≤ C.card * P.card := Nat.mul_le_mul_left C.card hb
  have hcomm : b * C.card = C.card * b := Nat.mul_comm b C.card
  have hcomm2 : b * ℓ = ℓ * b := Nat.mul_comm b ℓ
  omega

/-- Antitonicity of `PruningCondition` in the clique-number bound `b`: smaller upper bounds
yield stronger pruning tests. -/
theorem PruningCondition.antitone {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ b₁ b₂ : ℕ} {C P : Finset V} (hle : b₁ ≤ b₂) (h : PruningCondition G ℓ b₂ C P) :
    PruningCondition G ℓ b₁ C P := by
  rw [pruningCondition_iff_nat] at h ⊢
  have hmul : b₁ * (ℓ + C.card) ≤ b₂ * (ℓ + C.card) := Nat.mul_le_mul_right _ hle
  omega

/-- Lemma 2 (`le:pruning-omega`, `main.tex:417-422`): let `r` be a node in the search tree
$\mathcal{T}_G$ of Algorithm 1 associated to `(C, P)`. If
$\delta_e(C, P) + |C||P| - \ell|C| \ge \omega(G[P]) \cdot (\ell + |C|)$, then the subtree of
$\mathcal{T}_G$ rooted at `r` contains no leaf corresponding to an `ℓ`-isolated maximal
clique. -/
theorem pruning_omega {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    {t r : SearchTree V} (ht : IsTomitaRootTree G t) (hr : IsSubtree r t)
    {C P : Finset V} (hC : r.rootC = C) (hP : r.rootP = P)
    (hcond : PruningCondition G ℓ (inducedCliqueNum G P) C P) :
    ∀ s : SearchTree V, IsSubtree s r → IsEnumeratedLeaf s →
      ¬ IsLIsolatedMaximalClique G ℓ s.rootC := by
  intro s hsr hleaf hMiso
  have hrtree : IsTomitaTree G r := ((isTomitaRootTree_iff G t).mp ht).2.2.2.of_isSubtree hr
  have hrinv : ProcMCEInv G r.rootC r.rootP r.rootX := ht.inv_of_isSubtree hr
  have hmem : s.rootC ∈ r.enumeratedCliques :=
    hrtree.mem_enumeratedCliques_iff_exists_leaf.mpr ⟨s, hsr, hleaf, rfl⟩
  obtain ⟨hMmax, hCM, hMCP⟩ := (hrtree.mem_enumeratedCliques_iff hrinv).mp hmem
  rw [hC] at hCM hMCP
  rw [hP] at hMCP
  let P₁ : Finset V := s.rootC \ C
  have hP₁_sub : P₁ ⊆ P := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvM, hvC⟩
    rcases Finset.mem_union.mp (hMCP hvM) with hvC' | hvP
    · exact (hvC hvC').elim
    · exact hvP
  have hP₁_union : C ∪ P₁ = s.rootC := Finset.union_sdiff_of_subset hCM
  have hP₁_card_le : P₁.card ≤ inducedCliqueNum G P := by
    let f : {x : V // x ∈ P₁} ↪ {x : V // x ∈ (P : Set V)} :=
      ⟨fun x ↦ ⟨x.1, hP₁_sub x.2⟩, fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let Q₁ : Finset ({x : V // x ∈ (P : Set V)}) := P₁.attach.map f
    have hQ₁_clq : (G.induce (P : Set V)).IsClique (Q₁ : Set ({x : V // x ∈ (P : Set V)})) := by
      intro x hx y hy hxy
      simp only [Q₁, f, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
        true_and, Subtype.exists] at hx hy
      obtain ⟨a, haP₁, rfl⟩ := hx
      obtain ⟨b, hbP₁, rfl⟩ := hy
      have hab : a ≠ b := fun h ↦ hxy (Subtype.ext h)
      have hMclq : G.IsClique (s.rootC : Set V) := (isMaximalClique_iff.mp hMmax).1
      exact hMclq (Finset.sdiff_subset haP₁) (Finset.sdiff_subset hbP₁) hab
    have hcard_eq : Q₁.card = P₁.card := by simp [Q₁]
    rw [inducedCliqueNum_eq, ← hcard_eq]
    exact hQ₁_clq.card_le_cliqueNum
  obtain ⟨K, hK⟩ := (G.induce (P : Set V)).maximumClique_exists
  let P₂ : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
  have hP₂_sub : P₂ ⊆ P := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
    exact x.2
  have hP₂_card : P₂.card = inducedCliqueNum G P := by
    rw [inducedCliqueNum_eq, ← (G.induce (P : Set V)).maximumClique_card_eq_cliqueNum K hK]
    simp [P₂]
  have hcard12 : P₁.card ≤ P₂.card := hP₂_card.symm ▸ hP₁_card_le
  have hnec :
      ℓ * (C.card + P₂.card) ≤
        externalDegreeNeglecting G C P + C.card * (P.card - P₂.card) := by
    rw [hP₂_card]
    have hleP : inducedCliqueNum G P ≤ P.card := by
      simpa [sizeBound_eq] using inducedCliqueNum_le_sizeBound G P
    exact (pruningCondition_iff_necessary G hleP).mp hcond
  have hnot := (pruning_preliminary ht hr hC hP hP₁_sub hP₂_sub hcard12 hnec).2
  rw [hP₁_union] at hnot
  exact hnot ((isLIsolatedMaximalClique_iff G ℓ s.rootC).mp hMiso).2

/-- Equivalent enumerated-cliques formulation of Lemma 2 (`le:pruning-omega`). -/
theorem pruning_omega_enumeratedCliques {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    {t r : SearchTree V} (ht : IsTomitaRootTree G t) (hr : IsSubtree r t)
    {C P : Finset V} (hC : r.rootC = C) (hP : r.rootP = P)
    (hcond : PruningCondition G ℓ (inducedCliqueNum G P) C P) :
    ∀ M ∈ r.enumeratedCliques, ¬ IsLIsolated G ℓ M := by
  intro M hM
  have hrtree : IsTomitaTree G r := ((isTomitaRootTree_iff G t).mp ht).2.2.2.of_isSubtree hr
  have hrinv : ProcMCEInv G r.rootC r.rootP r.rootX := ht.inv_of_isSubtree hr
  have hMmax : IsMaximalClique G M := ((hrtree.mem_enumeratedCliques_iff hrinv).mp hM).1
  obtain ⟨s, hsr, hleaf, hsC⟩ := hrtree.mem_enumeratedCliques_iff_exists_leaf.mp hM
  intro hMiso
  have hfull : IsLIsolatedMaximalClique G ℓ s.rootC :=
    (isLIsolatedMaximalClique_iff G ℓ s.rootC).mpr ⟨hsC.symm ▸ hMmax, hsC.symm ▸ hMiso⟩
  exact pruning_omega ht hr hC hP hcond s hsr hleaf hfull

/-- Theorem 3 (`th:pruning-avg`, `main.tex:461-472`): given a finite simple graph `G`, an
isolation threshold `ℓ`, a search tree $\mathcal{T}_G$ of Algorithm 1 executed on `G`, a node
`r` in $\mathcal{T}_G$ associated to `(C, P)`, and any upper bound $\overline{\omega}$ on
$\omega(G[P])$, if
$\delta_e(C, P) + |C||P| - \ell|C| \ge \overline{\omega} \cdot (\ell + |C|)$, then the
subtree of $\mathcal{T}_G$ rooted at `r` contains no leaf corresponding to an `ℓ`-isolated
maximal clique. -/
theorem pruning_avg {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    {t r : SearchTree V} (ht : IsTomitaRootTree G t) (hr : IsSubtree r t)
    {C P : Finset V} (hC : r.rootC = C) (hP : r.rootP = P)
    {ωBar : ℕ} (hbound : inducedCliqueNum G P ≤ ωBar)
    (hcond : PruningCondition G ℓ ωBar C P) :
    ∀ s : SearchTree V, IsSubtree s r → IsEnumeratedLeaf s →
      ¬ IsLIsolatedMaximalClique G ℓ s.rootC :=
  pruning_omega ht hr hC hP (hcond.antitone hbound)

/-- Equivalent enumerated-cliques formulation of Theorem 3 (`th:pruning-avg`). -/
theorem pruning_avg_enumeratedCliques {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    {t r : SearchTree V} (ht : IsTomitaRootTree G t) (hr : IsSubtree r t)
    {C P : Finset V} (hC : r.rootC = C) (hP : r.rootP = P)
    {ωBar : ℕ} (hbound : inducedCliqueNum G P ≤ ωBar)
    (hcond : PruningCondition G ℓ ωBar C P) :
    ∀ M ∈ r.enumeratedCliques, ¬ IsLIsolated G ℓ M :=
  pruning_omega_enumeratedCliques ht hr hC hP (hcond.antitone hbound)

end CorePruningTheorems

section TreePruningOps

variable {V : Type*}

/-- Pruning a search tree `t` using a node-level pruning predicate `prune C P`: whenever
`prune C P` holds, all recursive children of that node are discarded. -/
def pruneSearchTree (prune : Finset V → Finset V → Prop) [∀ C P, Decidable (prune C P)] :
    SearchTree V → SearchTree V
  | .node C P X cs =>
    if prune C P then .node C P X []
    else .node C P X (cs.map (pruneSearchTree prune))

/-- Equation lemma for `pruneSearchTree`. -/
theorem pruneSearchTree_node (prune : Finset V → Finset V → Prop)
    [∀ C P, Decidable (prune C P)] (C P X : Finset V) (cs : List (SearchTree V)) :
    pruneSearchTree prune (.node C P X cs) =
      if prune C P then .node C P X []
      else .node C P X (cs.map (pruneSearchTree prune)) := by
  rw [pruneSearchTree]

/-- Congruence for `pruneSearchTree` when two predicates agree on all `(C, P)`. -/
theorem pruneSearchTree_congr {prune₁ prune₂ : Finset V → Finset V → Prop}
    [∀ C P, Decidable (prune₁ C P)] [∀ C P, Decidable (prune₂ C P)]
    (hiff : ∀ C P, prune₁ C P ↔ prune₂ C P) :
    ∀ t : SearchTree V, pruneSearchTree prune₁ t = pruneSearchTree prune₂ t
  | .node C P X cs => by
    rw [pruneSearchTree_node, pruneSearchTree_node]
    by_cases h2 : prune₂ C P
    · simp [(hiff C P).mpr h2, h2]
    · have h1 : ¬ prune₁ C P := mt (hiff C P).mp h2
      simp only [h1, h2, ↓reduceIte]
      congr 1
      exact List.map_congr_left fun c _ ↦ pruneSearchTree_congr hiff c

/-- Pruning never increases the number of visited search-tree nodes. -/
theorem nodeCount_pruneSearchTree_le (prune : Finset V → Finset V → Prop)
    [∀ C P, Decidable (prune C P)] :
    ∀ t : SearchTree V, (pruneSearchTree prune t).nodeCount ≤ t.nodeCount
  | .node C P X cs => by
    rw [pruneSearchTree_node]
    split_ifs
    · rw [SearchTree.nodeCount_node, SearchTree.nodeCount_node]
      simp
    · rw [SearchTree.nodeCount_node, SearchTree.nodeCount_node]
      refine Nat.add_le_add_left ?_ 1
      rw [List.map_map]
      have hlist : ∀ l : List (SearchTree V),
          (∀ c ∈ l, (pruneSearchTree prune c).nodeCount ≤ c.nodeCount) →
          (l.map (SearchTree.nodeCount ∘ pruneSearchTree prune)).sum ≤
            (l.map SearchTree.nodeCount).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons c rest ih_rest =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply]
          exact Nat.add_le_add (hl c List.mem_cons_self)
            (ih_rest fun d hd ↦ hl d (List.mem_cons_of_mem c hd))
      exact hlist cs fun c _ ↦ nodeCount_pruneSearchTree_le prune c

private theorem pruned_enumeratedCliques_sublist (prune : Finset V → Finset V → Prop)
    [∀ C P, Decidable (prune C P)] :
    ∀ t : SearchTree V,
      List.Sublist (pruneSearchTree prune t).enumeratedCliques t.enumeratedCliques
  | .node C P X cs => by
    rw [pruneSearchTree_node]
    split_ifs with hpr
    · rw [SearchTree.enumeratedCliques_node, SearchTree.enumeratedCliques_node]
      split_ifs
      · exact List.Sublist.refl _
      · simp
    · rw [SearchTree.enumeratedCliques_node, SearchTree.enumeratedCliques_node]
      split_ifs
      · exact List.Sublist.refl _
      · have hlist : ∀ l : List (SearchTree V),
            (∀ c ∈ l, List.Sublist (pruneSearchTree prune c).enumeratedCliques
              c.enumeratedCliques) →
            List.Sublist ((l.map (pruneSearchTree prune)).flatMap SearchTree.enumeratedCliques)
              (l.flatMap SearchTree.enumeratedCliques) := by
          intro l hl
          induction l with
          | nil => simp
          | cons c rest ih_rest =>
            simp only [List.map_cons, List.flatMap_cons]
            exact List.Sublist.append (hl c List.mem_cons_self)
              (ih_rest fun d hd ↦ hl d (List.mem_cons_of_mem c hd))
        exact hlist cs fun c _ ↦ pruned_enumeratedCliques_sublist prune c

end TreePruningOps

section HeuristicsAndHierarchy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Soundness of the `size` heuristic ($\overline{\omega} = |P|$). -/
theorem pruning_size {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    {t r : SearchTree V} (ht : IsTomitaRootTree G t) (hr : IsSubtree r t)
    {C P : Finset V} (hC : r.rootC = C) (hP : r.rootP = P)
    (hcond : PruningCondition G ℓ (sizeBound P) C P) :
    ∀ s : SearchTree V, IsSubtree s r → IsEnumeratedLeaf s →
      ¬ IsLIsolatedMaximalClique G ℓ s.rootC :=
  pruning_avg ht hr hC hP (inducedCliqueNum_le_sizeBound G P) hcond

/-- Soundness of the `degree` heuristic ($\overline{\omega} = \Delta(G[P]) + 1$). -/
theorem pruning_degree {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    {t r : SearchTree V} (ht : IsTomitaRootTree G t) (hr : IsSubtree r t)
    {C P : Finset V} (hC : r.rootC = C) (hP : r.rootP = P)
    (hcond : PruningCondition G ℓ (degreeBound G P) C P) :
    ∀ s : SearchTree V, IsSubtree s r → IsEnumeratedLeaf s →
      ¬ IsLIsolatedMaximalClique G ℓ s.rootC :=
  pruning_avg ht hr hC hP (inducedCliqueNum_le_degreeBound G P) hcond

/-- Soundness of the `softcore` heuristic ($\overline{\omega} = \tau(G[P])$). -/
theorem pruning_softcore {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    {t r : SearchTree V} (ht : IsTomitaRootTree G t) (hr : IsSubtree r t)
    {C P : Finset V} (hC : r.rootC = C) (hP : r.rootP = P)
    (hcond : PruningCondition G ℓ (softcoreBound G P) C P) :
    ∀ s : SearchTree V, IsSubtree s r → IsEnumeratedLeaf s →
      ¬ IsLIsolatedMaximalClique G ℓ s.rootC :=
  pruning_avg ht hr hC hP (inducedCliqueNum_le_softcoreBound G P) hcond

/-- Soundness of the `degeneracy` heuristic ($\overline{\omega} = \kappa(G[P]) + 1$). -/
theorem pruning_degeneracy {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    {t r : SearchTree V} (ht : IsTomitaRootTree G t) (hr : IsSubtree r t)
    {C P : Finset V} (hC : r.rootC = C) (hP : r.rootP = P)
    (hcond : PruningCondition G ℓ (degeneracyBound G P) C P) :
    ∀ s : SearchTree V, IsSubtree s r → IsEnumeratedLeaf s →
      ¬ IsLIsolatedMaximalClique G ℓ s.rootC :=
  pruning_avg ht hr hC hP (inducedCliqueNum_le_degeneracyBound G P) hcond

/-- The `combo` pruning test (`main.tex:481, 698`): applies `size` first and falls back to
`softcore` whenever `size` fails. -/
def ComboPruningCondition (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ)
    (C P : Finset V) : Prop :=
  PruningCondition G ℓ (sizeBound P) C P ∨ PruningCondition G ℓ (softcoreBound G P) C P

/-- Unfolding characterization of `ComboPruningCondition`. -/
theorem comboPruningCondition_iff (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ)
    (C P : Finset V) :
    ComboPruningCondition G ℓ C P ↔
      PruningCondition G ℓ (sizeBound P) C P ∨ PruningCondition G ℓ (softcoreBound G P) C P := by
  rfl

/-- Decidability of `ComboPruningCondition`. -/
instance instDecidableComboPruningCondition (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ)
    (C P : Finset V) : Decidable (ComboPruningCondition G ℓ C P) :=
  decidable_of_iff _ (comboPruningCondition_iff G ℓ C P).symm

/-- Soundness of the `combo` heuristic (`main.tex:481`). -/
theorem pruning_combo {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    {t r : SearchTree V} (ht : IsTomitaRootTree G t) (hr : IsSubtree r t)
    {C P : Finset V} (hC : r.rootC = C) (hP : r.rootP = P)
    (hcond : ComboPruningCondition G ℓ C P) :
    ∀ s : SearchTree V, IsSubtree s r → IsEnumeratedLeaf s →
      ¬ IsLIsolatedMaximalClique G ℓ s.rootC := by
  rcases (comboPruningCondition_iff G ℓ C P).mp hcond with hsize | hsoft
  · exact pruning_size ht hr hC hP hsize
  · exact pruning_softcore ht hr hC hP hsoft

/-- Theoretical pruning-power hierarchy (`main.tex:445-456`): on any nonempty `P`,
`size` implies `degree`, `degree` implies `softcore`, `softcore` implies `degeneracy`, and
`degeneracy` implies exact $\omega(G[P])$ pruning. -/
theorem pruning_power_hierarchy (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ)
    (C : Finset V) {P : Finset V} (hP : P.Nonempty) :
    (PruningCondition G ℓ (sizeBound P) C P → PruningCondition G ℓ (degreeBound G P) C P) ∧
    (PruningCondition G ℓ (degreeBound G P) C P → PruningCondition G ℓ (softcoreBound G P) C P) ∧
    (PruningCondition G ℓ (softcoreBound G P) C P →
      PruningCondition G ℓ (degeneracyBound G P) C P) ∧
    (PruningCondition G ℓ (degeneracyBound G P) C P →
      PruningCondition G ℓ (inducedCliqueNum G P) C P) := by
  obtain ⟨h1, h2, h3, h4⟩ := upperBounds_chain G hP
  exact ⟨fun h ↦ h.antitone h4, fun h ↦ h.antitone h3, fun h ↦ h.antitone h2,
    fun h ↦ h.antitone h1⟩

/-- Exact equivalence of `combo` and `softcore` (`main.tex:698`): since `softcore` is at least
as strong as `size`, testing `size` followed by `softcore` triggers on the exact same pairs
`(C, P)` as `softcore` alone. -/
theorem comboPruningCondition_iff_softcore (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ)
    (C P : Finset V) :
    ComboPruningCondition G ℓ C P ↔ PruningCondition G ℓ (softcoreBound G P) C P := by
  rw [comboPruningCondition_iff]
  constructor
  · rintro (hsize | hsoft)
    · have hle : softcoreBound G P ≤ sizeBound P := by
        rw [softcoreBound_eq, sizeBound_eq]
        simpa [Fintype.card_coe] using softcore_le_card (G.induce (P : Set V))
      exact hsize.antitone hle
    · exact hsoft
  · exact Or.inr

/-- On any search tree, `pruneSearchTree` with `combo` produces the exact same pruned search
tree as `pruneSearchTree` with `softcore` (`main.tex:698`). -/
theorem pruneSearchTree_combo_eq_softcore (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ)
    (t : SearchTree V) :
    pruneSearchTree (ComboPruningCondition G ℓ) t =
      pruneSearchTree (fun C P ↦ PruningCondition G ℓ (softcoreBound G P) C P) t :=
  pruneSearchTree_congr (comboPruningCondition_iff_softcore G ℓ) t

/-- Stronger pruning tests visit at most as many search-tree nodes on every valid Algorithm 1
tree `t`: if `prune₁ C P → prune₂ C P` on all nonempty `P`, then
`(pruneSearchTree prune₂ t).nodeCount ≤ (pruneSearchTree prune₁ t).nodeCount`. -/
theorem nodeCount_pruneSearchTree_le_of_imp {G : SimpleGraph V} [DecidableRel G.Adj]
    {prune₁ prune₂ : Finset V → Finset V → Prop}
    [∀ C P, Decidable (prune₁ C P)] [∀ C P, Decidable (prune₂ C P)]
    (himp : ∀ C P, P.Nonempty → prune₁ C P → prune₂ C P)
    {t : SearchTree V} (ht : IsTomitaTree G t) :
    (pruneSearchTree prune₂ t).nodeCount ≤ (pruneSearchTree prune₁ t).nodeCount := by
  induction ht with
  | leaf C X =>
    rw [pruneSearchTree_node, pruneSearchTree_node]
    split_ifs <;> simp [SearchTree.nodeCount_node]
  | branch C P X hP _ _ vs _ _ cs hlen _ _ ih =>
    rw [pruneSearchTree_node, pruneSearchTree_node]
    by_cases h1 : prune₁ C P
    · have h2 : prune₂ C P := himp C P hP h1
      simp [h1, h2]
    · by_cases h2 : prune₂ C P
      · simp only [h1, h2, ↓reduceIte, SearchTree.nodeCount_node, List.map_nil, List.sum_nil,
          add_zero]
        omega
      · simp only [h1, h2, ↓reduceIte, SearchTree.nodeCount_node]
        refine Nat.add_le_add_left ?_ 1
        rw [List.map_map, List.map_map]
        have hsum : ∀ l : List (SearchTree V),
            (∀ (i : ℕ) (hi : i < l.length),
              (pruneSearchTree prune₂ l[i]).nodeCount ≤
                (pruneSearchTree prune₁ l[i]).nodeCount) →
            (l.map (SearchTree.nodeCount ∘ pruneSearchTree prune₂)).sum ≤
              (l.map (SearchTree.nodeCount ∘ pruneSearchTree prune₁)).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons c rest ih_rest =>
            simp only [List.map_cons, List.sum_cons, Function.comp_apply]
            have hhead : (pruneSearchTree prune₂ c).nodeCount ≤
                (pruneSearchTree prune₁ c).nodeCount := hl 0 (by simp)
            have htail :
                (rest.map (SearchTree.nodeCount ∘ pruneSearchTree prune₂)).sum ≤
                  (rest.map (SearchTree.nodeCount ∘ pruneSearchTree prune₁)).sum :=
              ih_rest fun i hi ↦ hl (i + 1) (by simpa using Nat.succ_lt_succ hi)
            exact Nat.add_le_add hhead htail
        exact hsum cs fun i hi ↦ ih i (hlen ▸ hi)

/-- Full recursive-call comparison across all four heuristics, `combo`, and exact $\omega$
pruning on any valid Algorithm 1 tree `t` (`main.tex:445-456, 698`). -/
theorem nodeCount_pruneSearchTree_hierarchy {G : SimpleGraph V} [DecidableRel G.Adj]
    (ℓ : ℕ) {t : SearchTree V} (ht : IsTomitaTree G t) :
    let nOmega :=
      (pruneSearchTree (fun C P ↦ PruningCondition G ℓ (inducedCliqueNum G P) C P) t).nodeCount
    let nDeg :=
      (pruneSearchTree (fun C P ↦ PruningCondition G ℓ (degeneracyBound G P) C P) t).nodeCount
    let nSoft :=
      (pruneSearchTree (fun C P ↦ PruningCondition G ℓ (softcoreBound G P) C P) t).nodeCount
    let nCombo :=
      (pruneSearchTree (ComboPruningCondition G ℓ) t).nodeCount
    let nMaxDeg :=
      (pruneSearchTree (fun C P ↦ PruningCondition G ℓ (degreeBound G P) C P) t).nodeCount
    let nSize :=
      (pruneSearchTree (fun C P ↦ PruningCondition G ℓ (sizeBound P) C P) t).nodeCount
    nOmega ≤ nDeg ∧ nDeg ≤ nSoft ∧ nSoft = nCombo ∧ nCombo ≤ nMaxDeg ∧
      nMaxDeg ≤ nSize ∧ nSize ≤ t.nodeCount := by
  classical
  have hcombo :
      (pruneSearchTree (ComboPruningCondition G ℓ) t).nodeCount =
        (pruneSearchTree (fun C P ↦ PruningCondition G ℓ (softcoreBound G P) C P) t).nodeCount :=
    congrArg SearchTree.nodeCount (pruneSearchTree_combo_eq_softcore G ℓ t)
  refine ⟨?_, ?_, hcombo.symm, ?_, ?_, nodeCount_pruneSearchTree_le _ t⟩
  · exact nodeCount_pruneSearchTree_le_of_imp
      (fun C P hP ↦ (pruning_power_hierarchy G ℓ C hP).2.2.2) ht
  · exact nodeCount_pruneSearchTree_le_of_imp
      (fun C P hP ↦ (pruning_power_hierarchy G ℓ C hP).2.2.1) ht
  · rw [hcombo]
    exact nodeCount_pruneSearchTree_le_of_imp
      (fun C P hP ↦ (pruning_power_hierarchy G ℓ C hP).2.1) ht
  · exact nodeCount_pruneSearchTree_le_of_imp
      (fun C P hP ↦ (pruning_power_hierarchy G ℓ C hP).1) ht

/-- The list of `ℓ`-isolated cliques enumerated by pruning a search tree `t` with predicate
`prune` and filtering yielded leaves by `IsLIsolated G ℓ`. -/
def prunedIsolatedCliques (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ)
    (prune : Finset V → Finset V → Prop) [∀ C P, Decidable (prune C P)]
    (t : SearchTree V) : List (Finset V) :=
  (pruneSearchTree prune t).enumeratedCliques.filter fun C ↦ decide (IsLIsolated G ℓ C)

private lemma mem_pruned_enumeratedCliques_of_mem_of_sound {G : SimpleGraph V}
    [DecidableRel G.Adj] {ℓ : ℕ}
    {prune : Finset V → Finset V → Prop} [∀ C P, Decidable (prune C P)]
    {t : SearchTree V} (ht : IsTomitaTree G t)
    (hsound : ∀ r : SearchTree V, IsSubtree r t → prune r.rootC r.rootP →
      ∀ M ∈ r.enumeratedCliques, ¬ IsLIsolated G ℓ M)
    {M : Finset V} (hM : M ∈ t.enumeratedCliques) (hMiso : IsLIsolated G ℓ M) :
    M ∈ (pruneSearchTree prune t).enumeratedCliques := by
  induction ht with
  | leaf C X =>
    rw [pruneSearchTree_node]
    split_ifs <;> exact hM
  | branch C P X hP _ _ vs _ _ cs hlen _ _ ih =>
    rw [pruneSearchTree_node]
    by_cases hpr : prune C P
    · exfalso
      have hpr' : prune (SearchTree.node C P X cs).rootC (SearchTree.node C P X cs).rootP := by
        simpa [SearchTree.rootC_node, SearchTree.rootP_node] using hpr
      exact hsound (.node C P X cs) (IsSubtree.refl _) hpr' M hM hMiso
    · simp only [hpr, ↓reduceIte, SearchTree.enumeratedCliques_node, hP, not_true_eq_false,
        false_and, List.mem_flatMap] at hM ⊢
      obtain ⟨c, hc, hMc⟩ := hM
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hi' : i < vs.length := hlen ▸ hi
      have hc' : cs[i] ∈ (SearchTree.node C P X cs).children := by
        simp [SearchTree.children_node]
      refine ⟨pruneSearchTree prune cs[i], List.mem_map_of_mem hc, ?_⟩
      refine ih i hi' (fun r hrc hrp ↦ hsound r (IsSubtree.child hc' hrc) hrp) hMc

/-- End-to-end exactness of pruned Algorithm 1 (`main.tex:366, 461-472`): for any valid
Algorithm 1 search tree `t` and any sound clique-number upper bound `bound` (including `size`,
`degree`, `softcore`, `degeneracy`, and exact `ω`), pruning with `PruningCondition` yields a
duplicate-free list containing precisely the `ℓ`-isolated maximal cliques of `G`. -/
theorem prunedIsolatedCliques_correct {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    {bound : Finset V → ℕ} (hbound : ∀ P : Finset V, inducedCliqueNum G P ≤ bound P)
    {t : SearchTree V} (ht : IsTomitaRootTree G t) :
    let prune : Finset V → Finset V → Prop := fun C P ↦ PruningCondition G ℓ (bound P) C P
    (prunedIsolatedCliques G ℓ prune t).Nodup ∧
    ∀ M : Finset V, M ∈ prunedIsolatedCliques G ℓ prune t ↔ IsLIsolatedMaximalClique G ℓ M := by
  intro prune
  have hcorr := ht.correct
  have hsub : List.Sublist (pruneSearchTree prune t).enumeratedCliques t.enumeratedCliques :=
    pruned_enumeratedCliques_sublist prune t
  refine ⟨(hcorr.1.sublist hsub).filter _, fun M ↦ ?_⟩
  rw [prunedIsolatedCliques, List.mem_filter, decide_eq_true_iff, isLIsolatedMaximalClique_iff]
  constructor
  · rintro ⟨hMpr, hMiso⟩
    exact ⟨(hcorr.2 M).mp (hsub.subset hMpr), hMiso⟩
  · rintro ⟨hMmax, hMiso⟩
    refine ⟨?_, hMiso⟩
    refine mem_pruned_enumeratedCliques_of_mem_of_sound
      ((isTomitaRootTree_iff G t).mp ht).2.2.2 ?_ ((hcorr.2 M).mpr hMmax) hMiso
    intro r hr hpr
    exact pruning_avg_enumeratedCliques ht hr rfl rfl (hbound r.rootP) hpr

/-- End-to-end exactness of pruned Algorithm 1 with the `combo` (`size` + `softcore`)
heuristic (`main.tex:481`). -/
theorem prunedIsolatedCliques_combo_correct {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    {t : SearchTree V} (ht : IsTomitaRootTree G t) :
    (prunedIsolatedCliques G ℓ (ComboPruningCondition G ℓ) t).Nodup ∧
    ∀ M : Finset V, M ∈ prunedIsolatedCliques G ℓ (ComboPruningCondition G ℓ) t ↔
      IsLIsolatedMaximalClique G ℓ M := by
  have hEq :
      prunedIsolatedCliques G ℓ (ComboPruningCondition G ℓ) t =
        prunedIsolatedCliques G ℓ
          (fun C P ↦ PruningCondition G ℓ (softcoreBound G P) C P) t := by
    rw [prunedIsolatedCliques, prunedIsolatedCliques, pruneSearchTree_combo_eq_softcore]
  rw [hEq]
  exact prunedIsolatedCliques_correct (inducedCliqueNum_le_softcoreBound G) ht

end HeuristicsAndHierarchy

section Witnesses

/-- The 4-vertex diamond graph from the Figure 1 running example (`fig:tomita`,
`main.tex:358`): vertices `0, 1, 2, 3` (corresponding to $v_1, v_2, v_3, v_4$) with all edges
except `{0, 3}`. -/
@[expose] def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hbad ↦
    h.2 (by rcases hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `diamondGraph`. -/
instance instDecidableRelDiamondGraph : DecidableRel diamondGraph.Adj :=
  fun u v ↦
    inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))))

/-- Running-example witness (`fig:tomita`, `main.tex:358`): Algorithm 1 on `diamondGraph`
enumerates the two maximal cliques `{0, 1, 2}` and `{1, 2, 3}` with no duplicates, and both
are `1`-isolated maximal cliques (each having external degree `2 < 1 * 3`). -/
theorem diamondGraph_tomita_witness :
    let t := tomitaRootTree diamondGraph
    IsTomitaRootTree diamondGraph t ∧
    t.enumeratedCliques.Nodup ∧
    t.enumeratedCliques.toFinset = {{0, 1, 2}, {1, 2, 3}} ∧
    IsLIsolatedMaximalClique diamondGraph 1 {0, 1, 2} ∧
    IsLIsolatedMaximalClique diamondGraph 1 {1, 2, 3} := by
  have hroot : IsTomitaRootTree diamondGraph (tomitaRootTree diamondGraph) :=
    isTomitaRootTree_tomitaRootTree diamondGraph
  have hcorr := hroot.correct
  have hclq1 : IsMaximalClique diamondGraph {0, 1, 2} := by
    rw [isMaximalClique_iff_commonNeighbors_eq_empty]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact (hxy rfl).elim | decide
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [mem_commonNeighbors_iff] at hv
      fin_cases v
      · exact (by decide : ¬ diamondGraph.Adj 0 0) (hv 0 (by decide))
      · exact (by decide : ¬ diamondGraph.Adj 1 1) (hv 1 (by decide))
      · exact (by decide : ¬ diamondGraph.Adj 2 2) (hv 2 (by decide))
      · exact (by decide : ¬ diamondGraph.Adj 0 3) (hv 0 (by decide))
  have hclq2 : IsMaximalClique diamondGraph {1, 2, 3} := by
    rw [isMaximalClique_iff_commonNeighbors_eq_empty]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact (hxy rfl).elim | decide
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [mem_commonNeighbors_iff] at hv
      fin_cases v
      · exact (by decide : ¬ diamondGraph.Adj 3 0) (hv 3 (by decide))
      · exact (by decide : ¬ diamondGraph.Adj 1 1) (hv 1 (by decide))
      · exact (by decide : ¬ diamondGraph.Adj 2 2) (hv 2 (by decide))
      · exact (by decide : ¬ diamondGraph.Adj 3 3) (hv 3 (by decide))
  have hfin : (tomitaRootTree diamondGraph).enumeratedCliques.toFinset =
      {{0, 1, 2}, {1, 2, 3}} := by
    ext M
    rw [List.mem_toFinset, hcorr.2 M, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hM
      have hMclq : diamondGraph.IsClique (M : Set (Fin 4)) := (isMaximalClique_iff.mp hM).1
      have h03 : ¬ (0 ∈ M ∧ 3 ∈ M) := by
        rintro ⟨h0, h3⟩
        exact (by decide : ¬ diamondGraph.Adj 0 3) (hMclq h0 h3 (by decide))
      by_cases h0 : 0 ∈ M
      · left
        have h3 : 3 ∉ M := fun h3 ↦ h03 ⟨h0, h3⟩
        have hsub : M ⊆ {0, 1, 2} := by
          intro v hv
          fin_cases v <;> simp_all
        refine Finset.Subset.antisymm hsub fun v hv ↦ ?_
        by_contra hvM
        obtain ⟨u, huM, hnadj⟩ := (isMaximalClique_iff.mp hM).2 v hvM
        have huSub : u ∈ ({0, 1, 2} : Finset (Fin 4)) := hsub huM
        exact hnadj ((isMaximalClique_iff.mp hclq1).1 hv huSub fun h ↦ hvM (h ▸ huM))
      · right
        have hsub : M ⊆ {1, 2, 3} := by
          intro v hv
          fin_cases v <;> simp_all
        refine Finset.Subset.antisymm hsub fun v hv ↦ ?_
        by_contra hvM
        obtain ⟨u, huM, hnadj⟩ := (isMaximalClique_iff.mp hM).2 v hvM
        have huSub : u ∈ ({1, 2, 3} : Finset (Fin 4)) := hsub huM
        exact hnadj ((isMaximalClique_iff.mp hclq2).1 hv huSub fun h ↦ hvM (h ▸ huM))
    · rintro (rfl | rfl)
      · exact hclq1
      · exact hclq2
  have hiso1 : IsLIsolated diamondGraph 1 {0, 1, 2} := by
    rw [isLIsolated_iff, externalDegree_eq_sum]
    have hsum :
        ∑ v ∈ ({0, 1, 2} : Finset (Fin 4)), externalDegreeAt diamondGraph v {0, 1, 2} =
          ∑ v ∈ ({0, 1, 2} : Finset (Fin 4)), #(diamondGraph.neighborFinset v \ {0, 1, 2}) :=
      Finset.sum_congr rfl fun v _ ↦ externalDegreeAt_eq_card_sdiff _ _ _
    rw [hsum]
    decide
  have hiso2 : IsLIsolated diamondGraph 1 {1, 2, 3} := by
    rw [isLIsolated_iff, externalDegree_eq_sum]
    have hsum :
        ∑ v ∈ ({1, 2, 3} : Finset (Fin 4)), externalDegreeAt diamondGraph v {1, 2, 3} =
          ∑ v ∈ ({1, 2, 3} : Finset (Fin 4)), #(diamondGraph.neighborFinset v \ {1, 2, 3}) :=
      Finset.sum_congr rfl fun v _ ↦ externalDegreeAt_eq_card_sdiff _ _ _
    rw [hsum]
    decide
  exact ⟨hroot, hcorr.1, hfin,
    (isLIsolatedMaximalClique_iff _ _ _).mpr ⟨hclq1, hiso1⟩,
    (isLIsolatedMaximalClique_iff _ _ _).mpr ⟨hclq2, hiso2⟩⟩

/-- Boolean adjacency predicate for the 6-vertex pruning witness graph. -/
@[expose] def pruningWitnessAdjBool (u v : Fin 6) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 1 && b == 2) ||
  (a == 2 && b == 3) || (a == 3 && b == 4) || (a == 3 && b == 5) ||
  (a == 1 && b == 4)

/-- Concrete 6-vertex graph separating pruning heuristics and witnessing joint non-vacuity of
Lemma 1, Lemma 2, and Theorem 3: triangle `{0, 1, 2}` plus edges `{2, 3}`, `{3, 4}`, `{3, 5}`,
and `{1, 4}`. -/
@[expose] def pruningWitnessGraph : SimpleGraph (Fin 6) where
  Adj u v := pruningWitnessAdjBool u v = true
  symm := ⟨fun u v h ↦ by
    revert h
    fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u h ↦ by
    revert h
    fin_cases u <;> decide⟩

/-- Decidable adjacency instance for `pruningWitnessGraph`. -/
instance instDecidableRelPruningWitnessGraph : DecidableRel pruningWitnessGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (pruningWitnessAdjBool u v = true))

/-- Joint non-vacuity witness for Lemma 1 (`pruning_preliminary`), Lemma 2 (`pruning_omega`),
Theorem 3 (`pruning_avg`), and the heuristic hierarchy on `pruningWitnessGraph` with `ℓ = 1`:
there exists a genuine internal node `r` of `tomitaRootTree pruningWitnessGraph` with nonempty
`C = {3}` and `P = {2, 4, 5}` where `degree`/`softcore`/`degeneracy`/`ω` all trigger pruning
while `size` does not, and the graph simultaneously possesses a genuine `1`-isolated maximal
clique `{0, 1, 2}` enumerated by the pruned algorithm. -/
theorem pruning_joint_nonvacuity_witness :
    let G := pruningWitnessGraph
    let t := tomitaRootTree G
    ∃ r : SearchTree (Fin 6),
      IsTomitaRootTree G t ∧
      IsSubtree r t ∧
      r.rootC = {3} ∧
      r.rootP = {2, 4, 5} ∧
      PruningCondition G 1 (degreeBound G r.rootP) r.rootC r.rootP ∧
      PruningCondition G 1 (softcoreBound G r.rootP) r.rootC r.rootP ∧
      PruningCondition G 1 (degeneracyBound G r.rootP) r.rootC r.rootP ∧
      PruningCondition G 1 (inducedCliqueNum G r.rootP) r.rootC r.rootP ∧
      ¬ PruningCondition G 1 (sizeBound r.rootP) r.rootC r.rootP ∧
      IsLIsolatedMaximalClique G 1 {0, 1, 2} := by
  let G := pruningWitnessGraph
  let t := tomitaRootTree G
  have hroot : IsTomitaRootTree G t := isTomitaRootTree_tomitaRootTree G
  have hPX : ((Finset.univ : Finset (Fin 6)) ∪ ∅).Nonempty :=
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 6)).Nonempty).mono Finset.subset_union_left
  have hvp_eq : chooseTomitaPivot G Finset.univ ∅ hPX = 1 := by
    have hspec := (isTomitaPivot_iff G Finset.univ ∅ _).mp
      (isTomitaPivot_chooseTomitaPivot G Finset.univ ∅ hPX)
    have hmax3 : #(G.neighborFinset 1 ∩ Finset.univ) = 3 := by decide
    have hle3 : ∀ u : Fin 6, #(G.neighborFinset u ∩ Finset.univ) ≤ 3 := by
      intro u; fin_cases u <;> decide
    have h1piv : IsTomitaPivot G Finset.univ ∅ (1 : Fin 6) :=
      (isTomitaPivot_iff G Finset.univ ∅ 1).mpr
        ⟨Finset.mem_union_left ∅ (Finset.mem_univ 1), fun u _ ↦ hmax3.symm ▸ hle3 u⟩
    have hchoose_le : chooseTomitaPivot G Finset.univ ∅ hPX ≤ 1 :=
      chooseTomitaPivot_le_of_isTomitaPivot G hPX h1piv
    have hge3 : 3 ≤ #(G.neighborFinset (chooseTomitaPivot G Finset.univ ∅ hPX) ∩ Finset.univ) := by
      rw [← hmax3]
      exact hspec.2 1 (Finset.mem_union_left ∅ (Finset.mem_univ 1))
    have hne0 : chooseTomitaPivot G Finset.univ ∅ hPX ≠ 0 := by
      intro h0
      rw [h0] at hge3
      have hdeg0 : #(G.neighborFinset 0 ∩ Finset.univ) = 2 := by decide
      omega
    revert hne0 hchoose_le
    generalize chooseTomitaPivot G Finset.univ ∅ hPX = vp
    intro hne0 hchoose_le
    fin_cases vp <;> simp_all
  have hvs0 : (Finset.univ \ G.neighborFinset 1).sort (· ≤ ·) = [1, 3, 5] := by
    have hset : Finset.univ \ G.neighborFinset 1 = ({1, 3, 5} : Finset (Fin 6)) := by decide
    have hperm : ((Finset.univ \ G.neighborFinset 1).sort (· ≤ ·)).Perm [1, 3, 5] := by
      rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by decide)]
      intro x
      rw [Finset.mem_sort, hset]
      fin_cases x <;> decide
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (Finset.pairwise_sort _ _) (by decide)
  have htunfold := tomitaTree_of_nonempty G ∅ Finset.univ ∅ Finset.univ_nonempty
  let vs := (Finset.univ \ G.neighborFinset
    (chooseTomitaPivot G Finset.univ ∅ (Finset.univ_nonempty.mono Finset.subset_union_left))).sort
    (· ≤ ·)
  have hvs_eq : vs = [1, 3, 5] := by
    dsimp only [vs]
    rw [hvp_eq, hvs0]
  have h1lt : 1 < vs.length := by rw [hvs_eq]; decide
  have hvs1 : vs[1] = 3 := by
    have : vs[1]? = some 3 := by rw [hvs_eq]; rfl
    exact Option.some.inj (by simpa [List.getElem?_eq_getElem h1lt] using this)
  have htake1 : (vs.take 1).toFinset = ({1} : Finset (Fin 6)) := by
    rw [hvs_eq]
    decide
  have hch1_mem : tomitaTree G {3} {2, 4, 5} ∅ ∈ t.children := by
    have hP3 : (Finset.univ \ ({1} : Finset (Fin 6))) ∩ G.neighborFinset 3 = {2, 4, 5} := by
      decide
    have hX3 : (∅ ∪ ({1} : Finset (Fin 6))) ∩ G.neighborFinset 3 = ∅ := by decide
    have hmem_raw :
        tomitaTree G (insert vs[1] ∅)
          ((Finset.univ \ (vs.take 1).toFinset) ∩ G.neighborFinset vs[1])
          ((∅ ∪ (vs.take 1).toFinset) ∩ G.neighborFinset vs[1]) ∈ t.children := by
      rw [show t = tomitaTree G ∅ Finset.univ ∅ from tomitaRootTree_eq G, htunfold,
        SearchTree.children_node]
      exact List.mem_map.mpr ⟨⟨1, h1lt⟩, List.mem_finRange _, rfl⟩
    rw [hvs1, htake1, hP3, hX3] at hmem_raw
    simpa using hmem_raw
  let r : SearchTree (Fin 6) := tomitaTree G {3} {2, 4, 5} ∅
  have hr_sub : IsSubtree r t := IsSubtree.child hch1_mem (IsSubtree.refl r)
  have hr_roots := tomitaTree_roots G {3} {2, 4, 5} ∅
  have hrC : r.rootC = {3} := hr_roots.1
  have hrP : r.rootP = {2, 4, 5} := hr_roots.2.1
  have hPne : ({2, 4, 5} : Finset (Fin 6)).Nonempty := by decide
  have hdeg_bound : degreeBound G {2, 4, 5} = 1 := by
    rw [degreeBound_eq]
    have hbot : G.induce (({2, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) = ⊥ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      have hx' : x = 2 ∨ x = 4 ∨ x = 5 := by simpa using hx
      have hy' : y = 2 ∨ y = 4 ∨ y = 5 := by simpa using hy
      simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply,
        SimpleGraph.bot_adj, iff_false]
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> decide
    have hmax0 : (G.induce (({2, 4, 5} : Finset (Fin 6)) : Set (Fin 6))).maxDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      obtain ⟨v, hv⟩ :=
        (G.induce (({2, 4, 5} : Finset (Fin 6)) : Set (Fin 6))).exists_maximal_degree_vertex
      rw [hv, ← SimpleGraph.card_neighborFinset_eq_degree, Nat.le_zero, Finset.card_eq_zero]
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset, hbot] at hw
      exact hw
    omega
  have hpr_deg : PruningCondition G 1 (degreeBound G {2, 4, 5}) {3} {2, 4, 5} := by
    rw [hdeg_bound, pruningCondition_iff_nat, externalDegreeNeglecting_eq_sum]
    decide
  have hhier := pruning_power_hierarchy G 1 {3} hPne
  have hpr_soft : PruningCondition G 1 (softcoreBound G {2, 4, 5}) {3} {2, 4, 5} :=
    hhier.2.1 hpr_deg
  have hpr_degen : PruningCondition G 1 (degeneracyBound G {2, 4, 5}) {3} {2, 4, 5} :=
    hhier.2.2.1 hpr_soft
  have hpr_omega : PruningCondition G 1 (inducedCliqueNum G {2, 4, 5}) {3} {2, 4, 5} :=
    hhier.2.2.2 hpr_degen
  have hnot_size :
      ¬ PruningCondition G 1 (sizeBound ({2, 4, 5} : Finset (Fin 6))) {3} {2, 4, 5} := by
    rw [sizeBound_eq, pruningCondition_iff_nat, externalDegreeNeglecting_eq_sum]
    decide
  have hclq012 : IsMaximalClique G {0, 1, 2} := by
    rw [isMaximalClique_iff_commonNeighbors_eq_empty]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact (hxy rfl).elim | decide
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [mem_commonNeighbors_iff] at hv
      fin_cases v
      · exact (by decide : ¬ G.Adj 0 0) (hv 0 (by decide))
      · exact (by decide : ¬ G.Adj 1 1) (hv 1 (by decide))
      · exact (by decide : ¬ G.Adj 2 2) (hv 2 (by decide))
      · exact (by decide : ¬ G.Adj 0 3) (hv 0 (by decide))
      · exact (by decide : ¬ G.Adj 0 4) (hv 0 (by decide))
      · exact (by decide : ¬ G.Adj 0 5) (hv 0 (by decide))
  have hiso012 : IsLIsolated G 1 {0, 1, 2} := by
    rw [isLIsolated_iff, externalDegree_eq_sum]
    have hsum :
        ∑ v ∈ ({0, 1, 2} : Finset (Fin 6)), externalDegreeAt G v {0, 1, 2} =
          ∑ v ∈ ({0, 1, 2} : Finset (Fin 6)), #(G.neighborFinset v \ {0, 1, 2}) :=
      Finset.sum_congr rfl fun v _ ↦ externalDegreeAt_eq_card_sdiff _ _ _
    rw [hsum]
    decide
  refine ⟨r, hroot, hr_sub, hrC, hrP, ?_, ?_, ?_, ?_, ?_,
    (isLIsolatedMaximalClique_iff G 1 {0, 1, 2}).mpr ⟨hclq012, hiso012⟩⟩
  · rwa [hrC, hrP]
  · rwa [hrC, hrP]
  · rwa [hrC, hrP]
  · rwa [hrC, hrP]
  · rwa [hrC, hrP]

end Witnesses

end Papers.arxiv_2511_03525
