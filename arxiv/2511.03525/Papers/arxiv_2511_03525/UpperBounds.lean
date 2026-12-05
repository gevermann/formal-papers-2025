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

public import Papers.arxiv_2511_03525.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

/-!
# Clique-Number Upper Bounds and the Hierarchy of Pruning Heuristics

This module formalizes the $k$-core characterization of degeneracy, the four clique-number
upper bounds (`size`, `degree`, `softcore`, `degeneracy`), Equation (3) (`eq:upper-bounds`,
`main.tex:447`), and the 4-level complete binary tree separation example (`main.tex:449`) from
Section 3 (`sec:enumeration`) of M. D'Elia, I. Finocchi, and M. Patrignani, *Engineering
Algorithms for $\ell$-Isolated Maximal Clique Enumeration* (`arXiv:2511.03525`).

## Main definitions

* `Papers.arxiv_2511_03525.HasKCore`: existence of a nonempty $k$-core (induced subgraph of
  minimum degree at least $k$).
* `Papers.arxiv_2511_03525.completeBinaryTree4`: the 15-vertex complete binary tree on four
  levels (`main.tex:449`).

## Main results

* `Papers.arxiv_2511_03525.hasKCore_iff_le_degeneracy` and
  `Papers.arxiv_2511_03525.isGreatest_hasKCore_degeneracy`: equivalence between
  `SimpleGraph.degeneracy` and the largest $k$ for which a finite nonempty graph has a nonempty
  $k$-core (`main.tex:435`).
* `Papers.arxiv_2511_03525.upperBounds_chain`: Equation (3) (`eq:upper-bounds`):
  $$\omega(G[P]) \le \kappa(G[P]) + 1 \le \tau(G[P]) \le \Delta(G[P]) + 1 \le |P|$$
  for every nonempty vertex subset `P`.
* `Papers.arxiv_2511_03525.inducedCliqueNum_le_degeneracyBound`,
  `Papers.arxiv_2511_03525.inducedCliqueNum_le_softcoreBound`,
  `Papers.arxiv_2511_03525.inducedCliqueNum_le_degreeBound`,
  `Papers.arxiv_2511_03525.inducedCliqueNum_le_sizeBound`: unconditional upper bounds on
  $\omega(G[P])$ for arbitrary `P : Finset V`.
* `Papers.arxiv_2511_03525.completeBinaryTree4_bounds`: concrete separation witness with
  $\omega = \kappa + 1 = 2 < \tau = \Delta + 1 = 4$ and $6$ internal degree-$3$ vertices.
-/

public section

open Finset

namespace Papers.arxiv_2511_03525

section KCoreAndDegeneracy

variable {W : Type*}

/-- A finite simple graph `H` has a nonempty `k`-core if there is a nonempty vertex subset `S`
whose induced subgraph has minimum degree at least `k` (`main.tex:435`). -/
def HasKCore (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ) : Prop :=
  ∃ S : Finset W, S.Nonempty ∧ ∀ v ∈ S, k ≤ #(S.filter (H.Adj v))

/-- Unfolding characterization of `HasKCore`. -/
theorem hasKCore_iff (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ) :
    HasKCore H k ↔ ∃ S : Finset W, S.Nonempty ∧ ∀ v ∈ S, k ≤ #(S.filter (H.Adj v)) := by
  rfl

private lemma ncard_filter_adj_eq_card {H : SimpleGraph W} [DecidableRel H.Adj]
    (S : Finset W) (v : W) :
    ({w ∈ (S : Set W) | H.Adj v w}).ncard = #(S.filter (H.Adj v)) := by
  have hset :
      ({w ∈ (S : Set W) | H.Adj v w} : Set W) = ((S.filter (H.Adj v) : Finset W) : Set W) := by
    ext w
    simp
  rw [hset, Set.ncard_coe_finset]

/-- On a nonempty finite graph, `H` has a nonempty `k`-core if and only if
`k ≤ H.degeneracy` (`main.tex:435`). -/
theorem hasKCore_iff_le_degeneracy [Finite W] [Nonempty W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {k : ℕ} :
    HasKCore H k ↔ k ≤ H.degeneracy := by
  have : Fintype W := Fintype.ofFinite W
  constructor
  · rintro ⟨S, hSne, hmin⟩
    obtain ⟨v, hvS, hvle⟩ :=
      H.isSubgraphDegenerate_degeneracy_of_finite (S : Set W) S.finite_toSet hSne
    rw [ncard_filter_adj_eq_card] at hvle
    exact (hmin v hvS).trans hvle
  · intro hk
    cases k with
    | zero =>
      exact ⟨Finset.univ, Finset.univ_nonempty, fun _ _ ↦ Nat.zero_le _⟩
    | succ d =>
      have hnotle : ¬ H.degeneracy ≤ d := by omega
      have hnotdeg : ¬ H.IsSubgraphDegenerate d :=
        mt SimpleGraph.degeneracy_le_iff_of_finite.mpr hnotle
      rw [SimpleGraph.isSubgraphDegenerate_iff] at hnotdeg
      push Not at hnotdeg
      obtain ⟨S, hSfin, hSne, hgt⟩ := hnotdeg
      let F : Finset W := hSfin.toFinset
      refine ⟨F, ?_, fun v hv ↦ ?_⟩
      · obtain ⟨x, hx⟩ := hSne
        exact ⟨x, hSfin.mem_toFinset.mpr hx⟩
      · have hvS : v ∈ S := hSfin.mem_toFinset.mp hv
        have hlt := hgt v hvS
        have hcoe : (F : Set W) = S := hSfin.coe_toFinset
        rw [← hcoe, ncard_filter_adj_eq_card] at hlt
        exact Nat.succ_le_of_lt hlt

/-- The degeneracy `H.degeneracy` is the greatest `k : ℕ` for which `H` has a nonempty
`k`-core (`main.tex:435`). -/
theorem isGreatest_hasKCore_degeneracy [Finite W] [Nonempty W] (H : SimpleGraph W)
    [DecidableRel H.Adj] :
    IsGreatest {k : ℕ | HasKCore H k} H.degeneracy := by
  refine ⟨(hasKCore_iff_le_degeneracy H).mpr le_rfl, fun k hk ↦ ?_⟩
  exact (hasKCore_iff_le_degeneracy H).mp hk

end KCoreAndDegeneracy

section GraphBounds

variable {W : Type*}

/-- Every finite simple graph satisfies $\omega(H) \le \kappa(H) + 1$ (`main.tex:447, 449`). -/
theorem cliqueNum_le_degeneracy_add_one [Finite W] (H : SimpleGraph W) :
    H.cliqueNum ≤ H.degeneracy + 1 := by
  classical
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨K, hK⟩ := H.maximumClique_exists
  have hcard : #K = H.cliqueNum := H.maximumClique_card_eq_cliqueNum K hK
  cases hKemp : K.eq_empty_or_nonempty with
  | inl hemp =>
    rw [← hcard, hemp, Finset.card_empty]
    exact Nat.zero_le _
  | inr hne =>
    have : Nonempty W := ⟨hne.choose⟩
    have hcore : HasKCore H (#K - 1) := by
      refine ⟨K, hne, fun v hv ↦ ?_⟩
      have hsub : K.erase v ⊆ K.filter (H.Adj v) := by
        intro u hu
        rcases Finset.mem_erase.mp hu with ⟨huv, huK⟩
        exact Finset.mem_filter.mpr ⟨huK, hK.isClique hv huK huv.symm⟩
      calc #K - 1 = #(K.erase v) := (Finset.card_erase_of_mem hv).symm
        _ ≤ #(K.filter (H.Adj v)) := Finset.card_le_card hsub
    have hle : #K - 1 ≤ H.degeneracy := (hasKCore_iff_le_degeneracy H).mp hcore
    have hpos : 0 < #K := hne.card_pos
    omega

/-- Every nonempty finite simple graph satisfies $\kappa(H) + 1 \le \tau(H)$
(`main.tex:447, 449`). -/
theorem degeneracy_add_one_le_softcore [Fintype W] [Nonempty W] (H : SimpleGraph W)
    [DecidableRel H.Adj] :
    H.degeneracy + 1 ≤ softcore H := by
  classical
  obtain ⟨S, ⟨v₀, hv₀⟩, hmin⟩ := (hasKCore_iff_le_degeneracy H).mpr le_rfl
  have hS_card : H.degeneracy + 1 ≤ #S := by
    have hsub : S.filter (H.Adj v₀) ⊆ S.erase v₀ := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huS, hadj⟩
      exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hadj).symm, huS⟩
    have h1 : H.degeneracy ≤ #(S.erase v₀) := (hmin v₀ hv₀).trans (Finset.card_le_card hsub)
    rw [Finset.card_erase_of_mem hv₀] at h1
    have hpos : 0 < #S := Finset.card_pos.mpr ⟨v₀, hv₀⟩
    omega
  rw [le_softcore_iff]
  have hsub : S ⊆ Finset.univ.filter fun v : W ↦ (H.degeneracy + 1) - 1 ≤ H.degree v := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    rw [Nat.add_sub_cancel, ← H.card_neighborFinset_eq_degree]
    have hnbr : S.filter (H.Adj v) ⊆ H.neighborFinset v := by
      intro u hu
      exact (SimpleGraph.mem_neighborFinset H v u).mpr (Finset.mem_filter.mp hu).2
    exact (hmin v hv).trans (Finset.card_le_card hnbr)
  exact hS_card.trans (Finset.card_le_card hsub)

/-- Every finite simple graph satisfies $\tau(H) \le \Delta(H) + 1$ (`main.tex:447, 449`). -/
theorem softcore_le_maxDegree_add_one [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    softcore H ≤ H.maxDegree + 1 := by
  cases hτ : softcore H with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hmem := (le_softcore_iff H).mp (le_of_eq hτ.symm)
    have hpos : 0 < #(Finset.univ.filter fun v : W ↦ (k + 1) - 1 ≤ H.degree v) := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have hdeg : k ≤ H.degree v := by
      simpa using (Finset.mem_filter.mp hv).2
    have hmax : H.degree v ≤ H.maxDegree := H.degree_le_maxDegree v
    omega

end GraphBounds

section InducedUpperBounds

variable {V : Type*}

/-- Unconditional upper bound $\omega(G[P]) \le \kappa(G[P]) + 1$ (`main.tex:435, 447`). -/
theorem inducedCliqueNum_le_degeneracyBound (G : SimpleGraph V) (P : Finset V) :
    inducedCliqueNum G P ≤ degeneracyBound G P := by
  rw [inducedCliqueNum_eq, degeneracyBound_eq]
  exact cliqueNum_le_degeneracy_add_one (G.induce (P : Set V))

/-- Unconditional upper bound $\omega(G[P]) \le \tau(G[P])$ (`main.tex:434, 447`). -/
theorem inducedCliqueNum_le_softcoreBound (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) :
    inducedCliqueNum G P ≤ softcoreBound G P := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · rw [inducedCliqueNum_eq]
    have : IsEmpty ({x : V // x ∈ ((∅ : Finset V) : Set V)}) :=
      ⟨fun x ↦ Finset.notMem_empty x.1 x.2⟩
    simp
  · have : Nonempty ({x : V // x ∈ (P : Set V)}) := ⟨⟨hP.choose, hP.choose_spec⟩⟩
    have h1 := inducedCliqueNum_le_degeneracyBound G P
    rw [degeneracyBound_eq] at h1
    rw [softcoreBound_eq]
    exact h1.trans (degeneracy_add_one_le_softcore (G.induce (P : Set V)))

/-- Unconditional upper bound $\omega(G[P]) \le \Delta(G[P]) + 1$ (`main.tex:433, 447`). -/
theorem inducedCliqueNum_le_degreeBound (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) :
    inducedCliqueNum G P ≤ degreeBound G P := by
  have h1 := inducedCliqueNum_le_softcoreBound G P
  rw [softcoreBound_eq] at h1
  rw [degreeBound_eq]
  exact h1.trans (softcore_le_maxDegree_add_one (G.induce (P : Set V)))

/-- Unconditional upper bound $\omega(G[P]) \le |P|$ (`main.tex:432, 447`). -/
theorem inducedCliqueNum_le_sizeBound (G : SimpleGraph V) (P : Finset V) :
    inducedCliqueNum G P ≤ sizeBound P := by
  rw [inducedCliqueNum_eq, sizeBound_eq]
  simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using
    (G.induce (P : Set V)).cliqueNum_le_natCard

/-- Equation (3) (`eq:upper-bounds`, `main.tex:447`): for any nonempty perspective set `P`,
$$\omega(G[P]) \le \kappa(G[P]) + 1 \le \tau(G[P]) \le \Delta(G[P]) + 1 \le |P|.$$ -/
theorem upperBounds_chain (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finset V} (hP : P.Nonempty) :
    inducedCliqueNum G P ≤ degeneracyBound G P ∧
    degeneracyBound G P ≤ softcoreBound G P ∧
    softcoreBound G P ≤ degreeBound G P ∧
    degreeBound G P ≤ sizeBound P := by
  have : Nonempty ({x : V // x ∈ (P : Set V)}) := ⟨⟨hP.choose, hP.choose_spec⟩⟩
  refine ⟨inducedCliqueNum_le_degeneracyBound G P, ?_, ?_, ?_⟩
  · rw [degeneracyBound_eq, softcoreBound_eq]
    exact degeneracy_add_one_le_softcore (G.induce (P : Set V))
  · rw [softcoreBound_eq, degreeBound_eq]
    exact softcore_le_maxDegree_add_one (G.induce (P : Set V))
  · rw [degreeBound_eq, sizeBound_eq]
    simpa [Fintype.card_coe] using
      Nat.succ_le_of_lt (G.induce (P : Set V)).maxDegree_lt_card_verts

end InducedUpperBounds

section BinaryTreeExample

/-- The complete binary tree on four levels ($15$ vertices, heap-indexed on `Fin 15`),
cited in `main.tex:449` to separate $\kappa + 1 = 2$ from $\tau = 4$. -/
@[expose] def completeBinaryTree4 : SimpleGraph (Fin 15) where
  Adj u v :=
    u.val = 2 * v.val + 1 ∨ u.val = 2 * v.val + 2 ∨
    v.val = 2 * u.val + 1 ∨ v.val = 2 * u.val + 2
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | h | h | h <;> omega⟩

/-- Decidable adjacency instance for `completeBinaryTree4`. -/
instance instDecidableRelCompleteBinaryTree4 :
    DecidableRel completeBinaryTree4.Adj :=
  fun u v ↦
    inferInstanceAs (Decidable (
      u.val = 2 * v.val + 1 ∨ u.val = 2 * v.val + 2 ∨
      v.val = 2 * u.val + 1 ∨ v.val = 2 * u.val + 2))

/-- Separation example from `main.tex:449`: the complete binary tree on four levels is acyclic,
has $\omega = \kappa + 1 = 2$, $\tau = \Delta + 1 = 4$, and attains maximum degree $3$ on
precisely the $6$ vertices of its two internal layers. -/
theorem completeBinaryTree4_bounds :
    completeBinaryTree4.IsAcyclic ∧
    completeBinaryTree4.cliqueNum = 2 ∧
    completeBinaryTree4.degeneracy + 1 = 2 ∧
    softcore completeBinaryTree4 = 4 ∧
    completeBinaryTree4.maxDegree + 1 = 4 ∧
    #(Finset.univ.filter fun v : Fin 15 ↦ completeBinaryTree4.degree v = 3) = 6 := by
  have hord : completeBinaryTree4.IsDegeneracyOrdering 1 (Equiv.refl (Fin 15)) := by
    rw [SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]
    intro i
    fin_cases i <;> decide
  have hdeg1 : completeBinaryTree4.IsDegenerate 1 :=
    SimpleGraph.isDegenerate_iff_exists_equiv_fin.mpr ⟨15, Equiv.refl (Fin 15), hord⟩
  have hacyc : completeBinaryTree4.IsAcyclic :=
    SimpleGraph.isDegenerate_one_iff_isAcyclic.mp hdeg1
  have hne_bot : completeBinaryTree4 ≠ ⊥ := by
    intro hbot
    have hadj : completeBinaryTree4.Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj
  have hdeg_le : completeBinaryTree4.degeneracy ≤ 1 := hacyc.degeneracy_le_one
  have hdeg_ne : completeBinaryTree4.degeneracy ≠ 0 :=
    mt SimpleGraph.degeneracy_eq_zero_iff_of_finite.mp hne_bot
  have hdeg_eq : completeBinaryTree4.degeneracy = 1 := by omega
  have hclq_ge : 2 ≤ completeBinaryTree4.cliqueNum := by
    have hclq : completeBinaryTree4.IsClique (({0, 1} : Finset (Fin 15)) : Set (Fin 15)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · decide
      · decide
      · exact (hxy rfl).elim
    simpa using hclq.card_le_cliqueNum
  have hclq_le : completeBinaryTree4.cliqueNum ≤ 2 := by
    simpa [hdeg_eq] using cliqueNum_le_degeneracy_add_one completeBinaryTree4
  have hclq_eq : completeBinaryTree4.cliqueNum = 2 := by omega
  have hsoft : softcore completeBinaryTree4 = 4 := by
    apply le_antisymm
    · by_contra hgt
      have h5 : 5 ≤ softcore completeBinaryTree4 := by omega
      have hcard5 := (le_softcore_iff completeBinaryTree4).mp h5
      have hzero :
          #(Finset.univ.filter fun v : Fin 15 ↦ 4 ≤ completeBinaryTree4.degree v) = 0 := by
        decide
      have hcard5' :
          5 ≤ #(Finset.univ.filter fun v : Fin 15 ↦ 4 ≤ completeBinaryTree4.degree v) := by
        simpa using hcard5
      omega
    · rw [le_softcore_iff]
      decide
  have hmaxdeg : completeBinaryTree4.maxDegree = 3 := by
    apply le_antisymm
    · obtain ⟨v, hv⟩ := completeBinaryTree4.exists_maximal_degree_vertex
      rw [hv]
      fin_cases v <;> decide
    · have h1 : completeBinaryTree4.degree 1 = 3 := by decide
      rw [← h1]
      exact completeBinaryTree4.degree_le_maxDegree 1
  have hsix : #(Finset.univ.filter fun v : Fin 15 ↦ completeBinaryTree4.degree v = 3) = 6 := by
    decide
  exact ⟨hacyc, hclq_eq, by omega, hsoft, by omega, hsix⟩

end BinaryTreeExample

end Papers.arxiv_2511_03525
