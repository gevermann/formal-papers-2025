module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import «Papers».arxiv_2507_08108.Defs

/-!
# Bipartite Matching Reduction for Central Ranking Estimation (`arXiv:2507.08108v1`)

This module formalizes the reduction of Step 1 central ranking estimation in the $L_\alpha$-Mallows
model to minimum-weight perfect bipartite matching on `completeBipartiteGraph (Fin n) (Fin n)`
under standard Lean axioms:

1. **Bijection between permutations and perfect bipartite matchings**: explicit equivalence
   `permMatchingEquiv` between `Equiv.Perm (Fin n)` and perfect matchings
   `{M : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph // M.IsPerfectMatching}` via
   `permToMatching` and `matchingToPerm`, together with left-saturation characterization
   `isPerfectMatching_of_isMatching_left_subset`.
2. **Minimum-weight perfect matching equivalence**: bipartite edge costs `bipartiteRankingCost` and
   subgraph matching cost `matchingTotalCost`, proving that minimizing the empirical $L_\alpha$
   (and in particular $L_1$) distance over $\sigma \in S_n$ is equivalent to minimizing
   `matchingTotalCost` over perfect matchings
   (`isMinOn_empiricalDist_iff_isMinOn_matchingTotalCost`,
   `isMinOn_empiricalL1Dist_iff_isMinOn_matchingTotalCost`), plus existence of minimizers.
3. **Concrete `Fin 3` benchmarks and sharpness witnesses**: non-degenerate mode dominance, explicit
   3-sample Step 1 optimal matching, and separation between `IsMatching` and `IsPerfectMatching`.

## Main declarations

* `Papers.arxiv_2507_08108.permToMatching`,
  `Papers.arxiv_2507_08108.matchingToPerm`,
  `Papers.arxiv_2507_08108.permMatchingEquiv`,
  `Papers.arxiv_2507_08108.bipartiteRankingCost`,
  `Papers.arxiv_2507_08108.matchingTotalCost`,
  `Papers.arxiv_2507_08108.matchingTotalCost_permToMatching`,
  `Papers.arxiv_2507_08108.isMinOn_empiricalDist_iff_isMinOn_matchingTotalCost`,
  `Papers.arxiv_2507_08108.isMinOn_empiricalL1Dist_iff_isMinOn_matchingTotalCost`,
  `Papers.arxiv_2507_08108.exists_isMinOn_empiricalDist`,
  `Papers.arxiv_2507_08108.exists_isMinOn_matchingTotalCost`.
* `Papers.arxiv_2507_08108.exists_mallows_nondegenerate_witness`,
  `Papers.arxiv_2507_08108.exists_step1_matching_witness_fin3`,
  `Papers.arxiv_2507_08108.exists_isMatching_not_isPerfectMatching_fin3`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`:

* `text/mle.tex` (`\label{eq:opt-sigma}`, `\label{prop:update-sigma-matching}`, lines 35–59):
  Step 1 central ranking optimization and reduction to minimum-weight perfect bipartite matching.
* `text/appendix.tex` (proof of `\label{prop:update-sigma-matching}`, lines 141–171).
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators
open Finset

/-! ### 1. Bijection Between Permutations and Perfect Bipartite Matchings -/

/-- Spanning subgraph of `completeBipartiteGraph (Fin n) (Fin n)` matching each left vertex
`Sum.inl i` to `Sum.inr (σ i)`. -/
def permToMatching (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (completeBipartiteGraph (Fin n) (Fin n)).Subgraph where
  verts := Set.univ
  Adj u v := (∃ i, u = Sum.inl i ∧ v = Sum.inr (σ i)) ∨
    (∃ i, u = Sum.inr (σ i) ∧ v = Sum.inl i)
  adj_sub := by
    rintro u v (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩) <;> simp
  edge_vert := fun {v _} _ ↦ Set.mem_univ v
  symm := ⟨by
    rintro u v (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · exact Or.inr ⟨i, rfl, rfl⟩
    · exact Or.inl ⟨i, rfl, rfl⟩⟩

@[simp]
theorem permToMatching_verts (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permToMatching n σ).verts = Set.univ :=
  rfl

@[simp, grind =]
theorem permToMatching_adj_inl_inr (n : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (permToMatching n σ).Adj (Sum.inl i) (Sum.inr j) ↔ σ i = j := by
  simp [permToMatching, eq_comm]

@[simp, grind =]
theorem permToMatching_adj_inr_inl (n : ℕ) (σ : Equiv.Perm (Fin n)) (j i : Fin n) :
    (permToMatching n σ).Adj (Sum.inr j) (Sum.inl i) ↔ σ i = j := by
  simp [permToMatching, eq_comm]

@[simp]
theorem permToMatching_adj_inl_inl (n : ℕ) (σ : Equiv.Perm (Fin n)) (i i' : Fin n) :
    ¬(permToMatching n σ).Adj (Sum.inl i) (Sum.inl i') := by
  simp [permToMatching]

@[simp]
theorem permToMatching_adj_inr_inr (n : ℕ) (σ : Equiv.Perm (Fin n)) (j j' : Fin n) :
    ¬(permToMatching n σ).Adj (Sum.inr j) (Sum.inr j') := by
  simp [permToMatching]

/-- For every $\sigma \in S_n$, `permToMatching n σ` is a matching in
`completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem permToMatching_isMatching (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permToMatching n σ).IsMatching := by
  intro v _
  rcases v with i | j
  · refine ⟨Sum.inr (σ i), (permToMatching_adj_inl_inr n σ i (σ i)).mpr rfl, ?_⟩
    rintro (i' | j') hw
    · exact ((permToMatching_adj_inl_inl n σ i i') hw).elim
    · rw [(permToMatching_adj_inl_inr n σ i j').mp hw]
  · refine ⟨Sum.inl (σ⁻¹ j), (permToMatching_adj_inr_inl n σ j (σ⁻¹ j)).mpr (by simp), ?_⟩
    rintro (i' | j') hw
    · have hi' : σ i' = j := (permToMatching_adj_inr_inl n σ j i').mp hw
      simp [← hi']
    · exact ((permToMatching_adj_inr_inr n σ j j') hw).elim

/-- For every $\sigma \in S_n$, `permToMatching n σ` is a perfect matching in
`completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem permToMatching_isPerfectMatching (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permToMatching n σ).IsPerfectMatching :=
  ⟨permToMatching_isMatching n σ, fun v ↦ Set.mem_univ v⟩

/-- Injectivity of `permToMatching n`. -/
theorem permToMatching_injective (n : ℕ) : Function.Injective (permToMatching n) := by
  intro σ τ h
  refine DFunLike.ext σ τ fun i ↦ ?_
  have hadj : (permToMatching n σ).Adj (Sum.inl i) (Sum.inr (σ i)) :=
    (permToMatching_adj_inl_inr n σ i (σ i)).mpr rfl
  rw [h, permToMatching_adj_inl_inr] at hadj
  exact hadj.symm

/-- On `completeBipartiteGraph (Fin n) (Fin n)`, any matching covering all left vertices
`Sum.inl i` is automatically spanning and hence a perfect matching. -/
theorem isPerfectMatching_of_isMatching_left_subset {n : ℕ}
    {M : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph}
    (hM : M.IsMatching) (hL : ∀ i : Fin n, Sum.inl i ∈ M.verts) :
    M.IsPerfectMatching := by
  have hex : ∀ i : Fin n, ∃ j : Fin n, M.Adj (Sum.inl i) (Sum.inr j) := fun i ↦ by
    obtain ⟨w, hw, _⟩ := hM (hL i)
    have hadj := M.adj_sub hw
    rcases w with i' | j
    · simp at hadj
    · exact ⟨j, hw⟩
  let f : Fin n → Fin n := fun i ↦ (hex i).choose
  have hf_adj : ∀ i : Fin n, M.Adj (Sum.inl i) (Sum.inr (f i)) :=
    fun i ↦ (hex i).choose_spec
  have hfinj : Function.Injective f := fun i₁ i₂ heq ↦
    Sum.inl.inj (hM.eq_of_adj_right (hf_adj i₁) (heq ▸ hf_adj i₂))
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  refine ⟨hM, fun v ↦ ?_⟩
  rcases v with i | j
  · exact hL i
  · have hadj := hf_adj (σ⁻¹ j)
    have hinv : f (σ⁻¹ j) = j := σ.apply_symm_apply j
    rw [hinv] at hadj
    exact M.edge_vert hadj.symm

/-- Characterization of perfect matchings of `completeBipartiteGraph (Fin n) (Fin n)` via
`IsMatching` and full vertex support `M.verts = Set.univ`. -/
theorem isPerfectMatching_iff_isMatching_and_verts_eq_univ {n : ℕ}
    (M : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph) :
    M.IsPerfectMatching ↔ M.IsMatching ∧ M.verts = Set.univ :=
  ⟨fun ⟨hM, hspan⟩ ↦ ⟨hM, Set.eq_univ_iff_forall.mpr hspan⟩,
    fun ⟨hM, hverts⟩ ↦ ⟨hM, fun v ↦ hverts ▸ Set.mem_univ v⟩⟩

/-- Permutation $\sigma \in S_n$ induced by a perfect matching `M` of
`completeBipartiteGraph (Fin n) (Fin n)`. -/
noncomputable def matchingToPerm (n : ℕ)
    (M : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph)
    (hM : M.IsPerfectMatching) : Equiv.Perm (Fin n) :=
  let hex : ∀ i : Fin n, ∃ j : Fin n, M.Adj (Sum.inl i) (Sum.inr j) := fun i ↦ by
    obtain ⟨w, hw, _⟩ := hM.1 (hM.2 (Sum.inl i))
    have hadj := M.adj_sub hw
    rcases w with i' | j
    · simp at hadj
    · exact ⟨j, hw⟩
  let f : Fin n → Fin n := fun i ↦ (hex i).choose
  have hf_adj : ∀ i : Fin n, M.Adj (Sum.inl i) (Sum.inr (f i)) :=
    fun i ↦ (hex i).choose_spec
  have hfinj : Function.Injective f := fun i₁ i₂ heq ↦
    Sum.inl.inj (hM.1.eq_of_adj_right (hf_adj i₁) (heq ▸ hf_adj i₂))
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)

/-- Every left vertex `Sum.inl i` is matched in `M` to `Sum.inr (matchingToPerm n M hM i)`. -/
theorem matchingToPerm_adj (n : ℕ)
    (M : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph)
    (hM : M.IsPerfectMatching) (i : Fin n) :
    M.Adj (Sum.inl i) (Sum.inr (matchingToPerm n M hM i)) := by
  dsimp only [matchingToPerm, Equiv.ofBijective, Equiv.coe_fn_mk]
  exact @Exists.choose_spec (Fin n) (fun j ↦ M.Adj (Sum.inl i) (Sum.inr j)) _

@[simp]
theorem matchingToPerm_apply_eq_iff (n : ℕ)
    (M : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph)
    (hM : M.IsPerfectMatching) (i j : Fin n) :
    matchingToPerm n M hM i = j ↔ M.Adj (Sum.inl i) (Sum.inr j) := by
  constructor
  · rintro rfl
    exact matchingToPerm_adj n M hM i
  · intro hadj
    exact Sum.inr.inj (hM.1.eq_of_adj_left (matchingToPerm_adj n M hM i) hadj)

@[simp]
theorem matchingToPerm_permToMatching (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    matchingToPerm n (permToMatching n σ) (permToMatching_isPerfectMatching n σ) = σ := by
  refine DFunLike.ext _ σ fun i ↦ ?_
  rw [matchingToPerm_apply_eq_iff, permToMatching_adj_inl_inr]

@[simp]
theorem permToMatching_matchingToPerm (n : ℕ)
    (M : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph)
    (hM : M.IsPerfectMatching) :
    permToMatching n (matchingToPerm n M hM) = M := by
  refine SimpleGraph.Subgraph.ext ?_ ?_
  · rw [permToMatching_verts, (isPerfectMatching_iff_isMatching_and_verts_eq_univ M).mp hM |>.2]
  · ext u v
    rcases u with i | j <;> rcases v with i' | j'
    · simp only [permToMatching_adj_inl_inl, false_iff]
      intro hadj
      have hsub := M.adj_sub hadj
      simp at hsub
    · rw [permToMatching_adj_inl_inr, matchingToPerm_apply_eq_iff]
    · rw [permToMatching_adj_inr_inl, M.adj_comm, matchingToPerm_apply_eq_iff]
    · simp only [permToMatching_adj_inr_inr, false_iff]
      intro hadj
      have hsub := M.adj_sub hadj
      simp at hsub

/-- Explicit bijection between `Equiv.Perm (Fin n)` and perfect matchings of
`completeBipartiteGraph (Fin n) (Fin n)`. -/
noncomputable def permMatchingEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃
      {M : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph // M.IsPerfectMatching} where
  toFun σ := ⟨permToMatching n σ, permToMatching_isPerfectMatching n σ⟩
  invFun M := matchingToPerm n M.1 M.2
  left_inv σ := matchingToPerm_permToMatching n σ
  right_inv M := Subtype.ext (permToMatching_matchingToPerm n M.1 M.2)

@[simp]
theorem permMatchingEquiv_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permMatchingEquiv n σ : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph) =
      permToMatching n σ :=
  rfl

@[simp]
theorem permMatchingEquiv_symm_apply (n : ℕ)
    (M : {M : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph // M.IsPerfectMatching}) :
    (permMatchingEquiv n).symm M = matchingToPerm n M.1 M.2 :=
  rfl

/-! ### 2. Minimum-Weight Perfect Matching Reduction -/

/-- Bipartite edge cost $\sum_{l=1}^m |\pi^{(l)}(i) - j|^\alpha$ for assigning item `i` to rank `j`
given observed rankings `samples : Fin m → Equiv.Perm (Fin n)`. -/
noncomputable def bipartiteRankingCost (m n : ℕ) (α : ℝ)
    (samples : Fin m → Equiv.Perm (Fin n)) (i j : Fin n) : ℝ :=
  ∑ l : Fin m, mallowsCoordDist α (samples l i) j

/-- Definitional unfolding of `bipartiteRankingCost`. -/
theorem bipartiteRankingCost_def (m n : ℕ) (α : ℝ)
    (samples : Fin m → Equiv.Perm (Fin n)) (i j : Fin n) :
    bipartiteRankingCost m n α samples i j = ∑ l : Fin m, mallowsCoordDist α (samples l i) j :=
  rfl

@[simp]
theorem bipartiteRankingCost_one (m n : ℕ)
    (samples : Fin m → Equiv.Perm (Fin n)) (i j : Fin n) :
    bipartiteRankingCost m n 1 samples i j = ∑ l : Fin m, coordAbsDiff (samples l i) j := by
  simp [bipartiteRankingCost_def]

/-- Total bipartite matching cost of a subgraph `M` of `completeBipartiteGraph (Fin n) (Fin n)`
with respect to edge weights `bipartiteRankingCost m n α samples`. -/
noncomputable def matchingTotalCost (m n : ℕ) (α : ℝ)
    (samples : Fin m → Equiv.Perm (Fin n))
    (M : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph) : ℝ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin n,
    if M.Adj (Sum.inl i) (Sum.inr j) then bipartiteRankingCost m n α samples i j else 0

/-- Definitional unfolding of `matchingTotalCost`. -/
theorem matchingTotalCost_def (m n : ℕ) (α : ℝ)
    (samples : Fin m → Equiv.Perm (Fin n))
    (M : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph) [DecidableRel M.Adj] :
    matchingTotalCost m n α samples M =
      ∑ i : Fin n, ∑ j : Fin n,
        if M.Adj (Sum.inl i) (Sum.inr j) then bipartiteRankingCost m n α samples i j else 0 := by
  unfold matchingTotalCost
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : M.Adj (Sum.inl i) (Sum.inr j) <;> simp [h]

/-- On the permutation matching `permToMatching n σ`, `matchingTotalCost` equals the empirical
$L_\alpha$ distance $\sum_{l=1}^m d_\alpha(\pi^{(l)}, \sigma)$. -/
theorem matchingTotalCost_permToMatching (m n : ℕ) (α : ℝ)
    (samples : Fin m → Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin n)) :
    matchingTotalCost m n α samples (permToMatching n σ) =
      ∑ l : Fin m, mallowsDist α (samples l) σ := by
  classical
  rw [matchingTotalCost_def]
  simp only [permToMatching_adj_inl_inr, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    bipartiteRankingCost_def, mallowsDist_def]
  exact Finset.sum_comm

/-- For any perfect matching `M` of `completeBipartiteGraph (Fin n) (Fin n)`, `matchingTotalCost`
equals the empirical $L_\alpha$ distance to `matchingToPerm n M hM`. -/
theorem matchingTotalCost_eq_sum_perm (m n : ℕ) (α : ℝ)
    (samples : Fin m → Equiv.Perm (Fin n))
    (M : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph)
    (hM : M.IsPerfectMatching) :
    matchingTotalCost m n α samples M =
      ∑ l : Fin m, mallowsDist α (samples l) (matchingToPerm n M hM) := by
  conv_lhs => rw [← permToMatching_matchingToPerm n M hM]
  exact matchingTotalCost_permToMatching m n α samples (matchingToPerm n M hM)

/-- Equivalence between minimizing the empirical $L_\alpha$ distance over $\sigma \in S_n$ and
minimizing `matchingTotalCost` over perfect matchings of
`completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem isMinOn_empiricalDist_iff_isMinOn_matchingTotalCost (m n : ℕ) (α : ℝ)
    (samples : Fin m → Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin n)) :
    IsMinOn (fun τ ↦ ∑ l : Fin m, mallowsDist α (samples l) τ) Set.univ σ ↔
      IsMinOn (matchingTotalCost m n α samples) {M | M.IsPerfectMatching}
        (permToMatching n σ) := by
  rw [isMinOn_univ_iff, isMinOn_iff]
  constructor
  · intro hmin M hM
    rw [matchingTotalCost_permToMatching, matchingTotalCost_eq_sum_perm m n α samples M hM]
    exact hmin (matchingToPerm n M hM)
  · intro hmin τ
    have hle := hmin (permToMatching n τ) (permToMatching_isPerfectMatching n τ)
    simpa [matchingTotalCost_permToMatching] using hle

/-- Reverse correspondence from an optimal perfect matching `M` to an optimal central ranking
`matchingToPerm n M hM`. -/
theorem isMinOn_matchingTotalCost_iff_isMinOn_empiricalDist (m n : ℕ) (α : ℝ)
    (samples : Fin m → Equiv.Perm (Fin n))
    (M : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph)
    (hM : M.IsPerfectMatching) :
    IsMinOn (matchingTotalCost m n α samples) {N | N.IsPerfectMatching} M ↔
      IsMinOn (fun τ ↦ ∑ l : Fin m, mallowsDist α (samples l) τ) Set.univ
        (matchingToPerm n M hM) := by
  have hiff := isMinOn_empiricalDist_iff_isMinOn_matchingTotalCost m n α samples
    (matchingToPerm n M hM)
  rw [permToMatching_matchingToPerm n M hM] at hiff
  exact hiff.symm

/-- Step 1 central ranking optimality for the empirical $L_1$ objective ($\alpha = 1$) via
minimum-weight perfect bipartite matching. -/
theorem isMinOn_empiricalL1Dist_iff_isMinOn_matchingTotalCost (m n : ℕ)
    (samples : Fin m → Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin n)) :
    IsMinOn (fun τ ↦ ∑ l : Fin m, mallowsDist 1 (samples l) τ) Set.univ σ ↔
      IsMinOn (matchingTotalCost m n 1 samples) {M | M.IsPerfectMatching}
        (permToMatching n σ) :=
  isMinOn_empiricalDist_iff_isMinOn_matchingTotalCost m n 1 samples σ

/-- Existence of an empirical $L_\alpha$ central ranking minimizer on `Equiv.Perm (Fin n)`. -/
theorem exists_isMinOn_empiricalDist (m n : ℕ) (α : ℝ)
    (samples : Fin m → Equiv.Perm (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n),
      IsMinOn (fun τ ↦ ∑ l : Fin m, mallowsDist α (samples l) τ) Set.univ σ := by
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun τ ↦ ∑ l : Fin m, mallowsDist α (samples l) τ) Finset.univ_nonempty
  exact ⟨σ, isMinOn_univ_iff.mpr fun τ ↦ hmin τ (Finset.mem_univ τ)⟩

/-- Existence of a minimum-weight perfect matching in `completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem exists_isMinOn_matchingTotalCost (m n : ℕ) (α : ℝ)
    (samples : Fin m → Equiv.Perm (Fin n)) :
    ∃ M : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph,
      M.IsPerfectMatching ∧
        IsMinOn (matchingTotalCost m n α samples) {N | N.IsPerfectMatching} M := by
  obtain ⟨σ, hσ⟩ := exists_isMinOn_empiricalDist m n α samples
  exact ⟨permToMatching n σ, permToMatching_isPerfectMatching n σ,
    (isMinOn_empiricalDist_iff_isMinOn_matchingTotalCost m n α samples σ).mp hσ⟩

/-! ### 3. Concrete Non-Vacuity and Benchmark Witnesses -/

/-- Concrete non-degenerate witness on `Fin 3` (`n = 3`, `α = 1`, `β = 1`, `σ = 1`), establishing
strict positivity of the partition function, strict mode dominance of the central ranking over the
adjacent transposition `Equiv.swap 0 1`, and a non-trivial perfect matching witness on
`completeBipartiteGraph (Fin 3) (Fin 3)`. -/
theorem exists_mallows_nondegenerate_witness :
    ∃ (σ τ : Equiv.Perm (Fin 3))
      (M : (completeBipartiteGraph (Fin 3) (Fin 3)).Subgraph),
      σ = 1 ∧
      τ = Equiv.swap 0 1 ∧
      τ ≠ σ ∧
      0 < mallowsPartition 3 1 1 σ ∧
      (mallowsPMF 3 1 1 σ τ).toReal < (mallowsPMF 3 1 1 σ σ).toReal ∧
      M = permToMatching 3 τ ∧
      M.IsPerfectMatching ∧
      M ≠ permToMatching 3 σ := by
  let σ : Equiv.Perm (Fin 3) := 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hne : τ ≠ σ := by decide
  have hpart : 0 < mallowsPartition 3 1 1 σ := mallowsPartition_pos 3 1 1 σ
  have hdist : mallowsDist 1 σ σ < mallowsDist 1 τ σ := by
    rw [mallowsDist_self zero_lt_one σ]
    exact mallowsDist_pos_of_ne zero_lt_one hne
  have hwt : mallowsWeight 1 1 τ σ < mallowsWeight 1 1 σ σ := by
    rw [mallowsWeight_def, mallowsWeight_def, Real.exp_lt_exp]
    linarith
  have hpmf : (mallowsPMF 3 1 1 σ τ).toReal < (mallowsPMF 3 1 1 σ σ).toReal := by
    rw [mallowsPMF_apply_toReal, mallowsPMF_apply_toReal]
    exact div_lt_div_of_pos_right hwt hpart
  have hmatch_ne : permToMatching 3 τ ≠ permToMatching 3 σ :=
    fun h ↦ hne (permToMatching_injective 3 h)
  exact ⟨σ, τ, permToMatching 3 τ, rfl, rfl, hne, hpart, hpmf, rfl,
    permToMatching_isPerfectMatching 3 τ, hmatch_ne⟩

private lemma mallowsDist_one_id_fin3 (π : Equiv.Perm (Fin 3)) :
    mallowsDist 1 π 1 =
      coordAbsDiff (π 0) 0 + coordAbsDiff (π 1) 1 + coordAbsDiff (π 2) 2 := by
  simp [mallowsDist_def, Fin.sum_univ_three]

/-- Concrete Step 1 empirical $L_1$ and minimum-weight bipartite matching benchmark on `Fin 3`:
for the 3-sample dataset `(Equiv.swap 0 1, Equiv.swap 0 1, 1)`, the non-identity permutation
`Equiv.swap 0 1` achieves empirical $L_1$ cost `2` (strictly better than `4` at `1`) and induces
a minimum-weight perfect matching of `completeBipartiteGraph (Fin 3) (Fin 3)`. -/
theorem exists_step1_matching_witness_fin3 :
    ∃ (samples : Fin 3 → Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 3)),
      σ = Equiv.swap 0 1 ∧
      σ ≠ 1 ∧
      (∑ l : Fin 3, mallowsDist 1 (samples l) σ) = 2 ∧
      (∑ l : Fin 3, mallowsDist 1 (samples l) 1) = 4 ∧
      IsMinOn (matchingTotalCost 3 3 1 samples) {M | M.IsPerfectMatching}
        (permToMatching 3 σ) := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let samples : Fin 3 → Equiv.Perm (Fin 3) := ![τ, τ, 1]
  have hne : τ ≠ 1 := by decide
  have h0 : τ 0 = 1 := by decide
  have h1 : τ 1 = 0 := by decide
  have h2 : τ 2 = 2 := by decide
  have hτ1 : mallowsDist 1 τ 1 = 2 := by
    rw [mallowsDist_one_id_fin3 τ]
    simp [coordAbsDiff_def, h0, h1, h2]
    norm_num
  have hcost_τ : (∑ l : Fin 3, mallowsDist 1 (samples l) τ) = 2 := by
    rw [Fin.sum_univ_three]
    change mallowsDist 1 τ τ + mallowsDist 1 τ τ + mallowsDist 1 1 τ = 2
    rw [mallowsDist_self zero_lt_one τ, zero_add, zero_add, mallowsDist_comm, hτ1]
  have hcost_1 : (∑ l : Fin 3, mallowsDist 1 (samples l) 1) = 4 := by
    rw [Fin.sum_univ_three]
    change mallowsDist 1 τ 1 + mallowsDist 1 τ 1 + mallowsDist 1 1 1 = 4
    rw [mallowsDist_self zero_lt_one (1 : Equiv.Perm (Fin 3)), add_zero, hτ1]
    norm_num
  have hmin_perm : IsMinOn (fun π ↦ ∑ l : Fin 3, mallowsDist 1 (samples l) π) Set.univ τ := by
    rw [isMinOn_univ_iff]
    intro π
    rw [hcost_τ]
    have hsum_eq : (∑ l : Fin 3, mallowsDist 1 (samples l) π) =
        2 * mallowsDist 1 τ π + mallowsDist 1 1 π := by
      rw [Fin.sum_univ_three]
      change mallowsDist 1 τ π + mallowsDist 1 τ π + mallowsDist 1 1 π =
        2 * mallowsDist 1 τ π + mallowsDist 1 1 π
      ring
    rw [hsum_eq]
    have htri : ∀ i : Fin 3,
        coordAbsDiff (τ i) ((1 : Equiv.Perm (Fin 3)) i) ≤
          coordAbsDiff (τ i) (π i) + coordAbsDiff ((1 : Equiv.Perm (Fin 3)) i) (π i) := by
      intro i
      rw [coordAbsDiff_def, coordAbsDiff_def, coordAbsDiff_def,
        abs_sub_comm ((1 : Equiv.Perm (Fin 3)) i : ℝ) (π i : ℝ)]
      exact abs_sub_le (τ i : ℝ) (π i : ℝ) ((1 : Equiv.Perm (Fin 3)) i : ℝ)
    have hsum_ge : mallowsDist 1 τ 1 ≤ mallowsDist 1 τ π + mallowsDist 1 1 π := by
      simp only [mallowsDist_def, mallowsCoordDist_one, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ htri i
    have hnn : 0 ≤ mallowsDist 1 τ π := mallowsDist_nonneg 1 τ π
    linarith
  exact ⟨samples, τ, rfl, hne, hcost_τ, hcost_1,
    (isMinOn_empiricalDist_iff_isMinOn_matchingTotalCost 3 3 1 samples τ).mp hmin_perm⟩

/-- Sharpness benchmark for bipartite matchings on `completeBipartiteGraph (Fin 3) (Fin 3)`:
the empty subgraph `⊥` is a valid matching (`IsMatching`) with zero total cost, yet is not a
perfect matching (`¬IsPerfectMatching`) and does not correspond to any permutation. -/
theorem exists_isMatching_not_isPerfectMatching_fin3 (m : ℕ) (α : ℝ)
    (samples : Fin m → Equiv.Perm (Fin 3)) :
    ∃ M : (completeBipartiteGraph (Fin 3) (Fin 3)).Subgraph,
      M.IsMatching ∧
      ¬M.IsPerfectMatching ∧
      matchingTotalCost m 3 α samples M = 0 ∧
      ∀ σ : Equiv.Perm (Fin 3), M ≠ permToMatching 3 σ := by
  refine ⟨⊥, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact False.elim hv
  · intro ⟨_, hspan⟩
    exact False.elim (hspan (Sum.inl 0))
  · classical
    rw [matchingTotalCost_def]
    simp
  · intro σ h
    have h0 : Sum.inl (0 : Fin 3) ∈
        (⊥ : (completeBipartiteGraph (Fin 3) (Fin 3)).Subgraph).verts := by
      rw [h, permToMatching_verts]
      exact Set.mem_univ _
    exact h0

end Papers.arxiv_2507_08108

end
