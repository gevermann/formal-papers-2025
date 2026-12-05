module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Martin Milanič, Paweł Rzążewski,
   "Induced matching treewidth and tree-independence number, revisited", arXiv:2511.03864 (v1),
   https://arxiv.org/abs/2511.03864v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.GraphMinor.TreeIndependence
public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import Papers.arxiv_2511_03864.AuxiliaryLemmas

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Set.Card

/-!
# Tree-Decomposition Claims for Induced-$K_{t,t}$-Free Graphs

This module formalizes the structural tree-decomposition claims in Section 4
(`\label{sec:proof}`, Claims 4.1–4.5) of Noga Alon, Martin Milanič, and Paweł Rzążewski,
*Induced matching treewidth and tree-independence number, revisited*, `arXiv:2511.03864v1`
(adapting Claims 3.3–3.7 of Abrishami et al., *SIAM J. Discrete Math.* 2025, with the polynomial
Kővári–Sós–Turán extraction functions from Section 3):

1. **Polynomial thresholds and light/heavy vertex partition**:
   - `lightThreshold μ t =`
     `extractIndepBound (extractMatchingBound μ t) t (extractMatchingBound μ t)`
     ($\mathsf{C}(\mu, t)$) and
     `treeAlphaBound μ t = 2 * extractMatchingBound μ t + μ * lightThreshold μ t`
     ($\mathsf{K}(\mu, t)$).
   - `IsLightVertex`, `IsHeavyVertex`, `lightSubset` ($S_\ell$), and `heavySubset` ($S_h$).
2. **Claim 4.1 (`indepNum_bag_diff_lt_extractMatchingBound`)**: for any maximum independent set
   `S` of an induced-$K_{t,t}$-free graph `G` and any bag `X x` of a tree decomposition of
   induced-matching width at most `μ`, `(G.induce (X x \ S)).indepNum < extractMatchingBound μ t`,
   proved via Hall's marriage theorem and bipartite induced-matching extraction.
3. **Claim 4.2 (`indepNum_externalNeighborSet_bag_inter_light_lt`)**: for any independent set `S`
   and bag `X x`, the external neighborhood `G.externalNeighborSet (X x ∩ S_ℓ)` has independence
   number strictly below `μ * lightThreshold μ t`, proved via a minimum-size dominating subset.
4. **Claim 4.3 (`ncard_bag_inter_heavy_lt`)**: for any independent set `S` and bag `X x`,
   `(X x ∩ S_h).ncard < extractMatchingBound μ t`, proved via simultaneous independent-set
   extraction, Hall's marriage theorem, and bipartite induced-matching extraction.
5. **Claim 4.4 (`refinedTree`, `refinedBag`, `isTreeDecomposition_refinedTree`)**: attaching a
   pendant leaf node `y_s` with closed-neighborhood bag `N[s]` for each `s ∈ L` (`L` independent)
   and replacing `X x` by `(X x \ L) ∪ N(X x ∩ L)` produces a valid tree decomposition of `G`.
6. **Claim 4.5 (`treeDecompIndepNum_refinedBag_lt`, `isTreeDecompositionOfIndepLe_refinedTree`)**:
   the refined tree decomposition for `L = S_ℓ` has bag independence number strictly below
   `treeAlphaBound μ t`.

## Main declarations

- `Papers.arxiv_2511_03864.lightThreshold`, `Papers.arxiv_2511_03864.treeAlphaBound`
- `Papers.arxiv_2511_03864.IsLightVertex`, `Papers.arxiv_2511_03864.IsHeavyVertex`,
  `Papers.arxiv_2511_03864.lightSubset`, `Papers.arxiv_2511_03864.heavySubset`
- `Papers.arxiv_2511_03864.indepNum_bag_diff_lt_extractMatchingBound`
- `Papers.arxiv_2511_03864.indepNum_externalNeighborSet_bag_inter_light_lt`
- `Papers.arxiv_2511_03864.ncard_bag_inter_heavy_lt`
- `Papers.arxiv_2511_03864.refinedTree`, `Papers.arxiv_2511_03864.refinedBag`,
  `Papers.arxiv_2511_03864.isTreeDecomposition_refinedTree`
- `Papers.arxiv_2511_03864.treeDecompIndepNum_refinedBag_lt`,
  `Papers.arxiv_2511_03864.isTreeDecompositionOfIndepLe_refinedTree`

## Source correspondence

All labels below refer to `main.tex` (`arXiv:2511.03864v1`,
Section `\label{sec:proof}`, lines 199–258):
- Unnumbered thresholds and light/heavy partition (lines 201–204, 227–228): `lightThreshold`,
  `treeAlphaBound`, `IsLightVertex`, `IsHeavyVertex`, `lightSubset`, `heavySubset`.
- `\label{clm:max-ind-set-helper}` (Claim 4.1): `indepNum_bag_diff_lt_extractMatchingBound`.
- `\label{clm:light}` (Claim 4.2): `indepNum_externalNeighborSet_bag_inter_light_lt`.
- `\label{clm:heavy}` (Claim 4.3): `ncard_bag_inter_heavy_lt`.
- `\label{clm:treedec}` (Claim 4.4): `refinedTree`, `refinedBag`,
  `isTreeDecomposition_refinedTree`.
- `\label{clm:treealpha}` (Claim 4.5): `treeDecompIndepNum_refinedBag_lt`,
  `isTreeDecompositionOfIndepLe_refinedTree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03864

open Finset SimpleGraph

/-! ### 1. Polynomial Constants and Light/Heavy Vertex Partition -/

/-- Neighborhood-independence threshold
$\mathsf{C}(\mu, t) = \mathsf{N}(\mathsf{M}(\mu, t), t, \mathsf{M}(\mu, t))$ separating light and
heavy vertices in Section 4 (`main.tex` line 202). -/
def lightThreshold (μ t : ℕ) : ℕ :=
  extractIndepBound (extractMatchingBound μ t) t (extractMatchingBound μ t)

/-- Definitional expansion of `lightThreshold`. -/
lemma lightThreshold_def :
    lightThreshold = fun μ t ↦
      extractIndepBound (extractMatchingBound μ t) t (extractMatchingBound μ t) := by rfl

/-- Pointwise evaluation of `lightThreshold`. -/
@[simp, grind =]
lemma lightThreshold_apply (μ t : ℕ) :
    lightThreshold μ t =
      extractIndepBound (extractMatchingBound μ t) t (extractMatchingBound μ t) := by rfl

/-- For `1 ≤ t`, `lightThreshold μ t` is positive. -/
lemma lightThreshold_pos {μ t : ℕ} (ht : 1 ≤ t) : 1 ≤ lightThreshold μ t := by
  rw [lightThreshold_apply]
  exact extractIndepBound_pos ht

/-- `lightThreshold` is monotone in both arguments `(μ, t)`. -/
lemma lightThreshold_mono {μ₁ μ₂ t₁ t₂ : ℕ} (hμ : μ₁ ≤ μ₂) (ht : t₁ ≤ t₂) :
    lightThreshold μ₁ t₁ ≤ lightThreshold μ₂ t₂ := by
  rw [lightThreshold_apply, lightThreshold_apply]
  exact extractIndepBound_mono (extractMatchingBound_mono hμ ht) ht
    (extractMatchingBound_mono hμ ht)

/-- Explicit tree-independence upper bound
$\mathsf{K}(\mu, t) = 2 \cdot \mathsf{M}(\mu, t) + \mu \cdot \mathsf{C}(\mu, t)$ for
induced-$K_{t,t}$-free graphs of induced matching treewidth at most `μ` (`main.tex` line 203). -/
def treeAlphaBound (μ t : ℕ) : ℕ :=
  2 * extractMatchingBound μ t + μ * lightThreshold μ t

/-- Definitional expansion of `treeAlphaBound`. -/
lemma treeAlphaBound_def :
    treeAlphaBound = fun μ t ↦ 2 * extractMatchingBound μ t + μ * lightThreshold μ t := by rfl

/-- Pointwise evaluation of `treeAlphaBound`. -/
@[simp, grind =]
lemma treeAlphaBound_apply (μ t : ℕ) :
    treeAlphaBound μ t = 2 * extractMatchingBound μ t + μ * lightThreshold μ t := by rfl

/-- For `1 ≤ μ` and `1 ≤ t`, `3 ≤ treeAlphaBound μ t`. -/
lemma three_le_treeAlphaBound {μ t : ℕ} (hμ : 1 ≤ μ) (ht : 1 ≤ t) :
    3 ≤ treeAlphaBound μ t := by
  rw [treeAlphaBound_apply]
  have hm : 1 ≤ extractMatchingBound μ t := extractMatchingBound_pos μ t
  have hc : 1 ≤ μ * lightThreshold μ t := Nat.mul_pos hμ (lightThreshold_pos ht)
  omega

/-- `treeAlphaBound` is monotone in both arguments `(μ, t)`. -/
lemma treeAlphaBound_mono {μ₁ μ₂ t₁ t₂ : ℕ} (hμ : μ₁ ≤ μ₂) (ht : t₁ ≤ t₂) :
    treeAlphaBound μ₁ t₁ ≤ treeAlphaBound μ₂ t₂ := by
  rw [treeAlphaBound_apply, treeAlphaBound_apply]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (extractMatchingBound_mono hμ ht))
    (Nat.mul_le_mul hμ (lightThreshold_mono hμ ht))

/-- A vertex `v` in a finite graph `G` is *(μ, t)-light* if the independence number of its open
neighborhood `G[N(v)]` is strictly smaller than `lightThreshold μ t` (`main.tex` line 227). -/
@[nolint unusedArguments]
def IsLightVertex {V : Type*} [Finite V] (G : SimpleGraph V) (μ t : ℕ) (v : V) : Prop :=
  (G.induce (G.neighborSet v)).indepNum < lightThreshold μ t

/-- Definitional expansion of `IsLightVertex`. -/
@[nolint unusedArguments]
lemma isLightVertex_def {V : Type*} [Finite V] (G : SimpleGraph V) (μ t : ℕ) (v : V) :
    IsLightVertex G μ t v = ((G.induce (G.neighborSet v)).indepNum < lightThreshold μ t) := by rfl

/-- Characterization of `IsLightVertex`. -/
@[simp, grind =, nolint unusedArguments]
lemma isLightVertex_iff {V : Type*} [Finite V] {G : SimpleGraph V} {μ t : ℕ} {v : V} :
    IsLightVertex G μ t v ↔ (G.induce (G.neighborSet v)).indepNum < lightThreshold μ t := Iff.rfl

/-- A vertex `v` in a finite graph `G` is *(μ, t)-heavy* if the independence number of its open
neighborhood `G[N(v)]` is at least `lightThreshold μ t` (`main.tex` line 227). -/
@[nolint unusedArguments]
def IsHeavyVertex {V : Type*} [Finite V] (G : SimpleGraph V) (μ t : ℕ) (v : V) : Prop :=
  lightThreshold μ t ≤ (G.induce (G.neighborSet v)).indepNum

/-- Definitional expansion of `IsHeavyVertex`. -/
@[nolint unusedArguments]
lemma isHeavyVertex_def {V : Type*} [Finite V] (G : SimpleGraph V) (μ t : ℕ) (v : V) :
    IsHeavyVertex G μ t v = (lightThreshold μ t ≤ (G.induce (G.neighborSet v)).indepNum) := by rfl

/-- Characterization of `IsHeavyVertex`. -/
@[simp, grind =, nolint unusedArguments]
lemma isHeavyVertex_iff {V : Type*} [Finite V] {G : SimpleGraph V} {μ t : ℕ} {v : V} :
    IsHeavyVertex G μ t v ↔ lightThreshold μ t ≤ (G.induce (G.neighborSet v)).indepNum := Iff.rfl

/-- Negation of `IsLightVertex` is `IsHeavyVertex`. -/
lemma not_isLightVertex_iff_isHeavyVertex {V : Type*} [Finite V] {G : SimpleGraph V} {μ t : ℕ}
    {v : V} : ¬ IsLightVertex G μ t v ↔ IsHeavyVertex G μ t v := by
  simp only [isLightVertex_iff, isHeavyVertex_iff, not_lt]

/-- Negation of `IsHeavyVertex` is `IsLightVertex`. -/
lemma not_isHeavyVertex_iff_isLightVertex {V : Type*} [Finite V] {G : SimpleGraph V} {μ t : ℕ}
    {v : V} : ¬ IsHeavyVertex G μ t v ↔ IsLightVertex G μ t v := by
  simp only [isHeavyVertex_iff, isLightVertex_iff, not_le]

/-- Subset $S_\ell$ of `(μ, t)`-light vertices inside a vertex set `S` (`main.tex` line 228). -/
def lightSubset {V : Type*} [Finite V] (G : SimpleGraph V) (μ t : ℕ) (S : Set V) : Set V :=
  {v ∈ S | IsLightVertex G μ t v}

/-- Definitional expansion of `lightSubset`. -/
lemma lightSubset_def {V : Type*} [Finite V] (G : SimpleGraph V) (μ t : ℕ) (S : Set V) :
    lightSubset G μ t S = {v ∈ S | IsLightVertex G μ t v} := by rfl

/-- Membership characterization for `lightSubset`. -/
@[simp]
lemma mem_lightSubset_iff {V : Type*} [Finite V] {G : SimpleGraph V} {μ t : ℕ} {S : Set V}
    {v : V} : v ∈ lightSubset G μ t S ↔ v ∈ S ∧ IsLightVertex G μ t v := Iff.rfl

/-- `lightSubset G μ t S` is contained in `S`. -/
lemma lightSubset_subset {V : Type*} [Finite V] (G : SimpleGraph V) (μ t : ℕ) (S : Set V) :
    lightSubset G μ t S ⊆ S := fun _ hv ↦ hv.1

/-- Subset $S_h$ of `(μ, t)`-heavy vertices inside a vertex set `S` (`main.tex` line 228). -/
def heavySubset {V : Type*} [Finite V] (G : SimpleGraph V) (μ t : ℕ) (S : Set V) : Set V :=
  {v ∈ S | IsHeavyVertex G μ t v}

/-- Definitional expansion of `heavySubset`. -/
lemma heavySubset_def {V : Type*} [Finite V] (G : SimpleGraph V) (μ t : ℕ) (S : Set V) :
    heavySubset G μ t S = {v ∈ S | IsHeavyVertex G μ t v} := by rfl

/-- Membership characterization for `heavySubset`. -/
@[simp]
lemma mem_heavySubset_iff {V : Type*} [Finite V] {G : SimpleGraph V} {μ t : ℕ} {S : Set V}
    {v : V} : v ∈ heavySubset G μ t S ↔ v ∈ S ∧ IsHeavyVertex G μ t v := Iff.rfl

/-- `heavySubset G μ t S` is contained in `S`. -/
lemma heavySubset_subset {V : Type*} [Finite V] (G : SimpleGraph V) (μ t : ℕ) (S : Set V) :
    heavySubset G μ t S ⊆ S := fun _ hv ↦ hv.1

/-- The light and heavy subsets partition `S`: `S_ℓ ∪ S_h = S`. -/
lemma lightSubset_union_heavySubset {V : Type*} [Finite V] (G : SimpleGraph V) (μ t : ℕ)
    (S : Set V) : lightSubset G μ t S ∪ heavySubset G μ t S = S := by
  ext v
  simp only [Set.mem_union, mem_lightSubset_iff, mem_heavySubset_iff, isLightVertex_iff,
    isHeavyVertex_iff]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hv ↦ (lt_or_ge _ _).imp (And.intro hv) (And.intro hv)⟩

/-- `lightSubset G μ t S` and `heavySubset G μ t S` are disjoint. -/
lemma disjoint_lightSubset_heavySubset {V : Type*} [Finite V] (G : SimpleGraph V) (μ t : ℕ)
    (S : Set V) : Disjoint (lightSubset G μ t S) (heavySubset G μ t S) := by
  refine Set.disjoint_left.mpr fun v hℓ hh ↦ ?_
  rw [mem_lightSubset_iff, isLightVertex_iff] at hℓ
  rw [mem_heavySubset_iff, isHeavyVertex_iff] at hh
  exact hℓ.2.not_ge hh.2

/-- Removing the light part of `S` from any set `B` decomposes as `(B \ S) ∪ (B ∩ S_h)`. -/
lemma diff_lightSubset_eq_diff_union_inter_heavySubset {V : Type*} [Finite V] (G : SimpleGraph V)
    (μ t : ℕ) (B S : Set V) :
    B \ lightSubset G μ t S = (B \ S) ∪ (B ∩ heavySubset G μ t S) := by
  ext v
  simp only [Set.mem_sdiff, mem_lightSubset_iff, Set.mem_union, Set.mem_inter_iff,
    mem_heavySubset_iff, not_and, not_isLightVertex_iff_isHeavyVertex]
  by_cases hvS : v ∈ S <;> tauto

/-! ### Internal Induced-Independence and Bipartite Bag-Matching Helpers -/

private lemma card_le_indepNum_induce {V : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    {A : Finset V} (hsub : (A : Set V) ⊆ B) (hind : G.IsIndepSet (A : Set V)) :
    #A ≤ (G.induce B).indepNum := by
  classical
  let A₀ : Finset B := A.subtype (· ∈ B)
  have hcard : #A₀ = #A := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun v hv ↦ hsub hv]
  have hind₀ : (G.induce B).IsIndepSet (A₀ : Set B) := fun x hx y hy hne hadj ↦
    hind (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy) (Subtype.coe_ne_coe.mpr hne) hadj
  exact hcard ▸ hind₀.card_le_indepNum

private lemma exists_finset_indepSet_subset_of_le_indepNum_induce {V : Type*}
    {G : SimpleGraph V} {B : Set V} {k : ℕ} (hk : k ≤ (G.induce B).indepNum) :
    ∃ A : Finset V, (A : Set V) ⊆ B ∧ G.IsIndepSet (A : Set V) ∧ #A = k := by
  classical
  obtain ⟨A₀, hA₀⟩ := (G.induce B).exists_isNIndepSet_indepNum
  have hk' : k ≤ #A₀ := hA₀.card_eq.symm ▸ hk
  obtain ⟨A₁, hA₁_sub, hA₁_card⟩ := Finset.exists_subset_card_eq hk'
  let A : Finset V := A₁.map (Function.Embedding.subtype _)
  refine ⟨A, fun v hv ↦ ?_, fun u hu v hv hne hadj ↦ ?_, by simp [A, hA₁_card]⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hv
    exact x.2
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
    exact hA₀.isIndepSet (hA₁_sub hx) (hA₁_sub hy) (Subtype.coe_ne_coe.mp hne) hadj

private lemma indepNum_induce_union_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (B₁ B₂ : Set V) :
    (G.induce (B₁ ∪ B₂)).indepNum ≤ (G.induce B₁).indepNum + (G.induce B₂).indepNum := by
  classical
  obtain ⟨A, hA_sub, hA_indep, hA_card⟩ :=
    exists_finset_indepSet_subset_of_le_indepNum_induce (le_refl ((G.induce (B₁ ∪ B₂)).indepNum))
  let A₁ : Finset V := A.filter (· ∈ B₁)
  let A₂ : Finset V := A.filter (· ∈ B₂)
  have hcov : A ⊆ A₁ ∪ A₂ := fun v hv ↦ by
    rcases hA_sub hv with hv₁ | hv₂
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hv₁⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hv₂⟩)
  have hle₁ : #A₁ ≤ (G.induce B₁).indepNum :=
    card_le_indepNum_induce (fun _ hv ↦ (Finset.mem_filter.mp hv).2)
      (fun _ hu _ hv ↦ hA_indep (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1)
  have hle₂ : #A₂ ≤ (G.induce B₂).indepNum :=
    card_le_indepNum_induce (fun _ hv ↦ (Finset.mem_filter.mp hv).2)
      (fun _ hu _ hv ↦ hA_indep (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1)
  calc
    (G.induce (B₁ ∪ B₂)).indepNum = #A := hA_card.symm
    _ ≤ #(A₁ ∪ A₂) := Finset.card_le_card hcov
    _ ≤ #A₁ + #A₂ := Finset.card_union_le A₁ A₂
    _ ≤ (G.induce B₁).indepNum + (G.induce B₂).indepNum := Nat.add_le_add hle₁ hle₂

private lemma indepNum_induce_le_ncard {V : Type*} [Finite V] (G : SimpleGraph V) (B : Set V) :
    (G.induce B).indepNum ≤ B.ncard := by
  obtain ⟨A, hA_sub, -, hA_card⟩ :=
    exists_finset_indepSet_subset_of_le_indepNum_induce (le_refl ((G.induce B).indepNum))
  rw [← hA_card, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hA_sub (Set.toFinite B)

private lemma false_of_bipartite_bag_matching {V I ι : Type*} [Fintype ι] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {μ t : ℕ} (ht : 1 ≤ t)
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    (hTD : G.IsTreeDecompositionOfInducedMatchingLe T X μ) (x : I) {P Q : Set V}
    (hP_sub : P ⊆ X x) (hP_indep : G.IsIndepSet P) (hQ_indep : G.IsIndepSet Q)
    (hPQ_disj : Disjoint P Q) (p q : ι ↪ V) (hp : ∀ i, p i ∈ P) (hq : ∀ i, q i ∈ Q)
    (hadj : ∀ i, G.Adj (p i) (q i)) (hcard : extractMatchingBound μ t ≤ Fintype.card ι) :
    False := by
  classical
  let U : Set V := P ∪ Q
  let H : SimpleGraph ↥U := G.induce U
  have hH_bip : H.IsBipartite := by
    refine ⟨Coloring.mk (fun u ↦ if u.1 ∈ P then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    have huv' : G.Adj u.1 v.1 := huv
    have hne : u.1 ≠ v.1 := G.ne_of_adj huv'
    by_cases huP : u.1 ∈ P <;> by_cases hvP : v.1 ∈ P
    · exact absurd huv' (hP_indep huP hvP hne)
    · simp [huP, hvP]
    · simp [huP, hvP]
    · exact absurd huv' (hQ_indep (u.2.resolve_left huP) (v.2.resolve_left hvP) hne)
  have hH_free : H.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) :=
    hfree.induce U
  have hp_ne_q : ∀ i j : ι, p i ≠ q j := fun i j heq ↦
    Set.disjoint_left.mp hPQ_disj (hp i) (heq ▸ hq j)
  let edgeFn : ι → Sym2 ↥U := fun i ↦ s(⟨p i, Or.inl (hp i)⟩, ⟨q i, Or.inr (hq i)⟩)
  have hedge_inj : Function.Injective edgeFn := by
    intro i j heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact p.injective (Subtype.ext_iff.mp h1)
    · exact absurd (Subtype.ext_iff.mp h1) (hp_ne_q i j)
  let M : Finset (Sym2 ↥U) := Finset.univ.map ⟨edgeFn, hedge_inj⟩
  have hM_match : H.IsMatchingSet (M : Set (Sym2 ↥U)) := by
    rw [H.isMatchingSet_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he)
      exact hadj i
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₁)
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₂)
      have hij : i ≠ j := fun h ↦ hne (congrArg edgeFn h)
      refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
      change w ∈ edgeFn i at hw₁
      change w ∈ edgeFn j at hw₂
      rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hw₂ with hEq | hEq
      · exact hij (p.injective (Subtype.ext_iff.mp hEq))
      · exact hp_ne_q i j (Subtype.ext_iff.mp hEq)
      · exact hp_ne_q j i (Subtype.ext_iff.mp hEq).symm
      · exact hij (q.injective (Subtype.ext_iff.mp hEq))
  have hM_card : extractMatchingBound μ t ≤ #M := by
    simpa [M] using hcard
  rcases extract_induced_matching_of_bipartite ht hH_bip hM_match hM_card with hemb |
    ⟨M', hM'_sub, hM'_card, hM'_ind⟩
  · exact (isInducedSubgraphFree_def _ _).mp hH_free hemb
  · let f : H ↪g G := Embedding.induce U
    let M'' : Finset (Sym2 V) := M'.map ⟨Sym2.map f, Sym2.map.injective f.injective⟩
    have hM''_coe : (M'' : Set (Sym2 V)) = Sym2.map f '' (M' : Set (Sym2 ↥U)) := by
      ext e
      simp [M'']
    have hM''_touch : G.IsBagTouchingInducedMatching (X x) (M'' : Set (Sym2 V)) := by
      rw [isBagTouchingInducedMatching_iff, hM''_coe]
      refine ⟨hM'_ind.of_embedding f, ?_⟩
      rintro _ ⟨e, heM', rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (hM'_sub heM')
      exact ⟨p i, Sym2.mem_mk_left (p i) (q i), hP_sub (hp i)⟩
    have hle : #M'' ≤ μ := (isTreeDecompositionOfInducedMatchingLe_iff.mp hTD).2 x M'' hM''_touch
    have hcard'' : #M'' = μ + 1 := by simpa [M''] using hM'_card
    omega

/-! ### 2. Claim 4.1: Independence Outside a Maximum Independent Set -/

/-- **Claim 4.1**: for `1 ≤ t`, if `G` is finite and
induced-$K_{t,t}$-free, `(T, X)` is a tree decomposition of `G` with induced-matching width at
most `μ`, and `S` is a maximum-cardinality independent set in `G`, then for every node `x : I`,
`(G.induce (X x \ S)).indepNum < extractMatchingBound μ t`. -/
theorem indepNum_bag_diff_lt_extractMatchingBound {V I : Type*} [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {μ t : ℕ} (ht : 1 ≤ t)
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    (hTD : G.IsTreeDecompositionOfInducedMatchingLe T X μ) {S : Set V}
    (hS_indep : G.IsIndepSet S) (hS_max : ∀ S' : Set V, G.IsIndepSet S' → S'.ncard ≤ S.ncard)
    (x : I) :
    (G.induce (X x \ S)).indepNum < extractMatchingBound μ t := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  by_contra hge
  have hk : extractMatchingBound μ t ≤ (G.induce (X x \ S)).indepNum := Nat.le_of_not_lt hge
  obtain ⟨A, hA_sub, hA_indep, hA_card⟩ := exists_finset_indepSet_subset_of_le_indepNum_induce hk
  let S_fin : Finset V := S.toFinset
  have hS_coe : (S_fin : Set V) = S := Set.coe_toFinset S
  have hS_card : #S_fin = S.ncard := by rw [← Set.ncard_coe_finset, hS_coe]
  let N_S : ↥A → Finset V := fun a ↦ S_fin.filter (G.Adj a.1)
  have hHall : ∀ U : Finset ↥A, #U ≤ #(U.biUnion N_S) := by
    intro U
    by_contra hlt_not
    have hlt : #(U.biUnion N_S) < #U := Nat.lt_of_not_ge hlt_not
    let U_val : Finset V := U.map (Function.Embedding.subtype _)
    have hU_card : #U_val = #U := Finset.card_map _
    have hbi_sub : U.biUnion N_S ⊆ S_fin := fun v hv ↦ by
      obtain ⟨a, -, hva⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_filter.mp hva).1
    have hdisj_US : Disjoint (S_fin \ U.biUnion N_S) U_val := by
      refine Finset.disjoint_left.mpr fun v hvS hvU ↦ ?_
      have hvS' : v ∈ S := hS_coe ▸ (Finset.mem_sdiff.mp hvS).1
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hvU
      exact (hA_sub a.2).2 hvS'
    let S'_fin : Finset V := (S_fin \ U.biUnion N_S) ∪ U_val
    have hS'_indep : G.IsIndepSet (S'_fin : Set V) := by
      intro u hu v hv hne hadj
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with hu₁ | hu₂ <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hv₁ | hv₂
      · exact hS_indep (hS_coe ▸ (Finset.mem_sdiff.mp hu₁).1)
          (hS_coe ▸ (Finset.mem_sdiff.mp hv₁).1) hne hadj
      · obtain ⟨a, haU, rfl⟩ := Finset.mem_map.mp hv₂
        have hu_mem : u ∈ U.biUnion N_S := Finset.mem_biUnion.mpr
          ⟨a, haU, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu₁).1, hadj.symm⟩⟩
        exact (Finset.mem_sdiff.mp hu₁).2 hu_mem
      · obtain ⟨a, haU, rfl⟩ := Finset.mem_map.mp hu₂
        have hv_mem : v ∈ U.biUnion N_S := Finset.mem_biUnion.mpr
          ⟨a, haU, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv₁).1, hadj⟩⟩
        exact (Finset.mem_sdiff.mp hv₁).2 hv_mem
      · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hu₂
        obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hv₂
        exact hA_indep a.2 b.2 hne hadj
    have hS'_le : (S'_fin : Set V).ncard ≤ S.ncard := hS_max (S'_fin : Set V) hS'_indep
    rw [Set.ncard_coe_finset, ← hS_card] at hS'_le
    have hcard_union : #S'_fin = #(S_fin \ U.biUnion N_S) + #U := by
      rw [Finset.card_union_of_disjoint hdisj_US, hU_card]
    have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hbi_sub
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N_S).mp hHall
  have hAS_disj : Disjoint (A : Set V) S :=
    Set.disjoint_left.mpr fun v hvA hvS ↦ (hA_sub hvA).2 hvS
  exact false_of_bipartite_bag_matching ht hfree hTD x
    (fun v hv ↦ (hA_sub hv).1) hA_indep hS_indep hAS_disj
    (Function.Embedding.subtype _) ⟨f, hf_inj⟩
    (fun a ↦ a.2)
    (fun a ↦ hS_coe ▸ (Finset.mem_filter.mp (hf_mem a)).1)
    (fun a ↦ (Finset.mem_filter.mp (hf_mem a)).2)
    (by rw [Fintype.card_coe, hA_card])

/-! ### 3. Claim 4.2: External Neighborhood of Light Bag Vertices -/

/-- **Claim 4.2**: for `1 ≤ μ` and `1 ≤ t`, if `(T, X)` is a tree
decomposition of a finite graph `G` with induced-matching width at most `μ` and `S` is an
independent set in `G`, then for every node `x : I`,
`(G.induce (G.externalNeighborSet (X x ∩ lightSubset G μ t S))).indepNum < μ * lightThreshold μ t`.
-/
theorem indepNum_externalNeighborSet_bag_inter_light_lt {V I : Type*} [Finite V]
    {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V} {μ t : ℕ} (hμ : 1 ≤ μ) (ht : 1 ≤ t)
    (hTD : G.IsTreeDecompositionOfInducedMatchingLe T X μ) {S : Set V}
    (hS_indep : G.IsIndepSet S) (x : I) :
    (G.induce (G.externalNeighborSet (X x ∩ lightSubset G μ t S))).indepNum <
      μ * lightThreshold μ t := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  set A : Set V := X x ∩ lightSubset G μ t S
  by_contra hge
  have hk : μ * lightThreshold μ t ≤ (G.induce (G.externalNeighborSet A)).indepNum :=
    Nat.le_of_not_lt hge
  have hpos : 1 ≤ μ * lightThreshold μ t := Nat.mul_pos hμ (lightThreshold_pos ht)
  obtain ⟨J, hJ_sub, hJ_indep, hJ_card⟩ := exists_finset_indepSet_subset_of_le_indepNum_induce hk
  let Covers : Finset V → Prop := fun B ↦ (B : Set V) ⊆ A ∧ ∀ w ∈ J, ∃ b ∈ B, G.Adj b w
  have hex : ∃ k : ℕ, ∃ B : Finset V, #B = k ∧ Covers B := by
    refine ⟨#A.toFinset, A.toFinset, rfl, by simp, fun w hw ↦ ?_⟩
    obtain ⟨_, a, haA, hadj⟩ := (G.mem_externalNeighborSet_iff).mp (hJ_sub hw)
    exact ⟨a, Set.mem_toFinset.mpr haA, hadj⟩
  let k₀ : ℕ := Nat.find hex
  obtain ⟨B, hB_card, hB_sub, hB_cov⟩ := Nat.find_spec hex
  have hB_min : ∀ B' : Finset V, #B' < #B → ¬ Covers B' := fun B' hlt hcov ↦
    Nat.find_min hex (hB_card ▸ hlt) ⟨B', rfl, hcov⟩
  have hB_nonempty : B.Nonempty := by
    obtain ⟨w₀, hw₀⟩ : J.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b₀, hb₀, -⟩ := hB_cov w₀ hw₀
    exact ⟨b₀, hb₀⟩
  have hpriv : ∀ b : ↥B, ∃ w ∈ J, G.Adj b.1 w ∧ ∀ b' ∈ B.erase b.1, ¬ G.Adj b' w := by
    intro b
    have hnot : ¬ Covers (B.erase b.1) := hB_min (B.erase b.1) (Finset.card_erase_lt_of_mem b.2)
    have herase_sub : ((B.erase b.1 : Finset V) : Set V) ⊆ A := fun v hv ↦
      hB_sub (Finset.erase_subset b.1 B hv)
    have hnot_all : ¬ ∀ w ∈ J, ∃ b' ∈ B.erase b.1, G.Adj b' w := fun hall ↦
      hnot ⟨herase_sub, hall⟩
    push Not at hnot_all
    obtain ⟨w, hwJ, hnone⟩ := hnot_all
    obtain ⟨b₀, hb₀B, hadj₀⟩ := hB_cov w hwJ
    have hb₀_eq : b₀ = b.1 := by
      by_contra hne
      exact hnone b₀ (Finset.mem_erase.mpr ⟨hne, hb₀B⟩) hadj₀
    exact ⟨w, hwJ, hb₀_eq ▸ hadj₀, hnone⟩
  choose w hw_mem hw_adj hw_none using hpriv
  have hBJ_disj : Disjoint (B : Set V) (J : Set V) :=
    (G.disjoint_externalNeighborSet A).mono hB_sub hJ_sub
  have hb_ne_w : ∀ b₁ b₂ : ↥B, b₁.1 ≠ w b₂ := fun b₁ b₂ heq ↦
    Set.disjoint_left.mp hBJ_disj b₁.2 (heq ▸ hw_mem b₂)
  have hw_inj : Function.Injective w := by
    intro b₁ b₂ heq
    by_contra hne
    exact hw_none b₂ b₁.1 (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hne, b₁.2⟩)
      (heq ▸ hw_adj b₁)
  let edgeFn : ↥B → Sym2 V := fun b ↦ s(b.1, w b)
  have hedge_inj : Function.Injective edgeFn := by
    intro b₁ b₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · exact absurd h1 (hb_ne_w b₁ b₂)
  let M : Finset (Sym2 V) := Finset.univ.map ⟨edgeFn, hedge_inj⟩
  have hB_indep : G.IsIndepSet (B : Set V) := fun u hu v hv ↦
    hS_indep ((lightSubset_subset G μ t S) (hB_sub hu).2)
      ((lightSubset_subset G μ t S) (hB_sub hv).2)
  have hM_touch : G.IsBagTouchingInducedMatching (X x) (M : Set (Sym2 V)) := by
    rw [isBagTouchingInducedMatching_iff]
    refine ⟨?_, fun e he ↦ ?_⟩
    · rw [isInducedMatching_iff]
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩
      · obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he)
        exact hw_adj b
      · obtain ⟨b₁, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₁)
        obtain ⟨b₂, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₂)
        have hb_ne : b₁ ≠ b₂ := fun h ↦ hne (congrArg edgeFn h)
        change u ∈ s(b₁.1, w b₁) at hu
        change v ∈ s(b₂.1, w b₂) at hv
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact ⟨Subtype.coe_ne_coe.mpr hb_ne,
            hB_indep b₁.2 b₂.2 (Subtype.coe_ne_coe.mpr hb_ne)⟩
        · exact ⟨hb_ne_w b₁ b₂,
            hw_none b₂ b₁.1 (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hb_ne, b₁.2⟩)⟩
        · exact ⟨(hb_ne_w b₂ b₁).symm, fun hadj ↦
            hw_none b₁ b₂.1
              (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hb_ne.symm, b₂.2⟩) hadj.symm⟩
        · exact ⟨fun hwEq ↦ hb_ne (hw_inj hwEq),
            hJ_indep (hw_mem b₁) (hw_mem b₂) (fun hwEq ↦ hb_ne (hw_inj hwEq))⟩
    · obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he)
      exact ⟨b.1, Sym2.mem_mk_left b.1 (w b), (hB_sub b.2).1⟩
  have hB_le_μ : #B ≤ μ := by
    have hM_le := (isTreeDecompositionOfInducedMatchingLe_iff.mp hTD).2 x M hM_touch
    simpa [M] using hM_le
  have hJ_biUnion : J ⊆ B.biUnion (fun b ↦ J.filter (G.Adj b)) := fun u hu ↦ by
    obtain ⟨b, hbB, hadj⟩ := hB_cov u hu
    exact Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_filter.mpr ⟨hu, hadj⟩⟩
  have hfilter_lt : ∀ b ∈ B, #(J.filter (G.Adj b)) < lightThreshold μ t := by
    intro b hbB
    have hsub_nbhd : ((J.filter (G.Adj b) : Finset V) : Set V) ⊆ G.neighborSet b :=
      fun u hu ↦ (Finset.mem_filter.mp hu).2
    have hind_nbhd : G.IsIndepSet ((J.filter (G.Adj b) : Finset V) : Set V) :=
      fun _ hu _ hv ↦ hJ_indep (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1
    have hle := card_le_indepNum_induce hsub_nbhd hind_nbhd
    have hlight : IsLightVertex G μ t b := ((mem_lightSubset_iff).mp (hB_sub hbB).2).2
    exact hle.trans_lt (isLightVertex_iff.mp hlight)
  have hcard_J_le : #J ≤ ∑ b ∈ B, #(J.filter (G.Adj b)) :=
    (Finset.card_le_card hJ_biUnion).trans Finset.card_biUnion_le
  have hsum_strict : (∑ b ∈ B, #(J.filter (G.Adj b))) + #B ≤ #B * lightThreshold μ t := by
    calc
      (∑ b ∈ B, #(J.filter (G.Adj b))) + #B
        = ∑ b ∈ B, (#(J.filter (G.Adj b)) + 1) := by simp [Finset.sum_add_distrib]
      _ ≤ ∑ _b ∈ B, lightThreshold μ t := Finset.sum_le_sum fun b hb ↦ hfilter_lt b hb
      _ = #B * lightThreshold μ t := by simp
  have hB_mul_le : #B * lightThreshold μ t ≤ μ * lightThreshold μ t :=
    Nat.mul_le_mul_right _ hB_le_μ
  have hB_pos : 1 ≤ #B := Finset.card_pos.mpr hB_nonempty
  omega

/-! ### 4. Claim 4.3: Cardinality of Heavy Vertices in a Bag -/

/-- **Claim 4.3**: for `1 ≤ t`, if `G` is finite and induced-$K_{t,t}$-free,
`(T, X)` is a tree decomposition of `G` with induced-matching width at most `μ`, and `S` is an
independent set in `G`, then for every node `x : I`,
`(X x ∩ heavySubset G μ t S).ncard < extractMatchingBound μ t`. -/
theorem ncard_bag_inter_heavy_lt {V I : Type*} [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {μ t : ℕ} (ht : 1 ≤ t)
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    (hTD : G.IsTreeDecompositionOfInducedMatchingLe T X μ) {S : Set V}
    (hS_indep : G.IsIndepSet S) (x : I) :
    (X x ∩ heavySubset G μ t S).ncard < extractMatchingBound μ t := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  set m : ℕ := extractMatchingBound μ t
  by_contra hge
  have hm_le : m ≤ (X x ∩ heavySubset G μ t S).ncard := Nat.le_of_not_lt hge
  let H_fin : Finset V := (X x ∩ heavySubset G μ t S).toFinset
  have hH_card : m ≤ #H_fin := by
    rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
  obtain ⟨P_fin, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hH_card
  let e : Fin m ≃ ↥P_fin := (Fintype.equivFinOfCardEq (by simp [hP_card])).symm
  let p : Fin m ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hp_mem : ∀ i : Fin m, p i ∈ X x ∩ heavySubset G μ t S := fun i ↦
    Set.mem_toFinset.mp (hP_sub (e i).2)
  have hex_nbhd : ∀ i : Fin m, ∃ I_i : Set V, I_i ⊆ G.neighborSet (p i) ∧
      G.IsIndepSet I_i ∧ extractIndepBound m t m ≤ I_i.ncard := by
    intro i
    have hheavy : lightThreshold μ t ≤ (G.induce (G.neighborSet (p i))).indepNum :=
      isHeavyVertex_iff.mp ((mem_heavySubset_iff.mp (hp_mem i).2).2)
    rw [lightThreshold_apply] at hheavy
    obtain ⟨A, hA_sub, hA_indep, hA_card⟩ :=
      exists_finset_indepSet_subset_of_le_indepNum_induce hheavy
    exact ⟨(A : Set V), hA_sub, hA_indep, by rw [Set.ncard_coe_finset, hA_card]⟩
  choose I_set hI_sub hI_indep hI_card using hex_nbhd
  obtain ⟨J, hJ_sub, hJ_indep, hJ_inter⟩ :=
    extract_independent_set ht hfree I_set hI_indep hI_card
  let t_set : Fin m → Finset V := fun i ↦ (J ∩ I_set i).toFinset
  have hHall : ∀ U : Finset (Fin m), #U ≤ #(U.biUnion t_set) := by
    intro U
    rcases U.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp
    · calc
        #U ≤ Fintype.card (Fin m) := U.card_le_univ
        _ = m := Fintype.card_fin m
        _ ≤ (J ∩ I_set i₀).ncard := hJ_inter i₀
        _ = #(t_set i₀) := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
        _ ≤ #(U.biUnion t_set) := Finset.card_le_card (Finset.subset_biUnion_of_mem t_set hi₀)
  obtain ⟨q_fn, hq_inj, hq_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t_set).mp hHall
  have hPJ_disj : Disjoint (Set.range p) J := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, rfl⟩ hvJ
    obtain ⟨j, hvIj⟩ := Set.mem_iUnion.mp (hJ_sub hvJ)
    have hadj : G.Adj (p j) (p i) := hI_sub j hvIj
    exact hS_indep ((heavySubset_subset G μ t S) (hp_mem j).2)
      ((heavySubset_subset G μ t S) (hp_mem i).2) (G.ne_of_adj hadj) hadj
  have hP_indep : G.IsIndepSet (Set.range p) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hS_indep ((heavySubset_subset G μ t S) (hp_mem i).2)
      ((heavySubset_subset G μ t S) (hp_mem j).2) hne
  exact false_of_bipartite_bag_matching ht hfree hTD x
    (by rintro _ ⟨i, rfl⟩; exact (hp_mem i).1)
    hP_indep hJ_indep hPJ_disj p ⟨q_fn, hq_inj⟩
    (fun i ↦ ⟨i, rfl⟩)
    (fun i ↦ (Set.mem_toFinset.mp (hq_mem i)).1)
    (fun i ↦ hI_sub i (Set.mem_toFinset.mp (hq_mem i)).2)
    (by rw [Fintype.card_fin])

/-! ### 5. Claim 4.4: Refined Tree Decomposition Construction -/

/-- Refined decomposition tree $T'$ on `I ⊕ ↥L` obtained from `T` by attaching, for each vertex
`s : ↥L`, a new pendant leaf `.inr s` adjacent solely to `.inl (attach s)` (`main.tex` line 242).
-/
def refinedTree {I V : Type*} (T : SimpleGraph I) (L : Set V) (attach : ↥L → I) :
    SimpleGraph (I ⊕ ↥L) where
  Adj z₁ z₂ := match z₁, z₂ with
    | .inl x, .inl y => T.Adj x y
    | .inl x, .inr s => x = attach s
    | .inr s, .inl x => x = attach s
    | .inr _, .inr _ => False
  symm := ⟨by
    intro z₁ z₂ h
    cases z₁ <;> cases z₂ <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨by intro z; cases z <;> simp⟩

/-- Definitional expansion of `refinedTree`. -/
lemma refinedTree_def {I V : Type*} (T : SimpleGraph I) (L : Set V) (attach : ↥L → I) :
    refinedTree T L attach =
      { Adj := fun z₁ z₂ ↦ match z₁, z₂ with
          | .inl x, .inl y => T.Adj x y
          | .inl x, .inr s => x = attach s
          | .inr s, .inl x => x = attach s
          | .inr _, .inr _ => False
        symm := ⟨by
          intro z₁ z₂ h
          cases z₁ <;> cases z₂ <;> simp_all [SimpleGraph.adj_comm]⟩
        loopless := ⟨by intro z; cases z <;> simp⟩ } := by rfl

/-- Adjacency in `refinedTree` between two original nodes `.inl x` and `.inl y`. -/
@[simp]
lemma refinedTree_adj_inl_inl {I V : Type*} {T : SimpleGraph I} {L : Set V} {attach : ↥L → I}
    {x y : I} : (refinedTree T L attach).Adj (.inl x) (.inl y) ↔ T.Adj x y := Iff.rfl

/-- Adjacency in `refinedTree` between an original node `.inl x` and a leaf `.inr s`. -/
@[simp]
lemma refinedTree_adj_inl_inr {I V : Type*} {T : SimpleGraph I} {L : Set V} {attach : ↥L → I}
    {x : I} {s : ↥L} : (refinedTree T L attach).Adj (.inl x) (.inr s) ↔ x = attach s := Iff.rfl

/-- Adjacency in `refinedTree` between a leaf `.inr s` and an original node `.inl x`. -/
@[simp]
lemma refinedTree_adj_inr_inl {I V : Type*} {T : SimpleGraph I} {L : Set V} {attach : ↥L → I}
    {s : ↥L} {x : I} : (refinedTree T L attach).Adj (.inr s) (.inl x) ↔ x = attach s := Iff.rfl

/-- Two attached leaves `.inr s₁` and `.inr s₂` are never adjacent in `refinedTree`. -/
@[simp]
lemma refinedTree_adj_inr_inr {I V : Type*} {T : SimpleGraph I} {L : Set V} {attach : ↥L → I}
    {s₁ s₂ : ↥L} : ¬ (refinedTree T L attach).Adj (.inr s₁) (.inr s₂) := id

/-- Refined bag assignment $\beta'$ on `I ⊕ ↥L`: original nodes `.inl x` receive
`(X x \ L) ∪ G.externalNeighborSet (X x ∩ L)` and attached leaf nodes `.inr s` receive
`G.closedNeighborSet s.1` (`main.tex` lines 244–245). -/
def refinedBag {I V : Type*} (G : SimpleGraph V) (X : I → Set V) (L : Set V) :
    I ⊕ ↥L → Set V
  | .inl x => (X x \ L) ∪ G.externalNeighborSet (X x ∩ L)
  | .inr s => G.closedNeighborSet s.1

/-- Definitional expansion of `refinedBag`. -/
lemma refinedBag_def {I V : Type*} (G : SimpleGraph V) (X : I → Set V) (L : Set V) :
    refinedBag G X L = fun z ↦ match z with
      | .inl x => (X x \ L) ∪ G.externalNeighborSet (X x ∩ L)
      | .inr s => G.closedNeighborSet s.1 := by rfl

/-- Evaluation of `refinedBag` on an original node `.inl x`. -/
@[simp]
lemma refinedBag_inl {I V : Type*} (G : SimpleGraph V) (X : I → Set V) (L : Set V) (x : I) :
    refinedBag G X L (.inl x) = (X x \ L) ∪ G.externalNeighborSet (X x ∩ L) := by rfl

/-- Evaluation of `refinedBag` on an attached leaf `.inr s`. -/
@[simp]
lemma refinedBag_inr {I V : Type*} (G : SimpleGraph V) (X : I → Set V) (L : Set V) (s : ↥L) :
    refinedBag G X L (.inr s) = G.closedNeighborSet s.1 := by rfl

private lemma exists_two_neighbors_of_isCycle {W : Type*} {H : SimpleGraph W} {w : W}
    {q : H.Walk w w} (hq : q.IsCycle) :
    ∃ u₁ u₂ : W, H.Adj w u₁ ∧ H.Adj w u₂ ∧ u₁ ≠ u₂ := by
  rcases q with _ | @⟨_, u₁, _, h₁, r⟩
  · exact (hq.ne_nil rfl).elim
  · have hnot_mem : s(w, u₁) ∉ r.edges := ((Walk.cons_isCycle_iff r h₁).mp hq).2
    generalize hp : r.reverse = p
    rcases p with _ | @⟨_, u₂, _, h₂, r'⟩
    · exact (H.loopless.irrefl w h₁).elim
    · refine ⟨u₁, u₂, h₁, h₂, fun heq ↦ hnot_mem ?_⟩
      have hmem : s(w, u₂) ∈ r.reverse.edges := by simp [hp]
      rw [Walk.edges_reverse, List.mem_reverse, ← heq] at hmem
      exact hmem

private lemma isTree_refinedTree {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (L : Set V)
    (attach : ↥L → I) : (refinedTree T L attach).IsTree := by
  set T' := refinedTree T L attach
  refine ⟨?_, ?_⟩
  · obtain ⟨x₀⟩ := hT.connected.nonempty
    have : Nonempty (I ⊕ ↥L) := ⟨.inl x₀⟩
    let inlHom : T →g T' := ⟨Sum.inl, fun h ↦ h⟩
    have hreach_inl : ∀ x y : I, T'.Reachable (.inl x) (.inl y) := fun x y ↦
      (hT.connected x y).map inlHom
    have hreach_inr : ∀ s : ↥L, T'.Reachable (.inr s) (.inl (attach s)) := fun s ↦
      Adj.reachable (by simp [T'])
    refine Connected.mk (V := I ⊕ ↥L) ?_
    · rintro (x | s₁) (y | s₂)
      · exact hreach_inl x y
      · exact (hreach_inl x (attach s₂)).trans (hreach_inr s₂).symm
      · exact (hreach_inr s₁).trans (hreach_inl (attach s₁) y)
      · exact (hreach_inr s₁).trans ((hreach_inl (attach s₁) (attach s₂)).trans
          (hreach_inr s₂).symm)
  · classical
    let S_inl : Set (I ⊕ ↥L) := Set.range Sum.inl
    let projHom : T'.induce S_inl →g T :=
      { toFun := fun z ↦ z.2.choose
        map_rel' := by
          intro z₁ z₂ hadj
          have h1 := z₁.2.choose_spec
          have h2 := z₂.2.choose_spec
          change T'.Adj z₁.1 z₂.1 at hadj
          rw [← h1, ← h2] at hadj
          exact hadj }
    have hproj_inj : Function.Injective projHom := fun z₁ z₂ hEq ↦ by
      apply Subtype.ext
      rw [← z₁.2.choose_spec, ← z₂.2.choose_spec]
      exact congrArg Sum.inl hEq
    have hAcyc_inl : (T'.induce S_inl).IsAcyclic := hT.isAcyclic.comap projHom hproj_inj
    intro z c hc
    have hw : ∀ w ∈ c.support, w ∈ S_inl := by
      intro w hw
      cases w with
      | inl x => exact ⟨x, rfl⟩
      | inr s =>
        obtain ⟨u₁, u₂, h₁, h₂, hne⟩ := exists_two_neighbors_of_isCycle (hc.rotate hw)
        have hu₁ : u₁ = .inl (attach s) := by cases u₁ <;> simp_all [T']
        have hu₂ : u₂ = .inl (attach s) := by cases u₂ <;> simp_all [T']
        exact (hne (hu₁.trans hu₂.symm)).elim
    let c₀ := c.induce S_inl hw
    have hc₀ : c₀.IsCycle := by
      rw [← Walk.isCycle_map_iff_of_injective (f := (Embedding.induce S_inl).toHom)
        Subtype.coe_injective, Walk.map_induce]
      exact hc
    exact hAcyc_inl _ hc₀

/-- **Claim 4.4**: if `(T, X)` is a tree decomposition of `G`, `L` is an
independent set in `G`, and `attach : ↥L → I` assigns to each `s : ↥L` a bag containing `s.1`,
then `(refinedTree T L attach, refinedBag G X L)` is a tree decomposition of `G`. -/
theorem isTreeDecomposition_refinedTree {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {L : Set V} {attach : ↥L → I} (hTD : G.IsTreeDecomposition T X)
    (hL_indep : G.IsIndepSet L) (hattach : ∀ s : ↥L, s.1 ∈ X (attach s)) :
    G.IsTreeDecomposition (refinedTree T L attach) (refinedBag G X L) := by
  rw [isTreeDecomposition_iff]
  refine ⟨isTree_refinedTree hTD.isTree L attach, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hvL : v ∈ L
    · exact ⟨.inr ⟨v, hvL⟩, G.self_mem_closedNeighborSet v⟩
    · obtain ⟨x, hvx⟩ := hTD.exists_mem_of_vertex v
      exact ⟨.inl x, Or.inl ⟨hvx, hvL⟩⟩
  · intro u v hadj
    by_cases huL : u ∈ L
    · exact ⟨.inr ⟨u, huL⟩, G.self_mem_closedNeighborSet u,
        (G.mem_closedNeighborSet u v).mpr (Or.inr hadj)⟩
    · by_cases hvL : v ∈ L
      · exact ⟨.inr ⟨v, hvL⟩, (G.mem_closedNeighborSet v u).mpr (Or.inr hadj.symm),
          G.self_mem_closedNeighborSet v⟩
      · obtain ⟨x, hux, hvx⟩ := hTD.exists_bag_of_adj hadj
        exact ⟨.inl x, Or.inl ⟨hux, huL⟩, Or.inl ⟨hvx, hvL⟩⟩
  · intro v
    set T' := refinedTree T L attach
    set F_v : Set (I ⊕ ↥L) := {z : I ⊕ ↥L | v ∈ refinedBag G X L z}
    by_cases hvL : v ∈ L
    · have hsub : F_v.Subsingleton := by
        rintro (x₁ | s₁) hz₁ (x₂ | s₂) hz₂
        · rcases hz₁ with ⟨-, hv_not⟩ | ⟨-, u, ⟨-, huL⟩, hadj⟩
          · exact (hv_not hvL).elim
          · exact (hL_indep huL hvL (G.ne_of_adj hadj) hadj).elim
        · rcases hz₁ with ⟨-, hv_not⟩ | ⟨-, u, ⟨-, huL⟩, hadj⟩
          · exact (hv_not hvL).elim
          · exact (hL_indep huL hvL (G.ne_of_adj hadj) hadj).elim
        · rcases hz₂ with ⟨-, hv_not⟩ | ⟨-, u, ⟨-, huL⟩, hadj⟩
          · exact (hv_not hvL).elim
          · exact (hL_indep huL hvL (G.ne_of_adj hadj) hadj).elim
        · rcases (G.mem_closedNeighborSet s₁.1 v).mp hz₁ with hv₁ | hadj₁
          · rcases (G.mem_closedNeighborSet s₂.1 v).mp hz₂ with hv₂ | hadj₂
            · exact congrArg Sum.inr (Subtype.ext (hv₁.symm.trans hv₂))
            · exact (hL_indep s₂.2 hvL (G.ne_of_adj hadj₂) hadj₂).elim
          · exact (hL_indep s₁.2 hvL (G.ne_of_adj hadj₁) hadj₁).elim
      have : Subsingleton ↥F_v := hsub.coe_sort
      exact Preconnected.of_subsingleton
    · let S_v : Set V := insert v {u ∈ L | G.Adj u v}
      have hSv_pre : (G.induce S_v).Preconnected := by
        let v₀ : ↥S_v := ⟨v, Set.mem_insert v _⟩
        have hreach₀ : ∀ a : ↥S_v, (G.induce S_v).Reachable a v₀ := by
          rintro ⟨u, rfl | ⟨_, hadj⟩⟩
          · exact Reachable.refl v₀
          · exact Adj.reachable hadj
        exact fun a b ↦ (hreach₀ a).trans (hreach₀ b).symm
      have hbag_pre : (T.induce (bagFiber X S_v)).Preconnected :=
        hTD.preconnected_bagFiber hSv_pre
      have hinl_iff : ∀ x : I, Sum.inl x ∈ F_v ↔ x ∈ bagFiber X S_v := by
        intro x
        rw [mem_bagFiber_iff]
        simp only [F_v, Set.mem_ofPred_eq, refinedBag_inl, Set.mem_union, Set.mem_sdiff,
          mem_externalNeighborSet_iff, Set.mem_inter_iff, S_v]
        constructor
        · rintro (⟨hvx, -⟩ | ⟨-, u, ⟨hux, huL⟩, hadj⟩)
          · exact ⟨v, hvx, Set.mem_insert v _⟩
          · exact ⟨u, hux, Set.mem_insert_of_mem v ⟨huL, hadj⟩⟩
        · rintro ⟨w, hwx, rfl | ⟨hwL, hadj⟩⟩
          · exact Or.inl ⟨hwx, hvL⟩
          · exact Or.inr ⟨fun h ↦ hvL h.2, w, ⟨hwx, hwL⟩, hadj⟩
      let liftInl : T.induce (bagFiber X S_v) →g T'.induce F_v :=
        ⟨fun x ↦ ⟨.inl x.1, (hinl_iff x.1).mpr x.2⟩, fun h ↦ h⟩
      have hreach_inl : ∀ {x y : I} (hx : .inl x ∈ F_v) (hy : .inl y ∈ F_v),
          (T'.induce F_v).Reachable ⟨.inl x, hx⟩ ⟨.inl y, hy⟩ := fun {x y} hx hy ↦
        (hbag_pre ⟨x, (hinl_iff x).mp hx⟩ ⟨y, (hinl_iff y).mp hy⟩).map liftInl
      have hinr_step : ∀ {s : ↥L} (hs : .inr s ∈ F_v),
          ∃ hatt : .inl (attach s) ∈ F_v,
            (T'.induce F_v).Reachable ⟨.inr s, hs⟩ ⟨.inl (attach s), hatt⟩ := by
        intro s hs
        rcases (G.mem_closedNeighborSet s.1 v).mp hs with rfl | hadj
        · exact (hvL s.2).elim
        · have hatt : .inl (attach s) ∈ F_v := (hinl_iff (attach s)).mpr
            ⟨s.1, hattach s, Set.mem_insert_of_mem v ⟨s.2, hadj⟩⟩
          exact ⟨hatt, Adj.reachable (by simp [T'])⟩
      rintro ⟨x | s₁, hz₁⟩ ⟨y | s₂, hz₂⟩
      · exact hreach_inl hz₁ hz₂
      · obtain ⟨hatt₂, hr₂⟩ := hinr_step hz₂
        exact (hreach_inl hz₁ hatt₂).trans hr₂.symm
      · obtain ⟨hatt₁, hr₁⟩ := hinr_step hz₁
        exact hr₁.trans (hreach_inl hatt₁ hz₂)
      · obtain ⟨hatt₁, hr₁⟩ := hinr_step hz₁
        obtain ⟨hatt₂, hr₂⟩ := hinr_step hz₂
        exact hr₁.trans ((hreach_inl hatt₁ hatt₂).trans hr₂.symm)

/-! ### 6. Claim 4.5: Bounding the Independence Number of the Refined Decomposition -/

/-- **Claim 4.5**: for `1 ≤ μ` and `1 ≤ t`, if `G` is finite and
induced-$K_{t,t}$-free, `(T, X)` is a finite-tree decomposition of `G` with induced-matching width
at most `μ`, and `S` is a maximum-cardinality independent set in `G`, then
`G.treeDecompIndepNum (refinedBag G X (lightSubset G μ t S)) < treeAlphaBound μ t`. -/
theorem treeDecompIndepNum_refinedBag_lt {V I : Type*} [Finite V] [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {μ t : ℕ} (hμ : 1 ≤ μ) (ht : 1 ≤ t)
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    (hTD : G.IsTreeDecompositionOfInducedMatchingLe T X μ) {S : Set V}
    (hS_indep : G.IsIndepSet S) (hS_max : ∀ S' : Set V, G.IsIndepSet S' → S'.ncard ≤ S.ncard) :
    G.treeDecompIndepNum (refinedBag G X (lightSubset G μ t S)) < treeAlphaBound μ t := by
  obtain ⟨x₀⟩ := (isTreeDecompositionOfInducedMatchingLe_iff.mp hTD).1.isTree.connected.nonempty
  have : Nonempty (I ⊕ ↥(lightSubset G μ t S)) := ⟨.inl x₀⟩
  rw [treeDecompIndepNum_lt_iff]
  rintro (x | s)
  · rw [refinedBag_inl, diff_lightSubset_eq_diff_union_inter_heavySubset]
    have h_union₁ := indepNum_induce_union_le G
      ((X x \ S) ∪ (X x ∩ heavySubset G μ t S))
      (G.externalNeighborSet (X x ∩ lightSubset G μ t S))
    have h_union₂ := indepNum_induce_union_le G (X x \ S) (X x ∩ heavySubset G μ t S)
    have h_ncard := indepNum_induce_le_ncard G (X x ∩ heavySubset G μ t S)
    have hclm₁ := indepNum_bag_diff_lt_extractMatchingBound ht hfree hTD hS_indep hS_max x
    have hclm₂ := indepNum_externalNeighborSet_bag_inter_light_lt hμ ht hTD hS_indep x
    have hclm₃ := ncard_bag_inter_heavy_lt ht hfree hTD hS_indep x
    rw [treeAlphaBound_apply]
    omega
  · rw [refinedBag_inr, G.closedNeighborSet_eq_neighborSet_union_singleton s.1]
    have h_union := indepNum_induce_union_le G (G.neighborSet s.1) {s.1}
    have h_sing : (G.induce ({s.1} : Set V)).indepNum ≤ 1 :=
      (indepNum_induce_le_ncard G {s.1}).trans_eq (Set.ncard_singleton s.1)
    have hlight : (G.induce (G.neighborSet s.1)).indepNum < lightThreshold μ t :=
      isLightVertex_iff.mp (mem_lightSubset_iff.mp s.2).2
    have hm_pos : 1 ≤ extractMatchingBound μ t := extractMatchingBound_pos μ t
    have hc_le : lightThreshold μ t ≤ μ * lightThreshold μ t :=
      (Nat.one_mul _).symm.trans_le (Nat.mul_le_mul_right _ hμ)
    rw [treeAlphaBound_apply]
    omega

/-- Combining Claims 4.4 and 4.5: the refined tree decomposition has independence number at most
`treeAlphaBound μ t - 1`. -/
theorem isTreeDecompositionOfIndepLe_refinedTree {V I : Type*} [Finite V] [Finite I]
    {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V} {μ t : ℕ} (hμ : 1 ≤ μ) (ht : 1 ≤ t)
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    (hTD : G.IsTreeDecompositionOfInducedMatchingLe T X μ) {S : Set V}
    (hS_indep : G.IsIndepSet S) (hS_max : ∀ S' : Set V, G.IsIndepSet S' → S'.ncard ≤ S.ncard)
    {attach : ↥(lightSubset G μ t S) → I}
    (hattach : ∀ s : ↥(lightSubset G μ t S), s.1 ∈ X (attach s)) :
    G.IsTreeDecompositionOfIndepLe
      (refinedTree T (lightSubset G μ t S) attach)
      (refinedBag G X (lightSubset G μ t S))
      (treeAlphaBound μ t - 1) := by
  have hL_indep : G.IsIndepSet (lightSubset G μ t S) :=
    fun _ hu _ hv ↦ hS_indep (lightSubset_subset G μ t S hu) (lightSubset_subset G μ t S hv)
  have hTD' := isTreeDecomposition_refinedTree
    (isTreeDecompositionOfInducedMatchingLe_iff.mp hTD).1 hL_indep hattach
  rw [hTD'.isTreeDecompositionOfIndepLe_iff_treeDecompIndepNum_le]
  have hlt := treeDecompIndepNum_refinedBag_lt hμ ht hfree hTD hS_indep hS_max
  omega

end Papers.arxiv_2511_03864
