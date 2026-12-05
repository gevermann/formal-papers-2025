module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Gottesbüren, Nikolai Maas, Dominik
   Rosch, Peter Sanders, Daniel Seemaier, "Linear-Time Multilevel Graph Partitioning via Edge
   Sparsification", arXiv:2504.17615, https://arxiv.org/abs/2504.17615. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17615.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Node-Count Reduction via Label Propagation and 2-Hop Clustering

This module formalizes Section 4.1 (`sec:coarsening-nodes`, `main.tex:319-385`) and the KaMinPar
node-reduction corollary in Section 4.3 (`sec:complete-algorithm`, `main.tex:481-482`) of
*Linear-Time Multilevel Graph Partitioning via Edge Sparsification* (`arXiv:2504.17615`).

## Main definitions

* `heavyClusters`, `lightSingletons`, `lightMultiClusters`: the three-way partition
  `𝒞 = C_h ⊔ C_1 ⊔ C_2` of clusters into heavy (`c(K) > U/2`), light singleton
  (`|K| = 1, c(K) ≤ U/2`), and light multi-node (`|K| ≥ 2, c(K) ≤ U/2`) clusters.
* `avgLightMultiSize`: average cardinality `r = (1/|C_2|) ∑_{K ∈ C_2} |K|` of light multi-node
  clusters.

## Main results

* `card_lightSingletons_le_heavy`: `|C_1| ≤ |C_h|` (`main.tex:362`).
* `card_heavy_add_lightSingletons_le`: `|C_h| + |C_1| ≤ 2 c(V) / U` (`main.tex:364`).
* `twohop_avg_cluster_size_bound`: intermediate average-size bound
  `|𝒞| ≤ |V| / r + 2 (1 - 1/r) c(V) / U` (`main.tex:370`).
* `twohop_analysis` & `twohop_analysis_of_pos`: **Theorem 1** (`\label{thm:twohop_analysis}`,
  `main.tex:343-350`), proving `|𝒞| ≤ |V| / 2 + c(V) / U` on any graph without isolated nodes.
* `twohop_analysis_kaminpar_shrink`: Section 4.3 geometric node-reduction corollary for
  `U = c(V) / (160 k)` when `|V| ≥ α k` with `α > 320` (`main.tex:481-482`).
* `exists_labelPropagation_twoHop_clustering`: constructive existence of a label-propagation and
  2-hop clustering on every finite graph without isolated nodes.
* `twohop_analysis_nonvacuity`, `twohop_sharpness_isolated_nodes`,
  `twohop_sharpness_without_twohop`, `twohop_sharpness_zero_bound`: concrete non-vacuity and
  hypothesis-sharpness witnesses.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2504_17615

universe u

section ClusterTrichotomy

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Heavy clusters `C_h := { K ∈ 𝒞 | c(K) > U / 2 }` (`main.tex:354`). -/
noncomputable def heavyClusters (c : V → ℕ) (U : ℝ)
    (𝒞 : Finpartition (Finset.univ : Finset V)) : Finset (Finset V) := by
  classical
  exact 𝒞.parts.filter fun K ↦ U / 2 < (nodeWeightSum c K : ℝ)

/-- Light singleton clusters `C_1 := { K ∈ 𝒞 | |K| = 1 ∧ c(K) ≤ U / 2 }` (`main.tex:355`). -/
noncomputable def lightSingletons (c : V → ℕ) (U : ℝ)
    (𝒞 : Finpartition (Finset.univ : Finset V)) : Finset (Finset V) := by
  classical
  exact 𝒞.parts.filter fun K ↦ K.card = 1 ∧ (nodeWeightSum c K : ℝ) ≤ U / 2

/-- Light multi-node clusters `C_2 := { K ∈ 𝒞 | |K| ≥ 2 ∧ c(K) ≤ U / 2 }` (`main.tex:355`). -/
noncomputable def lightMultiClusters (c : V → ℕ) (U : ℝ)
    (𝒞 : Finpartition (Finset.univ : Finset V)) : Finset (Finset V) := by
  classical
  exact 𝒞.parts.filter fun K ↦ 2 ≤ K.card ∧ (nodeWeightSum c K : ℝ) ≤ U / 2

/-- Membership in `heavyClusters`. -/
theorem mem_heavyClusters_iff {c : V → ℕ} {U : ℝ}
    {𝒞 : Finpartition (Finset.univ : Finset V)} {K : Finset V} :
    K ∈ heavyClusters c U 𝒞 ↔ K ∈ 𝒞.parts ∧ U / 2 < (nodeWeightSum c K : ℝ) := by
  classical
  simp [heavyClusters]

/-- Membership in `lightSingletons`. -/
theorem mem_lightSingletons_iff {c : V → ℕ} {U : ℝ}
    {𝒞 : Finpartition (Finset.univ : Finset V)} {K : Finset V} :
    K ∈ lightSingletons c U 𝒞 ↔
      K ∈ 𝒞.parts ∧ K.card = 1 ∧ (nodeWeightSum c K : ℝ) ≤ U / 2 := by
  classical
  simp [lightSingletons]

/-- Membership in `lightMultiClusters`. -/
theorem mem_lightMultiClusters_iff {c : V → ℕ} {U : ℝ}
    {𝒞 : Finpartition (Finset.univ : Finset V)} {K : Finset V} :
    K ∈ lightMultiClusters c U 𝒞 ↔
      K ∈ 𝒞.parts ∧ 2 ≤ K.card ∧ (nodeWeightSum c K : ℝ) ≤ U / 2 := by
  classical
  simp [lightMultiClusters]

/-- `heavyClusters` and `lightSingletons` are disjoint. -/
theorem disjoint_heavyClusters_lightSingletons (c : V → ℕ) (U : ℝ)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    Disjoint (heavyClusters c U 𝒞) (lightSingletons c U 𝒞) := by
  rw [Finset.disjoint_left]
  intro K hKh hK1
  have h1 := (mem_heavyClusters_iff.mp hKh).2
  have h2 := (mem_lightSingletons_iff.mp hK1).2.2
  linarith

/-- `heavyClusters ∪ lightSingletons` is disjoint from `lightMultiClusters`. -/
theorem disjoint_heavy_union_lightSingletons_lightMulti (c : V → ℕ) (U : ℝ)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    Disjoint (heavyClusters c U 𝒞 ∪ lightSingletons c U 𝒞) (lightMultiClusters c U 𝒞) := by
  rw [Finset.disjoint_left]
  intro K hK hK2
  obtain ⟨_, hcard2, hle2⟩ := mem_lightMultiClusters_iff.mp hK2
  rcases Finset.mem_union.mp hK with hKh | hK1
  · have hgt := (mem_heavyClusters_iff.mp hKh).2
    linarith
  · have hcard1 := (mem_lightSingletons_iff.mp hK1).2.1
    omega

/-- The three cluster subsets partition `𝒞.parts` (`main.tex:356`). -/
theorem parts_eq_heavy_union_lightSingletons_union_lightMulti (c : V → ℕ) (U : ℝ)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    𝒞.parts = heavyClusters c U 𝒞 ∪ lightSingletons c U 𝒞 ∪ lightMultiClusters c U 𝒞 := by
  ext K
  simp only [Finset.mem_union, mem_heavyClusters_iff, mem_lightSingletons_iff,
    mem_lightMultiClusters_iff]
  constructor
  · intro hK
    have hpos : 1 ≤ K.card := Finset.Nonempty.card_pos (𝒞.nonempty_of_mem_parts hK)
    by_cases hgt : U / 2 < (nodeWeightSum c K : ℝ)
    · exact Or.inl (Or.inl ⟨hK, hgt⟩)
    · have hle : (nodeWeightSum c K : ℝ) ≤ U / 2 := not_lt.mp hgt
      by_cases h1 : K.card = 1
      · exact Or.inl (Or.inr ⟨hK, h1, hle⟩)
      · exact Or.inr ⟨hK, by omega, hle⟩
  · rintro ((⟨hK, _⟩ | ⟨hK, _⟩) | ⟨hK, _⟩) <;> exact hK

/-- Cardinality decomposition `|𝒞| = |C_h| + |C_1| + |C_2|` (`main.tex:368`). -/
theorem card_parts_eq_heavy_add_lightSingletons_add_lightMulti (c : V → ℕ) (U : ℝ)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    𝒞.parts.card =
      (heavyClusters c U 𝒞).card + (lightSingletons c U 𝒞).card +
        (lightMultiClusters c U 𝒞).card := by
  conv_lhs => rw [parts_eq_heavy_union_lightSingletons_union_lightMulti c U 𝒞]
  rw [Finset.card_union_of_disjoint (disjoint_heavy_union_lightSingletons_lightMulti c U 𝒞),
    Finset.card_union_of_disjoint (disjoint_heavyClusters_lightSingletons c U 𝒞)]

/-- Average cluster size `r := (1 / |C_2|) ∑_{K ∈ C_2} |K|` of light multi-node clusters
(`main.tex:357`). -/
noncomputable def avgLightMultiSize (c : V → ℕ) (U : ℝ)
    (𝒞 : Finpartition (Finset.univ : Finset V)) : ℝ :=
  (∑ K ∈ lightMultiClusters c U 𝒞, (K.card : ℝ)) / ((lightMultiClusters c U 𝒞).card : ℝ)

/-- Every nonempty family `C_2` of multi-node clusters has average size `r ≥ 2` (`main.tex:374`). -/
theorem two_le_avgLightMultiSize {c : V → ℕ} {U : ℝ}
    {𝒞 : Finpartition (Finset.univ : Finset V)}
    (hC2 : (lightMultiClusters c U 𝒞).Nonempty) :
    2 ≤ avgLightMultiSize c U 𝒞 := by
  unfold avgLightMultiSize
  have hpos : (0 : ℝ) < ((lightMultiClusters c U 𝒞).card : ℝ) :=
    Nat.cast_pos.mpr hC2.card_pos
  rw [le_div_iff₀ hpos]
  calc
    2 * ((lightMultiClusters c U 𝒞).card : ℝ)
      = ∑ _K ∈ lightMultiClusters c U 𝒞, (2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ K ∈ lightMultiClusters c U 𝒞, (K.card : ℝ) := by
          refine Finset.sum_le_sum fun K hK ↦ ?_
          exact_mod_cast (mem_lightMultiClusters_iff.mp hK).2.1

/-- Vertex count lower bound `|V| ≥ |C_h| + |C_1| + ∑_{K ∈ C_2} |K|`. -/
theorem card_univ_ge_heavy_add_lightSingletons_add_sum_lightMulti (c : V → ℕ) (U : ℝ)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    (heavyClusters c U 𝒞).card + (lightSingletons c U 𝒞).card +
        ∑ K ∈ lightMultiClusters c U 𝒞, K.card ≤ Fintype.card V := by
  have htot : ∑ K ∈ 𝒞.parts, K.card = Fintype.card V := by
    simpa [Finset.card_univ] using 𝒞.sum_card_parts
  rw [← htot]
  conv_rhs => rw [parts_eq_heavy_union_lightSingletons_union_lightMulti c U 𝒞]
  rw [Finset.sum_union (disjoint_heavy_union_lightSingletons_lightMulti c U 𝒞),
    Finset.sum_union (disjoint_heavyClusters_lightSingletons c U 𝒞)]
  have hh : (heavyClusters c U 𝒞).card ≤ ∑ K ∈ heavyClusters c U 𝒞, K.card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun K hK ↦
      Finset.Nonempty.card_pos (𝒞.nonempty_of_mem_parts (mem_heavyClusters_iff.mp hK).1)
  have h1 : (lightSingletons c U 𝒞).card ≤ ∑ K ∈ lightSingletons c U 𝒞, K.card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun K hK ↦
      Finset.Nonempty.card_pos (𝒞.nonempty_of_mem_parts (mem_lightSingletons_iff.mp hK).1)
  omega

/-- Vertex count lower bound `|V| ≥ |C_h| + |C_1| + 2 |C_2|` (`main.tex:358`). -/
theorem card_univ_ge_heavy_add_lightSingletons_add_two_mul_lightMulti (c : V → ℕ) (U : ℝ)
    (𝒞 : Finpartition (Finset.univ : Finset V)) :
    (heavyClusters c U 𝒞).card + (lightSingletons c U 𝒞).card +
        2 * (lightMultiClusters c U 𝒞).card ≤ Fintype.card V := by
  have h2 : 2 * (lightMultiClusters c U 𝒞).card ≤
      ∑ K ∈ lightMultiClusters c U 𝒞, K.card := by
    calc
      2 * (lightMultiClusters c U 𝒞).card
        = ∑ _K ∈ lightMultiClusters c U 𝒞, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ K ∈ lightMultiClusters c U 𝒞, K.card :=
            Finset.sum_le_sum fun K hK ↦ (mem_lightMultiClusters_iff.mp hK).2.1
  have hbase := card_univ_ge_heavy_add_lightSingletons_add_sum_lightMulti c U 𝒞
  omega

/-- Average-size vertex decomposition `|V| ≥ |C_h| + |C_1| + r |C_2|` (`main.tex:358`). -/
theorem card_univ_ge_avg_cluster_decomp {c : V → ℕ} {U : ℝ}
    {𝒞 : Finpartition (Finset.univ : Finset V)}
    (hC2 : (lightMultiClusters c U 𝒞).Nonempty) :
    ((heavyClusters c U 𝒞).card : ℝ) + ((lightSingletons c U 𝒞).card : ℝ) +
        avgLightMultiSize c U 𝒞 * ((lightMultiClusters c U 𝒞).card : ℝ) ≤
      (Fintype.card V : ℝ) := by
  have hne : ((lightMultiClusters c U 𝒞).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hC2.card_pos.ne'
  rw [avgLightMultiSize, div_mul_cancel₀ _ hne]
  have hnat : ((heavyClusters c U 𝒞).card : ℝ) + ((lightSingletons c U 𝒞).card : ℝ) +
      (∑ K ∈ lightMultiClusters c U 𝒞, (K.card : ℝ)) ≤ (Fintype.card V : ℝ) := by
    have h0 := card_univ_ge_heavy_add_lightSingletons_add_sum_lightMulti c U 𝒞
    have h1 : (((heavyClusters c U 𝒞).card + (lightSingletons c U 𝒞).card +
        ∑ K ∈ lightMultiClusters c U 𝒞, K.card : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) :=
      Nat.cast_le.mpr h0
    simpa [Nat.cast_add, Nat.cast_sum] using h1
  exact hnat

/-! ### Favorite-Cluster Injection and Weight Inequality -/

/-- Under label propagation and 2-hop clustering on a graph without isolated nodes, the favorite
cluster map injects `C_1` into `C_h`, yielding `|C_1| ≤ |C_h|` (`main.tex:360-362`) and the
combined weight inequality `c(V) ≥ U |C_1| + (U / 2) (|C_h| - |C_1|)` (`main.tex:363`). -/
private theorem lightSingletons_favorite_injection {G : SimpleGraph V} {c : V → ℕ} {U : ℝ}
    {𝒞 : Finpartition (Finset.univ : Finset V)}
    (hNoIso : NoIsolatedNodes G)
    (hLP : IsLabelPropagationClustering G c U 𝒞)
    (hTH : IsTwoHopClustering G c U 𝒞) :
    ∃ f : Finset V → Finset V,
      (∀ S ∈ lightSingletons c U 𝒞, f S ∈ heavyClusters c U 𝒞) ∧
      Set.InjOn f (lightSingletons c U 𝒞 : Set (Finset V)) ∧
      (∀ S ∈ lightSingletons c U 𝒞,
        U < (nodeWeightSum c S : ℝ) + (nodeWeightSum c (f S) : ℝ)) := by
  classical
  obtain ⟨fav, hfav_adj, hfav_merge⟩ := isTwoHopClustering_iff.mp hTH
  let pick : Finset V → Finset V := fun S ↦
    if h : S.card = 1 then fav (Finset.card_eq_one.mp h).choose else ∅
  refine ⟨pick, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨hS_mem, hS_card, hS_le⟩ := mem_lightSingletons_iff.mp hS
    let v := (Finset.card_eq_one.mp hS_card).choose
    have hSv : S = {v} := (Finset.card_eq_one.mp hS_card).choose_spec
    have hpick : pick S = fav v := by simp [pick, hS_card, v]
    have hv_mem : ({v} : Finset V) ∈ 𝒞.parts := hSv ▸ hS_mem
    obtain ⟨hfav_mem, hfav_cadj⟩ := hfav_adj v hv_mem (noIsolatedNodes_iff.mp hNoIso v)
    have hgtU : U < (nodeWeightSum c (fav v) : ℝ) + (c v : ℝ) :=
      isLabelPropagationClustering_iff.mp hLP v hv_mem (fav v) hfav_mem hfav_cadj
    have hcv_le : (c v : ℝ) ≤ U / 2 := by
      have : nodeWeightSum c S = c v := by rw [hSv, nodeWeightSum_singleton]
      rw [← this]
      exact hS_le
    rw [hpick, mem_heavyClusters_iff]
    exact ⟨hfav_mem, by linarith⟩
  · intro S₁ hS₁ S₂ hS₂ hEq
    obtain ⟨hS₁_mem, hS₁_card, hS₁_le⟩ := mem_lightSingletons_iff.mp hS₁
    obtain ⟨hS₂_mem, hS₂_card, hS₂_le⟩ := mem_lightSingletons_iff.mp hS₂
    let v₁ := (Finset.card_eq_one.mp hS₁_card).choose
    have hS₁v : S₁ = {v₁} := (Finset.card_eq_one.mp hS₁_card).choose_spec
    let v₂ := (Finset.card_eq_one.mp hS₂_card).choose
    have hS₂v : S₂ = {v₂} := (Finset.card_eq_one.mp hS₂_card).choose_spec
    have hp₁ : pick S₁ = fav v₁ := by simp [pick, hS₁_card, v₁]
    have hp₂ : pick S₂ = fav v₂ := by simp [pick, hS₂_card, v₂]
    have hfavEq : fav v₁ = fav v₂ := by rw [← hp₁, ← hp₂, hEq]
    by_contra hne
    have hvne : v₁ ≠ v₂ := fun hv ↦ hne (by rw [hS₁v, hS₂v, hv])
    have hgtU : U < (c v₁ : ℝ) + (c v₂ : ℝ) :=
      hfav_merge v₁ v₂ (hS₁v ▸ hS₁_mem) (hS₂v ▸ hS₂_mem)
        (noIsolatedNodes_iff.mp hNoIso v₁) (noIsolatedNodes_iff.mp hNoIso v₂) hvne hfavEq
    have hc₁ : (c v₁ : ℝ) ≤ U / 2 := by
      have : nodeWeightSum c S₁ = c v₁ := by rw [hS₁v, nodeWeightSum_singleton]
      rw [← this]; exact hS₁_le
    have hc₂ : (c v₂ : ℝ) ≤ U / 2 := by
      have : nodeWeightSum c S₂ = c v₂ := by rw [hS₂v, nodeWeightSum_singleton]
      rw [← this]; exact hS₂_le
    linarith
  · intro S hS
    obtain ⟨hS_mem, hS_card, _⟩ := mem_lightSingletons_iff.mp hS
    let v := (Finset.card_eq_one.mp hS_card).choose
    have hSv : S = {v} := (Finset.card_eq_one.mp hS_card).choose_spec
    have hpick : pick S = fav v := by simp [pick, hS_card, v]
    have hv_mem : ({v} : Finset V) ∈ 𝒞.parts := hSv ▸ hS_mem
    obtain ⟨hfav_mem, hfav_cadj⟩ := hfav_adj v hv_mem (noIsolatedNodes_iff.mp hNoIso v)
    have hgtU : U < (nodeWeightSum c (fav v) : ℝ) + (c v : ℝ) :=
      isLabelPropagationClustering_iff.mp hLP v hv_mem (fav v) hfav_mem hfav_cadj
    rw [hpick, hSv, nodeWeightSum_singleton]
    linarith

/-- Inequality `|C_1| ≤ |C_h|` (`main.tex:362`). -/
theorem card_lightSingletons_le_heavy {G : SimpleGraph V} {c : V → ℕ} {U : ℝ}
    {𝒞 : Finpartition (Finset.univ : Finset V)}
    (hNoIso : NoIsolatedNodes G)
    (hLP : IsLabelPropagationClustering G c U 𝒞)
    (hTH : IsTwoHopClustering G c U 𝒞) :
    (lightSingletons c U 𝒞).card ≤ (heavyClusters c U 𝒞).card := by
  obtain ⟨f, hmaps, hinj, _⟩ := lightSingletons_favorite_injection hNoIso hLP hTH
  exact Finset.card_le_card_of_injOn f (fun S hS ↦ hmaps S hS) hinj

/-- Weight inequality `c(V) ≥ (U / 2) * (|C_h| + |C_1|)` (`main.tex:363`). -/
theorem weight_ge_half_mul_heavy_add_lightSingletons {G : SimpleGraph V} {c : V → ℕ} {U : ℝ}
    {𝒞 : Finpartition (Finset.univ : Finset V)}
    (hNoIso : NoIsolatedNodes G)
    (hLP : IsLabelPropagationClustering G c U 𝒞)
    (hTH : IsTwoHopClustering G c U 𝒞) :
    U / 2 * (((heavyClusters c U 𝒞).card : ℝ) + ((lightSingletons c U 𝒞).card : ℝ)) ≤
      (nodeWeightSum c Finset.univ : ℝ) := by
  classical
  obtain ⟨f, hmaps, hinj, hpair⟩ := lightSingletons_favorite_injection hNoIso hLP hTH
  let F : Finset (Finset V) := (lightSingletons c U 𝒞).image f
  have hF_sub : F ⊆ heavyClusters c U 𝒞 := by
    intro K hK
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hK
    exact hmaps S hS
  have hF_card : F.card = (lightSingletons c U 𝒞).card := Finset.card_image_of_injOn hinj
  have hsub_union : heavyClusters c U 𝒞 ∪ lightSingletons c U 𝒞 ⊆ 𝒞.parts := by
    intro K hK
    rcases Finset.mem_union.mp hK with hKh | hK1
    · exact (mem_heavyClusters_iff.mp hKh).1
    · exact (mem_lightSingletons_iff.mp hK1).1
  have hsum_le :
      (∑ K ∈ heavyClusters c U 𝒞, (nodeWeightSum c K : ℝ)) +
          (∑ S ∈ lightSingletons c U 𝒞, (nodeWeightSum c S : ℝ)) ≤
        (nodeWeightSum c Finset.univ : ℝ) := by
    rw [← Finset.sum_union (disjoint_heavyClusters_lightSingletons c U 𝒞)]
    have htot : (∑ K ∈ 𝒞.parts, (nodeWeightSum c K : ℝ)) =
        (nodeWeightSum c Finset.univ : ℝ) := by
      rw [← Nat.cast_sum, sum_nodeWeightSum_parts]
    rw [← htot]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hsplit_heavy :
      (∑ K ∈ heavyClusters c U 𝒞, (nodeWeightSum c K : ℝ)) =
        (∑ K ∈ F, (nodeWeightSum c K : ℝ)) +
          (∑ K ∈ heavyClusters c U 𝒞 \ F, (nodeWeightSum c K : ℝ)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hF_sub]
  have hsum_F :
      (∑ K ∈ F, (nodeWeightSum c K : ℝ)) =
        ∑ S ∈ lightSingletons c U 𝒞, (nodeWeightSum c (f S) : ℝ) :=
    Finset.sum_image (fun S₁ hS₁ S₂ hS₂ hEq ↦ hinj hS₁ hS₂ hEq)
  have hpair_sum :
      U * ((lightSingletons c U 𝒞).card : ℝ) ≤
        ∑ S ∈ lightSingletons c U 𝒞,
          ((nodeWeightSum c S : ℝ) + (nodeWeightSum c (f S) : ℝ)) := by
    calc
      U * ((lightSingletons c U 𝒞).card : ℝ)
        = ∑ _S ∈ lightSingletons c U 𝒞, U := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ lightSingletons c U 𝒞,
            ((nodeWeightSum c S : ℝ) + (nodeWeightSum c (f S) : ℝ)) :=
            Finset.sum_le_sum fun S hS ↦ le_of_lt (hpair S hS)
  have hrem_sum :
      U / 2 * ((heavyClusters c U 𝒞 \ F).card : ℝ) ≤
        ∑ K ∈ heavyClusters c U 𝒞 \ F, (nodeWeightSum c K : ℝ) := by
    calc
      U / 2 * ((heavyClusters c U 𝒞 \ F).card : ℝ)
        = ∑ _K ∈ heavyClusters c U 𝒞 \ F, (U / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ K ∈ heavyClusters c U 𝒞 \ F, (nodeWeightSum c K : ℝ) :=
            Finset.sum_le_sum fun K hK ↦
              le_of_lt (mem_heavyClusters_iff.mp (Finset.mem_sdiff.mp hK).1).2
  have hcard_sdiff : ((heavyClusters c U 𝒞 \ F).card : ℝ) =
      ((heavyClusters c U 𝒞).card : ℝ) - ((lightSingletons c U 𝒞).card : ℝ) := by
    have hnat : (heavyClusters c U 𝒞 \ F).card + F.card = (heavyClusters c U 𝒞).card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hF_sub]
    have hreal : ((heavyClusters c U 𝒞 \ F).card : ℝ) + (F.card : ℝ) =
        ((heavyClusters c U 𝒞).card : ℝ) := by exact_mod_cast hnat
    rw [hF_card] at hreal
    linarith
  rw [hsplit_heavy, hsum_F] at hsum_le
  rw [Finset.sum_add_distrib] at hpair_sum
  rw [hcard_sdiff] at hrem_sum
  linarith

/-- Combined cluster bound `|C_h| + |C_1| ≤ 2 c(V) / U` (`main.tex:364`). -/
theorem card_heavy_add_lightSingletons_le {G : SimpleGraph V} {c : V → ℕ} {U : ℝ}
    {𝒞 : Finpartition (Finset.univ : Finset V)}
    (hU : 0 < U)
    (hNoIso : NoIsolatedNodes G)
    (hLP : IsLabelPropagationClustering G c U 𝒞)
    (hTH : IsTwoHopClustering G c U 𝒞) :
    ((heavyClusters c U 𝒞).card : ℝ) + ((lightSingletons c U 𝒞).card : ℝ) ≤
      2 * (nodeWeightSum c Finset.univ : ℝ) / U := by
  have hw := weight_ge_half_mul_heavy_add_lightSingletons hNoIso hLP hTH
  rw [le_div_iff₀ hU]
  linarith

/-! ### Theorem 1 (`thm:twohop_analysis`) and Corollaries -/

/-- Elementary convex-combination inequality from `main.tex:373`:
`x a + (1 - x) b ≤ a / 2 + b / 2` whenever `b ≤ a` and `x ≤ 1 / 2`. -/
theorem convex_half_bound {a b x : ℝ} (hba : b ≤ a) (hx : x ≤ 1 / 2) :
    x * a + (1 - x) * b ≤ a / 2 + b / 2 := by
  have h1 : 0 ≤ (1 / 2 - x) * (a - b) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Intermediate average-size bound from `main.tex:367-370`:
`|𝒞| ≤ (1 / r) |V| + 2 (1 - 1 / r) (c(V) / U)` whenever `C_2` is nonempty and `0 < U`. -/
theorem twohop_avg_cluster_size_bound {G : SimpleGraph V} {c : V → ℕ} {U : ℝ}
    {𝒞 : Finpartition (Finset.univ : Finset V)}
    (hU : 0 < U)
    (hNoIso : NoIsolatedNodes G)
    (hLP : IsLabelPropagationClustering G c U 𝒞)
    (hTH : IsTwoHopClustering G c U 𝒞)
    (hC2 : (lightMultiClusters c U 𝒞).Nonempty) :
    (𝒞.parts.card : ℝ) ≤
      (1 / avgLightMultiSize c U 𝒞) * (Fintype.card V : ℝ) +
        2 * (1 - 1 / avgLightMultiSize c U 𝒞) *
          ((nodeWeightSum c Finset.univ : ℝ) / U) := by
  set r := avgLightMultiSize c U 𝒞
  have hr2 : 2 ≤ r := two_le_avgLightMultiSize hC2
  have hr_pos : 0 < r := by linarith
  have hV := card_univ_ge_avg_cluster_decomp hC2
  have hC2_le : ((lightMultiClusters c U 𝒞).card : ℝ) ≤
      (1 / r) * ((Fintype.card V : ℝ) -
        ((heavyClusters c U 𝒞).card : ℝ) - ((lightSingletons c U 𝒞).card : ℝ)) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hr_pos]
    linarith
  have hparts : (𝒞.parts.card : ℝ) =
      ((heavyClusters c U 𝒞).card : ℝ) + ((lightSingletons c U 𝒞).card : ℝ) +
        ((lightMultiClusters c U 𝒞).card : ℝ) := by
    exact_mod_cast card_parts_eq_heavy_add_lightSingletons_add_lightMulti c U 𝒞
  have hsum := card_heavy_add_lightSingletons_le hU hNoIso hLP hTH
  have hcoeff : 0 ≤ 1 - 1 / r := by
    have h1r : 1 / r ≤ 1 := by
      rw [div_le_one hr_pos]
      linarith
    linarith
  have hmul : (1 - 1 / r) * (((heavyClusters c U 𝒞).card : ℝ) +
      ((lightSingletons c U 𝒞).card : ℝ)) ≤
      (1 - 1 / r) * (2 * (nodeWeightSum c Finset.univ : ℝ) / U) :=
    mul_le_mul_of_nonneg_left hsum hcoeff
  calc
    (𝒞.parts.card : ℝ)
      = ((heavyClusters c U 𝒞).card : ℝ) + ((lightSingletons c U 𝒞).card : ℝ) +
          ((lightMultiClusters c U 𝒞).card : ℝ) := hparts
    _ ≤ (1 / r) * (Fintype.card V : ℝ) +
          (1 - 1 / r) * (((heavyClusters c U 𝒞).card : ℝ) +
            ((lightSingletons c U 𝒞).card : ℝ)) := by linarith
    _ ≤ (1 / r) * (Fintype.card V : ℝ) +
          (1 - 1 / r) * (2 * (nodeWeightSum c Finset.univ : ℝ) / U) := by linarith
    _ = (1 / r) * (Fintype.card V : ℝ) +
          2 * (1 - 1 / r) * ((nodeWeightSum c Finset.univ : ℝ) / U) := by ring

/-- Generalized form of **Theorem 1** (`\label{thm:twohop_analysis}`, `main.tex:343-350`):
for any positive cluster weight limit `U > 0` and any nonnegative node weights `c : V → ℕ`, a
clustering produced by size-constrained label propagation and 2-hop clustering on a graph without
isolated nodes has at most `|V| / 2 + c(V) / U` clusters. -/
theorem twohop_analysis_of_pos {G : SimpleGraph V} {c : V → ℕ} {U : ℝ}
    {𝒞 : Finpartition (Finset.univ : Finset V)}
    (hU : 0 < U)
    (hNoIso : NoIsolatedNodes G)
    (hLP : IsLabelPropagationClustering G c U 𝒞)
    (hTH : IsTwoHopClustering G c U 𝒞) :
    (𝒞.parts.card : ℝ) ≤
      (Fintype.card V : ℝ) / 2 + (nodeWeightSum c Finset.univ : ℝ) / U := by
  have hparts : (𝒞.parts.card : ℝ) =
      ((heavyClusters c U 𝒞).card : ℝ) + ((lightSingletons c U 𝒞).card : ℝ) +
        ((lightMultiClusters c U 𝒞).card : ℝ) := by
    exact_mod_cast card_parts_eq_heavy_add_lightSingletons_add_lightMulti c U 𝒞
  have hV : ((heavyClusters c U 𝒞).card : ℝ) + ((lightSingletons c U 𝒞).card : ℝ) +
      2 * ((lightMultiClusters c U 𝒞).card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast card_univ_ge_heavy_add_lightSingletons_add_two_mul_lightMulti c U 𝒞
  have hsum := card_heavy_add_lightSingletons_le hU hNoIso hLP hTH
  have hdiv : 2 * (nodeWeightSum c Finset.univ : ℝ) / U =
      2 * ((nodeWeightSum c Finset.univ : ℝ) / U) := by ring
  linarith

/-- **Theorem 1** (`\label{thm:twohop_analysis}`, `main.tex:343-350`):
on any finite nonempty graph `G` without isolated nodes and positive node weights `c : V → ℕ_{>0}`,
the number of clusters obtained by size-constrained label propagation and 2-hop clustering with
maximal cluster weight `U ≥ 2 c(V) / |V|` satisfies
`|𝒞| ≤ (1 / 2) |V| + c(V) / U`. -/
theorem twohop_analysis [Nonempty V] {G : SimpleGraph V} {c : V → ℕ} {U : ℝ}
    {𝒞 : Finpartition (Finset.univ : Finset V)}
    (hc : ∀ v : V, 0 < c v)
    (hU : 2 * (nodeWeightSum c Finset.univ : ℝ) / (Fintype.card V : ℝ) ≤ U)
    (hNoIso : NoIsolatedNodes G)
    (hLP : IsLabelPropagationClustering G c U 𝒞)
    (hTH : IsTwoHopClustering G c U 𝒞) :
    (𝒞.parts.card : ℝ) ≤
      (Fintype.card V : ℝ) / 2 + (nodeWeightSum c Finset.univ : ℝ) / U := by
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : (0 : ℝ) < (nodeWeightSum c Finset.univ : ℝ) :=
    Nat.cast_pos.mpr (nodeWeightSum_pos hc Finset.univ_nonempty)
  have hU_pos : 0 < U := lt_of_lt_of_le (by positivity) hU
  by_cases hC2 : (lightMultiClusters c U 𝒞).Nonempty
  · have hstep := twohop_avg_cluster_size_bound hU_pos hNoIso hLP hTH hC2
    have hr2 : 2 ≤ avgLightMultiSize c U 𝒞 := two_le_avgLightMultiSize hC2
    have hx : 1 / avgLightMultiSize c U 𝒞 ≤ 1 / 2 := by
      rw [one_div_le_one_div (by linarith) (by positivity)]
      exact hr2
    have hba : 2 * (nodeWeightSum c Finset.univ : ℝ) / U ≤ (Fintype.card V : ℝ) := by
      rw [div_le_iff₀ hU_pos]
      have hU' := (div_le_iff₀ hV_pos).mp hU
      linarith
    have hconv := convex_half_bound hba hx
    have hrew : 2 * (1 - 1 / avgLightMultiSize c U 𝒞) * ((nodeWeightSum c Finset.univ : ℝ) / U) =
        (1 - 1 / avgLightMultiSize c U 𝒞) * (2 * (nodeWeightSum c Finset.univ : ℝ) / U) := by
      ring
    calc
      (𝒞.parts.card : ℝ)
        ≤ (1 / avgLightMultiSize c U 𝒞) * (Fintype.card V : ℝ) +
            (1 - 1 / avgLightMultiSize c U 𝒞) *
              (2 * (nodeWeightSum c Finset.univ : ℝ) / U) := by linarith
      _ ≤ (Fintype.card V : ℝ) / 2 +
            (2 * (nodeWeightSum c Finset.univ : ℝ) / U) / 2 := hconv
      _ = (Fintype.card V : ℝ) / 2 + (nodeWeightSum c Finset.univ : ℝ) / U := by ring
  · exact twohop_analysis_of_pos hU_pos hNoIso hLP hTH

/-- Section 4.3 KaMinPar node-reduction corollary (`main.tex:481-482`):
with cluster weight limit `U = c(V) / (160 k)`, whenever `|V| ≥ α k` with `α ≥ 320`,
Theorem 1 yields `|𝒞| ≤ (1 / 2 + 160 / α) |V|` (a constant geometric shrink factor `< 1` for
every `α > 320`). -/
theorem twohop_analysis_kaminpar_shrink [Nonempty V] {G : SimpleGraph V} {c : V → ℕ}
    {k : ℕ} {α : ℝ} {𝒞 : Finpartition (Finset.univ : Finset V)}
    (hc : ∀ v : V, 0 < c v)
    (hk : 0 < k)
    (hα : 320 ≤ α)
    (hVα : α * (k : ℝ) ≤ (Fintype.card V : ℝ))
    (hNoIso : NoIsolatedNodes G)
    (hLP : IsLabelPropagationClustering G c
      ((nodeWeightSum c Finset.univ : ℝ) / (160 * (k : ℝ))) 𝒞)
    (hTH : IsTwoHopClustering G c
      ((nodeWeightSum c Finset.univ : ℝ) / (160 * (k : ℝ))) 𝒞) :
    (𝒞.parts.card : ℝ) ≤ (1 / 2 + 160 / α) * (Fintype.card V : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hα_pos : 0 < α := by linarith
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : (0 : ℝ) < (nodeWeightSum c Finset.univ : ℝ) :=
    Nat.cast_pos.mpr (nodeWeightSum_pos hc Finset.univ_nonempty)
  have hU : 2 * (nodeWeightSum c Finset.univ : ℝ) / (Fintype.card V : ℝ) ≤
      (nodeWeightSum c Finset.univ : ℝ) / (160 * (k : ℝ)) := by
    rw [div_le_div_iff₀ hV_pos (by positivity)]
    have h320 : 320 * (k : ℝ) ≤ (Fintype.card V : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hα hk_pos.le) hVα
    nlinarith
  have hthm := twohop_analysis hc hU hNoIso hLP hTH
  have hdiv : (nodeWeightSum c Finset.univ : ℝ) /
      ((nodeWeightSum c Finset.univ : ℝ) / (160 * (k : ℝ))) = 160 * (k : ℝ) := by
    field_simp
  rw [hdiv] at hthm
  have hk_le : 160 * (k : ℝ) ≤ (160 / α) * (Fintype.card V : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos]
    nlinarith
  linarith

/-- Strict node-count reduction for `U = c(V) / (160 k)` whenever `|V| > 320 k`
(`main.tex:481-482`). -/
theorem twohop_analysis_kaminpar_lt [Nonempty V] {G : SimpleGraph V} {c : V → ℕ}
    {k : ℕ} {𝒞 : Finpartition (Finset.univ : Finset V)}
    (hc : ∀ v : V, 0 < c v)
    (hk : 0 < k)
    (hV320 : 320 * (k : ℝ) < (Fintype.card V : ℝ))
    (hNoIso : NoIsolatedNodes G)
    (hLP : IsLabelPropagationClustering G c
      ((nodeWeightSum c Finset.univ : ℝ) / (160 * (k : ℝ))) 𝒞)
    (hTH : IsTwoHopClustering G c
      ((nodeWeightSum c Finset.univ : ℝ) / (160 * (k : ℝ))) 𝒞) :
    (𝒞.parts.card : ℝ) < (Fintype.card V : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc_pos : (0 : ℝ) < (nodeWeightSum c Finset.univ : ℝ) :=
    Nat.cast_pos.mpr (nodeWeightSum_pos hc Finset.univ_nonempty)
  have hU_pos : 0 < (nodeWeightSum c Finset.univ : ℝ) / (160 * (k : ℝ)) :=
    div_pos hc_pos (mul_pos (by norm_num) hk_pos)
  have hthm := twohop_analysis_of_pos hU_pos hNoIso hLP hTH
  have hdiv : (nodeWeightSum c Finset.univ : ℝ) /
      ((nodeWeightSum c Finset.univ : ℝ) / (160 * (k : ℝ))) = 160 * (k : ℝ) := by
    field_simp
  rw [hdiv] at hthm
  linarith

/-! ### Constructive Existence of Label-Propagation and 2-Hop Clusterings -/

/-- Merging two distinct clusters `A, B ∈ 𝒞.parts` produces a coarser `Finpartition` with one fewer
cluster. -/
private def mergeTwoClusters (𝒞 : Finpartition (Finset.univ : Finset V))
    {A B : Finset V} (hA : A ∈ 𝒞.parts) (hB : B ∈ 𝒞.parts) :
    Finpartition (Finset.univ : Finset V) where
  parts := insert (A ∪ B) ((𝒞.parts.erase A).erase B)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    change Disjoint X Y
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hX hY
    rcases hX with rfl | ⟨hXB, hXA, hX_mem⟩ <;> rcases hY with rfl | ⟨hYB, hYA, hY_mem⟩
    · exact (hXY rfl).elim
    · exact Finset.disjoint_union_left.mpr
        ⟨𝒞.supIndep.pairwiseDisjoint hA hY_mem (Ne.symm hYA),
         𝒞.supIndep.pairwiseDisjoint hB hY_mem (Ne.symm hYB)⟩
    · exact Finset.disjoint_union_right.mpr
        ⟨𝒞.supIndep.pairwiseDisjoint hX_mem hA hXA,
         𝒞.supIndep.pairwiseDisjoint hX_mem hB hXB⟩
    · exact 𝒞.supIndep.pairwiseDisjoint hX_mem hY_mem hXY
  sup_parts := by
    ext v
    simp only [Finset.mem_univ, iff_true, Finset.mem_sup, id_eq]
    obtain ⟨C, hC, hvC⟩ := 𝒞.exists_mem (Finset.mem_univ v)
    by_cases hCA : C = A
    · exact ⟨A ∪ B, Finset.mem_insert_self _ _, Finset.mem_union_left B (hCA ▸ hvC)⟩
    · by_cases hCB : C = B
      · exact ⟨A ∪ B, Finset.mem_insert_self _ _, Finset.mem_union_right A (hCB ▸ hvC)⟩
      · exact ⟨C, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨hCB, Finset.mem_erase.mpr ⟨hCA, hC⟩⟩), hvC⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase, not_or]
    refine ⟨?_, fun ⟨_, _, h⟩ ↦ 𝒞.empty_notMem_parts h⟩
    intro hAB
    have hAempty : A = ∅ := (Finset.union_eq_empty.mp hAB.symm).1
    exact 𝒞.ne_empty hA hAempty

private theorem card_mergeTwoClusters_lt (𝒞 : Finpartition (Finset.univ : Finset V))
    {A B : Finset V} (hA : A ∈ 𝒞.parts) (hB : B ∈ 𝒞.parts) (hne : A ≠ B) :
    (mergeTwoClusters 𝒞 hA hB).parts.card < 𝒞.parts.card := by
  have hnot : A ∪ B ∉ (𝒞.parts.erase A).erase B := by
    intro hmem
    have hmem1 := Finset.mem_erase.mp hmem
    have hmem2 := Finset.mem_erase.mp hmem1.2
    obtain ⟨v, hv⟩ := 𝒞.nonempty_of_mem_parts hA
    exact Finset.disjoint_left.mp (𝒞.supIndep.pairwiseDisjoint hA hmem2.2 hmem2.1.symm)
      hv (Finset.mem_union_left B hv)
  have hB_in : B ∈ 𝒞.parts.erase A := Finset.mem_erase.mpr ⟨hne.symm, hB⟩
  have h1 : (mergeTwoClusters 𝒞 hA hB).parts.card =
      ((𝒞.parts.erase A).erase B).card + 1 := Finset.card_insert_of_notMem hnot
  have h2 : ((𝒞.parts.erase A).erase B).card + 1 = (𝒞.parts.erase A).card :=
    Finset.card_erase_add_one hB_in
  have h3 : (𝒞.parts.erase A).card + 1 = 𝒞.parts.card :=
    Finset.card_erase_add_one hA
  omega

/-- On every finite graph without isolated nodes, any node weights `c : V → ℕ`, and any cluster
weight threshold `U : ℝ`, greedy merging terminates at a clustering satisfying both
`IsLabelPropagationClustering` and `IsTwoHopClustering`. -/
theorem exists_labelPropagation_twoHop_clustering (G : SimpleGraph V) (c : V → ℕ) (U : ℝ)
    (hNoIso : NoIsolatedNodes G) :
    ∃ 𝒞 : Finpartition (Finset.univ : Finset V),
      IsLabelPropagationClustering G c U 𝒞 ∧ IsTwoHopClustering G c U 𝒞 := by
  classical
  suffices h : ∀ n : ℕ, ∀ 𝒞 : Finpartition (Finset.univ : Finset V), 𝒞.parts.card = n →
      ∃ 𝒞' : Finpartition (Finset.univ : Finset V),
        IsLabelPropagationClustering G c U 𝒞' ∧ IsTwoHopClustering G c U 𝒞' from
    h (⊥ : Finpartition (Finset.univ : Finset V)).parts.card ⊥ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒞 hcard
    by_cases hLP : IsLabelPropagationClustering G c U 𝒞
    · by_cases hMerge2 :
          ∃ v₁ v₂ : V, ({v₁} : Finset V) ∈ 𝒞.parts ∧ ({v₂} : Finset V) ∈ 𝒞.parts ∧
            v₁ ≠ v₂ ∧ (∃ K ∈ 𝒞.parts, ClustersAdj G {v₁} K ∧ ClustersAdj G {v₂} K) ∧
            (c v₁ : ℝ) + (c v₂ : ℝ) ≤ U
      · obtain ⟨v₁, v₂, h1, h2, hvne, _, _⟩ := hMerge2
        have hne : ({v₁} : Finset V) ≠ {v₂} := fun hEq ↦ hvne (Finset.singleton_injective hEq)
        let 𝒞' := mergeTwoClusters 𝒞 h1 h2
        exact ih 𝒞'.parts.card (hcard ▸ card_mergeTwoClusters_lt 𝒞 h1 h2 hne) 𝒞' rfl
      · refine ⟨𝒞, hLP, isTwoHopClustering_iff.mpr ?_⟩
        have hadj_exists : ∀ v : V, ({v} : Finset V) ∈ 𝒞.parts →
            ∃ K ∈ 𝒞.parts, ClustersAdj G {v} K := by
          intro v _
          obtain ⟨u, huv⟩ := noIsolatedNodes_iff.mp hNoIso v
          refine ⟨𝒞.part u, 𝒞.part_mem.mpr (Finset.mem_univ u), clustersAdj_iff.mpr ⟨?_,
            v, Finset.mem_singleton_self v, u, 𝒞.mem_part_self.mpr (Finset.mem_univ u), huv⟩⟩
          intro hEq
          have hu_in : u ∈ ({v} : Finset V) := hEq ▸ (𝒞.mem_part_self.mpr (Finset.mem_univ u))
          exact huv.ne (Finset.mem_singleton.mp hu_in).symm
        let fav : V → Finset V := fun v ↦
          if hv : ({v} : Finset V) ∈ 𝒞.parts then (hadj_exists v hv).choose else ∅
        refine ⟨fav, ?_, ?_⟩
        · intro v hv _
          simpa [fav, hv] using (hadj_exists v hv).choose_spec
        · intro v₁ v₂ h1 h2 _ _ hvne hfavEq
          by_contra hle
          apply hMerge2
          have hf1 := (hadj_exists v₁ h1).choose_spec
          have hf2 := (hadj_exists v₂ h2).choose_spec
          have hfav1 : fav v₁ = (hadj_exists v₁ h1).choose := by simp [fav, h1]
          have hfav2 : fav v₂ = (hadj_exists v₂ h2).choose := by simp [fav, h2]
          refine ⟨v₁, v₂, h1, h2, hvne,
            ⟨fav v₁, hfav1 ▸ hf1.1, hfav1 ▸ hf1.2, hfavEq ▸ hfav2 ▸ hf2.2⟩,
            not_lt.mp hle⟩
    · rw [isLabelPropagationClustering_iff] at hLP
      push Not at hLP
      obtain ⟨v, hv, K, hK, hAdj, _⟩ := hLP
      have hne : ({v} : Finset V) ≠ K := (clustersAdj_iff.mp hAdj).1
      let 𝒞' := mergeTwoClusters 𝒞 hv hK
      exact ih 𝒞'.parts.card (hcard ▸ card_mergeTwoClusters_lt 𝒞 hv hK hne) 𝒞' rfl

end ClusterTrichotomy

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Concrete 6-vertex graph modeled after Figure 1 (`main.tex:336-341`), with vertex `0` adjacent to
`1, 2, 3`, edge `4-5`, and edge `2-4`. -/
private def fig1Graph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(4, 5), s(2, 4)}

private def fig1Weights : Fin 6 → ℕ := fun i ↦ if i = 0 then 4 else 1

private def fig1Clustering : Finpartition (Finset.univ : Finset (Fin 6)) where
  parts := {{0}, {1}, {2, 3}, {4, 5}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    change Disjoint X Y
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
      first | exact (hXY rfl).elim | decide
  sup_parts := by decide
  bot_notMem := by decide

private theorem fig1Clustering_singleton_mem {v : Fin 6}
    (hv : ({v} : Finset (Fin 6)) ∈ fig1Clustering.parts) : v = 0 ∨ v = 1 := by
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hv (by decide)
  · exact absurd hv (by decide)
  · exact absurd hv (by decide)
  · exact absurd hv (by decide)

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 1** (`twohop_analysis`)
on a 6-vertex graph where all three cluster classes `C_h = {{0}}`, `C_1 = {{1}}`, and
`C_2 = {{2, 3}, {4, 5}}` are simultaneously nonempty. -/
theorem twohop_analysis_nonvacuity :
    ∃ (G : SimpleGraph (Fin 6)) (c : Fin 6 → ℕ) (U : ℝ)
      (𝒞 : Finpartition (Finset.univ : Finset (Fin 6))),
      (∀ v : Fin 6, 0 < c v) ∧
      2 * (nodeWeightSum c Finset.univ : ℝ) / (Fintype.card (Fin 6) : ℝ) ≤ U ∧
      NoIsolatedNodes G ∧
      IsLabelPropagationClustering G c U 𝒞 ∧
      IsTwoHopClustering G c U 𝒞 ∧
      (heavyClusters c U 𝒞).Nonempty ∧
      (lightSingletons c U 𝒞).Nonempty ∧
      (lightMultiClusters c U 𝒞).Nonempty ∧
      (𝒞.parts.card : ℝ) ≤
        (Fintype.card (Fin 6) : ℝ) / 2 + (nodeWeightSum c Finset.univ : ℝ) / U := by
  have hsum : nodeWeightSum fig1Weights Finset.univ = 9 := by
    rw [nodeWeightSum_eq_sum]; decide
  refine ⟨fig1Graph, fig1Weights, 4, fig1Clustering, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · rw [hsum, Fintype.card_fin]
    norm_num
  · rw [noIsolatedNodes_iff]
    intro v
    fin_cases v
    · exact ⟨1, by simp [fig1Graph]⟩
    · exact ⟨0, by simp [fig1Graph]⟩
    · exact ⟨0, by simp [fig1Graph]⟩
    · exact ⟨0, by simp [fig1Graph]⟩
    · exact ⟨5, by simp [fig1Graph]⟩
    · exact ⟨4, by simp [fig1Graph]⟩
  · rw [isLabelPropagationClustering_iff]
    intro v hv K hK hAdj
    rcases fig1Clustering_singleton_mem hv with rfl | rfl
    · have hKpos : 1 ≤ nodeWeightSum fig1Weights K :=
        nodeWeightSum_pos (fun x ↦ by fin_cases x <;> decide)
          (fig1Clustering.nonempty_of_mem_parts hK)
      have hc0 : fig1Weights 0 = 4 := rfl
      have hKposR : (1 : ℝ) ≤ (nodeWeightSum fig1Weights K : ℝ) := by exact_mod_cast hKpos
      rw [hc0, Nat.cast_ofNat]; linarith [hKposR]
    · have hK0 : K = {0} := by
        obtain ⟨_, u, hu, w, hw, hadj⟩ := clustersAdj_iff.mp hAdj
        have hu1 : u = 1 := Finset.mem_singleton.mp hu
        subst hu1
        have hw0 : w = 0 := by
          fin_cases w <;> simp [fig1Graph] at hadj ⊢
        subst hw0
        have hKmem : K ∈ ({{0}, {1}, {2, 3}, {4, 5}} : Finset (Finset (Fin 6))) := hK
        simp only [Finset.mem_insert, Finset.mem_singleton] at hKmem
        rcases hKmem with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd hw (by decide)
        · exact absurd hw (by decide)
        · exact absurd hw (by decide)
      subst hK0
      have hw0 : nodeWeightSum fig1Weights {0} = 4 := by
        rw [nodeWeightSum_singleton]; rfl
      have hc1 : fig1Weights 1 = 1 := rfl
      rw [hw0, hc1]; norm_num
  · rw [isTwoHopClustering_iff]
    refine ⟨fun v ↦ if v = 0 then {1} else {0}, ?_, ?_⟩
    · intro v hv _
      rcases fig1Clustering_singleton_mem hv with rfl | rfl
      · refine ⟨by decide, clustersAdj_iff.mpr ⟨by decide,
          0, Finset.mem_singleton_self 0, 1, Finset.mem_singleton_self 1, by simp [fig1Graph]⟩⟩
      · refine ⟨by decide, clustersAdj_iff.mpr ⟨by decide,
          1, Finset.mem_singleton_self 1, 0, Finset.mem_singleton_self 0, by simp [fig1Graph]⟩⟩
    · intro v₁ v₂ h1 h2 _ _ hvne hfav
      rcases fig1Clustering_singleton_mem h1 with rfl | rfl <;>
        rcases fig1Clustering_singleton_mem h2 with rfl | rfl
      · exact (hvne rfl).elim
      · exfalso; simp at hfav
      · exfalso; simp at hfav
      · exact (hvne rfl).elim
  · refine ⟨{0}, mem_heavyClusters_iff.mpr ⟨by decide, ?_⟩⟩
    rw [nodeWeightSum_singleton]; norm_num [fig1Weights]
  · refine ⟨{1}, mem_lightSingletons_iff.mpr ⟨by decide, by decide, ?_⟩⟩
    rw [nodeWeightSum_singleton]; norm_num [fig1Weights]
  · refine ⟨{2, 3}, mem_lightMultiClusters_iff.mpr ⟨by decide, by decide, ?_⟩⟩
    have hw23 : nodeWeightSum fig1Weights {2, 3} = 2 := by
      rw [nodeWeightSum_eq_sum]; decide
    rw [hw23]; norm_num
  · have hcard : fig1Clustering.parts.card = 4 := by decide
    rw [hsum, hcard, Fintype.card_fin]
    norm_num

/-- Hypothesis sharpness for **Theorem 1** (`main.tex:377-378`): dropping `NoIsolatedNodes` breaks
the bound (edgeless 4-vertex graph with unit weights and `U = 4`). -/
theorem twohop_sharpness_isolated_nodes :
    let G : SimpleGraph (Fin 4) := ⊥
    let c : Fin 4 → ℕ := fun _ ↦ 1
    let U : ℝ := 4
    let 𝒞 : Finpartition (Finset.univ : Finset (Fin 4)) := ⊥
    (∀ v, 0 < c v) ∧
    2 * (nodeWeightSum c Finset.univ : ℝ) / (Fintype.card (Fin 4) : ℝ) ≤ U ∧
    IsLabelPropagationClustering G c U 𝒞 ∧
    IsTwoHopClustering G c U 𝒞 ∧
    (Fintype.card (Fin 4) : ℝ) / 2 + (nodeWeightSum c Finset.univ : ℝ) / U <
      (𝒞.parts.card : ℝ) := by
  have hsum : nodeWeightSum (fun _ : Fin 4 ↦ 1) Finset.univ = 4 := by
    rw [nodeWeightSum_eq_sum]; decide
  refine ⟨fun _ ↦ Nat.one_pos, ?_, ?_, ?_, ?_⟩
  · rw [hsum, Fintype.card_fin]; norm_num
  · rw [isLabelPropagationClustering_iff]
    intro v _ K _ hAdj
    obtain ⟨_, _, _, _, _, hadj⟩ := clustersAdj_iff.mp hAdj
    exact hadj.elim
  · rw [isTwoHopClustering_iff]
    refine ⟨fun _ ↦ ∅, ?_, ?_⟩
    · intro _ _ ⟨_, hadj⟩; exact hadj.elim
    · intro _ _ _ _ ⟨_, hadj⟩ _ _ _; exact hadj.elim
  · have hcard : (⊥ : Finpartition (Finset.univ : Finset (Fin 4))).parts.card = 4 := by simp
    rw [hsum, hcard, Fintype.card_fin]; norm_num

/-- Hypothesis sharpness for **Theorem 1** (`main.tex:327`): size-constrained label propagation
alone without 2-hop clustering breaks the bound on a star graph `K_{1,4}`. -/
theorem twohop_sharpness_without_twohop :
    let G : SimpleGraph (Fin 5) :=
      SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(0, 4)}
    let c : Fin 5 → ℕ := fun i ↦ if i = 0 then 4 else 1
    let U : ℝ := 4
    let 𝒞 : Finpartition (Finset.univ : Finset (Fin 5)) := ⊥
    (∀ v, 0 < c v) ∧
    2 * (nodeWeightSum c Finset.univ : ℝ) / (Fintype.card (Fin 5) : ℝ) ≤ U ∧
    NoIsolatedNodes G ∧
    IsLabelPropagationClustering G c U 𝒞 ∧
    ¬ IsTwoHopClustering G c U 𝒞 ∧
    (Fintype.card (Fin 5) : ℝ) / 2 + (nodeWeightSum c Finset.univ : ℝ) / U <
      (𝒞.parts.card : ℝ) := by
  dsimp only
  set G : SimpleGraph (Fin 5) :=
    SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(0, 4)}
  set c : Fin 5 → ℕ := fun i ↦ if i = 0 then 4 else 1
  set 𝒞 : Finpartition (Finset.univ : Finset (Fin 5)) := ⊥
  have hsum : nodeWeightSum c Finset.univ = 8 := by
    rw [nodeWeightSum_eq_sum]; decide
  have hNoIso : NoIsolatedNodes G := by
    rw [noIsolatedNodes_iff]
    intro v
    fin_cases v
    · exact ⟨1, by simp [G]⟩
    · exact ⟨0, by simp [G]⟩
    · exact ⟨0, by simp [G]⟩
    · exact ⟨0, by simp [G]⟩
    · exact ⟨0, by simp [G]⟩
  refine ⟨fun v ↦ by fin_cases v <;> decide, ?_, hNoIso, ?_, ?_, ?_⟩
  · rw [hsum, Fintype.card_fin]; norm_num
  · rw [isLabelPropagationClustering_iff]
    intro v _ K hK hAdj
    obtain ⟨_, u, hu, w, hw, hadj⟩ := clustersAdj_iff.mp hAdj
    have huv : u = v := Finset.mem_singleton.mp hu
    subst huv
    obtain ⟨x, _, hKx⟩ := Finpartition.mem_bot_iff.mp hK
    have hwx : w = x := by
      rw [← hKx] at hw
      exact Finset.mem_singleton.mp hw
    subst hwx
    rw [← hKx, nodeWeightSum_singleton]
    have h0 : u = 0 ∨ w = 0 := by
      fin_cases u <;> fin_cases w <;> simp [G] at hadj ⊢
    rcases h0 with rfl | rfl
    · have hwpos : 1 ≤ c w := by fin_cases w <;> decide
      have hwR : (1 : ℝ) ≤ (c w : ℝ) := by exact_mod_cast hwpos
      have hc0 : c 0 = 4 := rfl
      rw [hc0, Nat.cast_ofNat]; linarith [hwR]
    · have hupos : 1 ≤ c u := by fin_cases u <;> decide
      have huR : (1 : ℝ) ≤ (c u : ℝ) := by exact_mod_cast hupos
      have hc0 : c 0 = 4 := rfl
      rw [hc0, Nat.cast_ofNat]; linarith [huR]
  · intro hTH
    obtain ⟨fav, hfav_adj, hfav_merge⟩ := isTwoHopClustering_iff.mp hTH
    have hmem1 : ({1} : Finset (Fin 5)) ∈ 𝒞.parts :=
      Finpartition.mem_bot_iff.mpr ⟨1, Finset.mem_univ 1, rfl⟩
    have hmem2 : ({2} : Finset (Fin 5)) ∈ 𝒞.parts :=
      Finpartition.mem_bot_iff.mpr ⟨2, Finset.mem_univ 2, rfl⟩
    have hfav_eq_zero : ∀ i : Fin 5, i ≠ 0 → ({i} : Finset (Fin 5)) ∈ 𝒞.parts →
        fav i = {0} := by
      intro i hi hmemi
      obtain ⟨hfav_mem, hcadj⟩ := hfav_adj i hmemi (noIsolatedNodes_iff.mp hNoIso i)
      obtain ⟨_, u, hu, w, hw, hadj⟩ := clustersAdj_iff.mp hcadj
      have hui : u = i := Finset.mem_singleton.mp hu
      subst hui
      have hw0 : w = 0 := by
        fin_cases u <;> fin_cases w <;> simp [G] at hi hadj ⊢
      subst hw0
      obtain ⟨x, _, hEq⟩ := Finpartition.mem_bot_iff.mp hfav_mem
      have hx0 : 0 = x := by
        rw [← hEq] at hw
        exact Finset.mem_singleton.mp hw
      rw [← hEq, ← hx0]
    have hfav1 : fav 1 = {0} := hfav_eq_zero 1 (by decide) hmem1
    have hfav2 : fav 2 = {0} := hfav_eq_zero 2 (by decide) hmem2
    have hgt := hfav_merge 1 2 hmem1 hmem2 (noIsolatedNodes_iff.mp hNoIso 1)
      (noIsolatedNodes_iff.mp hNoIso 2) (by decide) (hfav1.trans hfav2.symm)
    have hc1 : c 1 = 1 := rfl
    have hc2 : c 2 = 1 := rfl
    rw [hc1, hc2] at hgt
    norm_num at hgt
  · have hcard : 𝒞.parts.card = 5 := by simp [𝒞]
    rw [hsum, hcard, Fintype.card_fin]; norm_num

/-- Hypothesis sharpness for `U > 0` (guarding totalized division `c(V) / 0 = 0`): on `K_2` with
`U = 0`, the discrete clustering satisfies all graph hypotheses yet `2 > 2 / 2 + 2 / 0`. -/
theorem twohop_sharpness_zero_bound :
    let G : SimpleGraph (Fin 2) := ⊤
    let c : Fin 2 → ℕ := fun _ ↦ 1
    let U : ℝ := 0
    let 𝒞 : Finpartition (Finset.univ : Finset (Fin 2)) := ⊥
    (∀ v, 0 < c v) ∧
    NoIsolatedNodes G ∧
    IsLabelPropagationClustering G c U 𝒞 ∧
    IsTwoHopClustering G c U 𝒞 ∧
    (Fintype.card (Fin 2) : ℝ) / 2 + (nodeWeightSum c Finset.univ : ℝ) / U <
      (𝒞.parts.card : ℝ) := by
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊤
  set c : Fin 2 → ℕ := fun _ ↦ 1
  set 𝒞 : Finpartition (Finset.univ : Finset (Fin 2)) := ⊥
  have hsum : nodeWeightSum c Finset.univ = 2 := by
    rw [nodeWeightSum_eq_sum]; decide
  refine ⟨fun _ ↦ Nat.one_pos, ?_, ?_, ?_, ?_⟩
  · rw [noIsolatedNodes_iff]
    intro v
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  · rw [isLabelPropagationClustering_iff]
    intro v _ K hK _
    have hKpos : 1 ≤ nodeWeightSum c K :=
      nodeWeightSum_pos (fun _ ↦ Nat.one_pos) (𝒞.nonempty_of_mem_parts hK)
    have hKR : (1 : ℝ) ≤ (nodeWeightSum c K : ℝ) := by exact_mod_cast hKpos
    have hcv : (c v : ℝ) = 1 := by simp [c]
    rw [hcv]; linarith
  · rw [isTwoHopClustering_iff]
    refine ⟨fun v ↦ if v = 0 then {1} else {0}, ?_, ?_⟩
    · intro v _ _
      fin_cases v
      · refine ⟨Finpartition.mem_bot_iff.mpr ⟨1, Finset.mem_univ 1, rfl⟩,
          clustersAdj_iff.mpr ⟨by decide, 0, Finset.mem_singleton_self 0,
            1, Finset.mem_singleton_self 1, by decide⟩⟩
      · refine ⟨Finpartition.mem_bot_iff.mpr ⟨0, Finset.mem_univ 0, rfl⟩,
          clustersAdj_iff.mpr ⟨by decide, 1, Finset.mem_singleton_self 1,
            0, Finset.mem_singleton_self 0, by decide⟩⟩
    · intro v₁ v₂ _ _ _ _ _ _
      simp only [c, Nat.cast_one]
      norm_num
  · have hcard : 𝒞.parts.card = 2 := by simp [𝒞]
    rw [hsum, hcard, Fintype.card_fin]; norm_num

end Witnesses

end Papers.arxiv_2504_17615
