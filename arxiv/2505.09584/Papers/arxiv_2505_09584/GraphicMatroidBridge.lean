module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, John Sabol, Roan Talbut, Ruriko
   Yoshida, "Tropical Fermat-Weber Points over Spaces of $M$-Ultrametrics", arXiv:2505.09584v1,
   https://arxiv.org/abs/2505.09584v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09584.AttesonUpperBounds
public import Papers.arxiv_2505_09584.CompleteGraphMatroid
public import Papers.arxiv_2505_09584.PhylogeneticTrees
public import Papers.arxiv_2505_09584.SafetyRadius
public import Papers.arxiv_2505_09584.SingleLinkageSafety

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ardila–Klivans Ultrametric Bridge and Circuit-Gap Branch-Length Formula for $M(K_p)$

This module establishes the explicit bridge between phylogenetic dissimilarity matrices and
equidistant trees on `Fin p` and the Bergman fan / nested set fan of the complete-graph cycle
matroid `completeGraphMatroid p` ($M(K_p)$) under standard Lean axioms:

1. **Dissimilarity matrix to $M(K_p)$ weight bridge**: `toCompleteGraphWeight` and
   `ofCompleteGraphWeight` identify nonnegative vectors on `CompleteGraphEdge p` with
   `DissimilarityMatrix p`, prove `toCompleteGraphWeight D ∈ bergmanFan (completeGraphMatroid p) ↔
   IsUltrametricMatrix D` (identifying `bergmanFanTorus (completeGraphMatroid p)` with ultrametrics
   and, for `p ≥ 2`, with equidistant tree metrics up to lineality), prove that
   `bergmanProjReal (completeGraphMatroid p)` coincides identically with `singleLinkageMatrix`, and
   verify that uniform leaf-branch length shifts correspond to translations by `c • 1`.
2. **Clade-cone correspondence**: `properClades T` yields a laminar cluster family and nested set
   of `completeGraphMatroid p` for `p ≥ 2`; the tree metric `toCompleteGraphWeight T.treeMetric`
   expands explicitly in the cone basis of `cliqueEdges '' properClades T` (lying in its relative
   interior when internal edges have positive weight), `nestedCone (cliqueEdges '' properClades T)`
   is a maximal nested cone whenever `T.IsBinary`, and leaf-preserving topology matches cone
   equality on binary rooted trees.
3. **Circuit-gap branch-length identity**: for every equidistant tree `T` whose internal edges all
   have strictly positive weight, `circuitGap (completeGraphMatroid p) (toCompleteGraphWeight
   T.treeMetric) = 2 * T.minInternalEdgeWeight` (showing the factor-of-`2` relation between tropical
   boundary distance and minimal internal branch length).

## Main declarations

* `Papers.arxiv_2505_09584.toCompleteGraphWeight`,
  `Papers.arxiv_2505_09584.ofCompleteGraphWeight`: bijective bridge between
  `DissimilarityMatrix p` and nonnegative edge-weight vectors on `CompleteGraphEdge p`.
* `Papers.arxiv_2505_09584.toCompleteGraphWeight_mem_bergmanFan_iff`,
  `Papers.arxiv_2505_09584.bergmanFanTorus_completeGraphMatroid_eq_image_ultrametric`,
  `Papers.arxiv_2505_09584.bergmanFanTorus_completeGraphMatroid_eq_image_equidistant`:
  Ardila–Klivans identification of $\widetilde{\mathcal{B}}(M(K_p))$ and $\mathcal{B}(M(K_p))$
  with $\mathcal{U}_p$ and equidistant tree metrics.
* `Papers.arxiv_2505_09584.bergmanProjReal_completeGraphMatroid_eq`,
  `Papers.arxiv_2505_09584.bergmanProj_completeGraphMatroid_mk_toCompleteGraphWeight`:
  coincidence of Bergman projection $\pi_{M(K_p)}$ with single-linkage projection.
* `Papers.arxiv_2505_09584.RootedPhyloTree.properClades`,
  `Papers.arxiv_2505_09584.toCompleteGraphWeight_treeMetric_eq`,
  `Papers.arxiv_2505_09584.toCompleteGraphWeight_treeMetric_mem_intrinsicInterior`,
  `Papers.arxiv_2505_09584.isMaximalNestedCone_properClades_of_isBinary`,
  `Papers.arxiv_2505_09584.sameTopology_iff_nestedCone_properClades_eq_of_isBinary`:
  clade-cone decomposition and topology correspondence.
* `Papers.arxiv_2505_09584.circuitGap_completeGraphMatroid_treeMetric`: exact equality
  $w_{\min}(D_T) = 2 \min_{e \in E^\circ(T)} l(e)$.

## Source correspondence

In `prototype.tex`:
* Section 1 & Section 2.2 (lines 114, 339–357, 411–412, 454–457): `toCompleteGraphWeight`,
  `toCompleteGraphWeight_mem_bergmanFan_iff`, `bergmanProjReal_completeGraphMatroid_eq`,
  `RootedPhyloTree.properClades`, `toCompleteGraphWeight_treeMetric_mem_intrinsicInterior`,
  `sameTopology_iff_nestedCone_properClades_eq_of_isBinary`.
* Section 3.1 (line 477): `circuitGap_completeGraphMatroid_treeMetric`.

## Formalization Notes

* Line 477 (`prototype.tex`) states that for $w \in \widetilde{\mathcal{B}}(M(K_p))$ corresponding
  to an equidistant tree $T$, $w_{\min}$ equals the minimal internal edge length;
  `circuitGap_completeGraphMatroid_treeMetric` proves the exact factor-of-`2` identity
  `circuitGap (completeGraphMatroid p) (toCompleteGraphWeight T.treeMetric) =
  2 * T.minInternalEdgeWeight` (matching the cluster-gap scaling in
  `SingleLinkageSafety.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2505_09584

open Set Matroid
open scoped BigOperators Graph

/-! ### 1. Dissimilarity Matrix to $M(K_p)$ Weight Bridge -/

section MatrixWeightBridge

/-- Embed a dissimilarity matrix `D : DissimilarityMatrix p` as an edge-weight vector on
`CompleteGraphEdge p` via `(i, j) ↦ D i j`. -/
def toCompleteGraphWeight {p : ℕ} (D : DissimilarityMatrix p) : CompleteGraphEdge p → ℝ :=
  fun e ↦ Sym2.lift ⟨fun i j ↦ D i j, D.symm⟩ e.1

/-- Unfolded definition of `toCompleteGraphWeight`. -/
theorem toCompleteGraphWeight_def {p : ℕ} (D : DissimilarityMatrix p) :
    toCompleteGraphWeight D = fun e ↦ Sym2.lift ⟨fun i j ↦ D i j, D.symm⟩ e.1 := rfl

/-- Coordinate evaluation of `toCompleteGraphWeight D` on `mkCompleteEdge i j hij`. -/
@[simp]
theorem toCompleteGraphWeight_mkCompleteEdge {p : ℕ} (D : DissimilarityMatrix p)
    (i j : Fin p) (hij : i ≠ j) :
    toCompleteGraphWeight D (mkCompleteEdge i j hij) = D i j := rfl

/-- Every coordinate of `toCompleteGraphWeight D` is nonnegative. -/
theorem toCompleteGraphWeight_nonneg {p : ℕ} (D : DissimilarityMatrix p)
    (e : CompleteGraphEdge p) : 0 ≤ toCompleteGraphWeight D e := by
  obtain ⟨i, j, hij, rfl⟩ := exists_mkCompleteEdge e
  exact D.apply_nonneg i j

/-- `toCompleteGraphWeight` is injective on `DissimilarityMatrix p`. -/
theorem toCompleteGraphWeight_injective (p : ℕ) :
    Function.Injective (toCompleteGraphWeight (p := p)) := by
  intro D₁ D₂ h
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simpa using congrFun h (mkCompleteEdge i j hij)

/-- `toCompleteGraphWeight` is `2`-Lipschitz from `(DissimilarityMatrix p, linfDist)` to
`(CompleteGraphEdge p → ℝ, tropDist)`. -/
theorem tropDist_toCompleteGraphWeight_le_two_mul_linfDist {p : ℕ}
    (D₁ D₂ : DissimilarityMatrix p) :
    tropDist (toCompleteGraphWeight D₁) (toCompleteGraphWeight D₂) ≤ 2 * linfDist D₁ D₂ := by
  rw [tropDist_def, tropNorm_le_iff (mul_nonneg zero_le_two (linfDist_nonneg D₁ D₂))]
  intro e₁ e₂
  obtain ⟨i₁, j₁, h₁, rfl⟩ := exists_mkCompleteEdge e₁
  obtain ⟨i₂, j₂, h₂, rfl⟩ := exists_mkCompleteEdge e₂
  simp only [Pi.sub_apply, toCompleteGraphWeight_mkCompleteEdge]
  have hb₁ := abs_le.1 (abs_sub_le_linfDist D₁ D₂ i₁ j₁)
  have hb₂ := abs_le.1 (abs_sub_le_linfDist D₁ D₂ i₂ j₂)
  linarith

/-- Reconstruct a `DissimilarityMatrix p` from a nonnegative weight vector on
`CompleteGraphEdge p`, setting diagonal entries to `0`. -/
def ofCompleteGraphWeight {p : ℕ} (w : CompleteGraphEdge p → ℝ) (hw : ∀ e, 0 ≤ w e) :
    DissimilarityMatrix p where
  entry i j := if h : i = j then 0 else w (mkCompleteEdge i j h)
  nonneg i j := by split_ifs <;> [exact le_rfl; exact hw _]
  diag_zero i := by simp
  symm i j := by
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, mkCompleteEdge_symm i j h]

/-- Unfolded definition of `ofCompleteGraphWeight`. -/
theorem ofCompleteGraphWeight_def {p : ℕ} (w : CompleteGraphEdge p → ℝ) (hw : ∀ e, 0 ≤ w e)
    (i j : Fin p) :
    ofCompleteGraphWeight w hw i j = if h : i = j then 0 else w (mkCompleteEdge i j h) := rfl

/-- Off-diagonal evaluation of `ofCompleteGraphWeight`. -/
@[simp]
theorem ofCompleteGraphWeight_apply_of_ne {p : ℕ} (w : CompleteGraphEdge p → ℝ)
    (hw : ∀ e, 0 ≤ w e) {i j : Fin p} (hij : i ≠ j) :
    ofCompleteGraphWeight w hw i j = w (mkCompleteEdge i j hij) := by
  simp [ofCompleteGraphWeight_def, hij]

/-- Round-trip `toCompleteGraphWeight (ofCompleteGraphWeight w hw) = w`. -/
@[simp]
theorem toCompleteGraphWeight_ofCompleteGraphWeight {p : ℕ} (w : CompleteGraphEdge p → ℝ)
    (hw : ∀ e, 0 ≤ w e) :
    toCompleteGraphWeight (ofCompleteGraphWeight w hw) = w := by
  ext e
  obtain ⟨i, j, hij, rfl⟩ := exists_mkCompleteEdge e
  simp [hij]

/-- Round-trip `ofCompleteGraphWeight (toCompleteGraphWeight D) _ = D`. -/
@[simp]
theorem ofCompleteGraphWeight_toCompleteGraphWeight {p : ℕ} (D : DissimilarityMatrix p) :
    ofCompleteGraphWeight (toCompleteGraphWeight D) (toCompleteGraphWeight_nonneg D) = D := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Every point of `TropProjTorus (CompleteGraphEdge p)` is represented by
`toCompleteGraphWeight D` for some `D : DissimilarityMatrix p` via a lineality shift. -/
theorem exists_dissimilarityMatrix_tropProjTorus_eq {p : ℕ} (w : CompleteGraphEdge p → ℝ) :
    ∃ D : DissimilarityMatrix p,
      TropProjTorus.mk (toCompleteGraphWeight D) = TropProjTorus.mk w := by
  rcases isEmpty_or_nonempty (CompleteGraphEdge p) with hEmpty | hNe
  · refine ⟨0, congrArg TropProjTorus.mk (funext fun e ↦ isEmptyElim e)⟩
  · let c : ℝ := -Finset.univ.inf' Finset.univ_nonempty w
    have hnonneg : ∀ e : CompleteGraphEdge p, 0 ≤ (w + c • (1 : CompleteGraphEdge p → ℝ)) e :=
      fun e ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, c]
        linarith [Finset.inf'_le w (Finset.mem_univ e)]
    refine ⟨ofCompleteGraphWeight (w + c • (1 : CompleteGraphEdge p → ℝ)) hnonneg, ?_⟩
    rw [toCompleteGraphWeight_ofCompleteGraphWeight, map_add, TropProjTorus.mk_smul_one, add_zero]

/-- **Ardila–Klivans Bergman Fan Characterization**: `toCompleteGraphWeight D` lies in
`bergmanFan (completeGraphMatroid p)` if and only if `D` is an ultrametric matrix. -/
theorem toCompleteGraphWeight_mem_bergmanFan_iff {p : ℕ} {D : DissimilarityMatrix p} :
    toCompleteGraphWeight D ∈ bergmanFan (completeGraphMatroid p) ↔ IsUltrametricMatrix D := by
  rw [mem_bergmanFan_completeGraphMatroid_iff, isUltrametricMatrix_iff_le_max]
  refine ⟨fun h i j k ↦ ?_, fun h i j k hij hjk hik ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; simp [D.apply_nonneg i k]
    · by_cases hjk : j = k
      · subst hjk; simp [D.apply_nonneg i j]
      · by_cases hik : i = k
        · subst hik; simp [D.apply_nonneg i j, D.apply_nonneg j i]
        · simpa using h i j k hij hjk hik
  · simpa using h i j k

/-- Torus identification: `bergmanFanTorus (completeGraphMatroid p)` is the image of
ultrametric matrices under `TropProjTorus.mk ∘ toCompleteGraphWeight`. -/
theorem bergmanFanTorus_completeGraphMatroid_eq_image_ultrametric (p : ℕ) :
    bergmanFanTorus (completeGraphMatroid p) =
      {x | ∃ D : DissimilarityMatrix p,
        IsUltrametricMatrix D ∧ TropProjTorus.mk (toCompleteGraphWeight D) = x} := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨D, hDmk⟩ := exists_dissimilarityMatrix_tropProjTorus_eq w
    have hD_berg : toCompleteGraphWeight D ∈ bergmanFan (completeGraphMatroid p) :=
      mk_mem_bergmanFanTorus_iff.1 (hDmk ▸ mk_mem_bergmanFanTorus_iff.2 hw)
    exact ⟨D, toCompleteGraphWeight_mem_bergmanFan_iff.1 hD_berg, hDmk⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨toCompleteGraphWeight D, toCompleteGraphWeight_mem_bergmanFan_iff.2 hD, rfl⟩

/-- When `2 ≤ p`, `bergmanFanTorus (completeGraphMatroid p)` equals the set of torus classes of
tree metrics of equidistant rooted phylogenetic trees on `Fin p`. -/
theorem bergmanFanTorus_completeGraphMatroid_eq_image_equidistant {p : ℕ} (hp : 2 ≤ p) :
    bergmanFanTorus (completeGraphMatroid p) =
      {x | ∃ T : RootedPhyloTree p,
        T.IsEquidistant ∧ TropProjTorus.mk (toCompleteGraphWeight T.treeMetric) = x} := by
  rw [bergmanFanTorus_completeGraphMatroid_eq_image_ultrametric p]
  ext x
  constructor
  · rintro ⟨D, hD, rfl⟩
    refine ⟨ultrametricToTree D, isEquidistant_ultrametricToTree D, ?_⟩
    rw [(treeMetric_ultrametricToTree hp hD).1]
  · rintro ⟨T, hEq, rfl⟩
    exact ⟨T.treeMetric, hEq.isUltrametricMatrix_treeMetric, rfl⟩

/-- **Bergman Projection = Single-Linkage Ultrametric**: on `toCompleteGraphWeight D`,
`bergmanProjReal (completeGraphMatroid p)` equals
`toCompleteGraphWeight (singleLinkageMatrix D)`. -/
theorem bergmanProjReal_completeGraphMatroid_eq {p : ℕ} (D : DissimilarityMatrix p) :
    bergmanProjReal (completeGraphMatroid p) (toCompleteGraphWeight D) =
      toCompleteGraphWeight (singleLinkageMatrix D) := by
  rcases lt_or_ge p 2 with hp | hp
  · have _ : IsEmpty (CompleteGraphEdge p) :=
      not_nonempty_iff.1 (fun h ↦ by have := nonempty_completeGraphEdge_iff.1 h; omega)
    exact funext fun e ↦ isEmptyElim e
  · have _ : Nonempty (CompleteGraphEdge p) := nonempty_completeGraphEdge hp
    have hgr : (completeGraphMatroid p).E = Set.univ := completeGraphMatroid_ground p
    have hgreatest := isGreatest_bergmanFan_le_bergmanProjReal hgr (toCompleteGraphWeight D)
    set u := bergmanProjReal (completeGraphMatroid p) (toCompleteGraphWeight D)
    have hu_nonneg : ∀ e : CompleteGraphEdge p, 0 ≤ u e :=
      hgreatest.2 ⟨zero_mem_bergmanFan (completeGraphMatroid p), toCompleteGraphWeight_nonneg D⟩
    let U : DissimilarityMatrix p := ofCompleteGraphWeight u hu_nonneg
    have hU_ultra : IsUltrametricMatrix U := by
      rw [← toCompleteGraphWeight_mem_bergmanFan_iff, toCompleteGraphWeight_ofCompleteGraphWeight]
      exact hgreatest.1.1
    have hU_le : ∀ i j : Fin p, U i j ≤ D i j := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · simpa [U, hij] using hgreatest.1.2 (mkCompleteEdge i j hij)
    have h_le_sl : u ≤ toCompleteGraphWeight (singleLinkageMatrix D) := fun e ↦ by
      obtain ⟨i, j, hij, rfl⟩ := exists_mkCompleteEdge e
      simpa [U, hij] using le_singleLinkageMatrix hU_ultra hU_le i j
    have hsl_berg : toCompleteGraphWeight (singleLinkageMatrix D) ∈
        bergmanFan (completeGraphMatroid p) :=
      toCompleteGraphWeight_mem_bergmanFan_iff.2 (isUltrametricMatrix_singleLinkageMatrix D)
    have hsl_le_D : toCompleteGraphWeight (singleLinkageMatrix D) ≤ toCompleteGraphWeight D :=
      fun e ↦ by
        obtain ⟨i, j, hij, rfl⟩ := exists_mkCompleteEdge e
        simpa using singleLinkageMatrix_le D i j
    exact le_antisymm h_le_sl (hgreatest.2 ⟨hsl_berg, hsl_le_D⟩)

/-- Torus form of `bergmanProjReal_completeGraphMatroid_eq`. -/
theorem bergmanProj_completeGraphMatroid_mk_toCompleteGraphWeight {p : ℕ}
    (D : DissimilarityMatrix p) :
    bergmanProj (completeGraphMatroid p) (TropProjTorus.mk (toCompleteGraphWeight D)) =
      TropProjTorus.mk (toCompleteGraphWeight (singleLinkageMatrix D)) := by
  rw [bergmanProj_mk, bergmanProjReal_completeGraphMatroid_eq]

end MatrixWeightBridge

/-! ### 2. Clade-Cone Correspondence and Circuit-Gap Branch-Length Formula -/

section CladeConeAndCircuitGap

/-- The set of proper nonsingleton clades `T.descendantLeaves u` of non-root internal vertices `u`
of a rooted phylogenetic tree `T`. -/
noncomputable def RootedPhyloTree.properClades {p : ℕ} (T : RootedPhyloTree p) :
    Set (Set (Fin p)) :=
  {A : Set (Fin p) | ∃ u : Fin T.numVertices,
    u ≠ T.root ∧ u ∉ Set.range T.leaf ∧ (T.descendantLeaves u : Set (Fin p)) = A}

theorem RootedPhyloTree.properClades_def {p : ℕ} (T : RootedPhyloTree p) :
    T.properClades = {A : Set (Fin p) | ∃ u : Fin T.numVertices,
      u ≠ T.root ∧ u ∉ Set.range T.leaf ∧ (T.descendantLeaves u : Set (Fin p)) = A} := rfl

/-- When `2 ≤ p`, the proper clades of any rooted phylogenetic tree form a laminar family of
proper nonsingleton subsets of `Fin p`. -/
theorem RootedPhyloTree.isClusterLaminar_properClades {p : ℕ} (hp : 2 ≤ p)
    (T : RootedPhyloTree p) : IsClusterLaminar T.properClades := by
  refine ⟨?_, ?_⟩
  · rintro A ⟨u, hur, hunleaf, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Set.ncard_coe_finset]
      exact (T.two_le_card_descendantLeaves_iff hp u).mpr hunleaf
    · intro huniv
      have hfin : T.descendantLeaves u = T.descendantLeaves T.root := by
        ext i
        have hi : i ∈ (T.descendantLeaves u : Set (Fin p)) := huniv ▸ Set.mem_univ i
        simpa using hi
      exact hur (T.descendantLeaves_injective hp hfin)
  · rintro A ⟨u, -, -, rfl⟩ B ⟨v, -, -, rfl⟩
    by_cases hanc_uv : T.isTree.IsAncestor T.root u v
    · exact Or.inr (Or.inl (Finset.coe_subset.mpr
        ((T.isAncestor_iff_descendantLeaves_subset hp u v).mp hanc_uv)))
    · by_cases hanc_vu : T.isTree.IsAncestor T.root v u
      · exact Or.inl (Finset.coe_subset.mpr
          ((T.isAncestor_iff_descendantLeaves_subset hp v u).mp hanc_vu))
      · refine Or.inr (Or.inr (Set.disjoint_left.mpr fun i hiu hiv ↦ ?_))
        rw [Finset.mem_coe, T.mem_descendantLeaves_iff] at hiu hiv
        rcases isAncestor_total_of_isAncestor T.isTree hiu hiv with h1 | h2
        · exact hanc_uv h1
        · exact hanc_vu h2

/-- When `2 ≤ p`, `cliqueEdges '' T.properClades` is a Feichtner–Sturmfels nested set of
`completeGraphMatroid p`. -/
theorem RootedPhyloTree.isNestedSet_properClades {p : ℕ} (hp : 2 ≤ p)
    (T : RootedPhyloTree p) :
    IsNestedSet (completeGraphMatroid p) (cliqueEdges '' T.properClades) :=
  (isNestedSet_image_cliqueEdges_iff
    (fun _ hA ↦ ((T.isClusterLaminar_properClades hp).1 _ hA).1)).mpr
    (T.isClusterLaminar_properClades hp)

/-- When `2 ≤ p`, every proper nonsingleton clade `A ∈ T.properClades` determines a unique
non-root internal vertex `u` with `(T.descendantLeaves u : Set (Fin p)) = A`. -/
private theorem RootedPhyloTree.existsUnique_of_mem_properClades {p : ℕ} (hp : 2 ≤ p)
    (T : RootedPhyloTree p) {A : Set (Fin p)} (hA : A ∈ T.properClades) :
    ∃! u : Fin T.numVertices,
      u ≠ T.root ∧ u ∉ Set.range T.leaf ∧ (T.descendantLeaves u : Set (Fin p)) = A := by
  obtain ⟨u, hur, hunleaf, rfl⟩ := hA
  refine ⟨u, ⟨hur, hunleaf, rfl⟩, fun v ⟨_, _, hv⟩ ↦ T.descendantLeaves_injective hp ?_⟩
  exact Finset.coe_injective hv

/-- An edge `mkCompleteEdge i j hij` belongs to `cliqueEdges (T.descendantLeaves u)` iff `u` is
an ancestor of `T.lca (T.leaf i) (T.leaf j)`. -/
private theorem mkCompleteEdge_mem_cliqueEdges_descendantLeaves_iff {p : ℕ}
    (T : RootedPhyloTree p) (u : Fin T.numVertices) {i j : Fin p} (hij : i ≠ j) :
    mkCompleteEdge i j hij ∈ cliqueEdges (T.descendantLeaves u : Set (Fin p)) ↔
      T.isTree.IsAncestor T.root u (T.lca (T.leaf i) (T.leaf j)) := by
  rw [mkCompleteEdge_mem_cliqueEdges_iff, Finset.mem_coe, Finset.mem_coe,
    T.mem_descendantLeaves_iff, T.mem_descendantLeaves_iff, T.isAncestor_lca_iff]

/-- Every non-root ancestor `u` of `T.lca (T.leaf i) (T.leaf j)` (for `i ≠ j`) is a non-leaf
vertex. -/
private theorem not_mem_range_leaf_of_isAncestor_lca {p : ℕ} (T : RootedPhyloTree p)
    {i j : Fin p} (hij : i ≠ j) {u : Fin T.numVertices}
    (hu : T.isTree.IsAncestor T.root u (T.lca (T.leaf i) (T.leaf j))) :
    u ∉ Set.range T.leaf := by
  rintro ⟨k, rfl⟩
  obtain ⟨hi, hj⟩ := (T.isAncestor_lca_iff (T.leaf i) (T.leaf j) (T.leaf k)).mp hu
  have hik : i = k := by
    simpa using (T.mem_descendantLeaves_iff (T.leaf k) i).mpr hi
  have hjk : j = k := by
    simpa using (T.mem_descendantLeaves_iff (T.leaf k) j).mpr hj
  exact hij (hik.trans hjk.symm)

/-- Sum of parent-edge weights over non-root ancestors of `z` equals `T.pathDist T.root z`. -/
private theorem sum_parent_edgeWeight_ancestors_eq_pathDist {p : ℕ}
    (T : RootedPhyloTree p) (z : Fin T.numVertices) :
    (∑ u ∈ @Finset.filter (Fin T.numVertices)
        (fun u ↦ u ≠ T.root ∧ T.isTree.IsAncestor T.root u z)
        (fun _ ↦ Classical.propDecidable _) Finset.univ,
      T.edgeWeight s(T.isTree.treeParent T.root u, u)) = T.pathDist T.root z := by
  classical
  have hwf : ∀ m : ℕ, ∀ v : Fin T.numVertices, T.graph.vertexLength T.root v = m →
      (∑ u ∈ Finset.univ.filter (fun u : Fin T.numVertices ↦
          u ≠ T.root ∧ T.isTree.IsAncestor T.root u v),
        T.edgeWeight s(T.isTree.treeParent T.root u, u)) = T.pathDist T.root v := by
    intro m
    induction m with
    | zero =>
      intro v hv
      have hvr : v = T.root := (T.isTree.vertexLength_eq_zero_iff).mp hv
      subst hvr
      have hemp : Finset.univ.filter (fun u : Fin T.numVertices ↦
          u ≠ T.root ∧ T.isTree.IsAncestor T.root u T.root) = ∅ := by
        ext u
        simp [T.isTree.isAncestor_root_iff]
      simp [hemp]
    | succ k ih =>
      intro v hv
      have hvr : v ≠ T.root := by
        intro h
        subst h
        simp at hv
      have hp_len : T.graph.vertexLength T.root (T.isTree.treeParent T.root v) = k := by
        have h1 := T.isTree.vertexLength_treeParent_add_one hvr
        omega
      have hfilt : Finset.univ.filter (fun u : Fin T.numVertices ↦
          u ≠ T.root ∧ T.isTree.IsAncestor T.root u v) =
          insert v (Finset.univ.filter (fun u : Fin T.numVertices ↦
            u ≠ T.root ∧ T.isTree.IsAncestor T.root u (T.isTree.treeParent T.root v))) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rw [T.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hvr]
        constructor
        · rintro ⟨hur, rfl | hanc⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hur, hanc⟩
        · rintro (rfl | ⟨hur, hanc⟩)
          · exact ⟨hvr, Or.inl rfl⟩
          · exact ⟨hur, Or.inr hanc⟩
      have hv_notMem : v ∉ Finset.univ.filter (fun u : Fin T.numVertices ↦
          u ≠ T.root ∧ T.isTree.IsAncestor T.root u (T.isTree.treeParent T.root v)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro _ hanc
        exact T.isTree.notMem_sector_of_isChild (T.isTree.isChild_treeParent hvr) hanc
      rw [hfilt, Finset.sum_insert hv_notMem, ih _ hp_len,
        T.pathDist_child (T.isTree.isChild_treeParent hvr), add_comm]
  convert hwf _ z rfl

/-- Bijection between non-root internal vertices `u` and internal edges `T.internalEdges` via
`u ↦ s(T.isTree.treeParent T.root u, u)`. -/
private theorem parentEdge_mem_internalEdges_iff {p : ℕ} (T : RootedPhyloTree p)
    {u : Fin T.numVertices} (hur : u ≠ T.root) :
    s(T.isTree.treeParent T.root u, u) ∈ T.internalEdges ↔ u ∉ Set.range T.leaf := by
  rw [T.mem_internalEdges_iff]
  refine ⟨fun ⟨_, hnoleaf⟩ ⟨i, hi⟩ ↦ hnoleaf i (by simp [hi]), fun hunleaf ↦ ?_⟩
  refine ⟨T.isTree.adj_treeParent hur, fun i hi ↦ ?_⟩
  rw [Sym2.mem_iff] at hi
  rcases hi with hpar | rfl
  · have hc : T.isTree.IsChild T.root (T.leaf i) u :=
      hpar ▸ T.isTree.isChild_treeParent hur
    exact T.not_isChild_leaf i u hc
  · exact hunleaf ⟨i, rfl⟩

/-- Every internal edge `e ∈ T.internalEdges` is uniquely of the form
`s(T.isTree.treeParent T.root u, u)` for a non-root internal vertex `u`. -/
private theorem existsUnique_parentEdge_of_mem_internalEdges {p : ℕ} (T : RootedPhyloTree p)
    {e : Sym2 (Fin T.numVertices)} (he : e ∈ T.internalEdges) :
    ∃! u : Fin T.numVertices, u ≠ T.root ∧ u ∉ Set.range T.leaf ∧
      s(T.isTree.treeParent T.root u, u) = e := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases he with ⟨hadj, hnoleaf⟩
    rw [SimpleGraph.mem_edgeSet] at hadj
    have ha : a ∉ Set.range T.leaf := fun ⟨i, hi⟩ ↦ hnoleaf i (by simp [hi])
    have hb : b ∉ Set.range T.leaf := fun ⟨i, hi⟩ ↦ hnoleaf i (by simp [hi])
    rcases T.isTree.adj_iff_isChild_or_isChild.mp hadj with hab | hba
    · refine ⟨b, ⟨hab.ne_root, hb, ?_⟩, fun u ⟨hur, _, hu⟩ ↦ ?_⟩
      · rw [T.isTree.isAncestor_treeParent_of_isChild hab]
      · have hcu : T.isTree.IsChild T.root (T.isTree.treeParent T.root u) u :=
          T.isTree.isChild_treeParent hur
        rcases Sym2.eq_iff.mp hu with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · exfalso
          rw [h1, h2] at hcu
          exact hab.ne (T.isTree.isAncestor_antisymm hab.isAncestor hcu.isAncestor)
    · refine ⟨a, ⟨hba.ne_root, ha, ?_⟩, fun u ⟨hur, _, hu⟩ ↦ ?_⟩
      · rw [T.isTree.isAncestor_treeParent_of_isChild hba, Sym2.eq_swap]
      · have hcu : T.isTree.IsChild T.root (T.isTree.treeParent T.root u) u :=
          T.isTree.isChild_treeParent hur
        rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨_, h2⟩
        · exfalso
          rw [h1, h2] at hcu
          exact hba.ne (T.isTree.isAncestor_antisymm hba.isAncestor hcu.isAncestor)
        · exact h2

/-- **Cone-basis expansion of an equidistant tree metric**: for any equidistant rooted
phylogenetic tree `T` with root-to-leaf height `h`, `toCompleteGraphWeight T.treeMetric` expands
explicitly in the nested-cone generators `cliqueEdges '' T.properClades` with nonnegative
coefficients `2 * T.edgeWeight s(par(u), u)` equal to twice the internal edge weights. -/
theorem toCompleteGraphWeight_treeMetric_eq {p : ℕ} (hp : 2 ≤ p) {T : RootedPhyloTree p}
    {h : ℝ} (hh : ∀ i : Fin p, T.pathDist T.root (T.leaf i) = h) :
    ∃ μ : Set (CompleteGraphEdge p) → ℝ,
      (∀ F ∈ cliqueEdges '' T.properClades, 0 ≤ μ F) ∧
      (∀ u : Fin T.numVertices, u ≠ T.root → u ∉ Set.range T.leaf →
        μ (cliqueEdges (T.descendantLeaves u : Set (Fin p))) =
          2 * T.edgeWeight s(T.isTree.treeParent T.root u, u)) ∧
      toCompleteGraphWeight T.treeMetric =
        (2 * h) • (1 : CompleteGraphEdge p → ℝ) -
          ∑ F ∈ (toFinite (cliqueEdges '' T.properClades)).toFinset, μ F • indicatorVec F := by
  classical
  let wVert : Fin T.numVertices → ℝ := fun u ↦
    2 * T.edgeWeight s(T.isTree.treeParent T.root u, u)
  let μ : Set (CompleteGraphEdge p) → ℝ := fun F ↦
    if hF : ∃ u : Fin T.numVertices, u ≠ T.root ∧ u ∉ Set.range T.leaf ∧
        cliqueEdges (T.descendantLeaves u : Set (Fin p)) = F
    then wVert (Classical.choose hF) else 0
  have hμ_vert : ∀ u : Fin T.numVertices, u ≠ T.root → u ∉ Set.range T.leaf →
      μ (cliqueEdges (T.descendantLeaves u : Set (Fin p))) = wVert u := by
    intro u hur hunleaf
    have hex : ∃ v : Fin T.numVertices, v ≠ T.root ∧ v ∉ Set.range T.leaf ∧
        cliqueEdges (T.descendantLeaves v : Set (Fin p)) =
          cliqueEdges (T.descendantLeaves u : Set (Fin p)) := ⟨u, hur, hunleaf, rfl⟩
    simp only [μ, hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    have hcl_u : (T.descendantLeaves u : Set (Fin p)) ∈ T.properClades := ⟨u, hur, hunleaf, rfl⟩
    have hcl_v : (T.descendantLeaves (Classical.choose hex) : Set (Fin p)) ∈ T.properClades :=
      ⟨Classical.choose hex, hspec.1, hspec.2.1, rfl⟩
    have hset_eq : (T.descendantLeaves (Classical.choose hex) : Set (Fin p)) =
        (T.descendantLeaves u : Set (Fin p)) :=
      cliqueEdges_injOn p ((T.isClusterLaminar_properClades hp).1 _ hcl_v).1
        ((T.isClusterLaminar_properClades hp).1 _ hcl_u).1 hspec.2.2
    have hu_eq : Classical.choose hex = u :=
      T.descendantLeaves_injective hp (Finset.coe_injective hset_eq)
    rw [hu_eq]
  have hμ_nonneg : ∀ F ∈ cliqueEdges '' T.properClades, 0 ≤ μ F := by
    rintro _ ⟨A, ⟨u, hur, hunleaf, rfl⟩, rfl⟩
    rw [hμ_vert u hur hunleaf]
    exact mul_nonneg zero_le_two
      (T.edgeWeight_nonneg _ (T.isTree.adj_treeParent hur))
  refine ⟨μ, hμ_nonneg, hμ_vert, ?_⟩
  ext e
  obtain ⟨i, j, hij, rfl⟩ := exists_mkCompleteEdge e
  simp only [toCompleteGraphWeight_mkCompleteEdge, RootedPhyloTree.treeMetric_apply,
    Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply,
    indicatorVec_def, Set.indicator_apply]
  rw [T.pathDist_eq_add_sub_two_mul_lca (T.leaf i) (T.leaf j), hh i, hh j]
  have hsum_cone :
      (∑ F ∈ (toFinite (cliqueEdges '' T.properClades)).toFinset,
        μ F * if mkCompleteEdge i j hij ∈ F then (1 : ℝ) else 0) =
      2 * T.pathDist T.root (T.lca (T.leaf i) (T.leaf j)) := by
    let φ : Fin T.numVertices → Set (CompleteGraphEdge p) :=
      fun u ↦ cliqueEdges (T.descendantLeaves u : Set (Fin p))
    let Svert : Finset (Fin T.numVertices) :=
      Finset.univ.filter (fun u : Fin T.numVertices ↦ u ≠ T.root ∧ u ∉ Set.range T.leaf)
    have hfin_eq : (toFinite (cliqueEdges '' T.properClades)).toFinset = Svert.image φ := by
      ext F
      simp only [Finite.mem_toFinset, Finset.mem_image, Svert, Finset.mem_filter,
        Finset.mem_univ, true_and, RootedPhyloTree.properClades_def, Set.mem_image,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨A, ⟨u, hur, hunleaf, rfl⟩, rfl⟩
        exact ⟨u, ⟨hur, hunleaf⟩, rfl⟩
      · rintro ⟨u, ⟨hur, hunleaf⟩, rfl⟩
        exact ⟨_, ⟨u, hur, hunleaf, rfl⟩, rfl⟩
    have hinj : Set.InjOn φ (Svert : Set (Fin T.numVertices)) := by
      intro u₁ hu₁ u₂ hu₂ heq
      simp only [Finset.mem_coe, Svert, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      have hcl₁ : (T.descendantLeaves u₁ : Set (Fin p)) ∈ T.properClades :=
        ⟨u₁, hu₁.1, hu₁.2, rfl⟩
      have hcl₂ : (T.descendantLeaves u₂ : Set (Fin p)) ∈ T.properClades :=
        ⟨u₂, hu₂.1, hu₂.2, rfl⟩
      exact T.descendantLeaves_injective hp (Finset.coe_injective
        (cliqueEdges_injOn p ((T.isClusterLaminar_properClades hp).1 _ hcl₁).1
          ((T.isClusterLaminar_properClades hp).1 _ hcl₂).1 heq))
    rw [hfin_eq, Finset.sum_image hinj]
    have hterm : ∀ u ∈ Svert,
        μ (φ u) * (if mkCompleteEdge i j hij ∈ φ u then (1 : ℝ) else 0) =
          if T.isTree.IsAncestor T.root u (T.lca (T.leaf i) (T.leaf j)) then wVert u else 0 := by
      intro u hu
      simp only [Svert, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [hμ_vert u hu.1 hu.2, mkCompleteEdge_mem_cliqueEdges_descendantLeaves_iff]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
      ← sum_parent_edgeWeight_ancestors_eq_pathDist T (T.lca (T.leaf i) (T.leaf j)),
      Finset.mul_sum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp only [Svert, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hur, _⟩, hanc⟩ ↦ ⟨hur, hanc⟩,
      fun ⟨hur, hanc⟩ ↦ ⟨⟨hur, not_mem_range_leaf_of_isAncestor_lca T hij hanc⟩, hanc⟩⟩
  linarith

/-- For any equidistant rooted phylogenetic tree `T` on `p ≥ 2` leaves,
`toCompleteGraphWeight T.treeMetric` lies in `nestedCone (cliqueEdges '' T.properClades)`, and lies
in its `intrinsicInterior ℝ` whenever every internal edge has strictly positive weight. -/
theorem toCompleteGraphWeight_treeMetric_mem_nestedCone {p : ℕ} (hp : 2 ≤ p)
    {T : RootedPhyloTree p} (hEq : T.IsEquidistant) :
    toCompleteGraphWeight T.treeMetric ∈ nestedCone (cliqueEdges '' T.properClades) := by
  obtain ⟨h, hh⟩ := hEq
  obtain ⟨μ, hμ, -, hvec⟩ := toCompleteGraphWeight_treeMetric_eq hp hh
  rw [nestedCone_def]
  exact ⟨2 * h, μ, hμ, hvec⟩

/-- Relative interior membership for `toCompleteGraphWeight T.treeMetric` when all internal edges
of an equidistant tree `T` have strictly positive weight. -/
theorem toCompleteGraphWeight_treeMetric_mem_intrinsicInterior {p : ℕ} (hp : 2 ≤ p)
    {T : RootedPhyloTree p} (hEq : T.IsEquidistant)
    (hpos : ∀ e ∈ T.internalEdges, 0 < T.edgeWeight e) :
    toCompleteGraphWeight T.treeMetric ∈
      intrinsicInterior ℝ (nestedCone (cliqueEdges '' T.properClades)) := by
  have _ : Nonempty (CompleteGraphEdge p) := nonempty_completeGraphEdge hp
  obtain ⟨h, hh⟩ := hEq
  obtain ⟨μ, -, hμ_vert, hvec⟩ := toCompleteGraphWeight_treeMetric_eq hp hh
  rw [(T.isNestedSet_properClades hp).intrinsicInterior_nestedCone]
  refine ⟨2 * h, μ, ?_, hvec⟩
  rintro _ ⟨A, ⟨u, hur, hunleaf, rfl⟩, rfl⟩
  rw [hμ_vert u hur hunleaf]
  exact mul_pos zero_lt_two
    (hpos _ ((parentEdge_mem_internalEdges_iff T hur).mpr hunleaf))

/-- For any binary rooted phylogenetic tree `T` on `p ≥ 2` leaves,
`nestedCone (cliqueEdges '' T.properClades)` is a maximal cone of
`nestedFan (completeGraphMatroid p)`. -/
theorem isMaximalNestedCone_properClades_of_isBinary {p : ℕ} (hp : 2 ≤ p)
    {T : RootedPhyloTree p} (hbin : T.IsBinary) :
    IsMaximalNestedCone (completeGraphMatroid p) (nestedCone (cliqueEdges '' T.properClades)) := by
  have _ : Nonempty (CompleteGraphEdge p) := nonempty_completeGraphEdge hp
  rw [isMaximalNestedCone_iff_maximal_isNestedSet (completeGraphMatroid_ground p)
    (T.isNestedSet_properClades hp)]
  refine ⟨T.isNestedSet_properClades hp, fun S' hS' hsub ↦ ?_⟩
  obtain ⟨𝒞', h𝒞'lam, rfl⟩ := isNestedSet_completeGraphMatroid_iff.mp hS'
  have hsub_cl : T.properClades ⊆ 𝒞' := by
    intro A hA
    obtain ⟨B, hB𝒞', heq⟩ := hsub (mem_image_of_mem cliqueEdges hA)
    have hA2 := ((T.isClusterLaminar_properClades hp).1 A hA).1
    have hB2 := (h𝒞'lam.1 B hB𝒞').1
    rwa [← cliqueEdges_injOn p hB2 hA2 heq]
  suffices h𝒞'_sub : 𝒞' ⊆ T.properClades from image_mono h𝒞'_sub
  intro C hC𝒞'
  by_contra hCnot
  classical
  let AncSet : Finset (Fin T.numVertices) :=
    Finset.univ.filter (fun u : Fin T.numVertices ↦ C ⊆ (T.descendantLeaves u : Set (Fin p)))
  have hroot_mem : T.root ∈ AncSet := by
    simp [AncSet, Finset.coe_univ]
  obtain ⟨u, huAnc, hu_max⟩ :=
    Finset.exists_max_image AncSet (T.graph.dist T.root) ⟨T.root, hroot_mem⟩
  have hCsub_u : C ⊆ (T.descendantLeaves u : Set (Fin p)) := (Finset.mem_filter.mp huAnc).2
  have hunleaf : u ∉ Set.range T.leaf := by
    rintro ⟨i, rfl⟩
    have hcard : C.ncard ≤ 1 := by
      calc C.ncard ≤ (T.descendantLeaves (T.leaf i) : Set (Fin p)).ncard :=
            ncard_le_ncard hCsub_u (toFinite _)
        _ = 1 := by simp
    have hC2 := (h𝒞'lam.1 C hC𝒞').1
    omega
  obtain ⟨c₁, c₂, hc₁₂, hch_set⟩ :=
    Set.ncard_eq_two.mp (T.ncard_children_eq_two_of_isBinary hbin hunleaf)
  have hc₁ : T.isTree.IsChild T.root u c₁ := by
    change c₁ ∈ T.isTree.children T.root u; rw [hch_set]; simp
  have hc₂ : T.isTree.IsChild T.root u c₂ := by
    change c₂ ∈ T.isTree.children T.root u; rw [hch_set]; simp
  have hnot_sub_child : ∀ c : Fin T.numVertices, T.isTree.IsChild T.root u c →
      ¬ C ⊆ (T.descendantLeaves c : Set (Fin p)) := fun c hc hsub_c ↦ by
    have hcAnc : c ∈ AncSet := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hsub_c⟩
    have hle := hu_max c hcAnc
    have hlen := hc.vertexLength_eq
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlen
    omega
  have hunion_u : (T.descendantLeaves u : Set (Fin p)) =
      (T.descendantLeaves c₁ : Set (Fin p)) ∪ (T.descendantLeaves c₂ : Set (Fin p)) := by
    ext i
    simp only [Finset.mem_coe, T.mem_descendantLeaves_iff, Set.mem_union]
    constructor
    · intro hui
      by_cases hleaf_u : T.leaf i = u
      · exact absurd ⟨i, hleaf_u⟩ hunleaf
      · obtain ⟨c, ⟨huc, hci⟩, -⟩ :=
          (T.isTree.mem_sector_ne_iff_existsUnique_child (o := T.root) (u := u) (v := T.leaf i)).mp
            ⟨hui, fun h ↦ hleaf_u h⟩
        have hc_mem : c ∈ ({c₁, c₂} : Set (Fin T.numVertices)) := hch_set ▸ huc
        rcases hc_mem with h1 | h2
        · rw [h1] at hci; exact Or.inl hci
        · rw [Set.mem_singleton_iff.mp h2] at hci; exact Or.inr hci
    · rintro (h1 | h2)
      · exact T.isTree.isAncestor_trans hc₁.isAncestor h1
      · exact T.isTree.isAncestor_trans hc₂.isAncestor h2
  have hchild_sub : ∀ c : Fin T.numVertices, T.isTree.IsChild T.root u c →
      (T.descendantLeaves c : Set (Fin p)) ⊆ C := by
    intro c hc
    have hother : c = c₁ ∨ c = c₂ := by
      have : c ∈ ({c₁, c₂} : Set (Fin T.numVertices)) := hch_set ▸ hc
      simpa using this
    by_cases hleaf_c : c ∈ Set.range T.leaf
    · obtain ⟨i, hi⟩ := hleaf_c
      rw [← hi, RootedPhyloTree.descendantLeaves_leaf, Finset.coe_singleton,
        Set.singleton_subset_iff]
      by_contra hiC
      rcases hother with rfl | rfl
      · apply hnot_sub_child c₂ hc₂
        intro j hjC
        rcases (hunion_u ▸ hCsub_u hjC) with hj1 | hj2
        · rw [← hi, RootedPhyloTree.descendantLeaves_leaf] at hj1
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hj1
          subst hj1; exact absurd hjC hiC
        · exact hj2
      · apply hnot_sub_child c₁ hc₁
        intro j hjC
        rcases (hunion_u ▸ hCsub_u hjC) with hj1 | hj2
        · exact hj1
        · rw [← hi, RootedPhyloTree.descendantLeaves_leaf] at hj2
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hj2
          subst hj2; exact absurd hjC hiC
    · have hmem_cl : (T.descendantLeaves c : Set (Fin p)) ∈ T.properClades :=
        ⟨c, hc.ne_root, hleaf_c, rfl⟩
      rcases h𝒞'lam.2 C hC𝒞' _ (hsub_cl hmem_cl) with hCA | hAC | hdj
      · exact absurd hCA (hnot_sub_child c hc)
      · exact hAC
      · exfalso
        rcases hother with rfl | rfl
        · apply hnot_sub_child c₂ hc₂
          intro j hjC
          rcases (hunion_u ▸ hCsub_u hjC) with hj1 | hj2
          · exact absurd hj1 (Set.disjoint_left.mp hdj hjC)
          · exact hj2
        · apply hnot_sub_child c₁ hc₁
          intro j hjC
          rcases (hunion_u ▸ hCsub_u hjC) with hj1 | hj2
          · exact hj1
          · exact absurd hj2 (Set.disjoint_left.mp hdj hjC)
  have heq_u : (T.descendantLeaves u : Set (Fin p)) = C :=
    Subset.antisymm (hunion_u ▸ union_subset (hchild_sub c₁ hc₁) (hchild_sub c₂ hc₂)) hCsub_u
  by_cases hur : u = T.root
  · subst hur
    have hCuniv : C = Set.univ := by
      rw [← heq_u]
      simp
    exact (h𝒞'lam.1 C hC𝒞').2 hCuniv
  · exact hCnot ⟨u, hur, hunleaf, heq_u⟩

/-- **Topology-Cone Correspondence**: two binary rooted phylogenetic trees `T₁, T₂` on `p ≥ 2`
leaves have the same leaf-labeled topology (`SameTopology T₁ T₂`) if and only if their maximal
nested cones `nestedCone (cliqueEdges '' T₁.properClades)` and
`nestedCone (cliqueEdges '' T₂.properClades)` coincide. -/
theorem sameTopology_iff_nestedCone_properClades_eq_of_isBinary {p : ℕ} (hp : 2 ≤ p)
    {T₁ T₂ : RootedPhyloTree p} (h₁ : T₁.IsBinary) (h₂ : T₂.IsBinary) :
    SameTopology T₁ T₂ ↔
      nestedCone (cliqueEdges '' T₁.properClades) =
        nestedCone (cliqueEdges '' T₂.properClades) := by
  have _ : Nonempty (CompleteGraphEdge p) := nonempty_completeGraphEdge hp
  rw [nestedCone_eq_nestedCone_iff (completeGraphMatroid_ground p)
    (T₁.isNestedSet_properClades hp) (T₂.isNestedSet_properClades hp)]
  have hcl_iff : cliqueEdges '' T₁.properClades = cliqueEdges '' T₂.properClades ↔
      T₁.properClades = T₂.properClades := by
    refine ⟨fun heq ↦ Set.Subset.antisymm ?_ ?_, congrArg _⟩
    · intro A hA
      obtain ⟨B, hB, hAB⟩ := heq ▸ mem_image_of_mem cliqueEdges hA
      rwa [← cliqueEdges_injOn p ((T₂.isClusterLaminar_properClades hp).1 B hB).1
        ((T₁.isClusterLaminar_properClades hp).1 A hA).1 hAB]
    · intro A hA
      obtain ⟨B, hB, hAB⟩ := heq.symm ▸ mem_image_of_mem cliqueEdges hA
      rwa [← cliqueEdges_injOn p ((T₁.isClusterLaminar_properClades hp).1 B hB).1
        ((T₂.isClusterLaminar_properClades hp).1 A hA).1 hAB]
  rw [hcl_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    have hroot : φ T₁.root = T₂.root := SameTopology.map_root_of_isBinary h₁ h₂ φ
    have hanc_iff : ∀ u v : Fin T₁.numVertices,
        T₂.isTree.IsAncestor T₂.root (φ u) (φ v) ↔ T₁.isTree.IsAncestor T₁.root u v := by
      intro u v
      rw [T₂.isTree.isAncestor_iff_dist_add_dist_eq, T₁.isTree.isAncestor_iff_dist_add_dist_eq,
        ← hroot, φ.dist_eq u v, φ.dist_eq T₁.root u, φ.dist_eq T₁.root v]
    have hclade_map : ∀ u : Fin T₁.numVertices,
        T₂.descendantLeaves (φ u) = T₁.descendantLeaves u := by
      intro u
      ext i
      simp only [RootedPhyloTree.mem_descendantLeaves_iff, ← hφ i, hanc_iff]
    ext A
    simp only [RootedPhyloTree.properClades_def, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hur, hunleaf, rfl⟩
      refine ⟨φ u, fun h ↦ hur (φ.injective (h.trans hroot.symm)), ?_,
        Finset.coe_inj.mpr (hclade_map u)⟩
      rintro ⟨i, hi⟩
      exact hunleaf ⟨i, φ.injective ((hφ i).trans hi)⟩
    · rintro ⟨v, hvr, hvnleaf, rfl⟩
      refine ⟨φ.symm v, fun h ↦ hvr (by rw [← hroot, ← h, φ.apply_symm_apply]), ?_, ?_⟩
      · rintro ⟨i, hi⟩
        exact hvnleaf ⟨i, by rw [← hφ i, hi, φ.apply_symm_apply]⟩
      · exact Finset.coe_inj.mpr (by simpa using (hclade_map (φ.symm v)).symm)
  · intro hproper
    apply sameTopology_of_nonleaf_descendantLeaves_eq hp
    have hdecomp : ∀ T : RootedPhyloTree p,
        {C : Finset (Fin p) | ∃ u ∉ Set.range T.leaf, T.descendantLeaves u = C} =
          insert Finset.univ {C : Finset (Fin p) | (C : Set (Fin p)) ∈ T.properClades} := by
      intro T
      ext C
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, RootedPhyloTree.properClades_def]
      constructor
      · rintro ⟨u, hunleaf, rfl⟩
        by_cases hur : u = T.root
        · subst hur; exact Or.inl (T.descendantLeaves_root)
        · exact Or.inr ⟨u, hur, hunleaf, rfl⟩
      · rintro (rfl | ⟨u, _, hunleaf, hC⟩)
        · exact ⟨T.root, T.root_not_leaf, T.descendantLeaves_root⟩
        · exact ⟨u, hunleaf, Finset.coe_injective hC⟩
    rw [hdecomp T₁, hdecomp T₂]
    congr 1
    ext C
    simp [hproper]

/-- **Circuit-Gap Branch-Length Identity** (`prototype.tex`, line 477, factor-of-`2` repair):
for every equidistant rooted phylogenetic tree `T` on `p ≥ 3` leaves whose internal edges all
have strictly positive weight, the tropical circuit gap `circuitGap (completeGraphMatroid p)
(toCompleteGraphWeight T.treeMetric)` equals `2 * T.minInternalEdgeWeight` (twice the minimal
internal branch length, matching the Gascuel–McKenzie cluster-gap scaling). -/
theorem circuitGap_completeGraphMatroid_treeMetric {p : ℕ} (hp : 3 ≤ p)
    {T : RootedPhyloTree p} (hEq : T.IsEquidistant) (hne : T.internalEdges.Nonempty)
    (hpos : ∀ e ∈ T.internalEdges, 0 < T.edgeWeight e) :
    circuitGap (completeGraphMatroid p) (toCompleteGraphWeight T.treeMetric) =
      2 * T.minInternalEdgeWeight := by
  classical
  have hp2 : 2 ≤ p := by omega
  have _ : Nonempty (CompleteGraphEdge p) := nonempty_completeGraphEdge hp2
  obtain ⟨h, hh⟩ := hEq
  obtain ⟨μ, hμ_nonneg, hμ_vert, hvec⟩ := toCompleteGraphWeight_treeMetric_eq hp2 hh
  let S := cliqueEdges '' T.properClades
  have hS : IsNestedSet (completeGraphMatroid p) S := T.isNestedSet_properClades hp2
  have hw_int : toCompleteGraphWeight T.treeMetric ∈ intrinsicInterior ℝ (nestedCone S) :=
    toCompleteGraphWeight_treeMetric_mem_intrinsicInterior hp2 ⟨h, hh⟩ hpos
  let w := toCompleteGraphWeight T.treeMetric
  have hgap_ge : ∀ C : Set (CompleteGraphEdge p),
      (completeGraphMatroid p).IsCircuit C → setMax₁ C w ≠ setMax₂ C w →
        2 * T.minInternalEdgeWeight ≤ setMax₁ C w - setMax₂ C w := by
    intro C hC hne_gap
    have hCne : C.Nonempty := hC.nonempty
    obtain ⟨e₁, he₁C, he₁_max⟩ := exists_mem_eq_setMax₁ hCne w
    have hlt12 : setMax₂ C w < setMax₁ C w :=
      lt_of_le_of_ne (setMax₂_le_setMax₁ C w) hne_gap.symm
    obtain ⟨e₂, he₂sdiff, he₂_max⟩ :=
      exists_mem_sdiff_eq_setMax₂ (setMax₂_lt_setMax₁_iff.mp hlt12)
    have he₂C : e₂ ∈ C := he₂sdiff.1
    have hargmax := hS.circuitArgmax_eq_of_mem_intrinsicInterior_nestedCone hw_int hC
    have he₂_not_argmax : e₂ ∉ circuitArgmax C w := he₂sdiff.2
    rw [hargmax, Set.mem_sdiff, not_and, Set.mem_iUnion, not_not] at he₂_not_argmax
    obtain ⟨F₀, hF₀⟩ := he₂_not_argmax he₂C
    rw [Set.mem_iUnion] at hF₀
    obtain ⟨⟨hF₀S, hCF₀⟩, he₂F₀⟩ := hF₀
    have hval : ∀ e : CompleteGraphEdge p,
        w e = 2 * h - ∑ F ∈ (toFinite S).toFinset.filter (e ∈ ·), μ F := by
      intro e
      have hv := congrFun hvec e
      simp only [w, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        Finset.sum_apply, indicatorVec_def, Set.indicator_apply, Finset.sum_filter,
        mul_ite, mul_zero] at hv ⊢
      exact hv
    have hsub_filt : (toFinite S).toFinset.filter (e₁ ∈ ·) ⊆
        (toFinite S).toFinset.filter (e₂ ∈ ·) := by
      intro F hF
      simp only [Finset.mem_filter, Finite.mem_toFinset] at hF ⊢
      refine ⟨hF.1, ?_⟩
      by_contra he₂_notF
      have he₁_argmax : e₁ ∈ circuitArgmax C w := ⟨he₁C, fun f hf ↦ by
        rw [he₁_max]
        exact le_setMax₁ hf⟩
      rw [hargmax, Set.mem_sdiff, Set.mem_iUnion] at he₁_argmax
      have hCF : C ⊆ F := by
        by_contra hnotCF
        exact he₁_argmax.2 ⟨F, Set.mem_iUnion.mpr ⟨⟨hF.1, hnotCF⟩, hF.2⟩⟩
      exact he₂_notF (hCF he₂C)
    have hF₀_mem₂ : F₀ ∈ (toFinite S).toFinset.filter (e₂ ∈ ·) :=
      Finset.mem_filter.mpr ⟨(Finite.mem_toFinset _).mpr hF₀S, he₂F₀⟩
    have hF₀_not₁ : F₀ ∉ (toFinite S).toFinset.filter (e₁ ∈ ·) := by
      simp only [Finset.mem_filter, Finite.mem_toFinset, not_and]
      intro _ he₁F₀
      have he₁_argmax : e₁ ∈ circuitArgmax C w := ⟨he₁C, fun f hf ↦ by
        rw [he₁_max]
        exact le_setMax₁ hf⟩
      rw [hargmax, Set.mem_sdiff, Set.mem_iUnion] at he₁_argmax
      exact he₁_argmax.2 ⟨F₀, Set.mem_iUnion.mpr ⟨⟨hF₀S, hCF₀⟩, he₁F₀⟩⟩
    have hsum_diff :
        ∑ F ∈ (toFinite S).toFinset.filter (e₁ ∈ ·), μ F + μ F₀ ≤
          ∑ F ∈ (toFinite S).toFinset.filter (e₂ ∈ ·), μ F := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.insert_subset hF₀_mem₂ hsub_filt)
        (fun F hF _ ↦ hμ_nonneg F ((Finite.mem_toFinset _).mp (Finset.mem_filter.mp hF).1))
      rwa [Finset.sum_insert hF₀_not₁, add_comm] at h1
    obtain ⟨A, ⟨u, hur, hunleaf, rfl⟩, rfl⟩ := hF₀S
    have hmin_le :
        2 * T.minInternalEdgeWeight ≤ μ (cliqueEdges (T.descendantLeaves u : Set (Fin p))) := by
      rw [hμ_vert u hur hunleaf]
      exact mul_le_mul_of_nonneg_left
        (T.minInternalEdgeWeight_le ((parentEdge_mem_internalEdges_iff T hur).mpr hunleaf))
        zero_le_two
    linarith [hval e₁, hval e₂]
  obtain ⟨e_min, he_min, he_min_eq⟩ := T.exists_mem_internalEdges_eq_minInternalEdgeWeight hne
  obtain ⟨u, ⟨hur, hunleaf, rfl⟩, -⟩ :=
    existsUnique_parentEdge_of_mem_internalEdges T he_min
  let par := T.isTree.treeParent T.root u
  have hpar_unleaf : par ∉ Set.range T.leaf := by
    rintro ⟨i, hi⟩
    have hc : T.isTree.IsChild T.root (T.leaf i) u :=
      hi ▸ T.isTree.isChild_treeParent hur
    exact T.not_isChild_leaf i u hc
  have hpar_ch : 1 < (T.isTree.children T.root par).ncard := by
    have := T.two_le_ncard_children_of_not_leaf hp2 hpar_unleaf
    omega
  obtain ⟨v, hv_ch, hvu⟩ := Set.exists_ne_of_one_lt_ncard hpar_ch u
  have hu_ch : 1 < (T.isTree.children T.root u).ncard := by
    have := T.two_le_ncard_children_of_not_leaf hp2 hunleaf
    omega
  obtain ⟨u₁, hu₁_ch⟩ :=
    Set.nonempty_of_ncard_ne_zero (s := T.isTree.children T.root u) (by omega)
  obtain ⟨u₂, hu₂_ch, hu₁₂⟩ := Set.exists_ne_of_one_lt_ncard hu_ch u₁
  obtain ⟨i, hi⟩ := T.descendantLeaves_nonempty hp2 u₁
  obtain ⟨j, hj⟩ := T.descendantLeaves_nonempty hp2 u₂
  obtain ⟨k, hk⟩ := T.descendantLeaves_nonempty hp2 v
  rw [T.mem_descendantLeaves_iff] at hi hj hk
  have hij : i ≠ j := fun h ↦ Set.disjoint_left.mp
    (T.isTree.disjoint_sector_of_isChild_ne hu₁_ch hu₂_ch hu₁₂.symm) hi (h ▸ hj)
  have hik : i ≠ k := fun h ↦ Set.disjoint_left.mp
    (T.isTree.disjoint_sector_of_isChild_ne (T.isTree.isChild_treeParent hur) hv_ch hvu.symm)
    (T.isTree.isAncestor_trans hu₁_ch.isAncestor hi) (h ▸ hk)
  have hjk : j ≠ k := fun h ↦ Set.disjoint_left.mp
    (T.isTree.disjoint_sector_of_isChild_ne (T.isTree.isChild_treeParent hur) hv_ch hvu.symm)
    (T.isTree.isAncestor_trans hu₂_ch.isAncestor hj) (h ▸ hk)
  have hlca_ij : T.lca (T.leaf i) (T.leaf j) = u := by
    apply T.isTree.isAncestor_antisymm
    · by_contra hnot
      have hne_u : T.lca (T.leaf i) (T.leaf j) ≠ u := fun h ↦
        hnot (by rw [h]; exact T.isTree.isAncestor_refl T.root u)
      have hanc_u : T.isTree.IsAncestor T.root u (T.lca (T.leaf i) (T.leaf j)) :=
        (T.isAncestor_lca_iff (T.leaf i) (T.leaf j) u).mpr
          ⟨T.isTree.isAncestor_trans hu₁_ch.isAncestor hi,
           T.isTree.isAncestor_trans hu₂_ch.isAncestor hj⟩
      obtain ⟨c, ⟨huc, hclca⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child
        (o := T.root) (u := u) (v := T.lca (T.leaf i) (T.leaf j))).mp ⟨hanc_u, hne_u⟩
      have hci : T.isTree.IsAncestor T.root c (T.leaf i) :=
        T.isTree.isAncestor_trans hclca (T.lca_isAncestor_left (T.leaf i) (T.leaf j))
      have hcj : T.isTree.IsAncestor T.root c (T.leaf j) :=
        T.isTree.isAncestor_trans hclca (T.lca_isAncestor_right (T.leaf i) (T.leaf j))
      by_cases hcu₁ : c = u₁
      · subst hcu₁
        exact Set.disjoint_left.mp (T.isTree.disjoint_sector_of_isChild_ne hu₁_ch hu₂_ch hu₁₂.symm)
          hcj hj
      · exact Set.disjoint_left.mp (T.isTree.disjoint_sector_of_isChild_ne huc hu₁_ch hcu₁)
          hci hi
    · exact (T.isAncestor_lca_iff (T.leaf i) (T.leaf j) u).mpr
        ⟨T.isTree.isAncestor_trans hu₁_ch.isAncestor hi,
         T.isTree.isAncestor_trans hu₂_ch.isAncestor hj⟩
  have hlca_ik : T.lca (T.leaf i) (T.leaf k) = par := by
    apply T.isTree.isAncestor_antisymm
    · by_contra hnot
      have hne_p : T.lca (T.leaf i) (T.leaf k) ≠ par := fun h ↦
        hnot (by rw [h]; exact T.isTree.isAncestor_refl T.root par)
      have hanc_p : T.isTree.IsAncestor T.root par (T.lca (T.leaf i) (T.leaf k)) :=
        (T.isAncestor_lca_iff (T.leaf i) (T.leaf k) par).mpr
          ⟨T.isTree.isAncestor_trans (T.isTree.isChild_treeParent hur).isAncestor
             (T.isTree.isAncestor_trans hu₁_ch.isAncestor hi),
           T.isTree.isAncestor_trans hv_ch.isAncestor hk⟩
      obtain ⟨c, ⟨hpc, hclca⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child
        (o := T.root) (u := par) (v := T.lca (T.leaf i) (T.leaf k))).mp ⟨hanc_p, hne_p⟩
      have hci : T.isTree.IsAncestor T.root c (T.leaf i) :=
        T.isTree.isAncestor_trans hclca (T.lca_isAncestor_left (T.leaf i) (T.leaf k))
      have hck : T.isTree.IsAncestor T.root c (T.leaf k) :=
        T.isTree.isAncestor_trans hclca (T.lca_isAncestor_right (T.leaf i) (T.leaf k))
      by_cases hcu : c = u
      · subst hcu
        exact Set.disjoint_left.mp
          (T.isTree.disjoint_sector_of_isChild_ne (T.isTree.isChild_treeParent hur) hv_ch hvu.symm)
          hck hk
      · exact Set.disjoint_left.mp
          (T.isTree.disjoint_sector_of_isChild_ne hpc (T.isTree.isChild_treeParent hur) hcu)
          hci (T.isTree.isAncestor_trans hu₁_ch.isAncestor hi)
    · exact (T.isAncestor_lca_iff (T.leaf i) (T.leaf k) par).mpr
        ⟨T.isTree.isAncestor_trans (T.isTree.isChild_treeParent hur).isAncestor
           (T.isTree.isAncestor_trans hu₁_ch.isAncestor hi),
         T.isTree.isAncestor_trans hv_ch.isAncestor hk⟩
  have hlca_jk : T.lca (T.leaf j) (T.leaf k) = par := by
    apply T.isTree.isAncestor_antisymm
    · by_contra hnot
      have hne_p : T.lca (T.leaf j) (T.leaf k) ≠ par := fun h ↦
        hnot (by rw [h]; exact T.isTree.isAncestor_refl T.root par)
      have hanc_p : T.isTree.IsAncestor T.root par (T.lca (T.leaf j) (T.leaf k)) :=
        (T.isAncestor_lca_iff (T.leaf j) (T.leaf k) par).mpr
          ⟨T.isTree.isAncestor_trans (T.isTree.isChild_treeParent hur).isAncestor
             (T.isTree.isAncestor_trans hu₂_ch.isAncestor hj),
           T.isTree.isAncestor_trans hv_ch.isAncestor hk⟩
      obtain ⟨c, ⟨hpc, hclca⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child
        (o := T.root) (u := par) (v := T.lca (T.leaf j) (T.leaf k))).mp ⟨hanc_p, hne_p⟩
      have hcj : T.isTree.IsAncestor T.root c (T.leaf j) :=
        T.isTree.isAncestor_trans hclca (T.lca_isAncestor_left (T.leaf j) (T.leaf k))
      have hck : T.isTree.IsAncestor T.root c (T.leaf k) :=
        T.isTree.isAncestor_trans hclca (T.lca_isAncestor_right (T.leaf j) (T.leaf k))
      by_cases hcu : c = u
      · subst hcu
        exact Set.disjoint_left.mp
          (T.isTree.disjoint_sector_of_isChild_ne (T.isTree.isChild_treeParent hur) hv_ch hvu.symm)
          hck hk
      · exact Set.disjoint_left.mp
          (T.isTree.disjoint_sector_of_isChild_ne hpc (T.isTree.isChild_treeParent hur) hcu)
          hcj (T.isTree.isAncestor_trans hu₂_ch.isAncestor hj)
    · exact (T.isAncestor_lca_iff (T.leaf j) (T.leaf k) par).mpr
        ⟨T.isTree.isAncestor_trans (T.isTree.isChild_treeParent hur).isAncestor
           (T.isTree.isAncestor_trans hu₂_ch.isAncestor hj),
         T.isTree.isAncestor_trans hv_ch.isAncestor hk⟩
  let C₀ : Set (CompleteGraphEdge p) :=
    {mkCompleteEdge i j hij, mkCompleteEdge j k hjk, mkCompleteEdge i k hik}
  have hC₀ : (completeGraphMatroid p).IsCircuit C₀ :=
    triangleCircuit' hij hjk hik
  have hw_ij : w (mkCompleteEdge i j hij) = 2 * h - 2 * T.pathDist T.root u := by
    simp only [w, toCompleteGraphWeight_mkCompleteEdge, RootedPhyloTree.treeMetric_apply]
    rw [T.pathDist_eq_add_sub_two_mul_lca (T.leaf i) (T.leaf j), hh i, hh j, hlca_ij]
    ring
  have hw_ik : w (mkCompleteEdge i k hik) = 2 * h - 2 * T.pathDist T.root par := by
    simp only [w, toCompleteGraphWeight_mkCompleteEdge, RootedPhyloTree.treeMetric_apply]
    rw [T.pathDist_eq_add_sub_two_mul_lca (T.leaf i) (T.leaf k), hh i, hh k, hlca_ik]
    ring
  have hw_jk : w (mkCompleteEdge j k hjk) = 2 * h - 2 * T.pathDist T.root par := by
    simp only [w, toCompleteGraphWeight_mkCompleteEdge, RootedPhyloTree.treeMetric_apply]
    rw [T.pathDist_eq_add_sub_two_mul_lca (T.leaf j) (T.leaf k), hh j, hh k, hlca_jk]
    ring
  have hchild_dist : T.pathDist T.root u = T.pathDist T.root par + T.edgeWeight s(par, u) :=
    T.pathDist_child (T.isTree.isChild_treeParent hur)
  have hpos_edge : 0 < T.edgeWeight s(par, u) := hpos _ he_min
  have hmax1_C₀ : setMax₁ C₀ w = 2 * h - 2 * T.pathDist T.root par := by
    apply le_antisymm
    · obtain ⟨e, he, heq⟩ :=
        exists_mem_eq_setMax₁ (C := C₀) ⟨mkCompleteEdge i k hik, by simp [C₀]⟩ w
      simp only [C₀, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> linarith
    · rw [← hw_ik]
      exact le_setMax₁ (by simp [C₀])
  have he_ij_sdiff : mkCompleteEdge i j hij ∈ C₀ \ circuitArgmax C₀ w := by
    refine ⟨by simp [C₀], fun hmem ↦ ?_⟩
    have heq := (mem_circuitArgmax_iff_eq_setMax₁.mp hmem).2
    linarith
  have hss_C₀ : circuitArgmax C₀ w ⊂ C₀ :=
    ssubset_of_subset_of_ne (circuitArgmax_subset C₀ w) fun heq ↦
      he_ij_sdiff.2 (heq.symm ▸ he_ij_sdiff.1)
  have hmax2_C₀ : setMax₂ C₀ w = 2 * h - 2 * T.pathDist T.root u := by
    apply le_antisymm
    · obtain ⟨e, he_sdiff, he_eq⟩ := exists_mem_sdiff_eq_setMax₂ hss_C₀
      have hlt := lt_setMax₁_of_mem_sdiff_circuitArgmax he_sdiff
      have heC : e ∈ C₀ := he_sdiff.1
      simp only [C₀, Set.mem_insert_iff, Set.mem_singleton_iff] at heC
      rcases heC with rfl | rfl | rfl <;> linarith
    · have hle := le_setMax₂_of_mem_sdiff he_ij_sdiff
      linarith
  have hgap_C₀ : setMax₁ C₀ w - setMax₂ C₀ w = 2 * T.minInternalEdgeWeight := by
    rw [hmax1_C₀, hmax2_C₀, hchild_dist, ← he_min_eq]
    ring
  have hne_C₀ : setMax₁ C₀ w ≠ setMax₂ C₀ w := by
    rw [hmax1_C₀, hmax2_C₀, hchild_dist]
    linarith
  have h_le : circuitGap (completeGraphMatroid p) w ≤ 2 * T.minInternalEdgeWeight :=
    hgap_C₀ ▸ circuitGap_le_of_isCircuit hC₀ hss_C₀
  have h_ge : 2 * T.minInternalEdgeWeight ≤ circuitGap (completeGraphMatroid p) w := by
    rw [circuitGap_def]
    dsimp only
    split_ifs with hne_set
    · refine Finset.le_inf' hne_set _ fun C hC ↦ ?_
      have hC' := (Finite.mem_toFinset _).mp hC
      exact hgap_ge C hC'.1 (sub_ne_zero.mp hC'.2)
    · exfalso
      apply hne_set
      refine ⟨C₀, (Finite.mem_toFinset _).mpr ⟨hC₀, sub_ne_zero.mpr hne_C₀⟩⟩
  exact le_antisymm h_le h_ge

end CladeConeAndCircuitGap

end Papers.arxiv_2505_09584
