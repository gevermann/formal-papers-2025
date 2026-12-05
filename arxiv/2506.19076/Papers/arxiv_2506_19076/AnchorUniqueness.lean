module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos M Hernandez-Suarez, "Fast and
   Accurate Reconstruction of Voronoi Generators in Large Tessellations", arXiv:2506.19076,
   https://arxiv.org/abs/2506.19076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19076.AnchorKernel

/-!
# Anchor-Patch Uniqueness, Normal Equations, and Parallel-Ridge Nullspace

This module formalizes the global injectivity, unique solvability, normal-equations recovery, and
degenerate parallel-ridge nullspace of the anchor-patch linear system from Section 2.2(b)–(c) and
Appendix A of Carlos M Hernandez-Suarez, *Fast and Accurate Reconstruction of
Voronoi Generators in Large Tessellations* (`arXiv:2506.19076`,
`VoronoiFast.tex`):

- **Radial linear independence across distinct ridge endpoints**: two distinct points
  $v_1 \ne v_2$ on any perpendicular bisector automatically yield linearly independent radial
  directions $g_0 - v_1$ and $g_0 - v_2$ (`linearIndependent_sub_of_distinct_perpBisector_points`,
  `inf_span_sub_eq_bot_of_distinct_perpBisector_points`).
- **Full column rank, unique solvability, and normal equations**: intersecting the radial kernels
  of two cyclic triples with distinct vertices gives trivial nullspace, injectivity of
  `anchorPatchMatrix.mulVec`, unique solvability of $\mathbf{M}\mathbf{z} = \mathbf{b}$
  (`existsUnique_anchorPatch_solution`), invertibility of $\mathbf{M}^\top\mathbf{M}$
  (`isUnit_transpose_mul_anchorPatchMatrix`), and exact recovery via normal equations
  $(\mathbf{M}^\top\mathbf{M})^{-1}\mathbf{M}^\top\mathbf{b} = \mathrm{stackGenerators}\,g_0\,g$
  (`normalEquations_recover_stackGenerators`).
- **Degenerate parallel-ridge nullspace and five-site benchmark**: when all anchor and cyclic
  reflectors share a common unit direction $u$, the nullspace of $\mathbf{M}$ is $1$-dimensional,
  spanned by uniform translation along $u$ (`ker_anchorPatchMatrix_parallel_iff`,
  `finrank_ker_anchorPatchMatrix_parallel`); `planar_five_site_anchorPatch_witness` jointly
  inhabits all hypotheses on a bounded square interior Voronoi cell with $k = 4$.

## Main declarations

- `Papers.arxiv_2506_19076.linearIndependent_sub_of_distinct_perpBisector_points`,
  `Papers.arxiv_2506_19076.inf_span_sub_eq_bot_of_distinct_perpBisector_points`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_eq_zero_iff_eq_zero`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_injective`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_injective_of_distinct_ridge_vertices`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_eq_rhs_iff_eq_stackGenerators`,
  `Papers.arxiv_2506_19076.existsUnique_anchorPatch_solution`,
  `Papers.arxiv_2506_19076.isUnit_transpose_mul_anchorPatchMatrix`,
  `Papers.arxiv_2506_19076.normalEquations_recover_stackGenerators`:
  automatic radial linear independence across distinct ridge endpoints, full column rank, unique
  solvability, and normal-equations generator recovery.
- `Papers.arxiv_2506_19076.ker_anchorPatchMatrix_parallel_iff`,
  `Papers.arxiv_2506_19076.finrank_ker_anchorPatchMatrix_parallel`,
  `Papers.arxiv_2506_19076.planar_five_site_anchorPatch_witness`:
  $1$-dimensional parallel-ridge translation nullspace and five-site interior square Voronoi
  benchmark.

## Source correspondence

Corresponds to `VoronoiFast.tex` (`arXiv:2506.19076`):
- Section 2.2(b)–(c) (line 298, nonsingularity of the $2(k + 1) \times 2(k + 1)$ normal system on a
  bounded non-degenerate anchor cell):
  `Papers.arxiv_2506_19076.isUnit_transpose_mul_anchorPatchMatrix`,
  `Papers.arxiv_2506_19076.normalEquations_recover_stackGenerators`.
- Appendix A (`\label{A1}`, lines 562–578, Step 4 uniqueness across distinct ridge endpoints and
  $1$-dimensional translation nullspace when all ridges are parallel):
  `Papers.arxiv_2506_19076.linearIndependent_sub_of_distinct_perpBisector_points`,
  `Papers.arxiv_2506_19076.inf_span_sub_eq_bot_of_distinct_perpBisector_points`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_eq_zero_iff_eq_zero`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_injective`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_injective_of_distinct_ridge_vertices`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_eq_rhs_iff_eq_stackGenerators`,
  `Papers.arxiv_2506_19076.existsUnique_anchorPatch_solution`,
  `Papers.arxiv_2506_19076.ker_anchorPatchMatrix_parallel_iff`,
  `Papers.arxiv_2506_19076.finrank_ker_anchorPatchMatrix_parallel`,
  `Papers.arxiv_2506_19076.planar_five_site_anchorPatch_witness`.

## Formalization Notes

- **Appendix A (`\label{A1}`, Step 3, lines 562–565) — multi-vertex completion of the uniqueness
  proof**: Uniqueness of the full anchor-patch system holds as stated in Section 2.1.3 and
  Appendix A because any finite ridge of the anchor cell is bounded by two distinct Voronoi
  vertices $\mathbf{v}_1 \ne \mathbf{v}_2$, whose radial lines
  $\mathbb{R} \cdot (\mathbf{g}_0 - \mathbf{v}_1)$ and
  $\mathbb{R} \cdot (\mathbf{g}_0 - \mathbf{v}_2)$ have trivial intersection
  (`linearIndependent_sub_of_distinct_perpBisector_points`,
  `anchorPatchMatrix_mulVec_injective_of_distinct_ridge_vertices`,
  `existsUnique_anchorPatch_solution`).
-/

public section

open EuclideanGeometry
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2506_19076

/-! ### Radial Linear Independence, Full Uniqueness, and Normal Equations -/

private lemma two_mul_inner_sub_perpBisector {g₀ g₁ v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ AffineSubspace.perpBisector g₀ g₁) :
    2 * ⟪g₀ - v, g₁ - g₀⟫ = -‖g₁ - g₀‖ ^ 2 := by
  have hdist : dist v g₀ = dist v g₁ := AffineSubspace.mem_perpBisector_iff_dist_eq.mp hv
  have hsq : ‖v - g₀‖ ^ 2 = ‖v - g₁‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, hdist]
  have hsplit : v - g₁ = (v - g₀) - (g₁ - g₀) := by abel
  rw [hsplit] at hsq
  have hexp := norm_sub_sq_real (v - g₀) (g₁ - g₀)
  have hin : ⟪g₀ - v, g₁ - g₀⟫ = -⟪v - g₀, g₁ - g₀⟫ := by
    rw [← neg_sub v g₀, inner_neg_left]
  linarith

/-- If $v_1 \ne v_2$ both lie on `AffineSubspace.perpBisector g₀ g₁` for distinct sites
$g_0 \ne g_1$, then the radial vectors $g_0 - v_1$ and $g_0 - v_2$ are linearly independent over
$\mathbb{R}$. -/
theorem linearIndependent_sub_of_distinct_perpBisector_points
    {g₀ g₁ v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hg : g₀ ≠ g₁) (hv : v₁ ≠ v₂)
    (hv₁ : v₁ ∈ AffineSubspace.perpBisector g₀ g₁)
    (hv₂ : v₂ ∈ AffineSubspace.perpBisector g₀ g₁) :
    LinearIndependent ℝ ![g₀ - v₁, g₀ - v₂] := by
  rw [linearIndependent_fin2]
  refine ⟨sub_ne_zero_of_mem_perpBisector hg hv₂, fun a ha ↦ ?_⟩
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at ha
  have hin₁ := two_mul_inner_sub_perpBisector hv₁
  have hin₂ := two_mul_inner_sub_perpBisector hv₂
  have ha_in : 2 * ⟪a • (g₀ - v₂), g₁ - g₀⟫ = 2 * ⟪g₀ - v₁, g₁ - g₀⟫ :=
    congrArg (fun x ↦ 2 * ⟪x, g₁ - g₀⟫) ha
  rw [real_inner_smul_left,
    show 2 * (a * ⟪g₀ - v₂, g₁ - g₀⟫) = a * (2 * ⟪g₀ - v₂, g₁ - g₀⟫) by ring,
    hin₂, hin₁] at ha_in
  have hnorm_ne : ‖g₁ - g₀‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hg.symm))
  have ha_one : a = 1 := by
    apply mul_right_cancel₀ (neg_ne_zero.mpr hnorm_ne)
    linarith
  rw [ha_one, one_smul] at ha
  exact hv (sub_right_inj.mp ha).symm

private lemma inf_span_eq_bot_of_linearIndependent {u v : EuclideanSpace ℝ (Fin 2)}
    (hli : LinearIndependent ℝ ![u, v]) :
    (ℝ ∙ u) ⊓ (ℝ ∙ v) = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rcases hw with ⟨hwu, hwv⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hwu
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hwv
  obtain ⟨_, hnot⟩ := linearIndependent_fin2.mp hli
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at hnot
  rw [Submodule.mem_bot]
  by_cases ha0 : a = 0
  · rw [← ha, ha0, zero_smul]
  · exfalso
    apply hnot (a⁻¹ * b)
    rw [mul_smul, hb, ← ha, inv_smul_smul₀ ha0]

/-- Two distinct points $v_1 \ne v_2$ on `AffineSubspace.perpBisector g₀ g₁` ($g_0 \ne g_1$) span
radial lines $\mathbb{R} \cdot (g_0 - v_1)$ and $\mathbb{R} \cdot (g_0 - v_2)$ intersecting only at
$0$. -/
theorem inf_span_sub_eq_bot_of_distinct_perpBisector_points
    {g₀ g₁ v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hg : g₀ ≠ g₁) (hv : v₁ ≠ v₂)
    (hv₁ : v₁ ∈ AffineSubspace.perpBisector g₀ g₁)
    (hv₂ : v₂ ∈ AffineSubspace.perpBisector g₀ g₁) :
    (ℝ ∙ (g₀ - v₁)) ⊓ (ℝ ∙ (g₀ - v₂)) = ⊥ :=
  inf_span_eq_bot_of_linearIndependent
    (linearIndependent_sub_of_distinct_perpBisector_points hg hv hv₁ hv₂)

/-- Trivial-nullspace characterization for `anchorPatchMatrix`: if two cyclic triples $i_1, i_2$
have perpendicular-bisector intersection vertices $v_1, v_2$ with linearly independent radial
vectors $g_0 - v_1$ and $g_0 - v_2$, then $\mathbf{M}\,\Delta z = \mathbf{0} \iff \Delta z =
\mathbf{0}$. -/
theorem anchorPatchMatrix_mulVec_eq_zero_iff_eq_zero {k : ℕ} [NeZero k]
    {g₀ : EuclideanSpace ℝ (Fin 2)} {g p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hne₀ : ∀ j, g₀ ≠ g j) (hneCyc : ∀ j, g (cyclicSucc j) ≠ g j)
    (hp₀ : ∀ j, p₀ j ≠ q₀ j) (hpCyc : ∀ j, pCyc j ≠ qCyc j)
    (hmem₀ : ∀ j, p₀ j ∈ AffineSubspace.perpBisector g₀ (g j) ∧
      q₀ j ∈ AffineSubspace.perpBisector g₀ (g j))
    (hmemCyc : ∀ j, pCyc j ∈ AffineSubspace.perpBisector (g j) (g (cyclicSucc j)) ∧
      qCyc j ∈ AffineSubspace.perpBisector (g j) (g (cyclicSucc j)))
    {i₁ i₂ : Fin k} {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hv₁ : v₁ ∈ (AffineSubspace.perpBisector g₀ (g i₁) : Set (EuclideanSpace ℝ (Fin 2))) ∩
      AffineSubspace.perpBisector g₀ (g (cyclicSucc i₁)))
    (hv₂ : v₂ ∈ (AffineSubspace.perpBisector g₀ (g i₂) : Set (EuclideanSpace ℝ (Fin 2))) ∩
      AffineSubspace.perpBisector g₀ (g (cyclicSucc i₂)))
    (hli : LinearIndependent ℝ ![g₀ - v₁, g₀ - v₂])
    (Δz : Fin (2 * (k + 1)) → ℝ) :
    anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ Δz = 0 ↔ Δz = 0 := by
  refine ⟨fun hker ↦ ?_, fun h0 ↦ by rw [h0, Matrix.mulVec_zero]⟩
  have hmem₁ : unstackAnchor Δz ∈ ℝ ∙ (g₀ - v₁) :=
    (ker_single_cyclic_pair_iff_mem_span
      (hne₀ i₁) (hne₀ (cyclicSucc i₁)) (hneCyc i₁)
      (hp₀ i₁) (hp₀ (cyclicSucc i₁)) (hpCyc i₁)
      (hmem₀ i₁).1 (hmem₀ i₁).2
      (hmem₀ (cyclicSucc i₁)).1 (hmem₀ (cyclicSucc i₁)).2
      (hmemCyc i₁).1 (hmemCyc i₁).2
      hv₁.1 hv₁.2).mp (ker_cyclic_substituted_eq hker i₁)
  have hmem₂ : unstackAnchor Δz ∈ ℝ ∙ (g₀ - v₂) :=
    (ker_single_cyclic_pair_iff_mem_span
      (hne₀ i₂) (hne₀ (cyclicSucc i₂)) (hneCyc i₂)
      (hp₀ i₂) (hp₀ (cyclicSucc i₂)) (hpCyc i₂)
      (hmem₀ i₂).1 (hmem₀ i₂).2
      (hmem₀ (cyclicSucc i₂)).1 (hmem₀ (cyclicSucc i₂)).2
      (hmemCyc i₂).1 (hmemCyc i₂).2
      hv₂.1 hv₂.2).mp (ker_cyclic_substituted_eq hker i₂)
  have hbot := inf_span_eq_bot_of_linearIndependent hli
  have hanch : unstackAnchor Δz = 0 := by
    rw [← Submodule.mem_bot ℝ, ← hbot]
    exact ⟨hmem₁, hmem₂⟩
  have hneigh : unstackNeighbors Δz = 0 := by
    ext j c
    have hj := ker_anchor_neighbor_eq hker j
    rw [hanch, WithLp.ofLp_zero, Matrix.mulVec_zero] at hj
    exact congr_fun hj c
  rw [← stackGenerators_unstack Δz, hanch, hneigh, stackGenerators_zero]

/-- Injectivity of `(anchorPatchMatrix p₀ q₀ pCyc qCyc).mulVec` when two cyclic triples $i_1, i_2$
meet at perpendicular-bisector vertices $v_1, v_2$ with linearly independent radial vectors
$g_0 - v_1$ and $g_0 - v_2$. -/
theorem anchorPatchMatrix_mulVec_injective {k : ℕ} [NeZero k]
    {g₀ : EuclideanSpace ℝ (Fin 2)} {g p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hne₀ : ∀ j, g₀ ≠ g j) (hneCyc : ∀ j, g (cyclicSucc j) ≠ g j)
    (hp₀ : ∀ j, p₀ j ≠ q₀ j) (hpCyc : ∀ j, pCyc j ≠ qCyc j)
    (hmem₀ : ∀ j, p₀ j ∈ AffineSubspace.perpBisector g₀ (g j) ∧
      q₀ j ∈ AffineSubspace.perpBisector g₀ (g j))
    (hmemCyc : ∀ j, pCyc j ∈ AffineSubspace.perpBisector (g j) (g (cyclicSucc j)) ∧
      qCyc j ∈ AffineSubspace.perpBisector (g j) (g (cyclicSucc j)))
    {i₁ i₂ : Fin k} {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hv₁ : v₁ ∈ (AffineSubspace.perpBisector g₀ (g i₁) : Set (EuclideanSpace ℝ (Fin 2))) ∩
      AffineSubspace.perpBisector g₀ (g (cyclicSucc i₁)))
    (hv₂ : v₂ ∈ (AffineSubspace.perpBisector g₀ (g i₂) : Set (EuclideanSpace ℝ (Fin 2))) ∩
      AffineSubspace.perpBisector g₀ (g (cyclicSucc i₂)))
    (hli : LinearIndependent ℝ ![g₀ - v₁, g₀ - v₂]) :
    Function.Injective (anchorPatchMatrix p₀ q₀ pCyc qCyc).mulVec := by
  intro z z' h
  have hsub : anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ (z - z') = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  exact sub_eq_zero.mp ((anchorPatchMatrix_mulVec_eq_zero_iff_eq_zero
    hne₀ hneCyc hp₀ hpCyc hmem₀ hmemCyc hv₁ hv₂ hli (z - z')).mp hsub)

/-- Full column injectivity of `anchorPatchMatrix` on a planar Voronoi anchor patch whenever a
single ridge `cyclicSucc i₁` is bounded by two distinct Voronoi vertices $v_1 \ne v_2$ shared with
its two adjacent cyclic neighbor triples $i_1$ and `cyclicSucc i₁`. -/
theorem anchorPatchMatrix_mulVec_injective_of_distinct_ridge_vertices {k : ℕ} [NeZero k]
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {g₀ : EuclideanSpace ℝ (Fin 2)} {g p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hg₀ : g₀ ∈ S) (hg : ∀ j, g j ∈ S)
    (hne₀ : ∀ j, g₀ ≠ g j) (hneCyc : ∀ j, g (cyclicSucc j) ≠ g j)
    (hp₀ : ∀ j, p₀ j ≠ q₀ j) (hpCyc : ∀ j, pCyc j ≠ qCyc j)
    (hmem₀ : ∀ j,
      p₀ j ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g j) ∧
        q₀ j ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g j))
    (hmemCyc : ∀ j,
      pCyc j ∈ Metric.voronoiCell S (g j) ∩ Metric.voronoiCell S (g (cyclicSucc j)) ∧
        qCyc j ∈ Metric.voronoiCell S (g j) ∩ Metric.voronoiCell S (g (cyclicSucc j)))
    {i₁ : Fin k} {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hv : v₁ ≠ v₂)
    (hv₁ : v₁ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g i₁) ∩
      Metric.voronoiCell S (g (cyclicSucc i₁)))
    (hv₂ : v₂ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g (cyclicSucc i₁)) ∩
      Metric.voronoiCell S (g (cyclicSucc (cyclicSucc i₁)))) :
    Function.Injective (anchorPatchMatrix p₀ q₀ pCyc qCyc).mulVec := by
  have hv₁_p1 : v₁ ∈ AffineSubspace.perpBisector g₀ (g i₁) :=
    voronoiCell_inter_subset_perpBisector hg₀ (hg i₁) ⟨hv₁.1.1, hv₁.1.2⟩
  have hv₁_p2 : v₁ ∈ AffineSubspace.perpBisector g₀ (g (cyclicSucc i₁)) :=
    voronoiCell_inter_subset_perpBisector hg₀ (hg (cyclicSucc i₁)) ⟨hv₁.1.1, hv₁.2⟩
  have hv₂_p1 : v₂ ∈ AffineSubspace.perpBisector g₀ (g (cyclicSucc i₁)) :=
    voronoiCell_inter_subset_perpBisector hg₀ (hg (cyclicSucc i₁)) ⟨hv₂.1.1, hv₂.1.2⟩
  have hv₂_p2 : v₂ ∈ AffineSubspace.perpBisector g₀ (g (cyclicSucc (cyclicSucc i₁))) :=
    voronoiCell_inter_subset_perpBisector hg₀ (hg (cyclicSucc (cyclicSucc i₁))) ⟨hv₂.1.1, hv₂.2⟩
  exact anchorPatchMatrix_mulVec_injective hne₀ hneCyc hp₀ hpCyc
    (fun j ↦ ⟨voronoiCell_inter_subset_perpBisector hg₀ (hg j) (hmem₀ j).1,
      voronoiCell_inter_subset_perpBisector hg₀ (hg j) (hmem₀ j).2⟩)
    (fun j ↦ ⟨voronoiCell_inter_subset_perpBisector (hg j) (hg (cyclicSucc j)) (hmemCyc j).1,
      voronoiCell_inter_subset_perpBisector (hg j) (hg (cyclicSucc j)) (hmemCyc j).2⟩)
    ⟨hv₁_p1, hv₁_p2⟩ ⟨hv₂_p1, hv₂_p2⟩
    (linearIndependent_sub_of_distinct_perpBisector_points (hne₀ (cyclicSucc i₁)) hv hv₁_p2 hv₂_p1)

/-- Under the Voronoi ridge consistency and distinct-vertex hypotheses, a vector $z$ solves
$\mathbf{M} z = \mathbf{b}$ if and only if $z = \mathrm{stackGenerators}\,g_0\,g$. -/
theorem anchorPatchMatrix_mulVec_eq_rhs_iff_eq_stackGenerators {k : ℕ} [NeZero k]
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {g₀ : EuclideanSpace ℝ (Fin 2)} {g p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hg₀ : g₀ ∈ S) (hg : ∀ j, g j ∈ S)
    (hne₀ : ∀ j, g₀ ≠ g j) (hneCyc : ∀ j, g (cyclicSucc j) ≠ g j)
    (hp₀ : ∀ j, p₀ j ≠ q₀ j) (hpCyc : ∀ j, pCyc j ≠ qCyc j)
    (hmem₀ : ∀ j,
      p₀ j ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g j) ∧
        q₀ j ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g j))
    (hmemCyc : ∀ j,
      pCyc j ∈ Metric.voronoiCell S (g j) ∩ Metric.voronoiCell S (g (cyclicSucc j)) ∧
        qCyc j ∈ Metric.voronoiCell S (g j) ∩ Metric.voronoiCell S (g (cyclicSucc j)))
    {i₁ : Fin k} {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hv : v₁ ≠ v₂)
    (hv₁ : v₁ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g i₁) ∩
      Metric.voronoiCell S (g (cyclicSucc i₁)))
    (hv₂ : v₂ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g (cyclicSucc i₁)) ∩
      Metric.voronoiCell S (g (cyclicSucc (cyclicSucc i₁))))
    (z : Fin (2 * (k + 1)) → ℝ) :
    anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ z = anchorPatchRhs p₀ q₀ pCyc qCyc ↔
      z = stackGenerators g₀ g := by
  have hcons := anchorPatchMatrix_mulVec_stackGenerators hg₀ hg hne₀ hneCyc hp₀ hpCyc hmem₀ hmemCyc
  have hinj := anchorPatchMatrix_mulVec_injective_of_distinct_ridge_vertices
    hg₀ hg hne₀ hneCyc hp₀ hpCyc hmem₀ hmemCyc hv hv₁ hv₂
  exact ⟨fun hz ↦ hinj (hz.trans hcons.symm), fun hz ↦ hz ▸ hcons⟩

/-- Existence and uniqueness of the solution to the $4k \times 2(k + 1)$ anchor-patch linear system
$\mathbf{M} z = \mathbf{b}$ on a planar Voronoi anchor patch with two distinct Voronoi vertices
$v_1 \ne v_2$ bounding ridge `cyclicSucc i₁`. -/
theorem existsUnique_anchorPatch_solution {k : ℕ} [NeZero k]
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {g₀ : EuclideanSpace ℝ (Fin 2)} {g p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hg₀ : g₀ ∈ S) (hg : ∀ j, g j ∈ S)
    (hne₀ : ∀ j, g₀ ≠ g j) (hneCyc : ∀ j, g (cyclicSucc j) ≠ g j)
    (hp₀ : ∀ j, p₀ j ≠ q₀ j) (hpCyc : ∀ j, pCyc j ≠ qCyc j)
    (hmem₀ : ∀ j,
      p₀ j ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g j) ∧
        q₀ j ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g j))
    (hmemCyc : ∀ j,
      pCyc j ∈ Metric.voronoiCell S (g j) ∩ Metric.voronoiCell S (g (cyclicSucc j)) ∧
        qCyc j ∈ Metric.voronoiCell S (g j) ∩ Metric.voronoiCell S (g (cyclicSucc j)))
    {i₁ : Fin k} {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hv : v₁ ≠ v₂)
    (hv₁ : v₁ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g i₁) ∩
      Metric.voronoiCell S (g (cyclicSucc i₁)))
    (hv₂ : v₂ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g (cyclicSucc i₁)) ∩
      Metric.voronoiCell S (g (cyclicSucc (cyclicSucc i₁)))) :
    ∃! z : Fin (2 * (k + 1)) → ℝ,
      anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ z = anchorPatchRhs p₀ q₀ pCyc qCyc := by
  refine ⟨stackGenerators g₀ g,
    anchorPatchMatrix_mulVec_stackGenerators hg₀ hg hne₀ hneCyc hp₀ hpCyc hmem₀ hmemCyc,
    fun z hz ↦ (anchorPatchMatrix_mulVec_eq_rhs_iff_eq_stackGenerators
      hg₀ hg hne₀ hneCyc hp₀ hpCyc hmem₀ hmemCyc hv hv₁ hv₂ z).mp hz⟩

private lemma isUnit_transpose_mul_of_mulVec_injective {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {M : Matrix m n ℝ}
    (hinj : Function.Injective M.mulVec) :
    IsUnit (M.transpose * M) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hsub : (M.transpose * M) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  rw [← Matrix.mulVec_mulVec] at hsub
  have hdot : (x - y) ⬝ᵥ (M.transpose *ᵥ (M *ᵥ (x - y))) = 0 := by
    rw [hsub, dotProduct_zero]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_self_eq_zero] at hdot
  have hzero : M *ᵥ (x - y) = M *ᵥ 0 := by
    rw [hdot, Matrix.mulVec_zero]
  exact sub_eq_zero.mp (hinj hzero)

private lemma inv_transpose_mul_mulVec_transpose_mulVec {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {M : Matrix m n ℝ}
    (hinj : Function.Injective M.mulVec) (z : n → ℝ) :
    (M.transpose * M)⁻¹ *ᵥ (M.transpose *ᵥ (M *ᵥ z)) = z := by
  have hu : IsUnit (M.transpose * M) := isUnit_transpose_mul_of_mulVec_injective hinj
  have hdet : IsUnit (M.transpose * M).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Nonsingularity of the $2(k + 1) \times 2(k + 1)$ Gram matrix
$\mathbf{M}^\top \mathbf{M}$ on a planar Voronoi anchor patch with two distinct Voronoi vertices
$v_1 \ne v_2$ bounding ridge `cyclicSucc i₁`. -/
theorem isUnit_transpose_mul_anchorPatchMatrix {k : ℕ} [NeZero k]
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {g₀ : EuclideanSpace ℝ (Fin 2)} {g p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hg₀ : g₀ ∈ S) (hg : ∀ j, g j ∈ S)
    (hne₀ : ∀ j, g₀ ≠ g j) (hneCyc : ∀ j, g (cyclicSucc j) ≠ g j)
    (hp₀ : ∀ j, p₀ j ≠ q₀ j) (hpCyc : ∀ j, pCyc j ≠ qCyc j)
    (hmem₀ : ∀ j,
      p₀ j ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g j) ∧
        q₀ j ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g j))
    (hmemCyc : ∀ j,
      pCyc j ∈ Metric.voronoiCell S (g j) ∩ Metric.voronoiCell S (g (cyclicSucc j)) ∧
        qCyc j ∈ Metric.voronoiCell S (g j) ∩ Metric.voronoiCell S (g (cyclicSucc j)))
    {i₁ : Fin k} {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hv : v₁ ≠ v₂)
    (hv₁ : v₁ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g i₁) ∩
      Metric.voronoiCell S (g (cyclicSucc i₁)))
    (hv₂ : v₂ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g (cyclicSucc i₁)) ∩
      Metric.voronoiCell S (g (cyclicSucc (cyclicSucc i₁)))) :
    IsUnit ((anchorPatchMatrix p₀ q₀ pCyc qCyc).transpose * anchorPatchMatrix p₀ q₀ pCyc qCyc) :=
  isUnit_transpose_mul_of_mulVec_injective
    (anchorPatchMatrix_mulVec_injective_of_distinct_ridge_vertices
      hg₀ hg hne₀ hneCyc hp₀ hpCyc hmem₀ hmemCyc hv hv₁ hv₂)

/-- Closed-form normal-equations recovery of the stacked anchor and neighbor generators:
$(\mathbf{M}^\top \mathbf{M})^{-1} \mathbf{M}^\top \mathbf{b} =
\mathrm{stackGenerators}\,g_0\,g$. -/
theorem normalEquations_recover_stackGenerators {k : ℕ} [NeZero k]
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {g₀ : EuclideanSpace ℝ (Fin 2)} {g p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hg₀ : g₀ ∈ S) (hg : ∀ j, g j ∈ S)
    (hne₀ : ∀ j, g₀ ≠ g j) (hneCyc : ∀ j, g (cyclicSucc j) ≠ g j)
    (hp₀ : ∀ j, p₀ j ≠ q₀ j) (hpCyc : ∀ j, pCyc j ≠ qCyc j)
    (hmem₀ : ∀ j,
      p₀ j ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g j) ∧
        q₀ j ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g j))
    (hmemCyc : ∀ j,
      pCyc j ∈ Metric.voronoiCell S (g j) ∩ Metric.voronoiCell S (g (cyclicSucc j)) ∧
        qCyc j ∈ Metric.voronoiCell S (g j) ∩ Metric.voronoiCell S (g (cyclicSucc j)))
    {i₁ : Fin k} {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hv : v₁ ≠ v₂)
    (hv₁ : v₁ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g i₁) ∩
      Metric.voronoiCell S (g (cyclicSucc i₁)))
    (hv₂ : v₂ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g (cyclicSucc i₁)) ∩
      Metric.voronoiCell S (g (cyclicSucc (cyclicSucc i₁)))) :
    ((anchorPatchMatrix p₀ q₀ pCyc qCyc).transpose * anchorPatchMatrix p₀ q₀ pCyc qCyc)⁻¹ *ᵥ
      ((anchorPatchMatrix p₀ q₀ pCyc qCyc).transpose *ᵥ anchorPatchRhs p₀ q₀ pCyc qCyc) =
      stackGenerators g₀ g := by
  rw [← anchorPatchMatrix_mulVec_stackGenerators hg₀ hg hne₀ hneCyc hp₀ hpCyc hmem₀ hmemCyc]
  exact inv_transpose_mul_mulVec_transpose_mulVec
    (anchorPatchMatrix_mulVec_injective_of_distinct_ridge_vertices
      hg₀ hg hne₀ hneCyc hp₀ hpCyc hmem₀ hmemCyc hv hv₁ hv₂)
    (stackGenerators g₀ g)

/-! ### Degenerate Parallel-Ridge $1$-Dimensional Translation Nullspace -/

/-- When every anchor reflector and cyclic reflector coincides with `ridgeReflector u` for a common
unit vector $u \in \mathbb{R}^2$, the nullspace of `anchorPatchMatrix` consists precisely of
uniform translations $t \cdot \mathrm{stackGenerators}\,u\,(\lambda \_, u)$ along $u$. -/
theorem ker_anchorPatchMatrix_parallel_iff {k : ℕ} [NeZero k]
    {p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (h₀ : ∀ j : Fin k, ridgeReflector (ridgeUnitDir (p₀ j) (q₀ j)) = ridgeReflector u)
    (hCyc : ∀ j : Fin k, ridgeReflector (ridgeUnitDir (pCyc j) (qCyc j)) = ridgeReflector u)
    {Δz : Fin (2 * (k + 1)) → ℝ} :
    anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ Δz = 0 ↔
      ∃ t : ℝ, Δz = t • stackGenerators u (fun _ ↦ u) := by
  constructor
  · intro hker
    let j₀ : Fin k := ⟨0, NeZero.pos k⟩
    have hsub := ker_cyclic_substituted_eq hker j₀
    rw [h₀ j₀, hCyc j₀, h₀ (cyclicSucc j₀), ridgeReflector_mul_self hu, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hsub
    have hker_one : (1 - ridgeReflector u) *ᵥ (unstackAnchor Δz).ofLp = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hsub, sub_self]
    have hmem : unstackAnchor Δz ∈ ℝ ∙ u :=
      (one_sub_ridgeReflector_mulVec_ofLp_eq_zero_iff hu).mp hker_one
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    refine ⟨t, ?_⟩
    have hneigh : unstackNeighbors Δz = t • fun _ : Fin k ↦ u := by
      ext j c
      have hj := ker_anchor_neighbor_eq hker j
      rw [h₀ j, ← ht, WithLp.ofLp_smul, Matrix.mulVec_smul, ridgeReflector_mulVec_ofLp_self hu,
        ← WithLp.ofLp_smul] at hj
      exact congr_fun hj c
    rw [← stackGenerators_unstack Δz, ← ht, hneigh,
      stackGenerators_smul t u (fun _ : Fin k ↦ u)]
  · rintro ⟨t, rfl⟩
    rw [← stackGenerators_smul t u (fun _ : Fin k ↦ u), anchorPatchMatrix_mulVec_eq_zero_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · simp only [unstackNeighbors_stackGenerators, unstackAnchor_stackGenerators, Pi.smul_apply,
        h₀ j, WithLp.ofLp_smul, Matrix.mulVec_smul, ridgeReflector_mulVec_ofLp_self hu, sub_self]
    · simp only [unstackNeighbors_stackGenerators, Pi.smul_apply, hCyc j, WithLp.ofLp_smul,
        Matrix.mulVec_smul, ridgeReflector_mulVec_ofLp_self hu, sub_self]

/-- In the degenerate configuration where all anchor and cyclic reflectors equal
`ridgeReflector u` ($\lVert u \rVert = 1$), the kernel of `anchorPatchMatrix` has dimension $1$. -/
theorem finrank_ker_anchorPatchMatrix_parallel {k : ℕ} [NeZero k]
    {p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (h₀ : ∀ j : Fin k, ridgeReflector (ridgeUnitDir (p₀ j) (q₀ j)) = ridgeReflector u)
    (hCyc : ∀ j : Fin k, ridgeReflector (ridgeUnitDir (pCyc j) (qCyc j)) = ridgeReflector u) :
    Module.finrank ℝ
      (LinearMap.ker (Matrix.mulVecLin (anchorPatchMatrix p₀ q₀ pCyc qCyc))) = 1 := by
  have hker_eq :
      LinearMap.ker (Matrix.mulVecLin (anchorPatchMatrix p₀ q₀ pCyc qCyc)) =
        ℝ ∙ stackGenerators u (fun _ : Fin k ↦ u) := by
    ext Δz
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      ker_anchorPatchMatrix_parallel_iff hu h₀ hCyc, Submodule.mem_span_singleton, eq_comm]
  have hne : stackGenerators u (fun _ : Fin k ↦ u) ≠ 0 := by
    intro h0
    have hu0 : u = 0 := by
      simpa using congrArg unstackAnchor h0
    rw [hu0, norm_zero] at hu
    exact zero_ne_one hu
  rw [hker_eq]
  exact finrank_span_singleton hne

/-! ### Concrete Five-Site Interior Square Voronoi Cell Benchmark and Radial-Kernel Witness -/

/-- Concrete planar five-site Voronoi benchmark ($k = 4 \ge 3$) with anchor site $g_0 = (0, 0)$ and
four neighbors $g = [(2, 0), (0, 2), (-2, 0), (0, -2)]$, whose anchor Voronoi cell is the compact
square $[-1, 1]^2$ with vertices $v_0 = (1, -1)$, $v_1 = (1, 1)$, $v_2 = (-1, 1)$, and
$v_3 = (-1, -1)$:
1. All Voronoi ridge hypotheses of the tall $16 \times 10$ anchor-patch system hold;
2. Although the east and north anchor ridges are perpendicular, the single cyclic pair $(0, 1)$
   annihilates the nonzero radial vector $g_0 - v_1 = (-1, -1)$;
3. Across the two distinct vertices $v_1 \ne v_2$ of the north ridge, the full $16 \times 10$
   system is injective, consistent, uniquely solved by `stackGenerators g₀ g`, and recovered by the
   normal equations $(\mathbf{M}^\top\mathbf{M})^{-1}\mathbf{M}^\top\mathbf{b}$. -/
theorem planar_five_site_anchorPatch_witness :
    let g₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let g : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 2],
        WithLp.toLp 2 ![-2, 0], WithLp.toLp 2 ![0, -2]]
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    let v₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
    let p₀ : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![v₀, v₁, v₂, v₃]
    let q₀ : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![v₁, v₂, v₃, v₀]
    let pCyc : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![v₁, v₂, v₃, v₀]
    let qCyc : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 2], WithLp.toLp 2 ![-2, 2],
        WithLp.toLp 2 ![-2, -2], WithLp.toLp 2 ![2, -2]]
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {g₀, g 0, g 1, g 2, g 3}
    v₁ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g 0) ∩ Metric.voronoiCell S (g 1) ∧
      2 * (4 + 1) < 4 * 4 ∧
      ⟪ridgeUnitDir (p₀ 0) (q₀ 0), ridgeUnitDir (p₀ 1) (q₀ 1)⟫ = 0 ∧
      g₀ - v₁ ≠ 0 ∧
      (ridgeReflector (ridgeUnitDir (p₀ 0) (q₀ 0)) -
        ridgeReflector (ridgeUnitDir (pCyc 0) (qCyc 0)) *
          ridgeReflector (ridgeUnitDir (p₀ (cyclicSucc 0)) (q₀ (cyclicSucc 0)))) *ᵥ
        (g₀ - v₁).ofLp = 0 ∧
      Function.Injective (anchorPatchMatrix p₀ q₀ pCyc qCyc).mulVec ∧
      (∃! z : Fin (2 * (4 + 1)) → ℝ,
        anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ z = anchorPatchRhs p₀ q₀ pCyc qCyc) ∧
      ((anchorPatchMatrix p₀ q₀ pCyc qCyc).transpose * anchorPatchMatrix p₀ q₀ pCyc qCyc)⁻¹ *ᵥ
        ((anchorPatchMatrix p₀ q₀ pCyc qCyc).transpose *ᵥ anchorPatchRhs p₀ q₀ pCyc qCyc) =
        stackGenerators g₀ g := by
  dsimp only
  set g₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  set g : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 2],
      WithLp.toLp 2 ![-2, 0], WithLp.toLp 2 ![0, -2]]
  set v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  set v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  set v₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  set p₀ : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![v₀, v₁, v₂, v₃]
  set q₀ : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![v₁, v₂, v₃, v₀]
  set pCyc : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![v₁, v₂, v₃, v₀]
  set qCyc : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![2, 2], WithLp.toLp 2 ![-2, 2],
      WithLp.toLp 2 ![-2, -2], WithLp.toLp 2 ![2, -2]]
  set S : Set (EuclideanSpace ℝ (Fin 2)) := {g₀, g 0, g 1, g 2, g 3}
  have hg₀ : g₀ ∈ S := by simp [S]
  have hg : ∀ j : Fin 4, g j ∈ S := by
    intro j
    fin_cases j <;> simp [S]
  have hne2 : ∀ x y : EuclideanSpace ℝ (Fin 2),
      (x.ofLp 0 ≠ y.ofLp 0 ∨ x.ofLp 1 ≠ y.ofLp 1) → x ≠ y := by
    rintro x y (h0 | h1) hxy
    · exact h0 (congr_fun (congrArg WithLp.ofLp hxy) 0)
    · exact h1 (congr_fun (congrArg WithLp.ofLp hxy) 1)
  have hne₀ : ∀ j : Fin 4, g₀ ≠ g j := by
    intro j
    fin_cases j <;> apply hne2 <;> norm_num [g₀, g]
  have hneCyc : ∀ j : Fin 4, g (cyclicSucc j) ≠ g j := by
    intro j
    fin_cases j <;> apply hne2 <;> norm_num [g, cyclicSucc_def]
  have hp₀ : ∀ j : Fin 4, p₀ j ≠ q₀ j := by
    intro j
    fin_cases j <;> apply hne2 <;> norm_num [p₀, q₀, v₀, v₁, v₂, v₃]
  have hpCyc : ∀ j : Fin 4, pCyc j ≠ qCyc j := by
    intro j
    fin_cases j <;> apply hne2 <;> norm_num [pCyc, qCyc, v₀, v₁, v₂, v₃]
  have hmem_cell : ∀ x c : EuclideanSpace ℝ (Fin 2),
      (∀ z ∈ ({g₀, g 0, g 1, g 2, g 3} : Set (EuclideanSpace ℝ (Fin 2))),
        (x.ofLp 0 - c.ofLp 0) ^ 2 + (x.ofLp 1 - c.ofLp 1) ^ 2 ≤
          (x.ofLp 0 - z.ofLp 0) ^ 2 + (x.ofLp 1 - z.ofLp 1) ^ 2) →
      x ∈ Metric.voronoiCell S c := by
    intro x c hsq
    rw [Metric.mem_voronoiCell_iff]
    intro z hz
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    apply Real.sqrt_le_sqrt
    simpa [Fin.sum_univ_two, Real.dist_eq, sq_abs] using hsq z hz
  have hv₀_mem : v₀ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g 3) ∩
      Metric.voronoiCell S (g 0) := by
    refine ⟨⟨hmem_cell v₀ g₀ ?_, hmem_cell v₀ (g 3) ?_⟩, hmem_cell v₀ (g 0) ?_⟩ <;>
      · rintro z (rfl | rfl | rfl | rfl | rfl) <;> norm_num [v₀, g₀, g]
  have hv₁_mem : v₁ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g 0) ∩
      Metric.voronoiCell S (g 1) := by
    refine ⟨⟨hmem_cell v₁ g₀ ?_, hmem_cell v₁ (g 0) ?_⟩, hmem_cell v₁ (g 1) ?_⟩ <;>
      · rintro z (rfl | rfl | rfl | rfl | rfl) <;> norm_num [v₁, g₀, g]
  have hv₂_mem : v₂ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g 1) ∩
      Metric.voronoiCell S (g 2) := by
    refine ⟨⟨hmem_cell v₂ g₀ ?_, hmem_cell v₂ (g 1) ?_⟩, hmem_cell v₂ (g 2) ?_⟩ <;>
      · rintro z (rfl | rfl | rfl | rfl | rfl) <;> norm_num [v₂, g₀, g]
  have hv₃_mem : v₃ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g 2) ∩
      Metric.voronoiCell S (g 3) := by
    refine ⟨⟨hmem_cell v₃ g₀ ?_, hmem_cell v₃ (g 2) ?_⟩, hmem_cell v₃ (g 3) ?_⟩ <;>
      · rintro z (rfl | rfl | rfl | rfl | rfl) <;> norm_num [v₃, g₀, g]
  have hmem₀ : ∀ j : Fin 4,
      p₀ j ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g j) ∧
        q₀ j ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g j) := by
    intro j
    fin_cases j
    · exact ⟨⟨hv₀_mem.1.1, hv₀_mem.2⟩, ⟨hv₁_mem.1.1, hv₁_mem.1.2⟩⟩
    · exact ⟨⟨hv₁_mem.1.1, hv₁_mem.2⟩, ⟨hv₂_mem.1.1, hv₂_mem.1.2⟩⟩
    · exact ⟨⟨hv₂_mem.1.1, hv₂_mem.2⟩, ⟨hv₃_mem.1.1, hv₃_mem.1.2⟩⟩
    · exact ⟨⟨hv₃_mem.1.1, hv₃_mem.2⟩, ⟨hv₀_mem.1.1, hv₀_mem.1.2⟩⟩
  have hcyc0 : cyclicSucc (0 : Fin 4) = 1 := Fin.ext (by simp [val_cyclicSucc])
  have hcyc1 : cyclicSucc (1 : Fin 4) = 2 := Fin.ext (by simp [val_cyclicSucc])
  have hcyc2 : cyclicSucc (2 : Fin 4) = 3 := Fin.ext (by simp [val_cyclicSucc])
  have hcyc3 : cyclicSucc (3 : Fin 4) = 0 := Fin.ext (by simp [val_cyclicSucc])
  have hmemCyc : ∀ j : Fin 4,
      pCyc j ∈ Metric.voronoiCell S (g j) ∩ Metric.voronoiCell S (g (cyclicSucc j)) ∧
        qCyc j ∈ Metric.voronoiCell S (g j) ∩ Metric.voronoiCell S (g (cyclicSucc j)) := by
    intro j
    fin_cases j
    · change pCyc 0 ∈ Metric.voronoiCell S (g 0) ∩ Metric.voronoiCell S (g (cyclicSucc 0)) ∧
        qCyc 0 ∈ Metric.voronoiCell S (g 0) ∩ Metric.voronoiCell S (g (cyclicSucc 0))
      rw [hcyc0]
      refine ⟨⟨hv₁_mem.1.2, hv₁_mem.2⟩, hmem_cell (qCyc 0) (g 0) ?_,
        hmem_cell (qCyc 0) (g 1) ?_⟩ <;>
        · rintro z (rfl | rfl | rfl | rfl | rfl) <;> norm_num [qCyc, g₀, g]
    · change pCyc 1 ∈ Metric.voronoiCell S (g 1) ∩ Metric.voronoiCell S (g (cyclicSucc 1)) ∧
        qCyc 1 ∈ Metric.voronoiCell S (g 1) ∩ Metric.voronoiCell S (g (cyclicSucc 1))
      rw [hcyc1]
      refine ⟨⟨hv₂_mem.1.2, hv₂_mem.2⟩, hmem_cell (qCyc 1) (g 1) ?_,
        hmem_cell (qCyc 1) (g 2) ?_⟩ <;>
        · rintro z (rfl | rfl | rfl | rfl | rfl) <;> norm_num [qCyc, g₀, g]
    · change pCyc 2 ∈ Metric.voronoiCell S (g 2) ∩ Metric.voronoiCell S (g (cyclicSucc 2)) ∧
        qCyc 2 ∈ Metric.voronoiCell S (g 2) ∩ Metric.voronoiCell S (g (cyclicSucc 2))
      rw [hcyc2]
      refine ⟨⟨hv₃_mem.1.2, hv₃_mem.2⟩, hmem_cell (qCyc 2) (g 2) ?_,
        hmem_cell (qCyc 2) (g 3) ?_⟩ <;>
        · rintro z (rfl | rfl | rfl | rfl | rfl) <;> norm_num [qCyc, g₀, g]
    · change pCyc 3 ∈ Metric.voronoiCell S (g 3) ∩ Metric.voronoiCell S (g (cyclicSucc 3)) ∧
        qCyc 3 ∈ Metric.voronoiCell S (g 3) ∩ Metric.voronoiCell S (g (cyclicSucc 3))
      rw [hcyc3]
      refine ⟨⟨hv₀_mem.1.2, hv₀_mem.2⟩, hmem_cell (qCyc 3) (g 3) ?_,
        hmem_cell (qCyc 3) (g 0) ?_⟩ <;>
        · rintro z (rfl | rfl | rfl | rfl | rfl) <;> norm_num [qCyc, g₀, g]
  have hv₁₂ : v₁ ≠ v₂ := by
    apply hne2
    norm_num [v₁, v₂]
  have horth_ridges : ⟪ridgeUnitDir (p₀ 0) (q₀ 0), ridgeUnitDir (p₀ 1) (q₀ 1)⟫ = 0 := by
    rw [ridgeUnitDir_def, ridgeUnitDir_def, real_inner_smul_left, real_inner_smul_right,
      PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [p₀, q₀, v₀, v₁, v₂]
  have hv₁_perp0 : v₁ ∈ AffineSubspace.perpBisector g₀ (g 0) :=
    voronoiCell_inter_subset_perpBisector hg₀ (hg 0) ⟨hv₁_mem.1.1, hv₁_mem.1.2⟩
  have hv₁_perp1 : v₁ ∈ AffineSubspace.perpBisector g₀ (g 1) :=
    voronoiCell_inter_subset_perpBisector hg₀ (hg 1) ⟨hv₁_mem.1.1, hv₁_mem.2⟩
  have hv₁_mem' : v₁ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g 0) ∩
      Metric.voronoiCell S (g (cyclicSucc 0)) := by
    simpa [hcyc0] using hv₁_mem
  have hv₂_mem' : v₂ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g (cyclicSucc 0)) ∩
      Metric.voronoiCell S (g (cyclicSucc (cyclicSucc 0))) := by
    simpa [hcyc0, hcyc1] using hv₂_mem
  have hsingle_ker :
      (ridgeReflector (ridgeUnitDir (p₀ 0) (q₀ 0)) -
        ridgeReflector (ridgeUnitDir (pCyc 0) (qCyc 0)) *
          ridgeReflector (ridgeUnitDir (p₀ (cyclicSucc 0)) (q₀ (cyclicSucc 0)))) *ᵥ
        (g₀ - v₁).ofLp = 0 := by
    rw [hcyc0]
    exact (ker_single_cyclic_pair_iff_mem_span
      (hne₀ 0) (hne₀ 1) (by simpa [hcyc0] using hneCyc 0)
      (hp₀ 0) (hp₀ 1) (hpCyc 0)
      (voronoiCell_inter_subset_perpBisector hg₀ (hg 0) (hmem₀ 0).1)
      (voronoiCell_inter_subset_perpBisector hg₀ (hg 0) (hmem₀ 0).2)
      (voronoiCell_inter_subset_perpBisector hg₀ (hg 1) (hmem₀ 1).1)
      (voronoiCell_inter_subset_perpBisector hg₀ (hg 1) (hmem₀ 1).2)
      (voronoiCell_inter_subset_perpBisector (hg 0) (hg 1) (by simpa [hcyc0] using (hmemCyc 0).1))
      (voronoiCell_inter_subset_perpBisector (hg 0) (hg 1) (by simpa [hcyc0] using (hmemCyc 0).2))
      hv₁_perp0 hv₁_perp1).mpr (Submodule.mem_span_singleton_self (g₀ - v₁))
  exact ⟨hv₁_mem, anchorPatch_tall_of_three_le (by omega),
    horth_ridges,
    sub_ne_zero_of_mem_perpBisector (hne₀ 0) hv₁_perp0,
    hsingle_ker,
    anchorPatchMatrix_mulVec_injective_of_distinct_ridge_vertices
      hg₀ hg hne₀ hneCyc hp₀ hpCyc hmem₀ hmemCyc (i₁ := 0) hv₁₂ hv₁_mem' hv₂_mem',
    existsUnique_anchorPatch_solution
      hg₀ hg hne₀ hneCyc hp₀ hpCyc hmem₀ hmemCyc (i₁ := 0) hv₁₂ hv₁_mem' hv₂_mem',
    normalEquations_recover_stackGenerators
      hg₀ hg hne₀ hneCyc hp₀ hpCyc hmem₀ hmemCyc (i₁ := 0) hv₁₂ hv₁_mem' hv₂_mem'⟩

end Papers.arxiv_2506_19076

end
