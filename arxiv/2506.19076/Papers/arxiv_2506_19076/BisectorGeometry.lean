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

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Projection

/-!
# Voronoi Ridge Perpendicular Bisectors and Planar Ridge Lines

This module formalizes the Euclidean affine perpendicular-bisector foundations from
Carlos M Hernandez-Suarez, *Fast and Accurate Reconstruction of Voronoi Generators in Large
Tessellations* (`arXiv:2506.19076`, `VoronoiFast.tex`):

- **Perpendicular-bisector property of Voronoi ridges**: the common boundary of two closed Voronoi
  cells `Metric.voronoiCell S p₁ ∩ Metric.voronoiCell S p₂` is contained in the perpendicular
  bisector `AffineSubspace.perpBisector p₁ p₂`, which coincides with the intersection of the two
  opposing inner-product half-spaces `Metric.bisectorHalfSpace`, is disjoint from the open Voronoi
  cell `Metric.openVoronoiCell S p₁`, and reflects `p₁` and `p₂` into one another.
- **Planar Voronoi ridge lines**: in `EuclideanSpace ℝ (Fin 2)`, any two distinct points `p ≠ q` on
  `AffineSubspace.perpBisector g₁ g₂` (and in particular any two distinct shared Voronoi ridge
  vertices of distinct sites `g₁ ≠ g₂`) span the entire perpendicular bisector line
  `line[ℝ, p, q] = AffineSubspace.perpBisector g₁ g₂`, so reflecting either site across
  `line[ℝ, p, q]` yields the other.

## Main declarations

- `Papers.arxiv_2506_19076.voronoiCell_inter_subset_perpBisector`,
  `Papers.arxiv_2506_19076.disjoint_openVoronoiCell_perpBisector`,
  `Papers.arxiv_2506_19076.reflection_perpBisector_voronoi_site`,
  `Papers.arxiv_2506_19076.reflection_perpBisector_voronoi_site_symm`,
  `Papers.arxiv_2506_19076.bisectorHalfSpace_inter_eq_perpBisector`:
  perpendicular-bisector containment, interior disjointness, site reflection, and half-space
  intersection characterization.
- `Papers.arxiv_2506_19076.affineSpan_pair_eq_perpBisector_of_mem_perpBisector`,
  `Papers.arxiv_2506_19076.affineSpan_pair_eq_perpBisector_of_mem_voronoiCell`,
  `Papers.arxiv_2506_19076.reflection_ridgeLine_eq_right`,
  `Papers.arxiv_2506_19076.reflection_ridgeLine_eq_left`:
  planar ridge-line identification and mirror reflection of adjacent Voronoi generators across
  `line[ℝ, p, q]`.

## Source correspondence

Corresponds to `VoronoiFast.tex` (`arXiv:2506.19076`):
- Section 1, Lemma 2.1 (line 72, perpendicular-bisector property):
  `Papers.arxiv_2506_19076.voronoiCell_inter_subset_perpBisector`,
  `Papers.arxiv_2506_19076.bisectorHalfSpace_inter_eq_perpBisector`,
  `Papers.arxiv_2506_19076.disjoint_openVoronoiCell_perpBisector`,
  `Papers.arxiv_2506_19076.reflection_perpBisector_voronoi_site`,
  `Papers.arxiv_2506_19076.reflection_perpBisector_voronoi_site_symm`.
- Section 2 (`\label{sec:methods}`, line 277, mirror reflections across ridge lines $T_{ij}$):
  `Papers.arxiv_2506_19076.affineSpan_pair_eq_perpBisector_of_mem_perpBisector`,
  `Papers.arxiv_2506_19076.affineSpan_pair_eq_perpBisector_of_mem_voronoiCell`,
  `Papers.arxiv_2506_19076.reflection_ridgeLine_eq_right`,
  `Papers.arxiv_2506_19076.reflection_ridgeLine_eq_left`.

## Formalization Notes

None.
-/

public section

open EuclideanGeometry
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2506_19076

/-! ### Perpendicular-Bisector Property of Shared Voronoi Boundaries -/

section EuclideanAffine

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Every point common to the closed Voronoi cells of two sites $p_1, p_2 \in S$ in a Euclidean
affine space lies on the perpendicular bisector of $p_1$ and $p_2$. -/
theorem voronoiCell_inter_subset_perpBisector {S : Set P} {p₁ p₂ : P}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) :
    Metric.voronoiCell S p₁ ∩ Metric.voronoiCell S p₂ ⊆
      (AffineSubspace.perpBisector p₁ p₂ : Set P) := by
  rintro x ⟨hx₁, hx₂⟩
  rw [Metric.mem_voronoiCell_iff] at hx₁ hx₂
  exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (le_antisymm (hx₁ p₂ hp₂) (hx₂ p₁ hp₁))

/-- For a site $p_2 \in S$ distinct from $p_1$, the open Voronoi cell of $p_1$ is disjoint from
the perpendicular bisector of $p_1$ and $p_2$. -/
theorem disjoint_openVoronoiCell_perpBisector {S : Set P} {p₁ p₂ : P}
    (hp₂ : p₂ ∈ S) (hne : p₁ ≠ p₂) :
    Disjoint (Metric.openVoronoiCell S p₁) (AffineSubspace.perpBisector p₁ p₂ : Set P) := by
  refine Set.disjoint_left.mpr fun x hx_open hx_perp ↦ ?_
  have hlt : dist x p₁ < dist x p₂ := Metric.mem_openVoronoiCell_iff.mp hx_open p₂ hp₂ hne.symm
  exact hlt.ne (AffineSubspace.mem_perpBisector_iff_dist_eq.mp hx_perp)

/-- Reflecting the first site $p_1$ across the perpendicular bisector of $p_1$ and $p_2$ yields
$p_2$. -/
theorem reflection_perpBisector_voronoi_site (p₁ p₂ : P) :
    reflection (AffineSubspace.perpBisector p₁ p₂) p₁ = p₂ :=
  reflection_perpBisector_left p₁ p₂

/-- Reflecting the second site $p_2$ across the perpendicular bisector of $p_1$ and $p_2$ yields
$p_1$. -/
theorem reflection_perpBisector_voronoi_site_symm (p₁ p₂ : P) :
    reflection (AffineSubspace.perpBisector p₁ p₂) p₂ = p₁ :=
  reflection_perpBisector_right p₂ p₁

end EuclideanAffine

section InnerProductBisector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space, the intersection of the opposing closed bisector half-spaces
between $p_1$ and $p_2$ is the perpendicular bisector hyperplane of $p_1$ and $p_2$. -/
theorem bisectorHalfSpace_inter_eq_perpBisector (p₁ p₂ : E) :
    Metric.bisectorHalfSpace p₁ p₂ ∩ Metric.bisectorHalfSpace p₂ p₁ =
      (AffineSubspace.perpBisector p₁ p₂ : Set E) := by
  ext x
  simp only [Set.mem_inter_iff, ← Metric.dist_le_dist_iff_mem_bisectorHalfSpace, SetLike.mem_coe,
    AffineSubspace.mem_perpBisector_iff_dist_eq]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂, fun h ↦ ⟨h.le, h.ge⟩⟩

end InnerProductBisector

/-! ### Planar Ridge Line Identification and Mirror Reflection of Adjacent Sites -/

/-- In the Euclidean plane `EuclideanSpace ℝ (Fin 2)`, the affine line through any two distinct
points $p \ne q$ lying on the perpendicular bisector of two distinct sites $g_1 \ne g_2$ coincides
with the entire perpendicular bisector `AffineSubspace.perpBisector g₁ g₂`. -/
theorem affineSpan_pair_eq_perpBisector_of_mem_perpBisector
    {g₁ g₂ p q : EuclideanSpace ℝ (Fin 2)} (hg : g₁ ≠ g₂) (hpq : p ≠ q)
    (hp : p ∈ AffineSubspace.perpBisector g₁ g₂)
    (hq : q ∈ AffineSubspace.perpBisector g₁ g₂) :
    line[ℝ, p, q] = AffineSubspace.perpBisector g₁ g₂ := by
  have hle : line[ℝ, p, q] ≤ AffineSubspace.perpBisector g₁ g₂ :=
    affineSpan_pair_le_of_mem_of_mem hp hq
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
    ⟨p, left_mem_affineSpan_pair ℝ p q⟩ hle
  refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
  have hdir_line : Module.finrank ℝ line[ℝ, p, q].direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hdir_perp : Module.finrank ℝ (AffineSubspace.perpBisector g₁ g₂).direction = 1 := by
    rw [AffineSubspace.direction_perpBisector]
    have hsum := (ℝ ∙ (g₂ -ᵥ g₁)).finrank_add_finrank_orthogonal
    have hspan : Module.finrank ℝ (ℝ ∙ (g₂ -ᵥ g₁)) = 1 :=
      finrank_span_singleton (vsub_ne_zero.mpr hg.symm)
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
      simp [finrank_euclideanSpace]
    omega
  rw [hdir_line, hdir_perp]

/-- In `EuclideanSpace ℝ (Fin 2)`, if $p \ne q$ both belong to the shared boundary of the closed
Voronoi cells of two distinct sites $g_1, g_2 \in S$, then the line `line[ℝ, p, q]` equals
`AffineSubspace.perpBisector g₁ g₂`. -/
theorem affineSpan_pair_eq_perpBisector_of_mem_voronoiCell
    {S : Set (EuclideanSpace ℝ (Fin 2))} {g₁ g₂ p q : EuclideanSpace ℝ (Fin 2)}
    (hg₁ : g₁ ∈ S) (hg₂ : g₂ ∈ S) (hg : g₁ ≠ g₂) (hpq : p ≠ q)
    (hp : p ∈ Metric.voronoiCell S g₁ ∩ Metric.voronoiCell S g₂)
    (hq : q ∈ Metric.voronoiCell S g₁ ∩ Metric.voronoiCell S g₂) :
    line[ℝ, p, q] = AffineSubspace.perpBisector g₁ g₂ :=
  affineSpan_pair_eq_perpBisector_of_mem_perpBisector hg hpq
    (voronoiCell_inter_subset_perpBisector hg₁ hg₂ hp)
    (voronoiCell_inter_subset_perpBisector hg₁ hg₂ hq)

/-- Reflecting $g_1$ across the planar ridge line `line[ℝ, p, q]` spanned by two distinct shared
Voronoi boundary points $p \ne q$ of distinct sites $g_1, g_2 \in S$ yields $g_2$. -/
theorem reflection_ridgeLine_eq_right
    {S : Set (EuclideanSpace ℝ (Fin 2))} {g₁ g₂ p q : EuclideanSpace ℝ (Fin 2)}
    (hg₁ : g₁ ∈ S) (hg₂ : g₂ ∈ S) (hg : g₁ ≠ g₂) (hpq : p ≠ q)
    (hp : p ∈ Metric.voronoiCell S g₁ ∩ Metric.voronoiCell S g₂)
    (hq : q ∈ Metric.voronoiCell S g₁ ∩ Metric.voronoiCell S g₂) :
    reflection line[ℝ, p, q] g₁ = g₂ := by
  rw [eq_reflection_of_eq_subspace
    (affineSpan_pair_eq_perpBisector_of_mem_voronoiCell hg₁ hg₂ hg hpq hp hq)]
  exact reflection_perpBisector_left g₁ g₂

/-- Reflecting $g_2$ across the planar ridge line `line[ℝ, p, q]` spanned by two distinct shared
Voronoi boundary points $p \ne q$ of distinct sites $g_1, g_2 \in S$ yields $g_1$. -/
theorem reflection_ridgeLine_eq_left
    {S : Set (EuclideanSpace ℝ (Fin 2))} {g₁ g₂ p q : EuclideanSpace ℝ (Fin 2)}
    (hg₁ : g₁ ∈ S) (hg₂ : g₂ ∈ S) (hg : g₁ ≠ g₂) (hpq : p ≠ q)
    (hp : p ∈ Metric.voronoiCell S g₁ ∩ Metric.voronoiCell S g₂)
    (hq : q ∈ Metric.voronoiCell S g₁ ∩ Metric.voronoiCell S g₂) :
    reflection line[ℝ, p, q] g₂ = g₁ := by
  rw [eq_reflection_of_eq_subspace
    (affineSpan_pair_eq_perpBisector_of_mem_voronoiCell hg₁ hg₂ hg hpq hp hq)]
  exact reflection_perpBisector_right g₂ g₁

end Papers.arxiv_2506_19076

end
