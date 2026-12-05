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

public import Papers.arxiv_2506_19076.CanonicalPatch

/-!
# Unbounded Non-Parallel Radial-Scaling Three-Site Voronoi Family

This module formalizes the three-site unbounded non-parallel radial-scaling family illustrating the
boundedness and finite-ridge criteria of Table 2 and the single-vertex radial
homothety invariance of Appendix A in Carlos M Hernandez-Suarez, *Fast and Accurate
Reconstruction of Voronoi Generators in Large Tessellations* (`arXiv:2506.19076`,
`VoronoiFast.tex`).

For every scaling parameter `t > 0`, the three distinct sites `(1 - t, 1 - t)`, `(1 + t, 1 - t)`,
and `(1 - t, 1 + t)` generate exact unbounded closed Voronoi cells `{p | p₀ ≤ 1 ∧ p₁ ≤ 1}`,
`{p | 1 ≤ p₀ ∧ p₁ ≤ p₀}`, and `{p | 1 ≤ p₁ ∧ p₀ ≤ p₁}` meeting at `(1, 1)` along three
non-parallel infinite rays that are completely independent of `t > 0`.

## Main declarations

- `Papers.arxiv_2506_19076.radialSite0`,
  `Papers.arxiv_2506_19076.radialSite1`,
  `Papers.arxiv_2506_19076.radialSite2`,
  `Papers.arxiv_2506_19076.radialTriangleSet`,
  `Papers.arxiv_2506_19076.voronoiCell_radialSite0`,
  `Papers.arxiv_2506_19076.voronoiCell_radialSite1`,
  `Papers.arxiv_2506_19076.voronoiCell_radialSite2`,
  `Papers.arxiv_2506_19076.radialSite0_ne_of_ne`:
  parameter-independent unbounded three-cell Voronoi partition for all `t > 0`.

## Source correspondence

Corresponds to `VoronoiFast.tex` (`arXiv:2506.19076`):
- Section 4, Table 2 (`\label{tab:tab2}`, lines 436–440, contrast between bounded finite-ridge
  configurations and unbounded infinite-ridge geometries) and Appendix A (`\label{A1}`, lines
  510–578):
  `Papers.arxiv_2506_19076.radialSite0`,
  `Papers.arxiv_2506_19076.radialSite1`,
  `Papers.arxiv_2506_19076.radialSite2`,
  `Papers.arxiv_2506_19076.radialTriangleSet`,
  `Papers.arxiv_2506_19076.voronoiCell_radialSite0`,
  `Papers.arxiv_2506_19076.voronoiCell_radialSite1`,
  `Papers.arxiv_2506_19076.voronoiCell_radialSite2`,
  `Papers.arxiv_2506_19076.radialSite0_ne_of_ne`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2506_19076

private lemma dist_sq_eq_ofLp_radial (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p.ofLp 0 - q.ofLp 0) ^ 2 + (p.ofLp 1 - q.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma dist_le_dist_iff_sq_radial {p a b : EuclideanSpace ℝ (Fin 2)} :
    dist p a ≤ dist p b ↔ dist p a ^ 2 ≤ dist p b ^ 2 :=
  ⟨fun h ↦ by nlinarith [dist_nonneg (x := p) (y := a), dist_nonneg (x := p) (y := b)],
   fun h ↦ by nlinarith [dist_nonneg (x := p) (y := a), dist_nonneg (x := p) (y := b)]⟩

/-! ### Three-Site Unbounded Non-Parallel Radial-Scaling Family -/

/-- First generator $(1 - t, 1 - t)$ of the radial-scaling three-site family. -/
def radialSite0 (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPt (1 - t) (1 - t)

/-- Definitional equality for `radialSite0`. -/
lemma radialSite0_def (t : ℝ) : radialSite0 t = planarPt (1 - t) (1 - t) := by
  rfl

/-- Second generator $(1 + t, 1 - t)$ of the radial-scaling three-site family. -/
def radialSite1 (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPt (1 + t) (1 - t)

/-- Definitional equality for `radialSite1`. -/
lemma radialSite1_def (t : ℝ) : radialSite1 t = planarPt (1 + t) (1 - t) := by
  rfl

/-- Third generator $(1 - t, 1 + t)$ of the radial-scaling three-site family. -/
def radialSite2 (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPt (1 - t) (1 + t)

/-- Definitional equality for `radialSite2`. -/
lemma radialSite2_def (t : ℝ) : radialSite2 t = planarPt (1 - t) (1 + t) := by
  rfl

/-- The three-element planar site set $\{g_0(t), g_1(t), g_2(t)\}$ parameterized by
$t \in \mathbb{R}$. -/
def radialTriangleSet (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {radialSite0 t, radialSite1 t, radialSite2 t}

/-- Definitional equality for `radialTriangleSet`. -/
lemma radialTriangleSet_def (t : ℝ) :
    radialTriangleSet t = {radialSite0 t, radialSite1 t, radialSite2 t} := by
  rfl

/-- Membership characterization for `radialTriangleSet`. -/
@[simp, grind =]
lemma mem_radialTriangleSet_iff {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ radialTriangleSet t ↔ x = radialSite0 t ∨ x = radialSite1 t ∨ x = radialSite2 t := by
  rfl

/-- For every $t > 0$, `radialSite0 t` and `radialSite1 t` are distinct. -/
theorem radialSite0_ne_radialSite1 {t : ℝ} (ht : 0 < t) :
    radialSite0 t ≠ radialSite1 t := by
  rw [radialSite0_def, radialSite1_def, ne_eq, planarPt_ext_iff]
  intro h
  linarith [h.1]

/-- For every $t > 0$, `radialSite0 t` and `radialSite2 t` are distinct. -/
theorem radialSite0_ne_radialSite2 {t : ℝ} (ht : 0 < t) :
    radialSite0 t ≠ radialSite2 t := by
  rw [radialSite0_def, radialSite2_def, ne_eq, planarPt_ext_iff]
  intro h
  linarith [h.2]

/-- For every $t > 0$, `radialSite1 t` and `radialSite2 t` are distinct. -/
theorem radialSite1_ne_radialSite2 {t : ℝ} (ht : 0 < t) :
    radialSite1 t ≠ radialSite2 t := by
  rw [radialSite1_def, radialSite2_def, ne_eq, planarPt_ext_iff]
  intro h
  linarith [h.1]

/-- For every $t > 0$, the closed Voronoi cell of `radialSite0 t` in `radialTriangleSet t` is the
unbounded quadrant $\{p \mid p_0 \le 1 \land p_1 \le 1\}$, independent of $t$. -/
theorem voronoiCell_radialSite0 {t : ℝ} (ht : 0 < t) :
    Metric.voronoiCell (radialTriangleSet t) (radialSite0 t) =
      {p | p.ofLp 0 ≤ 1 ∧ p.ofLp 1 ≤ 1} := by
  ext p
  simp only [Metric.mem_voronoiCell_iff, mem_radialTriangleSet_iff, forall_eq_or_imp, forall_eq,
    dist_le_dist_iff_sq_radial, dist_sq_eq_ofLp_radial, radialSite0_def, radialSite1_def,
    radialSite2_def, planarPt_apply_zero, planarPt_apply_one, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, h1, h2⟩
    refine ⟨?_, ?_⟩ <;> nlinarith
  · rintro ⟨hx, hy⟩
    refine ⟨le_rfl, ?_, ?_⟩ <;> nlinarith

/-- For every $t > 0$, the closed Voronoi cell of `radialSite1 t` in `radialTriangleSet t` is the
unbounded sector $\{p \mid 1 \le p_0 \land p_1 \le p_0\}$, independent of $t$. -/
theorem voronoiCell_radialSite1 {t : ℝ} (ht : 0 < t) :
    Metric.voronoiCell (radialTriangleSet t) (radialSite1 t) =
      {p | 1 ≤ p.ofLp 0 ∧ p.ofLp 1 ≤ p.ofLp 0} := by
  ext p
  simp only [Metric.mem_voronoiCell_iff, mem_radialTriangleSet_iff, forall_eq_or_imp, forall_eq,
    dist_le_dist_iff_sq_radial, dist_sq_eq_ofLp_radial, radialSite0_def, radialSite1_def,
    radialSite2_def, planarPt_apply_zero, planarPt_apply_one, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, _, h2⟩
    refine ⟨?_, ?_⟩ <;> nlinarith
  · rintro ⟨hx, hxy⟩
    refine ⟨?_, le_rfl, ?_⟩ <;> nlinarith

/-- For every $t > 0$, the closed Voronoi cell of `radialSite2 t` in `radialTriangleSet t` is the
unbounded sector $\{p \mid 1 \le p_1 \land p_0 \le p_1\}$, independent of $t$. -/
theorem voronoiCell_radialSite2 {t : ℝ} (ht : 0 < t) :
    Metric.voronoiCell (radialTriangleSet t) (radialSite2 t) =
      {p | 1 ≤ p.ofLp 1 ∧ p.ofLp 0 ≤ p.ofLp 1} := by
  ext p
  simp only [Metric.mem_voronoiCell_iff, mem_radialTriangleSet_iff, forall_eq_or_imp, forall_eq,
    dist_le_dist_iff_sq_radial, dist_sq_eq_ofLp_radial, radialSite0_def, radialSite1_def,
    radialSite2_def, planarPt_apply_zero, planarPt_apply_one, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, _⟩
    refine ⟨?_, ?_⟩ <;> nlinarith
  · rintro ⟨hy, hyx⟩
    refine ⟨?_, ?_, le_rfl⟩ <;> nlinarith

/-- Distinct scaling parameters $t_1 \ne t_2$ yield distinct generators `radialSite0 t₁ ≠
radialSite0 t₂` despite producing identical Voronoi cells whenever $t_1, t_2 > 0$. -/
theorem radialSite0_ne_of_ne {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) :
    radialSite0 t₁ ≠ radialSite0 t₂ := by
  rw [radialSite0_def, radialSite0_def, ne_eq, planarPt_ext_iff]
  intro h
  exact ht (by linarith [h.1])

end Papers.arxiv_2506_19076

end
