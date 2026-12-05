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
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Voronoi Ridge-Adjacency Graphs and Universal Connectedness

This module formalizes the planar Voronoi ridge-adjacency graph underlying the global recursive
generator-reflection phase of Carlos M Hernandez-Suarez, *Fast and Accurate Reconstruction of
Voronoi Generators in Large Tessellations* (`arXiv:2506.19076`,
`VoronoiFast.tex`).

Given a site set $S \subseteq \mathbb{R}^2$, two distinct sites $x, y \in S$ are *ridge-adjacent*
(`IsVoronoiRidgeAdj`) when their closed Voronoi cells share at least two distinct points $p \ne q$
(so the common boundary contains a non-degenerate ridge segment across which mirror reflection is
well-defined, refining mere single-vertex Delaunay contact). For any finite site set $S$, this
defines the simple graph `voronoiRidgeGraph S`.

We prove that every triple of pairwise distinct planar points has at most one equidistant
circumcenter (`subsingleton_equidistant_triple`), deduce that the set of Voronoi multi-junctions
(`voronoiMultiJunctions S`, points belonging to at least three distinct closed Voronoi cells) is
finite, show that any non-multi-junction overlap point can be orthogonally perturbed into a full
ridge witness, and establish universal connectedness of `voronoiRidgeGraph S` for every nonempty
finite planar site set $S$ via a one-parameter family of two-segment piecewise-linear paths avoiding
all multi-junctions (`connected_voronoiRidgeGraph`).

## Main declarations

- `Papers.arxiv_2506_19076.IsVoronoiRidgeAdj`:
  planar Voronoi ridge-adjacency relation requiring two distinct shared points $p \ne q$ in
  $\mathrm{voronoiCell}(S, x) \cap \mathrm{voronoiCell}(S, y)$.
- `Papers.arxiv_2506_19076.voronoiRidgeGraph`:
  the simple graph on a finite planar site set $S$ induced by `IsVoronoiRidgeAdj`.
- `Papers.arxiv_2506_19076.subsingleton_equidistant_triple`:
  at most one point in $\mathbb{R}^2$ is equidistant from three pairwise distinct sites.
- `Papers.arxiv_2506_19076.voronoiMultiJunctions`,
  `Papers.arxiv_2506_19076.finite_voronoiMultiJunctions`:
  the set of points belonging to three or more distinct closed Voronoi cells of $S$, and its
  finiteness.
- `Papers.arxiv_2506_19076.isVoronoiRidgeAdj_of_mem_inter_notMem_multiJunctions`:
  two distinct sites sharing a Voronoi boundary point outside `voronoiMultiJunctions S` share a
  non-degenerate ridge.
- `Papers.arxiv_2506_19076.connected_voronoiRidgeGraph`:
  `voronoiRidgeGraph S` is connected for every nonempty finite planar site set $S$.

## Source correspondence

Corresponds to `VoronoiFast.tex` (`arXiv:2506.19076`):
- Section 2 (`\label{sec:methods}`, lines 277 and 296, recursive propagation across shared Voronoi
  ridges with two distinct endpoints):
  `Papers.arxiv_2506_19076.IsVoronoiRidgeAdj`,
  `Papers.arxiv_2506_19076.isVoronoiRidgeAdj_def`,
  `Papers.arxiv_2506_19076.isVoronoiRidgeAdj_iff`,
  `Papers.arxiv_2506_19076.IsVoronoiRidgeAdj.symm`,
  `Papers.arxiv_2506_19076.isVoronoiRidgeAdj_comm`,
  `Papers.arxiv_2506_19076.not_isVoronoiRidgeAdj_self`,
  `Papers.arxiv_2506_19076.IsVoronoiRidgeAdj.isDelaunayPair`,
  `Papers.arxiv_2506_19076.voronoiRidgeGraph`,
  `Papers.arxiv_2506_19076.voronoiRidgeGraph_def`,
  `Papers.arxiv_2506_19076.voronoiRidgeGraph_adj`,
  `Papers.arxiv_2506_19076.subsingleton_equidistant_triple`,
  `Papers.arxiv_2506_19076.voronoiMultiJunctions`,
  `Papers.arxiv_2506_19076.voronoiMultiJunctions_def`,
  `Papers.arxiv_2506_19076.mem_voronoiMultiJunctions_iff`,
  `Papers.arxiv_2506_19076.site_notMem_voronoiMultiJunctions`,
  `Papers.arxiv_2506_19076.finite_voronoiMultiJunctions`,
  `Papers.arxiv_2506_19076.isVoronoiRidgeAdj_of_mem_inter_notMem_multiJunctions`,
  `Papers.arxiv_2506_19076.connected_voronoiRidgeGraph`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2506_19076

/-! ### Planar Orthogonal Rotation Helpers -/

private noncomputable def perp2 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 1, v 0]

private lemma perp2_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : perp2 v 0 = -v 1 := rfl

private lemma perp2_apply_one (v : EuclideanSpace ℝ (Fin 2)) : perp2 v 1 = v 0 := rfl

private lemma inner_eq_coord (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_eq_coord (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coord]
  ring

private lemma inner_perp2_left (v : EuclideanSpace ℝ (Fin 2)) : ⟪perp2 v, v⟫ = 0 := by
  rw [inner_eq_coord, perp2_apply_zero, perp2_apply_one]
  ring

private lemma norm_sq_perp2 (v : EuclideanSpace ℝ (Fin 2)) : ‖perp2 v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [norm_sq_eq_coord, norm_sq_eq_coord, perp2_apply_zero, perp2_apply_one]
  ring

private lemma norm_perp2 (v : EuclideanSpace ℝ (Fin 2)) : ‖perp2 v‖ = ‖v‖ := by
  have h := norm_sq_perp2 v
  nlinarith [norm_nonneg (perp2 v), norm_nonneg v]

private lemma perp2_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : perp2 v ≠ 0 := by
  intro h0
  apply hv
  rw [← norm_eq_zero, ← norm_perp2, h0, norm_zero]

private lemma norm_sq_smul_eq_inner_add_perp2 (d u : EuclideanSpace ℝ (Fin 2)) :
    ‖d‖ ^ 2 • u = ⟪d, u⟫ • d + ⟪perp2 d, u⟫ • perp2 d := by
  ext i
  fin_cases i
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Fin.zero_eta, norm_sq_eq_coord,
      inner_eq_coord, perp2_apply_zero, perp2_apply_one]
    ring
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Fin.mk_one, norm_sq_eq_coord,
      inner_eq_coord, perp2_apply_zero, perp2_apply_one]
    ring

private lemma eq_smul_perp2_of_inner_eq_zero {d u : EuclideanSpace ℝ (Fin 2)}
    (hd : d ≠ 0) (hdu : ⟪d, u⟫ = 0) :
    ∃ t : ℝ, u = t • perp2 d := by
  have hnorm : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  refine ⟨⟪perp2 d, u⟫ / ‖d‖ ^ 2, ?_⟩
  have h := congr_arg ((‖d‖ ^ 2)⁻¹ • ·) (norm_sq_smul_eq_inner_add_perp2 d u)
  simp only [hdu, zero_smul, zero_add, smul_smul, inv_mul_cancel₀ hnorm, one_smul] at h
  simpa [div_eq_inv_mul] using h

private lemma dist_eq_dist_iff_two_mul_inner_sub {p u v : EuclideanSpace ℝ (Fin 2)} :
    dist p u = dist p v ↔ 2 * ⟪p - u, v - u⟫ = ‖v - u‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖p - u‖ = ‖p - v‖ ↔ ‖p - u‖ ^ 2 = ‖p - v‖ ^ 2 :=
    ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith [norm_nonneg (p - u), norm_nonneg (p - v)]⟩
  have hsub : p - v = (p - u) - (v - u) := by abel
  have hnorm : ‖p - v‖ ^ 2 = ‖p - u‖ ^ 2 - 2 * ⟪p - u, v - u⟫ + ‖v - u‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real]
  rw [hsq, hnorm]
  constructor <;> intro h <;> linarith

/-! ### Planar Voronoi Ridge-Adjacency Relation and SimpleGraph -/

/-- Two planar sites $x, y \in S \subseteq \mathbb{R}^2$ are Voronoi ridge-adjacent relative to $S$
if they are distinct elements of $S$ whose closed Voronoi cells share at least two distinct points
$p \ne q$. -/
def IsVoronoiRidgeAdj (S : Set (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x ≠ y ∧
    ∃ p q : EuclideanSpace ℝ (Fin 2), p ≠ q ∧
      p ∈ Metric.voronoiCell S x ∩ Metric.voronoiCell S y ∧
      q ∈ Metric.voronoiCell S x ∩ Metric.voronoiCell S y

/-- Definitional equality for `IsVoronoiRidgeAdj`. -/
lemma isVoronoiRidgeAdj_def (S : Set (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    IsVoronoiRidgeAdj S x y =
      (x ∈ S ∧ y ∈ S ∧ x ≠ y ∧
        ∃ p q : EuclideanSpace ℝ (Fin 2), p ≠ q ∧
          p ∈ Metric.voronoiCell S x ∩ Metric.voronoiCell S y ∧
          q ∈ Metric.voronoiCell S x ∩ Metric.voronoiCell S y) := by
  rfl

/-- Unfolding characterization of `IsVoronoiRidgeAdj`. -/
@[simp, grind =]
lemma isVoronoiRidgeAdj_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} :
    IsVoronoiRidgeAdj S x y ↔
      x ∈ S ∧ y ∈ S ∧ x ≠ y ∧
        ∃ p q : EuclideanSpace ℝ (Fin 2), p ≠ q ∧
          p ∈ Metric.voronoiCell S x ∩ Metric.voronoiCell S y ∧
          q ∈ Metric.voronoiCell S x ∩ Metric.voronoiCell S y := by
  rfl

/-- Voronoi ridge adjacency is symmetric. -/
lemma IsVoronoiRidgeAdj.symm {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} (h : IsVoronoiRidgeAdj S x y) :
    IsVoronoiRidgeAdj S y x := by
  rcases h with ⟨hx, hy, hxy, p, q, hpq, hp, hq⟩
  exact ⟨hy, hx, hxy.symm, p, q, hpq, hp.symm, hq.symm⟩

/-- Commutativity equivalence for `IsVoronoiRidgeAdj`. -/
lemma isVoronoiRidgeAdj_comm {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} :
    IsVoronoiRidgeAdj S x y ↔ IsVoronoiRidgeAdj S y x :=
  ⟨IsVoronoiRidgeAdj.symm, IsVoronoiRidgeAdj.symm⟩

/-- Irreflexivity of `IsVoronoiRidgeAdj`. -/
lemma not_isVoronoiRidgeAdj_self (S : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ¬ IsVoronoiRidgeAdj S x x := by
  simp

/-- Every Voronoi ridge-adjacent pair of sites forms a Delaunay pair. -/
theorem IsVoronoiRidgeAdj.isDelaunayPair {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} (h : IsVoronoiRidgeAdj S x y) :
    Metric.IsDelaunayPair S x y := by
  rcases h with ⟨hx, hy, hxy, p, _, _, hp, _⟩
  exact Metric.isDelaunayPair_iff.2 ⟨hx, hy, hxy, p, hp⟩

/-- The simple graph on a finite planar site set $S$ in which two sites are adjacent whenever their
closed Voronoi cells relative to $S$ share at least two distinct points. -/
def voronoiRidgeGraph (S : Finset (EuclideanSpace ℝ (Fin 2))) : SimpleGraph S where
  Adj u v := IsVoronoiRidgeAdj (S : Set (EuclideanSpace ℝ (Fin 2))) u.1 v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ not_isVoronoiRidgeAdj_self _ u.1 h⟩

/-- Definitional equality for `voronoiRidgeGraph`. -/
lemma voronoiRidgeGraph_def (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    voronoiRidgeGraph S =
      { Adj := fun u v ↦ IsVoronoiRidgeAdj (S : Set (EuclideanSpace ℝ (Fin 2))) u.1 v.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun u h ↦ not_isVoronoiRidgeAdj_self _ u.1 h⟩ } := by
  rfl

/-- Adjacency characterization for `voronoiRidgeGraph`. -/
@[simp, grind =]
lemma voronoiRidgeGraph_adj {S : Finset (EuclideanSpace ℝ (Fin 2))} {u v : S} :
    (voronoiRidgeGraph S).Adj u v ↔
      IsVoronoiRidgeAdj (S : Set (EuclideanSpace ℝ (Fin 2))) u.1 v.1 := by
  rfl

/-! ### Finiteness of Multi-Junctions and Universal Connectedness of `voronoiRidgeGraph` -/

/-- For any three pairwise distinct points $a, b, c \in \mathbb{R}^2$, at most one point in
$\mathbb{R}^2$ is equidistant from $a$, $b$, and $c$. -/
theorem subsingleton_equidistant_triple {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    {x : EuclideanSpace ℝ (Fin 2) | dist x a = dist x b ∧ dist x a = dist x c}.Subsingleton := by
  rintro x ⟨hxab, hxac⟩ y ⟨hyab, hyac⟩
  by_contra hxy
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  rw [dist_eq_dist_iff_two_mul_inner_sub] at hxab hxac hyab hyac
  have hba_orth : ⟪x - y, b - a⟫ = 0 := by
    have hsub : x - y = (x - a) - (y - a) := by abel
    rw [hsub, inner_sub_left]
    linarith
  have hca_orth : ⟪x - y, c - a⟫ = 0 := by
    have hsub : x - y = (x - a) - (y - a) := by abel
    rw [hsub, inner_sub_left]
    linarith
  obtain ⟨t₁, ht₁⟩ := eq_smul_perp2_of_inner_eq_zero hd hba_orth
  obtain ⟨t₂, ht₂⟩ := eq_smul_perp2_of_inner_eq_zero hd hca_orth
  set w := perp2 (x - y)
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (perp2_ne_zero hd))
  have ht₁_ne : t₁ ≠ 0 := by
    intro h0
    apply hab
    have : b - a = 0 := by simp [ht₁, h0]
    exact (sub_eq_zero.mp this).symm
  have ht₂_ne : t₂ ≠ 0 := by
    intro h0
    apply hac
    have : c - a = 0 := by simp [ht₂, h0]
    exact (sub_eq_zero.mp this).symm
  have heq₁ : 2 * ⟪x - a, w⟫ = t₁ * ‖w‖ ^ 2 := by
    rw [ht₁, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hxab
    exact mul_left_cancel₀ ht₁_ne (by linarith)
  have heq₂ : 2 * ⟪x - a, w⟫ = t₂ * ‖w‖ ^ 2 := by
    rw [ht₂, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hxac
    exact mul_left_cancel₀ ht₂_ne (by linarith)
  have ht_eq : t₁ = t₂ := mul_right_cancel₀ hw_pos.ne' (heq₁.symm.trans heq₂)
  apply hbc
  have hsub_eq : b - a = c - a := by rw [ht₁, ht₂, ht_eq]
  exact sub_left_injective hsub_eq

/-- The set of Voronoi multi-junctions of a finite planar site set $S$, consisting of all points
$x \in \mathbb{R}^2$ that belong to at least three distinct closed Voronoi cells of $S$. -/
def voronoiMultiJunctions (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      x ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) a ∧
      x ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) b ∧
      x ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) c}

/-- Definitional equality for `voronoiMultiJunctions`. -/
lemma voronoiMultiJunctions_def (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    voronoiMultiJunctions S =
      {x | ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
          x ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) a ∧
          x ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) b ∧
          x ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) c} := by
  rfl

/-- Membership characterization for `voronoiMultiJunctions`. -/
@[simp, grind =]
lemma mem_voronoiMultiJunctions_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ voronoiMultiJunctions S ↔
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
          x ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) a ∧
          x ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) b ∧
          x ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) c := by
  rfl

/-- No site $a \in S$ belongs to `voronoiMultiJunctions S`. -/
theorem site_notMem_voronoiMultiJunctions {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) :
    a ∉ voronoiMultiJunctions S := by
  rintro ⟨p, _, q, _, _, _, hpq, _, _, hap, haq, _⟩
  have hpa : p = a := by
    have hle : dist a p ≤ dist a a := Metric.mem_voronoiCell_iff.mp hap a ha
    rw [dist_self] at hle
    exact (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm
  have hqa : q = a := by
    have hle : dist a q ≤ dist a a := Metric.mem_voronoiCell_iff.mp haq a ha
    rw [dist_self] at hle
    exact (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm
  exact hpq (hpa.trans hqa.symm)

/-- For every finite planar site set $S$, the multi-junction set `voronoiMultiJunctions S` is
finite. -/
theorem finite_voronoiMultiJunctions (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (voronoiMultiJunctions S).Finite := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ a ∈ (S : Set (EuclideanSpace ℝ (Fin 2))),
      ⋃ b ∈ {b ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) | a ≠ b},
        ⋃ c ∈ {c ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) | b ≠ c ∧ a ≠ c},
          {x | dist x a = dist x b ∧ dist x a = dist x c}
  have hU_fin : U.Finite := by
    refine S.finite_toSet.biUnion fun a _ ↦ ?_
    refine (S.finite_toSet.sep _).biUnion fun b hb ↦ ?_
    refine (S.finite_toSet.sep _).biUnion fun c hc ↦ ?_
    exact (subsingleton_equidistant_triple hb.2 hc.2.1 hc.2.2).finite
  refine hU_fin.subset fun x hx ↦ ?_
  rcases hx with ⟨a, ha, b, hb, c, hc, hab, hbc, hac, hxa, hxb, hxc⟩
  have hdab : dist x a = dist x b :=
    le_antisymm (Metric.mem_voronoiCell_iff.mp hxa b hb) (Metric.mem_voronoiCell_iff.mp hxb a ha)
  have hdac : dist x a = dist x c :=
    le_antisymm (Metric.mem_voronoiCell_iff.mp hxa c hc) (Metric.mem_voronoiCell_iff.mp hxc a ha)
  exact Set.mem_biUnion ha (Set.mem_biUnion ⟨hb, hab⟩
    (Set.mem_biUnion ⟨hc, hbc, hac⟩ ⟨hdab, hdac⟩))

private lemma exists_pos_le_of_finite {α : Type*} {T : Set α} (hT : T.Finite) {f : α → ℝ}
    (hf : ∀ c ∈ T, 0 < f c) : ∃ δ > 0, ∀ c ∈ T, δ ≤ f c := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert c₀ T _ _ ih =>
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih fun c hc ↦ hf c (Set.mem_insert_of_mem c₀ hc)
    refine ⟨min (f c₀) δ₁, lt_min (hf c₀ (Set.mem_insert c₀ T)) hδ₁_pos, ?_⟩
    rintro c (rfl | hc)
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hδ₁ c hc)

/-- If two distinct sites $a, b \in S$ share a Voronoi cell boundary point $x$ that is not a
multi-junction of $S$, then $a$ and $b$ are Voronoi ridge-adjacent in $S$. -/
theorem isVoronoiRidgeAdj_of_mem_inter_notMem_multiJunctions
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {a b x : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hx : x ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) a ∩
      Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) b)
    (hnJ : x ∉ voronoiMultiJunctions S) :
    IsVoronoiRidgeAdj (S : Set (EuclideanSpace ℝ (Fin 2))) a b := by
  rcases hx with ⟨hxa, hxb⟩
  let T : Set (EuclideanSpace ℝ (Fin 2)) :=
    {c ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) | c ≠ a ∧ c ≠ b}
  have hT_fin : T.Finite := S.finite_toSet.sep _
  have hgap : ∀ c ∈ T, 0 < dist x c - dist x a := by
    rintro c ⟨hcS, hca, hcb⟩
    have hle : dist x a ≤ dist x c := Metric.mem_voronoiCell_iff.mp hxa c hcS
    have hne : dist x a ≠ dist x c := by
      intro heq
      apply hnJ
      refine ⟨a, ha, b, hb, c, hcS, hab, hcb.symm, hca.symm, hxa, hxb,
        Metric.mem_voronoiCell_iff.mpr fun z hz ↦ ?_⟩
      rw [← heq]
      exact Metric.mem_voronoiCell_iff.mp hxa z hz
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_of_finite hT_fin hgap
  let w := perp2 (b - a)
  have hw_ne : w ≠ 0 := perp2_ne_zero (sub_ne_zero.mpr hab.symm)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let ε : ℝ := δ / (2 * ‖w‖)
  have hε_pos : 0 < ε := div_pos hδ_pos (mul_pos zero_lt_two hw_pos)
  let q := x + ε • w
  have hpq : x ≠ q := by
    intro heq
    have hzero : ε • w = 0 := by
      have := congr_arg (· - x) heq.symm
      simpa [q] using this
    exact smul_ne_zero hε_pos.ne' hw_ne hzero
  have hq_norm : 2 * dist q x = δ := by
    have hsub : q - x = ε • w := by simp [q]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    dsimp only [ε]
    field_simp [hw_pos.ne']
  have hq_eq : dist q a = dist q b := by
    have hx_eq : dist x a = dist x b :=
      le_antisymm (Metric.mem_voronoiCell_iff.mp hxa b hb) (Metric.mem_voronoiCell_iff.mp hxb a ha)
    rw [dist_eq_dist_iff_two_mul_inner_sub] at hx_eq ⊢
    have hq_sub : q - a = (x - a) + ε • w := by simp [q, add_sub_right_comm]
    rw [hq_sub, inner_add_left, real_inner_smul_left, inner_perp2_left, mul_zero, add_zero, hx_eq]
  have hqa : q ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) a := by
    refine Metric.mem_voronoiCell_iff.mpr fun z hzS ↦ ?_
    by_cases hza : z = a
    · subst hza; exact le_rfl
    · by_cases hzb : z = b
      · subst hzb; exact hq_eq.le
      · have hδz : δ ≤ dist x z - dist x a := hδ z ⟨hzS, hza, hzb⟩
        have htri₁ : dist q a ≤ dist q x + dist x a := dist_triangle q x a
        have htri₂ : dist x z ≤ dist x q + dist q z := dist_triangle x q z
        rw [dist_comm x q] at htri₂
        linarith
  have hqb : q ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) b := by
    refine Metric.mem_voronoiCell_iff.mpr fun z hzS ↦ ?_
    rw [← hq_eq]
    exact Metric.mem_voronoiCell_iff.mp hqa z hzS
  exact ⟨ha, hb, hab, x, q, hpq, ⟨hxa, hxb⟩, ⟨hqa, hqb⟩⟩

private noncomputable def bentSegment (u v : EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  u + s • (v - u) + (t * min s (1 - s)) • perp2 (v - u)

private lemma bentSegment_zero (u v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    bentSegment u v t 0 = u := by
  simp [bentSegment]

private lemma bentSegment_one (u v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    bentSegment u v t 1 = v := by
  simp [bentSegment]

private lemma continuous_bentSegment (u v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Continuous (bentSegment u v t) := by
  unfold bentSegment
  fun_prop

private lemma bentSegment_inj_param {u v : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v)
    {t₁ t₂ s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : bentSegment u v t₁ s₁ = bentSegment u v t₂ s₂) :
    t₁ = t₂ := by
  set d := v - u
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr huv.symm
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  have hinner : ∀ t s : ℝ, ⟪bentSegment u v t s - u, d⟫ = s * ‖d‖ ^ 2 := by
    intro t s
    have hsub : bentSegment u v t s - u = s • d + (t * min s (1 - s)) • perp2 d := by
      simp only [bentSegment, d]
      abel
    rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, inner_perp2_left, mul_zero, add_zero]
  have hs_eq : s₁ = s₂ := by
    have h := congr_arg (fun p ↦ ⟪p - u, d⟫) heq
    simp only [hinner] at h
    exact mul_right_cancel₀ hd_pos.ne' h
  subst hs_eq
  have hw_eq : (t₁ * min s₁ (1 - s₁)) • perp2 d = (t₂ * min s₁ (1 - s₁)) • perp2 d := by
    simpa [bentSegment, d] using heq
  have hmul_eq : t₁ * min s₁ (1 - s₁) = t₂ * min s₁ (1 - s₁) :=
    smul_left_injective ℝ (perp2_ne_zero hd_ne) hw_eq
  have hmin_pos : 0 < min s₁ (1 - s₁) := lt_min hs₁.1 (sub_pos.mpr hs₁.2)
  exact mul_right_cancel₀ hmin_pos.ne' hmul_eq

private lemma exists_bentSegment_disjoint_multiJunctions
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    ∃ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, bentSegment u v t s ∉ voronoiMultiJunctions S := by
  by_contra! hbad
  have hIoo : ∀ k : ℕ, ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      bentSegment u v (k : ℝ) s ∈ voronoiMultiJunctions S := by
    intro k
    obtain ⟨s, hsIcc, hsJ⟩ := hbad (k : ℝ)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [bentSegment_zero] at hsJ
      exact site_notMem_voronoiMultiJunctions hu hsJ
    have hs1 : s ≠ 1 := by
      rintro rfl
      rw [bentSegment_one] at hsJ
      exact site_notMem_voronoiMultiJunctions hv hsJ
    exact ⟨s, ⟨lt_of_le_of_ne hsIcc.1 (Ne.symm hs0), lt_of_le_of_ne hsIcc.2 hs1⟩, hsJ⟩
  let hfin : Finite (voronoiMultiJunctions S) := (finite_voronoiMultiJunctions S).to_subtype
  let f : ℕ → voronoiMultiJunctions S := fun k ↦
    ⟨bentSegment u v (k : ℝ) (hIoo k).choose, (hIoo k).choose_spec.2⟩
  obtain ⟨k₁, k₂, hk_ne, hfk_eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have ht_eq : (k₁ : ℝ) = (k₂ : ℝ) :=
    bentSegment_inj_param huv (hIoo k₁).choose_spec.1 (hIoo k₂).choose_spec.1
      (congr_arg Subtype.val hfk_eq)
  exact hk_ne (Nat.cast_injective ht_eq)

/-- For every nonempty finite planar site set $S \subseteq \mathbb{R}^2$, the Voronoi
ridge-adjacency graph `voronoiRidgeGraph S` is connected. -/
theorem connected_voronoiRidgeGraph {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) : (voronoiRidgeGraph S).Connected := by
  refine { nonempty := hS.to_subtype, preconnected := fun u₀ v₀ ↦ ?_ }
  by_cases huv : u₀ = v₀
  · subst huv; exact SimpleGraph.Reachable.refl u₀
  have huv_val : u₀.1 ≠ v₀.1 := Subtype.coe_ne_coe.mpr huv
  obtain ⟨t, ht⟩ := exists_bentSegment_disjoint_multiJunctions u₀.2 v₀.2 huv_val
  by_contra hnot_reach
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := bentSegment u₀.1 v₀.1 t
  have hγ_cont : Continuous γ := continuous_bentSegment u₀.1 v₀.1 t
  let A : Set S := {w : S | (voronoiRidgeGraph S).Reachable u₀ w}
  let B : Set S := {w : S | ¬ (voronoiRidgeGraph S).Reachable u₀ w}
  let FA : Set ℝ := ⋃ w ∈ A, γ ⁻¹' Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) w.1
  let FB : Set ℝ := ⋃ w ∈ B, γ ⁻¹' Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) w.1
  have hFA_closed : IsClosed FA :=
    A.toFinite.isClosed_biUnion fun w _ ↦
      (Metric.isClosed_voronoiCell _ w.1).preimage hγ_cont
  have hFB_closed : IsClosed FB :=
    B.toFinite.isClosed_biUnion fun w _ ↦
      (Metric.isClosed_voronoiCell _ w.1).preimage hγ_cont
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ FA ∪ FB := by
    intro s _
    have hS_nonempty : (S : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by exact_mod_cast hS
    have huniv := Metric.iUnion_voronoiCell_of_finite S.finite_toSet hS_nonempty
    have hmem : γ s ∈ ⋃ x ∈ (S : Set (EuclideanSpace ℝ (Fin 2))),
        Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) x := by
      rw [huniv]
      exact Set.mem_univ _
    rcases Set.mem_iUnion₂.mp hmem with ⟨x, hxS, hγx⟩
    let w : S := ⟨x, hxS⟩
    by_cases hr : (voronoiRidgeGraph S).Reachable u₀ w
    · exact Or.inl (Set.mem_biUnion hr hγx)
    · exact Or.inr (Set.mem_biUnion hr hγx)
  have h0A : (Set.Icc (0 : ℝ) 1 ∩ FA).Nonempty := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, Set.mem_biUnion (SimpleGraph.Reachable.refl u₀) ?_⟩
    change bentSegment u₀.1 v₀.1 t 0 ∈ Metric.voronoiCell (S : Set _) u₀.1
    rw [bentSegment_zero]
    exact Metric.self_mem_voronoiCell _ _
  have h1B : (Set.Icc (0 : ℝ) 1 ∩ FB).Nonempty := by
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, Set.mem_biUnion hnot_reach ?_⟩
    change bentSegment u₀.1 v₀.1 t 1 ∈ Metric.voronoiCell (S : Set _) v₀.1
    rw [bentSegment_one]
    exact Metric.self_mem_voronoiCell _ _
  obtain ⟨τ, hτIcc, hτA, hτB⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc FA FB hFA_closed hFB_closed hcov h0A h1B
  rcases Set.mem_iUnion₂.mp hτA with ⟨wA, hwA, hγwA⟩
  rcases Set.mem_iUnion₂.mp hτB with ⟨wB, hwB, hγwB⟩
  have hwAB : wA.1 ≠ wB.1 := by
    intro heq
    exact hwB (Subtype.ext heq ▸ hwA)
  have hadj : IsVoronoiRidgeAdj (S : Set (EuclideanSpace ℝ (Fin 2))) wA.1 wB.1 :=
    isVoronoiRidgeAdj_of_mem_inter_notMem_multiJunctions wA.2 wB.2 hwAB ⟨hγwA, hγwB⟩ (ht τ hτIcc)
  exact hwB (hwA.trans (SimpleGraph.Adj.reachable hadj))

end Papers.arxiv_2506_19076

end
