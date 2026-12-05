module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Kenderov, Oleg Mushkarov, Nikolai
   Nikolov, "A Generalization of a Classical Geometric Extremum Problem", arXiv:2506.07252,
   https://arxiv.org/abs/2506.07252. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2506_07252.FaceDimension
public import Papers.arxiv_2506_07252.HigherDimDefs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Papers.arxiv_2506_07252.HigherDimExtrema
import Papers.arxiv_2506_07252.PlanarExterior
import Papers.arxiv_2506_07252.PlaneReductions
import Papers.arxiv_2506_07252.PolytopeExamples
import Papers.arxiv_2506_07252.StripAndAngleReductions
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Polytope Face Dimension and Exterior Distance Bounds

This module formalizes Section 4 of Kenderov, Mushkarov, and Nikolov (`arXiv:2506.07252`,
lines 1164–1247) under standard Lean axioms (with Proposition 30 formalized in
`PolytopeParallelFacets`):

- **Minimal-face equivalence** (`convexPointDim_eq_affineDim_minimalFace`,
  `minimalFace_eq_inter_witness`, `minimalFace_isExposed_of_mem_frontier`): for any compact convex
  polytope `C ⊂ ℝⁿ` with nonempty interior and `A ∈ C`, `convexPointDim C A` equals the affine
  dimension of `Convex.minimalFace C A`, the witnessing subspace intersects `C` in
  `Convex.minimalFace C A`, and for boundary points `A ∈ frontier C` this face is exposed.
- **Proposition 29** (`\label{p8}`, lines 1177–1247): `prop_polytope_exterior_far_pointDim_le` and
  its `n = 2` vertex corollary `cor_polygon_exterior_far_vertex` — when `O` lies outside a bounded
  neighborhood of `C`, every exterior local maximizer `[A*, B*]` satisfies
  `convexPointDim C A* + convexPointDim C B* ≤ n - 1` (and for `n = 2`, at least one endpoint is
  a vertex).

## Main declarations

- `convexPointDim_eq_affineDim_minimalFace`
- `minimalFace_eq_inter_witness`
- `minimalFace_isExposed_of_mem_frontier`
- `prop_polytope_exterior_far_pointDim_le`
- `cor_polygon_exterior_far_vertex`

## Source correspondence

`kmn.tex` (Section 4, lines 1164–1247):
- Exposed-face identification (lines 1172–1175): `convexPointDim_eq_affineDim_minimalFace`,
  `minimalFace_eq_inter_witness`, `minimalFace_isExposed_of_mem_frontier`.
- Proposition 29 (`\label{p8}`, lines 1177–1247): `prop_polytope_exterior_far_pointDim_le`,
  `cor_polygon_exterior_far_vertex`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology
open scoped Real InnerProductSpace

namespace Papers.arxiv_2506_07252

/-! ### Point dimension and minimal exposed faces of polytopes -/

section MinimalFaceBridge

/-- Image of `r • unitDir 0` under `p.toFun` is `O + r • p.e₁`. -/
lemma planeIso_toFun_smul_unitDir_zero_pb {n : ℕ} {O : E n} (p : PlaneIso2D O) (r : ℝ) :
    p.toFun (r • unitDir 0) = O + r • p.e₁ := by
  rw [PlaneIso2D.toFun_def]
  simp only [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, unitDir_apply_one,
    Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_smul, add_zero]

/-- Coordinate form of `r • unitDir 0` in `E2`. -/
lemma smul_unitDir_zero_pb (r : ℝ) : r • unitDir 0 = !₂[r, 0] := by
  ext i; fin_cases i <;> simp [unitDir_apply_zero, unitDir_apply_one]

private lemma isInteriorInSubspace_of_mem_intrinsicInterior {n : ℕ} {P F : Set (E n)}
    (hFP : F ⊆ P) {A : E n} (hA : A ∈ intrinsicInterior ℝ F) :
    IsInteriorInSubspace P A (affineSpan ℝ F) := by
  rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hA
  refine isInteriorInSubspace_iff_exists_ball.mpr ⟨hA.1, ?_⟩
  rcases Metric.eventually_nhds_iff.mp hA.2 with ⟨r, hr, hball⟩
  exact ⟨r, hr, fun X hX hdist ↦ hFP (hball (by simpa [dist_eq_norm] using hdist) hX)⟩

/-- For a compact convex polytope `C` and `A ∈ C`, `convexPointDim C A` equals the affine
dimension of the minimal face of `C` containing `A` (`kmn.tex`, lines 1172–1175). -/
theorem convexPointDim_eq_affineDim_minimalFace {n : ℕ} {C : Set (E n)}
    (hC : Convex.IsCompactPolyhedron C) {A : E n} (hA : A ∈ C) :
    convexPointDim C A = Convex.affineDim (Convex.minimalFace C A) := by
  have hpoly : Convex.IsPolytope C :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hC).2
  set F := Convex.minimalFace C A
  have hF_face : Convex.IsFace C F := Convex.isFace_minimalFace hpoly hA
  have hF_sub : F ⊆ C := Convex.minimalFace_subset_self hA
  have hA_intF : A ∈ intrinsicInterior ℝ F := Convex.mem_intrinsicInterior_minimalFace hpoly hA
  have hge : Convex.affineDim F ≤ convexPointDim C A := by
    rw [Convex.affineDim_eq_finrank_direction_affineSpan]
    exact le_convexPointDim_of_isInteriorInSubspace
      (isInteriorInSubspace_of_mem_intrinsicInterior hF_sub hA_intF)
  obtain ⟨H, hH_dim, hH_int⟩ := exists_witness_convexPointDim hC.convex hA
  have hA_F : A ∈ F := Convex.mem_minimalFace C A
  have hle_dir : H.direction ≤ (affineSpan ℝ F).direction := fun v hv ↦ by
    obtain ⟨t, ht, hseg⟩ := hH_int.exists_segment hv
    have hpos : A + t • v ∈ C := hseg t ⟨by linarith, le_rfl⟩
    have hneg : A - t • v ∈ C := by
      simpa [sub_eq_add_neg, neg_smul] using hseg (-t) ⟨le_rfl, by linarith⟩
    have hA_eq : (1 - (1 / 2 : ℝ)) • (A + t • v) + (1 / 2 : ℝ) • (A - t • v) = A := by module
    have hmem_F := hF_face.mem_left_of_open_combo hpos hneg
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) (hA_eq.symm ▸ hA_F)
    have hv_span : (A + t • v) -ᵥ A ∈ (affineSpan ℝ F).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ F hmem_F)
        (subset_affineSpan ℝ F hA_F)
    rw [vsub_eq_sub, add_sub_cancel_left] at hv_span
    simpa [inv_smul_smul₀ ht.ne'] using (affineSpan ℝ F).direction.smul_mem t⁻¹ hv_span
  have hle : convexPointDim C A ≤ Convex.affineDim F := by
    rw [← hH_dim, Convex.affineDim_eq_finrank_direction_affineSpan]
    exact Submodule.finrank_mono hle_dir
  exact le_antisymm hle hge

/-- For a compact convex polytope `C` and `A ∈ C`, if `H` witnesses `convexPointDim C A`, then
`H = affineSpan ℝ (Convex.minimalFace C A)` and `(H : Set (E n)) ∩ C = Convex.minimalFace C A`
(`kmn.tex`, lines 1172–1175). -/
theorem minimalFace_eq_inter_witness {n : ℕ} {C : Set (E n)}
    (hC : Convex.IsCompactPolyhedron C) {A : E n} (hA : A ∈ C)
    {H : AffineSubspace ℝ (E n)} (hH_dim : Module.finrank ℝ H.direction = convexPointDim C A)
    (hH_int : IsInteriorInSubspace C A H) :
    H = affineSpan ℝ (Convex.minimalFace C A) ∧
      (H : Set (E n)) ∩ C = Convex.minimalFace C A := by
  have hpoly : Convex.IsPolytope C :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hC).2
  set F := Convex.minimalFace C A
  have hF_face : Convex.IsFace C F := Convex.isFace_minimalFace hpoly hA
  have hF_sub : F ⊆ C := Convex.minimalFace_subset_self hA
  have hA_intF : A ∈ intrinsicInterior ℝ F := Convex.mem_intrinsicInterior_minimalFace hpoly hA
  have hspan_int := isInteriorInSubspace_of_mem_intrinsicInterior hF_sub hA_intF
  have hspan_dim : Module.finrank ℝ (affineSpan ℝ F).direction = convexPointDim C A := by
    rw [convexPointDim_eq_affineDim_minimalFace hC hA,
      Convex.affineDim_eq_finrank_direction_affineSpan]
  obtain ⟨_, _, huniq⟩ := existsUnique_witness_convexPointDim hC.convex hA
  have hH_eq : H = affineSpan ℝ F :=
    (huniq H ⟨hH_dim, hH_int⟩).trans (huniq _ ⟨hspan_dim, hspan_int⟩).symm
  refine ⟨hH_eq, ?_⟩
  ext X; constructor
  · rintro ⟨hXH, hXC⟩
    by_cases hXA : X = A
    · exact hXA ▸ Convex.mem_minimalFace C A
    · have hv : X - A ∈ H.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hXH hH_int.mem_subspace
      obtain ⟨t, ht, hseg⟩ := hH_int.exists_segment hv
      have hY : A - t • (X - A) ∈ C := by
        rw [show A - t • (X - A) = A + (-t) • (X - A) by module]
        exact hseg (-t) ⟨by linarith, by linarith⟩
      have h1t : 0 < 1 + t := by linarith
      have hmem : (1 - 1 / (1 + t)) • X + (1 / (1 + t)) • (A - t • (X - A)) = A := by
        rw [show 1 - 1 / (1 + t) = t / (1 + t) by field_simp [h1t.ne']; ring]
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h1t.ne']; ring
      exact hF_face.mem_left_of_open_combo hXC hY
        ⟨div_pos one_pos h1t, (div_lt_one h1t).mpr (by linarith)⟩
        (hmem.symm ▸ Convex.mem_minimalFace C A)
  · intro hXF
    exact ⟨hH_eq ▸ subset_affineSpan ℝ F hXF, hF_sub hXF⟩

/-- For a boundary point `A ∈ frontier C` of a compact convex polytope `C` with nonempty
interior, `Convex.minimalFace C A` is a proper exposed face of `C` (`kmn.tex`, lines 1172–1175). -/
theorem minimalFace_isExposed_of_mem_frontier {n : ℕ} {C : Set (E n)}
    (hC : Convex.IsCompactPolyhedron C) (hC_int : (interior C).Nonempty)
    {A : E n} (hA_fr : A ∈ frontier C) :
    ∃ (l : StrongDual ℝ (E n)) (c : ℝ),
      l ≠ 0 ∧ C ⊆ l.supportingHalfspace c ∧
      Convex.minimalFace C A = C ∩ frontier (l.supportingHalfspace c) := by
  have hA_C : A ∈ C := (hC.isClosed.frontier_eq ▸ hA_fr).1
  have hpoly : Convex.IsPolytope C :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hC).2
  set F := Convex.minimalFace C A
  have hF_face : Convex.IsFace C F := Convex.isFace_minimalFace hpoly hA_C
  have hF_ne : F ≠ C := by
    intro hFC
    have hA_intF : A ∈ intrinsicInterior ℝ C :=
      hFC ▸ Convex.mem_intrinsicInterior_minimalFace hpoly hA_C
    obtain ⟨y₀, hy₀⟩ := hC_int
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy₀)
    have hspan_top : affineSpan ℝ C = ⊤ := by
      rw [eq_top_iff]; intro x _
      by_cases hxy : x = y₀
      · exact hxy ▸ subset_affineSpan ℝ C (interior_subset hy₀)
      · set ε := r / (2 * ‖x - y₀‖)
        have hε : 0 < ε := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
        have hy_C : y₀ + ε • (x - y₀) ∈ C := hball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hε.le, show ε * ‖x - y₀‖ = r / 2 by
              dsimp [ε]; field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)]]
          linarith)
        have hdir : x - y₀ ∈ (affineSpan ℝ C).direction := by
          have hv := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hy_C)
            (subset_affineSpan ℝ C (interior_subset hy₀))
          rw [vsub_eq_sub, add_sub_cancel_left] at hv
          simpa [inv_smul_smul₀ hε.ne'] using (affineSpan ℝ C).direction.smul_mem ε⁻¹ hv
        rw [← add_sub_cancel y₀ x, add_comm]
        exact AffineSubspace.vadd_mem_of_mem_direction hdir
          (subset_affineSpan ℝ C (interior_subset hy₀))
    rw [TauCeti.mem_intrinsicInterior_iff_eventually, hspan_top] at hA_intF
    exact hA_fr.2 (mem_interior_iff_mem_nhds.mpr (hA_intF.2.mono fun _ h ↦ h trivial))
  have htfae := (hC.isFace_tfae (Convex.minimalFace_nonempty C A)).out 1 3
  exact (htfae.mp hF_face).resolve_left hF_ne

end MinimalFaceBridge

/-! ### Shared polytope compactness, angle-midpoint, and 2-plane geometric helpers -/

section SharedPolytopeHelpers

/-- When `interior C` is nonempty in `E n`, `Convex.affineDim C = n`. -/
lemma affineDim_eq_of_nonempty_interior {n : ℕ} {C : Set (E n)}
    (hC_int : (interior C).Nonempty) : Convex.affineDim C = n := by
  obtain ⟨y₀, hy₀⟩ := hC_int
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy₀)
  have hsub : Metric.closedBall y₀ (r / 2) ⊆ C := fun x hx ↦
    hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith))
  have hge : n ≤ Convex.affineDim C := by
    have h1 := Convex.affineDim_mono hsub
    rwa [Convex.affineDim_closedBall_eq_finrank y₀ (half_pos hr), finrank_euclideanSpace_fin] at h1
  have hle : Convex.affineDim C ≤ n := by
    rw [Convex.affineDim_eq_finrank_direction_affineSpan]
    calc Module.finrank ℝ (affineSpan ℝ C).direction ≤ Module.finrank ℝ (E n) :=
        Submodule.finrank_le _
      _ = n := finrank_euclideanSpace_fin
  exact le_antisymm hle hge

/-- The `M * diam C` metric neighborhood `{X | infDist X C ≤ M * diam C}` of a compact
polyhedron `C` is bounded. -/
lemma isBounded_infDist_le {n : ℕ} {C : Set (E n)}
    (hC : Convex.IsCompactPolyhedron C) (M : ℝ) :
    Bornology.IsBounded {X : E n | Metric.infDist X C ≤ M * Metric.diam C} := by
  obtain ⟨x₀, hx₀⟩ := hC.nonempty
  refine (Metric.isBounded_iff_subset_closedBall x₀).mpr
    ⟨max (M * Metric.diam C) 0 + 1 + Metric.diam C, ?_⟩
  intro X hX
  have hlt : Metric.infDist X C < max (M * Metric.diam C) 0 + 1 := by
    have h1 : Metric.infDist X C ≤ max (M * Metric.diam C) 0 := hX.trans (le_max_left _ _)
    linarith
  obtain ⟨y, hyC, hdy⟩ := (Metric.infDist_lt_iff hC.nonempty).mp hlt
  have hdx : dist y x₀ ≤ Metric.diam C := Metric.dist_le_diam_of_mem hC.isCompact.isBounded hyC hx₀
  rw [Metric.mem_closedBall]
  linarith [dist_triangle X y x₀]

/-- Any set `C` is contained in `{X | infDist X C ≤ M * diam C}` for `0 ≤ M`. -/
lemma subset_infDist_le {n : ℕ} {C : Set (E n)} {M : ℝ} (hM : 0 ≤ M) :
    C ⊆ {X : E n | Metric.infDist X C ≤ M * Metric.diam C} := fun X hX ↦ by
  change Metric.infDist X C ≤ M * Metric.diam C
  rw [Metric.infDist_zero_of_mem hX]
  exact mul_nonneg hM Metric.diam_nonneg

private lemma angle_segments_midpoint_mem_interior {S : Set E2} (hS : Convex ℝ S)
    {rA rB t₁ t₂ : ℝ} (hne : rA ≠ rB) {Ept : E2} (hE1 : Ept 1 ≠ 0)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hsegA : ∀ t ∈ Icc (-t₁) t₁, !₂[rA, 0] + t • (Ept - !₂[rA, 0]) ∈ S)
    (hsegB : ∀ t ∈ Icc (-t₂) t₂, !₂[rB, 0] + t • (Ept - !₂[rB, 0]) ∈ S) :
    !₂[(rA + rB) / 2, 0] ∈ interior S := by
  set t₀ : ℝ := min (min t₁ t₂) (1 / 2)
  have ht₀ : 0 < t₀ := lt_min (lt_min ht₁ ht₂) (by norm_num)
  set t_fn : E2 → ℝ := fun X ↦ X 1 / Ept 1
  let P_fn : ℝ → ℝ := fun t ↦ rA + t * (Ept 0 - rA)
  let Q_fn : ℝ → ℝ := fun t ↦ rB + t * (Ept 0 - rB)
  set s_fn : E2 → ℝ := fun X ↦ (P_fn (t_fn X) - X 0) / (P_fn (t_fn X) - Q_fn (t_fn X))
  set M : E2 := !₂[(rA + rB) / 2, 0]
  have hM_t : t_fn M = 0 := by dsimp [t_fn, M]; rw [zero_div]
  have hPQ0 : P_fn (t_fn M) - Q_fn (t_fn M) = rA - rB := by
    simp only [hM_t, P_fn, Q_fn, zero_mul, add_zero]
  have hM_s : s_fn M = 1 / 2 := by
    dsimp [s_fn]
    rw [hPQ0]
    simp only [hM_t, P_fn, zero_mul, add_zero, M, Matrix.cons_val_zero]
    field_simp [sub_ne_zero.mpr hne]; ring
  have ht_cont : ContinuousAt t_fn M :=
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).continuousAt.div_const _).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hP_cont : ContinuousAt (fun X ↦ P_fn (t_fn X)) M :=
    continuousAt_const.add (ht_cont.mul continuousAt_const)
  have hQ_cont : ContinuousAt (fun X ↦ Q_fn (t_fn X)) M :=
    continuousAt_const.add (ht_cont.mul continuousAt_const)
  have hs_cont : ContinuousAt s_fn M := by
    have h0 : ContinuousAt (fun X : E2 ↦ X 0) M :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).continuousAt
    exact (hP_cont.sub h0).div (hP_cont.sub hQ_cont) (by rw [hPQ0]; exact sub_ne_zero.mpr hne)
  have hev : ∀ᶠ X in 𝓝 M, X ∈ S := by
    filter_upwards
      [hs_cont.eventually (Ioo_mem_nhds (show (0 : ℝ) < s_fn M by linarith [hM_s])
        (show s_fn M < 1 by linarith [hM_s])),
       ht_cont.eventually (Ioo_mem_nhds (show -t₀ < t_fn M by linarith [hM_t])
        (show t_fn M < t₀ by linarith [hM_t])),
       (hP_cont.sub hQ_cont).eventually_ne
         (by change P_fn (t_fn M) - Q_fn (t_fn M) ≠ 0; rw [hPQ0]; exact sub_ne_zero.mpr hne)] with
      X hs_mem ht_mem hden
    have hX_eq : X = (1 - s_fn X) • (!₂[rA, 0] + t_fn X • (Ept - !₂[rA, 0])) +
        s_fn X • (!₂[rB, 0] + t_fn X • (Ept - !₂[rB, 0])) := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero]
        dsimp [s_fn, P_fn, Q_fn] at hden ⊢
        field_simp [hden]; ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
        dsimp [t_fn]; field_simp [hE1]; ring
    rw [hX_eq]
    have ht1_mem : t_fn X ∈ Icc (-t₁) t₁ := by
      have hle : t₀ ≤ t₁ := (min_le_left _ _).trans (min_le_left _ _)
      exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
    have ht2_mem : t_fn X ∈ Icc (-t₂) t₂ := by
      have hle : t₀ ≤ t₂ := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
    exact hS (hsegA _ ht1_mem) (hsegB _ ht2_mem) (by linarith [hs_mem.2]) hs_mem.1.le (by ring)
  exact mem_interior_iff_mem_nhds.mpr hev

/-- Planar coordinate setup for `PlaneIso2D.ofUnitAndVec O e₁ (Ept - O)` on an exterior chord. -/
lemma planeIso_coord_exterior_line_setup {n : ℕ} {C : Set (E n)}
    (hC_closed : IsClosed C) {O A_star B_star Ept : E n} (hO : O ∉ C)
    (hchord : IsExteriorChord C O A_star B_star) (hAB : A_star ≠ B_star)
    (hEO_not : Ept - O ∉ Submodule.span ℝ {‖A_star - O‖⁻¹ • (A_star - O)}) :
    let e₁ := ‖A_star - O‖⁻¹ • (A_star - O)
    have he₁ : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hchord.ne_origin hC_closed hO).1))]
    let p := PlaneIso2D.ofUnitAndVec O e₁ (Ept - O) he₁ hEO_not
    let rA := dist O A_star
    let rB := dist O B_star
    0 < rB ∧ rB < rA ∧
    p.toFun !₂[rA, 0] = A_star ∧ p.toFun !₂[rB, 0] = B_star ∧
    p.coord A_star = !₂[rA, 0] ∧ p.coord B_star = !₂[rB, 0] ∧
    p.toFun (p.coord Ept) = Ept ∧ (p.coord Ept) 1 ≠ 0 := by
  intro e₁ he₁ p rA rB
  obtain ⟨hAO, hBO⟩ := hchord.ne_origin hC_closed hO
  obtain ⟨_, _, hB_seg, _⟩ := isExteriorChord_iff.mp hchord
  obtain ⟨u, hu, hBu⟩ := segment_eq_image ℝ O A_star ▸ hB_seg
  dsimp only at hBu
  have hu0 : u ≠ 0 := by rintro rfl; apply hBO; simpa using hBu.symm
  have hu1 : u ≠ 1 := by rintro rfl; apply hAB; simpa using hBu
  have hu_pos : 0 < u := lt_of_le_of_ne hu.1 hu0.symm
  have hu_lt1 : u < 1 := lt_of_le_of_ne hu.2 hu1
  have hBO_vec : B_star - O = u • (A_star - O) := by rw [← hBu]; module
  have hrA_norm : rA = ‖A_star - O‖ := by dsimp [rA]; rw [dist_eq_norm, norm_sub_rev]
  have hA_eq : A_star = O + rA • e₁ := by
    rw [hrA_norm, show e₁ = ‖A_star - O‖⁻¹ • (A_star - O) from rfl, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO)), one_smul, add_sub_cancel]
  have hrB_pos : 0 < rB := dist_pos.mpr hBO.symm
  have hrB_eq : rB = u * rA := by
    dsimp [rB, rA]
    rw [dist_eq_norm, norm_sub_rev, hBO_vec, norm_smul, Real.norm_of_nonneg hu_pos.le,
      dist_eq_norm, norm_sub_rev]
  have hrBA : rB < rA := by rw [hrB_eq]; nlinarith [dist_pos.mpr hAO.symm]
  have hB_eq : B_star = O + rB • e₁ := by
    rw [hrB_eq, mul_smul, show rA • e₁ = A_star - O by rw [hA_eq, add_sub_cancel_left],
      ← hBO_vec, add_sub_cancel]
  have hpA : p.toFun !₂[rA, 0] = A_star := by
    rw [← smul_unitDir_zero_pb rA, planeIso_toFun_smul_unitDir_zero_pb,
      PlaneIso2D.ofUnitAndVec_e₁]; exact hA_eq.symm
  have hpB : p.toFun !₂[rB, 0] = B_star := by
    rw [← smul_unitDir_zero_pb rB, planeIso_toFun_smul_unitDir_zero_pb,
      PlaneIso2D.ofUnitAndVec_e₁]; exact hB_eq.symm
  have hEp : Ept ∈ p.plane := by
    simpa [add_sub_cancel] using PlaneIso2D.add_mem_ofUnitAndVec_plane O e₁ (Ept - O) he₁ hEO_not
  have hpE : p.toFun (p.coord Ept) = Ept := (p.mem_plane_iff.mp hEp).symm
  have hE1 : (p.coord Ept) 1 ≠ 0 := fun h1 ↦ hEO_not (Submodule.mem_span_singleton.mpr
    ⟨(p.coord Ept) 0, by
      have h2 : p.toFun (p.coord Ept) - O = (p.coord Ept) 0 • p.e₁ + (p.coord Ept) 1 • p.e₂ := by
        rw [PlaneIso2D.toFun_def]; module
      rw [hpE, h1, zero_smul, add_zero, PlaneIso2D.ofUnitAndVec_e₁] at h2
      exact h2.symm⟩)
  exact ⟨hrB_pos, hrBA, hpA, hpB, by rw [← hpA, p.coord_toFun], by rw [← hpB, p.coord_toFun],
    hpE, hE1⟩

/-- Pulls back Lemma 28 across a `PlaneIso2D` embedding to `E n`. -/
lemma lemma_l9_bound_in_plane {n : ℕ} {O A_star B_star Ept : E n}
    (p : PlaneIso2D O) (hpA : p.toFun (p.coord A_star) = A_star)
    (hpB : p.toFun (p.coord B_star) = B_star) (hpE : p.toFun (p.coord Ept) = Ept)
    {rA rB : ℝ} (hrB : 0 < rB) (hrBA : rB < rA)
    (hxA : p.coord A_star = !₂[rA, 0]) (hxB : p.coord B_star = !₂[rB, 0])
    (hE1 : (p.coord Ept) 1 ≠ 0)
    (hθ_pos : 0 < InnerProductGeometry.angle (p.coord A_star - p.coord Ept)
      (p.coord B_star - p.coord Ept))
    (hθ_lt : InnerProductGeometry.angle (p.coord A_star - p.coord Ept)
      (p.coord B_star - p.coord Ept) < Real.pi / 2)
    (hcpp : ConcurrentPerpendiculars
      (AffineSubspace.mk' (p.coord Ept) (Submodule.span ℝ {p.coord A_star - p.coord Ept}))
      (AffineSubspace.mk' (p.coord Ept) (Submodule.span ℝ {p.coord B_star - p.coord Ept}))
      (AffineSubspace.mk' 0 (Submodule.span ℝ {p.coord A_star - 0}))
      (p.coord A_star) (p.coord B_star) 0) :
    let θ := InnerProductGeometry.angle (A_star - Ept) (B_star - Ept)
    0 < θ ∧ θ < Real.pi / 2 ∧ (2 * dist O A_star) / dist A_star B_star ≤ 1 + 1 / Real.sin θ := by
  set A₂ := p.coord A_star
  set B₂ := p.coord B_star
  set E₂ := p.coord Ept
  have hB_seg : B₂ ∈ segment ℝ 0 A₂ := by
    refine ⟨1 - rB / rA, rB / rA, sub_nonneg.mpr ((div_le_one (by linarith)).mpr hrBA.le),
      div_nonneg hrB.le (by linarith), by ring, ?_⟩
    rw [smul_zero, zero_add, hxA, hxB, ← smul_unitDir_zero_pb rA, ← smul_unitDir_zero_pb rB,
      smul_smul, div_mul_cancel₀ _ (by linarith)]
  have hBO : B₂ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun X : E2 ↦ X 0) h
    rw [hxB] at h0; simp only [PiLp.zero_apply, Matrix.cons_val_zero] at h0; linarith
  have hAB : A₂ ≠ B₂ := fun h ↦ by
    have h0 := congr_arg (fun X : E2 ↦ X 0) h
    rw [hxA, hxB] at h0; simp only [Matrix.cons_val_zero] at h0; linarith
  have hEA : E₂ ≠ A₂ := fun h ↦ by
    have h1 := congr_arg (fun X : E2 ↦ X 1) h
    rw [hxA] at h1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1; exact hE1 h1
  have hEB : E₂ ≠ B₂ := fun h ↦ by
    have h1 := congr_arg (fun X : E2 ↦ X 1) h
    rw [hxB] at h1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1; exact hE1 h1
  have hbound := lemma_l9_exterior_angle_bound hB_seg hBO hAB hEA hEB hθ_pos hθ_lt hcpp
  have hdistO : dist (0 : E2) A₂ = dist O A_star := by
    conv_rhs => rw [← p.toFun_zero, ← hpA]
    exact (p.dist_toFun 0 A₂).symm
  have hdistAB : dist A₂ B₂ = dist A_star B_star := by
    conv_rhs => rw [← hpA, ← hpB]
    exact (p.dist_toFun A₂ B₂).symm
  have hθ_eq : InnerProductGeometry.angle (A_star - Ept) (B_star - Ept) =
      InnerProductGeometry.angle (A₂ - E₂) (B₂ - E₂) := by
    conv_lhs => rw [← hpA, ← hpB, ← hpE]
    exact p.angle_toFun A₂ B₂ E₂
  rw [hdistO, hdistAB, ← hθ_eq] at hbound
  exact ⟨hθ_eq ▸ hθ_pos, hθ_eq ▸ hθ_lt, hbound⟩

/-- Derives a contradiction when `M * diam C < infDist O C` despite an angle sine lower bound
`c_sin ≤ sin θ` and the Lemma 28 chord bound. -/
lemma infDist_contradiction_of_angle_bound {n : ℕ} {C : Set (E n)}
    (hC : Convex.IsCompactPolyhedron C) {O A_star B_star : E n}
    (hA_C : A_star ∈ C) (hB_C : B_star ∈ C) (hAB : A_star ≠ B_star)
    {M c_sin : ℝ} (hc_sin_pos : 0 < c_sin) (hM_ge : (1 + 1 / c_sin) / 2 ≤ M)
    (hO_far : M * Metric.diam C < Metric.infDist O C)
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2)
    (hsin_ge : c_sin ≤ Real.sin θ)
    (hbound : (2 * dist O A_star) / dist A_star B_star ≤ 1 + 1 / Real.sin θ) : False := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hle_M : (2 * dist O A_star) / dist A_star B_star ≤ 2 * M := by
    have h1 : 1 / Real.sin θ ≤ 1 / c_sin := one_div_le_one_div_of_le hc_sin_pos hsin_ge
    linarith
  have hdAB_pos : 0 < dist A_star B_star := dist_pos.mpr hAB
  have hdO_le : dist O A_star ≤ M * dist A_star B_star := by
    have h1 := (div_le_iff₀ hdAB_pos).mp hle_M
    linarith
  have hdAB_diam : dist A_star B_star ≤ Metric.diam C :=
    Metric.dist_le_diam_of_mem hC.isCompact.isBounded hA_C hB_C
  have hM_nonneg : 0 ≤ M := by
    have : 0 < 1 + 1 / c_sin := by positivity
    linarith
  have hinf_le : Metric.infDist O C ≤ M * Metric.diam C :=
    (Metric.infDist_le_dist_of_mem hA_C).trans
      (hdO_le.trans (mul_le_mul_of_nonneg_left hdAB_diam hM_nonneg))
  linarith

end SharedPolytopeHelpers

/-! ### Proposition 29: Exterior local maximizers for far `O` -/

section Prop29ExteriorMax

private lemma pairCos_lt_one {n : ℕ} {L₁ L₂ : Submodule ℝ (E n)} (hinf : L₁ ⊓ L₂ = ⊥) :
    let S := {r : ℝ | ∃ u₁ u₂ : E n, u₁ ∈ L₁ ∧ u₂ ∈ L₂ ∧ ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ r = ⟪u₁, u₂⟫_ℝ}
    0 ≤ sSup S ∧ sSup S < 1 ∧
      ∀ u₁ u₂ : E n, u₁ ∈ L₁ → u₂ ∈ L₂ → ‖u₁‖ = 1 → ‖u₂‖ = 1 → ⟪u₁, u₂⟫_ℝ ≤ sSup S := by
  intro S
  have hbdd : BddAbove S := ⟨1, by
    rintro r ⟨u₁, u₂, _, _, hu₁, hu₂, rfl⟩
    calc ⟪u₁, u₂⟫_ℝ ≤ |⟪u₁, u₂⟫_ℝ| := le_abs_self _
      _ ≤ ‖u₁‖ * ‖u₂‖ := abs_real_inner_le_norm u₁ u₂
      _ = 1 := by rw [hu₁, hu₂, mul_one]⟩
  have hle_all : ∀ u₁ u₂ : E n, u₁ ∈ L₁ → u₂ ∈ L₂ → ‖u₁‖ = 1 → ‖u₂‖ = 1 → ⟪u₁, u₂⟫_ℝ ≤ sSup S :=
    fun u₁ u₂ h₁ h₂ hn₁ hn₂ ↦ le_csSup hbdd ⟨u₁, u₂, h₁, h₂, hn₁, hn₂, rfl⟩
  by_cases hne : S.Nonempty
  · have hnonneg : 0 ≤ sSup S := by
      rcases hne with ⟨r, u₁, u₂, h₁, h₂, hn₁, hn₂, rfl⟩
      have hneg_mem : -⟪u₁, u₂⟫_ℝ ∈ S :=
        ⟨-u₁, u₂, L₁.neg_mem h₁, h₂, by simpa using hn₁, hn₂, by rw [inner_neg_left]⟩
      have h1 := le_csSup hbdd ⟨u₁, u₂, h₁, h₂, hn₁, hn₂, rfl⟩
      have h2 := le_csSup hbdd hneg_mem
      linarith
    have hK : IsCompact ((Metric.sphere (0 : E n) 1 ∩ (L₁ : Set (E n))) ×ˢ
        (Metric.sphere (0 : E n) 1 ∩ (L₂ : Set (E n)))) := by
      refine IsCompact.prod ?_ ?_
      · exact (isCompact_sphere (0 : E n) 1).inter_right (Submodule.isClosed_of_finiteDimensional
        L₁)
      · exact (isCompact_sphere (0 : E n) 1).inter_right (Submodule.isClosed_of_finiteDimensional
        L₂)
    have hK_ne : ((Metric.sphere (0 : E n) 1 ∩ (L₁ : Set (E n))) ×ˢ
        (Metric.sphere (0 : E n) 1 ∩ (L₂ : Set (E n)))).Nonempty := by
      rcases hne with ⟨_, u₁, u₂, h₁, h₂, hn₁, hn₂, rfl⟩
      exact ⟨(u₁, u₂), ⟨mem_sphere_zero_iff_norm.mpr hn₁, h₁⟩,
        ⟨mem_sphere_zero_iff_norm.mpr hn₂, h₂⟩⟩
    have hcont : ContinuousOn (fun p : E n × E n ↦ ⟪p.1, p.2⟫_ℝ)
        ((Metric.sphere (0 : E n) 1 ∩ (L₁ : Set (E n))) ×ˢ
          (Metric.sphere (0 : E n) 1 ∩ (L₂ : Set (E n)))) :=
      (continuous_fst.inner continuous_snd).continuousOn
    obtain ⟨⟨u₁, u₂⟩, ⟨⟨hu₁_sp, hu₁_L⟩, ⟨hu₂_sp, hu₂_L⟩⟩, hmax⟩ := hK.exists_isMaxOn hK_ne hcont
    have hu₁_norm : ‖u₁‖ = 1 := mem_sphere_zero_iff_norm.mp hu₁_sp
    have hu₂_norm : ‖u₂‖ = 1 := mem_sphere_zero_iff_norm.mp hu₂_sp
    have hsup_le : sSup S ≤ ⟪u₁, u₂⟫_ℝ := csSup_le hne (by
      rintro r ⟨v₁, v₂, hv₁, hv₂, hvn₁, hvn₂, rfl⟩
      have hv_mem : (v₁, v₂) ∈ (Metric.sphere (0 : E n) 1 ∩ (L₁ : Set (E n))) ×ˢ
          (Metric.sphere (0 : E n) 1 ∩ (L₂ : Set (E n))) :=
        ⟨⟨mem_sphere_zero_iff_norm.mpr hvn₁, hv₁⟩,
          ⟨mem_sphere_zero_iff_norm.mpr hvn₂, hv₂⟩⟩
      exact hmax hv_mem)
    have hlt_one : ⟪u₁, u₂⟫_ℝ < 1 := by
      have hle1 : ⟪u₁, u₂⟫_ℝ ≤ 1 := by
        calc ⟪u₁, u₂⟫_ℝ ≤ |⟪u₁, u₂⟫_ℝ| := le_abs_self _
          _ ≤ ‖u₁‖ * ‖u₂‖ := abs_real_inner_le_norm u₁ u₂
          _ = 1 := by rw [hu₁_norm, hu₂_norm, mul_one]
      refine lt_of_le_of_ne hle1 fun heq ↦ ?_
      have hsq : ‖u₁ - u₂‖ ^ 2 = 0 := by
        have heq' : ⟪u₂, u₁⟫_ℝ = 1 := by rw [real_inner_comm, heq]
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁_norm, hu₂_norm, heq, heq']
        ring
      have hu_eq : u₁ = u₂ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      have hbot : u₁ ∈ L₁ ⊓ L₂ := ⟨hu₁_L, hu_eq ▸ hu₂_L⟩
      rw [hinf, Submodule.mem_bot] at hbot
      rw [hbot, norm_zero] at hu₁_norm
      norm_num at hu₁_norm
    exact ⟨hnonneg, lt_of_le_of_lt hsup_le hlt_one, hle_all⟩
  · have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp only [hS0, Real.sSup_empty] at hle_all ⊢
    exact ⟨le_rfl, zero_lt_one, hle_all⟩

/-- **Proposition 29** (`\label{p8}`, `kmn.tex`, lines 1177–1247):
for any convex polytope `C ⊂ ℝⁿ` with nonempty interior, there exists a bounded set `U`
(containing `C`) such that if `O ∉ U` and `[A*, B*]` is a local maximizer for the exterior chord
length `G`, then `convexPointDim C A* + convexPointDim C B* ≤ n - 1`. -/
theorem prop_polytope_exterior_far_pointDim_le {n : ℕ} {C : Set (E n)}
    (hC : Convex.IsCompactPolyhedron C) (hC_int : (interior C).Nonempty) :
    ∃ U : Set (E n), Bornology.IsBounded U ∧ C ⊆ U ∧
      ∀ O A_star B_star : E n, O ∉ U →
        IsExteriorChordLocalMax C O A_star B_star →
        convexPointDim C A_star + convexPointDim C B_star ≤ n - 1 := by
  have hpoly : Convex.IsPolytope C :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hC).2
  let pairCos : Submodule ℝ (E n) × Submodule ℝ (E n) → ℝ := fun p ↦
    sSup {r : ℝ | ∃ u₁ u₂ : E n, u₁ ∈ p.1 ∧ u₂ ∈ p.2 ∧ ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ r = ⟪u₁, u₂⟫_ℝ}
  let dirSet : Set (Submodule ℝ (E n)) :=
    (fun F : Set (E n) ↦ (affineSpan ℝ F).direction) '' {F : Set (E n) | Convex.IsFace C F}
  have hdir_fin : dirSet.Finite := hpoly.finite_faces.image _
  let pairSet : Set (Submodule ℝ (E n) × Submodule ℝ (E n)) :=
    {p ∈ dirSet ×ˢ dirSet | p.1 ⊓ p.2 = ⊥}
  have hpair_fin : pairSet.Finite := (hdir_fin.prod hdir_fin).subset fun _ h ↦ h.1
  let cSet : Set ℝ := insert 0 (pairCos '' pairSet)
  have hcSet_fin : cSet.Finite := (hpair_fin.image pairCos).insert 0
  have hcSet_ne : cSet.Nonempty := ⟨0, mem_insert 0 _⟩
  let c : ℝ := sSup cSet
  have hc_nonneg : 0 ≤ c := le_csSup hcSet_fin.bddAbove (mem_insert 0 _)
  have hc_lt_one : c < 1 := by
    have hc_mem : sSup cSet ∈ cSet := hcSet_fin.isCompact.sSup_mem hcSet_ne
    rcases hc_mem with heq | ⟨p, hp, heq⟩
    · rw [show c = sSup cSet from rfl, heq]; exact zero_lt_one
    · rw [show c = sSup cSet from rfl, ← heq]; exact (pairCos_lt_one hp.2).2.1
  have hc_bound : ∀ {F₁ F₂ : Set (E n)}, Convex.IsFace C F₁ → Convex.IsFace C F₂ →
      (affineSpan ℝ F₁).direction ⊓ (affineSpan ℝ F₂).direction = ⊥ →
      ∀ u₁ u₂ : E n, u₁ ∈ (affineSpan ℝ F₁).direction → u₂ ∈ (affineSpan ℝ F₂).direction →
        ‖u₁‖ = 1 → ‖u₂‖ = 1 → ⟪u₁, u₂⟫_ℝ ≤ c := by
    intro F₁ F₂ hF₁ hF₂ hinf u₁ u₂ hu₁ hu₂ hn₁ hn₂
    have hp_mem : ((affineSpan ℝ F₁).direction, (affineSpan ℝ F₂).direction) ∈ pairSet :=
      ⟨⟨⟨F₁, hF₁, rfl⟩, ⟨F₂, hF₂, rfl⟩⟩, hinf⟩
    have h1 := (pairCos_lt_one hinf).2.2 u₁ u₂ hu₁ hu₂ hn₁ hn₂
    have h2 : pairCos ((affineSpan ℝ F₁).direction, (affineSpan ℝ F₂).direction) ≤ c :=
      le_csSup hcSet_fin.bddAbove (mem_insert_of_mem 0 ⟨_, hp_mem, rfl⟩)
    exact h1.trans h2
  have hc_sq : 0 < 1 - c ^ 2 := by nlinarith
  set s_c : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_c_pos : 0 < s_c := Real.sqrt_pos.mpr hc_sq
  set M : ℝ := (1 + 1 / s_c) / 2
  have hM_nonneg : 0 ≤ M := by positivity
  let U : Set (E n) := {X : E n | Metric.infDist X C ≤ M * Metric.diam C}
  refine ⟨U, isBounded_infDist_le hC M, subset_infDist_le hM_nonneg,
    fun O A_star B_star hO_U hmax ↦ ?_⟩
  have hO : O ∉ C := fun hOC ↦ hO_U (subset_infDist_le hM_nonneg hOC)
  have hchord := (isExteriorChordLocalMax_iff.mp hmax).1
  obtain ⟨hA_fr, hB_fr, hB_seg, hseg_chord⟩ := isExteriorChord_iff.mp hchord
  have hA_C : A_star ∈ C := (hC.isClosed.frontier_eq ▸ hA_fr).1
  have hB_C : B_star ∈ C := (hC.isClosed.frontier_eq ▸ hB_fr).1
  by_cases hn2 : n ≤ 1
  · have hA_lt : convexPointDim C A_star < n := by
      have h1 := convexPointDim_le_finrank C A_star
      have hne := (convexPointDim_eq_finrank_iff_mem_interior hC.convex hA_C).not.mpr hA_fr.2
      omega
    have hB_lt : convexPointDim C B_star < n := by
      have h1 := convexPointDim_le_finrank C B_star
      have hne := (convexPointDim_eq_finrank_iff_mem_interior hC.convex hB_C).not.mpr hB_fr.2
      omega
    omega
  · have hle_n : convexPointDim C A_star + convexPointDim C B_star ≤ n :=
      prop_exterior_localMax_pointDim_le hC.isClosed hC.convex hC_int hO hmax
    by_contra hgt; push Not at hgt
    have heq_n : convexPointDim C A_star + convexPointDim C B_star = n := by omega
    obtain ⟨H₁, hdim₁, hH₁⟩ := exists_witness_convexPointDim hC.convex hA_C
    obtain ⟨H₂, hdim₂, hH₂⟩ := exists_witness_convexPointDim hC.convex hB_C
    have hH₁_eq : H₁ = affineSpan ℝ (Convex.minimalFace C A_star) :=
      (minimalFace_eq_inter_witness hC hA_C hdim₁ hH₁).1
    have hH₂_eq : H₂ = affineSpan ℝ (Convex.minimalFace C B_star) :=
      (minimalFace_eq_inter_witness hC hB_C hdim₂ hH₂).1
    have hAB : A_star ≠ B_star :=
      exterior_localMax_ne_endpoints hC.isClosed hC.convex hC_int hO hmax
    obtain ⟨hAO, hBO⟩ := hchord.ne_origin hC.isClosed hO
    obtain ⟨u, hu, hBu⟩ := segment_eq_image ℝ O A_star ▸ hB_seg
    dsimp only at hBu
    have hu0 : u ≠ 0 := by rintro rfl; apply hBO; simpa using hBu.symm
    have hu1 : u ≠ 1 := by rintro rfl; apply hAB; simpa using hBu
    have hu_pos : 0 < u := lt_of_le_of_ne hu.1 hu0.symm
    have hu_lt1 : u < 1 := lt_of_le_of_ne hu.2 hu1
    have hBA_vec : B_star - A_star = -(1 - u) • (A_star - O) := by rw [← hBu]; module
    have hparam : ∀ {r : ℝ}, O + r • (A_star - O) ∈ C → u ≤ r ∧ r ≤ 1 := fun {r} hrC ↦ by
      have hline : O + r • (A_star - O) ∈
          (AffineSubspace.mk' O (Submodule.span ℝ {A_star - O}) : Set (E n)) := by
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
        exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))
      have hmem := (Set.ext_iff.mp hseg_chord _).mp ⟨hline, hrC⟩
      rw [segment_eq_image] at hmem
      rcases hmem with ⟨w, hw, hw_eq⟩
      dsimp only at hw_eq
      have hvec : r • (A_star - O) = (1 - w + w * u) • (A_star - O) := by
        have h1 := congr_arg (· - O) hw_eq
        rw [add_sub_cancel_left] at h1
        rw [← h1, ← hBu]; module
      have hdiff0 : (r - (1 - w + w * u)) • (A_star - O) = 0 := by rw [sub_smul, hvec, sub_self]
      have heq := sub_eq_zero.mp ((smul_eq_zero.mp hdiff0).resolve_right (sub_ne_zero.mpr hAO))
      exact ⟨by nlinarith [hw.1, hw.2], by nlinarith [hw.1, hw.2]⟩
    have hB_not_H₁ : B_star ∉ H₁ := fun hBH₁ ↦ by
      have hv : B_star - A_star ∈ H₁.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hBH₁ hH₁.mem_subspace
      obtain ⟨t, ht, hseg⟩ := hH₁.exists_segment hv
      set s := min t (1 / 2)
      have hs : 0 < s := lt_min ht (by norm_num)
      have hA'_C : O + (1 + s * (1 - u)) • (A_star - O) ∈ C := by
        rw [show O + (1 + s * (1 - u)) • (A_star - O) = A_star + (-s) • (B_star - A_star) by
          rw [hBA_vec]; module]
        exact hseg (-s) ⟨by linarith [min_le_left t (1 / 2)], by linarith⟩
      nlinarith [(hparam hA'_C).2, sub_pos.mpr hu_lt1]
    have hA_not_H₂ : A_star ∉ H₂ := fun hAH₂ ↦ by
      have hv : A_star - B_star ∈ H₂.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hAH₂ hH₂.mem_subspace
      obtain ⟨t, ht, hseg⟩ := hH₂.exists_segment hv
      set s := min t (u / (2 * (1 - u)))
      have hs : 0 < s := lt_min ht (div_pos hu_pos (mul_pos two_pos (sub_pos.mpr hu_lt1)))
      have hB'_C : O + (u - s * (1 - u)) • (A_star - O) ∈ C := by
        rw [show O + (u - s * (1 - u)) • (A_star - O) = B_star + (-s) • (A_star - B_star) by
          rw [show A_star - B_star = (1 - u) • (A_star - O) by rw [← hBu]; module, ← hBu]; module]
        exact hseg (-s) ⟨by linarith [min_le_left t (u / (2 * (1 - u)))], by linarith⟩
      nlinarith [(hparam hB'_C).1, sub_pos.mpr hu_lt1]
    have hinf_bot : H₁.direction ⊓ H₂.direction = ⊥ := by
      rw [eq_bot_iff]; intro h ⟨hh₁, hh₂⟩
      by_contra hh_ne
      set e₁ : E n := ‖A_star - O‖⁻¹ • (A_star - O)
      have he₁ : ‖e₁‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO))]
      have hh_not : h ∉ Submodule.span ℝ {e₁} := fun hmem ↦ by
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
        have ht0 : t ≠ 0 := by rintro rfl; exact hh_ne (by simpa using ht.symm)
        have hAO_dir : A_star - O ∈ H₁.direction := by
          have h1 : A_star - O = (‖A_star - O‖ / t) • h := by
            rw [← ht, smul_smul, show ‖A_star - O‖ / t * t = ‖A_star - O‖ by field_simp [ht0],
              smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO)), one_smul]
          exact h1 ▸ H₁.direction.smul_mem _ hh₁
        exact hB_not_H₁ (by
          rw [eq_add_of_sub_eq hBA_vec]
          exact AffineSubspace.vadd_mem_of_mem_direction (H₁.direction.smul_mem _ hAO_dir)
            hH₁.mem_subspace)
      set rA := dist O A_star
      set rB := dist O B_star
      have hrA_norm : rA = ‖A_star - O‖ := by dsimp [rA]; rw [dist_eq_norm, norm_sub_rev]
      have hA_eq : A_star = O + rA • e₁ := by
        rw [hrA_norm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO)),
          one_smul, add_sub_cancel]
      have hBO_vec : B_star - O = u • (A_star - O) := by rw [← hBu]; module
      have hrB_eq : rB = u * rA := by
        dsimp [rB, rA]
        rw [dist_eq_norm, norm_sub_rev, hBO_vec, norm_smul, Real.norm_of_nonneg hu_pos.le,
          dist_eq_norm, norm_sub_rev]
      have hrBA : rB < rA := by rw [hrB_eq]; nlinarith [dist_pos.mpr hAO.symm]
      have hB_eq : B_star = O + rB • e₁ := by
        rw [hrB_eq, mul_smul, show rA • e₁ = A_star - O by rw [hA_eq, add_sub_cancel_left],
          ← hBO_vec, add_sub_cancel]
      set p := PlaneIso2D.ofUnitAndVec O e₁ h he₁ hh_not
      set v := p.coord (O + h)
      have hp_smul : ∀ r : ℝ, p.toFun !₂[r, 0] = O + r • e₁ := fun r ↦ by
        rw [← smul_unitDir_zero_pb r, planeIso_toFun_smul_unitDir_zero_pb,
          PlaneIso2D.ofUnitAndVec_e₁]
      have hpA : p.toFun !₂[rA, 0] = A_star := (hp_smul rA).trans hA_eq.symm
      have hpB : p.toFun !₂[rB, 0] = B_star := (hp_smul rB).trans hB_eq.symm
      have hxA : p.coord A_star = !₂[rA, 0] := by rw [← hpA, p.coord_toFun]
      have hxB : p.coord B_star = !₂[rB, 0] := by rw [← hpB, p.coord_toFun]
      have hpv : p.toFun v = O + h :=
        (p.mem_plane_iff.mp (PlaneIso2D.add_mem_ofUnitAndVec_plane O e₁ h he₁ hh_not)).symm
      have hv_ne : v ≠ 0 := fun h0 ↦ hh_ne (add_left_cancel (by
        simpa [h0, p.toFun_zero] using hpv.symm : O + h = O + 0))
      have hv1 : v 1 ≠ 0 := fun h1 ↦ hh_not (Submodule.mem_span_singleton.mpr ⟨v 0, by
        have h2 : p.toFun v - O = v 0 • p.e₁ + v 1 • p.e₂ := by rw [PlaneIso2D.toFun_def]; module
        rw [hpv, add_sub_cancel_left, h1, zero_smul, add_zero, PlaneIso2D.ofUnitAndVec_e₁] at h2
        exact h2.symm⟩)
      obtain ⟨t₁, ht₁, hseg₁⟩ := hH₁.exists_segment hh₁
      obtain ⟨t₂, ht₂, hseg₂⟩ := hH₂.exists_segment hh₂
      set C₂ := p.toFun ⁻¹' C
      have hsegA2 : ∀ t ∈ Icc (-t₁) t₁, !₂[rA, 0] + t • v ∈ C₂ := fun t ht ↦ by
        change p.toFun (!₂[rA, 0] + t • v) ∈ C
        have hadd : p.toFun (!₂[rA, 0] + t • v) = p.toFun !₂[rA, 0] + t • (p.toFun v - O) := by
          simp only [PlaneIso2D.toFun_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; module
        rw [hadd, hpA, hpv, add_sub_cancel_left]; exact hseg₁ t ht
      have hsegB2 : ∀ t ∈ Icc (-t₂) t₂, !₂[rB, 0] + t • v ∈ C₂ := fun t ht ↦ by
        change p.toFun (!₂[rB, 0] + t • v) ∈ C
        have hadd : p.toFun (!₂[rB, 0] + t • v) = p.toFun !₂[rB, 0] + t • (p.toFun v - O) := by
          simp only [PlaneIso2D.toFun_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; module
        rw [hadd, hpB, hpv, add_sub_cancel_left]; exact hseg₂ t ht
      have hM_int : !₂[(rA + rB) / 2, 0] ∈ interior C₂ :=
        trapezoid_midpoint_mem_interior (p.preimage_convex hC.convex) hrBA.ne' hv1 ht₁ ht₂
          hsegA2 hsegB2
      have hM_seg : !₂[(rA + rB) / 2, 0] ∈ segment ℝ (p.coord A_star) (p.coord B_star) := by
        rw [hxA, hxB]; refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext i; fin_cases i <;> [ (simp; ring) ; simp ]
      obtain ⟨h0_not, _, h0_dom, hfar, hnear, hmax₂⟩ :=
        p.isExteriorChordLocalMax_transfer_of_plane_meet hC.isClosed hC.convex hO hmax hAB
          (PlaneIso2D.ofUnitAndVec_e₁ O e₁ h he₁ hh_not) ⟨_, hM_seg, hM_int⟩
      exact exterior_segments_no_localMax h0_not hrBA h0_dom (hfar.trans hxA) (hnear.trans hxB)
        ⟨_, (by rw [← hxA, ← hxB]; exact hM_seg), hM_int⟩ hv_ne ht₁ ht₂ hsegA2 hsegB2 hmax₂
    have hsup_top : H₁.direction ⊔ H₂.direction = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq H₁.direction H₂.direction
      rw [hdim₁, hdim₂, hinf_bot, finrank_bot, add_zero] at hsum
      rw [hsum, heq_n, finrank_euclideanSpace_fin]
    have hmem_sup : B_star - A_star ∈ H₁.direction ⊔ H₂.direction := hsup_top ▸ Submodule.mem_top
    obtain ⟨h', hh', h'', hh'', hsum_BA⟩ := Submodule.mem_sup.mp hmem_sup
    set Ept : E n := A_star + h'
    have hE_subA : Ept - A_star = h' := by dsimp [Ept]; abel
    have hE_subB : Ept - B_star = -h'' := by
      dsimp [Ept]; rw [show A_star + h' - B_star = h' - (B_star - A_star) by abel, ← hsum_BA]; abel
    have hEA : Ept ≠ A_star := fun h0 ↦ hA_not_H₂ (by
      have hh'0 : h' = 0 := by rw [← hE_subA, h0, sub_self]
      rw [hh'0, zero_add] at hsum_BA
      have hAB_mem : A_star - B_star ∈ H₂.direction := by
        rw [← neg_sub B_star A_star, ← hsum_BA]; exact H₂.direction.neg_mem hh''
      rw [← add_sub_cancel B_star A_star, add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction hAB_mem hH₂.mem_subspace)
    have hEB : Ept ≠ B_star := fun h0 ↦ hB_not_H₁ (by
      have hh''0 : h'' = 0 := by rw [← neg_eq_zero, ← hE_subB, h0, sub_self]
      rw [hh''0, add_zero] at hsum_BA
      rw [← add_sub_cancel A_star B_star, add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction (hsum_BA ▸ hh') hH₁.mem_subspace)
    have hEO_not : Ept - O ∉ Submodule.span ℝ {‖A_star - O‖⁻¹ • (A_star - O)} := fun hmem ↦ by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
      have hEA_vec : Ept - A_star = (t * ‖A_star - O‖⁻¹ - 1) • (A_star - O) := by
        rw [show Ept - A_star = (Ept - O) - (A_star - O) by abel, ← ht, smul_smul, sub_smul,
          one_smul]
      have hcoeff : t * ‖A_star - O‖⁻¹ - 1 ≠ 0 := fun h0 ↦ hEA (sub_eq_zero.mp (by
        rw [hEA_vec, h0, zero_smul]))
      have hBA_dir : B_star - A_star ∈ H₁.direction := by
        have hAO_dir : A_star - O ∈ H₁.direction := by
          have h1 : A_star - O = (t * ‖A_star - O‖⁻¹ - 1)⁻¹ • (Ept - A_star) := by
            rw [hEA_vec, inv_smul_smul₀ hcoeff]
          exact h1 ▸ H₁.direction.smul_mem _ (hE_subA ▸ hh')
        exact hBA_vec ▸ H₁.direction.smul_mem _ hAO_dir
      exact hB_not_H₁ (by
        rw [← add_sub_cancel A_star B_star, add_comm]
        exact AffineSubspace.vadd_mem_of_mem_direction hBA_dir hH₁.mem_subspace)
    obtain ⟨hrB_pos, hrBA, hpA, hpB, hxA, hxB, hpE, hE1⟩ :=
      planeIso_coord_exterior_line_setup hC.isClosed hO hchord hAB hEO_not
    set e₁ : E n := ‖A_star - O‖⁻¹ • (A_star - O)
    have he₁ : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO))]
    set p := PlaneIso2D.ofUnitAndVec O e₁ (Ept - O) he₁ hEO_not
    set rA := dist O A_star
    set rB := dist O B_star
    set C₂ := p.toFun ⁻¹' C
    set A₂ := p.coord A_star
    set B₂ := p.coord B_star
    set E₂ := p.coord Ept
    obtain ⟨t₁, ht₁, hseg₁⟩ := hH₁.exists_segment (hE_subA ▸ hh')
    obtain ⟨t₂, ht₂, hseg₂⟩ := hH₂.exists_segment (hE_subB ▸ H₂.direction.neg_mem hh'')
    have hsegA2 : ∀ t ∈ Icc (-t₁) t₁, !₂[rA, 0] + t • (E₂ - !₂[rA, 0]) ∈ C₂ := fun t ht ↦ by
      change p.toFun (!₂[rA, 0] + t • (E₂ - !₂[rA, 0])) ∈ C
      have hadd : p.toFun (!₂[rA, 0] + t • (E₂ - !₂[rA, 0])) =
          p.toFun !₂[rA, 0] + t • (p.toFun E₂ - p.toFun !₂[rA, 0]) := by
        simp only [PlaneIso2D.toFun_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]; module
      rw [hadd, hpA, hpE]; exact hseg₁ t ht
    have hsegB2 : ∀ t ∈ Icc (-t₂) t₂, !₂[rB, 0] + t • (E₂ - !₂[rB, 0]) ∈ C₂ := fun t ht ↦ by
      change p.toFun (!₂[rB, 0] + t • (E₂ - !₂[rB, 0])) ∈ C
      have hadd : p.toFun (!₂[rB, 0] + t • (E₂ - !₂[rB, 0])) =
          p.toFun !₂[rB, 0] + t • (p.toFun E₂ - p.toFun !₂[rB, 0]) := by
        simp only [PlaneIso2D.toFun_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]; module
      rw [hadd, hpB, hpE]; exact hseg₂ t ht
    have hM_int : !₂[(rA + rB) / 2, 0] ∈ interior C₂ :=
      angle_segments_midpoint_mem_interior (p.preimage_convex hC.convex) hrBA.ne' hE1 ht₁ ht₂
        hsegA2 hsegB2
    have hM_seg : !₂[(rA + rB) / 2, 0] ∈ segment ℝ A₂ B₂ := by
      rw [hxA, hxB]; refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; fin_cases i <;> [ (simp; ring) ; simp ]
    obtain ⟨h0_not, _, h0_dom, hfar, hnear, hmax₂⟩ :=
      p.isExteriorChordLocalMax_transfer_of_plane_meet hC.isClosed hC.convex hO hmax hAB
        (PlaneIso2D.ofUnitAndVec_e₁ O e₁ (Ept - O) he₁ hEO_not) ⟨_, hM_seg, hM_int⟩
    obtain ⟨hθ₂_pos, hθ₂_lt, hcpp₂⟩ := exterior_angle_localMax_cpp h0_not hrB_pos hrBA h0_dom
      (hfar.trans hxA) (hnear.trans hxB) ⟨_, (by rw [← hxA, ← hxB]; exact hM_seg), hM_int⟩
      hE1 ht₁ ht₂ hsegA2 hsegB2 hmax₂
    have hcpp' : ConcurrentPerpendiculars
        (AffineSubspace.mk' E₂ (Submodule.span ℝ {A₂ - E₂}))
        (AffineSubspace.mk' E₂ (Submodule.span ℝ {B₂ - E₂}))
        (AffineSubspace.mk' 0 (Submodule.span ℝ {A₂ - 0})) A₂ B₂ 0 := by
      simpa [← hxA, ← hxB] using hcpp₂
    obtain ⟨hθ_pos, hθ_lt, hbound⟩ := lemma_l9_bound_in_plane p
      (by change p.toFun A₂ = A_star; rw [hxA]; exact hpA)
      (by change p.toFun B₂ = B_star; rw [hxB]; exact hpB)
      hpE hrB_pos hrBA hxA hxB hE1
      (by simpa [← hxA, ← hxB] using hθ₂_pos)
      (by simpa [← hxA, ← hxB] using hθ₂_lt) hcpp'
    set u₁ : E n := ‖A_star - Ept‖⁻¹ • (A_star - Ept)
    set u₂ : E n := ‖B_star - Ept‖⁻¹ • (B_star - Ept)
    have hu₁_norm : ‖u₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hEA.symm))]
    have hu₂_norm : ‖u₂‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hEB.symm))]
    have hu₁_dir : u₁ ∈ (affineSpan ℝ (Convex.minimalFace C A_star)).direction := by
      rw [← hH₁_eq]
      exact H₁.direction.smul_mem _ (by rw [← neg_sub, hE_subA]; exact H₁.direction.neg_mem hh')
    have hu₂_dir : u₂ ∈ (affineSpan ℝ (Convex.minimalFace C B_star)).direction := by
      rw [← hH₂_eq]
      exact H₂.direction.smul_mem _ (by rw [← neg_sub, hE_subB, neg_neg]; exact hh'')
    have hinf_faces : (affineSpan ℝ (Convex.minimalFace C A_star)).direction ⊓
        (affineSpan ℝ (Convex.minimalFace C B_star)).direction = ⊥ := by
      rw [← hH₁_eq, ← hH₂_eq]; exact hinf_bot
    have hcos_eq : Real.cos (InnerProductGeometry.angle (A_star - Ept) (B_star - Ept)) =
        ⟪u₁, u₂⟫_ℝ := by
      have hcs := InnerProductGeometry.cos_angle_mul_norm_mul_norm (A_star - Ept) (B_star - Ept)
      have hn1 : 0 < ‖A_star - Ept‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEA.symm)
      have hn2 : 0 < ‖B_star - Ept‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEB.symm)
      have h1 : ⟪u₁, u₂⟫_ℝ = ‖A_star - Ept‖⁻¹ * ‖B_star - Ept‖⁻¹ *
          ⟪A_star - Ept, B_star - Ept⟫_ℝ := by
        dsimp [u₁, u₂]; rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
      rw [h1, ← hcs]; field_simp [hn1.ne', hn2.ne']
    have hcos_le : Real.cos (InnerProductGeometry.angle (A_star - Ept) (B_star - Ept)) ≤ c := by
      rw [hcos_eq]
      exact hc_bound (Convex.isFace_minimalFace hpoly hA_C) (Convex.isFace_minimalFace hpoly hB_C)
        hinf_faces u₁ u₂ hu₁_dir hu₂_dir hu₁_norm hu₂_norm
    have hcos_nonneg : 0 ≤ Real.cos (InnerProductGeometry.angle (A_star - Ept) (B_star - Ept)) :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩).le
    have hsin_ge : s_c ≤ Real.sin (InnerProductGeometry.angle (A_star - Ept) (B_star - Ept)) := by
      have hsin_nn : 0 ≤ Real.sin (InnerProductGeometry.angle (A_star - Ept) (B_star - Ept)) :=
        (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])).le
      rw [← sq_le_sq₀ hs_c_pos.le hsin_nn]
      have hsc : Real.cos (InnerProductGeometry.angle (A_star - Ept) (B_star - Ept)) ^ 2 +
          Real.sin (InnerProductGeometry.angle (A_star - Ept) (B_star - Ept)) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq _
      rw [Real.sq_sqrt hc_sq.le]
      nlinarith
    exact infDist_contradiction_of_angle_bound hC hA_C hB_C hAB hs_c_pos le_rfl
      (lt_of_not_ge hO_U) hθ_pos hθ_lt hsin_ge hbound

/-- **Corollary to Proposition 29** (`\label{p8}`, `kmn.tex`, lines 1183–1184):
for any convex polygon `C ⊂ ℝ²` with nonempty interior, when `O` lies outside a bounded
neighborhood `U ⊇ C`, at least one endpoint of every exterior local maximizer `[A*, B*]` is a
vertex (`C.extremePoints ℝ`). -/
theorem cor_polygon_exterior_far_vertex {C : Set E2}
    (hC : Convex.IsCompactPolyhedron C) (hC_int : (interior C).Nonempty) :
    ∃ U : Set E2, Bornology.IsBounded U ∧ C ⊆ U ∧
      ∀ O A_star B_star : E2, O ∉ U →
        IsExteriorChordLocalMax C O A_star B_star →
        A_star ∈ C.extremePoints ℝ ∨ B_star ∈ C.extremePoints ℝ := by
  obtain ⟨U, hU_bdd, hCU, hdim⟩ := prop_polytope_exterior_far_pointDim_le hC hC_int
  refine ⟨U, hU_bdd, hCU, fun O A_star B_star hO_U hmax ↦ ?_⟩
  have hle := hdim O A_star B_star hO_U hmax
  have hchord := (isExteriorChordLocalMax_iff.mp hmax).1
  have hA_C : A_star ∈ C := (hC.isClosed.frontier_eq ▸ (isExteriorChord_iff.mp hchord).1).1
  have hB_C : B_star ∈ C := (hC.isClosed.frontier_eq ▸ (isExteriorChord_iff.mp hchord).2.1).1
  rcases Nat.eq_zero_or_pos (convexPointDim C A_star) with h0 | hpos
  · exact Or.inl ((convexPointDim_eq_zero_iff_mem_extremePoints hC.convex hA_C).mp h0)
  · have hB0 : convexPointDim C B_star = 0 := by omega
    exact Or.inr ((convexPointDim_eq_zero_iff_mem_extremePoints hC.convex hB_C).mp hB0)

end Prop29ExteriorMax

end Papers.arxiv_2506_07252
