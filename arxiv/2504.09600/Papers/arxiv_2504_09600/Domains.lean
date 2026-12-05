module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis,
"Uniqueness for Some Mixed Problems of Nonlinear Elastostatics", arXiv:2504.09600 (v1),
https://arxiv.org/abs/2504.09600. Original paper copyright (c) 2025 Phoebus Rosakis,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv-2504.09600/README.md.
-/

public import Papers.arxiv_2504_09600.Defs

import Mathlib.Analysis.Normed.Module.Connected
import Papers.arxiv_2504_09600.Domains.DilatedApprox
import Papers.arxiv_2504_09600.Domains.PolarGaussGreen
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Reference Domains for Mixed Elastostatic Boundary-Value Problems

This module constructs concrete reference domains equipped with displacement/traction boundary
partitions in $\mathbb{R}^N$ and proves their piecewise-$C^1$ Gauss--Green admissibility and origin
partition properties:

1. Pure-displacement closed Euclidean balls $\overline{B}(x_0, r)$ with $\mathcal{D} = \partial B$
   and $\mathcal{L} = \emptyset$.
2. Spherical shells $\{x \in \mathbb{R}^N \mid r_1 \le \|x - x_0\| \le r_2\}$ with outer Dirichlet
   boundary $\mathcal{D} = \partial B(x_0, r_2)$ and inner traction boundary
   $\mathcal{L} = \partial B(x_0, r_1)$, satisfying the origin partition condition when centered at
   the origin.
3. Spherical shells with inner Dirichlet boundary $\mathcal{D} = \partial B(x_0, r_1)$ and outer
   traction boundary $\mathcal{L} = \partial B(x_0, r_2)$, violating the origin partition condition
   when centered at the origin.

## Main declarations

- `Papers.«arxiv-2504.09600».closedBallPureRegion`,
  `Papers.«arxiv-2504.09600».isAdmissibleMixedRegion_closedBallPureRegion`,
  `Papers.«arxiv-2504.09600».starConvex_closedBallPureRegion`,
  `Papers.«arxiv-2504.09600».isOriginPartitioned_closedBallPureRegion`: pure-displacement closed
  ball, its
  Gauss--Green admissibility, star-shapedness about its center, and origin partition property.
- `Papers.«arxiv-2504.09600».shellRegionSet`, `Papers.«arxiv-2504.09600».shellNormal`,
  `Papers.«arxiv-2504.09600».shellOutwardRegion`,
  `Papers.«arxiv-2504.09600».isAdmissibleMixedRegion_shellOutwardRegion`,
  `Papers.«arxiv-2504.09600».isOriginPartitioned_shellOutwardRegion`: spherical shell with outer
  Dirichlet and
  inner traction boundary, its Gauss--Green admissibility in dimension $N \ge 2$, and satisfaction
  of the origin partition condition when $x_0 = 0$.
- `Papers.«arxiv-2504.09600».shellInwardRegion`,
`Papers.«arxiv-2504.09600».isAdmissibleMixedRegion_shellInwardRegion`,
  `Papers.«arxiv-2504.09600».not_isOriginPartitioned_shellInwardRegion`: spherical shell with inner
  Dirichlet
  and outer traction boundary, its Gauss--Green admissibility in dimension $N \ge 2$, and failure
  of the origin partition condition when $x_0 = 0$.

## Source correspondence

Corresponds to `UniquenessMixed.tex`:
- Section 3 (`\label{s3}`), `\label{t3}`, `\label{coo}`:
`Papers.«arxiv-2504.09600».closedBallPureRegion`,
  `Papers.«arxiv-2504.09600».isAdmissibleMixedRegion_closedBallPureRegion`,
  `Papers.«arxiv-2504.09600».starConvex_closedBallPureRegion`,
  `Papers.«arxiv-2504.09600».isOriginPartitioned_closedBallPureRegion`.
- Section 6.2 (`\label{61}`): `Papers.«arxiv-2504.09600».shellRegionSet`,
`Papers.«arxiv-2504.09600».shellNormal`,
  `Papers.«arxiv-2504.09600».shellOutwardRegion`,
  `Papers.«arxiv-2504.09600».isAdmissibleMixedRegion_shellOutwardRegion`,
  `Papers.«arxiv-2504.09600».isOriginPartitioned_shellOutwardRegion`.
- Section 6.4 (`\label{63}`): `Papers.«arxiv-2504.09600».shellInwardRegion`,
  `Papers.«arxiv-2504.09600».isAdmissibleMixedRegion_shellInwardRegion`,
  `Papers.«arxiv-2504.09600».not_isOriginPartitioned_shellInwardRegion`.
-/

public section

namespace Papers.arxiv_2504_09600

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

/-! ### Pure-Displacement Closed Euclidean Ball -/

/-- Closed Euclidean ball $\overline{B}(x_0, r) \subseteq \mathbb{R}^N$ equipped with pure
displacement boundary $\mathcal{D} = \partial B(x_0, r)$, empty traction boundary
$\mathcal{L} = \emptyset$, and radial outward normal $\|x - x_0\|^{-1}(x - x_0)$. -/
noncomputable def closedBallPureRegion {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    MixedBoundaryRegion N where
  region := Metric.closedBall x₀ r
  dirichletPart := Metric.sphere x₀ r
  tractionPart := ∅
  outwardNormal := fun x ↦ ‖x - x₀‖⁻¹ • (x - x₀)

theorem closedBallPureRegion_def {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    closedBallPureRegion x₀ r =
      ⟨Metric.closedBall x₀ r, Metric.sphere x₀ r, ∅, fun x ↦ ‖x - x₀‖⁻¹ • (x - x₀)⟩ := by rfl

@[simp, grind =]
theorem closedBallPureRegion_region {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    (closedBallPureRegion x₀ r).region = Metric.closedBall x₀ r := by rfl

@[simp, grind =]
theorem closedBallPureRegion_dirichletPart {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    (closedBallPureRegion x₀ r).dirichletPart = Metric.sphere x₀ r := by rfl

@[simp, grind =]
theorem closedBallPureRegion_tractionPart {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    (closedBallPureRegion x₀ r).tractionPart = ∅ := by rfl

@[simp, grind =]
theorem closedBallPureRegion_outwardNormal {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    (closedBallPureRegion x₀ r).outwardNormal = fun x ↦ ‖x - x₀‖⁻¹ • (x - x₀) := by rfl

@[simp, grind =]
theorem closedBallPureRegion_outwardNormal_apply {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    (closedBallPureRegion x₀ r).outwardNormal x = ‖x - x₀‖⁻¹ • (x - x₀) := by rfl

private lemma isRegularBoundaryPt_closedBallPureRegion {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.sphere x₀ r) :
    (closedBallPureRegion x₀ r).IsRegularBoundaryPt x := by
  have hnorm : ‖x - x₀‖ = r := mem_sphere_iff_norm.mp hx
  refine MixedBoundaryRegion.isRegularBoundaryPt_iff.mpr
    ⟨univ, univ_mem, fun y ↦ ‖y - x₀‖ ^ 2 - r ^ 2, ?_, ?_, by simp [hnorm], ?_, ?_⟩
  · exact (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub
      contDiff_const).contDiffOn
  · intro y _
    rw [closedBallPureRegion_region, mem_closedBall_iff_norm, sub_nonpos,
      sq_le_sq₀ (norm_nonneg _) hr.le]
  · rw [gradient_ball_rho, smul_ne_zero_iff]
    exact ⟨two_ne_zero, fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith⟩
  · rw [closedBallPureRegion_outwardNormal_apply, gradient_ball_rho, norm_smul,
      Real.norm_of_nonneg zero_le_two, hnorm, mul_inv, smul_smul]
    congr 1; field_simp [hr.ne']

/-- The pure-displacement closed ball $\overline{B}(x_0, r) \subseteq \mathbb{R}^N$ ($N \ge 1$,
$r > 0$) is a piecewise-$C^1$ Gauss--Green admissible mixed boundary region. -/
theorem isAdmissibleMixedRegion_closedBallPureRegion {N : ℕ} (hN : 1 ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    (closedBallPureRegion x₀ r).IsAdmissibleMixedRegion := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  let R := closedBallPureRegion x₀ r
  have hint : interior R.region = ball x₀ r := by
    rw [closedBallPureRegion_region, interior_closedBall x₀ hr.ne']
  have hfr : frontier R.region = sphere x₀ r := by
    rw [closedBallPureRegion_region, frontier_closedBall x₀ hr.ne']
  have hfr_int : frontier (interior R.region) = frontier R.region := by
    rw [hint, hfr, frontier_ball x₀ hr.ne']
  have hreg_all : ∀ x ∈ frontier R.region, R.IsRegularBoundaryPt x := fun x hx ↦
    isRegularBoundaryPt_closedBallPureRegion x₀ hr (hfr ▸ hx)
  have hvol_fr : volume (frontier R.region) = 0 := hfr ▸ Measure.addHaar_sphere volume x₀ r
  let D_ball : GaussGreenBundle N :=
    ⟨ball x₀ r, frontier (ball x₀ r), volume, R.surfaceMeasure, R.outwardNormal⟩
  have hmeas_ν : Measurable R.outwardNormal := by
    rw [closedBallPureRegion_outwardNormal]
    exact (measurable_id.sub measurable_const).norm.inv.smul (measurable_id.sub measurable_const)
  have hD_ball : IsGaussGreenBoundaryDomain (interior R.region) D_ball := by
    have hbd_eq :
        (μHE[N - 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict (sphere x₀ r) =
          R.surfaceMeasure := by
      rw [R.surfaceMeasure_def, hfr]
    have hgb := isGaussGreenBoundaryDomain_ball hN x₀ hr
    rw [hint]
    simpa only [D_ball, hbd_eq, R, closedBallPureRegion_outwardNormal] using hgb
  have hcpt_ball : IsCompact R.region :=
    closedBallPureRegion_region x₀ r ▸ isCompact_closedBall x₀ r
  refine MixedBoundaryRegion.isAdmissibleMixedRegion_iff.mpr
    ⟨hN, hcpt_ball, hint ▸ nonempty_ball.mpr hr,
      hint ▸ (convex_ball x₀ r).isConnected (nonempty_ball.mpr hr),
      by rw [hint, closedBallPureRegion_region]; exact closure_ball x₀ hr.ne',
      MixedBoundaryRegion.uniqueDiffOn_of_frontier_regular R hreg_all, hvol_fr,
      by rw [closedBallPureRegion_dirichletPart, closedBallPureRegion_tractionPart, union_empty,
          hfr],
      by rw [closedBallPureRegion_tractionPart]; exact disjoint_empty _,
      by rw [closedBallPureRegion_dirichletPart]; exact isClosed_sphere.measurableSet,
      by rw [closedBallPureRegion_dirichletPart, closedBallPureRegion_tractionPart, closure_empty,
          sdiff_empty]; exact sphere_nonempty_of_one_le hN x₀ hr,
      (isGaussGreenBoundaryDomain_iff.mp hD_ball).2.2.2.1, hmeas_ν, ?_, ?_, ?_⟩
  · rw [R.surfaceMeasure_def]
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    refine ⟨Or.inl ?_, hreg_all x hx⟩
    rwa [closedBallPureRegion_dirichletPart, closedBallPureRegion_tractionPart, closure_empty,
      sdiff_empty, ← hfr]
  · intro x hx
    refine subset_closure ⟨?_, isRegularBoundaryPt_closedBallPureRegion x₀ hr
      (closedBallPureRegion_dirichletPart x₀ r ▸ hx)⟩
    rwa [closedBallPureRegion_tractionPart, closure_empty, sdiff_empty]
  · intro V hV_cont hV_diff ⟨C, hC⟩
    let c : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
    have hc_pos : ∀ k, 0 < c k := fun k ↦ by
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      dsimp only [c]; linarith [(div_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr hk]
    have hc_lt1 : ∀ k, c k < 1 := fun k ↦ by
      dsimp only [c]; linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    have hc_tend : Tendsto c atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h0
      simpa only [sub_zero] using h1
    refine divergence_of_dilated_approx hcpt_ball hcpt_ball subset_rfl isOpen_interior subset_rfl
      hfr_int hvol_fr hD_ball hV_cont hV_diff
      (fun x hx ↦ (hC x hx).trans (le_max_left C 0)) x₀ c hc_pos
      (fun k ↦ (hc_lt1 k).le.trans one_le_two) hc_tend fun k x hx ↦ ?_
    rw [closedBallPureRegion_region, mem_closedBall_iff_norm] at hx
    have hmem_int : x₀ + c k • (x - x₀) ∈ interior R.region := by
      rw [hint, mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hc_pos k).le]
      nlinarith [hc_lt1 k, hc_pos k, norm_nonneg (x - x₀)]
    exact ⟨hmem_int, interior_subset hmem_int⟩

/-- The closed Euclidean ball $\overline{B}(x_0, r)$ is star-shaped with respect to its center
$x_0$. -/
theorem starConvex_closedBallPureRegion {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    StarConvex ℝ x₀ (closedBallPureRegion x₀ r).region := by
  rw [closedBallPureRegion_region]
  rcases le_or_gt 0 r with hr | hr
  · exact (convex_closedBall x₀ r).starConvex (mem_closedBall_self hr)
  · rw [closedBall_eq_empty.mpr hr]
    exact starConvex_empty x₀

/-- The origin-centered pure-displacement closed ball $\overline{B}(0, r)$ ($r \ge 0$) satisfies
the origin partition condition. -/
theorem isOriginPartitioned_closedBallPureRegion {N : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (closedBallPureRegion (0 : EuclideanSpace ℝ (Fin N)) r).IsOriginPartitioned := by
  rw [MixedBoundaryRegion.isOriginPartitioned_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [closedBallPureRegion_dirichletPart, mem_sphere_zero_iff_norm] at hx
    rw [closedBallPureRegion_outwardNormal_apply, sub_zero, inner_smul_right,
      real_inner_self_eq_norm_sq, hx]
    exact mul_nonneg (inv_nonneg.mpr hr) (sq_nonneg r)
  · rw [closedBallPureRegion_tractionPart] at hx
    exact False.elim (notMem_empty x hx)

/-! ### Concentric Spherical Shells -/

/-- Closed spherical shell $\{x \in \mathbb{R}^N \mid r_1 \le \|x - x_0\| \le r_2\}$ centered at
$x_0$ with inner radius $r_1$ and outer radius $r_2$. -/
noncomputable def shellRegionSet {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {x | r₁ ≤ ‖x - x₀‖ ∧ ‖x - x₀‖ ≤ r₂}

theorem shellRegionSet_def {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    shellRegionSet x₀ r₁ r₂ = {x | r₁ ≤ ‖x - x₀‖ ∧ ‖x - x₀‖ ≤ r₂} := by rfl

@[simp, grind =]
theorem mem_shellRegionSet_iff {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)} {r₁ r₂ : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ shellRegionSet x₀ r₁ r₂ ↔ r₁ ≤ ‖x - x₀‖ ∧ ‖x - x₀‖ ≤ r₂ := by rfl

/-- Piecewise-radial outward unit normal vector field for the spherical shell
`shellRegionSet x₀ r₁ r₂`: inward radial $-\|x - x_0\|^{-1}(x - x_0)$ on the inner half
$\|x - x_0\| < (r_1 + r_2)/2$ and outward radial $+\|x - x_0\|^{-1}(x - x_0)$ on the outer half
$\|x - x_0\| \ge (r_1 + r_2)/2$. -/
noncomputable def shellNormal {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  if ‖x - x₀‖ < (r₁ + r₂) / 2 then -(‖x - x₀‖⁻¹ • (x - x₀)) else ‖x - x₀‖⁻¹ • (x - x₀)

theorem shellNormal_def {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    shellNormal x₀ r₁ r₂ = fun x ↦
      if ‖x - x₀‖ < (r₁ + r₂) / 2 then -(‖x - x₀‖⁻¹ • (x - x₀)) else ‖x - x₀‖⁻¹ • (x - x₀) := by
  rfl

@[simp, grind =]
theorem shellNormal_apply {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    shellNormal x₀ r₁ r₂ x =
      if ‖x - x₀‖ < (r₁ + r₂) / 2 then -(‖x - x₀‖⁻¹ • (x - x₀)) else ‖x - x₀‖⁻¹ • (x - x₀) := by
  rfl

/-- Spherical shell $\{x \in \mathbb{R}^N \mid r_1 \le \|x - x_0\| \le r_2\}$ with outer Dirichlet
boundary $\mathcal{D} = \partial B(x_0, r_2)$ and inner traction boundary
$\mathcal{L} = \partial B(x_0, r_1)$. -/
noncomputable def shellOutwardRegion {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    MixedBoundaryRegion N where
  region := shellRegionSet x₀ r₁ r₂
  dirichletPart := Metric.sphere x₀ r₂
  tractionPart := Metric.sphere x₀ r₁
  outwardNormal := shellNormal x₀ r₁ r₂

theorem shellOutwardRegion_def {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    shellOutwardRegion x₀ r₁ r₂ =
      ⟨shellRegionSet x₀ r₁ r₂, Metric.sphere x₀ r₂, Metric.sphere x₀ r₁,
        shellNormal x₀ r₁ r₂⟩ := by rfl

@[simp, grind =]
theorem shellOutwardRegion_region {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    (shellOutwardRegion x₀ r₁ r₂).region = shellRegionSet x₀ r₁ r₂ := by rfl

@[simp, grind =]
theorem shellOutwardRegion_dirichletPart {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    (shellOutwardRegion x₀ r₁ r₂).dirichletPart = Metric.sphere x₀ r₂ := by rfl

@[simp, grind =]
theorem shellOutwardRegion_tractionPart {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    (shellOutwardRegion x₀ r₁ r₂).tractionPart = Metric.sphere x₀ r₁ := by rfl

@[simp, grind =]
theorem shellOutwardRegion_outwardNormal {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    (shellOutwardRegion x₀ r₁ r₂).outwardNormal = shellNormal x₀ r₁ r₂ := by rfl

@[simp, grind =]
theorem shellOutwardRegion_outwardNormal_apply {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    (shellOutwardRegion x₀ r₁ r₂).outwardNormal x = shellNormal x₀ r₁ r₂ x := by rfl

/-- Spherical shell $\{x \in \mathbb{R}^N \mid r_1 \le \|x - x_0\| \le r_2\}$ with inner Dirichlet
boundary $\mathcal{D} = \partial B(x_0, r_1)$ and outer traction boundary
$\mathcal{L} = \partial B(x_0, r_2)$. -/
noncomputable def shellInwardRegion {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    MixedBoundaryRegion N where
  region := shellRegionSet x₀ r₁ r₂
  dirichletPart := Metric.sphere x₀ r₁
  tractionPart := Metric.sphere x₀ r₂
  outwardNormal := shellNormal x₀ r₁ r₂

theorem shellInwardRegion_def {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    shellInwardRegion x₀ r₁ r₂ =
      ⟨shellRegionSet x₀ r₁ r₂, Metric.sphere x₀ r₁, Metric.sphere x₀ r₂,
        shellNormal x₀ r₁ r₂⟩ := by rfl

@[simp, grind =]
theorem shellInwardRegion_region {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    (shellInwardRegion x₀ r₁ r₂).region = shellRegionSet x₀ r₁ r₂ := by rfl

@[simp, grind =]
theorem shellInwardRegion_dirichletPart {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    (shellInwardRegion x₀ r₁ r₂).dirichletPart = Metric.sphere x₀ r₁ := by rfl

@[simp, grind =]
theorem shellInwardRegion_tractionPart {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    (shellInwardRegion x₀ r₁ r₂).tractionPart = Metric.sphere x₀ r₂ := by rfl

@[simp, grind =]
theorem shellInwardRegion_outwardNormal {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    (shellInwardRegion x₀ r₁ r₂).outwardNormal = shellNormal x₀ r₁ r₂ := by rfl

@[simp, grind =]
theorem shellInwardRegion_outwardNormal_apply {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    (shellInwardRegion x₀ r₁ r₂).outwardNormal x = shellNormal x₀ r₁ r₂ x := by rfl

/-! ### Shared Shell Topology, Regularity, and Gauss--Green Theory -/

section ShellTheory

private lemma shellRegionSet_eq_closedBall_diff_ball {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    shellRegionSet x₀ r₁ r₂ = closedBall x₀ r₂ \ ball x₀ r₁ := by
  ext x
  simp only [mem_shellRegionSet_iff, Set.mem_sdiff, mem_closedBall_iff_norm, mem_ball_iff_norm,
    not_lt]
  exact and_comm

private lemma isCompact_shellRegionSet {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    IsCompact (shellRegionSet x₀ r₁ r₂) := by
  rw [shellRegionSet_eq_closedBall_diff_ball]
  exact (isCompact_closedBall x₀ r₂).diff isOpen_ball

private lemma isOpen_openShell {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin N) | r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < r₂} :=
  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

private lemma interior_shellRegionSet {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    interior (shellRegionSet x₀ r₁ r₂) = {x | r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < r₂} := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  refine Subset.antisymm (fun x hx ↦ ?_)
    (interior_maximal (fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩) (isOpen_openShell x₀ r₁ r₂))
  have hx_mem : x ∈ shellRegionSet x₀ r₁ r₂ := interior_subset hx
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hne1 : ‖x - x₀‖ ≠ r₁ := fun heq ↦ by
    let u : EuclideanSpace ℝ (Fin N) := r₁⁻¹ • (x - x₀)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₁.le), heq, inv_mul_cancel₀ hr₁.ne']
    let eps : ℝ := min (δ / 2) (r₁ / 2)
    have heps : 0 < eps := lt_min (half_pos hδ_pos) (half_pos hr₁)
    let y : EuclideanSpace ℝ (Fin N) := x - eps • u
    have hy_ball : y ∈ ball x δ := by
      rw [mem_ball_iff_norm, show y - x = -(eps • u) by simp [y], norm_neg, norm_smul,
        Real.norm_of_nonneg heps.le, hu, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hy_sub : y - x₀ = (r₁ - eps) • u := by
      calc (x - eps • u) - x₀ = (x - x₀) - eps • u := by abel
        _ = r₁ • u - eps • u := by
            rw [show x - x₀ = r₁ • u by simp [u, smul_smul, mul_inv_cancel₀ hr₁.ne']]
        _ = (r₁ - eps) • u := (sub_smul r₁ eps u).symm
    have hnorm_y : ‖y - x₀‖ = r₁ - eps := by
      rw [hy_sub, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (by linarith [min_le_right (δ / 2) (r₁ / 2)])]
    linarith [(hball hy_ball).1, hnorm_y]
  have hne2 : ‖x - x₀‖ ≠ r₂ := fun heq ↦ by
    let u : EuclideanSpace ℝ (Fin N) := r₂⁻¹ • (x - x₀)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₂.le), heq, inv_mul_cancel₀ hr₂.ne']
    let eps : ℝ := δ / 2
    have heps : 0 < eps := half_pos hδ_pos
    let y : EuclideanSpace ℝ (Fin N) := x + eps • u
    have hy_ball : y ∈ ball x δ := by
      rw [mem_ball_iff_norm, show y - x = eps • u by simp [y], norm_smul,
        Real.norm_of_nonneg heps.le, hu, mul_one]
      exact half_lt_self hδ_pos
    have hy_sub : y - x₀ = (r₂ + eps) • u := by
      calc (x + eps • u) - x₀ = (x - x₀) + eps • u := by abel
        _ = r₂ • u + eps • u := by
            rw [show x - x₀ = r₂ • u by simp [u, smul_smul, mul_inv_cancel₀ hr₂.ne']]
        _ = (r₂ + eps) • u := (add_smul r₂ eps u).symm
    have hnorm_y : ‖y - x₀‖ = r₂ + eps := by
      rw [hy_sub, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith [(hball hy_ball).2, hnorm_y]
  exact ⟨lt_of_le_of_ne hx_mem.1 hne1.symm, lt_of_le_of_ne hx_mem.2 hne2⟩

private lemma closure_openShell {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    closure {x : EuclideanSpace ℝ (Fin N) | r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < r₂} =
      shellRegionSet x₀ r₁ r₂ := by
  have hclosed : IsClosed (shellRegionSet x₀ r₁ r₂) := (isCompact_shellRegionSet x₀ r₁ r₂).isClosed
  refine Subset.antisymm (closure_minimal (fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩) hclosed) fun x hx ↦ ?_
  by_cases hlt1 : r₁ < ‖x - x₀‖
  · by_cases hlt2 : ‖x - x₀‖ < r₂
    · exact subset_closure ⟨hlt1, hlt2⟩
    · have heq2 : ‖x - x₀‖ = r₂ := le_antisymm hx.2 (not_lt.mp hlt2)
      have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
      refine mem_closure_iff_seq_limit.mpr
        ⟨fun k ↦ x₀ + (1 - (r₂ - r₁) / (2 * r₂ * ((k : ℝ) + 2))) • (x - x₀), fun k ↦ ?_, ?_⟩
      · have hd : 0 < (r₂ - r₁) / (2 * r₂ * ((k : ℝ) + 2)) :=
          div_pos (sub_pos.mpr hr₁₂) (by positivity)
        have hd_lt : (r₂ - r₁) / (2 * r₂ * ((k : ℝ) + 2)) < (r₂ - r₁) / (2 * r₂) :=
          div_lt_div_of_pos_left (sub_pos.mpr hr₁₂) (by positivity)
            (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
        have hs_pos : 0 < 1 - (r₂ - r₁) / (2 * r₂ * ((k : ℝ) + 2)) := by
          have : (r₂ - r₁) / (2 * r₂) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          linarith
        have hnorm_dil : ‖(x₀ + (1 - (r₂ - r₁) / (2 * r₂ * ((k : ℝ) + 2))) • (x - x₀)) - x₀‖ =
            (1 - (r₂ - r₁) / (2 * r₂ * ((k : ℝ) + 2))) * r₂ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le, heq2]
        have hmul_lt : ((r₂ - r₁) / (2 * r₂ * ((k : ℝ) + 2))) * r₂ < (r₂ - r₁) / 2 := by
          calc ((r₂ - r₁) / (2 * r₂ * ((k : ℝ) + 2))) * r₂
              < ((r₂ - r₁) / (2 * r₂)) * r₂ := mul_lt_mul_of_pos_right hd_lt hr₂
            _ = (r₂ - r₁) / 2 := by field_simp [hr₂.ne']
        exact ⟨by nlinarith, by nlinarith [mul_pos hd hr₂]⟩
      · have h0 : Tendsto (fun k : ℕ ↦ (r₂ - r₁) / (2 * r₂ * ((k : ℝ) + 2))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Tendsto.const_mul_atTop (by positivity)
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have hs : Tendsto (fun k : ℕ ↦ 1 - (r₂ - r₁) / (2 * r₂ * ((k : ℝ) + 2))) atTop (𝓝 1) := by
          have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - (r₂ - r₁) / (2 * r₂ * ((k : ℝ) + 2)))
              atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h0
          simpa only [sub_zero] using h1
        have hlim : Tendsto
            (fun k : ℕ ↦ x₀ + (1 - (r₂ - r₁) / (2 * r₂ * ((k : ℝ) + 2))) • (x - x₀))
            atTop (𝓝 (x₀ + (1 : ℝ) • (x - x₀))) :=
          tendsto_const_nhds.add (hs.smul_const (x - x₀))
        simpa only [one_smul, add_sub_cancel] using hlim
  · have heq1 : ‖x - x₀‖ = r₁ := le_antisymm (not_lt.mp hlt1) hx.1
    refine mem_closure_iff_seq_limit.mpr
      ⟨fun k ↦ x₀ + (1 + (r₂ - r₁) / (2 * r₁ * ((k : ℝ) + 2))) • (x - x₀), fun k ↦ ?_, ?_⟩
    · have hd : 0 < (r₂ - r₁) / (2 * r₁ * ((k : ℝ) + 2)) :=
        div_pos (sub_pos.mpr hr₁₂) (by positivity)
      have hd_lt : (r₂ - r₁) / (2 * r₁ * ((k : ℝ) + 2)) < (r₂ - r₁) / (2 * r₁) :=
        div_lt_div_of_pos_left (sub_pos.mpr hr₁₂) (by positivity)
          (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      have hnorm_dil : ‖(x₀ + (1 + (r₂ - r₁) / (2 * r₁ * ((k : ℝ) + 2))) • (x - x₀)) - x₀‖ =
          (1 + (r₂ - r₁) / (2 * r₁ * ((k : ℝ) + 2))) * r₁ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), heq1]
      have hmul_lt : ((r₂ - r₁) / (2 * r₁ * ((k : ℝ) + 2))) * r₁ < (r₂ - r₁) / 2 := by
        calc ((r₂ - r₁) / (2 * r₁ * ((k : ℝ) + 2))) * r₁
            < ((r₂ - r₁) / (2 * r₁)) * r₁ := mul_lt_mul_of_pos_right hd_lt hr₁
          _ = (r₂ - r₁) / 2 := by field_simp [hr₁.ne']
      exact ⟨by nlinarith [mul_pos hd hr₁], by nlinarith⟩
    · have h0 : Tendsto (fun k : ℕ ↦ (r₂ - r₁) / (2 * r₁ * ((k : ℝ) + 2))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.const_mul_atTop (by positivity)
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hs : Tendsto (fun k : ℕ ↦ 1 + (r₂ - r₁) / (2 * r₁ * ((k : ℝ) + 2))) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (r₂ - r₁) / (2 * r₁ * ((k : ℝ) + 2)))
            atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add h0
        simpa only [add_zero] using h1
      have hlim : Tendsto
          (fun k : ℕ ↦ x₀ + (1 + (r₂ - r₁) / (2 * r₁ * ((k : ℝ) + 2))) • (x - x₀))
          atTop (𝓝 (x₀ + (1 : ℝ) • (x - x₀))) :=
        tendsto_const_nhds.add (hs.smul_const (x - x₀))
      simpa only [one_smul, add_sub_cancel] using hlim

private lemma frontier_shellRegionSet {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    frontier (shellRegionSet x₀ r₁ r₂) = sphere x₀ r₁ ∪ sphere x₀ r₂ := by
  rw [frontier, (isCompact_shellRegionSet x₀ r₁ r₂).isClosed.closure_eq,
    interior_shellRegionSet x₀ hr₁ hr₁₂]
  ext x
  simp only [Set.mem_sdiff, mem_union, mem_sphere_iff_norm]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    by_cases heq1 : ‖x - x₀‖ = r₁
    · exact Or.inl heq1
    · exact Or.inr (le_antisymm h2
        (not_lt.mp fun hlt2 ↦ hnot ⟨lt_of_le_of_ne h1 (Ne.symm heq1), hlt2⟩))
  · rintro (h1 | h2)
    · exact ⟨⟨h1.ge, h1.le.trans hr₁₂.le⟩, fun h ↦ h1.not_gt h.1⟩
    · exact ⟨⟨hr₁₂.le.trans h2.ge, h2.le⟩, fun h ↦ h2.not_lt h.2⟩

private lemma frontier_openShell_eq {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    frontier {x : EuclideanSpace ℝ (Fin N) | r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < r₂} =
      frontier (shellRegionSet x₀ r₁ r₂) := by
  have h1 : frontier {x : EuclideanSpace ℝ (Fin N) | r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < r₂} =
      closure {x : EuclideanSpace ℝ (Fin N) | r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < r₂} \
        interior {x : EuclideanSpace ℝ (Fin N) | r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < r₂} := rfl
  have h2 : frontier (shellRegionSet x₀ r₁ r₂) =
      closure (shellRegionSet x₀ r₁ r₂) \ interior (shellRegionSet x₀ r₁ r₂) := rfl
  rw [h1, h2, closure_openShell x₀ hr₁ hr₁₂, (isOpen_openShell x₀ r₁ r₂).interior_eq,
    ← interior_shellRegionSet x₀ hr₁ hr₁₂,
    (isCompact_shellRegionSet x₀ r₁ r₂).isClosed.closure_eq]

private lemma isConnected_openShell {N : ℕ} (hN : 2 ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    IsConnected {x : EuclideanSpace ℝ (Fin N) | r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < r₂} := by
  let E := EuclideanSpace ℝ (Fin N)
  have hrank : 1 < Module.rank ℝ E := one_lt_rank_euclideanSpace_of_two_le hN
  have hconn_prod : IsConnected (Ioo r₁ r₂ ×ˢ sphere (0 : E) 1) :=
    (isConnected_Ioo hr₁₂).prod (isConnected_sphere hrank 0 zero_le_one)
  let Φ : ℝ × E → E := fun p ↦ x₀ + p.1 • p.2
  have himg : Φ '' (Ioo r₁ r₂ ×ˢ sphere (0 : E) 1) = {x : E | r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < r₂} := by
    ext x
    simp only [mem_image, mem_prod, mem_Ioo, mem_sphere_zero_iff_norm, mem_ofPred_eq, Φ]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨t, u⟩, ⟨⟨ht1, ht2⟩, hu⟩, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hr₁.trans ht1).le, hu, mul_one]
      exact ⟨ht1, ht2⟩
    · rintro ⟨hx1, hx2⟩
      have hn_pos : 0 < ‖x - x₀‖ := hr₁.trans hx1
      refine ⟨(‖x - x₀‖, ‖x - x₀‖⁻¹ • (x - x₀)), ⟨⟨hx1, hx2⟩, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_cancel₀ hn_pos.ne']
      · simp [smul_smul, mul_inv_cancel₀ hn_pos.ne']
  rw [← himg]
  exact hconn_prod.image Φ (continuous_const.add (continuous_fst.smul continuous_snd)).continuousOn

private lemma shellNormal_eq_on_inner {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ sphere x₀ r₁) :
    shellNormal x₀ r₁ r₂ x = -(‖x - x₀‖⁻¹ • (x - x₀)) := by
  have hnorm : ‖x - x₀‖ = r₁ := mem_sphere_iff_norm.mp hx
  rw [shellNormal_apply, ite_eq_left (by linarith)]

private lemma shellNormal_eq_on_outer {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ sphere x₀ r₂) :
    shellNormal x₀ r₁ r₂ x = ‖x - x₀‖⁻¹ • (x - x₀) := by
  have hnorm : ‖x - x₀‖ = r₂ := mem_sphere_iff_norm.mp hx
  rw [shellNormal_apply, ite_eq_right (by linarith)]

private lemma measurable_shellNormal {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) :
    Measurable (shellNormal x₀ r₁ r₂) := by
  rw [shellNormal_def]
  have hS : MeasurableSet {x : EuclideanSpace ℝ (Fin N) | ‖x - x₀‖ < (r₁ + r₂) / 2} :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖⁻¹ • (x - x₀)) :=
    (measurable_id.sub measurable_const).norm.inv.smul (measurable_id.sub measurable_const)
  exact Measurable.ite hS hm.neg hm

private lemma isRegularBoundaryPt_shell {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {R : MixedBoundaryRegion N} (hR_reg : R.region = shellRegionSet x₀ r₁ r₂)
    (hR_norm : R.outwardNormal = shellNormal x₀ r₁ r₂)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ sphere x₀ r₁ ∪ sphere x₀ r₂) :
    R.IsRegularBoundaryPt x := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  let ρ : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ (‖y - x₀‖ ^ 2 - r₁ ^ 2) * (‖y - x₀‖ ^ 2 - r₂ ^ 2)
  have hρ_cd : ContDiffOn ℝ 1 ρ univ :=
    ((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const).mul
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const)).contDiffOn
  have hρ_sub : ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin N))), y ∈ R.region ↔ ρ y ≤ 0 := by
    intro y _
    rw [hR_reg, mem_shellRegionSet_iff]
    dsimp only [ρ]
    refine ⟨fun ⟨h1, h2⟩ ↦ mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (pow_le_pow_left₀ hr₁.le h1 2))
      (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) h2 2)), fun hle ↦ ?_⟩
    rcases mul_nonpos_iff.mp hle with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨(sq_le_sq₀ hr₁.le (norm_nonneg _)).mp (sub_nonneg.mp ha),
        (sq_le_sq₀ (norm_nonneg _) hr₂.le).mp (sub_nonpos.mp hb)⟩
    · linarith [(sq_le_sq₀ (norm_nonneg _) hr₁.le).mp (sub_nonpos.mp ha),
        (sq_le_sq₀ hr₂.le (norm_nonneg _)).mp (sub_nonneg.mp hb)]
  have hc_pos : 0 < 2 * (r₂ ^ 2 - r₁ ^ 2) :=
    mul_pos zero_lt_two (sub_pos.mpr (pow_lt_pow_left₀ hr₁₂ hr₁.le two_ne_zero))
  have hsub_ne : r₂ ^ 2 - r₁ ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_pow_left₀ hr₁₂ hr₁.le two_ne_zero)).ne'
  rcases hx with hx1 | hx2
  · have hnorm : ‖x - x₀‖ = r₁ := mem_sphere_iff_norm.mp hx1
    have hcoeff : 2 * (2 * ‖x - x₀‖ ^ 2 - (r₁ ^ 2 + r₂ ^ 2)) = -(2 * (r₂ ^ 2 - r₁ ^ 2)) := by
      rw [hnorm]; ring
    refine MixedBoundaryRegion.isRegularBoundaryPt_iff.mpr
      ⟨univ, univ_mem, ρ, hρ_cd, hρ_sub, by simp [ρ, hnorm], ?_, ?_⟩
    · rw [gradient_shell_rho, hcoeff, neg_smul, neg_ne_zero, smul_ne_zero_iff]
      exact ⟨hc_pos.ne', fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith⟩
    · rw [hR_norm, shellNormal_eq_on_inner x₀ hr₁₂ hx1, gradient_shell_rho, hcoeff, neg_smul,
        norm_neg, norm_smul, Real.norm_of_nonneg hc_pos.le, hnorm, smul_neg, smul_smul]
      congr 2; field_simp [hc_pos.ne', hr₁.ne', hsub_ne]
  · have hnorm : ‖x - x₀‖ = r₂ := mem_sphere_iff_norm.mp hx2
    have hcoeff : 2 * (2 * ‖x - x₀‖ ^ 2 - (r₁ ^ 2 + r₂ ^ 2)) = 2 * (r₂ ^ 2 - r₁ ^ 2) := by
      rw [hnorm]; ring
    refine MixedBoundaryRegion.isRegularBoundaryPt_iff.mpr
      ⟨univ, univ_mem, ρ, hρ_cd, hρ_sub, by simp [ρ, hnorm], ?_, ?_⟩
    · rw [gradient_shell_rho, hcoeff, smul_ne_zero_iff]
      exact ⟨hc_pos.ne', fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith⟩
    · rw [hR_norm, shellNormal_eq_on_outer x₀ hr₁₂ hx2, gradient_shell_rho, hcoeff,
        norm_smul, Real.norm_of_nonneg hc_pos.le, hnorm, smul_smul]
      congr 1; field_simp [hc_pos.ne', hr₂.ne', hsub_ne]

private lemma divergence_theorem_shell {N : ℕ} (hN : 1 ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {R : MixedBoundaryRegion N} (hR_reg : R.region = shellRegionSet x₀ r₁ r₂)
    (hR_norm : R.outwardNormal = shellNormal x₀ r₁ r₂)
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hV_cont : ContinuousOn V R.region) (hV_diff : ContDiffOn ℝ 1 V (interior R.region))
    (hV_bdd : ∃ C : ℝ, ∀ x ∈ interior R.region, ‖fderivDivergence V x‖ ≤ C) :
    IntegrableOn (fderivDivergence V) R.region volume ∧
    IntegrableOn (fun x ↦ ⟪V x, R.outwardNormal x⟫_ℝ) (frontier R.region) R.surfaceMeasure ∧
    ∫ x in R.region, fderivDivergence V x =
      ∫ x in frontier R.region, ⟪V x, R.outwardNormal x⟫_ℝ ∂R.surfaceMeasure := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  let Ω := shellRegionSet x₀ r₁ r₂
  let Ω_open := {x : EuclideanSpace ℝ (Fin N) | r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < r₂}
  have hΩ_open_isOpen : IsOpen Ω_open := isOpen_openShell x₀ r₁ r₂
  have hint_eq : interior R.region = Ω_open := hR_reg ▸ interior_shellRegionSet x₀ hr₁ hr₁₂
  have hfr_int : frontier (interior Ω) = frontier Ω := by
    simpa only [Ω, interior_shellRegionSet x₀ hr₁ hr₁₂] using frontier_openShell_eq x₀ hr₁ hr₁₂
  have hvol_fr : volume (frontier Ω) = 0 := by
    rw [frontier_shellRegionSet x₀ hr₁ hr₁₂]
    exact measure_union_null (Measure.addHaar_sphere volume x₀ r₁)
      (Measure.addHaar_sphere volume x₀ r₂)
  let σ := (μHE[N - 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict (frontier (interior Ω))
  let D : GaussGreenBundle N := ⟨interior Ω, frontier (interior Ω), volume, σ, shellNormal x₀ r₁ r₂⟩
  have hD : IsGaussGreenBoundaryDomain (interior Ω) D := by
    have hgb := isGaussGreenBoundaryDomain_openShell hN x₀ hr₁ hr₁₂ (shellNormal x₀ r₁ r₂)
      (fun x hx ↦ shellNormal_eq_on_inner x₀ hr₁₂ hx)
      (fun x hx ↦ shellNormal_eq_on_outer x₀ hr₁₂ hx)
      (measurable_shellNormal x₀ r₁ r₂)
      ((frontier_openShell_eq x₀ hr₁ hr₁₂).trans (frontier_shellRegionSet x₀ hr₁ hr₁₂))
    simpa only [Ω, interior_shellRegionSet x₀ hr₁ hr₁₂, D, σ] using hgb
  have hσ_eq : R.surfaceMeasure = D.boundaryMeasure := by
    rw [R.surfaceMeasure_def, hR_reg, ← hfr_int]
  obtain ⟨C, hC⟩ := hV_bdd
  rw [hR_reg] at hV_cont; rw [hint_eq] at hV_diff hC
  let a₁ : ℝ := (2 * r₁ + r₂) / 3
  let a₂ : ℝ := (r₁ + 2 * r₂) / 3
  have ha₁_gt : r₁ < a₁ := by dsimp [a₁]; linarith
  have ha₁₂ : a₁ < a₂ := by dsimp [a₁, a₂]; linarith
  have ha₂_lt : a₂ < r₂ := by dsimp [a₂]; linarith
  obtain ⟨ψ, M_ψ, hψ_cd, hψ_range, hψ_one_int, _, hψ_tsupp, hM_ψ_nn, _, hψ_grad⟩ :=
    (isCompact_closedBall x₀ a₁).exists_contDiff_cutoff_with_bounds
      (isOpen_ball (x := x₀) (ε := a₂)) (closedBall_subset_ball ha₁₂)
  let η : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ 1 - ψ x
  have hη_cd : ContDiff ℝ ∞ η := contDiff_const.sub hψ_cd
  have hψ_zero_ge : ∀ x, a₂ ≤ ‖x - x₀‖ → ψ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ not_lt_of_ge hx (mem_ball_iff_norm.mp (hψ_tsupp hm))
  have hψ_one_le : ∀ x, ‖x - x₀‖ ≤ a₁ → ψ x = 1 := fun x hx ↦
    interior_subset (hψ_one_int (mem_closedBall_iff_norm.mpr hx))
  let W₁ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ if ‖x - x₀‖ ≤ (r₁ + a₁) / 2 then 0 else η x • V x
  let W₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ if (a₂ + r₂) / 2 ≤ ‖x - x₀‖ then 0 else ψ x • V x
  have hW₁_eq_le : ∀ x, ‖x - x₀‖ ≤ a₁ → W₁ x = 0 := fun x hx ↦ by
    dsimp only [W₁]; split_ifs <;> simp [η, hψ_one_le x hx]
  have hW₂_eq_ge : ∀ x, a₂ ≤ ‖x - x₀‖ → W₂ x = 0 := fun x hx ↦ by
    dsimp only [W₂]; split_ifs <;> simp [hψ_zero_ge x hx]
  have hW₁_eq_gt : ∀ x, r₁ < ‖x - x₀‖ → W₁ x = η x • V x := fun x hx ↦ by
    by_cases hle : ‖x - x₀‖ ≤ a₁
    · rw [hW₁_eq_le x hle]; simp [η, hψ_one_le x hle]
    · dsimp only [W₁]; rw [ite_eq_right (by linarith)]
  have hW₂_eq_lt : ∀ x, ‖x - x₀‖ < r₂ → W₂ x = ψ x • V x := fun x hx ↦ by
    by_cases hge : a₂ ≤ ‖x - x₀‖
    · rw [hW₂_eq_ge x hge]; simp [hψ_zero_ge x hge]
    · dsimp only [W₂]; rw [ite_eq_right (by linarith)]
  have hW₁_eq_Ω : ∀ x ∈ Ω, W₁ x = η x • V x := fun x hx ↦ by
    by_cases hgt : r₁ < ‖x - x₀‖
    · exact hW₁_eq_gt x hgt
    · have hle : ‖x - x₀‖ ≤ a₁ := (not_lt.mp hgt).trans ha₁_gt.le
      rw [hW₁_eq_le x hle]; simp [η, hψ_one_le x hle]
  have hW₂_eq_Ω : ∀ x ∈ Ω, W₂ x = ψ x • V x := fun x hx ↦ by
    by_cases hlt : ‖x - x₀‖ < r₂
    · exact hW₂_eq_lt x hlt
    · have hge : a₂ ≤ ‖x - x₀‖ := ha₂_lt.le.trans (not_lt.mp hlt)
      rw [hW₂_eq_ge x hge]; simp [hψ_zero_ge x hge]
  have hV_decomp_Ω : ∀ x ∈ Ω, V x = W₁ x + W₂ x := fun x hx ↦ by
    rw [hW₁_eq_Ω x hx, hW₂_eq_Ω x hx, ← add_smul]; simp [η]
  let U₁ : Set (EuclideanSpace ℝ (Fin N)) := ball x₀ r₂
  let U₂ : Set (EuclideanSpace ℝ (Fin N)) := {x | r₁ < ‖x - x₀‖}
  have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hW₁_cd : ContDiffOn ℝ 1 W₁ U₁ := fun x hx ↦ by
    rw [mem_ball_iff_norm] at hx
    by_cases hgt : (r₁ + a₁) / 2 < ‖x - x₀‖
    · have hev : W₁ =ᶠ[𝓝 x] fun y ↦ η y • V y := by
        filter_upwards [(isOpen_openShell x₀ ((r₁ + a₁) / 2) r₂).mem_nhds ⟨hgt, hx⟩] with y hy
        exact hW₁_eq_gt y (by linarith [hy.1])
      exact ((((hη_cd.of_le (by simp)).contDiffAt).smul
        (hV_diff.contDiffAt (hΩ_open_isOpen.mem_nhds ⟨by linarith, hx⟩))).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · have hev : W₁ =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr (by linarith : ‖x - x₀‖ < a₁))]
          with y hy
        exact hW₁_eq_le y (mem_ball_iff_norm.mp hy).le
      exact (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin N))).congr_of_eventuallyEq
        hev).contDiffWithinAt
  have hW₂_cd : ContDiffOn ℝ 1 W₂ U₂ := fun x hx ↦ by
    dsimp only [U₂, mem_ofPred_eq] at hx
    by_cases hlt : ‖x - x₀‖ < (a₂ + r₂) / 2
    · have hev : W₂ =ᶠ[𝓝 x] fun y ↦ ψ y • V y := by
        filter_upwards [(isOpen_openShell x₀ r₁ ((a₂ + r₂) / 2)).mem_nhds ⟨hx, hlt⟩] with y hy
        exact hW₂_eq_lt y (by linarith [hy.2])
      exact ((((hψ_cd.of_le (by simp)).contDiffAt).smul
        (hV_diff.contDiffAt (hΩ_open_isOpen.mem_nhds ⟨hx, by linarith⟩))).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · have hev : W₂ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_const
          (continuous_id.sub continuous_const).norm).mem_nhds (by linarith : a₂ < ‖x - x₀‖)]
          with y hy
        exact hW₂_eq_ge y (le_of_lt hy)
      exact (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin N))).congr_of_eventuallyEq
        hev).contDiffWithinAt
  let S₁ : Set (EuclideanSpace ℝ (Fin N)) := closedBall x₀ r₂
  let S₂ : Set (EuclideanSpace ℝ (Fin N)) := shellRegionSet x₀ r₁ (2 * r₂)
  have hW₁_cont_S₁ : ContinuousOn W₁ S₁ := fun x hx ↦ by
    rw [mem_closedBall_iff_norm] at hx
    by_cases hgt : (r₁ + a₁) / 2 < ‖x - x₀‖
    · have hnhds : Ω ∈ 𝓝[S₁] x :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨{y | (r₁ + a₁) / 2 < ‖y - x₀‖},
            (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hgt,
            fun y hy ↦ ⟨by linarith [mem_ofPred_eq.mp hy.1], mem_closedBall_iff_norm.mp hy.2⟩⟩
      refine ((hη_cd.continuous.continuousWithinAt.smul
        (hV_cont x ⟨by linarith, hx⟩)).mono_of_mem_nhdsWithin hnhds).congr
        (fun y _ ↦ ?_) (hW₁_eq_gt x (by linarith))
      by_cases hy1 : r₁ < ‖y - x₀‖
      · exact hW₁_eq_gt y hy1
      · have hyle : ‖y - x₀‖ ≤ a₁ := (not_lt.mp hy1).trans ha₁_gt.le
        rw [hW₁_eq_le y hyle]; simp [η, hψ_one_le y hyle]
    · have hev : W₁ =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr (by linarith : ‖x - x₀‖ < a₁))]
          with y hy
        exact hW₁_eq_le y (mem_ball_iff_norm.mp hy).le
      exact (continuousAt_const.congr_of_eventuallyEq hev).continuousWithinAt
  have hW₂_cont_S₂ : ContinuousOn W₂ S₂ := fun x hx ↦ by
    rw [mem_shellRegionSet_iff] at hx
    by_cases hlt : ‖x - x₀‖ < (a₂ + r₂) / 2
    · have hnhds : Ω ∈ 𝓝[S₂] x :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨{y | ‖y - x₀‖ < (a₂ + r₂) / 2},
            (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hlt,
            fun y hy ↦ ⟨hy.2.1, by linarith [mem_ofPred_eq.mp hy.1]⟩⟩
      refine ((hψ_cd.continuous.continuousWithinAt.smul
        (hV_cont x ⟨hx.1, by linarith⟩)).mono_of_mem_nhdsWithin hnhds).congr
        (fun y _ ↦ ?_) (hW₂_eq_lt x (by linarith))
      by_cases hy2 : ‖y - x₀‖ < r₂
      · exact hW₂_eq_lt y hy2
      · have hyge : a₂ ≤ ‖y - x₀‖ := ha₂_lt.le.trans (not_lt.mp hy2)
        rw [hW₂_eq_ge y hyge]; simp [hψ_zero_ge y hyge]
    · have hev : W₂ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_const
          (continuous_id.sub continuous_const).norm).mem_nhds (by linarith : a₂ < ‖x - x₀‖)]
          with y hy
        exact hW₂_eq_ge y (le_of_lt hy)
      exact (continuousAt_const.congr_of_eventuallyEq hev).continuousWithinAt
  obtain ⟨M_V, hM_V⟩ := (isCompact_shellRegionSet x₀ r₁ r₂).exists_bound_of_continuousOn hV_cont
  let B_div : ℝ := M_ψ * max M_V 0 + max C 0
  have hB_div_nn : 0 ≤ B_div := by dsimp [B_div]; positivity
  have hgrad_η_norm : ∀ x, ‖∇ η x‖ ≤ M_ψ := fun x ↦ by
    have hfd : HasFDerivAt η (-(fderiv ℝ ψ x)) x :=
      ((hasFDerivAt_const (1 : ℝ) x).sub
        (((hψ_cd.of_le (by simp)).differentiable one_ne_zero x).hasFDerivAt)).congr_fderiv
        (by ext v; simp)
    have hgd : ∇ η x = -∇ ψ x := by
      rw [gradient, hfd.fderiv, map_neg]; rfl
    rw [hgd, norm_neg]; exact hψ_grad x
  have hη_bound01 : ∀ x, |η x| ≤ 1 := fun x ↦ by
    have hmem : ψ x ∈ Icc (0 : ℝ) 1 := hψ_range (mem_range_self x)
    rw [abs_of_nonneg (sub_nonneg.mpr hmem.2)]; linarith [hmem.1]
  have hψ_bound01 : ∀ x, |ψ x| ≤ 1 := fun x ↦ by
    have hmem : ψ x ∈ Icc (0 : ℝ) 1 := hψ_range (mem_range_self x)
    rw [abs_of_nonneg hmem.1]; exact hmem.2
  have hW₁_div_bdd : ∀ x ∈ U₁, ‖fderivDivergence W₁ x‖ ≤ B_div := fun x hx ↦ by
    rw [mem_ball_iff_norm] at hx
    by_cases hgt : (r₁ + a₁) / 2 < ‖x - x₀‖
    · have hx_open : x ∈ Ω_open := ⟨by linarith, hx⟩
      have hev : W₁ =ᶠ[𝓝 x] fun y ↦ η y • V y := by
        filter_upwards [(isOpen_openShell x₀ ((r₁ + a₁) / 2) r₂).mem_nhds ⟨hgt, hx⟩] with y hy
        exact hW₁_eq_gt y (by linarith [hy.1])
      rw [fderivDivergence_eq_of_eventuallyEq hev,
        fderivDivergence_smul_on_open hΩ_open_isOpen hη_cd hV_diff hx_open]
      calc ‖⟪∇ η x, V x⟫_ℝ + η x * fderivDivergence V x‖
          ≤ ‖⟪∇ η x, V x⟫_ℝ‖ + ‖η x * fderivDivergence V x‖ := norm_add_le _ _
        _ ≤ ‖∇ η x‖ * ‖V x‖ + |η x| * ‖fderivDivergence V x‖ := by
            rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs]
            exact add_le_add (abs_real_inner_le_norm (∇ η x) (V x)) le_rfl
        _ ≤ M_ψ * max M_V 0 + 1 * max C 0 := by
            gcongr
            · exact hgrad_η_norm x
            · exact (hM_V x ⟨hx_open.1.le, hx_open.2.le⟩).trans (le_max_left _ _)
            · exact hη_bound01 x
            · exact (hC x hx_open).trans (le_max_left _ _)
        _ = B_div := by simp [B_div]
    · have hev : W₁ =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr (by linarith : ‖x - x₀‖ < a₁))]
          with y hy
        exact hW₁_eq_le y (mem_ball_iff_norm.mp hy).le
      rw [fderivDivergence_eq_of_eventuallyEq hev]; simp [fderivDivergence_apply, hB_div_nn]
  have hW₂_div_bdd : ∀ x ∈ U₂, ‖fderivDivergence W₂ x‖ ≤ B_div := fun x hx ↦ by
    dsimp only [U₂, mem_ofPred_eq] at hx
    by_cases hlt : ‖x - x₀‖ < (a₂ + r₂) / 2
    · have hx_open : x ∈ Ω_open := ⟨hx, by linarith⟩
      have hev : W₂ =ᶠ[𝓝 x] fun y ↦ ψ y • V y := by
        filter_upwards [(isOpen_openShell x₀ r₁ ((a₂ + r₂) / 2)).mem_nhds ⟨hx, hlt⟩] with y hy
        exact hW₂_eq_lt y (by linarith [hy.2])
      rw [fderivDivergence_eq_of_eventuallyEq hev,
        fderivDivergence_smul_on_open hΩ_open_isOpen hψ_cd hV_diff hx_open]
      calc ‖⟪∇ ψ x, V x⟫_ℝ + ψ x * fderivDivergence V x‖
          ≤ ‖⟪∇ ψ x, V x⟫_ℝ‖ + ‖ψ x * fderivDivergence V x‖ := norm_add_le _ _
        _ ≤ ‖∇ ψ x‖ * ‖V x‖ + |ψ x| * ‖fderivDivergence V x‖ := by
            rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs]
            exact add_le_add (abs_real_inner_le_norm (∇ ψ x) (V x)) le_rfl
        _ ≤ M_ψ * max M_V 0 + 1 * max C 0 := by
            gcongr
            · exact hψ_grad x
            · exact (hM_V x ⟨hx_open.1.le, hx_open.2.le⟩).trans (le_max_left _ _)
            · exact hψ_bound01 x
            · exact (hC x hx_open).trans (le_max_left _ _)
        _ = B_div := by simp [B_div]
    · have hev : W₂ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_const
          (continuous_id.sub continuous_const).norm).mem_nhds (by linarith : a₂ < ‖x - x₀‖)]
          with y hy
        exact hW₂_eq_ge y (le_of_lt hy)
      rw [fderivDivergence_eq_of_eventuallyEq hev]; simp [fderivDivergence_apply, hB_div_nn]
  let c₁ : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hc₁_pos : ∀ k, 0 < c₁ k := fun k ↦ by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp only [c₁]; linarith [(div_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr hk]
  have hc₁_lt1 : ∀ k, c₁ k < 1 := fun k ↦ by
    dsimp only [c₁]; linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
  have hc₁_tend : Tendsto c₁ atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h0
    simpa only [sub_zero] using h1
  obtain ⟨hW₁_int_div, hW₁_int_flux, hW₁_eq_int⟩ :=
    divergence_of_dilated_approx (isCompact_shellRegionSet x₀ r₁ r₂) (isCompact_closedBall x₀ r₂)
      (fun _ hx ↦ mem_closedBall_iff_norm.mpr hx.2) isOpen_ball
      (fun x hx ↦ mem_ball_iff_norm.mpr ((interior_shellRegionSet x₀ hr₁ hr₁₂ ▸ hx).2))
      hfr_int hvol_fr hD hW₁_cont_S₁ hW₁_cd hW₁_div_bdd x₀ c₁ hc₁_pos
      (fun k ↦ (hc₁_lt1 k).le.trans one_le_two) hc₁_tend fun k x hx ↦ by
        have hlt : ‖(x₀ + c₁ k • (x - x₀)) - x₀‖ < r₂ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hc₁_pos k).le]
          nlinarith [hc₁_lt1 k, hc₁_pos k, hx.2, norm_nonneg (x - x₀)]
        exact ⟨mem_ball_iff_norm.mpr hlt, mem_closedBall_iff_norm.mpr hlt.le⟩
  let c₂ : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 2)
  have hc₂_gt1 : ∀ k, 1 < c₂ k := fun k ↦ by
    dsimp only [c₂]; linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
  have hc₂_le2 : ∀ k, c₂ k ≤ 2 := fun k ↦ by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp only [c₂]; linarith [(div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr hk]
  have hc₂_tend : Tendsto c₂ atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h0
    simpa only [add_zero] using h1
  obtain ⟨hW₂_int_div, hW₂_int_flux, hW₂_eq_int⟩ :=
    divergence_of_dilated_approx (isCompact_shellRegionSet x₀ r₁ r₂)
      (isCompact_shellRegionSet x₀ r₁ (2 * r₂))
      (fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩) hU₂_open
      (fun x hx ↦ (interior_shellRegionSet x₀ hr₁ hr₁₂ ▸ hx).1)
      hfr_int hvol_fr hD hW₂_cont_S₂ hW₂_cd hW₂_div_bdd x₀ c₂
      (fun k ↦ zero_lt_one.trans (hc₂_gt1 k)) hc₂_le2 hc₂_tend fun k x hx ↦ by
        have hc₂_pos : 0 ≤ c₂ k := (zero_lt_one.trans (hc₂_gt1 k)).le
        have hgt : r₁ < ‖(x₀ + c₂ k • (x - x₀)) - x₀‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc₂_pos]
          nlinarith [hc₂_gt1 k, hx.1, hr₁]
        have hle : ‖(x₀ + c₂ k • (x - x₀)) - x₀‖ ≤ 2 * r₂ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc₂_pos]
          nlinarith [hc₂_le2 k, hx.2, norm_nonneg (x - x₀)]
        exact ⟨hgt, ⟨hgt.le, hle⟩⟩
  have hdiv_ae : fderivDivergence V =ᵐ[volume.restrict Ω]
      fun x ↦ fderivDivergence W₁ x + fderivDivergence W₂ x := by
    have hnull : (volume.restrict Ω) (interior Ω)ᶜ = 0 := by
      rw [Measure.restrict_apply isOpen_interior.isClosed_compl.measurableSet]
      have hdiff : (interior Ω)ᶜ ∩ Ω = frontier Ω := by
        ext x; simp only [mem_inter_iff, mem_compl_iff, frontier, Set.mem_sdiff]
        exact ⟨fun ⟨hni, hx⟩ ↦ ⟨subset_closure hx, hni⟩,
          fun ⟨hcl, hni⟩ ↦ ⟨hni, by
            change x ∈ shellRegionSet x₀ r₁ r₂
            rw [← (isCompact_shellRegionSet x₀ r₁ r₂).isClosed.closure_eq]
            exact hcl⟩⟩
      rw [hdiff, hvol_fr]
    filter_upwards [mem_ae_iff.mpr hnull] with x hx
    rw [interior_shellRegionSet x₀ hr₁ hr₁₂] at hx
    have hev : V =ᶠ[𝓝 x] fun y ↦ W₁ y + W₂ y := by
      filter_upwards [hΩ_open_isOpen.mem_nhds hx] with y hy
      exact hV_decomp_Ω y ⟨hy.1.le, hy.2.le⟩
    rw [fderivDivergence_eq_of_eventuallyEq hev,
      fderivDivergence_add_on_open hΩ_open_isOpen
        (hW₁_cd.mono fun _ hy ↦ mem_ball_iff_norm.mpr hy.2)
        (hW₂_cd.mono fun _ hy ↦ hy.1) hx]
  have hflux_congr : EqOn (fun x ↦ ⟪W₁ x, D.outwardNormal x⟫_ℝ + ⟪W₂ x, D.outwardNormal x⟫_ℝ)
      (fun x ↦ ⟪V x, R.outwardNormal x⟫_ℝ) (frontier Ω) := fun x hx ↦ by
    have hxΩ : x ∈ Ω := by
      change x ∈ shellRegionSet x₀ r₁ r₂
      rw [← (isCompact_shellRegionSet x₀ r₁ r₂).isClosed.closure_eq]
      exact frontier_subset_closure hx
    change ⟪W₁ x, shellNormal x₀ r₁ r₂ x⟫_ℝ + ⟪W₂ x, shellNormal x₀ r₁ r₂ x⟫_ℝ = _
    rw [← inner_add_left, ← hV_decomp_Ω x hxΩ, hR_norm]
  refine ⟨hR_reg ▸ (hW₁_int_div.add hW₂_int_div).congr hdiv_ae.symm,
    by rw [hR_reg, hσ_eq]
       exact (hW₁_int_flux.add hW₂_int_flux).congr_fun hflux_congr isClosed_frontier.measurableSet,
    ?_⟩
  rw [hR_reg, hσ_eq, integral_congr_ae hdiv_ae, integral_add hW₁_int_div hW₂_int_div,
    hW₁_eq_int, hW₂_eq_int, ← integral_add hW₁_int_flux hW₂_int_flux]
  exact setIntegral_congr_fun isClosed_frontier.measurableSet hflux_congr

private lemma isAdmissibleMixedRegion_shell_of_parts {N : ℕ} (hN : 2 ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {R : MixedBoundaryRegion N} (hR_reg : R.region = shellRegionSet x₀ r₁ r₂)
    (hR_norm : R.outwardNormal = shellNormal x₀ r₁ r₂)
    {rD rT : ℝ} (hrD : 0 < rD)
    (hR_D : R.dirichletPart = sphere x₀ rD) (hR_T : R.tractionPart = sphere x₀ rT)
    (hunion : sphere x₀ rD ∪ sphere x₀ rT = sphere x₀ r₁ ∪ sphere x₀ r₂)
    (hdisj : Disjoint (sphere x₀ rD) (sphere x₀ rT)) :
    R.IsAdmissibleMixedRegion := by
  have hN1 : 1 ≤ N := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN1
  have hint : interior R.region = {x | r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < r₂} :=
    hR_reg ▸ interior_shellRegionSet x₀ hr₁ hr₁₂
  have hfr : frontier R.region = sphere x₀ r₁ ∪ sphere x₀ r₂ :=
    hR_reg ▸ frontier_shellRegionSet x₀ hr₁ hr₁₂
  have hreg_all : ∀ x ∈ frontier R.region, R.IsRegularBoundaryPt x := fun x hx ↦
    isRegularBoundaryPt_shell x₀ hr₁ hr₁₂ hR_reg hR_norm (hfr ▸ hx)
  have hfin_bd : IsFiniteMeasure R.surfaceMeasure := by
    have hD := isGaussGreenBoundaryDomain_openShell hN1 x₀ hr₁ hr₁₂ (shellNormal x₀ r₁ r₂)
      (fun x hx ↦ shellNormal_eq_on_inner x₀ hr₁₂ hx)
      (fun x hx ↦ shellNormal_eq_on_outer x₀ hr₁₂ hx)
      (measurable_shellNormal x₀ r₁ r₂)
      ((frontier_openShell_eq x₀ hr₁ hr₁₂).trans (frontier_shellRegionSet x₀ hr₁ hr₁₂))
    have hfin := (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.1
    change IsFiniteMeasure ((μHE[N - 1] : Measure _).restrict _) at hfin
    rwa [frontier_openShell_eq x₀ hr₁ hr₁₂, ← hR_reg, ← R.surfaceMeasure_def] at hfin
  have hinter_ne : (interior R.region).Nonempty := by
    rw [hint]
    obtain ⟨u, hu⟩ := sphere_nonempty_of_one_le hN1 (0 : EuclideanSpace ℝ (Fin N)) zero_lt_one
    refine ⟨x₀ + ((r₁ + r₂) / 2) • u, ?_⟩
    have hr_pos : 0 ≤ (r₁ + r₂) / 2 := by linarith
    rw [mem_ofPred_eq, add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.mp hu, mul_one,
      Real.norm_of_nonneg hr_pos]
    exact ⟨by linarith, by linarith⟩
  refine MixedBoundaryRegion.isAdmissibleMixedRegion_iff.mpr
    ⟨hN1, hR_reg ▸ isCompact_shellRegionSet x₀ r₁ r₂, hinter_ne,
      hint ▸ isConnected_openShell hN x₀ hr₁ hr₁₂,
      by rw [hint, hR_reg]; exact closure_openShell x₀ hr₁ hr₁₂,
      MixedBoundaryRegion.uniqueDiffOn_of_frontier_regular R hreg_all,
      by rw [hfr]; exact measure_union_null (Measure.addHaar_sphere volume x₀ r₁)
          (Measure.addHaar_sphere volume x₀ r₂),
      by rw [hR_D, hR_T, hunion, hfr],
      by rw [hR_D, hR_T]; exact hdisj,
      by rw [hR_D]; exact isClosed_sphere.measurableSet,
      by rw [hR_D, hR_T, isClosed_sphere.closure_eq, sdiff_eq_left.mpr hdisj]
         exact sphere_nonempty_of_one_le hN1 x₀ hrD,
      hfin_bd, hR_norm ▸ measurable_shellNormal x₀ r₁ r₂, ?_, ?_, ?_⟩
  · rw [R.surfaceMeasure_def]
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    refine ⟨?_, hreg_all x hx⟩
    rw [hR_D, hR_T, isClosed_sphere.closure_eq, isClosed_sphere.closure_eq,
      sdiff_eq_left.mpr hdisj, sdiff_eq_left.mpr hdisj.symm]
    rwa [hfr, ← hunion] at hx
  · intro x hx
    refine subset_closure ⟨?_, hreg_all x (hfr.symm ▸ hunion ▸ Or.inl (hR_D ▸ hx))⟩
    rwa [hR_D, hR_T, isClosed_sphere.closure_eq, sdiff_eq_left.mpr hdisj, ← hR_D]
  · intro V hV_cont hV_diff hV_bdd
    exact divergence_theorem_shell hN1 x₀ hr₁ hr₁₂ hR_reg hR_norm hV_cont hV_diff hV_bdd

end ShellTheory

/-! ### Outward-Dirichlet and Inward-Dirichlet Shell Admissibility and Partition Theorems -/

/-- In dimension $N \ge 2$, the spherical shell `shellOutwardRegion x₀ r₁ r₂` ($0 < r_1 < r_2$)
with outer Dirichlet boundary and inner traction boundary is a piecewise-$C^1$ Gauss--Green
admissible mixed boundary region. -/
theorem isAdmissibleMixedRegion_shellOutwardRegion {N : ℕ} (hN : 2 ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    (shellOutwardRegion x₀ r₁ r₂).IsAdmissibleMixedRegion := by
  refine isAdmissibleMixedRegion_shell_of_parts hN x₀ hr₁ hr₁₂ rfl rfl (hr₁.trans hr₁₂) rfl rfl
    (union_comm _ _) (disjoint_left.mpr fun x hx2 hx1 ↦ ?_)
  linarith [mem_sphere_iff_norm.mp hx1, mem_sphere_iff_norm.mp hx2]

/-- When centered at the origin, the spherical shell `shellOutwardRegion 0 r₁ r₂` ($0 < r_1 < r_2$)
satisfies the origin partition condition ($x \cdot n(x) = r_2 > 0$ on $\mathcal{D}$ and
$x \cdot n(x) = -r_1 < 0$ on $\mathcal{L}$). -/
theorem isOriginPartitioned_shellOutwardRegion {N : ℕ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    (shellOutwardRegion (0 : EuclideanSpace ℝ (Fin N)) r₁ r₂).IsOriginPartitioned := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  rw [MixedBoundaryRegion.isOriginPartitioned_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [shellOutwardRegion_dirichletPart] at hx
    rw [shellOutwardRegion_outwardNormal_apply, shellNormal_eq_on_outer 0 hr₁₂ hx, sub_zero,
      inner_smul_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx]
    positivity
  · rw [shellOutwardRegion_tractionPart] at hx
    rw [shellOutwardRegion_outwardNormal_apply, shellNormal_eq_on_inner 0 hr₁₂ hx, sub_zero,
      inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx,
      neg_nonpos]
    positivity

/-- In dimension $N \ge 2$, the spherical shell `shellInwardRegion x₀ r₁ r₂` ($0 < r_1 < r_2$)
with inner Dirichlet boundary and outer traction boundary is a piecewise-$C^1$ Gauss--Green
admissible mixed boundary region. -/
theorem isAdmissibleMixedRegion_shellInwardRegion {N : ℕ} (hN : 2 ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    (shellInwardRegion x₀ r₁ r₂).IsAdmissibleMixedRegion := by
  refine isAdmissibleMixedRegion_shell_of_parts hN x₀ hr₁ hr₁₂ rfl rfl hr₁ rfl rfl rfl
    (disjoint_left.mpr fun x hx1 hx2 ↦ ?_)
  linarith [mem_sphere_iff_norm.mp hx1, mem_sphere_iff_norm.mp hx2]

/-- When centered at the origin in dimension $N \ge 1$, the spherical shell
`shellInwardRegion 0 r₁ r₂` ($0 < r_1 < r_2$) violates the origin partition condition because
$x \cdot n(x) = -r_1 < 0$ on the inner Dirichlet sphere $\mathcal{D}$. -/
theorem not_isOriginPartitioned_shellInwardRegion {N : ℕ} (hN : 1 ≤ N) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ¬ (shellInwardRegion (0 : EuclideanSpace ℝ (Fin N)) r₁ r₂).IsOriginPartitioned := by
  intro hpart
  obtain ⟨x, hx⟩ := sphere_nonempty_of_one_le hN (0 : EuclideanSpace ℝ (Fin N)) hr₁
  have hD : 0 ≤ ⟪x, (shellInwardRegion (0 : EuclideanSpace ℝ (Fin N)) r₁ r₂).outwardNormal x⟫_ℝ :=
    (MixedBoundaryRegion.isOriginPartitioned_iff.mp hpart).1 x
      (by rwa [shellInwardRegion_dirichletPart])
  rw [shellInwardRegion_outwardNormal_apply, shellNormal_eq_on_inner 0 hr₁₂ hx, sub_zero,
    inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx]
    at hD
  have hval : r₁⁻¹ * r₁ ^ 2 = r₁ := by field_simp [hr₁.ne']
  linarith

end Papers.arxiv_2504_09600
