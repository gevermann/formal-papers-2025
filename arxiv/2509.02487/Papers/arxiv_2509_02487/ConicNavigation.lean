module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayur Sawant, Abdelhamid Tayebi,
   "Constrained Stabilization on the n-Sphere with Conic and Star-shaped Constraints",
   arXiv:2509.02487v1, https://arxiv.org/abs/2509.02487v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Cap
public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2509_02487.SphereGeodesics

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Conic Constraints, Barrier Functions, and Conic Navigation Function

This module formalizes conic unsafe constraints, smooth conic barrier functions, the conic
navigation function `W(x)`, its gradient-based feedback control law, Lemma 3, and the `S³`
intended-domain configuration in Section 7.3 for `arXiv:2509.02487`.

## Main declarations

* `Papers.«arxiv-2509.02487».conicObstacle`, `Papers.«arxiv-2509.02487».interior_conicObstacle`,
  `Papers.«arxiv-2509.02487».frontier_conicObstacle`,
  `Papers.«arxiv-2509.02487».self_mem_starCenterSet_conicObstacle`,
  `Papers.«arxiv-2509.02487».isGeodesicallyStronglyConvex_conicObstacle`,
  `Papers.«arxiv-2509.02487».sphericalSetSep_conicObstacle`,
  `Papers.«arxiv-2509.02487».mem_pNeighborhood_conicObstacle_iff`: conic constraints, topological
  boundary/interior, star-shapedness and geodesic strong convexity, exact spherical separation,
  and `ε`-neighborhood characterization.
* `Papers.«arxiv-2509.02487».ConicBarrier`, `Papers.«arxiv-2509.02487».cubicConicBarrier`:
  analytic conic barrier specification and the concrete cubic polynomial barrier of Footnote 3.
* `Papers.«arxiv-2509.02487».ConicNavigationParams`, `Papers.«arxiv-2509.02487».obstacleBeta`,
  `Papers.«arxiv-2509.02487».navigationFunc`, `Papers.«arxiv-2509.02487».conicIndividualControl`,
  `Papers.«arxiv-2509.02487».conicControl`, `Papers.«arxiv-2509.02487».navigationFunc_bounds`,
  `Papers.«arxiv-2509.02487».navigationFunc_eq_zero_iff`,
  `Papers.«arxiv-2509.02487».navigationFunc_eq_max_iff`,
  `Papers.«arxiv-2509.02487».contDiffOn_navigationFunc_ambient`,
  `Papers.«arxiv-2509.02487».fderiv_navigationFunc_apply`,
  `Papers.«arxiv-2509.02487».sphereProj_conicControl_eq_neg_fderiv`: navigation function,
  Lemma 3, and projected negative-gradient control law.
* `Papers.«arxiv-2509.02487».section73ConicParams`: non-vacuous `S³` instance from Section 7.3.

## Source correspondence

`main.tex` (`arXiv:2509.02487`), Sections 4 and 7.3:
`\label{definition:conic_constraints}` (`conicObstacle`), `\label{obstacle-function-defnition}`
(`ConicBarrier`, `cubicConicBarrier`, `obstacleBeta`), `\label{navigation_function_on_sphere}`
(`navigationFunc`), `\label{lemma:properties_scalar_function}` (`navigationFunc_bounds`,
`navigationFunc_eq_zero_iff`, `navigationFunc_eq_max_iff`, `contDiffOn_navigationFunc_ambient`),
`\label{negative_gradient_control_law}`, `\label{conic_control_expression}`,
`\label{conic_individual_control_expression}` (`conicControl`, `conicIndividualControl`,
`fderiv_navigationFunc_apply`, `sphereProj_conicControl_eq_neg_fderiv`), and Section 7.3
(`section73ConicParams`).
-/

@[expose] public section

open Metric Filter
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2509_02487

/-! ### Conic Constraints on the Unit Sphere -/

section ConicConstraints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A conic unsafe region `U_i = {x ∈ Sⁿ | xᵀ g ≥ cos ξ}` on `sphere (0 : E) 1` (Eq. (10)). -/
noncomputable def conicObstacle (g : sphere (0 : E) 1) (ξ : ℝ) : Set (sphere (0 : E) 1) :=
  Metric.closedSphericalCap (g : E) (Real.cos ξ)
@[simp, grind =] theorem mem_conicObstacle {g : sphere (0 : E) 1} {ξ : ℝ} {x : sphere (0 : E) 1} :
    x ∈ conicObstacle g ξ ↔ Real.cos ξ ≤ ⟪(x : E), (g : E)⟫ :=
  Metric.mem_closedSphericalCap
theorem conicObstacle_def (g : sphere (0 : E) 1) (ξ : ℝ) :
    conicObstacle g ξ = {x : sphere (0 : E) 1 | Real.cos ξ ≤ ⟪(x : E), (g : E)⟫} := by
  ext x; exact mem_conicObstacle
theorem isClosed_conicObstacle (g : sphere (0 : E) 1) (ξ : ℝ) : IsClosed (conicObstacle g ξ) :=
  Metric.isClosed_closedSphericalCap (g : E) (Real.cos ξ)
private lemma inner_self_eq_one_sphere (g : sphere (0 : E) 1) : ⟪(g : E), (g : E)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere g, one_pow]
private lemma cos_lt_one_of_Ioo {ξ : ℝ} (hξ : 0 < ξ ∧ ξ < Real.pi) : Real.cos ξ < 1 := by
  simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hξ.2.le hξ.1
private lemma neg_one_lt_cos_of_Ioo {ξ : ℝ} (hξ : 0 < ξ ∧ ξ < Real.pi) : -1 < Real.cos ξ := by
  simpa using Real.cos_lt_cos_of_nonneg_of_le_pi hξ.1.le le_rfl hξ.2
private lemma continuous_greatCircle (g q : sphere (0 : E) 1) (hgq : ⟪(g : E), (q : E)⟫ = 0) :
    Continuous (TauCeti.greatCircle g q hgq) := by
  refine Continuous.subtype_mk ?_ _
  have hfun : (fun t : ℝ ↦ (TauCeti.greatCircle g q hgq t : E)) =
      fun t : ℝ ↦ Real.cos t • (g : E) + Real.sin t • (q : E) := by
    ext t; exact TauCeti.coe_greatCircle_apply g q hgq t
  rw [hfun]
  exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
theorem self_mem_conicObstacle (g : sphere (0 : E) 1) {ξ : ℝ} (hξ : 0 < ξ ∧ ξ < Real.pi) :
    g ∈ conicObstacle g ξ := by
  rw [mem_conicObstacle, inner_self_eq_one_sphere g]; exact (cos_lt_one_of_Ioo hξ).le
theorem self_mem_interior_conicObstacle (g : sphere (0 : E) 1) {ξ : ℝ}
    (hξ : 0 < ξ ∧ ξ < Real.pi) : g ∈ interior (conicObstacle g ξ) := by
  refine interior_maximal (Metric.openSphericalCap_subset_closedSphericalCap (g : E) (Real.cos ξ))
    (Metric.isOpen_openSphericalCap (g : E) (Real.cos ξ)) ?_
  rw [Metric.mem_openSphericalCap, inner_self_eq_one_sphere g]; exact cos_lt_one_of_Ioo hξ

theorem neg_notMem_conicObstacle (g : sphere (0 : E) 1) {ξ : ℝ} (hξ : 0 < ξ ∧ ξ < Real.pi) :
    -g ∉ conicObstacle g ξ := by
  rw [mem_conicObstacle, coe_neg_sphere, inner_neg_left, inner_self_eq_one_sphere g]
  linarith [neg_one_lt_cos_of_Ioo hξ]

private lemma sphereProj_ne_zero_of_ne_pm {g x : sphere (0 : E) 1}
    (hxg : x ≠ g) (hxng : x ≠ -g) : sphereProj (g : E) (x : E) ≠ 0 := fun h ↦ by
  obtain ⟨c, hc⟩ := (sphereProj_apply_eq_zero_iff g.2 (x : E)).1 h
  have h1 := norm_eq_of_mem_sphere x
  rw [hc, norm_smul, norm_eq_of_mem_sphere g, mul_one, Real.norm_eq_abs] at h1
  rcases abs_eq zero_le_one |>.1 h1 with rfl | rfl
  · exact hxg (Subtype.ext (by simpa using hc))
  · exact hxng (Subtype.ext (by simp [hc, coe_neg_sphere]))

private lemma exists_greatCircle_eq_of_inner_eq_cos {g x : sphere (0 : E) 1} {θ : ℝ}
    (hθ : 0 < θ ∧ θ < Real.pi) (hx : ⟪(x : E), (g : E)⟫ = Real.cos θ) :
    ∃ (q : sphere (0 : E) 1) (hgq : ⟪(g : E), (q : E)⟫ = 0),
      ⟪(x : E), (q : E)⟫ = Real.sin θ ∧ TauCeti.greatCircle g q hgq θ = x := by
  have hxg : x ≠ g := fun h ↦ by
    rw [h, inner_self_eq_one_sphere g] at hx; linarith [cos_lt_one_of_Ioo hθ]
  have hxng : x ≠ -g := fun h ↦ by
    rw [h, coe_neg_sphere, inner_neg_left, inner_self_eq_one_sphere g] at hx
    linarith [neg_one_lt_cos_of_Ioo hθ]
  let q : sphere (0 : E) 1 :=
    radialProjSphere (sphereProj (g : E) (x : E)) (sphereProj_ne_zero_of_ne_pm hxg hxng)
  have hgq : ⟪(g : E), (q : E)⟫ = 0 := by
    have hgp : ⟪(g : E), sphereProj (g : E) (x : E)⟫ = 0 := by
      rw [real_inner_comm]; exact inner_sphereProj_self_of_mem g.2 (x : E)
    simp only [q, coe_radialProjSphere, radialProj_apply, real_inner_smul_right]
    rw [hgp, mul_zero]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hnormP : ‖sphereProj (g : E) (x : E)‖ = Real.sin θ := by
    refine (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).1 ?_
    rw [norm_sphereProj_sq g.2, norm_eq_of_mem_sphere x, one_pow, real_inner_comm, hx]
    linear_combination -Real.cos_sq_add_sin_sq θ
  have hx_gc : TauCeti.greatCircle g q hgq θ = x := Subtype.ext <| by
    have hgx : ⟪(g : E), (x : E)⟫ = Real.cos θ := by rw [real_inner_comm]; exact hx
    rw [TauCeti.coe_greatCircle_apply]
    simp only [q, coe_radialProjSphere, radialProj_apply, hnormP]
    rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, sphereProj_apply, hgx]
    abel
  refine ⟨q, hgq, ?_, hx_gc⟩
  have hxp : ⟪(x : E), sphereProj (g : E) (x : E)⟫ = ‖sphereProj (g : E) (x : E)‖ ^ 2 := by
    rw [norm_sphereProj_sq g.2, norm_eq_of_mem_sphere x, one_pow, sphereProj_apply,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere x, one_pow, real_inner_comm (g : E) (x : E)]; ring
  simp only [q, coe_radialProjSphere, radialProj_apply, real_inner_smul_right, hxp, hnormP]
  field_simp [hsin_pos.ne']

theorem interior_conicObstacle (g : sphere (0 : E) 1) {ξ : ℝ} (hξ : 0 < ξ ∧ ξ < Real.pi) :
    interior (conicObstacle g ξ) = {x : sphere (0 : E) 1 | Real.cos ξ < ⟪(x : E), (g : E)⟫} := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦
    interior_maximal (Metric.openSphericalCap_subset_closedSphericalCap (g : E) (Real.cos ξ))
      (Metric.isOpen_openSphericalCap (g : E) (Real.cos ξ)) (Metric.mem_openSphericalCap.2 hx)
  have hxle : Real.cos ξ ≤ ⟪(x : E), (g : E)⟫ := mem_conicObstacle.1 (interior_subset hx)
  refine lt_of_le_of_ne hxle fun heq ↦ ?_
  obtain ⟨q, hgq, _, hx_gc⟩ := exists_greatCircle_eq_of_inner_eq_cos hξ heq.symm
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0,
      TauCeti.greatCircle g q hgq (ξ + t) ∈ interior (conicObstacle g ξ) :=
    ((continuous_greatCircle g q hgq).continuousAt.comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt.eventually
      (by
        simp only [Function.comp_apply, Pi.add_apply, id_eq, add_zero, hx_gc]
        exact isOpen_interior.mem_nhds hx)
  obtain ⟨t, hmem, ht0, htxi⟩ := (ht.and (Ioo_mem_nhdsGT (sub_pos.2 hξ.2))).exists
  have hlt : Real.cos (ξ + t) < Real.cos ξ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hξ.1.le (by linarith [htxi]) (by linarith [ht0])
  have hle : Real.cos ξ ≤ Real.cos (ξ + t) := by
    have h1 := mem_conicObstacle.1 (interior_subset hmem)
    rw [TauCeti.coe_greatCircle_apply, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, inner_self_eq_one_sphere g, real_inner_comm, hgq] at h1
    linarith
  linarith

theorem frontier_conicObstacle (g : sphere (0 : E) 1) {ξ : ℝ} (hξ : 0 < ξ ∧ ξ < Real.pi) :
    frontier (conicObstacle g ξ) = {x : sphere (0 : E) 1 | ⟪(x : E), (g : E)⟫ = Real.cos ξ} := by
  rw [(isClosed_conicObstacle g ξ).frontier_eq, interior_conicObstacle g hξ]
  ext x; simp only [Set.mem_sdiff, mem_conicObstacle, Set.mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

private lemma frontier_subset_closure_interior_conicObstacle {g : sphere (0 : E) 1} {ξ : ℝ}
    (hξ : 0 < ξ ∧ ξ < Real.pi) {x : sphere (0 : E) 1}
    (hx : ⟪(x : E), (g : E)⟫ = Real.cos ξ) :
    x ∈ closure (interior (conicObstacle g ξ)) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨q, hgq, _, hx_gc⟩ := exists_greatCircle_eq_of_inner_eq_cos hξ hx
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, TauCeti.greatCircle g q hgq (ξ - t) ∈ U :=
    ((continuous_greatCircle g q hgq).continuousAt.comp
      (continuousAt_const.sub continuousAt_id)).continuousWithinAt.eventually
      (by
        simp only [Function.comp_apply, Pi.sub_apply, id_eq, sub_zero, hx_gc]
        exact hU)
  obtain ⟨t, htU, ht0, htxi⟩ := (ht.and (Ioo_mem_nhdsGT hξ.1)).exists
  refine ⟨TauCeti.greatCircle g q hgq (ξ - t), htU,
    interior_maximal (Metric.openSphericalCap_subset_closedSphericalCap _ _)
      (Metric.isOpen_openSphericalCap _ _) (Metric.mem_openSphericalCap.2 ?_)⟩
  rw [TauCeti.inner_greatCircle_left]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hξ.2.le (by linarith)

private lemma notMem_interior_conicObstacle_iff {g : sphere (0 : E) 1} {ξ : ℝ}
    (hξ : 0 < ξ ∧ ξ < Real.pi) (x : sphere (0 : E) 1) :
    x ∉ interior (conicObstacle g ξ) ↔ ⟪(x : E), (g : E)⟫ ≤ Real.cos ξ := by
  simp only [interior_conicObstacle g hξ, Set.mem_ofPred_eq, not_lt]

private lemma mem_frontier_conicObstacle_iff {g : sphere (0 : E) 1} {ξ : ℝ}
    (hξ : 0 < ξ ∧ ξ < Real.pi) (x : sphere (0 : E) 1) :
    x ∈ frontier (conicObstacle g ξ) ↔ ⟪(x : E), (g : E)⟫ = Real.cos ξ := by
  rw [frontier_conicObstacle g hξ]; exact Iff.rfl

private lemma cos_arccos_inner_sphere (a b : sphere (0 : E) 1) :
    Real.cos (Real.arccos ⟪(a : E), (b : E)⟫) = ⟪(a : E), (b : E)⟫ :=
  Real.cos_arccos (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere a)
    (norm_eq_of_mem_sphere b)) (real_inner_le_one_of_norm_eq_one
    (norm_eq_of_mem_sphere a) (norm_eq_of_mem_sphere b))

theorem self_mem_starCenterSet_conicObstacle (g : sphere (0 : E) 1) {ξ : ℝ}
    (hξ : 0 < ξ ∧ ξ < Real.pi) : g ∈ starCenterSet (conicObstacle g ξ) := by
  refine mem_starCenterSet.2 ⟨self_mem_conicObstacle g hξ, neg_notMem_conicObstacle g hξ, ?_⟩
  intro x hx z hz
  by_cases hxg : x = g
  · subst hxg; simp only [geodesicSet_self, Set.mem_singleton_iff] at hz; rwa [hz]
  have hxng : g ≠ -x := fun h ↦ by
    have h1 := mem_conicObstacle.1 hx
    rw [h, coe_neg_sphere, inner_neg_right, inner_self_eq_one_sphere x] at h1
    linarith [neg_one_lt_cos_of_Ioo hξ]
  obtain ⟨t, ht0, ht1, rfl⟩ := mem_geodesicSet.1 hz
  set θ := Real.arccos ⟪(x : E), (g : E)⟫
  have hgx : Real.cos ξ ≤ ⟪(x : E), (g : E)⟫ := mem_conicObstacle.1 hx
  have hcosθ : Real.cos θ = ⟪(x : E), (g : E)⟫ := cos_arccos_inner_sphere x g
  have hθ_pos : 0 < θ := Real.arccos_pos.2 <| (inner_lt_one_iff_real_of_norm_eq_one
    (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere g)).2 (Subtype.coe_ne_coe.2 hxg)
  have hθ_le : θ ≤ ξ := by
    by_contra! hlt
    linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hξ.1.le (Real.arccos_le_pi _) hlt, hcosθ]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (hθ_le.trans_lt hξ.2)
  have hinner : ⟪(geodesicParam g x t : E), (g : E)⟫ = Real.cos (t * θ) := by
    rw [coe_geodesicParam_of_ne (fun h ↦ hxg h.symm) hxng t, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, inner_self_eq_one_sphere g,
      real_inner_comm, show Real.arccos ⟪(x : E), (g : E)⟫ = θ from rfl, ← hcosθ,
      show (1 - t) * θ = θ - t * θ by ring, Real.sin_sub]
    field_simp [hsin_pos.ne']; ring
  rw [mem_conicObstacle, hinner]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg ht0 hθ_pos.le) hξ.2.le
    ((mul_le_of_le_one_left hθ_pos.le ht1).trans hθ_le)

theorem isGeodesicallyStronglyConvex_conicObstacle (g : sphere (0 : E) 1) {ξ : ℝ}
    (hξ : 0 < ξ ∧ ξ < Real.pi / 2) : IsGeodesicallyStronglyConvex (conicObstacle g ξ) := by
  have hcos_pos : 0 < Real.cos ξ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hξ.1], hξ.2⟩
  intro a ha b hb
  have hab_ne : a ≠ -b := fun hab ↦ by
    have ha' : -b ∈ conicObstacle g ξ := hab ▸ ha
    rw [mem_conicObstacle, coe_neg_sphere, inner_neg_left] at ha'
    linarith [mem_conicObstacle.1 hb]
  refine ⟨hab_ne, fun z hz ↦ ?_⟩
  obtain ⟨c₁, c₂, hc1, hc2, hzc⟩ :=
    mem_convexCone.1 ((mem_geodesicSet_iff_mem_convexCone hab_ne).1 hz)
  have hsum1 : 1 ≤ c₁ + c₂ := by
    calc (1 : ℝ) = ‖c₁ • (a : E) + c₂ • (b : E)‖ := by rw [← hzc, norm_eq_of_mem_sphere z]
      _ ≤ ‖c₁ • (a : E)‖ + ‖c₂ • (b : E)‖ := norm_add_le _ _
      _ = c₁ + c₂ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc1, Real.norm_of_nonneg hc2,
          norm_eq_of_mem_sphere a, norm_eq_of_mem_sphere b, mul_one, mul_one]
  rw [mem_conicObstacle, hzc, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith [mem_conicObstacle.1 ha, mem_conicObstacle.1 hb]

private lemma exists_unit_ortho_of_three_le_finrank (hdim : 3 ≤ Module.finrank ℝ E)
    (g : sphere (0 : E) 1) : ∃ q : sphere (0 : E) 1, ⟪(g : E), (q : E)⟫ = 0 := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (g : E))
  have h1 : Module.finrank ℝ (ℝ ∙ (g : E)) ≤ 1 :=
    (finrank_span_le_card ({(g : E)} : Set E)).trans (by simp)
  have hne_bot : (ℝ ∙ (g : E))ᗮ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hsum; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  refine ⟨radialProjSphere v hv_ne, ?_⟩
  have hgv : ⟪(g : E), v⟫ = 0 :=
    (ℝ ∙ (g : E)).inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton _)) hv_mem
  simp [coe_radialProjSphere, radialProj_apply, real_inner_smul_right, hgv]

/-- Exact spherical separation from `x` to `conicObstacle g ξ` when `3 ≤ Module.finrank ℝ E`. -/
theorem sphericalSetSep_conicObstacle (hdim : 3 ≤ Module.finrank ℝ E) (x g : sphere (0 : E) 1)
    {ξ : ℝ} (hξ : 0 < ξ ∧ ξ < Real.pi) :
    sphericalSetSep x (conicObstacle g ξ) =
      if Real.cos ξ ≤ ⟪(x : E), (g : E)⟫ then 0
      else 1 - Real.cos (Real.arccos ⟪(x : E), (g : E)⟫ - ξ) := by
  split_ifs with hx
  · exact le_antisymm ((sphericalSetSep_le_of_mem (mem_conicObstacle.2 hx)).trans_eq
      (sphericalSep_self x.2)) (sphericalSetSep_nonneg x ⟨g, self_mem_conicObstacle g hξ⟩)
  · push Not at hx
    set θ := Real.arccos ⟪(x : E), (g : E)⟫
    have hcosθ : Real.cos θ = ⟪(x : E), (g : E)⟫ := cos_arccos_inner_sphere x g
    have hξ_lt_θ : ξ < θ := by
      by_contra! hle
      linarith [Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hξ.2.le hle, hcosθ]
    have hθ_le_pi : θ ≤ Real.pi := Real.arccos_le_pi _
    refine le_antisymm ?_
      (le_csInf (Set.Nonempty.image (fun a : sphere (0 : E) 1 ↦ sphericalSep (x : E) (a : E))
        ⟨g, self_mem_conicObstacle g hξ⟩) ?_)
    · obtain ⟨q, hgq, hxq_inner⟩ : ∃ q : sphere (0 : E) 1,
          ⟪(g : E), (q : E)⟫ = 0 ∧ ⟪(x : E), (q : E)⟫ = Real.sin θ := by
        by_cases hxng : x = -g
        · obtain ⟨q, hgq⟩ := exists_unit_ortho_of_three_le_finrank hdim g
          have hθpi : θ = Real.pi := by
            simp only [θ, hxng, coe_neg_sphere, inner_neg_left, inner_self_eq_one_sphere g,
              Real.arccos_neg_one]
          refine ⟨q, hgq, ?_⟩
          rw [hxng, coe_neg_sphere, inner_neg_left, hgq, neg_zero, hθpi, Real.sin_pi]
        · have hθ_lt_pi : θ < Real.pi := Real.arccos_lt_pi.2 (by
            refine lt_of_le_of_ne (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere x)
              (norm_eq_of_mem_sphere g)) fun h ↦ hxng (Subtype.ext ?_)
            rw [coe_neg_sphere]; exact (inner_eq_neg_one_iff_of_norm_eq_one
              (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere g)).1 h.symm)
          obtain ⟨q, hgq, hxq_inner, _⟩ :=
            exists_greatCircle_eq_of_inner_eq_cos ⟨hξ.1.trans hξ_lt_θ, hθ_lt_pi⟩ hcosθ.symm
          exact ⟨q, hgq, hxq_inner⟩
      let a := TauCeti.greatCircle g q hgq ξ
      have ha_mem : a ∈ conicObstacle g ξ := by
        rw [mem_conicObstacle, TauCeti.inner_greatCircle_left]
      refine (sphericalSetSep_le_of_mem ha_mem).trans_eq ?_
      rw [sphericalSep_apply, TauCeti.coe_greatCircle_apply, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, ← hcosθ, hxq_inner, Real.cos_sub]; ring
    · rintro _ ⟨a, ha, rfl⟩
      set α := Real.arccos ⟪(a : E), (g : E)⟫
      have hcosα : Real.cos α = ⟪(a : E), (g : E)⟫ := cos_arccos_inner_sphere a g
      have hα_le : α ≤ ξ := by
        by_contra! hlt
        linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hξ.1.le (Real.arccos_le_pi _) hlt,
          mem_conicObstacle.1 ha, hcosα]
      have hPx_norm : ‖sphereProj (g : E) (x : E)‖ = Real.sin θ :=
        (sq_eq_sq₀ (norm_nonneg _)
          (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) hθ_le_pi)).1 (by
          have h1 : ⟪(g : E), (x : E)⟫ = Real.cos θ := by rw [real_inner_comm]; exact hcosθ.symm
          rw [norm_sphereProj_sq g.2, norm_eq_of_mem_sphere x, one_pow, h1]
          linear_combination -Real.cos_sq_add_sin_sq θ)
      have hPa_norm : ‖sphereProj (g : E) (a : E)‖ = Real.sin α :=
        (sq_eq_sq₀ (norm_nonneg _)
          (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _))).1 (by
          have h1 : ⟪(g : E), (a : E)⟫ = Real.cos α := by rw [real_inner_comm]; exact hcosα.symm
          rw [norm_sphereProj_sq g.2, norm_eq_of_mem_sphere a, one_pow, h1]
          linear_combination -Real.cos_sq_add_sin_sq α)
      have hxa_eq : ⟪(x : E), (a : E)⟫ =
          Real.cos θ * Real.cos α + ⟪sphereProj (g : E) (x : E), sphereProj (g : E) (a : E)⟫ := by
        have hx_d : (x : E) = Real.cos θ • (g : E) + sphereProj (g : E) (x : E) := by
          simp [sphereProj_apply, real_inner_comm, hcosθ]
        have ha_d : (a : E) = Real.cos α • (g : E) + sphereProj (g : E) (a : E) := by
          simp [sphereProj_apply, real_inner_comm, hcosα]
        conv_lhs => rw [hx_d, ha_d]
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          inner_self_eq_one_sphere g, real_inner_comm (sphereProj (g : E) (a : E)) (g : E),
          inner_sphereProj_self_of_mem g.2 (a : E), inner_sphereProj_self_of_mem g.2 (x : E)]; ring
      have hcs := real_inner_le_norm (sphereProj (g : E) (x : E)) (sphereProj (g : E) (a : E))
      rw [hPx_norm, hPa_norm] at hcs
      have hcos_mono := Real.cos_le_cos_of_nonneg_of_le_pi (y := θ - α)
        (sub_nonneg.2 hξ_lt_θ.le)
        (by linarith [Real.arccos_nonneg ⟪(a : E), (g : E)⟫, hθ_le_pi]) (by linarith)
      rw [Real.cos_sub] at hcos_mono
      dsimp only; rw [sphericalSep_apply, hxa_eq]; linarith

/-- Exact annulus characterization of the `ε`-neighborhood `pNeighborhood ε (conicObstacle g ξ)`.
-/
theorem mem_pNeighborhood_conicObstacle_iff (hdim : 3 ≤ Module.finrank ℝ E)
    (x g : sphere (0 : E) 1) {ξ ε : ℝ} (hξ0 : 0 < ξ) (_hε0 : 0 < ε)
    (hsum : ξ + Real.arccos (1 - ε) < Real.pi) :
    x ∈ pNeighborhood ε (conicObstacle g ξ) ↔
      1 - Real.cos ξ ≤ sphericalSep (x : E) (g : E) ∧
        sphericalSep (x : E) (g : E) ≤ 1 - Real.cos (ξ + Real.arccos (1 - ε)) := by
  have hξpi : ξ < Real.pi := by linarith [Real.arccos_nonneg (1 - ε)]
  have hξ : 0 < ξ ∧ ξ < Real.pi := ⟨hξ0, hξpi⟩
  have harc_lt_pi : Real.arccos (1 - ε) < Real.pi := by linarith
  have h1ε_gt : -1 < 1 - ε := by
    by_contra! hle; rw [Real.arccos_of_le_neg_one hle] at harc_lt_pi; exact lt_irrefl _ harc_lt_pi
  have hcos_arc : Real.cos (Real.arccos (1 - ε)) = 1 - ε :=
    Real.cos_arccos h1ε_gt.le (by linarith)
  rw [mem_pNeighborhood, mem_dilation, interior_conicObstacle g hξ, Set.mem_ofPred_eq, not_lt,
    sphericalSetSep_conicObstacle hdim x g hξ]
  have hne : (conicObstacle g ξ).Nonempty := ⟨g, self_mem_conicObstacle g hξ⟩
  simp only [hne, true_and, sphericalSep_apply]
  refine ⟨fun ⟨hsep, hxle⟩ ↦ ⟨by linarith, ?_⟩, fun ⟨hlo, hhi⟩ ↦ ⟨?_, by linarith⟩⟩
  · split_ifs at hsep with hxge
    · have heq : ⟪(x : E), (g : E)⟫ = Real.cos ξ := le_antisymm hxle hxge
      have hmono := Real.cos_le_cos_of_nonneg_of_le_pi hξ0.le hsum.le
        (by linarith [Real.arccos_nonneg (1 - ε)])
      linarith
    · push Not at hxge
      have hcosθ := cos_arccos_inner_sphere x g
      have hξ_lt_θ : ξ < Real.arccos ⟪(x : E), (g : E)⟫ := by
        by_contra! hle
        linarith [Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hξpi.le hle, hcosθ]
      have hsub_le : Real.arccos ⟪(x : E), (g : E)⟫ - ξ ≤ Real.arccos (1 - ε) := by
        by_contra! hlt
        have hcm := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
          (by linarith [Real.arccos_le_pi ⟪(x : E), (g : E)⟫]) hlt
        rw [hcos_arc] at hcm; linarith
      have hcm2 := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hsum.le (by linarith)
      linarith
  · split_ifs with hxge
    · linarith
    · push Not at hxge
      have hcosθ := cos_arccos_inner_sphere x g
      have hξ_lt_θ : ξ < Real.arccos ⟪(x : E), (g : E)⟫ := by
        by_contra! hle
        linarith [Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hξpi.le hle, hcosθ]
      have hθ_le : Real.arccos ⟪(x : E), (g : E)⟫ ≤ ξ + Real.arccos (1 - ε) := by
        by_contra! hlt
        have hcm := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.arccos_nonneg (1 - ε)])
          (Real.arccos_le_pi _) hlt
        linarith
      have hcm2 := Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.2 hξ_lt_θ.le) harc_lt_pi.le
        (by linarith)
      rw [hcos_arc] at hcm2; linarith

end ConicConstraints

/-! ### Conic Barrier Functions and Cubic Barrier Instance -/

section BarrierFunction

/-- Smooth conic obstacle barrier `h_i : [Δ_lo, Δ_hi] → [0, 1]` (Section 4, lines 318–322). -/
structure ConicBarrier (Δ_lo Δ_hi : ℝ) where
  /-- Underlying scalar barrier function `h_i : ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  analyticOnNhd : AnalyticOnNhd ℝ toFun (Set.Icc Δ_lo Δ_hi)
  map_lo : toFun Δ_lo = 0
  map_hi : toFun Δ_hi = 1
  deriv_hi : deriv toFun Δ_hi = 0
  secondDeriv_hi : deriv (deriv toFun) Δ_hi = 0
  deriv_pos : ∀ p ∈ Set.Ico Δ_lo Δ_hi, 0 < deriv toFun p

instance {Δ_lo Δ_hi : ℝ} : CoeFun (ConicBarrier Δ_lo Δ_hi) (fun _ ↦ ℝ → ℝ) where
  coe := ConicBarrier.toFun
/-- Constant-`1` extension of `h : ConicBarrier Δ_lo Δ_hi` beyond `Δ_hi`. -/
noncomputable def ConicBarrier.extend {Δ_lo Δ_hi : ℝ} (h : ConicBarrier Δ_lo Δ_hi) (p : ℝ) : ℝ :=
  if p ≤ Δ_hi then h p else 1
private lemma hasDerivAt_if_le_zero {g : ℝ → ℝ} {a c : ℝ} (hg : HasDerivAt g 0 a) (hga : g a = c) :
    HasDerivAt (fun p ↦ if p ≤ a then g p else c) 0 a := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hg ⊢
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  filter_upwards [Asymptotics.isLittleO_iff.1 hg hε] with h hh
  simp only [le_refl, ↓reduceIte, hga, smul_zero, sub_zero] at hh ⊢
  split_ifs
  · exact hh
  · simp only [sub_self, norm_zero]
    exact mul_nonneg hε.le (norm_nonneg h)
theorem ConicBarrier.strictMonoOn {Δ_lo Δ_hi : ℝ} (h : ConicBarrier Δ_lo Δ_hi) :
    StrictMonoOn h (Set.Icc Δ_lo Δ_hi) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc Δ_lo Δ_hi)
    (fun p hp ↦ (h.analyticOnNhd p hp).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  exact fun p hp ↦ h.deriv_pos p ⟨hp.1.le, hp.2⟩
theorem ConicBarrier.nonneg_of_mem_Icc {Δ_lo Δ_hi : ℝ} (h : ConicBarrier Δ_lo Δ_hi)
    {p : ℝ} (hp : p ∈ Set.Icc Δ_lo Δ_hi) : 0 ≤ h p := by
  rw [← h.map_lo]
  exact h.strictMonoOn.monotoneOn ⟨le_rfl, hp.1.trans hp.2⟩ hp hp.1
theorem ConicBarrier.le_one_of_mem_Icc {Δ_lo Δ_hi : ℝ} (h : ConicBarrier Δ_lo Δ_hi)
    {p : ℝ} (hp : p ∈ Set.Icc Δ_lo Δ_hi) : h p ≤ 1 := by
  rw [← h.map_hi]
  exact h.strictMonoOn.monotoneOn hp ⟨hp.1.trans hp.2, le_rfl⟩ hp.2
theorem ConicBarrier.eq_zero_iff_of_mem_Icc {Δ_lo Δ_hi : ℝ} (h : ConicBarrier Δ_lo Δ_hi)
    {p : ℝ} (hp : p ∈ Set.Icc Δ_lo Δ_hi) : h p = 0 ↔ p = Δ_lo := by
  refine ⟨fun hp0 ↦ ?_, fun h_eq ↦ h_eq ▸ h.map_lo⟩
  by_contra! hne
  have hlt := h.strictMonoOn ⟨le_rfl, hp.1.trans hp.2⟩ hp (lt_of_le_of_ne hp.1 hne.symm)
  linarith [h.map_lo]

theorem ConicBarrier.hasDerivAt_extend_of_mem_Icc {Δ_lo Δ_hi : ℝ} (h : ConicBarrier Δ_lo Δ_hi)
    {p : ℝ} (hp : p ∈ Set.Icc Δ_lo Δ_hi) : HasDerivAt h.extend (deriv h p) p := by
  have hd : HasDerivAt h (deriv h p) p :=
    ((h.analyticOnNhd p hp).contDiffAt (n := 1) |>.differentiableAt one_ne_zero).hasDerivAt
  rcases lt_or_eq_of_le hp.2 with hlt | heq
  · refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with q hq
    unfold ConicBarrier.extend
    simp [hq.le]
  · subst heq
    have h1 : HasDerivAt (fun q ↦ if q ≤ p then h.toFun q else 1) 0 p :=
      hasDerivAt_if_le_zero (h.deriv_hi ▸ hd) h.map_hi
    unfold ConicBarrier.extend
    simpa [h.deriv_hi] using h1

/-- Any `ConicBarrier` extends to a `C²` function on an open neighborhood of `Set.Ici Δ_lo`. -/
theorem ConicBarrier.exists_open_contDiffOn_extend {Δ_lo Δ_hi : ℝ} (h : ConicBarrier Δ_lo Δ_hi)
    (hΔ : Δ_lo < Δ_hi) :
    ∃ W : Set ℝ, IsOpen W ∧ Set.Ici Δ_lo ⊆ W ∧ ContDiffOn ℝ 2 h.extend W := by
  let U : Set ℝ := {p | AnalyticAt ℝ h.toFun p}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.2 fun p hp ↦ hp.eventually_analyticAt
  have hU_cont : ContDiffOn ℝ 2 h.toFun U := fun p hp ↦ (hp.contDiffAt (n := 2)).contDiffWithinAt
  obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.1 hU_open Δ_hi
    (h.analyticOnNhd Δ_hi ⟨hΔ.le, le_rfl⟩)
  have hball_cd : ContDiffOn ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) h.extend (Metric.ball Δ_hi r) := by
    let g₁ : ℝ → ℝ := fun p ↦ if p ≤ Δ_hi then deriv h.toFun p else 0
    let g₂ : ℝ → ℝ := fun p ↦ if p ≤ Δ_hi then deriv (deriv h.toFun) p else 0
    have hU_ball : ContDiffOn ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) h.toFun (Metric.ball Δ_hi r) :=
      hU_cont.mono hrU
    have hd_h : ∀ p ∈ Metric.ball Δ_hi r, HasDerivAt h.toFun (deriv h.toFun p) p := fun p hp ↦
      ((hU_ball p hp).contDiffAt (Metric.isOpen_ball.mem_nhds hp) |>.differentiableAt
        (by decide)).hasDerivAt
    have hdh_cd1 : ContDiffOn ℝ 1 (deriv h.toFun) (Metric.ball Δ_hi r) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball).1 hU_ball).2.2
    have hd_dh : ∀ p ∈ Metric.ball Δ_hi r,
        HasDerivAt (deriv h.toFun) (deriv (deriv h.toFun) p) p := fun p hp ↦
      ((hdh_cd1 p hp).contDiffAt (Metric.isOpen_ball.mem_nhds hp) |>.differentiableAt
        (by decide)).hasDerivAt
    have hg₁_deriv : ∀ p ∈ Metric.ball Δ_hi r, HasDerivAt h.extend (g₁ p) p := by
      intro p hp
      rcases lt_trichotomy p Δ_hi with hlt | heq | hgt
      · have hev : h.extend =ᶠ[𝓝 p] h.toFun := by
          filter_upwards [Iio_mem_nhds hlt] with q hq
          unfold ConicBarrier.extend
          simp [hq.le]
        simpa [g₁, hlt.le] using (hd_h p hp).congr_of_eventuallyEq hev
      · subst heq
        have h1 : HasDerivAt (fun q ↦ if q ≤ p then h.toFun q else 1) 0 p :=
          hasDerivAt_if_le_zero (h.deriv_hi ▸ hd_h p hp) h.map_hi
        unfold ConicBarrier.extend
        simpa [g₁, h.deriv_hi] using h1
      · have hev : h.extend =ᶠ[𝓝 p] fun _ : ℝ ↦ (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt] with q hq
          unfold ConicBarrier.extend
          simp [not_le.2 hq]
        simpa [g₁, not_le.2 hgt] using (hasDerivAt_const p (1 : ℝ)).congr_of_eventuallyEq hev
    have hg₂_deriv : ∀ p ∈ Metric.ball Δ_hi r, HasDerivAt g₁ (g₂ p) p := by
      intro p hp
      rcases lt_trichotomy p Δ_hi with hlt | heq | hgt
      · have hev : g₁ =ᶠ[𝓝 p] deriv h.toFun := by
          filter_upwards [Iio_mem_nhds hlt] with q hq
          simp [g₁, hq.le]
        simpa [g₂, hlt.le] using (hd_dh p hp).congr_of_eventuallyEq hev
      · subst heq
        have h1 : HasDerivAt (fun q ↦ if q ≤ p then deriv h.toFun q else 0) 0 p :=
          hasDerivAt_if_le_zero (h.secondDeriv_hi ▸ hd_dh p hp) h.deriv_hi
        simpa [g₁, g₂, h.secondDeriv_hi] using h1
      · have hev : g₁ =ᶠ[𝓝 p] fun _ : ℝ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt] with q hq
          simp [g₁, not_le.2 hq]
        simpa [g₂, not_le.2 hgt] using (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq hev
    have hg₂_cont : ContinuousOn g₂ (Metric.ball Δ_hi r) := by
      have hdd_cd0 : ContDiffOn ℝ 0 (deriv (deriv h.toFun)) (Metric.ball Δ_hi r) :=
        ((contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball).1 hdh_cd1).2.2
      have hdd_cont : ContinuousOn (deriv (deriv h.toFun)) (Metric.ball Δ_hi r) :=
        (contDiffOn_zero (𝕜 := ℝ)).1 hdd_cd0
      intro p hp
      rcases lt_trichotomy p Δ_hi with hlt | heq | hgt
      · have hev : g₂ =ᶠ[𝓝 p] deriv (deriv h.toFun) := by
          filter_upwards [Iio_mem_nhds hlt] with q hq
          simp [g₂, hq.le]
        exact (((hdd_cont p hp).continuousAt (Metric.isOpen_ball.mem_nhds hp)).congr_of_eventuallyEq
          hev).continuousWithinAt
      · subst heq
        have hg₂p : g₂ p = 0 := by simp [g₂, h.secondDeriv_hi]
        have hdd_at := (hdd_cont p hp).continuousAt (Metric.isOpen_ball.mem_nhds hp)
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.1 hdd_at ε hε
        refine ⟨δ, hδ0, fun q _ hq ↦ ?_⟩
        rw [hg₂p]
        dsimp only [g₂]
        split_ifs
        · simpa [h.secondDeriv_hi] using hδ hq
        · simpa using hε
      · have hev : g₂ =ᶠ[𝓝 p] fun _ : ℝ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt] with q hq
          simp [g₂, not_le.2 hq]
        exact ((continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq hev).continuousWithinAt
    have hg₁_eq : Set.EqOn (deriv g₁) g₂ (Metric.ball Δ_hi r) := fun p hp ↦ (hg₂_deriv p hp).deriv
    have hg₁_cd : ContDiffOn ℝ ((0 + 1 : ℕ) : WithTop ℕ∞) g₁ (Metric.ball Δ_hi r) :=
      (contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball).2
        ⟨fun p hp ↦ (hg₂_deriv p hp).differentiableAt.differentiableWithinAt,
          fun hn : ((0 : ℕ) : WithTop ℕ∞) = ω ↦ absurd hn (by simp),
          (contDiffOn_zero (𝕜 := ℝ)).2 (hg₂_cont.congr hg₁_eq)⟩
    have hext_eq : Set.EqOn (deriv h.extend) g₁ (Metric.ball Δ_hi r) :=
      fun p hp ↦ (hg₁_deriv p hp).deriv
    exact (contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball).2
      ⟨fun p hp ↦ (hg₁_deriv p hp).differentiableAt.differentiableWithinAt,
        fun hn : ((1 : ℕ) : WithTop ℕ∞) = ω ↦ absurd hn (by simp), hg₁_cd.congr hext_eq⟩
  refine ⟨(U ∩ Set.Iio Δ_hi) ∪ Metric.ball Δ_hi r ∪ Set.Ioi Δ_hi,
    ((hU_open.inter isOpen_Iio).union Metric.isOpen_ball).union isOpen_Ioi, fun p hp ↦ ?_, ?_⟩
  · rcases lt_trichotomy p Δ_hi with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨h.analyticOnNhd p ⟨hp, hlt.le⟩, hlt⟩)
    · exact Or.inl (Or.inr (Metric.mem_ball_self hr0))
    · exact Or.inr hgt
  · refine ContDiffOn.union_of_isOpen ?_ ?_
      ((hU_open.inter isOpen_Iio).union Metric.isOpen_ball) isOpen_Ioi
    · refine ContDiffOn.union_of_isOpen ?_ hball_cd (hU_open.inter isOpen_Iio) Metric.isOpen_ball
      exact (hU_cont.mono Set.inter_subset_left).congr fun p hp ↦ by
        unfold ConicBarrier.extend; simp only [hp.2.le, ↓reduceIte]
    · exact (contDiffOn_const (c := (1 : ℝ))).congr fun p hp ↦ by
        unfold ConicBarrier.extend; simp only [not_le.2 hp, ↓reduceIte]

private lemma hasDerivAt_cubicBarrier (Δ_lo Δ_hi p : ℝ) :
    HasDerivAt (fun x ↦ 1 + (x - Δ_hi) ^ 3 / (Δ_hi - Δ_lo) ^ 3)
      (3 * (p - Δ_hi) ^ 2 / (Δ_hi - Δ_lo) ^ 3) p := by
  convert ((hasDerivAt_id p).sub_const Δ_hi |>.pow 3 |>.div_const ((Δ_hi - Δ_lo) ^ 3)).const_add
    (1 : ℝ) using 1
  · ext x; simp only [Pi.pow_apply, id_eq]
  · simp

/-- Concrete cubic polynomial conic barrier `h(p) = 1 + (p - Δ_hi)^3 / (Δ_hi - Δ_lo)^3`
(Footnote 3, line 320). -/
noncomputable def cubicConicBarrier {Δ_lo Δ_hi : ℝ} (hΔ : Δ_lo < Δ_hi) :
    ConicBarrier Δ_lo Δ_hi where
  toFun p := 1 + (p - Δ_hi) ^ 3 / (Δ_hi - Δ_lo) ^ 3
  analyticOnNhd p _ :=
    (analyticAt_const (v := (1 : ℝ))).add
      (((analyticAt_id.sub analyticAt_const).pow 3).div_const)
  map_lo := by
    have hne : Δ_hi - Δ_lo ≠ 0 := sub_ne_zero.2 hΔ.ne'
    have hcub : (Δ_lo - Δ_hi) ^ 3 = -((Δ_hi - Δ_lo) ^ 3) := by ring
    rw [hcub, neg_div, div_self (pow_ne_zero 3 hne), add_neg_cancel]
  map_hi := by simp
  deriv_hi := by rw [(hasDerivAt_cubicBarrier Δ_lo Δ_hi Δ_hi).deriv]; simp
  secondDeriv_hi := by
    have hd : deriv (fun x ↦ 1 + (x - Δ_hi) ^ 3 / (Δ_hi - Δ_lo) ^ 3) =
        fun p ↦ 3 * (p - Δ_hi) ^ 2 / (Δ_hi - Δ_lo) ^ 3 :=
      funext fun p ↦ (hasDerivAt_cubicBarrier Δ_lo Δ_hi p).deriv
    rw [hd]
    have hd2 : HasDerivAt (fun p ↦ 3 * (p - Δ_hi) ^ 2 / (Δ_hi - Δ_lo) ^ 3)
        (6 * (Δ_hi - Δ_hi) / (Δ_hi - Δ_lo) ^ 3) Δ_hi := by
      convert (((hasDerivAt_id Δ_hi).sub_const Δ_hi |>.pow 2 |>.const_mul 3).div_const
        ((Δ_hi - Δ_lo) ^ 3)) using 1
      · ext x; simp only [Pi.pow_apply, id_eq]
      · simp
    rw [hd2.deriv]; simp
  deriv_pos p hp := by
    rw [(hasDerivAt_cubicBarrier Δ_lo Δ_hi p).deriv]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.2 hp.2.ne)))
      (pow_pos (sub_pos.2 hΔ) 3)

end BarrierFunction

/-! ### Conic Navigation Function, Lemma 3, and Feedback Control Law -/

section ConicNavigation

/-- Parameter bundle for constrained stabilization on `sphere (0 : E) 1` with conic obstacles. -/
structure ConicNavigationParams (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ι : Type*) where
  /-- Desired equilibrium point `x_d ∈ 𝕊^n`. -/
  xd : sphere (0 : E) 1
  /-- Center direction `g_i ∈ 𝕊^n` of each conic obstacle `U_i`. -/
  g : ι → sphere (0 : E) 1
  /-- Half-angle `ξ_i ∈ (0, π)` of each conic obstacle `U_i`. -/
  ξ : ι → ℝ
  hξ : ∀ i, 0 < ξ i ∧ ξ i < Real.pi
  /-- Angular separation margin `δ` in `NonOverlappingConstraints`. -/
  δ : ℝ
  hnonOverlap : NonOverlappingConstraints (fun i ↦ conicObstacle (g i) (ξ i)) δ
  /-- Dilation radius `ε ∈ (0, 1 - cos δ)` defining `N_ε(U_i)` and `M_ε`. -/
  ε : ℝ
  hε_pos : 0 < ε
  hε_delta : ε < 1 - Real.cos δ
  hxd_safe : xd ∉ dilation ε (combinedUnsafeSet (fun i ↦ conicObstacle (g i) (ξ i)))
  /-- Positive feedback gain `k₁ > 0`. -/
  k₁ : ℝ
  hk₁ : 0 < k₁
  /-- Smooth barrier function `h_i` associated with each conic obstacle `U_i`. -/
  barrier : ∀ i, ConicBarrier (1 - Real.cos (ξ i)) (1 - Real.cos (ξ i + Real.arccos (1 - ε)))

namespace ConicNavigationParams
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
  (P : ConicNavigationParams E ι)
/-- The `i`-th conic unsafe region `U_i` of `P`. -/
noncomputable def U (i : ι) : Set (sphere (0 : E) 1) := conicObstacle (P.g i) (P.ξ i)
/-- Inner boundary separation threshold `Δ_lo i = 1 - cos (ξ i)`. -/
noncomputable def deltaLo (i : ι) : ℝ := 1 - Real.cos (P.ξ i)
/-- Outer `ε`-neighborhood separation threshold `Δ_hi i = 1 - cos (ξ i + arccos (1 - ε))`. -/
noncomputable def deltaHi (i : ι) : ℝ := 1 - Real.cos (P.ξ i + Real.arccos (1 - P.ε))
lemma ε_lt_one : P.ε < 1 := by
  have hcos : 0 ≤ Real.cos P.δ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [P.hnonOverlap.1, Real.pi_pos], P.hnonOverlap.2.1⟩
  linarith [P.hε_delta]
lemma arccos_one_sub_ε_pos : 0 < Real.arccos (1 - P.ε) :=
  Real.arccos_pos.2 (by linarith [P.hε_pos])
lemma arccos_one_sub_ε_lt_δ : Real.arccos (1 - P.ε) < P.δ := by
  by_contra! hle
  have hcm := Real.cos_le_cos_of_nonneg_of_le_pi P.hnonOverlap.1.le (Real.arccos_le_pi _) hle
  rw [Real.cos_arccos (by linarith [P.ε_lt_one]) (by linarith [P.hε_pos])] at hcm
  linarith [P.hε_delta]
private lemma le_arccos_sub_of_cos_le
    {a b : sphere (0 : E) 1} {ξ t : ℝ} (hξ_pi : ξ ≤ Real.pi) (ht_pi : t ≤ Real.pi)
    (hnot : ¬ Real.cos ξ ≤ ⟪(a : E), (b : E)⟫)
    (hcos : Real.cos (Real.arccos ⟪(a : E), (b : E)⟫ - ξ) ≤ Real.cos t) :
    t ≤ Real.arccos ⟪(a : E), (b : E)⟫ - ξ := by
  by_contra! hlt
  have hsub_nn : 0 ≤ Real.arccos ⟪(a : E), (b : E)⟫ - ξ := by
    by_contra! hneg
    have hcm := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hξ_pi (by linarith)
    rw [cos_arccos_inner_sphere] at hcm
    exact hnot hcm
  have hlt' := Real.cos_lt_cos_of_nonneg_of_le_pi hsub_nn ht_pi hlt
  linarith
theorem ξ_add_arccos_lt_pi (hdim : 3 ≤ Module.finrank ℝ E) (i : ι) :
    P.ξ i + Real.arccos (1 - P.ε) < Real.pi := by
  have hU_ne : (combinedUnsafeSet P.U).Nonempty :=
    ⟨P.g i, mem_combinedUnsafeSet.2 ⟨i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩⟩
  have hxd_gt : P.ε < sphericalSetSep P.xd (combinedUnsafeSet P.U) := by
    have hnot := P.hxd_safe; rw [mem_dilation] at hnot; push Not at hnot; exact hnot hU_ne
  have hxd_Ui : P.ε < sphericalSetSep P.xd (P.U i) := lt_of_lt_of_le hxd_gt <|
    csInf_le_csInf (⟨0, by rintro _ ⟨a, _, rfl⟩; exact sphericalSep_nonneg P.xd.2 a.2⟩)
      (Set.Nonempty.image (fun a : sphere (0 : E) 1 ↦ sphericalSep (P.xd : E) (a : E))
        ⟨P.g i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩)
      (Set.image_mono fun a ha ↦ mem_combinedUnsafeSet.2 ⟨i, ha⟩)
  rw [U, sphericalSetSep_conicObstacle hdim P.xd (P.g i) (P.hξ i)] at hxd_Ui
  split_ifs at hxd_Ui with hle
  · linarith [P.hε_pos]
  · have hcos_arc : Real.cos (Real.arccos (1 - P.ε)) = 1 - P.ε :=
      Real.cos_arccos (by linarith [P.ε_lt_one]) (by linarith [P.hε_pos])
    have harc_lt : Real.arccos (1 - P.ε) < Real.arccos ⟪(P.xd : E), (P.g i : E)⟫ - P.ξ i := by
      by_contra! hle'
      have hsub_nn : 0 ≤ Real.arccos ⟪(P.xd : E), (P.g i : E)⟫ - P.ξ i := by
        by_contra! hneg
        have hcm := Real.cos_le_cos_of_nonneg_of_le_pi
          (Real.arccos_nonneg ⟪(P.xd : E), (P.g i : E)⟫) (P.hξ i).2.le (by linarith)
        rw [cos_arccos_inner_sphere] at hcm
        exact hle hcm
      have hcm := Real.cos_le_cos_of_nonneg_of_le_pi hsub_nn (Real.arccos_le_pi _) hle'
      linarith [hxd_Ui, hcos_arc]
    have harc_pi := Real.arccos_le_pi ⟪(P.xd : E), (P.g i : E)⟫
    linarith

theorem deltaLo_lt_deltaHi (hdim : 3 ≤ Module.finrank ℝ E) (i : ι) :
    P.deltaLo i < P.deltaHi i := by
  unfold deltaLo deltaHi
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (P.hξ i).1.le
    (P.ξ_add_arccos_lt_pi hdim i).le (by linarith [P.arccos_one_sub_ε_pos])
  linarith
theorem disjoint_pNeighborhood {i j : ι} (hij : i ≠ j) :
    Disjoint (pNeighborhood P.ε (P.U i)) (pNeighborhood P.ε (P.U j)) :=
  (disjoint_dilation_of_nonOverlapping P.hnonOverlap P.hε_pos P.hε_delta hij).mono
    Set.sdiff_subset Set.sdiff_subset
end ConicNavigationParams
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
/-- Ambient obstacle modulation function `β(x)` (Eq. (12)), extended smoothly across `∂M₀`. -/
noncomputable def obstacleBeta (P : ConicNavigationParams E ι) (x : E) : ℝ := by
  classical
  exact if h : ∃ i, sphericalSep x (P.g i : E) ≤ P.deltaHi i then
    P.barrier h.choose (sphericalSep x (P.g h.choose : E))
  else 1
/-- Ambient conic navigation function `W(x) = k₁ d_s(x, x_d) / (d_s(x, x_d) + β(x))`
(Eq. (11)). -/
noncomputable def navigationFunc (P : ConicNavigationParams E ι) (x : E) : ℝ :=
  P.k₁ * sphericalSep x (P.xd : E) / (sphericalSep x (P.xd : E) + obstacleBeta P x)
/-- Individual repulsive/attractive vector `u_i^c(x)` for conic obstacle `i` (Eq. (21)). -/
noncomputable def conicIndividualControl (P : ConicNavigationParams E ι) (i : ι) (x : E) : E :=
  P.barrier i (sphericalSep x (P.g i : E)) • (P.xd : E) -
    (deriv (P.barrier i) (sphericalSep x (P.g i : E)) * sphericalSep x (P.xd : E)) •
      (P.g i : E)
/-- Conic feedback control law `u(x)` (Eq. (20)). -/
noncomputable def conicControl (P : ConicNavigationParams E ι) (x : E) : E := by
  classical
  exact if h : ∃ i, P.deltaLo i ≤ sphericalSep x (P.g i : E) ∧
      sphericalSep x (P.g i : E) ≤ P.deltaHi i then
    (P.k₁ / (P.barrier h.choose (sphericalSep x (P.g h.choose : E)) +
      sphericalSep x (P.xd : E)) ^ 2) • conicIndividualControl P h.choose x
  else
    (P.k₁ / (1 + sphericalSep x (P.xd : E)) ^ 2) • (P.xd : E)
private lemma mem_Icc_delta_iff_mem_pNeighborhood (hdim : 3 ≤ Module.finrank ℝ E)
    (P : ConicNavigationParams E ι) (x : sphere (0 : E) 1) (i : ι) :
    (P.deltaLo i ≤ sphericalSep (x : E) (P.g i : E) ∧
      sphericalSep (x : E) (P.g i : E) ≤ P.deltaHi i) ↔
      x ∈ pNeighborhood P.ε (P.U i) :=
  (mem_pNeighborhood_conicObstacle_iff hdim x (P.g i) (P.hξ i).1 P.hε_pos
    (P.ξ_add_arccos_lt_pi hdim i)).symm

private lemma mem_dilation_of_sphericalSep_le_deltaHi (hdim : 3 ≤ Module.finrank ℝ E)
    (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1} {i : ι}
    (hle : sphericalSep (x : E) (P.g i : E) ≤ P.deltaHi i) :
    x ∈ dilation P.ε (P.U i) := by
  by_cases hlo : P.deltaLo i ≤ sphericalSep (x : E) (P.g i : E)
  · exact ((mem_Icc_delta_iff_mem_pNeighborhood hdim P x i).1 ⟨hlo, hle⟩).1
  · push Not at hlo
    have hmemU : x ∈ P.U i := by
      rw [ConicNavigationParams.U, mem_conicObstacle]
      simp only [ConicNavigationParams.deltaLo, sphericalSep_apply] at hlo
      linarith
    exact mem_dilation.2 ⟨⟨x, hmemU⟩,
      (sphericalSetSep_le_of_mem hmemU).trans_eq (sphericalSep_self x.2) |>.trans P.hε_pos.le⟩
private lemma deltaLo_le_of_mem_erodedFreeSpace
    (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1}
    (hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) (i : ι) :
    P.deltaLo i ≤ sphericalSep (x : E) (P.g i : E) := by
  have hni : x ∉ interior (P.U i) := fun h ↦ hx.1 (interior_mono (Set.subset_iUnion P.U i) h)
  rw [ConicNavigationParams.U, notMem_interior_conicObstacle_iff (P.hξ i)] at hni
  simp only [ConicNavigationParams.deltaLo, sphericalSep_apply]; linarith
private lemma obstacleBeta_eq_barrier_of_mem (hdim : 3 ≤ Module.finrank ℝ E)
    (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1} {i : ι}
    (hx : x ∈ pNeighborhood P.ε (P.U i)) :
    obstacleBeta P (x : E) = P.barrier i (sphericalSep (x : E) (P.g i : E)) := by
  classical
  have hex : ∃ j, sphericalSep (x : E) (P.g j : E) ≤ P.deltaHi j :=
    ⟨i, ((mem_Icc_delta_iff_mem_pNeighborhood hdim P x i).2 hx).2⟩
  simp only [obstacleBeta, hex, ↓reduceDIte]
  have hch := mem_dilation_of_sphericalSep_le_deltaHi hdim P hex.choose_spec
  have heq : hex.choose = i := by
    by_contra hne
    exact Set.disjoint_left.1
      (disjoint_dilation_of_nonOverlapping P.hnonOverlap P.hε_pos P.hε_delta hne) hch hx.1
  rw [heq]
private lemma obstacleBeta_eq_one_of_notMem (hdim : 3 ≤ Module.finrank ℝ E)
    (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1}
    (hx_free : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U))
    (hx : ∀ i, x ∉ pNeighborhood P.ε (P.U i)) :
    obstacleBeta P (x : E) = 1 := by
  classical
  have hno : ¬ ∃ i, sphericalSep (x : E) (P.g i : E) ≤ P.deltaHi i := by
    rintro ⟨i, hi⟩
    exact hx i ((mem_Icc_delta_iff_mem_pNeighborhood hdim P x i).1
      ⟨deltaLo_le_of_mem_erodedFreeSpace P hx_free i, hi⟩)
  simp only [obstacleBeta, hno, ↓reduceDIte]
private lemma obstacleBeta_bounds_on_freeSpace (hdim : 3 ≤ Module.finrank ℝ E)
    (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1}
    (hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    0 ≤ obstacleBeta P (x : E) ∧ obstacleBeta P (x : E) ≤ 1 := by
  by_cases hex : ∃ i, x ∈ pNeighborhood P.ε (P.U i)
  · obtain ⟨i, hi⟩ := hex
    rw [obstacleBeta_eq_barrier_of_mem hdim P hi]
    have hIcc := (mem_Icc_delta_iff_mem_pNeighborhood hdim P x i).2 hi
    exact ⟨(P.barrier i).nonneg_of_mem_Icc hIcc, (P.barrier i).le_one_of_mem_Icc hIcc⟩
  · push Not at hex
    rw [obstacleBeta_eq_one_of_notMem hdim P hx hex]
    exact ⟨zero_le_one, le_rfl⟩
private lemma sep_add_beta_pos_on_freeSpace (hdim : 3 ≤ Module.finrank ℝ E)
    (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1}
    (hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    0 < sphericalSep (x : E) (P.xd : E) + obstacleBeta P (x : E) := by
  have hsep_nn := sphericalSep_nonneg x.2 P.xd.2
  have hβ_nn := (obstacleBeta_bounds_on_freeSpace hdim P hx).1
  by_cases hxd : x = P.xd
  · subst hxd
    have hnot : ∀ i, P.xd ∉ pNeighborhood P.ε (P.U i) := fun i hi ↦ P.hxd_safe <|
      mem_dilation.2 ⟨⟨P.g i, mem_combinedUnsafeSet.2 ⟨i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩⟩,
        (csInf_le_csInf ⟨0, by rintro _ ⟨a, _, rfl⟩; exact sphericalSep_nonneg P.xd.2 a.2⟩
          (Set.Nonempty.image (fun a : sphere (0 : E) 1 ↦ sphericalSep (P.xd : E) (a : E))
            ⟨P.g i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩)
          (Set.image_mono fun a ha ↦ mem_combinedUnsafeSet.2 ⟨i, ha⟩)).trans hi.1.2⟩
    rw [obstacleBeta_eq_one_of_notMem hdim P hx hnot]; linarith
  · have hsep_pos : 0 < sphericalSep (x : E) (P.xd : E) := lt_of_le_of_ne hsep_nn fun h0 ↦
      hxd (Subtype.ext ((sphericalSep_eq_zero_iff x.2 P.xd.2).1 h0.symm))
    linarith

private lemma frontier_erodedFreeSpace_eq_iUnion (P : ConicNavigationParams E ι) :
    frontier (erodedFreeSpace 0 (combinedUnsafeSet P.U)) = ⋃ i, frontier (P.U i) := by
  obtain ⟨hδ0, hδpi, hsep_ij⟩ := P.hnonOverlap
  have hcos_lt : Real.cos (2 * P.δ) < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  set r₀ : ℝ := Real.sqrt (2 * (1 - Real.cos (2 * P.δ)))
  have hr₀ : 0 < r₀ := Real.sqrt_pos.2 (by linarith)
  have hdist_sep : ∀ {i j : ι}, i ≠ j → ∀ a ∈ P.U i, ∀ b ∈ P.U j, r₀ ≤ dist a b := by
    intro i j hij a ha b hb
    refine (sq_le_sq₀ hr₀.le dist_nonneg).1 ?_
    rw [Real.sq_sqrt (by linarith), dist_sq_unitSphere_eq]
    linarith [hsep_ij i j hij a ha b hb]
  have hball_one : ∀ x : sphere (0 : E) 1, ∀ {i j : ι},
      (P.U i ∩ Metric.ball x (r₀ / 2)).Nonempty →
      (P.U j ∩ Metric.ball x (r₀ / 2)).Nonempty → i = j := by
    intro x i j ⟨a, haU, haball⟩ ⟨b, hbU, hbball⟩
    by_contra hij
    have h1 := hdist_sep hij a haU b hbU
    have h2 : dist a b ≤ dist a x + dist x b := dist_triangle a x b
    rw [Metric.mem_ball] at haball hbball
    rw [dist_comm b x] at hbball
    linarith
  have hU_closed : IsClosed (combinedUnsafeSet P.U) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    rw [Set.mem_compl_iff, mem_combinedUnsafeSet] at hx; push Not at hx
    by_cases hex : ∃ i, (P.U i ∩ Metric.ball x (r₀ / 2)).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hex
      refine Filter.mem_of_superset
        ((Metric.isOpen_ball.sdiff (isClosed_conicObstacle (P.g i₀) (P.ξ i₀))).mem_nhds
          ⟨Metric.mem_ball_self (half_pos hr₀), hx i₀⟩) ?_
      rintro y ⟨hyball, hynot⟩ hyU
      obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 hyU
      have hjeq : j = i₀ := hball_one x ⟨y, hj, hyball⟩ hi₀
      exact hynot (hjeq ▸ hj)
    · push Not at hex
      refine Filter.mem_of_superset
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr₀)))
        fun y hyball hyU ↦ ?_
      obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 hyU
      exact Set.not_nonempty_iff_eq_empty.2 (hex j) ⟨y, hj, hyball⟩
  have hint_eq : interior (combinedUnsafeSet P.U) = ⋃ i, interior (P.U i) := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (Set.iUnion_subset fun i ↦ interior_mono (Set.subset_iUnion P.U i))
    obtain ⟨i₀, hi₀⟩ := mem_combinedUnsafeSet.1 (interior_subset hx)
    obtain ⟨r, hr0, hrsub⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    refine Set.mem_iUnion.2 ⟨i₀, interior_maximal ?_
      (Metric.isOpen_ball (x := x) (ε := min r (r₀ / 2)))
      (Metric.mem_ball_self (lt_min hr0 (half_pos hr₀)))⟩
    intro y hy
    rw [Metric.mem_ball] at hy
    have hyU : y ∈ combinedUnsafeSet P.U :=
      interior_subset (hrsub (Metric.mem_ball.2 (lt_of_lt_of_le hy (min_le_left _ _))))
    obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 hyU
    have hjeq : j = i₀ :=
      hball_one x ⟨y, hj, Metric.mem_ball.2 (lt_of_lt_of_le hy (min_le_right _ _))⟩
      ⟨x, hi₀, Metric.mem_ball_self (half_pos hr₀)⟩
    exact hjeq ▸ hj
  rw [erodedFreeSpace_zero_eq, frontier_compl,
    (isOpen_interior (s := combinedUnsafeSet P.U)).frontier_eq, hint_eq]
  ext x; simp only [Set.mem_sdiff, Set.mem_iUnion]
  refine ⟨fun ⟨hxcl, hnot⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · have hxU : x ∈ combinedUnsafeSet P.U :=
      hU_closed.closure_subset_iff.2 (Set.iUnion_subset fun i ↦ interior_subset.trans
        (Set.subset_iUnion P.U i)) hxcl
    obtain ⟨i, hi⟩ := mem_combinedUnsafeSet.1 hxU
    refine ⟨i, ?_⟩
    rw [ConicNavigationParams.U, mem_frontier_conicObstacle_iff (P.hξ i)]
    have hnot_i : x ∉ interior (P.U i) := fun hxi ↦ hnot ⟨i, hxi⟩
    rw [ConicNavigationParams.U, notMem_interior_conicObstacle_iff (P.hξ i)] at hnot_i
    exact le_antisymm hnot_i (mem_conicObstacle.1 hi)
  · rw [ConicNavigationParams.U, mem_frontier_conicObstacle_iff (P.hξ i)] at hi
    refine ⟨closure_mono (Set.subset_iUnion _ i)
        (frontier_subset_closure_interior_conicObstacle (P.hξ i) hi), fun ⟨j, hj⟩ ↦ ?_⟩
    have hjeq : j = i := by
      by_contra hne
      have h1 := hdist_sep hne _ (interior_subset hj) _ (mem_conicObstacle.2 hi.ge)
      rw [dist_self] at h1; linarith
    have hxi : x ∈ interior (P.U i) := hjeq ▸ hj
    rw [ConicNavigationParams.U] at hxi
    exact absurd hxi ((notMem_interior_conicObstacle_iff (P.hξ i) x).2 hi.le)
/-- **Lemma 3 (Part 1 — bounds)** (`\label{lemma:properties_scalar_function}`):
`0 ≤ W(x) ≤ k₁` on the free space `M₀`. -/
theorem navigationFunc_bounds (hdim : 3 ≤ Module.finrank ℝ E) (P : ConicNavigationParams E ι)
    {x : sphere (0 : E) 1} (hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    0 ≤ navigationFunc P (x : E) ∧ navigationFunc P (x : E) ≤ P.k₁ := by
  have hsep_nn := sphericalSep_nonneg x.2 P.xd.2
  have hβ_nn := (obstacleBeta_bounds_on_freeSpace hdim P hx).1
  have hden_pos := sep_add_beta_pos_on_freeSpace hdim P hx
  refine ⟨div_nonneg (mul_nonneg P.hk₁.le hsep_nn) hden_pos.le, ?_⟩
  rw [navigationFunc, div_le_iff₀ hden_pos]
  nlinarith [P.hk₁]
/-- **Lemma 3 (Part 1 — positive definiteness)** (`\label{lemma:properties_scalar_function}`):
`W(x) = 0 ↔ x = x_d` on `M₀`. -/
theorem navigationFunc_eq_zero_iff (hdim : 3 ≤ Module.finrank ℝ E)
    (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1}
    (hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    navigationFunc P (x : E) = 0 ↔ x = P.xd := by
  have hden_pos := sep_add_beta_pos_on_freeSpace hdim P hx
  rw [navigationFunc, div_eq_zero_iff, mul_eq_zero, or_iff_left hden_pos.ne',
    or_iff_right P.hk₁.ne', sphericalSep_eq_zero_iff x.2 P.xd.2, ← Subtype.ext_iff]
/-- **Lemma 3 (Part 2 — maximum on boundary)** (`\label{lemma:properties_scalar_function}`):
`W(x) = k₁ ↔ x ∈ ∂M₀` on `M₀`. -/
theorem navigationFunc_eq_max_iff (hdim : 3 ≤ Module.finrank ℝ E)
    (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1}
    (hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    navigationFunc P (x : E) = P.k₁ ↔ x ∈ frontier (erodedFreeSpace 0 (combinedUnsafeSet P.U)) := by
  have hden_pos := sep_add_beta_pos_on_freeSpace hdim P hx
  have hβ_zero : navigationFunc P (x : E) = P.k₁ ↔ obstacleBeta P (x : E) = 0 := by
    rw [navigationFunc, div_eq_iff hden_pos.ne']
    constructor
    · intro heq; nlinarith [P.hk₁]
    · intro h0; rw [h0]; ring
  rw [hβ_zero, frontier_erodedFreeSpace_eq_iUnion, Set.mem_iUnion]
  refine ⟨fun h0 ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · by_cases hex : ∃ i, x ∈ pNeighborhood P.ε (P.U i)
    · obtain ⟨i, hi⟩ := hex
      rw [obstacleBeta_eq_barrier_of_mem hdim P hi] at h0
      have hIcc := (mem_Icc_delta_iff_mem_pNeighborhood hdim P x i).2 hi
      have hlo := ((P.barrier i).eq_zero_iff_of_mem_Icc hIcc).1 h0
      refine ⟨i, ?_⟩
      rw [ConicNavigationParams.U, mem_frontier_conicObstacle_iff (P.hξ i)]
      simp only [sphericalSep_apply] at hlo
      linarith
    · push Not at hex
      rw [obstacleBeta_eq_one_of_notMem hdim P hx hex] at h0
      exact absurd h0 one_ne_zero
  · rw [ConicNavigationParams.U, mem_frontier_conicObstacle_iff (P.hξ i)] at hi
    have hmem : x ∈ pNeighborhood P.ε (P.U i) := by
      refine (mem_Icc_delta_iff_mem_pNeighborhood hdim P x i).1 ?_
      simp only [ConicNavigationParams.deltaLo, ConicNavigationParams.deltaHi, sphericalSep_apply,
        hi, le_rfl, true_and, sub_le_sub_iff_left]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (P.hξ i).1.le
        (P.ξ_add_arccos_lt_pi hdim i).le (by linarith [P.arccos_one_sub_ε_pos])
    rw [obstacleBeta_eq_barrier_of_mem hdim P hmem]
    have heq_lo : sphericalSep (x : E) (P.g i : E) = P.deltaLo i := by
      simp [ConicNavigationParams.deltaLo, sphericalSep_apply, hi]
    rw [heq_lo]
    exact (P.barrier i).map_lo
private lemma exists_local_beta_formula (hdim : 3 ≤ Module.finrank ℝ E)
    (P : ConicNavigationParams E ι) (x : sphere (0 : E) 1) :
    ∃ r > 0, (∃ i₀, x ∈ dilation (P.ε + (1 - Real.cos P.δ - P.ε) / 2) (P.U i₀) ∧
        ∀ y ∈ Metric.ball (x : E) r,
          obstacleBeta P y = (P.barrier i₀).extend (sphericalSep y (P.g i₀ : E))) ∨
      ((∀ i₀, x ∉ dilation (P.ε + (1 - Real.cos P.δ - P.ε) / 2) (P.U i₀)) ∧
        ∀ y ∈ Metric.ball (x : E) r, obstacleBeta P y = 1) := by
  classical
  have hcos_gap : ∀ (i : ι) (γ : ℝ), 0 < γ →
      P.ξ i + Real.arccos (1 - P.ε) + 2 * γ ≤ Real.arccos ⟪(x : E), (P.g i : E)⟫ →
      P.deltaHi i + 2 * Real.sin γ ^ 2 ≤ sphericalSep (x : E) (P.g i : E) := by
    intro i γ hγ hle
    set u := P.ξ i + Real.arccos (1 - P.ε)
    have hu0 : 0 < u := by linarith [(P.hξ i).1, P.arccos_one_sub_ε_pos]
    have hupi : u + 2 * γ ≤ Real.pi := hle.trans (Real.arccos_le_pi _)
    have hcos_arc : Real.cos (Real.arccos ⟪(x : E), (P.g i : E)⟫) = ⟪(x : E), (P.g i : E)⟫ :=
      cos_arccos_inner_sphere x (P.g i)
    have hmono := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (Real.arccos_le_pi _) hle
    rw [hcos_arc] at hmono
    have hsub : Real.cos u - Real.cos (u + 2 * γ) = 2 * Real.sin (u + γ) * Real.sin γ := by
      have h1 : Real.cos u = Real.cos ((u + γ) - γ) := by congr 1; ring
      have h2 : Real.cos (u + 2 * γ) = Real.cos ((u + γ) + γ) := by congr 1; ring
      rw [h1, h2, Real.cos_sub (u + γ) γ, Real.cos_add (u + γ) γ]; ring
    have hsin_ge : Real.sin γ ≤ Real.sin (u + γ) := by
      by_cases hmid : u + γ ≤ Real.pi / 2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hmid (by linarith)
      · push Not at hmid
        rw [← Real.sin_pi_sub (u + γ)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have hsinγ_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
    simp only [ConicNavigationParams.deltaHi, sphericalSep_apply]
    nlinarith
  set η : ℝ := (1 - Real.cos P.δ - P.ε) / 2
  have hη : 0 < η := by
    have hlt := P.hε_delta; dsimp [η]; linarith
  by_cases hex : ∃ i₀, x ∈ dilation (P.ε + η) (P.U i₀)
  · obtain ⟨i₀, hi₀⟩ := hex
    set γ : ℝ := (P.δ - Real.arccos (1 - P.ε)) / 2
    have hγ : 0 < γ := by
      have hlt := P.arccos_one_sub_ε_lt_δ; dsimp [γ]; linarith
    have hj_gap : ∀ j, j ≠ i₀ →
        P.deltaHi j + 2 * Real.sin γ ^ 2 ≤ sphericalSep (x : E) (P.g j : E) := by
      intro j hjne
      refine hcos_gap j γ hγ ?_
      have hd_j : 1 - Real.cos P.δ ≤ sphericalSetSep x (P.U j) := by
        by_contra! hlt
        set ε' := max (P.ε + η) (sphericalSetSep x (P.U j))
        have hε'0 : 0 < ε' := lt_of_lt_of_le (by linarith [P.hε_pos]) (le_max_left _ _)
        have hε'δ : ε' < 1 - Real.cos P.δ := by
          refine max_lt ?_ hlt
          have hlt2 := P.hε_delta; dsimp [η]; linarith
        have hdisj : Disjoint (dilation ε' (conicObstacle (P.g i₀) (P.ξ i₀)))
            (dilation ε' (conicObstacle (P.g j) (P.ξ j))) :=
          disjoint_dilation_of_nonOverlapping P.hnonOverlap hε'0 hε'δ hjne.symm
        exact Set.disjoint_left.1 hdisj ⟨hi₀.1, hi₀.2.trans (le_max_left _ _)⟩
          ⟨⟨P.g j, self_mem_conicObstacle (P.g j) (P.hξ j)⟩, le_max_right _ _⟩
      rw [ConicNavigationParams.U, sphericalSetSep_conicObstacle hdim x (P.g j) (P.hξ j)] at hd_j
      split_ifs at hd_j with hle
      · have hδ_pi : P.δ < Real.pi := by linarith [P.hnonOverlap.2.1, Real.pi_pos]
        linarith [cos_lt_one_of_Ioo ⟨P.hnonOverlap.1, hδ_pi⟩]
      · have harc_le := ConicNavigationParams.le_arccos_sub_of_cos_le (t := P.δ) (P.hξ j).2.le
          (by linarith [P.hnonOverlap.2.1, Real.pi_pos]) hle (by linarith [hd_j])
        dsimp [γ]; linarith
    have hsinγ_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ (by
      dsimp [γ]; linarith [P.hnonOverlap.2.1, Real.arccos_nonneg (1 - P.ε), Real.pi_pos])
    refine ⟨Real.sin γ ^ 2, sq_pos_of_ne_zero hsinγ_pos.ne', Or.inl ⟨i₀, hi₀, fun y hy ↦ ?_⟩⟩
    have hy_close : ∀ i, |sphericalSep y (P.g i : E) - sphericalSep (x : E) (P.g i : E)| <
        Real.sin γ ^ 2 := fun i ↦ by
      have hlip := (lipschitzWith_sphericalSep (P.g i).2).dist_le_mul y (x : E)
      have hdist : dist y (x : E) < Real.sin γ ^ 2 := Metric.mem_ball.1 hy
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at hlip
      exact lt_of_le_of_lt hlip hdist
    have hno_other : ∀ j, j ≠ i₀ → P.deltaHi j < sphericalSep y (P.g j : E) := fun j hjne ↦ by
      have := abs_sub_lt_iff.1 (hy_close j)
      linarith [hj_gap j hjne, sq_pos_of_ne_zero hsinγ_pos.ne']
    by_cases hy_i₀ : sphericalSep y (P.g i₀ : E) ≤ P.deltaHi i₀
    · have hex_y : ∃ i, sphericalSep y (P.g i : E) ≤ P.deltaHi i := ⟨i₀, hy_i₀⟩
      have hch : hex_y.choose = i₀ := by
        by_contra hne
        linarith [hno_other hex_y.choose hne, hex_y.choose_spec]
      simp only [obstacleBeta, hex_y, ↓reduceDIte]
      rw [hch]
      dsimp only [ConicBarrier.extend, ConicNavigationParams.deltaHi] at hy_i₀ ⊢
      split_ifs; rfl
    · have hno_y : ¬ ∃ i, sphericalSep y (P.g i : E) ≤ P.deltaHi i := by
        rintro ⟨j, hj⟩
        by_cases hji : j = i₀
        · subst hji; exact hy_i₀ hj
        · linarith [hno_other j hji, hj]
      simp only [obstacleBeta, hno_y, ↓reduceDIte]
      dsimp only [ConicBarrier.extend, ConicNavigationParams.deltaHi] at hy_i₀ ⊢
      split_ifs; rfl
  · push Not at hex
    have hεη_lt : P.ε + η < 1 := by
      have hcos_nn : 0 ≤ Real.cos P.δ := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [P.hnonOverlap.1, Real.pi_pos], P.hnonOverlap.2.1⟩
      have h1 := P.ε_lt_one; have h2 := P.hε_delta; dsimp [η]; linarith
    set γ : ℝ := (Real.arccos (1 - (P.ε + η)) - Real.arccos (1 - P.ε)) / 2
    have hγ : 0 < γ := by
      have hlt := Real.arccos_lt_arccos (x := 1 - (P.ε + η)) (y := 1 - P.ε)
        (by linarith [hεη_lt]) (by linarith) (by linarith [P.hε_pos])
      rw [show γ = (Real.arccos (1 - (P.ε + η)) - Real.arccos (1 - P.ε)) / 2 from rfl]
      linarith
    have hi_gap : ∀ i, P.deltaHi i + 2 * Real.sin γ ^ 2 ≤ sphericalSep (x : E) (P.g i : E) := by
      intro i
      refine hcos_gap i γ hγ ?_
      have hd_i : P.ε + η < sphericalSetSep x (P.U i) := by
        have hnot := hex i; rw [mem_dilation] at hnot; push Not at hnot
        exact hnot ⟨P.g i, self_mem_conicObstacle (P.g i) (P.hξ i)⟩
      rw [ConicNavigationParams.U, sphericalSetSep_conicObstacle hdim x (P.g i) (P.hξ i)] at hd_i
      split_ifs at hd_i with hle
      · linarith [P.hε_pos]
      · have hcos_arc : Real.cos (Real.arccos (1 - (P.ε + η))) = 1 - (P.ε + η) :=
          Real.cos_arccos (by linarith [hεη_lt]) (by linarith [P.hε_pos])
        have harc_le := ConicNavigationParams.le_arccos_sub_of_cos_le
          (t := Real.arccos (1 - (P.ε + η))) (P.hξ i).2.le
          (Real.arccos_le_pi _) hle (by linarith [hd_i, hcos_arc])
        rw [show γ = (Real.arccos (1 - (P.ε + η)) - Real.arccos (1 - P.ε)) / 2 from rfl]
        linarith
    have hsinγ_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ (by
      rw [show γ = (Real.arccos (1 - (P.ε + η)) - Real.arccos (1 - P.ε)) / 2 from rfl]
      linarith [Real.arccos_le_pi (1 - (P.ε + η)), Real.arccos_nonneg (1 - P.ε), Real.pi_pos])
    refine ⟨Real.sin γ ^ 2, sq_pos_of_ne_zero hsinγ_pos.ne', Or.inr ⟨hex, fun y hy ↦ ?_⟩⟩
    have hno_y : ¬ ∃ i, sphericalSep y (P.g i : E) ≤ P.deltaHi i := by
      rintro ⟨i, hhi⟩
      have hlip := (lipschitzWith_sphericalSep (P.g i).2).dist_le_mul y (x : E)
      have hdist : dist y (x : E) < Real.sin γ ^ 2 := Metric.mem_ball.1 hy
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at hlip
      have hcl := abs_sub_lt_iff.1 (lt_of_le_of_lt hlip hdist)
      linarith [hi_gap i, sq_pos_of_ne_zero hsinγ_pos.ne']
    simp only [obstacleBeta, hno_y, ↓reduceDIte]
private lemma contDiff_sphericalSep_right (a : E) :
    ContDiff ℝ 2 (fun y : E ↦ sphericalSep y a) := by
  have heq : (fun y : E ↦ sphericalSep y a) = fun y ↦ 1 - innerSL ℝ a y := by
    ext y; simp [sphericalSep_apply, real_inner_comm]
  rw [heq]
  exact contDiff_const.sub (innerSL ℝ a).contDiff
private lemma exists_open_nhds_contDiffOn_beta (hdim : 3 ≤ Module.finrank ℝ E)
    (P : ConicNavigationParams E ι) (x : sphere (0 : E) 1)
    (hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    ∃ V : Set E, IsOpen V ∧ (x : E) ∈ V ∧ ContDiffOn ℝ 2 (obstacleBeta P) V := by
  obtain ⟨r, hr0, hloc⟩ := exists_local_beta_formula hdim P x
  rcases hloc with ⟨i₀, _, hi₀⟩ | ⟨_, hconst⟩
  · obtain ⟨W, hW_open, hW_sub, hW_cd⟩ :=
      (P.barrier i₀).exists_open_contDiffOn_extend (P.deltaLo_lt_deltaHi hdim i₀)
    have hx_mem_W : sphericalSep (x : E) (P.g i₀ : E) ∈ W :=
      hW_sub (deltaLo_le_of_mem_erodedFreeSpace P hx i₀)
    let V : Set E := Metric.ball (x : E) r ∩ (fun y : E ↦ sphericalSep y (P.g i₀ : E)) ⁻¹' W
    refine ⟨V, Metric.isOpen_ball.inter
        (hW_open.preimage (contDiff_sphericalSep_right _).continuous),
      ⟨Metric.mem_ball_self hr0, hx_mem_W⟩, ?_⟩
    refine (hW_cd.comp (contDiff_sphericalSep_right (P.g i₀ : E)).contDiffOn
      Set.inter_subset_right).congr fun y hy ↦ hi₀ y hy.1
  · refine ⟨Metric.ball (x : E) r, Metric.isOpen_ball, Metric.mem_ball_self hr0,
      contDiffOn_const.congr hconst⟩
/-- **Lemma 3 (Part 3 — `C²` regularity)** (`\label{lemma:properties_scalar_function}`):
`W(x)` is twice continuously differentiable on an open ambient neighborhood of `M₀`. -/
theorem contDiffOn_navigationFunc_ambient (hdim : 3 ≤ Module.finrank ℝ E)
    (P : ConicNavigationParams E ι) :
    ∃ W : Set E, IsOpen W ∧ Subtype.val '' erodedFreeSpace 0 (combinedUnsafeSet P.U) ⊆ W ∧
      ContDiffOn ℝ 2 (navigationFunc P) W := by
  have hpt : ∀ x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U),
      ∃ V : Set E, IsOpen V ∧ (x : E) ∈ V ∧ ContDiffOn ℝ 2 (navigationFunc P) V := by
    intro x hx
    obtain ⟨V₀, hV₀_open, hxV₀, hβ_cd⟩ := exists_open_nhds_contDiffOn_beta hdim P x hx
    have hden_cd : ContDiffOn ℝ 2 (fun y : E ↦ sphericalSep y (P.xd : E) + obstacleBeta P y) V₀ :=
      (contDiff_sphericalSep_right (P.xd : E)).contDiffOn.add hβ_cd
    have hden_pos := sep_add_beta_pos_on_freeSpace hdim P hx
    have hden_ne : ∀ᶠ y in 𝓝 (x : E), sphericalSep y (P.xd : E) + obstacleBeta P y ≠ 0 :=
      ((hden_cd.continuousOn.continuousAt (hV₀_open.mem_nhds hxV₀)).eventually
        (lt_mem_nhds hden_pos)).mono fun _ hy ↦ hy.ne'
    obtain ⟨V₁, hV₁_sub, hV₁_open, hxV₁⟩ := _root_.eventually_nhds_iff.1 hden_ne
    refine ⟨V₀ ∩ V₁, hV₀_open.inter hV₁_open, ⟨hxV₀, hxV₁⟩, ?_⟩
    exact ((contDiffOn_const (c := P.k₁)).mul
      (contDiff_sphericalSep_right (P.xd : E)).contDiffOn).div
      (hden_cd.mono Set.inter_subset_left) fun y hy ↦ hV₁_sub y hy.2
  choose V hV_open hxV hV_cd using hpt
  let W : Set E := ⋃ x, ⋃ hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U), V x hx
  refine ⟨W, isOpen_iUnion fun x ↦ isOpen_iUnion fun hx ↦ hV_open x hx, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hx, hxV x hx⟩⟩
  · refine contDiffOn_of_locally_contDiffOn fun y hy ↦ ?_
    obtain ⟨(x : sphere (0 : E) 1), hx, hyV⟩ := Set.mem_iUnion₂.1 hy
    have hsub : W ∩ V x hx ⊆ V x hx := Set.inter_subset_right
    exact ⟨V x hx, hV_open x hx, hyV, (hV_cd x hx).mono hsub⟩
private lemma hasFDerivAt_sphericalSep (a x : E) :
    HasFDerivAt (fun y : E ↦ sphericalSep y a) (-innerSL ℝ a) x := by
  have h1 : HasFDerivAt (fun y : E ↦ ⟪y, a⟫) (innerSL ℝ a) x := by
    convert (innerSL ℝ a).hasFDerivAt (x := x) using 1
    ext y; exact real_inner_comm a y
  have h0 : HasFDerivAt (fun _ : E ↦ (1 : ℝ)) (0 : E →L[ℝ] ℝ) (x := x) :=
    hasFDerivAt_const (1 : ℝ) (x := x)
  have hfn : (fun y : E ↦ sphericalSep y a) = (fun _ : E ↦ (1 : ℝ)) - fun y : E ↦ ⟪y, a⟫ := by
    ext y; simp [sphericalSep_apply, real_inner_comm]
  rw [hfn]
  convert h0.sub h1 using 1
  exact (zero_sub (innerSL ℝ a)).symm

private lemma fderiv_navigationFunc_of_hasFDerivAt_beta (hdim : 3 ≤ Module.finrank ℝ E)
    (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1}
    (hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U))
    {fβ' : E →L[ℝ] ℝ} (hd_β : HasFDerivAt (obstacleBeta P) fβ' (x : E)) (v : E) :
    fderiv ℝ (navigationFunc P) (x : E) v =
      -(P.k₁ * (obstacleBeta P (x : E) * ⟪(P.xd : E), v⟫ +
        sphericalSep (x : E) (P.xd : E) * fβ' v)) /
        (sphericalSep (x : E) (P.xd : E) + obstacleBeta P (x : E)) ^ 2 := by
  have hden_pos := sep_add_beta_pos_on_freeSpace hdim P hx
  have hd_xd := hasFDerivAt_sphericalSep (P.xd : E) (x : E)
  have hd_inv := (hasDerivAt_inv hden_pos.ne').comp_hasFDerivAt (x : E) (hd_xd.add hd_β)
  have hd_W := (hd_xd.const_mul P.k₁).mul hd_inv
  have hfn : navigationFunc P = (fun y ↦ P.k₁ * sphericalSep y (P.xd : E)) *
      (fun y ↦ y⁻¹) ∘ ((fun y ↦ sphericalSep y (P.xd : E)) + obstacleBeta P) := by
    ext y; simp [navigationFunc, div_eq_mul_inv]
  rw [hfn, hd_W.fderiv]
  simp only [add_apply, smul_apply, neg_apply, innerSL_apply_apply,
    smul_eq_mul, Function.comp_apply, Pi.add_apply]
  field_simp [hden_pos.ne']
  ring

/-- Ambient gradient identity `∇W(x) = -u(x)` (Eqs. (13) and (20)) on `M₀`. -/
theorem fderiv_navigationFunc_apply (hdim : 3 ≤ Module.finrank ℝ E)
    (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1}
    (hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) (v : E) :
    fderiv ℝ (navigationFunc P) (x : E) v = -⟪conicControl P (x : E), v⟫ := by
  classical
  have hden_pos := sep_add_beta_pos_on_freeSpace hdim P hx
  obtain ⟨r, hr0, hloc⟩ := exists_local_beta_formula hdim P x
  set η : ℝ := (1 - Real.cos P.δ - P.ε) / 2
  have hη : 0 < η := by
    have hlt := P.hε_delta; dsimp [η]; linarith
  by_cases hex : ∃ i, x ∈ pNeighborhood P.ε (P.U i)
  · obtain ⟨i, hi⟩ := hex
    have hIcc := (mem_Icc_delta_iff_mem_pNeighborhood hdim P x i).2 hi
    have hβ_eq : obstacleBeta P (x : E) = P.barrier i (sphericalSep (x : E) (P.g i : E)) :=
      obstacleBeta_eq_barrier_of_mem hdim P hi
    have hctrl_eq : conicControl P (x : E) =
        (P.k₁ / (P.barrier i (sphericalSep (x : E) (P.g i : E)) +
          sphericalSep (x : E) (P.xd : E)) ^ 2) • conicIndividualControl P i (x : E) := by
      have hex' : ∃ j, P.deltaLo j ≤ sphericalSep (x : E) (P.g j : E) ∧
          sphericalSep (x : E) (P.g j : E) ≤ P.deltaHi j := ⟨i, hIcc⟩
      have hch : hex'.choose = i := by
        by_contra hne
        exact Set.disjoint_left.1 (P.disjoint_pNeighborhood hne)
          ((mem_Icc_delta_iff_mem_pNeighborhood hdim P x hex'.choose).1 hex'.choose_spec) hi
      simp only [conicControl, hex', ↓reduceDIte]
      rw [hch]
    have hβ_local : obstacleBeta P =ᶠ[𝓝 (x : E)]
        fun y ↦ (P.barrier i).extend (sphericalSep y (P.g i : E)) := by
      have hxi_dil : x ∈ dilation (P.ε + η) (P.U i) := ⟨hi.1.1, by linarith [hi.1.2, hη]⟩
      rcases hloc with ⟨i₀, hi₀_dil, hi₀⟩ | ⟨hnot_dil, _⟩
      · have hi₀_eq : i₀ = i := by
          by_contra hne
          exact Set.disjoint_left.1
            (disjoint_dilation_of_nonOverlapping P.hnonOverlap (by linarith [P.hε_pos, hη])
              (by dsimp [η] at hη ⊢; linarith [P.hε_delta]) hne)
            hi₀_dil hxi_dil
        subst hi₀_eq
        exact eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0)) hi₀
      · exact absurd hxi_dil (hnot_dil i)
    have hd_β := (((P.barrier i).hasDerivAt_extend_of_mem_Icc hIcc).comp_hasFDerivAt
      (x : E) (hasFDerivAt_sphericalSep (P.g i : E) (x : E))).congr_of_eventuallyEq hβ_local
    rw [fderiv_navigationFunc_of_hasFDerivAt_beta hdim P hx hd_β v, hctrl_eq]
    simp only [smul_apply, neg_apply, innerSL_apply_apply,
      smul_eq_mul, hβ_eq, conicIndividualControl, inner_sub_left, real_inner_smul_left]
    field_simp [hden_pos.ne']
    ring
  · push Not at hex
    have hβ_eq : obstacleBeta P (x : E) = 1 := obstacleBeta_eq_one_of_notMem hdim P hx hex
    have hctrl_eq : conicControl P (x : E) =
        (P.k₁ / (1 + sphericalSep (x : E) (P.xd : E)) ^ 2) • (P.xd : E) := by
      have hno : ¬ ∃ i, P.deltaLo i ≤ sphericalSep (x : E) (P.g i : E) ∧
          sphericalSep (x : E) (P.g i : E) ≤ P.deltaHi i := by
        rintro ⟨i, hi⟩; exact hex i ((mem_Icc_delta_iff_mem_pNeighborhood hdim P x i).1 hi)
      simp only [conicControl, hno, ↓reduceDIte]
    have hβ_local : obstacleBeta P =ᶠ[𝓝 (x : E)] fun _ ↦ 1 := by
      rcases hloc with ⟨i₀, _, hi₀⟩ | ⟨_, hconst⟩
      · have hgt_hi : P.deltaHi i₀ < sphericalSep (x : E) (P.g i₀ : E) := by
          by_contra! hle
          refine hex i₀ ((mem_Icc_delta_iff_mem_pNeighborhood hdim P x i₀).1
            ⟨deltaLo_le_of_mem_erodedFreeSpace P hx i₀, hle⟩)
        have hev_gt : ∀ᶠ y in 𝓝 (x : E), P.deltaHi i₀ < sphericalSep y (P.g i₀ : E) :=
          ((contDiff_sphericalSep_right (P.g i₀ : E)).continuous.continuousAt).eventually
            (lt_mem_nhds hgt_hi)
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0), hev_gt] with
          y hy hygt
        rw [hi₀ y hy]
        dsimp only [ConicBarrier.extend, ConicNavigationParams.deltaHi] at hygt ⊢
        split_ifs <;> linarith
      · exact eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0)) hconst
    have hd_β : HasFDerivAt (obstacleBeta P) (0 : E →L[ℝ] ℝ) (x : E) :=
      (hasFDerivAt_const (1 : ℝ) (x : E)).congr_of_eventuallyEq hβ_local
    rw [fderiv_navigationFunc_of_hasFDerivAt_beta hdim P hx hd_β v, hctrl_eq]
    simp only [zero_apply, hβ_eq, real_inner_smul_left]
    field_simp [hden_pos.ne']
    ring
/-- Projected negative-gradient identity `P(x) u(x) = -P(x) ∇W(x)` (Eq. (13)). -/
theorem sphereProj_conicControl_eq_neg_fderiv (hdim : 3 ≤ Module.finrank ℝ E)
    (P : ConicNavigationParams E ι) {x : sphere (0 : E) 1}
    (hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) (v : E) :
    fderiv ℝ (navigationFunc P) (x : E) (sphereProj (x : E) v) =
      -⟪sphereProj (x : E) (conicControl P (x : E)), v⟫ := by
  have hsym : ⟪conicControl P (x : E), sphereProj (x : E) v⟫ =
      ⟪sphereProj (x : E) (conicControl P (x : E)), v⟫ :=
    (isSymmetric_sphereProj (x : E) (conicControl P (x : E)) v).symm
  rw [fderiv_navigationFunc_apply hdim P hx (sphereProj (x : E) v), hsym]
end ConicNavigation
/-! ### Concrete Intended-Domain Witness on `S³` (Section 7.3) -/
section Section73Witness

/-- The seven unit obstacle centers on `S³` in Section 7.3 (`±e₁, ±e₂, ±e₃, -e₀`). -/
noncomputable def section73G : Fin 7 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  | 0 => ⟨EuclideanSpace.single 1 1, by simp⟩
  | 1 => ⟨EuclideanSpace.single 2 1, by simp⟩
  | 2 => ⟨EuclideanSpace.single 3 1, by simp⟩
  | 3 => -⟨EuclideanSpace.single 1 1, by simp⟩
  | 4 => -⟨EuclideanSpace.single 2 1, by simp⟩
  | 5 => -⟨EuclideanSpace.single 3 1, by simp⟩
  | 6 => -⟨EuclideanSpace.single 0 1, by simp⟩

private lemma section73G_inner_nonpos {i j : Fin 7} (hij : i ≠ j) :
    ⟪(section73G i : EuclideanSpace ℝ (Fin 4)), (section73G j : EuclideanSpace ℝ (Fin 4))⟫ ≤ 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [section73G, EuclideanSpace.inner_single_right]

private lemma cos_add_arccos_le_inner_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a x b : sphere (0 : E) 1) :
    Real.cos (Real.arccos ⟪(a : E), (x : E)⟫ + Real.arccos ⟪(b : E), (x : E)⟫) ≤
      ⟪(a : E), (b : E)⟫ := by
  set α := Real.arccos ⟪(a : E), (x : E)⟫
  set β := Real.arccos ⟪(b : E), (x : E)⟫
  have hα : Real.cos α = ⟪(x : E), (a : E)⟫ := by
    rw [real_inner_comm]; exact cos_arccos_inner_sphere a x
  have hβ : Real.cos β = ⟪(x : E), (b : E)⟫ := by
    rw [real_inner_comm]; exact cos_arccos_inner_sphere b x
  have hu_norm : ‖sphereProj (x : E) (a : E)‖ = Real.sin α :=
    (sq_eq_sq₀ (norm_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _))).1 (by
      rw [norm_sphereProj_sq x.2, norm_eq_of_mem_sphere a, one_pow, ← hα]
      linear_combination -Real.cos_sq_add_sin_sq α)
  have hv_norm : ‖sphereProj (x : E) (b : E)‖ = Real.sin β :=
    (sq_eq_sq₀ (norm_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _))).1 (by
      rw [norm_sphereProj_sq x.2, norm_eq_of_mem_sphere b, one_pow, ← hβ]
      linear_combination -Real.cos_sq_add_sin_sq β)
  have hab_eq : ⟪(a : E), (b : E)⟫ =
      Real.cos α * Real.cos β + ⟪sphereProj (x : E) (a : E), sphereProj (x : E) (b : E)⟫ := by
    have ha_d : (a : E) = Real.cos α • (x : E) + sphereProj (x : E) (a : E) := by
      simp [sphereProj_apply, hα]
    have hb_d : (b : E) = Real.cos β • (x : E) + sphereProj (x : E) (b : E) := by
      simp [sphereProj_apply, hβ]
    conv_lhs => rw [ha_d, hb_d]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      inner_self_eq_one_sphere x, real_inner_comm (sphereProj (x : E) (b : E)) (x : E),
      inner_sphereProj_self_of_mem x.2 (b : E), inner_sphereProj_self_of_mem x.2 (a : E)]; ring
  have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (sphereProj (x : E) (a : E))
    (sphereProj (x : E) (b : E)))
  rw [hu_norm, hv_norm] at hcs; rw [Real.cos_add, hab_eq]; linarith

/-- Concrete `S³` conic navigation parameter bundle from Section 7.3 (lines 751–761):
`x_d = [1, 0, 0, 0]ᵀ`, `7` conic obstacles with `ξ_i = π / 12`, `δ = π / 6`, `ε = 1 / 8`,
`k₁ = 1`, and cubic barriers. -/
noncomputable def section73ConicParams :
    ConicNavigationParams (EuclideanSpace ℝ (Fin 4)) (Fin 7) where
  xd := ⟨EuclideanSpace.single 0 1, by simp⟩
  g := section73G
  ξ _ := Real.pi / 12
  hξ _ := ⟨by positivity, by linarith [Real.pi_pos]⟩
  δ := Real.pi / 6
  hnonOverlap := by
    refine ⟨by positivity, by linarith [Real.pi_pos], fun i j hij a ha b hb ↦ ?_⟩
    rw [show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    have harc_le : ∀ (u v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Real.cos (Real.pi / 12) ≤
          ⟪(u : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ →
        Real.arccos ⟪(v : EuclideanSpace ℝ (Fin 4)), (u : EuclideanSpace ℝ (Fin 4))⟫ ≤
          Real.pi / 12 := fun u v huv ↦ by
      by_contra! hlt
      have hcm := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (Real.arccos_le_pi _) hlt
      rw [cos_arccos_inner_sphere, real_inner_comm] at hcm; linarith
    have ha_ang := harc_le a (section73G i) (mem_conicObstacle.1 ha)
    have hb_ang := harc_le b (section73G j) (mem_conicObstacle.1 hb)
    have hagj : 5 * Real.pi / 12 ≤ Real.arccos
        ⟪(section73G j : EuclideanSpace ℝ (Fin 4)), (a : EuclideanSpace ℝ (Fin 4))⟫ := by
      by_contra! hlt
      have hnn := add_nonneg (Real.arccos_nonneg
        ⟪(section73G i : EuclideanSpace ℝ (Fin 4)), (a : EuclideanSpace ℝ (Fin 4))⟫)
        (Real.arccos_nonneg
          ⟪(section73G j : EuclideanSpace ℝ (Fin 4)), (a : EuclideanSpace ℝ (Fin 4))⟫)
      have hpos := Real.cos_pos_of_mem_Ioo (x :=
        Real.arccos ⟪(section73G i : EuclideanSpace ℝ (Fin 4)), (a : EuclideanSpace ℝ (Fin 4))⟫ +
          Real.arccos ⟪(section73G j : EuclideanSpace ℝ (Fin 4)), (a : EuclideanSpace ℝ (Fin 4))⟫)
        ⟨by linarith, by linarith⟩
      have htri := cos_add_arccos_le_inner_sphere (section73G i) a (section73G j)
      linarith [section73G_inner_nonpos hij]
    have hab_ang : Real.pi / 3 ≤
        Real.arccos ⟪(a : EuclideanSpace ℝ (Fin 4)), (b : EuclideanSpace ℝ (Fin 4))⟫ := by
      by_contra! hlt
      have hcm1 := Real.cos_lt_cos_of_nonneg_of_le_pi
        (add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)) (by linarith [Real.pi_pos])
        (by linarith : Real.arccos
            ⟪(a : EuclideanSpace ℝ (Fin 4)), (b : EuclideanSpace ℝ (Fin 4))⟫ +
          Real.arccos ⟪(section73G j : EuclideanSpace ℝ (Fin 4)), (b : EuclideanSpace ℝ (Fin 4))⟫ <
          5 * Real.pi / 12)
      have hcm2 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Real.arccos_le_pi _) hagj
      rw [cos_arccos_inner_sphere, real_inner_comm] at hcm2
      linarith [cos_add_arccos_le_inner_sphere a b (section73G j)]
    have hcm := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Real.arccos_le_pi _) hab_ang
    rw [cos_arccos_inner_sphere, Real.cos_pi_div_three] at hcm; exact hcm
  ε := 1 / 8
  hε_pos := by norm_num
  hε_delta := by
    rw [Real.cos_pi_div_six]
    have hsqrt : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  hxd_safe := by
    rw [mem_dilation, not_and_or, not_le]; right
    have hdim4 : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
    have hsin_lt : Real.sin (Real.pi / 12) < 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hcos_pos : 0 < Real.cos (Real.pi / 12) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hinner_xd : ∀ i : Fin 7,
        ⟪((⟨EuclideanSpace.single 0 1, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)), (section73G i : EuclideanSpace ℝ (Fin 4))⟫ =
        if i = 6 then -1 else 0 := fun i ↦ by
      fin_cases i <;>
        simp [section73G, coe_neg_sphere, inner_neg_right, EuclideanSpace.inner_single_right]
    have hlt_all : ∀ i : Fin 7, 1 / 2 < sphericalSetSep
        (⟨EuclideanSpace.single 0 1, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (conicObstacle (section73G i) (Real.pi / 12)) := fun i ↦ by
      rw [sphericalSetSep_conicObstacle hdim4 _ (section73G i)
        ⟨by positivity, by linarith [Real.pi_pos]⟩]
      change 1 / 2 < if Real.cos (Real.pi / 12) ≤
          ⟪((⟨EuclideanSpace.single 0 1, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4)), (section73G i : EuclideanSpace ℝ (Fin 4))⟫ then _ else _
      rw [hinner_xd i]; split_ifs with hi6 hle
      · linarith
      · rw [Real.arccos_neg_one, Real.cos_pi_sub]; linarith
      · linarith
      · rw [Real.arccos_zero, Real.cos_pi_div_two_sub]; linarith
    refine lt_of_lt_of_le (by norm_num : (1 / 8 : ℝ) < 1 / 2)
      (le_csInf (Set.Nonempty.image _ ⟨section73G 0, mem_combinedUnsafeSet.2
        ⟨0, self_mem_conicObstacle (section73G 0) ⟨by positivity, by linarith [Real.pi_pos]⟩⟩⟩) ?_)
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨i, hi⟩ := mem_combinedUnsafeSet.1 ha
    exact (hlt_all i).le.trans (sphericalSetSep_le_of_mem hi)
  k₁ := 1
  hk₁ := zero_lt_one
  barrier _ := cubicConicBarrier (by
    have harc_pos : 0 < Real.arccos (1 - (1 / 8 : ℝ)) := Real.arccos_pos.2 (by norm_num)
    have harc_lt : Real.arccos (1 - (1 / 8 : ℝ)) < Real.pi / 6 := by
      by_contra! hle
      have hcm := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Real.arccos_le_pi _) hle
      rw [Real.cos_arccos (by norm_num) (by norm_num), Real.cos_pi_div_six] at hcm
      have hsqrt : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hcm := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith : Real.pi / 12 < Real.pi / 12 + Real.arccos (1 - (1 / 8 : ℝ)))
    linarith)

/-- Non-vacuity witness on `S³`: `section73ConicParams.xd` lies in `M₀` and attains `W(x_d) = 0`.
-/
theorem section73_xd_mem_erodedFreeSpace_and_nav_zero :
    section73ConicParams.xd ∈ erodedFreeSpace 0 (combinedUnsafeSet section73ConicParams.U) ∧
      navigationFunc section73ConicParams
        (section73ConicParams.xd : EuclideanSpace ℝ (Fin 4)) = 0 := by
  have hdim4 : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  have hmem : section73ConicParams.xd ∈
      erodedFreeSpace 0 (combinedUnsafeSet section73ConicParams.U) := by
    rw [erodedFreeSpace_zero_eq, Set.mem_compl_iff]
    exact fun hint ↦ section73ConicParams.hxd_safe (mem_dilation.2
      ⟨⟨section73ConicParams.xd, interior_subset hint⟩,
        (sphericalSetSep_le_of_mem (interior_subset hint)).trans_eq
          (sphericalSep_self section73ConicParams.xd.2) |>.trans section73ConicParams.hε_pos.le⟩)
  exact ⟨hmem, (navigationFunc_eq_zero_iff hdim4 section73ConicParams hmem).2 rfl⟩
end Section73Witness
end Papers.arxiv_2509_02487
