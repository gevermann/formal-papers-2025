module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Keisuke Sugie, Tetsuya J
   Kobayashi, "Information geometry of perturbed gradient flow systems on hypergraphs: A
   perspective towards nonequilibrium physics", arXiv:2510.27268 (v2),
   https://arxiv.org/abs/2510.27268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27268.UncertaintySpeedLimits

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Convex.Strong

/-!
# Infinitesimal Tangent Orthogonal Splitting and Velocity Isomorphism

This module formalizes the Riemannian tangent orthogonal splitting of flux fibers into
isoperturbation and isovelocity tangent subspaces, the metric-orthogonal projections `projBoundary`
and `projCycle`, their variational distance minimization characterization, and the `-div_H`
velocity isomorphism and inverse-covariance identity from Section 4.2.3 of `arXiv:2510.27268v2`
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.27268».IsMetricOperator`,
  `Papers.«arxiv-2510.27268».IsDissipationPotential.isMetricOperator_fluxMetricOp`
- `Papers.«arxiv-2510.27268».isoVelocityTangent`,
  `Papers.«arxiv-2510.27268».isoPerturbationTangent`,
  `Papers.«arxiv-2510.27268».isCompl_isoPerturbationTangent_isoVelocityTangent`
- `Papers.«arxiv-2510.27268».projBoundary`, `Papers.«arxiv-2510.27268».projCycle`,
  `Papers.«arxiv-2510.27268».projBoundary_variational_le`
- `Papers.«arxiv-2510.27268».boundaryVelocityEquiv`,
  `Papers.«arxiv-2510.27268».velocity_inverse_covariance_identity`

## Source correspondence

- `article_0.99.tex` (`arXiv:2510.27268v2`): Section 4.2.3 (orthogonal tangent decomposition,
  Eq. (4.18)).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27268

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

private theorem contDiff_one_gradient_of_contDiff_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (gradient ψ) := by
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) ψ := hψ
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (contDiff_succ_iff_fderiv.mp h2).2.2

section MetricOperator

/-- A symmetric positive-definite continuous linear operator `G : F →L[ℝ] F` representing a
Riemannian inner product `g(u, v) = ⟪G u, v⟫` on a tangent fiber `F`. -/
structure IsMetricOperator {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (G : F →L[ℝ] F) : Prop where
  /-- Symmetry `⟪G u, v⟫ = ⟪u, G v⟫` with respect to the Euclidean inner product. -/
  symm : ∀ u v : F, ⟪G u, v⟫_ℝ = ⟪u, G v⟫_ℝ
  /-- Strict positivity `0 < ⟪G u, u⟫` on nonzero vectors. -/
  pos_def : ∀ u : F, u ≠ 0 → 0 < ⟪G u, u⟫_ℝ

namespace IsMetricOperator

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {G : F →L[ℝ] F}

theorem nonneg (hG : IsMetricOperator G) (u : F) : 0 ≤ ⟪G u, u⟫_ℝ := by
  rcases eq_or_ne u 0 with rfl | hu; · simp
  exact (hG.pos_def u hu).le

theorem inner_self_eq_zero_iff (hG : IsMetricOperator G) (u : F) : ⟪G u, u⟫_ℝ = 0 ↔ u = 0 :=
  ⟨fun h0 ↦ by_contra fun hu ↦ (hG.pos_def u hu).ne' h0, fun h ↦ by simp [h]⟩

theorem injective (hG : IsMetricOperator G) : Function.Injective G := fun u₁ u₂ heq ↦ by
  by_contra hne
  have hpos := hG.pos_def (u₁ - u₂) (sub_ne_zero.mpr hne)
  rw [map_sub, heq, sub_self, inner_zero_left] at hpos; exact lt_irrefl 0 hpos

/-- Linear equivalence induced by a metric operator on a finite-dimensional real inner product
space. -/
def linearEquiv [FiniteDimensional ℝ F] (hG : IsMetricOperator G) : F ≃ₗ[ℝ] F :=
  LinearEquiv.ofBijective G.toLinearMap
    ⟨hG.injective, LinearMap.injective_iff_surjective.mp hG.injective⟩

@[simp]
theorem linearEquiv_apply [FiniteDimensional ℝ F] (hG : IsMetricOperator G) (u : F) :
    hG.linearEquiv u = G u := by rw [linearEquiv]; rfl

end IsMetricOperator

/-- For any $C^2$ dissipation potential `φ` with $C^2$ conjugate `legendreDual φ` on a
finite-dimensional fiber, `fluxMetricOp φ j` is a symmetric positive-definite metric operator. -/
theorem IsDissipationPotential.isMetricOperator_fluxMetricOp {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {φ : F → ℝ}
    (hφ : IsDissipationPotential φ) (hφ2 : ContDiff ℝ 2 φ)
    (hψ2 : ContDiff ℝ 2 (legendreDual φ)) (j : F) :
    IsMetricOperator (fluxMetricOp φ j) := by
  refine ⟨fun u v ↦ inner_fluxMetricOp_symm hψ2 j u v, fun u hu ↦ ?_⟩
  have hnn : ∀ w : F, 0 ≤ ⟪fluxMetricOp φ j w, w⟫_ℝ := fun w ↦ by
    rw [← fluxMetricNormSq_eq_inner_fluxMetricOp hψ2]; exact hφ.fluxMetricNormSq_nonneg hψ2 j w
  refine lt_of_le_of_ne (hnn u) fun hzero ↦ hu ?_
  set v := fluxMetricOp φ j u
  have hv_zero : v = 0 := by
    by_contra hv_ne
    have hvv_pos : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv_ne
    set b := ⟪fluxMetricOp φ j v, v⟫_ℝ
    have hb1_pos : 0 < b + 1 := by linarith [hnn v]
    set t := -⟪v, v⟫_ℝ / (b + 1)
    have hquad := hnn (u + t • v)
    have hexp : ⟪fluxMetricOp φ j (u + t • v), u + t • v⟫_ℝ =
        ⟪fluxMetricOp φ j u, u⟫_ℝ + 2 * t * ⟪v, v⟫_ℝ + t ^ 2 * b := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, inner_fluxMetricOp_symm hψ2 j v u, real_inner_comm u v]
      simp only [v, b]; ring
    rw [hexp, ← hzero, zero_add] at hquad
    have hcalc : 2 * t * ⟪v, v⟫_ℝ + t ^ 2 * b = -(⟪v, v⟫_ℝ ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
      simp only [t]; field_simp [hb1_pos.ne']; ring
    have hneg : 2 * t * ⟪v, v⟫_ℝ + t ^ 2 * b < 0 := by
      rw [hcalc]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (pow_pos hvv_pos 2) (by linarith)))
        (pow_pos hb1_pos 2)
    linarith
  have hflux_c1 : ContDiff ℝ 1 (fluxMap φ) := by
    rw [fluxMap_def]; exact contDiff_one_gradient_of_contDiff_two hφ2
  have hcomp : HasFDerivAt (fluxMap φ ∘ forceMap φ)
      ((fderiv ℝ (fluxMap φ) (forceMap φ j)).comp (fluxMetricOp φ j)) j := by
    rw [fluxMetricOp_def]
    exact ((hflux_c1.differentiable one_ne_zero (forceMap φ j)).hasFDerivAt).comp j
      (((contDiff_one_forceMap hψ2).differentiable one_ne_zero j).hasFDerivAt)
  have hid_eq : fluxMap φ ∘ forceMap φ = id := funext hφ.fluxMap_forceMap
  rw [hid_eq] at hcomp
  have hu_eq := ContinuousLinearMap.ext_iff.mp (hcomp.unique (hasFDerivAt_id j)) u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu_eq
  change (fderiv ℝ (fluxMap φ) (forceMap φ j)) v = u at hu_eq
  rw [hv_zero, ContinuousLinearMap.map_zero] at hu_eq; exact hu_eq.symm

end MetricOperator

section TangentSubspaces

/-- Isovelocity tangent subspace `T_j J^c_x(j) = ker div_H` on the flux fiber. -/
def isoVelocityTangent {V E : Type*} [Fintype E] (H : OrientedHypergraph V E) :
    Submodule ℝ (EuclideanSpace ℝ E) := LinearMap.ker H.divH

theorem isoVelocityTangent_def {V E : Type*} [Fintype E] (H : OrientedHypergraph V E) :
    isoVelocityTangent H = LinearMap.ker H.divH := by rw [isoVelocityTangent]

@[simp, grind =]
theorem mem_isoVelocityTangent_iff {V E : Type*} [Fintype E] (H : OrientedHypergraph V E)
    (u : EuclideanSpace ℝ E) :
    u ∈ isoVelocityTangent H ↔ H.divH u = 0 := by rw [isoVelocityTangent, LinearMap.mem_ker]

theorem mem_isoVelocityFlux_add_iff {V E : Type*} [Fintype E] (H : OrientedHypergraph V E)
    (j u : EuclideanSpace ℝ E) :
    j + u ∈ H.isoVelocityFlux j ↔ u ∈ isoVelocityTangent H := by
  rw [H.mem_isoVelocityFlux_iff, sub_add_cancel_left, LinearMap.mem_ker, map_neg, neg_eq_zero,
    mem_isoVelocityTangent_iff]

/-- Isoperturbation tangent subspace `T_j J^b_x(j) = G⁻¹(img grad_H)` with respect to `G`. -/
def isoPerturbationTangent {V E : Type*} [Fintype V] (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) : Submodule ℝ (EuclideanSpace ℝ E) :=
  Submodule.comap G.toLinearMap (LinearMap.range H.gradH)

theorem isoPerturbationTangent_def {V E : Type*} [Fintype V] (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) :
    isoPerturbationTangent H G = Submodule.comap G.toLinearMap (LinearMap.range H.gradH) := by
  rw [isoPerturbationTangent]

@[simp, grind =]
theorem mem_isoPerturbationTangent_iff {V E : Type*} [Fintype V] (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (u : EuclideanSpace ℝ E) :
    u ∈ isoPerturbationTangent H G ↔ G u ∈ LinearMap.range H.gradH := by
  rw [isoPerturbationTangent, Submodule.mem_comap, ContinuousLinearMap.coe_coe]

end TangentSubspaces

section InfinitesimalDecompositions

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Tangent vectors to differentiable curves in `J^b_x(j)` at `j` belong to
`isoPerturbationTangent H (fluxMetricOp φ j)`. -/
theorem mem_isoPerturbationTangent_of_curve (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} (hψ : ContDiff ℝ 2 (legendreDual φ)) {j u : EuclideanSpace ℝ E}
    {γ : ℝ → EuclideanSpace ℝ E} (hγ0 : γ 0 = j) (hγ_deriv : HasDerivAt γ u 0)
    (hγ_mem : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ H.isoPerturbationFlux φ j) :
    u ∈ isoPerturbationTangent H (fluxMetricOp φ j) := by
  rw [mem_isoPerturbationTangent_iff]
  have hd_force : HasFDerivAt (forceMap φ) (fluxMetricOp φ j) (γ 0) := by
    rw [hγ0, fluxMetricOp_def]
    exact ((contDiff_one_forceMap hψ).differentiable one_ne_zero j).hasFDerivAt
  have hcomp : HasDerivAt (fun s ↦ forceMap φ (γ s) - forceMap φ j) (fluxMetricOp φ j u) 0 := by
    have hd := hd_force.comp_hasDerivAt 0 hγ_deriv
    rw [Function.comp_def] at hd
    exact hd.sub_const (forceMap φ j)
  rw [hasDerivAt_iff_tendsto_slope] at hcomp
  have hslope : ∀ᶠ s in 𝓝[≠] (0 : ℝ), slope (fun t ↦ forceMap φ (γ t) - forceMap φ j) 0 s ∈
      (LinearMap.range H.gradH : Set (EuclideanSpace ℝ E)) := by
    filter_upwards [nhdsWithin_le_nhds hγ_mem] with s hs
    rw [H.mem_isoPerturbationFlux_iff] at hs
    simp only [slope_def_module, sub_zero, hγ0, sub_self]
    exact (LinearMap.range H.gradH).smul_mem s⁻¹
      (by simpa using (LinearMap.range H.gradH).neg_mem hs)
  exact (LinearMap.range H.gradH).isClosed_of_finiteDimensional.mem_of_tendsto hcomp hslope

/-- Metric orthogonality `⟪G u, w⟫ = 0` between `u ∈ isoPerturbationTangent H G` and
`w ∈ isoVelocityTangent H`. -/
theorem isoPerturbationTangent_orthogonal_isoVelocityTangent (H : OrientedHypergraph V E)
    {G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E} {u w : EuclideanSpace ℝ E}
    (hu : u ∈ isoPerturbationTangent H G) (hw : w ∈ isoVelocityTangent H) : ⟪G u, w⟫_ℝ = 0 := by
  rw [mem_isoPerturbationTangent_iff] at hu; rw [isoVelocityTangent_def] at hw
  rw [real_inner_comm]; exact H.inner_eq_zero_of_mem_ker_divH_of_mem_range_gradH hw hu

theorem isoPerturbationTangent_inf_isoVelocityTangent (H : OrientedHypergraph V E)
    {G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E} (hG : IsMetricOperator G) :
    isoPerturbationTangent H G ⊓ isoVelocityTangent H = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u ⟨hu₁, hu₂⟩
  exact (hG.inner_self_eq_zero_iff u).mp
    (isoPerturbationTangent_orthogonal_isoVelocityTangent H hu₁ hu₂)

theorem isoPerturbationTangent_sup_isoVelocityTangent (H : OrientedHypergraph V E)
    {G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E} (hG : IsMetricOperator G) :
    isoPerturbationTangent H G ⊔ isoVelocityTangent H = ⊤ := by
  have hmap : isoPerturbationTangent H G =
      (LinearMap.range H.gradH).map hG.linearEquiv.symm.toLinearMap := by
    ext u
    simp only [mem_isoPerturbationTangent_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    refine ⟨fun hu ↦ ⟨G u, hu, hG.linearEquiv.symm_apply_apply u⟩, ?_⟩
    rintro ⟨f, hf, rfl⟩; rw [← hG.linearEquiv_apply, hG.linearEquiv.apply_symm_apply]; exact hf
  have hfr_pert : Module.finrank ℝ (isoPerturbationTangent H G) =
      Module.finrank ℝ (LinearMap.range H.gradH) := by
    rw [hmap]; exact LinearEquiv.finrank_map_eq hG.linearEquiv.symm (LinearMap.range H.gradH)
  have horth_sum : Module.finrank ℝ (LinearMap.range H.gradH) +
      Module.finrank ℝ (isoVelocityTangent H) = Module.finrank ℝ (EuclideanSpace ℝ E) := by
    rw [isoVelocityTangent_def, ← H.orthogonal_range_gradH]
    exact Submodule.finrank_add_finrank_orthogonal (LinearMap.range H.gradH)
  have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq
    (isoPerturbationTangent H G) (isoVelocityTangent H)
  rw [isoPerturbationTangent_inf_isoVelocityTangent H hG, finrank_bot, add_zero,
    hfr_pert, horth_sum] at hsup_inf
  exact Submodule.eq_top_of_finrank_eq hsup_inf

/-- **Metric-orthogonal direct sum decomposition**: `isoPerturbationTangent H G` and
`isoVelocityTangent H` are complementary subspaces of `EuclideanSpace ℝ E`. -/
theorem isCompl_isoPerturbationTangent_isoVelocityTangent (H : OrientedHypergraph V E)
    {G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E} (hG : IsMetricOperator G) :
    IsCompl (isoPerturbationTangent H G) (isoVelocityTangent H) :=
  IsCompl.of_eq (isoPerturbationTangent_inf_isoVelocityTangent H hG)
    (isoPerturbationTangent_sup_isoVelocityTangent H hG)

private theorem exists_boundary_decomp (H : OrientedHypergraph V E)
    {G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E} (hG : IsMetricOperator G)
    (u : EuclideanSpace ℝ E) :
    ∃ b ∈ isoPerturbationTangent H G, u - b ∈ isoVelocityTangent H := by
  have hu : u ∈ isoPerturbationTangent H G ⊔ isoVelocityTangent H := by
    rw [isoPerturbationTangent_sup_isoVelocityTangent H hG]; trivial
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp hu
  exact ⟨b, hb, by simpa using hc⟩

private theorem boundary_decomp_unique (H : OrientedHypergraph V E)
    {G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E} (hG : IsMetricOperator G)
    {u b₁ b₂ : EuclideanSpace ℝ E} (hb₁ : b₁ ∈ isoPerturbationTangent H G)
    (hc₁ : u - b₁ ∈ isoVelocityTangent H) (hb₂ : b₂ ∈ isoPerturbationTangent H G)
    (hc₂ : u - b₂ ∈ isoVelocityTangent H) : b₁ = b₂ := by
  have hmem : b₁ - b₂ ∈ isoPerturbationTangent H G ⊓ isoVelocityTangent H := by
    refine ⟨(isoPerturbationTangent H G).sub_mem hb₁ hb₂, ?_⟩
    have heq : b₁ - b₂ = (u - b₂) - (u - b₁) := by module
    rw [heq]; exact (isoVelocityTangent H).sub_mem hc₂ hc₁
  rw [isoPerturbationTangent_inf_isoVelocityTangent H hG, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- Metric-orthogonal projection `π^b_x` onto `isoPerturbationTangent H G` along
`isoVelocityTangent H`. -/
def projBoundary (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G) :
    EuclideanSpace ℝ E →ₗ[ℝ] EuclideanSpace ℝ E where
  toFun u := Classical.choose (exists_boundary_decomp H hG u)
  map_add' u₁ u₂ := by
    have h₁ := Classical.choose_spec (exists_boundary_decomp H hG u₁)
    have h₂ := Classical.choose_spec (exists_boundary_decomp H hG u₂)
    have h₁₂ := Classical.choose_spec (exists_boundary_decomp H hG (u₁ + u₂))
    refine (boundary_decomp_unique H hG
      ((isoPerturbationTangent H G).add_mem h₁.1 h₂.1) ?_ h₁₂.1 h₁₂.2).symm
    have heq : (u₁ + u₂) - (Classical.choose (exists_boundary_decomp H hG u₁) +
        Classical.choose (exists_boundary_decomp H hG u₂)) =
      (u₁ - Classical.choose (exists_boundary_decomp H hG u₁)) +
        (u₂ - Classical.choose (exists_boundary_decomp H hG u₂)) := by module
    rw [heq]; exact (isoVelocityTangent H).add_mem h₁.2 h₂.2
  map_smul' r u := by
    have hu := Classical.choose_spec (exists_boundary_decomp H hG u)
    have hru := Classical.choose_spec (exists_boundary_decomp H hG (r • u))
    dsimp only [RingHom.id_apply]
    refine (boundary_decomp_unique H hG
      ((isoPerturbationTangent H G).smul_mem r hu.1) ?_ hru.1 hru.2).symm
    rw [← smul_sub]; exact (isoVelocityTangent H).smul_mem r hu.2

/-- Metric-orthogonal projection `π^c_x` onto `isoVelocityTangent H = ker div_H` along
`isoPerturbationTangent H G`. -/
def projCycle (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G) :
    EuclideanSpace ℝ E →ₗ[ℝ] EuclideanSpace ℝ E :=
  LinearMap.id - projBoundary H G hG

theorem projCycle_def (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G) :
    projCycle H G hG = LinearMap.id - projBoundary H G hG := by rw [projCycle]

theorem projCycle_apply_eq_sub (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (u : EuclideanSpace ℝ E) :
    projCycle H G hG u = u - projBoundary H G hG u := by
  rw [projCycle_def, LinearMap.sub_apply, LinearMap.id_apply]

theorem projBoundary_mem (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (u : EuclideanSpace ℝ E) : projBoundary H G hG u ∈ isoPerturbationTangent H G :=
  (Classical.choose_spec (exists_boundary_decomp H hG u)).1

theorem projCycle_mem (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (u : EuclideanSpace ℝ E) : projCycle H G hG u ∈ isoVelocityTangent H := by
  rw [projCycle_apply_eq_sub]; exact (Classical.choose_spec (exists_boundary_decomp H hG u)).2

theorem projCycle_mem_ker_divH (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (u : EuclideanSpace ℝ E) : projCycle H G hG u ∈ LinearMap.ker H.divH :=
  projCycle_mem H G hG u

@[simp]
theorem projBoundary_add_projCycle (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (u : EuclideanSpace ℝ E) :
    projBoundary H G hG u + projCycle H G hG u = u := by
  rw [projCycle_apply_eq_sub, add_sub_cancel]

theorem eq_projBoundary_and_projCycle_of_mem (H : OrientedHypergraph V E)
    {G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E} (hG : IsMetricOperator G)
    {u b c : EuclideanSpace ℝ E} (hb : b ∈ isoPerturbationTangent H G)
    (hc : c ∈ isoVelocityTangent H) (hsum : b + c = u) :
    b = projBoundary H G hG u ∧ c = projCycle H G hG u := by
  have hc_sub : u - b ∈ isoVelocityTangent H := by rw [← hsum, add_sub_cancel_left]; exact hc
  have hb_eq : b = projBoundary H G hG u :=
    boundary_decomp_unique H hG hb hc_sub (projBoundary_mem H G hG u) (projCycle_mem H G hG u)
  exact ⟨hb_eq, by rw [projCycle_apply_eq_sub, ← hb_eq, ← hsum, add_sub_cancel_left]⟩

@[simp]
theorem inner_metric_projBoundary_projCycle (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (u v : EuclideanSpace ℝ E) :
    ⟪G (projBoundary H G hG u), projCycle H G hG v⟫_ℝ = 0 :=
  isoPerturbationTangent_orthogonal_isoVelocityTangent H
    (projBoundary_mem H G hG u) (projCycle_mem H G hG v)

@[simp]
theorem inner_metric_projCycle_projBoundary (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (u v : EuclideanSpace ℝ E) :
    ⟪G (projCycle H G hG u), projBoundary H G hG v⟫_ℝ = 0 := by
  rw [hG.symm, real_inner_comm]; exact inner_metric_projBoundary_projCycle H G hG v u

theorem metricNormSq_sub_eq_projBoundary_add (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (u : EuclideanSpace ℝ E) {k : EuclideanSpace ℝ E} (hk : k ∈ LinearMap.ker H.divH) :
    ⟪G (u - k), u - k⟫_ℝ =
      ⟪G (projBoundary H G hG u), projBoundary H G hG u⟫_ℝ +
        ⟪G (projCycle H G hG u - k), projCycle H G hG u - k⟫_ℝ := by
  set b := projBoundary H G hG u; set d := projCycle H G hG u - k
  have hsplit : u - k = b + d := by simp only [b, d, projCycle_apply_eq_sub]; module
  have hd_mem : d ∈ isoVelocityTangent H :=
    (isoVelocityTangent H).sub_mem (projCycle_mem H G hG u) hk
  have horth₁ : ⟪G b, d⟫_ℝ = 0 :=
    isoPerturbationTangent_orthogonal_isoVelocityTangent H (projBoundary_mem H G hG u) hd_mem
  have horth₂ : ⟪G d, b⟫_ℝ = 0 := by rw [hG.symm, real_inner_comm, horth₁]
  rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right, horth₁, horth₂]; ring

/-- **Variational minimization characterization of `projBoundary`**: for all `k ∈ ker div_H`,
`⟪G (projBoundary u), projBoundary u⟫ ≤ ⟪G (u - k), u - k⟫`. -/
theorem projBoundary_variational_le (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (u : EuclideanSpace ℝ E) {k : EuclideanSpace ℝ E} (hk : k ∈ LinearMap.ker H.divH) :
    ⟪G (projBoundary H G hG u), projBoundary H G hG u⟫_ℝ ≤ ⟪G (u - k), u - k⟫_ℝ := by
  rw [metricNormSq_sub_eq_projBoundary_add H G hG u hk]
  linarith [hG.nonneg (projCycle H G hG u - k)]

theorem projBoundary_variational_eq_iff (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (u : EuclideanSpace ℝ E) {k : EuclideanSpace ℝ E} (hk : k ∈ LinearMap.ker H.divH) :
    ⟪G (u - k), u - k⟫_ℝ = ⟪G (projBoundary H G hG u), projBoundary H G hG u⟫_ℝ ↔
      k = projCycle H G hG u := by
  rw [metricNormSq_sub_eq_projBoundary_add H G hG u hk]
  refine ⟨fun heq ↦ ?_, fun h ↦ by simp [h]⟩
  have hzero : ⟪G (projCycle H G hG u - k), projCycle H G hG u - k⟫_ℝ = 0 := by linarith
  exact (sub_eq_zero.mp ((hG.inner_self_eq_zero_iff _).mp hzero)).symm

@[simp]
theorem divH_projCycle (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (j : EuclideanSpace ℝ E) : H.divH (projCycle H G hG j) = 0 :=
  LinearMap.mem_ker.mp (projCycle_mem_ker_divH H G hG j)

/-- **Velocity recovery from the boundary flux projection**: `-div_H (π^b_x j) = -div_H j`. -/
@[simp]
theorem neg_divH_projBoundary (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (j : EuclideanSpace ℝ E) :
    -H.divH (projBoundary H G hG j) = -H.divH j := by
  nth_rw 2 [← projBoundary_add_projCycle H G hG j]; rw [map_add, divH_projCycle, add_zero]

/-- Linear isomorphism `isoPerturbationTangent H G ≃ₗ[ℝ] range (-div_H)` identifying `π^b_x(j)`
with the state velocity `x' = -div_H j`. -/
def boundaryVelocityEquiv (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G) :
    isoPerturbationTangent H G ≃ₗ[ℝ] LinearMap.range (-H.divH) :=
  LinearEquiv.ofBijective
    { toFun := fun u ↦ ⟨-H.divH u.1, ⟨u.1, rfl⟩⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (by simp [map_add, add_comm])
      map_smul' := fun r u ↦ Subtype.ext (by simp) }
    ⟨by
      rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq; apply Subtype.ext
      have hker : u₁ - u₂ ∈ isoVelocityTangent H := by
        rw [mem_isoVelocityTangent_iff, map_sub, sub_eq_zero]
        exact neg_inj.mp (congrArg Subtype.val heq)
      have hinf : u₁ - u₂ ∈ isoPerturbationTangent H G ⊓ isoVelocityTangent H :=
        ⟨(isoPerturbationTangent H G).sub_mem hu₁ hu₂, hker⟩
      rw [isoPerturbationTangent_inf_isoVelocityTangent H hG, Submodule.mem_bot] at hinf
      exact sub_eq_zero.mp hinf,
     by
      rintro ⟨_, j, rfl⟩
      exact ⟨⟨projBoundary H G hG j, projBoundary_mem H G hG j⟩,
        Subtype.ext (neg_divH_projBoundary H G hG j)⟩⟩

/-- **Velocity inverse-covariance identity**: when `G (projBoundary j) = grad_H μ`,
`-div_H (projBoundary j) = -div_H (G⁻¹ (grad_H μ))` and
`⟪-div_H (projBoundary j), μ⟫ = ⟪G (projBoundary j), projBoundary j⟫`. -/
theorem velocity_inverse_covariance_identity (H : OrientedHypergraph V E)
    {G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E} (hG : IsMetricOperator G)
    (j : EuclideanSpace ℝ E) {μ : EuclideanSpace ℝ V}
    (hμ : G (projBoundary H G hG j) = H.gradH μ) :
    -H.divH (projBoundary H G hG j) = -H.divH (hG.linearEquiv.symm (H.gradH μ)) ∧
      ⟪-H.divH (projBoundary H G hG j), μ⟫_ℝ =
        ⟪G (projBoundary H G hG j), projBoundary H G hG j⟫_ℝ := by
  have hb_eq : projBoundary H G hG j = hG.linearEquiv.symm (H.gradH μ) := by
    rw [← hμ]; exact (hG.linearEquiv.symm_apply_apply _).symm
  exact ⟨by rw [← hb_eq], by rw [← H.inner_gradH_right, ← hμ, real_inner_comm]⟩

end InfinitesimalDecompositions

end Papers.arxiv_2510_27268
