module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Lan Dinh, G. S. Matthijs Jansen, D.
   Russell Luke, "Cyclic Relaxed Douglas-Rachford Splitting for Inconsistent Nonconvex
   Feasibility", arXiv:2502.12285 (v1), https://arxiv.org/abs/2502.12285, DOI:
   https://doi.org/10.1007/s10957-026-02996-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12285.AffineApprox
public import Papers.arxiv_2502_12285.FixedPoints
public import Papers.arxiv_2502_12285.Regularity

/-!
# Tangent-Space Projector Approximations, Shadow Almost-Fixed-Points, and Hybrid Cleanup

Sufficient set-regularity conditions for approximating a metric projector locally by the projection
onto its translated tangent cone, approximate cyclic-projection fixed-point inclusions for shadows
of cyclic relaxed Douglas--Rachford fixed points when tangent cones are proper linear subspaces, and
hybrid cyclic-projection iteration inclusions (`main.tex`,
Section 3.2).

## Main declarations

- **Tangent-cone approximation radius and projector linearization**:
  `tangentApproxRadius`, `tangentApproxRadius_pos`,
  `isPointwiseApproximatedBy_tangent_cone_of_shapiroPlus`,
  `isPointwiseApproximatedBy_translateStarProjection_of_shapiroPlus`,
  `isPointwiseApproximatedBy_translateStarProjection_of_linearTangentCone`.
- **Shadows of cyclic relaxed Douglas--Rachford fixed points for linear tangent cones**:
  `shadow_fixSet_subset_approxFixSet_of_linearTangentCone`,
  `shadow_fixSet_subset_approxFixSet_of_ne_top`,
  `tendsto_four_mul_sum_prefixAffineErr_translateStarProjection_zero`.
- **Hybrid cyclic relaxed Douglas--Rachford and cyclic-projection cleanup**:
  `image_metricProjSet_idem`,
  `image_extCyclicProjOp_eq_image_metricProjSet`,
  `image_extCyclicProjOp_subset_of_shadow_subset`,
  `image_iterSetComp_extCyclicProjOp_subset_of_shadow_subset`,
  `image_extCyclicProjOp_fixSet_subset_approxFixSet`,
  `hybrid_extCyclicProjOp_fixSet_eq_and_subset`,
  `image_iterSetComp_extCyclicProjOp_fixSet_subset_approxFixSet`,
  `hybrid_iterSetComp_extCyclicProjOp_subset_and_fixSet_eq`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2502.12285v1`):
- Lemma `\label{lem:suff.cond.approxi}` (lines 1096--1157): `tangentApproxRadius`,
  `tangentApproxRadius_pos`, `isPointwiseApproximatedBy_tangent_cone_of_shapiroPlus`,
  `isPointwiseApproximatedBy_translateStarProjection_of_shapiroPlus`,
  `isPointwiseApproximatedBy_translateStarProjection_of_linearTangentCone`.
- Theorem `\label{theo:shadow.fixed.point.subset.CP.noise}` and equations
  `\eqref{eq:shadow.sunset.CP.noise.thm}`, `\eqref{e:varepsiloni+1}`, `\eqref{e:Phi_i}`
  (lines 1189--1246): `shadow_fixSet_subset_approxFixSet_of_linearTangentCone`,
  `shadow_fixSet_subset_approxFixSet_of_ne_top`,
  `tendsto_four_mul_sum_prefixAffineErr_translateStarProjection_zero`.
- Remark 5 and equations `\eqref{eq:hybrid.CDRl.CP}` and `(32)` (lines 1247--1273):
  `image_extCyclicProjOp_eq_image_metricProjSet`,
  `image_extCyclicProjOp_fixSet_subset_approxFixSet`,
  `hybrid_extCyclicProjOp_fixSet_eq_and_subset`,
  `image_iterSetComp_extCyclicProjOp_fixSet_subset_approxFixSet`,
  `hybrid_iterSetComp_extCyclicProjOp_subset_and_fixSet_eq`.

## Formalization Notes

Theorem `\label{theo:shadow.fixed.point.subset.CP.noise}` inherits the non-unit error-step repair
`εBar i ≠ 1` for `0 < i.val` (`main.tex`, line 1234, equation
`\eqref{e:Phi_i}`, proved sharp by `not_composition_affine_two_at_eps_two_eq_one` in
`Papers/arxiv_2502_12285/AffineApprox.lean`), while holding unconditionally for all linear tangent
subspaces `K i` (including `K i = ⊤`, where `shapiroMatrixConst = 0`, whereas
`shadow_fixSet_subset_approxFixSet_of_ne_top` specializes `shapiroMatrixConst = 1` for `K i ≠ ⊤`).
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators InnerProductSpace Matrix Pointwise Topology

namespace Papers.arxiv_2502_12285

/-! ### Tangent-cone approximation radius and projector linearization -/

section TangentProjectorApprox

/-- Neighborhood ball radius $r = \bar\varepsilon / (\sqrt{1 + \hat\varepsilon(\varepsilon_W)} + k
+ 1)$ for approximating a metric projector by projection onto its translated tangent cone. -/
noncomputable def tangentApproxRadius (εW k εBar : ℝ) : ℝ :=
  εBar / (√(1 + projHatEps εW) + k + 1)

theorem tangentApproxRadius_def (εW k : ℝ) :
    tangentApproxRadius εW k = fun εBar ↦ εBar / (√(1 + projHatEps εW) + k + 1) := rfl

@[simp, grind =]
theorem tangentApproxRadius_apply (εW k εBar : ℝ) :
    tangentApproxRadius εW k εBar = εBar / (√(1 + projHatEps εW) + k + 1) := rfl

private lemma tangentApproxDenom_pos (εW : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    0 < √(1 + projHatEps εW) + k + 1 := by
  linarith [Real.sqrt_nonneg (1 + projHatEps εW)]

theorem tangentApproxRadius_nonneg (εW : ℝ) {k εBar : ℝ} (hk : 0 ≤ k) (hεBar : 0 ≤ εBar) :
    0 ≤ tangentApproxRadius εW k εBar :=
  div_nonneg hεBar (tangentApproxDenom_pos εW hk).le

/-- `tangentApproxRadius` is strictly positive for `0 ≤ k` and `0 < εBar` (for all
`εW : ℝ`). -/
theorem tangentApproxRadius_pos (εW : ℝ) {k εBar : ℝ} (hk : 0 ≤ k) (hεBar : 0 < εBar) :
    0 < tangentApproxRadius εW k εBar :=
  div_pos hεBar (tangentApproxDenom_pos εW hk)

theorem mul_tangentApproxRadius_cancel (εW : ℝ) {k : ℝ} (hk : 0 ≤ k) (εBar : ℝ) :
    (√(1 + projHatEps εW) + k + 1) * tangentApproxRadius εW k εBar = εBar :=
  mul_div_cancel₀ εBar (tangentApproxDenom_pos εW hk).ne'

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise approximation of `NormedSpace.metricProjSet A` by projection onto the translated
positive tangent cone `posTangentConeAt A x₀ + {x₀}` on
`W ∩ V ∩ Metric.ball x₀ (tangentApproxRadius εW k εBar)` under `HasShapiroPlusOn A V x₀ k`
(valid for every `W : Set E` and `εW εBar : ℝ`). -/
theorem isPointwiseApproximatedBy_tangent_cone_of_shapiroPlus
    {A V : Set E} {x₀ : E} {k : ℝ} (hShap : HasShapiroPlusOn A V x₀ k)
    (W : Set E) (εW εBar : ℝ) :
    IsPointwiseApproximatedBy
      (W ∩ V ∩ Metric.ball x₀ (tangentApproxRadius εW k εBar)) εBar
      (NormedSpace.metricProjSet A)
      (NormedSpace.metricProjSet (posTangentConeAt A x₀ + {x₀})) := by
  obtain ⟨hx₀A, hV_nhds, hk_pos, hShap_ineq⟩ := hasShapiroPlusOn_iff.mp hShap
  have hx₀V : x₀ ∈ V := mem_of_mem_nhds hV_nhds
  rw [isPointwiseApproximatedBy_iff]
  intro x hx xPlus hxPlus z hz
  have hxV : x ∈ V := hx.1.2
  have hx_lt : ‖x - x₀‖ < tangentApproxRadius εW k εBar := by
    simpa only [mem_ball, dist_eq_norm] using hx.2
  have hxPlus_le : ‖xPlus - x‖ ≤ ‖x - x₀‖ := by
    rw [← dist_eq_norm, dist_comm, (NormedSpace.mem_metricProjSet_iff.mp hxPlus).2, ← dist_eq_norm]
    exact infDist_le_dist_of_mem hx₀A
  rw [metricProjSet_add_singleton] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hxz_le : ‖x - (w + x₀)‖ ≤ k * ‖x - x₀‖ := by
    have hsub : x - (w + x₀) = (x - x₀) - w := by abel
    rw [hsub, ← dist_eq_norm, (NormedSpace.mem_metricProjSet_iff.mp hw).2]
    exact hShap_ineq x hxV x₀ ⟨hx₀A, hx₀V⟩
  have hden_pos : 0 < √(1 + projHatEps εW) + k + 1 := tangentApproxDenom_pos εW hk_pos.le
  calc ‖xPlus - (w + x₀)‖ = ‖(xPlus - x) + (x - (w + x₀))‖ := by congr 1; abel
    _ ≤ ‖xPlus - x‖ + ‖x - (w + x₀)‖ := norm_add_le _ _
    _ ≤ ‖x - x₀‖ + k * ‖x - x₀‖ := add_le_add hxPlus_le hxz_le
    _ = (k + 1) * ‖x - x₀‖ := by ring
    _ ≤ (√(1 + projHatEps εW) + k + 1) * ‖x - x₀‖ :=
        mul_le_mul_of_nonneg_right
          (by linarith [Real.sqrt_nonneg (1 + projHatEps εW)]) (norm_nonneg _)
    _ ≤ (√(1 + projHatEps εW) + k + 1) * tangentApproxRadius εW k εBar :=
        mul_le_mul_of_nonneg_left hx_lt.le hden_pos.le
    _ = εBar := mul_tangentApproxRadius_cancel εW hk_pos.le εBar

end Seminormed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When `posTangentConeAt A x₀ = (K : Set E)` for a submodule `K` admitting orthogonal projection
and `HasShapiroPlusOn A V x₀ k`, `NormedSpace.metricProjSet A` is approximated on
`W ∩ V ∩ Metric.ball x₀ (tangentApproxRadius εW k εBar)` by the affine operator
`translateStarProjection K x₀` with error `εBar`. -/
theorem isPointwiseApproximatedBy_translateStarProjection_of_shapiroPlus
    {A V : Set E} {x₀ : E} {k : ℝ} (hShap : HasShapiroPlusOn A V x₀ k)
    {K : Submodule ℝ E} [K.HasOrthogonalProjection]
    (htan : posTangentConeAt A x₀ = (K : Set E)) (W : Set E) (εW εBar : ℝ) :
    IsPointwiseApproximatedBy
      (W ∩ V ∩ Metric.ball x₀ (tangentApproxRadius εW k εBar)) εBar
      (NormedSpace.metricProjSet A)
      (fun x ↦ {translateStarProjection K x₀ x}) := by
  have hproj : NormedSpace.metricProjSet (posTangentConeAt A x₀ + {x₀}) =
      fun x ↦ {translateStarProjection K x₀ x} := by
    funext x
    rw [htan, metricProjSet_add_singleton_submodule_eq_singleton, translateStarProjection_apply]
  rw [← hproj]
  exact isPointwiseApproximatedBy_tangent_cone_of_shapiroPlus hShap W εW εBar

/-- Linear-tangent-cone projector approximation: if `x₀ ∈ A` and `posTangentConeAt A x₀ = (K : Set
E)` for a subspace `K` characterized by a full-row-rank matrix `𝒜` in an orthonormal basis `b`,
then `NormedSpace.metricProjSet A` is approximated on
`W ∩ V ∩ Metric.ball x₀ (tangentApproxRadius εW (shapiroMatrixConst b 𝒜) εBar)` by
`translateStarProjection K x₀` with error `εBar`. -/
theorem isPointwiseApproximatedBy_translateStarProjection_of_linearTangentCone
    [FiniteDimensional ℝ E] {A : Set E} {x₀ : E} (hx₀ : x₀ ∈ A)
    {K : Submodule ℝ E} (htan : posTangentConeAt A x₀ = (K : Set E))
    {r n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {𝒜 : Matrix (Fin r) (Fin n) ℝ}
    (h𝒜 : IsFullRowRankMatrix 𝒜) (hK : (K : Set E) = {x : E | 𝒜 *ᵥ (b.repr x) = 0})
    (W V : Set E) (εW εBar : ℝ) :
    IsPointwiseApproximatedBy
      (W ∩ V ∩ Metric.ball x₀ (tangentApproxRadius εW (shapiroMatrixConst b 𝒜) εBar)) εBar
      (NormedSpace.metricProjSet A)
      (fun x ↦ {translateStarProjection K x₀ x}) := by
  by_cases hK_top : K = ⊤
  · subst hK_top
    rw [isPointwiseApproximatedBy_iff]
    intro x hx xPlus hxPlus z hz
    have hk0 : shapiroMatrixConst b 𝒜 = 0 := shapiroMatrixConst_eq_zero_of_eq_top b h𝒜 rfl hK
    have hx_lt : ‖x - x₀‖ < tangentApproxRadius εW 0 εBar := by
      simpa only [mem_ball, dist_eq_norm, hk0] using hx.2
    have hxPlus_le : ‖xPlus - x‖ ≤ ‖x - x₀‖ := by
      rw [← dist_eq_norm, dist_comm, (NormedSpace.mem_metricProjSet_iff.mp hxPlus).2,
        ← dist_eq_norm]
      exact infDist_le_dist_of_mem hx₀
    have hz_eq : z = x := by
      rw [mem_singleton_iff.mp hz, translateStarProjection_apply,
        Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top, sub_add_cancel]
    have hden_pos : 0 < √(1 + projHatEps εW) + 0 + 1 := tangentApproxDenom_pos εW le_rfl
    calc ‖xPlus - z‖ = ‖xPlus - x‖ := by rw [hz_eq]
      _ ≤ ‖x - x₀‖ := hxPlus_le
      _ ≤ (√(1 + projHatEps εW) + 0 + 1) * ‖x - x₀‖ := by
          nlinarith [Real.sqrt_nonneg (1 + projHatEps εW), norm_nonneg (x - x₀)]
      _ ≤ (√(1 + projHatEps εW) + 0 + 1) * tangentApproxRadius εW 0 εBar :=
          mul_le_mul_of_nonneg_left hx_lt.le hden_pos.le
      _ = εBar := mul_tangentApproxRadius_cancel εW le_rfl εBar
  · have hShap := hasShapiroPlusOn_univ_of_posTangentConeAt_eq_submodule hx₀ hK_top htan b h𝒜 hK
    have hUniv := isPointwiseApproximatedBy_translateStarProjection_of_shapiroPlus
      hShap htan W εW εBar
    exact hUniv.mono_set fun x hx ↦ ⟨⟨hx.1.1, mem_univ x⟩, hx.2⟩

end InnerProduct

end TangentProjectorApprox

/-! ### Shadows of cyclic relaxed Douglas--Rachford fixed points for linear tangent cones -/

section ShadowTheoremLinearTangentCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Shadow almost-fixed-point theorem for constraints with linear tangent cones: if each `A i` is
nonempty and closed, `lam ∈ [0, 1]`, each `posTangentConeAt (A i) (x₀ i)` at `x₀ i ∈ A i` is a
linear subspace `K i` characterized by a full-row-rank matrix `𝒜 i` relative to an orthonormal
basis `b`, the two-set relaxed Douglas--Rachford factors are single-valued along suffixes of
`fixSet (cyclicRelaxedDROp hm A lam) ∩ U`, `0 < εBar i` with `εBar i ≠ 1` for `0 < i.val`, and the
trajectory/projector/reflector images stay inside `W i ∩ V i ∩ Metric.ball (x₀ i)
(tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i))`, then every `A_1`-shadow of
`fixSet (cyclicRelaxedDROp hm A lam) ∩ U` belongs to `approxFixSet (4 * ∑ i, prefixAffineErr εBar
(fun j ↦ translateStarProjection (K j) (x₀ j)) i) (extCyclicProjOp hm A)`. -/
theorem shadow_fixSet_subset_approxFixSet_of_linearTangentCone
    {m : ℕ} (hm : 0 < m) {A : Fin m → Set E}
    (hA_ne : ∀ j, (A j).Nonempty) (hA_closed : ∀ j, IsClosed (A j))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {U : Set E} {x₀ : Fin m → E} (hx₀ : ∀ i, x₀ i ∈ A i)
    {W V : Fin m → Set E} {εW εBar : Fin m → ℝ}
    {K : Fin m → Submodule ℝ E}
    (htan : ∀ i, posTangentConeAt (A i) (x₀ i) = (K i : Set E))
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {r : Fin m → ℕ}
    {𝒜 : (i : Fin m) → Matrix (Fin (r i)) (Fin n) ℝ}
    (h𝒜 : ∀ i, IsFullRowRankMatrix (𝒜 i))
    (hK : ∀ i, (K i : Set E) = {x : E | (𝒜 i) *ᵥ (b.repr x) = 0})
    (hSV : ∀ i : Fin m, IsSingleValuedOn (relaxedDROp (A i) (A (cyclicNext hm i)) lam)
      (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)))
    (hεBar_pos : ∀ i : Fin m, 0 < εBar i)
    (hεBar_ne : ∀ i : Fin m, 0 < i.val → εBar i ≠ 1)
    (hU_step : ∀ i : Fin m, (h : i.val + 1 < m) →
      SetValuedMap.image (NormedSpace.metricProjSet (A ⟨i.val + 1, h⟩))
        (W ⟨i.val + 1, h⟩ ∩ V ⟨i.val + 1, h⟩ ∩
          Metric.ball (x₀ ⟨i.val + 1, h⟩)
            (tangentApproxRadius (εW ⟨i.val + 1, h⟩)
              (shapiroMatrixConst b (𝒜 ⟨i.val + 1, h⟩)) (εBar ⟨i.val + 1, h⟩))) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_traj : ∀ i : Fin m,
      SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.castSucc)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_proj_refl : ∀ i : Fin m,
      SetValuedMap.image
        (setComp (NormedSpace.metricProjSet (A i)) (metricReflSet (A (cyclicNext hm i))))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_refl : ∀ i : Fin m,
      SetValuedMap.image (metricReflSet (A (cyclicNext hm i)))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_proj : ∀ i : Fin m,
      SetValuedMap.image (NormedSpace.metricProjSet (A (cyclicNext hm i)))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i))) :
    SetValuedMap.image (NormedSpace.metricProjSet (A ⟨0, hm⟩))
      (fixSet (cyclicRelaxedDROp hm A lam) ∩ U) ⊆
      approxFixSet
        (4 * ∑ i : Fin m, prefixAffineErr εBar (fun j ↦ translateStarProjection (K j) (x₀ j)) i)
        (extCyclicProjOp hm A) := by
  have hΦ : ∀ i : Fin m,
      IsPointwiseApproximatedBy
        (W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
        (εBar i) (NormedSpace.metricProjSet (A i))
        (fun x ↦ {translateStarProjection (K i) (x₀ i) x}) := fun i ↦
    isPointwiseApproximatedBy_translateStarProjection_of_linearTangentCone
      (hx₀ i) (htan i) b (h𝒜 i) (hK i) (W i) (V i) (εW i) (εBar i)
  exact image_metricProjSet_fixSet_subset_approxFixSet_extCyclicProjOp hm hA_ne hA_closed hlam
    hSV hεBar_pos hεBar_ne hΦ hU_step hU_traj hU_proj_refl hU_refl hU_proj

/-- Basis-free shadow almost-fixed-point corollary: since `shapiroMatrixConst` equals `1` for every
full-row-rank matrix characterizing a proper subspace `K i ≠ ⊤`, the shadow inclusion holds using
`tangentApproxRadius (εW i) 1 (εBar i)` without requiring an explicit basis or matrix family. -/
theorem shadow_fixSet_subset_approxFixSet_of_ne_top
    {m : ℕ} (hm : 0 < m) {A : Fin m → Set E}
    (hA_ne : ∀ j, (A j).Nonempty) (hA_closed : ∀ j, IsClosed (A j))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {U : Set E} {x₀ : Fin m → E} (hx₀ : ∀ i, x₀ i ∈ A i)
    {W V : Fin m → Set E} {εW εBar : Fin m → ℝ}
    {K : Fin m → Submodule ℝ E} (hK_ne : ∀ i, K i ≠ ⊤)
    (htan : ∀ i, posTangentConeAt (A i) (x₀ i) = (K i : Set E))
    (hSV : ∀ i : Fin m, IsSingleValuedOn (relaxedDROp (A i) (A (cyclicNext hm i)) lam)
      (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)))
    (hεBar_pos : ∀ i : Fin m, 0 < εBar i)
    (hεBar_ne : ∀ i : Fin m, 0 < i.val → εBar i ≠ 1)
    (hU_step : ∀ i : Fin m, (h : i.val + 1 < m) →
      SetValuedMap.image (NormedSpace.metricProjSet (A ⟨i.val + 1, h⟩))
        (W ⟨i.val + 1, h⟩ ∩ V ⟨i.val + 1, h⟩ ∩
          Metric.ball (x₀ ⟨i.val + 1, h⟩)
            (tangentApproxRadius (εW ⟨i.val + 1, h⟩) 1 (εBar ⟨i.val + 1, h⟩))) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i) (tangentApproxRadius (εW i) 1 (εBar i)))
    (hU_traj : ∀ i : Fin m,
      SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.castSucc)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i) (tangentApproxRadius (εW i) 1 (εBar i)))
    (hU_proj_refl : ∀ i : Fin m,
      SetValuedMap.image
        (setComp (NormedSpace.metricProjSet (A i)) (metricReflSet (A (cyclicNext hm i))))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i) (tangentApproxRadius (εW i) 1 (εBar i)))
    (hU_refl : ∀ i : Fin m,
      SetValuedMap.image (metricReflSet (A (cyclicNext hm i)))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i) (tangentApproxRadius (εW i) 1 (εBar i)))
    (hU_proj : ∀ i : Fin m,
      SetValuedMap.image (NormedSpace.metricProjSet (A (cyclicNext hm i)))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i) (tangentApproxRadius (εW i) 1 (εBar i))) :
    SetValuedMap.image (NormedSpace.metricProjSet (A ⟨0, hm⟩))
      (fixSet (cyclicRelaxedDROp hm A lam) ∩ U) ⊆
      approxFixSet
        (4 * ∑ i : Fin m, prefixAffineErr εBar (fun j ↦ translateStarProjection (K j) (x₀ j)) i)
        (extCyclicProjOp hm A) := by
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  choose r 𝒜 h𝒜 hK _ using fun i : Fin m ↦
    exists_fullRowRankMatrix_characterizing_submodule (K i) b
  have hk : ∀ i : Fin m, shapiroMatrixConst b (𝒜 i) = 1 := fun i ↦
    shapiroMatrixConst_eq_one_of_ne_top b (h𝒜 i) (hK_ne i) (hK i)
  exact shadow_fixSet_subset_approxFixSet_of_linearTangentCone hm hA_ne hA_closed hlam hx₀
    htan b h𝒜 hK hSV hεBar_pos hεBar_ne
    (fun i h ↦ by simpa only [hk] using hU_step i h)
    (fun i ↦ by simpa only [hk] using hU_traj i)
    (fun i ↦ by simpa only [hk] using hU_proj_refl i)
    (fun i ↦ by simpa only [hk] using hU_refl i)
    (fun i ↦ by simpa only [hk] using hU_proj i)

/-- Asymptotic vanishing of the aggregate shadow error `4 * ∑ i, prefixAffineErr εBar Φ i` as
`εBar → 0` for translated tangent-subspace projections `Φ j = translateStarProjection (K j) (x₀ j)`.
-/
theorem tendsto_four_mul_sum_prefixAffineErr_translateStarProjection_zero
    {m : ℕ} (K : Fin m → Submodule ℝ E) (x₀ : Fin m → E) :
    Tendsto
      (fun εBar : Fin m → ℝ ↦
        4 * ∑ i : Fin m, prefixAffineErr εBar (fun j ↦ translateStarProjection (K j) (x₀ j)) i)
      (𝓝 0) (𝓝 0) :=
  tendsto_four_mul_sum_prefixAffineErr_zero (fun j ↦ translateStarProjection (K j) (x₀ j))

end ShadowTheoremLinearTangentCone

/-! ### Hybrid cyclic relaxed Douglas--Rachford and cyclic-projection cleanup -/

section HybridCleanup

section MetricSpace

variable {E : Type*} [MetricSpace E]

/-- Idempotence of set-valued metric projection images in any metric space:
$P_C(P_C(S)) = P_C(S)$. -/
theorem image_metricProjSet_idem (C S : Set E) :
    SetValuedMap.image (NormedSpace.metricProjSet C)
      (SetValuedMap.image (NormedSpace.metricProjSet C) S) =
      SetValuedMap.image (NormedSpace.metricProjSet C) S := by
  ext q
  simp only [SetValuedMap.mem_image_iff]
  constructor
  · rintro ⟨p, ⟨x, hx, hp⟩, hq⟩
    have hpC : p ∈ C := NormedSpace.metricProjSet_subset C x hp
    rw [metricProjSet_eq_singleton_of_mem hpC, mem_singleton_iff] at hq
    exact ⟨x, hx, hq ▸ hp⟩
  · rintro ⟨x, hx, hq⟩
    have hqC : q ∈ C := NormedSpace.metricProjSet_subset C x hq
    exact ⟨q, ⟨x, hx, hq⟩, NormedSpace.self_mem_metricProjSet hqC⟩

/-- Unconditional hybrid projection absorption identity $T_{\overline{CP}}(S) =
T_{\overline{CP}}(P_{A_1}(S))$ for any `0 < m`, `A : Fin m → Set E`, and `S : Set E` in a metric
space. -/
theorem image_extCyclicProjOp_eq_image_metricProjSet {m : ℕ} (hm : 0 < m)
    (A : Fin m → Set E) (S : Set E) :
    SetValuedMap.image (extCyclicProjOp hm A) S =
      SetValuedMap.image (extCyclicProjOp hm A)
        (SetValuedMap.image (NormedSpace.metricProjSet (A ⟨0, hm⟩)) S) := by
  rw [extCyclicProjOp_def, image_setComp, image_setComp, image_metricProjSet_idem]

end MetricSpace

private lemma setValuedMap_image_mono {X Y : Type*} (T : X → Set Y) {S₁ S₂ : Set X}
    (h : S₁ ⊆ S₂) : SetValuedMap.image T S₁ ⊆ SetValuedMap.image T S₂ := by
  intro y hy
  obtain ⟨x, hx, hyx⟩ := SetValuedMap.mem_image_iff.mp hy
  exact SetValuedMap.mem_image_iff.mpr ⟨x, h hx, hyx⟩

section NormedHybrid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-step hybrid cleanup inclusion: if $P_{A_1}(S) \subseteq \mathrm{Fix}_\varepsilon\,
T_{\overline{CP}}$, then $T_{\overline{CP}}(S) \subseteq
T_{\overline{CP}}(\mathrm{Fix}_\varepsilon\, T_{\overline{CP}})$. -/
theorem image_extCyclicProjOp_subset_of_shadow_subset {m : ℕ} (hm : 0 < m)
    {A : Fin m → Set E} {S : Set E} {ε : ℝ}
    (hshadow : SetValuedMap.image (NormedSpace.metricProjSet (A ⟨0, hm⟩)) S ⊆
      approxFixSet ε (extCyclicProjOp hm A)) :
    SetValuedMap.image (extCyclicProjOp hm A) S ⊆
      SetValuedMap.image (extCyclicProjOp hm A) (approxFixSet ε (extCyclicProjOp hm A)) := by
  rw [image_extCyclicProjOp_eq_image_metricProjSet hm A S]
  exact setValuedMap_image_mono (extCyclicProjOp hm A) hshadow

/-- Multi-step hybrid cleanup inclusion: for `1 ≤ n`, if $P_{A_1}(S) \subseteq
\mathrm{Fix}_\varepsilon\, T_{\overline{CP}}$, then $(T_{\overline{CP}})^n(S) \subseteq
(T_{\overline{CP}})^n(\mathrm{Fix}_\varepsilon\, T_{\overline{CP}})$. -/
theorem image_iterSetComp_extCyclicProjOp_subset_of_shadow_subset {m : ℕ} (hm : 0 < m)
    {A : Fin m → Set E} {S : Set E} {ε : ℝ}
    (hshadow : SetValuedMap.image (NormedSpace.metricProjSet (A ⟨0, hm⟩)) S ⊆
      approxFixSet ε (extCyclicProjOp hm A))
    {n : ℕ} (hn : 1 ≤ n) :
    SetValuedMap.image (iterSetComp (extCyclicProjOp hm A) n) S ⊆
      SetValuedMap.image (iterSetComp (extCyclicProjOp hm A) n)
        (approxFixSet ε (extCyclicProjOp hm A)) := by
  cases n with
  | zero => exact absurd hn (Nat.not_succ_le_zero 0)
  | succ k =>
    rw [iterSetComp_succ_right, image_setComp, image_setComp]
    exact setValuedMap_image_mono (iterSetComp (extCyclicProjOp hm A) k)
      (image_extCyclicProjOp_subset_of_shadow_subset hm hshadow)

end NormedHybrid

section FiniteDimensionalHybrid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Single-step hybrid cleanup inclusion $T_{\overline{CP}}(\mathrm{Fix}\, T_{CDR\lambda} \cap U)
\subseteq T_{\overline{CP}}(\mathrm{Fix}_{\bar\varepsilon}\, T_{\overline{CP}})$ under linear
tangent cones. -/
theorem image_extCyclicProjOp_fixSet_subset_approxFixSet
    {m : ℕ} (hm : 0 < m) {A : Fin m → Set E}
    (hA_ne : ∀ j, (A j).Nonempty) (hA_closed : ∀ j, IsClosed (A j))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {U : Set E} {x₀ : Fin m → E} (hx₀ : ∀ i, x₀ i ∈ A i)
    {W V : Fin m → Set E} {εW εBar : Fin m → ℝ}
    {K : Fin m → Submodule ℝ E}
    (htan : ∀ i, posTangentConeAt (A i) (x₀ i) = (K i : Set E))
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) {r : Fin m → ℕ}
    {𝒜 : (i : Fin m) → Matrix (Fin (r i)) (Fin d) ℝ}
    (h𝒜 : ∀ i, IsFullRowRankMatrix (𝒜 i))
    (hK : ∀ i, (K i : Set E) = {x : E | (𝒜 i) *ᵥ (b.repr x) = 0})
    (hSV : ∀ i : Fin m, IsSingleValuedOn (relaxedDROp (A i) (A (cyclicNext hm i)) lam)
      (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)))
    (hεBar_pos : ∀ i : Fin m, 0 < εBar i)
    (hεBar_ne : ∀ i : Fin m, 0 < i.val → εBar i ≠ 1)
    (hU_step : ∀ i : Fin m, (h : i.val + 1 < m) →
      SetValuedMap.image (NormedSpace.metricProjSet (A ⟨i.val + 1, h⟩))
        (W ⟨i.val + 1, h⟩ ∩ V ⟨i.val + 1, h⟩ ∩
          Metric.ball (x₀ ⟨i.val + 1, h⟩)
            (tangentApproxRadius (εW ⟨i.val + 1, h⟩)
              (shapiroMatrixConst b (𝒜 ⟨i.val + 1, h⟩)) (εBar ⟨i.val + 1, h⟩))) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_traj : ∀ i : Fin m,
      SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.castSucc)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_proj_refl : ∀ i : Fin m,
      SetValuedMap.image
        (setComp (NormedSpace.metricProjSet (A i)) (metricReflSet (A (cyclicNext hm i))))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_refl : ∀ i : Fin m,
      SetValuedMap.image (metricReflSet (A (cyclicNext hm i)))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_proj : ∀ i : Fin m,
      SetValuedMap.image (NormedSpace.metricProjSet (A (cyclicNext hm i)))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i))) :
    SetValuedMap.image (extCyclicProjOp hm A) (fixSet (cyclicRelaxedDROp hm A lam) ∩ U) ⊆
      SetValuedMap.image (extCyclicProjOp hm A)
        (approxFixSet
          (4 * ∑ i : Fin m, prefixAffineErr εBar (fun j ↦ translateStarProjection (K j) (x₀ j)) i)
          (extCyclicProjOp hm A)) :=
  image_extCyclicProjOp_subset_of_shadow_subset hm
    (shadow_fixSet_subset_approxFixSet_of_linearTangentCone hm hA_ne hA_closed hlam hx₀ htan
      b h𝒜 hK hSV hεBar_pos hεBar_ne hU_step hU_traj hU_proj_refl hU_refl hU_proj)

/-- Full two-part hybrid single-step relation $T_{\overline{CP}}(\mathrm{Fix}\, T_{CDR\lambda} \cap
U) = T_{\overline{CP}}(P_{A_1}(\mathrm{Fix}\, T_{CDR\lambda} \cap U)) \subseteq
T_{\overline{CP}}(\mathrm{Fix}_{\bar\varepsilon}\, T_{\overline{CP}})$. -/
theorem hybrid_extCyclicProjOp_fixSet_eq_and_subset
    {m : ℕ} (hm : 0 < m) {A : Fin m → Set E}
    (hA_ne : ∀ j, (A j).Nonempty) (hA_closed : ∀ j, IsClosed (A j))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {U : Set E} {x₀ : Fin m → E} (hx₀ : ∀ i, x₀ i ∈ A i)
    {W V : Fin m → Set E} {εW εBar : Fin m → ℝ}
    {K : Fin m → Submodule ℝ E}
    (htan : ∀ i, posTangentConeAt (A i) (x₀ i) = (K i : Set E))
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) {r : Fin m → ℕ}
    {𝒜 : (i : Fin m) → Matrix (Fin (r i)) (Fin d) ℝ}
    (h𝒜 : ∀ i, IsFullRowRankMatrix (𝒜 i))
    (hK : ∀ i, (K i : Set E) = {x : E | (𝒜 i) *ᵥ (b.repr x) = 0})
    (hSV : ∀ i : Fin m, IsSingleValuedOn (relaxedDROp (A i) (A (cyclicNext hm i)) lam)
      (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)))
    (hεBar_pos : ∀ i : Fin m, 0 < εBar i)
    (hεBar_ne : ∀ i : Fin m, 0 < i.val → εBar i ≠ 1)
    (hU_step : ∀ i : Fin m, (h : i.val + 1 < m) →
      SetValuedMap.image (NormedSpace.metricProjSet (A ⟨i.val + 1, h⟩))
        (W ⟨i.val + 1, h⟩ ∩ V ⟨i.val + 1, h⟩ ∩
          Metric.ball (x₀ ⟨i.val + 1, h⟩)
            (tangentApproxRadius (εW ⟨i.val + 1, h⟩)
              (shapiroMatrixConst b (𝒜 ⟨i.val + 1, h⟩)) (εBar ⟨i.val + 1, h⟩))) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_traj : ∀ i : Fin m,
      SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.castSucc)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_proj_refl : ∀ i : Fin m,
      SetValuedMap.image
        (setComp (NormedSpace.metricProjSet (A i)) (metricReflSet (A (cyclicNext hm i))))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_refl : ∀ i : Fin m,
      SetValuedMap.image (metricReflSet (A (cyclicNext hm i)))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_proj : ∀ i : Fin m,
      SetValuedMap.image (NormedSpace.metricProjSet (A (cyclicNext hm i)))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i))) :
    SetValuedMap.image (extCyclicProjOp hm A) (fixSet (cyclicRelaxedDROp hm A lam) ∩ U) =
        SetValuedMap.image (extCyclicProjOp hm A)
          (SetValuedMap.image (NormedSpace.metricProjSet (A ⟨0, hm⟩))
            (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ∧
      SetValuedMap.image (extCyclicProjOp hm A) (fixSet (cyclicRelaxedDROp hm A lam) ∩ U) ⊆
        SetValuedMap.image (extCyclicProjOp hm A)
          (approxFixSet
            (4 * ∑ i : Fin m, prefixAffineErr εBar (fun j ↦ translateStarProjection (K j) (x₀ j)) i)
            (extCyclicProjOp hm A)) :=
  ⟨image_extCyclicProjOp_eq_image_metricProjSet hm A _,
    image_extCyclicProjOp_fixSet_subset_approxFixSet hm hA_ne hA_closed hlam hx₀ htan b h𝒜 hK
      hSV hεBar_pos hεBar_ne hU_step hU_traj hU_proj_refl hU_refl hU_proj⟩

/-- Iterated hybrid cleanup inclusion $(T_{\overline{CP}})^n(\mathrm{Fix}\, T_{CDR\lambda} \cap U)
\subseteq (T_{\overline{CP}})^n(\mathrm{Fix}_{\bar\varepsilon}\, T_{\overline{CP}})$ for all `1 ≤ n`
under linear tangent cones. -/
theorem image_iterSetComp_extCyclicProjOp_fixSet_subset_approxFixSet
    {m : ℕ} (hm : 0 < m) {A : Fin m → Set E}
    (hA_ne : ∀ j, (A j).Nonempty) (hA_closed : ∀ j, IsClosed (A j))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {U : Set E} {x₀ : Fin m → E} (hx₀ : ∀ i, x₀ i ∈ A i)
    {W V : Fin m → Set E} {εW εBar : Fin m → ℝ}
    {K : Fin m → Submodule ℝ E}
    (htan : ∀ i, posTangentConeAt (A i) (x₀ i) = (K i : Set E))
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) {r : Fin m → ℕ}
    {𝒜 : (i : Fin m) → Matrix (Fin (r i)) (Fin d) ℝ}
    (h𝒜 : ∀ i, IsFullRowRankMatrix (𝒜 i))
    (hK : ∀ i, (K i : Set E) = {x : E | (𝒜 i) *ᵥ (b.repr x) = 0})
    (hSV : ∀ i : Fin m, IsSingleValuedOn (relaxedDROp (A i) (A (cyclicNext hm i)) lam)
      (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)))
    (hεBar_pos : ∀ i : Fin m, 0 < εBar i)
    (hεBar_ne : ∀ i : Fin m, 0 < i.val → εBar i ≠ 1)
    (hU_step : ∀ i : Fin m, (h : i.val + 1 < m) →
      SetValuedMap.image (NormedSpace.metricProjSet (A ⟨i.val + 1, h⟩))
        (W ⟨i.val + 1, h⟩ ∩ V ⟨i.val + 1, h⟩ ∩
          Metric.ball (x₀ ⟨i.val + 1, h⟩)
            (tangentApproxRadius (εW ⟨i.val + 1, h⟩)
              (shapiroMatrixConst b (𝒜 ⟨i.val + 1, h⟩)) (εBar ⟨i.val + 1, h⟩))) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_traj : ∀ i : Fin m,
      SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.castSucc)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_proj_refl : ∀ i : Fin m,
      SetValuedMap.image
        (setComp (NormedSpace.metricProjSet (A i)) (metricReflSet (A (cyclicNext hm i))))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_refl : ∀ i : Fin m,
      SetValuedMap.image (metricReflSet (A (cyclicNext hm i)))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_proj : ∀ i : Fin m,
      SetValuedMap.image (NormedSpace.metricProjSet (A (cyclicNext hm i)))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    {n : ℕ} (hn : 1 ≤ n) :
    SetValuedMap.image (iterSetComp (extCyclicProjOp hm A) n)
      (fixSet (cyclicRelaxedDROp hm A lam) ∩ U) ⊆
      SetValuedMap.image (iterSetComp (extCyclicProjOp hm A) n)
        (approxFixSet
          (4 * ∑ i : Fin m, prefixAffineErr εBar (fun j ↦ translateStarProjection (K j) (x₀ j)) i)
          (extCyclicProjOp hm A)) :=
  image_iterSetComp_extCyclicProjOp_subset_of_shadow_subset hm
    (shadow_fixSet_subset_approxFixSet_of_linearTangentCone hm hA_ne hA_closed hlam hx₀ htan
      b h𝒜 hK hSV hεBar_pos hεBar_ne hU_step hU_traj hU_proj_refl hU_refl hU_proj) hn

/-- Iterated hybrid cleanup inclusion paired with the fixed-point set equality
$\mathrm{Fix}\, T_{\overline{CP}} = \mathrm{Fix}\, T_{CP}$ for all `1 ≤ n`. -/
theorem hybrid_iterSetComp_extCyclicProjOp_subset_and_fixSet_eq
    {m : ℕ} (hm : 0 < m) {A : Fin m → Set E}
    (hA_ne : ∀ j, (A j).Nonempty) (hA_closed : ∀ j, IsClosed (A j))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {U : Set E} {x₀ : Fin m → E} (hx₀ : ∀ i, x₀ i ∈ A i)
    {W V : Fin m → Set E} {εW εBar : Fin m → ℝ}
    {K : Fin m → Submodule ℝ E}
    (htan : ∀ i, posTangentConeAt (A i) (x₀ i) = (K i : Set E))
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) {r : Fin m → ℕ}
    {𝒜 : (i : Fin m) → Matrix (Fin (r i)) (Fin d) ℝ}
    (h𝒜 : ∀ i, IsFullRowRankMatrix (𝒜 i))
    (hK : ∀ i, (K i : Set E) = {x : E | (𝒜 i) *ᵥ (b.repr x) = 0})
    (hSV : ∀ i : Fin m, IsSingleValuedOn (relaxedDROp (A i) (A (cyclicNext hm i)) lam)
      (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)))
    (hεBar_pos : ∀ i : Fin m, 0 < εBar i)
    (hεBar_ne : ∀ i : Fin m, 0 < i.val → εBar i ≠ 1)
    (hU_step : ∀ i : Fin m, (h : i.val + 1 < m) →
      SetValuedMap.image (NormedSpace.metricProjSet (A ⟨i.val + 1, h⟩))
        (W ⟨i.val + 1, h⟩ ∩ V ⟨i.val + 1, h⟩ ∩
          Metric.ball (x₀ ⟨i.val + 1, h⟩)
            (tangentApproxRadius (εW ⟨i.val + 1, h⟩)
              (shapiroMatrixConst b (𝒜 ⟨i.val + 1, h⟩)) (εBar ⟨i.val + 1, h⟩))) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_traj : ∀ i : Fin m,
      SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.castSucc)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_proj_refl : ∀ i : Fin m,
      SetValuedMap.image
        (setComp (NormedSpace.metricProjSet (A i)) (metricReflSet (A (cyclicNext hm i))))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_refl : ∀ i : Fin m,
      SetValuedMap.image (metricReflSet (A (cyclicNext hm i)))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    (hU_proj : ∀ i : Fin m,
      SetValuedMap.image (NormedSpace.metricProjSet (A (cyclicNext hm i)))
        (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
          (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆
        W i ∩ V i ∩ Metric.ball (x₀ i)
          (tangentApproxRadius (εW i) (shapiroMatrixConst b (𝒜 i)) (εBar i)))
    {n : ℕ} (hn : 1 ≤ n) :
    SetValuedMap.image (iterSetComp (extCyclicProjOp hm A) n)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U) ⊆
        SetValuedMap.image (iterSetComp (extCyclicProjOp hm A) n)
          (approxFixSet
            (4 * ∑ i : Fin m, prefixAffineErr εBar (fun j ↦ translateStarProjection (K j) (x₀ j)) i)
            (extCyclicProjOp hm A)) ∧
      fixSet (extCyclicProjOp hm A) = fixSet (cyclicProjOp m A) :=
  ⟨image_iterSetComp_extCyclicProjOp_fixSet_subset_approxFixSet hm hA_ne hA_closed hlam hx₀
    htan b h𝒜 hK hSV hεBar_pos hεBar_ne hU_step hU_traj hU_proj_refl hU_refl hU_proj hn,
    fixSet_extCyclicProjOp_eq_fixSet_cyclicProjOp hm A⟩

end FiniteDimensionalHybrid

end HybridCleanup

end Papers.arxiv_2502_12285
