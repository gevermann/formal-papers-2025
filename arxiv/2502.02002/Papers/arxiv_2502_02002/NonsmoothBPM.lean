module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Aadi Rane,
   Peter Richtárik, "The Ball-Proximal (="Broximal") Point Method: a New Algorithm, Convergence
   Theory, and Applications", arXiv:2502.02002 (arXiv:2502.02002v2),
   https://arxiv.org/abs/2502.02002. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_02002/README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2502_02002.ConvexConvergence

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Nonsmooth Optimization, Proximal Point Reformulation, and Linearized BPM

This module formalizes Section 3 and Appendix F of `arXiv:2502.02002v2` (`arXiv:2502.02002`) on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main declarations and source correspondence

- Proximal Euler–Lagrange characterization: `mem_realMinimizers_iff_gradient_eq_zero`,
  `moreauYosidaResolvent_erealOfReal_eq_singleton_proximalOp`, `eq_proximalOp_erealOfReal_iff`,
  `proximalOp_erealOfReal_eq_sub_smul_gradient`.
- `BPM` and `PPM` reformulation:
  `eq_sub_smul_gradient_of_mem_realBrox`, `eq_proximalOp_of_mem_realBrox`, `bpm_eq_proximalOp`,
  `realBrox_eq_singleton_proximalOp`, `proximalOp_mem_realBrox`,
  `pos_mul_norm_gradient_proximalOp_of_notMem_realMinimizers`.
- Linearized `BPM` and Normalized `GD`: `linearApprox`,
  `differentiable_linearApprox`, `convexOn_linearApprox`, `gradient_linearApprox`,
  `IsLinearizedBPMSeq`, `IsNormalizedGDSeq`, `realBrox_linearApprox_of_gradient_eq_zero`,
  `not_thm_linearized_bppm_at_zero_gradient`, `realBrox_linearApprox_eq_singleton`,
  `isLinearizedBPMSeq_of_isNormalizedGDSeq`, `isLinearizedBPMSeq_iff_isNormalizedGDSeq`.
- Constant-radius neighborhood convergence and adaptive/Polyak contraction:
  `normalizedGD_dist_sq_eq`, `normalizedGD_uniform_expectation_suboptimality_le`,
  `linearizedBPM_uniform_expectation_suboptimality_le`, `linearizedBPM_adaptive_dist_sq_le`,
  `linearizedBPM_polyak_dist_sq_le`.
- Joint 2D witness: `anisotropicQuad2D`, `exists_anisotropicQuad2D_nonsmooth_bpm_witness`.

## Formalization Notes

- `main.tex` (`arXiv:2502.02002v2`), Theorem 3.2
  (`\label{thm:linearized-bppm}`, lines 433–440 and 1615–1623): the theorem states without a
  non-stationarity guard that `x_{k+1} ∈ brox_{f_k}^{t_k}(x_k)` for
  `f_k(z) = f(x_k) + ⟪∇f(x_k), z - x_k⟫` equals `x_k - (t_k / ‖∇f(x_k)‖) ∇f(x_k)`, invoking the
  boundary-singleton branch of Theorem D.1. At `∇f(x_k) = 0` with
  `t_k > 0`, `f_k` is constant on `ℝ^d`, so `B_{t_k}(x_k) ∩ 𝒳_{f_k} = B_{t_k}(x_k) ≠ ∅` and
  `brox_{f_k}^{t_k}(x_k) = B_{t_k}(x_k)` (`not_thm_linearized_bppm_at_zero_gradient`). Under
  `gradient f (x k) ≠ 0` and `0 ≤ t k`, the singleton formula and trajectory equivalence hold
  (`realBrox_linearApprox_eq_singleton`, `isLinearizedBPMSeq_iff_isNormalizedGDSeq`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2502_02002

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti Topology VariationalAnalysis
open scoped NNReal RealInnerProductSpace

private lemma apply_add_inner_gradient_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f)
    (x y : EuclideanSpace ℝ (Fin d)) : f x + ⟪gradient f x, y - x⟫ ≤ f y := by
  have hmem : gradient f x ∈
      subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (erealOfReal f) x := by
    rw [subdifferential_erealOfReal_eq_singleton_gradient hf_diff hf_conv]; exact mem_singleton _
  simpa only [erealOfReal_apply, EReal.toReal_coe, innerₗ_apply_apply, real_inner_comm] using
    toReal_add_le_toReal_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) hmem (x' := y)
      (EReal.coe_ne_top _)

section PPMReformulation

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- First-order global optimality characterization for differentiable convex `f : ℝ^d → ℝ`. -/
theorem mem_realMinimizers_iff_gradient_eq_zero (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ realMinimizers f ↔ gradient f x = 0 := by
  rw [← minimizers_erealOfReal, minimizers_def, mem_ofPred,
    ← zero_mem_subdifferential_iff_isMinOn (innerₗ (EuclideanSpace ℝ (Fin d)))
      (isProperPotential_erealOfReal f),
    subdifferential_erealOfReal_eq_singleton_gradient hf_diff hf_conv, mem_singleton_iff, eq_comm]

/-- For differentiable convex `f` and `γ > 0`, `moreauYosidaResolvent (erealOfReal f) γ x` equals
`{proximalOp (erealOfReal f) γ x}`. -/
theorem moreauYosidaResolvent_erealOfReal_eq_singleton_proximalOp (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {γ : ℝ≥0} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    moreauYosidaResolvent (erealOfReal f) γ x = {proximalOp (erealOfReal f) γ x} :=
  moreauYosidaResolvent_eq_singleton_proximalOp (isProperPotential_erealOfReal f)
    (convex_epigraph_erealOfReal_iff.2 hf_conv)
    (lowerSemicontinuous_erealOfReal hf_diff.continuous.lowerSemicontinuous) hγ x

/-- Implicit gradient characterization of `proximalOp` for differentiable convex `f` and `γ > 0`. -/
theorem eq_proximalOp_erealOfReal_iff (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {γ : ℝ≥0} (hγ : 0 < γ) {x z : EuclideanSpace ℝ (Fin d)} :
    z = proximalOp (erealOfReal f) γ x ↔ z + (γ : ℝ) • gradient f z = x := by
  have hγ_ne : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hγ).ne'
  rw [eq_proximalOp_iff_mem_subdifferential (isProperPotential_erealOfReal f)
      (convex_epigraph_erealOfReal_iff.2 hf_conv)
      (lowerSemicontinuous_erealOfReal hf_diff.continuous.lowerSemicontinuous) hγ,
    subdifferential_erealOfReal_eq_singleton_gradient hf_diff hf_conv z, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsmul := congrArg ((γ : ℝ) • ·) h
    rw [smul_smul, mul_inv_cancel₀ hγ_ne, one_smul] at hsmul; rw [← hsmul, add_sub_cancel]
  · rw [show x - z = (γ : ℝ) • gradient f z by rw [← h, add_sub_cancel_left],
      smul_smul, inv_mul_cancel₀ hγ_ne, one_smul]

/-- Implicit gradient-step identity for `proximalOp` on differentiable convex `f : ℝ^d → ℝ`. -/
theorem proximalOp_erealOfReal_eq_sub_smul_gradient (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {γ : ℝ≥0} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    proximalOp (erealOfReal f) γ x = x - (γ : ℝ) • gradient f (proximalOp (erealOfReal f) γ x) :=
  eq_sub_of_add_eq ((eq_proximalOp_erealOfReal_iff hf_diff hf_conv hγ (x := x)).1 rfl)

/-- Normalized implicit gradient formula for a non-optimal `u ∈ realBrox f t x` (`t > 0`) on
differentiable convex `f`. -/
theorem eq_sub_smul_gradient_of_mem_realBrox (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {t : ℝ} (ht : 0 < t)
    {x u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ realBrox f t x) (hu_opt : u ∉ realMinimizers f) :
    gradient f u ≠ 0 ∧ ‖x - u‖ = t ∧ u = x - (t / ‖gradient f u‖) • gradient f u := by
  have hg_ne : gradient f u ≠ 0 :=
    fun hg0 ↦ hu_opt ((mem_realMinimizers_iff_gradient_eq_zero hf_diff hf_conv).2 hg0)
  have hu_brox : u ∈ brox (erealOfReal f) t x := by rwa [brox_erealOfReal]
  have hempty : closedBall x t ∩ minimizers (erealOfReal f) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun z hz ↦ hu_opt <| by
      rw [← minimizers_erealOfReal]
      exact (brox_subset_minimizers_of_inter_nonempty ⟨z, hz⟩).2 hu_brox
  have hnorm : ‖x - u‖ = t :=
    (existsUnique_mem_brox_and_norm_sub_eq (isProperPotential_erealOfReal f)
      (lowerSemicontinuous_erealOfReal hf_diff.continuous.lowerSemicontinuous)
      (convex_epigraph_erealOfReal_iff.2 hf_conv) (by simp) ht.le hempty).2 u hu_brox
  obtain ⟨c, hc, hsub, _⟩ := exists_nonneg_realBrox_le hf_conv ht hu
  rw [subdifferential_erealOfReal_eq_singleton_gradient hf_diff hf_conv u,
    mem_singleton_iff] at hsub
  have hc_norm : c * t = ‖gradient f u‖ := by rw [← hsub, norm_smul, Real.norm_of_nonneg hc, hnorm]
  have hc_ne : c ≠ 0 := fun hc0 ↦ hg_ne (norm_eq_zero.1 (by rw [← hc_norm, hc0, zero_mul]))
  have hxu : x - u = (t / ‖gradient f u‖) • gradient f u := by
    have h1 := congrArg (c⁻¹ • ·) hsub
    rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul,
      show c⁻¹ = t / ‖gradient f u‖ by rw [← hc_norm]; field_simp [hc_ne, ht.ne']] at h1
  exact ⟨hg_ne, hnorm, (sub_sub_cancel x u).symm.trans (congrArg (x - ·) hxu)⟩

/-- Every non-optimal `u ∈ realBrox f t x` (`t > 0`) of differentiable convex `f` equals
`proximalOp (erealOfReal f) (t / ‖gradient f u‖).toNNReal x`. -/
theorem eq_proximalOp_of_mem_realBrox (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {t : ℝ} (ht : 0 < t)
    {x u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ realBrox f t x) (hu_opt : u ∉ realMinimizers f) :
    u = proximalOp (erealOfReal f) (t / ‖gradient f u‖).toNNReal x := by
  obtain ⟨hg_ne, _, hu_eq⟩ := eq_sub_smul_gradient_of_mem_realBrox hf_diff hf_conv ht hu hu_opt
  have hγ_pos : 0 < t / ‖gradient f u‖ := div_pos ht (norm_pos_iff.2 hg_ne)
  rw [eq_proximalOp_erealOfReal_iff hf_diff hf_conv (Real.toNNReal_pos.2 hγ_pos),
    Real.coe_toNNReal _ hγ_pos.le]
  exact eq_sub_iff_add_eq.1 hu_eq

/-- Along any `IsRealBPMSeq f t x` on differentiable convex `f`, if `t k > 0` and `x (k + 1)` is
non-optimal, `x (k + 1)` is a proximal step with step size `t k / ‖gradient f (x (k + 1))‖`. -/
theorem bpm_eq_proximalOp (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f)
    {t : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)} (hseq : IsRealBPMSeq f t x) {k : ℕ}
    (ht : 0 < t k) (hx_opt : x (k + 1) ∉ realMinimizers f) :
    x (k + 1) = proximalOp (erealOfReal f) (t k / ‖gradient f (x (k + 1))‖).toNNReal (x k) :=
  eq_proximalOp_of_mem_realBrox hf_diff hf_conv ht (hseq k) hx_opt

/-- For differentiable convex `f` and `γ > 0`, letting `z := proximalOp (erealOfReal f) γ x`,
`realBrox f ((γ : ℝ) * ‖gradient f z‖) x = {z}`. -/
theorem realBrox_eq_singleton_proximalOp (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {γ : ℝ≥0} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    let z := proximalOp (erealOfReal f) γ x
    realBrox f ((γ : ℝ) * ‖gradient f z‖) x = {z} := by
  intro z; set t : ℝ := (γ : ℝ) * ‖gradient f z‖
  have hγ_pos : 0 < (γ : ℝ) := NNReal.coe_pos.2 hγ
  have hxz : x - z = (γ : ℝ) • gradient f z := by
    rw [← (eq_proximalOp_erealOfReal_iff hf_diff hf_conv hγ (x := x) (z := z)).1 rfl,
      add_sub_cancel_left]
  have hnorm_xz : ‖x - z‖ = t := by rw [hxz, norm_smul, Real.norm_of_nonneg hγ_pos.le]
  have hz_ball : z ∈ closedBall x t := by
    simp [mem_closedBall, dist_eq_norm, norm_sub_rev, hnorm_xz]
  have hz_brox : z ∈ realBrox f t x := mem_realBrox_iff.2 ⟨hz_ball, fun y hy ↦ by
    rw [mem_closedBall, dist_eq_norm] at hy
    have hconv_zy := apply_add_inner_gradient_le hf_diff hf_conv z y
    have hmul : 0 ≤ (γ : ℝ) * ⟪gradient f z, y - z⟫ := by
      rw [← real_inner_smul_left, ← hxz, show y - z = (y - x) + (x - z) by abel, inner_add_right,
        real_inner_self_eq_norm_sq, hnorm_xz, ← neg_neg ⟪x - z, y - x⟫, ← inner_neg_right, neg_sub]
      have hcs := real_inner_le_norm (x - z) (x - y); rw [hnorm_xz, norm_sub_rev x y] at hcs
      nlinarith [mul_le_mul_of_nonneg_left hy (mul_nonneg hγ_pos.le (norm_nonneg (gradient f z)))]
    linarith [nonneg_of_mul_nonneg_right hmul hγ_pos]⟩
  ext u; rw [mem_singleton_iff]; refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ hz_brox⟩
  rw [mem_realBrox_iff] at hu
  have hinner_np : ⟪x - z, u - z⟫ ≤ 0 := by
    rw [hxz, real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos hγ_pos.le
      (by linarith [hu.2 z hz_ball, apply_add_inner_gradient_le hf_diff hf_conv z u])
  have h3pt := inner_sub_sub_eq_half_norm_sq x u z; rw [hnorm_xz] at h3pt
  have hsq_le : ‖x - u‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hu.1) 2
  exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith)
    (sq_nonneg _))))).symm

/-- For differentiable convex `f` and `γ > 0`, `z := proximalOp (erealOfReal f) γ x` belongs to
`realBrox f ((γ : ℝ) * ‖gradient f z‖) x`. -/
theorem proximalOp_mem_realBrox (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    let z := proximalOp (erealOfReal f) γ x; z ∈ realBrox f ((γ : ℝ) * ‖gradient f z‖) x := by
  intro z; rw [realBrox_eq_singleton_proximalOp hf_diff hf_conv hγ x]; exact mem_singleton z

/-- When `z := proximalOp (erealOfReal f) γ x` (`γ > 0`) is non-optimal, `(γ : ℝ) * ‖gradient f z‖`
is positive and `realBrox f ((γ : ℝ) * ‖gradient f z‖) x = {z}`. -/
theorem pos_mul_norm_gradient_proximalOp_of_notMem_realMinimizers (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {γ : ℝ≥0} (hγ : 0 < γ) {x : EuclideanSpace ℝ (Fin d)}
    (hz_opt : proximalOp (erealOfReal f) γ x ∉ realMinimizers f) :
    let z := proximalOp (erealOfReal f) γ x
    0 < (γ : ℝ) * ‖gradient f z‖ ∧ realBrox f ((γ : ℝ) * ‖gradient f z‖) x = {z} := by
  intro z; exact ⟨mul_pos (NNReal.coe_pos.2 hγ) (norm_pos_iff.2 fun hg0 ↦
    hz_opt ((mem_realMinimizers_iff_gradient_eq_zero hf_diff hf_conv).2 hg0)),
    realBrox_eq_singleton_proximalOp hf_diff hf_conv hγ x⟩

end PPMReformulation

section LinearizedBPM

variable {d : ℕ}

/-- First-order affine model `z ↦ f x + ⟪gradient f x, z - x⟫` of `f : ℝ^d → ℝ` around `x`. -/
def linearApprox (f : EuclideanSpace ℝ (Fin d) → ℝ) (x z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f x + ⟪gradient f x, z - x⟫

theorem linearApprox_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x z : EuclideanSpace ℝ (Fin d)) :
    linearApprox f x z = f x + ⟪gradient f x, z - x⟫ := rfl

@[simp, grind =] theorem linearApprox_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : linearApprox f x z = f x + ⟪gradient f x, z - x⟫ := rfl

private lemma hasGradientAt_linearApprox (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : HasGradientAt (linearApprox f x) (gradient f x) z := by
  rw [hasGradientAt_iff_isLittleO]
  have hzero : (fun y ↦ linearApprox f x y - linearApprox f x z - ⟪gradient f x, y - z⟫) = 0 := by
    ext y; simp only [linearApprox_apply, Pi.zero_apply]
    rw [show y - x = (z - x) + (y - z) by abel, inner_add_right]; ring
  rw [hzero]; exact Asymptotics.isLittleO_zero _ _

/-- The affine model `linearApprox f x` is differentiable on `ℝ^d`. -/
theorem differentiable_linearApprox (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Differentiable ℝ (linearApprox f x) :=
  fun z ↦ (hasGradientAt_linearApprox f x z).differentiableAt

/-- The affine model `linearApprox f x` is convex on `Set.univ`. -/
theorem convexOn_linearApprox (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ConvexOn ℝ Set.univ (linearApprox f x) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
  simp only [linearApprox_apply, smul_eq_mul]
  rw [show a • y₁ + b • y₂ - x = a • (y₁ - x) + b • (y₂ - x) by
      calc a • y₁ + b • y₂ - x = a • y₁ + b • y₂ - (a + b) • x := by rw [hab, one_smul]
        _ = a • (y₁ - x) + b • (y₂ - x) := by module,
    inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact (by linear_combination f x * hab.symm : _ = _).le

/-- The gradient of `linearApprox f x` equals `gradient f x` everywhere. -/
@[simp] theorem gradient_linearApprox (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : gradient (linearApprox f x) z = gradient f x :=
  (hasGradientAt_linearApprox f x z).gradient

/-- Trajectory predicate for Linearized `BPM`. -/
def IsLinearizedBPMSeq (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : ℕ, x (k + 1) ∈ realBrox (linearApprox f (x k)) (t k) (x k)

theorem isLinearizedBPMSeq_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsLinearizedBPMSeq f t x = ∀ k, x (k + 1) ∈ realBrox (linearApprox f (x k)) (t k) (x k) := rfl

@[simp, grind =] theorem isLinearizedBPMSeq_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsLinearizedBPMSeq f t x ↔ ∀ k, x (k + 1) ∈ realBrox (linearApprox f (x k)) (t k) (x k) :=
  Iff.rfl

/-- Trajectory predicate for Normalized Gradient Descent (`‖GD‖`). -/
def IsNormalizedGDSeq (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : ℕ, x (k + 1) = x k - (t k / ‖gradient f (x k)‖) • gradient f (x k)

theorem isNormalizedGDSeq_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) : IsNormalizedGDSeq f t x =
      ∀ k, x (k + 1) = x k - (t k / ‖gradient f (x k)‖) • gradient f (x k) := rfl

@[simp, grind =] theorem isNormalizedGDSeq_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} : IsNormalizedGDSeq f t x ↔
      ∀ k, x (k + 1) = x k - (t k / ‖gradient f (x k)‖) • gradient f (x k) := Iff.rfl

/-- At a stationary point `gradient f x = 0`, `realBrox (linearApprox f x) t x = closedBall x t`. -/
theorem realBrox_linearApprox_of_gradient_eq_zero {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (t : ℝ) (hg0 : gradient f x = 0) :
    realBrox (linearApprox f x) t x = closedBall x t := by ext u; simp [mem_realBrox_iff, hg0]

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` (`f z = ‖z‖ ^ 2 / 2`, `x₀ = 0`, `t₀ = 1`) showing
that at `gradient f x₀ = 0`, `realBrox (linearApprox f x₀) t₀ x₀ = closedBall 0 1`. -/
theorem not_thm_linearized_bppm_at_zero_gradient :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0; let t₀ : ℝ := 1
    Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧
      realBrox (linearApprox f x₀) t₀ x₀ = closedBall 0 1 ∧
      (¬ ∃ v : EuclideanSpace ℝ (Fin 1), realBrox (linearApprox f x₀) t₀ x₀ = {v}) ∧
      ∃ x₁ ∈ realBrox (linearApprox f x₀) t₀ x₀,
        x₁ ≠ x₀ - (t₀ / ‖gradient f x₀‖) • gradient f x₀ := by
  intro f x₀ t₀
  have hhasGrad : ∀ z : EuclideanSpace ℝ (Fin 1), HasGradientAt f z z := fun z ↦ by
    rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
    filter_upwards [ball_mem_nhds z (by positivity : 0 < 2 * ε)] with y hy
    rw [mem_ball, dist_eq_norm] at hy
    have hid : ‖y‖ ^ 2 / 2 - ‖z‖ ^ 2 / 2 - ⟪z, y - z⟫ = ‖y - z‖ ^ 2 / 2 := by
      have h1 := norm_add_sq_real z (y - z); rw [add_sub_cancel] at h1; linarith
    dsimp [f]; rw [hid, abs_of_nonneg (by positivity)]; nlinarith [norm_nonneg (y - z)]
  have hf_conv : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    dsimp [f]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (a • x) (b • y)).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])) 2
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]⟩
  have hg0 : gradient f x₀ = 0 := (hhasGrad 0).gradient
  have hbrox := realBrox_linearApprox_of_gradient_eq_zero t₀ hg0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simpa [he₀_norm] using congrArg norm h
  have he₀_ball : e₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    simp [mem_closedBall, dist_eq_norm, he₀_norm]
  refine ⟨fun z ↦ (hhasGrad z).differentiableAt, hf_conv, hbrox, ?_, e₀, hbrox ▸ he₀_ball, ?_⟩
  · rintro ⟨v, hv⟩; rw [hbrox] at hv
    exact he₀_ne ((mem_singleton_iff.1 (hv ▸ he₀_ball)).trans
      (mem_singleton_iff.1 (hv ▸ mem_closedBall_self zero_le_one)).symm)
  · dsimp [x₀, t₀]; rw [hg0, smul_zero, sub_zero]; exact he₀_ne

/-- Closed-form singleton evaluation of the linearized broximal operator when `0 ≤ t` and
`gradient f x ≠ 0`. -/
theorem realBrox_linearApprox_eq_singleton {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 ≤ t) (hg : gradient f x ≠ 0) :
    realBrox (linearApprox f x) t x = {x - (t / ‖gradient f x‖) • gradient f x} := by
  have hgn_pos : 0 < ‖gradient f x‖ := norm_pos_iff.2 hg
  set u₀ : EuclideanSpace ℝ (Fin d) := x - (t / ‖gradient f x‖) • gradient f x
  have hu₀_sub : u₀ - x = -((t / ‖gradient f x‖) • gradient f x) := by dsimp [u₀]; abel
  have hu₀_norm : ‖u₀ - x‖ = t := by
    rw [hu₀_sub, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg ht hgn_pos.le),
      div_mul_cancel₀ t hgn_pos.ne']
  have hu₀_ball : u₀ ∈ closedBall x t := by simp [mem_closedBall, dist_eq_norm, hu₀_norm]
  have hu₀_val : linearApprox f x u₀ = f x - t * ‖gradient f x‖ := by
    rw [linearApprox_apply, hu₀_sub, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]; field_simp [hgn_pos.ne']; ring
  have hu₀_brox : u₀ ∈ realBrox (linearApprox f x) t x :=
    mem_realBrox_iff.2 ⟨hu₀_ball, fun z hz ↦ by
      rw [mem_closedBall, dist_eq_norm] at hz; rw [hu₀_val, linearApprox_apply]
      have hcs : ⟪-gradient f x, z - x⟫ ≤ ‖gradient f x‖ * t := (real_inner_le_norm _ _).trans
        (by rw [norm_neg]; exact mul_le_mul_of_nonneg_left hz hgn_pos.le)
      rw [inner_neg_left] at hcs; linarith⟩
  ext z; rw [mem_singleton_iff]; refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hu₀_brox⟩
  rw [mem_realBrox_iff] at hz
  have hfz_le : linearApprox f x z ≤ linearApprox f x u₀ := hz.2 u₀ hu₀_ball
  rw [linearApprox_apply, hu₀_val] at hfz_le
  have hz_sq : ‖z - x‖ ^ 2 ≤ t ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa [mem_closedBall, dist_eq_norm] using hz.1) 2
  have hzu_sq : ‖z - u₀‖ ^ 2 ≤ 0 := by
    rw [show z - u₀ = (z - x) + -(u₀ - x) by abel, norm_add_sq_real, norm_neg, hu₀_norm, hu₀_sub,
      neg_neg, real_inner_smul_right, real_inner_comm (gradient f x) (z - x)]
    have h2 : (t / ‖gradient f x‖) * ⟪gradient f x, z - x⟫ ≤ -t ^ 2 :=
      (mul_le_mul_of_nonneg_left (by linarith : ⟪gradient f x, z - x⟫ ≤ -(t * ‖gradient f x‖))
        (div_nonneg ht hgn_pos.le)).trans_eq (by field_simp [hgn_pos.ne'])
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hzu_sq (sq_nonneg _))))

/-- Every Normalized `GD` trajectory under `0 ≤ t k` is a Linearized `BPM` trajectory. -/
theorem isLinearizedBPMSeq_of_isNormalizedGDSeq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)} (ht : ∀ k, 0 ≤ t k)
    (hseq : IsNormalizedGDSeq f t x) : IsLinearizedBPMSeq f t x := fun k ↦ by
  by_cases hg : gradient f (x k) = 0
  · rw [realBrox_linearApprox_of_gradient_eq_zero (t k) hg, hseq k, hg, smul_zero, sub_zero]
    exact mem_closedBall_self (ht k)
  · rw [realBrox_linearApprox_eq_singleton (ht k) hg, mem_singleton_iff]; exact hseq k

/-- Under `0 ≤ t k` and `gradient f (x k) ≠ 0`, Linearized `BPM` and Normalized `GD` coincide. -/
theorem isLinearizedBPMSeq_iff_isNormalizedGDSeq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)} (ht : ∀ k, 0 ≤ t k)
    (hg : ∀ k, gradient f (x k) ≠ 0) :
    IsLinearizedBPMSeq f t x ↔ IsNormalizedGDSeq f t x := by
  simp_rw [isLinearizedBPMSeq_iff, isNormalizedGDSeq_iff,
    fun k ↦ realBrox_linearApprox_eq_singleton (ht k) (hg k), mem_singleton_iff]

private lemma normalizedGD_step_dist_sq_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x x_next x_star : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 ≤ t) (hg : gradient f x ≠ 0)
    (hx_next : x_next = x - (t / ‖gradient f x‖) • gradient f x) :
    ‖x_next - x_star‖ ^ 2 =
      ‖x - x_star‖ ^ 2 - 2 * t * (⟪gradient f x, x - x_star⟫ / ‖gradient f x‖) + t ^ 2 := by
  rw [show x_next - x_star = (x - x_star) + -((t / ‖gradient f x‖) • gradient f x) by
      rw [hx_next]; abel,
    norm_add_sq_real, inner_neg_right, real_inner_smul_right,
    real_inner_comm (gradient f x) (x - x_star), norm_neg, norm_smul,
    Real.norm_of_nonneg (div_nonneg ht (norm_nonneg _)),
    div_mul_cancel₀ t (norm_ne_zero_iff.2 hg)]
  ring

/-- One-step squared-distance identity along Normalized `GD` when `0 ≤ t k` and
`gradient f (x k) ≠ 0`. -/
theorem normalizedGD_dist_sq_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)} (hseq : IsNormalizedGDSeq f t x)
    (x_star : EuclideanSpace ℝ (Fin d)) {k : ℕ} (ht : 0 ≤ t k) (hg : gradient f (x k) ≠ 0) :
    ‖x (k + 1) - x_star‖ ^ 2 = ‖x k - x_star‖ ^ 2 -
      2 * t k * (⟪gradient f (x k), x k - x_star⟫ / ‖gradient f (x k)‖) + t k ^ 2 :=
  normalizedGD_step_dist_sq_eq ht hg (hseq k)

private lemma sum_fin_eq_sum_range (K : ℕ) (φ : ℕ → ℝ) :
    (∑ i : Fin K, φ i.1) = ∑ k ∈ Finset.range K, φ k := by
  induction K with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]; simp [ih]

private lemma sum_range_sub_succ (ψ : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (ψ k - ψ (k + 1)) = ψ 0 - ψ K := by
  induction K with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma integral_uniformOn_fin_sub_eq {K : ℕ} (hK : 0 < K) (φ : ℕ → ℝ) (c : ℝ) :
    (∫ i : Fin K, φ i.1 ∂uniformOn Set.univ) - c =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (φ k - c) := by
  rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul,
    sum_fin_eq_sum_range, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ (Nat.cast_pos.2 hK).ne']

private lemma normalizedGD_uniform_expectation_suboptimality_le_of_bound {K : ℕ} (hK : 0 < K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {t : ℝ} (ht : 0 < t)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hseq : IsNormalizedGDSeq f (fun _ ↦ t) x)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ realMinimizers f)
    {G : ℝ} (hG : ∀ k < K, ‖gradient f (x k)‖ ≤ G) :
    (∫ i : Fin K, f (x i) ∂uniformOn Set.univ) - f x_star ≤
      (G / (2 * t * (K : ℝ))) * ‖x 0 - x_star‖ ^ 2 + G * t / 2 := by
  have hG_nn : 0 ≤ G := (norm_nonneg _).trans (hG 0 hK)
  have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.2 hK).ne'
  have hstep : ∀ k ∈ Finset.range K, 2 * t * (f (x k) - f x_star) ≤
      G * (‖x k - x_star‖ ^ 2 - ‖x (k + 1) - x_star‖ ^ 2 + t ^ 2) := fun k hk ↦ by
    by_cases hg : gradient f (x k) = 0
    · have hx_min := (mem_realMinimizers_iff_gradient_eq_zero hf_diff hf_conv).2 hg
      rw [show x (k + 1) = x k by rw [hseq k, hg, smul_zero, sub_zero], sub_self, zero_add]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.2 (mem_realMinimizers_iff.1 hx_min x_star))).trans
        (mul_nonneg hG_nn (sq_nonneg t))
    · have hgn_pos : 0 < ‖gradient f (x k)‖ := norm_pos_iff.2 hg
      have hconv_k := apply_add_inner_gradient_le hf_diff hf_conv (x k) x_star
      have hfk_le : f (x k) - f x_star ≤ ⟪gradient f (x k), x k - x_star⟫ := by
        rw [show x_star - x k = -(x k - x_star) by abel, inner_neg_right] at hconv_k; linarith
      have hip_nn := (sub_nonneg.2 (mem_realMinimizers_iff.1 hx_star (x k))).trans hfk_le
      have hΔ : ‖x k - x_star‖ ^ 2 - ‖x (k + 1) - x_star‖ ^ 2 + t ^ 2 =
          2 * t * (⟪gradient f (x k), x k - x_star⟫ / ‖gradient f (x k)‖) := by
        linarith [normalizedGD_dist_sq_eq hseq x_star ht.le hg]
      have hΔ_nn : 0 ≤ ‖x k - x_star‖ ^ 2 - ‖x (k + 1) - x_star‖ ^ 2 + t ^ 2 := by
        rw [hΔ]; exact mul_nonneg (by positivity) (div_nonneg hip_nn hgn_pos.le)
      have hmul_eq : ‖gradient f (x k)‖ * (‖x k - x_star‖ ^ 2 - ‖x (k + 1) - x_star‖ ^ 2 + t ^ 2) =
          2 * t * ⟪gradient f (x k), x k - x_star⟫ := by
        rw [hΔ, show ‖gradient f (x k)‖ * (2 * t * (⟪gradient f (x k), x k - x_star⟫ /
          ‖gradient f (x k)‖)) = 2 * t * (‖gradient f (x k)‖ *
            (⟪gradient f (x k), x k - x_star⟫ / ‖gradient f (x k)‖)) by ring,
          mul_div_cancel₀ _ hgn_pos.ne']
      exact (mul_le_mul_of_nonneg_left hfk_le (by positivity)).trans
        (hmul_eq ▸ mul_le_mul_of_nonneg_right (hG k (Finset.mem_range.1 hk)) hΔ_nn)
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_range_sub_succ (fun k ↦ ‖x k - x_star‖ ^ 2) K, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  rw [integral_uniformOn_fin_sub_eq hK (fun k ↦ f (x k)) (f x_star)]
  have hD_pos : 0 < 2 * t * (K : ℝ) := by positivity
  refine le_of_mul_le_mul_left ?_ hD_pos
  rw [show 2 * t * (K : ℝ) * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (f (x k) - f x_star)) =
      2 * t * ∑ k ∈ Finset.range K, (f (x k) - f x_star) by
        rw [← mul_assoc, mul_assoc (2 * t), mul_inv_cancel₀ hK_ne, mul_one],
    show 2 * t * (K : ℝ) * ((G / (2 * t * (K : ℝ))) * ‖x 0 - x_star‖ ^ 2 + G * t / 2) =
      G * ‖x 0 - x_star‖ ^ 2 + G * ((K : ℝ) * t ^ 2) by
        rw [show 2 * t * (K : ℝ) * ((G / (2 * t * (K : ℝ))) * ‖x 0 - x_star‖ ^ 2 + G * t / 2) =
          (2 * t * (K : ℝ) * (G / (2 * t * (K : ℝ)))) * ‖x 0 - x_star‖ ^ 2 +
            G * ((K : ℝ) * t ^ 2) by ring, mul_div_cancel₀ G hD_pos.ne']]
  linarith [mul_nonneg hG_nn (sq_nonneg ‖x K - x_star‖)]

/-- Expected suboptimality neighborhood bound for Normalized `GD` with constant radius `t > 0`. -/
theorem normalizedGD_uniform_expectation_suboptimality_le {K : ℕ} (hK : 0 < K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {t : ℝ} (ht : 0 < t)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hseq : IsNormalizedGDSeq f (fun _ ↦ t) x)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ realMinimizers f) :
    let G := Finset.sup' Finset.univ (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hK))
      (fun i : Fin K ↦ ‖gradient f (x i)‖)
    (∫ i : Fin K, f (x i) ∂uniformOn Set.univ) - f x_star ≤
      (G / (2 * t * (K : ℝ))) * ‖x 0 - x_star‖ ^ 2 + G * t / 2 := by
  intro G; exact normalizedGD_uniform_expectation_suboptimality_le_of_bound (G := G)
    hK hf_diff hf_conv ht hseq hx_star fun k hk ↦
      (Finset.le_sup'_iff _).2 ⟨⟨k, hk⟩, Finset.mem_univ _, le_rfl⟩

/-- Expected suboptimality neighborhood bound for Linearized `BPM` with constant radius `t > 0`
over `K ≥ 1` non-stationary steps. -/
theorem linearizedBPM_uniform_expectation_suboptimality_le {K : ℕ} (hK : 0 < K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {t : ℝ} (ht : 0 < t)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hseq : IsLinearizedBPMSeq f (fun _ ↦ t) x)
    (hg : ∀ k < K, gradient f (x k) ≠ 0)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ realMinimizers f) :
    let G := Finset.sup' Finset.univ (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hK))
      (fun i : Fin K ↦ ‖gradient f (x i)‖)
    (∫ i : Fin K, f (x i) ∂uniformOn Set.univ) - f x_star ≤
      (G / (2 * t * (K : ℝ))) * ‖x 0 - x_star‖ ^ 2 + G * t / 2 := by
  intro G
  obtain ⟨y, hy0, hy_lt, hy_ngd⟩ : ∃ y : ℕ → EuclideanSpace ℝ (Fin d),
      y 0 = x 0 ∧ (∀ k < K, y k = x k) ∧ IsNormalizedGDSeq f (fun _ ↦ t) y := by
    let step := fun z : EuclideanSpace ℝ (Fin d) ↦ z - (t / ‖gradient f z‖) • gradient f z
    let y : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ if k ≤ K then x k else step^[k - K] (x K)
    refine ⟨y, by simp [y], fun k hk ↦ by simp [y, hk.le], isNormalizedGDSeq_iff.2 fun k ↦ ?_⟩
    rcases lt_trichotomy k K with hk_lt | hk_eq | hk_gt
    · have hmem := hseq k
      rw [realBrox_linearApprox_eq_singleton ht.le (hg k hk_lt), mem_singleton_iff] at hmem
      simpa [y, hk_lt, hk_lt.le] using hmem
    · subst hk_eq; simp [y, step]
    · simp [y, step, show ¬ k ≤ K by omega, show ¬ k + 1 ≤ K by omega,
        show k + 1 - K = (k - K) + 1 by omega, Function.iterate_succ_apply']
  have h := normalizedGD_uniform_expectation_suboptimality_le_of_bound (G := G)
    hK hf_diff hf_conv ht hy_ngd hx_star fun k hk ↦ by
      rw [hy_lt k hk]; exact (Finset.le_sup'_iff _).2 ⟨⟨k, hk⟩, Finset.mem_univ _, le_rfl⟩
  rwa [hy0, show (fun i : Fin K ↦ f (y i)) = fun i : Fin K ↦ f (x i) from
    funext fun i ↦ congrArg f (hy_lt i.1 i.2)] at h

/-- Adaptive-radius squared-distance contraction for Linearized `BPM`. -/
theorem linearizedBPM_adaptive_dist_sq_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (ht_pos : 0 < t k) (ht_le : t k ≤ ⟪gradient f (x k), x k - x_star⟫ / ‖gradient f (x k)‖)
    (hx_step : x (k + 1) ∈ realBrox (linearApprox f (x k)) (t k) (x k)) :
    gradient f (x k) ≠ 0 ∧ x (k + 1) = x k - (t k / ‖gradient f (x k)‖) • gradient f (x k) ∧
      ‖x (k + 1) - x_star‖ ^ 2 ≤ ‖x k - x_star‖ ^ 2 - t k ^ 2 := by
  have hg_ne : gradient f (x k) ≠ 0 := fun hg0 ↦ by rw [hg0, norm_zero, div_zero] at ht_le; linarith
  have hxk1 : x (k + 1) = x k - (t k / ‖gradient f (x k)‖) • gradient f (x k) := by
    rwa [realBrox_linearApprox_eq_singleton ht_pos.le hg_ne, mem_singleton_iff] at hx_step
  have hdist := normalizedGD_step_dist_sq_eq (x_star := x_star) ht_pos.le hg_ne hxk1
  exact ⟨hg_ne, hxk1, by linarith [mul_le_mul_of_nonneg_left ht_le (by positivity : 0 ≤ 2 * t k)]⟩

/-- Polyak-radius specialization of adaptive Linearized `BPM` on differentiable convex `f`. -/
theorem linearizedBPM_polyak_dist_sq_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    (hx_star : x_star ∈ realMinimizers f) {k : ℕ} (hx_not_min : x k ∉ realMinimizers f)
    (hx_step : x (k + 1) ∈ realBrox (linearApprox f (x k))
      ((f (x k) - f x_star) / ‖gradient f (x k)‖) (x k)) :
    let t_poly := (f (x k) - f x_star) / ‖gradient f (x k)‖
    0 < t_poly ∧ t_poly ≤ ⟪gradient f (x k), x k - x_star⟫ / ‖gradient f (x k)‖ ∧
      x (k + 1) = x k - ((f (x k) - f x_star) / ‖gradient f (x k)‖ ^ 2) • gradient f (x k) ∧
      ‖x (k + 1) - x_star‖ ^ 2 ≤ ‖x k - x_star‖ ^ 2 - t_poly ^ 2 := by
  intro t_poly
  have hgn_pos : 0 < ‖gradient f (x k)‖ := norm_pos_iff.2 fun hg0 ↦
    hx_not_min ((mem_realMinimizers_iff_gradient_eq_zero hf_diff hf_conv).2 hg0)
  have hfx_gt : f x_star < f (x k) :=
    lt_of_le_of_ne (mem_realMinimizers_iff.1 hx_star (x k)) fun heq ↦
      hx_not_min (mem_realMinimizers_iff.2 fun y ↦ heq ▸ mem_realMinimizers_iff.1 hx_star y)
  have ht_pos : 0 < t_poly := div_pos (sub_pos.2 hfx_gt) hgn_pos
  have hconv_k := apply_add_inner_gradient_le hf_diff hf_conv (x k) x_star
  have hfk_le : f (x k) - f x_star ≤ ⟪gradient f (x k), x k - x_star⟫ := by
    rw [show x_star - x k = -(x k - x_star) by abel, inner_neg_right] at hconv_k; linarith
  have ht_le : t_poly ≤ ⟪gradient f (x k), x k - x_star⟫ / ‖gradient f (x k)‖ :=
    div_le_div_of_nonneg_right hfk_le hgn_pos.le
  obtain ⟨_, hstep_eq, hdist_le⟩ :=
    linearizedBPM_adaptive_dist_sq_le (t := fun _ ↦ t_poly) ht_pos ht_le hx_step
  exact ⟨ht_pos, ht_le, (by dsimp [t_poly]; rw [div_div, sq] :
    t_poly / ‖gradient f (x k)‖ = (f (x k) - f x_star) / ‖gradient f (x k)‖ ^ 2) ▸ hstep_eq,
    hdist_le⟩

end LinearizedBPM

section NonVacuityWitness

/-- Anisotropic differentiable convex quadratic `f(z) = (z_0 - 1) ^ 2 / 2 + (z_1 - 2) ^ 2` on
`EuclideanSpace ℝ (Fin 2)` with unique global minimizer `(1, 2)`. -/
def anisotropicQuad2D (z : EuclideanSpace ℝ (Fin 2)) : ℝ := (z 0 - 1) ^ 2 / 2 + (z 1 - 2) ^ 2

theorem anisotropicQuad2D_def (z : EuclideanSpace ℝ (Fin 2)) :
    anisotropicQuad2D z = (z 0 - 1) ^ 2 / 2 + (z 1 - 2) ^ 2 := rfl

private lemma hasGradientAt_anisotropicQuad2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt anisotropicQuad2D
      (EuclideanSpace.single 0 (x 0 - 1) + EuclideanSpace.single 1 (2 * (x 1 - 2))) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [ball_mem_nhds x hε] with y hy; rw [mem_ball, dist_eq_norm] at hy
  have hnorm2 : (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 = ‖y - x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hinner : ⟪EuclideanSpace.single 0 (x 0 - 1) + EuclideanSpace.single 1 (2 * (x 1 - 2)),
      y - x⟫ = (x 0 - 1) * (y 0 - x 0) + 2 * (x 1 - 2) * (y 1 - x 1) := by
    rw [inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]; simp
  rw [show anisotropicQuad2D y - anisotropicQuad2D x -
      ⟪EuclideanSpace.single 0 (x 0 - 1) + EuclideanSpace.single 1 (2 * (x 1 - 2)), y - x⟫ =
      (y 0 - x 0) ^ 2 / 2 + (y 1 - x 1) ^ 2 by
        rw [anisotropicQuad2D_def, anisotropicQuad2D_def, hinner]; ring,
    Real.norm_of_nonneg (by positivity)]
  nlinarith [hnorm2, sq_nonneg (y 0 - x 0), norm_nonneg (y - x)]

private lemma convexOn_anisotropicQuad2D : ConvexOn ℝ Set.univ anisotropicQuad2D := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [anisotropicQuad2D_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  rw [show a * x 0 + b * y 0 - 1 = a * (x 0 - 1) + b * (y 0 - 1) by linear_combination hab,
    show a * x 1 + b * y 1 - 2 = a * (x 1 - 2) + b * (y 1 - 2) by linear_combination 2 * hab]
  have hd (u v : ℝ) : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    linear_combination (a * u ^ 2 + b * v ^ 2) * hab.symm
  nlinarith [hd (x 0 - 1) (y 0 - 1), hd (x 1 - 2) (y 1 - 2),
    sq_nonneg (x 0 - 1 - (y 0 - 1)), sq_nonneg (x 1 - 2 - (y 1 - 2)), mul_nonneg ha hb]

private lemma exists_anisotropicQuad2D_endpoints :
    ∃ x₀ x_star : EuclideanSpace ℝ (Fin 2),
      x₀ ≠ x_star ∧ ‖x₀ - x_star‖ = 5 ∧ x_star ∈ realMinimizers anisotropicQuad2D ∧
      ∀ z ∈ realMinimizers anisotropicQuad2D, z = x_star := by
  let x_star : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 2
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 4 + EuclideanSpace.single 1 6
  have hx_star_val : anisotropicQuad2D x_star = 0 := by simp [anisotropicQuad2D_def, x_star]
  have hx_star_min : x_star ∈ realMinimizers anisotropicQuad2D :=
    mem_realMinimizers_iff.2 fun y ↦ by rw [hx_star_val, anisotropicQuad2D_def]; positivity
  have hmin_eq : ∀ z ∈ realMinimizers anisotropicQuad2D, z = x_star := fun z hz ↦ by
    have hle := mem_realMinimizers_iff.1 hz x_star; rw [hx_star_val, anisotropicQuad2D_def] at hle
    have hz0 : z 0 = 1 := by linarith [sq_eq_zero_iff.1 (le_antisymm
      (by nlinarith [sq_nonneg (z 1 - 2)] : (z 0 - 1) ^ 2 ≤ 0) (sq_nonneg _))]
    have hz1 : z 1 = 2 := by linarith [sq_eq_zero_iff.1 (le_antisymm
      (by nlinarith [sq_nonneg (z 0 - 1)] : (z 1 - 2) ^ 2 ≤ 0) (sq_nonneg _))]
    ext i; fin_cases i <;> [simpa [x_star] using hz0; simpa [x_star] using hz1]
  have hsq : ‖x₀ - x_star‖ ^ 2 = 25 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x₀, x_star, Real.norm_eq_abs, sq_abs]; norm_num
  have hdist0 : ‖x₀ - x_star‖ = 5 := by nlinarith [norm_nonneg (x₀ - x_star)]
  exact ⟨x₀, x_star, fun h ↦ by simp [h] at hdist0, hdist0, hx_star_min, hmin_eq⟩

/-- Non-degenerate joint witness on `EuclideanSpace ℝ (Fin 2)` instantiating `anisotropicQuad2D`
at `x₀ = (4, 6)` and `x_star = (1, 2)` across proximal, constant-radius, and Polyak `BPM`. -/
theorem exists_anisotropicQuad2D_nonsmooth_bpm_witness :
    let f := anisotropicQuad2D
    let hne := Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 Nat.zero_lt_two)
    ∃ (x₀ x_star : EuclideanSpace ℝ (Fin 2)) (x_bpm x_lin x_poly : ℕ → EuclideanSpace ℝ (Fin 2)),
      Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧ x₀ ≠ x_star ∧ x_star ∈ realMinimizers f ∧
      x_bpm 0 = x₀ ∧ IsRealBPMSeq f (fun _ ↦ 1) x_bpm ∧ x_bpm 1 ∉ realMinimizers f ∧
      x_bpm 1 = proximalOp (erealOfReal f) (1 / ‖gradient f (x_bpm 1)‖).toNNReal x₀ ∧
      realBrox f (((1 : ℝ≥0) : ℝ) * ‖gradient f (proximalOp (erealOfReal f) 1 x₀)‖) x₀ =
        {proximalOp (erealOfReal f) 1 x₀} ∧
      x_lin 0 = x₀ ∧ IsLinearizedBPMSeq f (fun _ ↦ 1) x_lin ∧
      (∀ k < 2, gradient f (x_lin k) ≠ 0) ∧
      (∫ i : Fin 2, f (x_lin i) ∂uniformOn Set.univ) - f x_star ≤
        (Finset.sup' Finset.univ hne (fun i : Fin 2 ↦ ‖gradient f (x_lin i)‖) /
          (2 * 1 * (2 : ℝ))) * ‖x₀ - x_star‖ ^ 2 +
          Finset.sup' Finset.univ hne (fun i : Fin 2 ↦ ‖gradient f (x_lin i)‖) * 1 / 2 ∧
      x_poly 0 = x₀ ∧ x₀ ∉ realMinimizers f ∧
      ‖x_poly 1 - x_star‖ ^ 2 ≤ ‖x₀ - x_star‖ ^ 2 - ((f x₀ - f x_star) / ‖gradient f x₀‖) ^ 2 := by
  intro f hne; obtain ⟨x₀, x_star, hx₀_ne, hdist0, hx_star_min, hmin_eq⟩ :=
    exists_anisotropicQuad2D_endpoints
  have hf_diff : Differentiable ℝ f := fun x ↦ (hasGradientAt_anisotropicQuad2D x).differentiableAt
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_anisotropicQuad2D
  have hx₀_not_min : x₀ ∉ realMinimizers f := fun hm ↦ hx₀_ne (hmin_eq x₀ hm)
  have hg0_ne : gradient f x₀ ≠ 0 :=
    fun hg0 ↦ hx₀_not_min ((mem_realMinimizers_iff_gradient_eq_zero hf_diff hf_conv).2 hg0)
  obtain ⟨x_bpm, hbpm0, hbpm_seq_ereal⟩ := exists_isBPMSeq
    (lowerSemicontinuous_erealOfReal hf_diff.continuous.lowerSemicontinuous)
    (fun _ ↦ zero_le_one) x₀
  have hbpm_seq : IsRealBPMSeq f (fun _ ↦ 1) x_bpm := isBPMSeq_erealOfReal_iff.1 hbpm_seq_ereal
  have hbpm1_not_min : x_bpm 1 ∉ realMinimizers f := fun hm ↦ by
    have hle : ‖x_bpm 1 - x₀‖ ≤ 1 := by
      simpa [mem_closedBall, dist_eq_norm, hbpm0] using (hbpm_seq 0).1
    rw [hmin_eq (x_bpm 1) hm, norm_sub_rev] at hle; linarith
  obtain ⟨x_lin, hx_lin0, hx_lin_ngd⟩ : ∃ x_lin : ℕ → EuclideanSpace ℝ (Fin 2),
      x_lin 0 = x₀ ∧ IsNormalizedGDSeq f (fun _ ↦ 1) x_lin :=
    ⟨fun k ↦ (fun z ↦ z - (1 / ‖gradient f z‖) • gradient f z)^[k] x₀, rfl,
      fun k ↦ Function.iterate_succ_apply' _ k x₀⟩
  have hx_lin_seq := isLinearizedBPMSeq_of_isNormalizedGDSeq (fun _ ↦ zero_le_one) hx_lin_ngd
  have hx_lin_grad : ∀ k < 2, gradient f (x_lin k) ≠ 0 := by
    intro k hk; interval_cases k; · rwa [hx_lin0]
    intro hg1; have hstep0 : ‖x_lin 1 - x₀‖ ≤ 1 := by
      simpa [mem_closedBall, dist_eq_norm, hx_lin0] using (hx_lin_seq 0).1
    rw [hmin_eq (x_lin 1) ((mem_realMinimizers_iff_gradient_eq_zero hf_diff hf_conv).2 hg1),
      norm_sub_rev] at hstep0; linarith
  have hthm_f2 := linearizedBPM_uniform_expectation_suboptimality_le Nat.zero_lt_two
    hf_diff hf_conv zero_lt_one hx_lin_seq hx_lin_grad hx_star_min
  dsimp only at hthm_f2; rw [hx_lin0, Nat.cast_ofNat] at hthm_f2
  obtain ⟨x_poly, hx_poly0, hx_poly_step⟩ : ∃ x_poly : ℕ → EuclideanSpace ℝ (Fin 2),
      x_poly 0 = x₀ ∧ x_poly 1 ∈ realBrox (linearApprox f (x_poly 0))
        ((f (x_poly 0) - f x_star) / ‖gradient f (x_poly 0)‖) (x_poly 0) := by
    refine ⟨fun k ↦ Nat.casesOn k x₀ fun _ ↦
      x₀ - (((f x₀ - f x_star) / ‖gradient f x₀‖) / ‖gradient f x₀‖) • gradient f x₀, rfl, ?_⟩
    dsimp; rw [realBrox_linearApprox_eq_singleton
      (div_nonneg (sub_nonneg.2 (mem_realMinimizers_iff.1 hx_star_min x₀)) (norm_nonneg _)) hg0_ne]
    exact mem_singleton _
  have hpoly_bd := (linearizedBPM_polyak_dist_sq_le hf_diff hf_conv hx_star_min
    (hx_poly0.symm ▸ hx₀_not_min) hx_poly_step).2.2.2; rw [hx_poly0] at hpoly_bd
  exact ⟨x₀, x_star, x_bpm, x_lin, x_poly, hf_diff, hf_conv, hx₀_ne, hx_star_min, hbpm0, hbpm_seq,
    hbpm1_not_min, hbpm0 ▸ bpm_eq_proximalOp hf_diff hf_conv hbpm_seq zero_lt_one hbpm1_not_min,
    realBrox_eq_singleton_proximalOp hf_diff hf_conv zero_lt_one x₀,
    hx_lin0, hx_lin_seq, hx_lin_grad, hthm_f2, hx_poly0, hx₀_not_min, hpoly_bd⟩

end NonVacuityWitness

end Papers.arxiv_2502_02002
