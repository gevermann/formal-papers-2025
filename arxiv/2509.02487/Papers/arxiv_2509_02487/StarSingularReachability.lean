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

public import Papers.arxiv_2509_02487.SphereMeasure
public import Papers.arxiv_2509_02487.StarFunnelLemma8

import Papers.arxiv_2509_02487.ConicNavigation

/-!
# Measure-Zero Reachability of `R_i ∩ Z_i` (Appendix A.9)

This module proves that on unit spheres of dimension `n ≥ 2` (`3 ≤ Module.finrank ℝ E`), the set
of initial conditions in `M₀` whose closed-loop trajectories under the star-shaped obstacle
avoidance controller enter `R_i ∩ Z_i` at any finite time `t ≥ 0` has spherical surface measure
zero (`Papers.«arxiv-2509.02487».toSphere_reach_starFunnel_inter_Z_eq_zero`).

## Main declarations

- `Papers.«arxiv-2509.02487».toSphere_reach_starFunnel_inter_Z_eq_zero`: spherical surface
  measure zero of `{x₀ ∈ M₀ | ∃ t ≥ 0, ∃ i, starFlow P t x₀ ∈ R_i ∩ Z_i}`.

## Source correspondence

- `main.tex`: Appendix A.9 (`\label{proof:main_theorem}`,
  lines 1243–1268).
-/

@[expose] public section

open Filter MeasureTheory Measure Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2509_02487

section SingularReachability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

private lemma inner_self_eq_one (x : sphere (0 : E) 1) : ⟪(x : E), (x : E)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]

private lemma starAngleFunc_monotoneOn_starDomainF [CompleteSpace E]
    (P : StarControlParams E ι) (i : ι) {x₀ : sphere (0 : E) 1}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hdom : ∀ τ ∈ Icc a b, starFlow P τ x₀ ∈ starDomainF P i) :
    starAngleFunc P i (starFlow P a x₀) ≤ starAngleFunc P i (starFlow P b x₀) := by
  have hode : ∀ s ≥ 0, HasDerivAt (fun τ ↦ (starFlow P τ x₀ : E))
      (starVectorFieldAmbient P (starFlow P s x₀ : E)) s :=
    fun s _ ↦ hasDerivAt_starAmbientFlow P (x₀ : E) s
  have hcont : ContinuousOn (fun τ : ℝ ↦ starAngleFuncAmbient P i (starFlow P τ x₀ : E))
      (Icc a b) := fun τ hτ ↦ by
    by_cases hmem_sing : starFlow P τ x₀ ∈ frontier (P.U i) ∪ starZSet P i ∪ starVSet P i
    · exact (starAngleFunc_deriv_eq_zero P i hode (ha.trans hτ.1)
        ⟨starFlow P τ x₀, ⟨hdom τ hτ, hmem_sing⟩, rfl⟩).continuousAt.continuousWithinAt
    · obtain ⟨_, _, hd⟩ := starAngleFunc_deriv_pos P i hode (ha.trans hτ.1)
        ⟨starFlow P τ x₀, ⟨hdom τ hτ, hmem_sing⟩, rfl⟩
      exact hd.continuousAt.continuousWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
    (fun τ hτ ↦ by
      rw [interior_Icc] at hτ
      have hτab : τ ∈ Icc a b := ⟨hτ.1.le, hτ.2.le⟩
      by_cases hmem_sing : starFlow P τ x₀ ∈ frontier (P.U i) ∪ starZSet P i ∪ starVSet P i
      · exact (starAngleFunc_deriv_eq_zero P i hode (ha.trans hτ.1.le)
          ⟨starFlow P τ x₀, ⟨hdom τ hτab, hmem_sing⟩,
            rfl⟩).differentiableAt.differentiableWithinAt
      · obtain ⟨_, _, hd⟩ := starAngleFunc_deriv_pos P i hode (ha.trans hτ.1.le)
          ⟨starFlow P τ x₀, ⟨hdom τ hτab, hmem_sing⟩, rfl⟩
        exact hd.differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ by
      rw [interior_Icc] at hτ
      have hτab : τ ∈ Icc a b := ⟨hτ.1.le, hτ.2.le⟩
      by_cases hmem_sing : starFlow P τ x₀ ∈ frontier (P.U i) ∪ starZSet P i ∪ starVSet P i
      · rw [(starAngleFunc_deriv_eq_zero P i hode (ha.trans hτ.1.le)
          ⟨starFlow P τ x₀, ⟨hdom τ hτab, hmem_sing⟩, rfl⟩).deriv]
      · obtain ⟨d, hd0, hd⟩ := starAngleFunc_deriv_pos P i hode (ha.trans hτ.1.le)
          ⟨starFlow P τ x₀, ⟨hdom τ hτab, hmem_sing⟩, rfl⟩
        rw [hd.deriv]; exact hd0.le)
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private noncomputable def starZCurve (P : StarControlParams E ι) (i : ι) (θ : ℝ) :
    sphere (0 : E) 1 :=
  ⟨Real.cos θ • (P.g i : E) -
      Real.sin θ • (‖sphereProj (P.g i : E) (P.xd : E)‖⁻¹ •
        sphereProj (P.g i : E) (P.xd : E)), by
    set e₁ : E := (P.g i : E)
    set pxd : E := sphereProj e₁ (P.xd : E)
    set u : E := ‖pxd‖⁻¹ • pxd
    have hpxd_ne : pxd ≠ 0 := (starAngleFunc_wellDefined P i).1
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hpxd_ne)]
    have heu : ⟪e₁, u⟫ = 0 := by
      have h1 : ⟪e₁, pxd⟫ = 0 := by
        rw [real_inner_comm]; exact inner_sphereProj_self_of_mem (P.g i).2 (P.xd : E)
      simp only [u, real_inner_smul_right, h1, mul_zero]
    have hu_inner : ⟪u, u⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have he1 : ⟪e₁, e₁⟫ = 1 := inner_self_eq_one (P.g i)
    have hue : ⟪u, e₁⟫ = 0 := by rw [real_inner_comm]; exact heu
    rw [mem_sphere_zero_iff_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [one_pow, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [real_inner_smul_left, real_inner_smul_right, he1,
      hu_inner, heu, hue]
    linear_combination Real.cos_sq_add_sin_sq θ⟩

private lemma starZCurve_zero (P : StarControlParams E ι) (i : ι) :
    starZCurve P i 0 = P.g i := Subtype.ext (by simp [starZCurve])

private noncomputable def starZNegXdAngle (P : StarControlParams E ι) (i : ι) : ℝ :=
  Real.pi - Real.arccos ⟪(P.g i : E), (P.xd : E)⟫

private lemma starZNegXdAngle_mem_Ioo (P : StarControlParams E ι) (i : ι) :
    starZNegXdAngle P i ∈ Ioo (0 : ℝ) Real.pi := by
  have hgt1 : -1 < ⟪(P.g i : E), (P.xd : E)⟫ :=
    lt_of_le_of_ne (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere (P.g i))
      (norm_eq_of_mem_sphere P.xd)) fun h ↦ P.hg_ne_neg_xd i (Subtype.ext (by
        rw [coe_neg_sphere]; exact (inner_eq_neg_one_iff_of_norm_eq_one
          (norm_eq_of_mem_sphere (P.g i)) (norm_eq_of_mem_sphere P.xd)).1 h.symm))
  have hlt1 : ⟪(P.g i : E), (P.xd : E)⟫ < 1 :=
    (inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere (P.g i))
      (norm_eq_of_mem_sphere P.xd)).2 (Subtype.coe_ne_coe.2 (P.g_ne_xd i))
  exact ⟨sub_pos.2 (Real.arccos_lt_pi.2 hgt1),
    sub_lt_self Real.pi (Real.arccos_pos.2 hlt1)⟩

private lemma starZNegXdAngle_spec (P : StarControlParams E ι) (i : ι) :
    ∃ α : ℝ, α = Real.arccos ⟪(P.g i : E), (P.xd : E)⟫ ∧
      starZNegXdAngle P i = Real.pi - α ∧ 0 < α ∧ α < Real.pi ∧ 0 < Real.sin α := by
  have hα_ioo := starZNegXdAngle_mem_Ioo P i
  dsimp only [starZNegXdAngle] at hα_ioo
  exact ⟨_, rfl, rfl, by linarith [hα_ioo.2], by linarith [hα_ioo.1],
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα_ioo.2]) (by linarith [hα_ioo.1])⟩

private lemma starZCurve_neg_xd_angle (P : StarControlParams E ι) (i : ι) :
    starZCurve P i (starZNegXdAngle P i) = -P.xd := by
  set e₁ : E := (P.g i : E)
  set pxd : E := sphereProj e₁ (P.xd : E)
  set α : ℝ := Real.arccos ⟪e₁, (P.xd : E)⟫
  have hα := starZNegXdAngle_mem_Ioo P i
  dsimp only [starZNegXdAngle] at hα
  have hcosα : Real.cos α = ⟪e₁, (P.xd : E)⟫ := Real.cos_arccos
    (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere (P.g i))
      (norm_eq_of_mem_sphere P.xd))
    (real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere (P.g i))
      (norm_eq_of_mem_sphere P.xd))
  have hsinα_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.2]) (by linarith [hα.1])
  have hnorm_pxd : ‖pxd‖ = Real.sin α :=
    (sq_eq_sq₀ (norm_nonneg _) hsinα_pos.le).1 (by
      rw [norm_sphereProj_sq (P.g i).2, norm_eq_of_mem_sphere P.xd, one_pow, ← hcosα]
      linear_combination -Real.cos_sq_add_sin_sq α)
  apply Subtype.ext
  simp only [starZCurve, starZNegXdAngle, Real.cos_pi_sub, Real.sin_pi_sub, coe_neg_sphere]
  change -Real.cos α • e₁ - Real.sin α • (‖pxd‖⁻¹ • pxd) = -(P.xd : E)
  rw [hnorm_pxd, smul_smul, mul_inv_cancel₀ hsinα_pos.ne', one_smul, hcosα]
  dsimp only [pxd]
  rw [sphereProj_apply]
  module

private lemma starZCurve_eq_sin_comb (P : StarControlParams E ι) (i : ι) (φ : ℝ) :
    (starZCurve P i φ : E) =
      (Real.sin (φ + Real.arccos ⟪(P.g i : E), (P.xd : E)⟫) /
          Real.sin (Real.arccos ⟪(P.g i : E), (P.xd : E)⟫)) • (P.g i : E) -
        (Real.sin φ / Real.sin (Real.arccos ⟪(P.g i : E), (P.xd : E)⟫)) • (P.xd : E) := by
  set α := Real.arccos ⟪(P.g i : E), (P.xd : E)⟫
  have hα_ioo := starZNegXdAngle_mem_Ioo P i
  dsimp only [starZNegXdAngle] at hα_ioo
  have hα0 : 0 < α := by linarith [hα_ioo.2]
  have hαpi : α < Real.pi := by linarith [hα_ioo.1]
  have hcosα : Real.cos α = ⟪(P.g i : E), (P.xd : E)⟫ := Real.cos_arccos
    (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere (P.g i))
      (norm_eq_of_mem_sphere P.xd))
    (real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere (P.g i))
      (norm_eq_of_mem_sphere P.xd))
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  have hnorm_pxd : ‖sphereProj (P.g i : E) (P.xd : E)‖ = Real.sin α :=
    (sq_eq_sq₀ (norm_nonneg _) hsinα_pos.le).1 (by
      rw [norm_sphereProj_sq (P.g i).2, norm_eq_of_mem_sphere P.xd, one_pow, ← hcosα]
      linear_combination -Real.cos_sq_add_sin_sq α)
  have hxd_decomp : (P.xd : E) = Real.cos α • (P.g i : E) +
      Real.sin α • (‖sphereProj (P.g i : E) (P.xd : E)‖⁻¹ •
        sphereProj (P.g i : E) (P.xd : E)) := by
    rw [hnorm_pxd, smul_smul, mul_inv_cancel₀ hsinα_pos.ne', one_smul, hcosα, sphereProj_apply]
    abel
  have hc1 : Real.cos φ =
      (Real.sin (φ + α) / Real.sin α) - (Real.sin φ / Real.sin α) * Real.cos α := by
    rw [Real.sin_add]; field_simp [hsinα_pos.ne']; ring
  have hc2 : Real.sin φ = (Real.sin φ / Real.sin α) * Real.sin α := by
    field_simp [hsinα_pos.ne']
  calc (starZCurve P i φ : E)
      = Real.cos φ • (P.g i : E) -
          Real.sin φ • (‖sphereProj (P.g i : E) (P.xd : E)‖⁻¹ •
            sphereProj (P.g i : E) (P.xd : E)) := rfl
    _ = ((Real.sin (φ + α) / Real.sin α) - (Real.sin φ / Real.sin α) * Real.cos α) •
          (P.g i : E) -
        ((Real.sin φ / Real.sin α) * Real.sin α) •
          (‖sphereProj (P.g i : E) (P.xd : E)‖⁻¹ • sphereProj (P.g i : E) (P.xd : E)) := by
        rw [← hc1, ← hc2]
    _ = (Real.sin (φ + α) / Real.sin α) • (P.g i : E) -
        (Real.sin φ / Real.sin α) •
          (Real.cos α • (P.g i : E) +
            Real.sin α • (‖sphereProj (P.g i : E) (P.xd : E)‖⁻¹ •
              sphereProj (P.g i : E) (P.xd : E))) := by
        module
    _ = (Real.sin (φ + α) / Real.sin α) • (P.g i : E) -
        (Real.sin φ / Real.sin α) • (P.xd : E) := by
        rw [← hxd_decomp]

private lemma inner_xd_starZCurve (P : StarControlParams E ι) (i : ι) (φ : ℝ) :
    ⟪(P.xd : E), (starZCurve P i φ : E)⟫ =
      Real.cos (φ + Real.arccos ⟪(P.g i : E), (P.xd : E)⟫) := by
  set α := Real.arccos ⟪(P.g i : E), (P.xd : E)⟫
  have hα_ioo := starZNegXdAngle_mem_Ioo P i
  dsimp only [starZNegXdAngle] at hα_ioo
  have hα0 : 0 < α := by linarith [hα_ioo.2]
  have hαpi : α < Real.pi := by linarith [hα_ioo.1]
  have hcosα : Real.cos α = ⟪(P.g i : E), (P.xd : E)⟫ := Real.cos_arccos
    (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere (P.g i))
      (norm_eq_of_mem_sphere P.xd))
    (real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere (P.g i))
      (norm_eq_of_mem_sphere P.xd))
  have hxg : ⟪(P.xd : E), (P.g i : E)⟫ = Real.cos α := by rw [real_inner_comm, hcosα]
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  have hnorm_pxd : ‖sphereProj (P.g i : E) (P.xd : E)‖ = Real.sin α :=
    (sq_eq_sq₀ (norm_nonneg _) hsinα_pos.le).1 (by
      rw [norm_sphereProj_sq (P.g i).2, norm_eq_of_mem_sphere P.xd, one_pow, ← hcosα]
      linear_combination -Real.cos_sq_add_sin_sq α)
  have h1 : ⟪(P.xd : E), sphereProj (P.g i : E) (P.xd : E)⟫ = Real.sin α ^ 2 := by
    have horth : ⟪(P.g i : E), sphereProj (P.g i : E) (P.xd : E)⟫ = 0 := by
      rw [real_inner_comm]; exact inner_sphereProj_self_of_mem (P.g i).2 (P.xd : E)
    calc ⟪(P.xd : E), sphereProj (P.g i : E) (P.xd : E)⟫
        = ⟪sphereProj (P.g i : E) (P.xd : E) + ⟪(P.g i : E), (P.xd : E)⟫ • (P.g i : E),
            sphereProj (P.g i : E) (P.xd : E)⟫ := by simp [sphereProj_apply]
      _ = ‖sphereProj (P.g i : E) (P.xd : E)‖ ^ 2 := by
          rw [inner_add_left, real_inner_smul_left, horth, mul_zero, add_zero,
            real_inner_self_eq_norm_sq]
      _ = Real.sin α ^ 2 := by rw [hnorm_pxd]
  simp only [starZCurve, inner_sub_right, real_inner_smul_right, h1, hnorm_pxd, hxg, Real.cos_add]
  have hinv : (Real.sin α)⁻¹ * Real.sin α ^ 2 = Real.sin α := by
    field_simp [hsinα_pos.ne']
  rw [hinv]

private lemma starZSet_subset_twoPlane (P : StarControlParams E ι) (i : ι) :
    starZSet P i ⊆
      {x : sphere (0 : E) 1 | (x : E) ∈ Submodule.span ℝ {(P.xd : E), (P.g i : E)}} := by
  intro x hx
  have hsub : ∀ {a b : sphere (0 : E) 1}, a ≠ -b → x ∈ geodesicSet a b →
      (x : E) ∈ Submodule.span ℝ {(a : E), (b : E)} := by
    intro a b hab hgab
    obtain ⟨c, d, _, _, hxc⟩ := (mem_geodesicSet_iff_mem_convexCone hab).1 hgab
    rw [hxc]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ d
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  rcases hx with h1 | h2
  · have hsp := hsub (fun h ↦ P.g_ne_xd i (by rwa [neg_neg] at h)) h1
    exact (Submodule.span_le (p := Submodule.span ℝ {(P.xd : E), (P.g i : E)})).2 (fun _ h ↦ by
      rcases h with rfl | rfl
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · rw [coe_neg_sphere]
        exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))) hsp
  · have hsp := hsub (fun h ↦ P.hg_ne_neg_xd i (neg_eq_iff_eq_neg.1 (by rwa [neg_neg] at h))) h2
    exact (Submodule.span_le (p := Submodule.span ℝ {(P.xd : E), (P.g i : E)})).2 (fun _ h ↦ by
      rcases h with rfl | rfl
      · rw [coe_neg_sphere]
        exact Submodule.neg_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · rw [coe_neg_sphere]
        exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))) hsp

private lemma eq_starZCurve_arccos_of_mem_starZSet (P : StarControlParams E ι) (i : ι)
    {x : sphere (0 : E) 1} (hx : x ∈ starZSet P i) :
    x = starZCurve P i (Real.arccos ⟪(P.g i : E), (x : E)⟫) := by
  set e₁ : E := (P.g i : E)
  set pxd : E := sphereProj e₁ (P.xd : E)
  set θ : ℝ := Real.arccos ⟪e₁, (x : E)⟫
  have hpxd_ne : pxd ≠ 0 := (starAngleFunc_wellDefined P i).1
  have hcosθ : Real.cos θ = ⟪e₁, (x : E)⟫ := Real.cos_arccos
    (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere (P.g i))
      (norm_eq_of_mem_sphere x))
    (real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere (P.g i))
      (norm_eq_of_mem_sphere x))
  have hsinθ_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hnorm_px : ‖sphereProj e₁ (x : E)‖ = Real.sin θ :=
    (sq_eq_sq₀ (norm_nonneg _) hsinθ_nn).1 (by
      rw [norm_sphereProj_sq (P.g i).2, norm_eq_of_mem_sphere x, one_pow, ← hcosθ]
      linear_combination -Real.cos_sq_add_sin_sq θ)
  have hex_b : ∃ b : ℝ, 0 ≤ b ∧ sphereProj e₁ (x : E) = (-b) • pxd := by
    have hcone : ∀ {a : sphere (0 : E) 1}, a = P.g i ∨ a = -P.g i →
        a ≠ -(-P.xd) → x ∈ geodesicSet a (-P.xd) →
        ∃ b : ℝ, 0 ≤ b ∧ sphereProj e₁ (x : E) = (-b) • pxd := by
      intro a ha hna hga
      obtain ⟨c, b, _, hb0, hxc⟩ := (mem_geodesicSet_iff_mem_convexCone hna).1 hga
      have hpa : sphereProj e₁ (a : E) = 0 := by
        rcases ha with rfl | rfl
        · exact sphereProj_self_of_mem (P.g i).2
        · rw [coe_neg_sphere, map_neg, sphereProj_self_of_mem (P.g i).2, neg_zero]
      refine ⟨b, hb0, ?_⟩
      rw [hxc, map_add, map_smul, map_smul, hpa, smul_zero, zero_add, coe_neg_sphere, map_neg,
        smul_neg, neg_smul]
    rcases hx with h1 | h2
    · exact hcone (Or.inl rfl) (fun h ↦ P.g_ne_xd i (by rwa [neg_neg] at h)) h1
    · exact hcone (Or.inr rfl)
        (fun h ↦ P.hg_ne_neg_xd i (neg_eq_iff_eq_neg.1 (by rwa [neg_neg] at h))) h2
  obtain ⟨b, hb0, hpx_eq⟩ := hex_b
  have hbp_norm : b * ‖pxd‖ = Real.sin θ := by
    have h1 := congrArg norm hpx_eq
    rw [hnorm_px, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hb0] at h1
    exact h1.symm
  have hpx_final : sphereProj e₁ (x : E) = -(Real.sin θ • (‖pxd‖⁻¹ • pxd)) := by
    rw [hpx_eq, neg_smul, smul_smul, ← hbp_norm, mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hpxd_ne), mul_one]
  refine Subtype.ext ?_
  calc (x : E) = ⟪e₁, (x : E)⟫ • e₁ + sphereProj e₁ (x : E) := by
        simp [sphereProj_apply]
    _ = Real.cos θ • e₁ - Real.sin θ • (‖pxd‖⁻¹ • pxd) := by
        rw [hcosθ, hpx_final, sub_eq_add_neg]

private lemma starZCurve_mem_geodesicSet_xd_of_le_le_nxd (P : StarControlParams E ι) (i : ι)
    {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) (hnxd : θ₂ < starZNegXdAngle P i) :
    starZCurve P i θ₁ ∈ geodesicSet (starZCurve P i θ₂) P.xd := by
  obtain ⟨α, hα_eq, hangle, hα0, hαpi, hsinα_pos⟩ := starZNegXdAngle_spec P i
  rw [hangle] at hnxd
  have hθ₂_lt : θ₂ + α < Real.pi := by linarith
  have hne : starZCurve P i θ₂ ≠ -P.xd := fun h ↦ by
    have h1 := congrArg (fun w : sphere (0 : E) 1 ↦ ⟪(P.xd : E), (w : E)⟫) h
    rw [inner_xd_starZCurve, ← hα_eq, coe_neg_sphere, inner_neg_right, inner_self_eq_one P.xd] at h1
    have hcos_gt : -1 < Real.cos (θ₂ + α) := by
      rw [← Real.cos_pi]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl hθ₂_lt
    linarith
  have hsin_pos : 0 < Real.sin (θ₂ + α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) hθ₂_lt
  refine (mem_geodesicSet_iff_mem_convexCone hne).2 (mem_convexCone.2
    ⟨Real.sin (θ₁ + α) / Real.sin (θ₂ + α), Real.sin (θ₂ - θ₁) / Real.sin (θ₂ + α),
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hsin_pos.le,
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 h12) (by linarith)) hsin_pos.le,
      ?_⟩)
  rw [starZCurve_eq_sin_comb, starZCurve_eq_sin_comb, ← hα_eq]
  have hc1 : (Real.sin (θ₁ + α) / Real.sin (θ₂ + α)) * (Real.sin (θ₂ + α) / Real.sin α) =
      Real.sin (θ₁ + α) / Real.sin α := by
    field_simp [hsin_pos.ne', hsinα_pos.ne']
  have hc2 : (Real.sin (θ₁ + α) / Real.sin (θ₂ + α)) * (Real.sin θ₂ / Real.sin α) -
      Real.sin (θ₂ - θ₁) / Real.sin (θ₂ + α) = Real.sin θ₁ / Real.sin α := by
    field_simp [hsin_pos.ne', hsinα_pos.ne']
    rw [Real.sin_add, Real.sin_add, Real.sin_sub]
    have hsq := congrArg (fun z ↦ Real.sin θ₁ * Real.sin θ₂ * z) (Real.cos_sq_add_sin_sq α)
    linarith
  calc (Real.sin (θ₁ + α) / Real.sin α) • (P.g i : E) - (Real.sin θ₁ / Real.sin α) • (P.xd : E)
      = ((Real.sin (θ₁ + α) / Real.sin (θ₂ + α)) * (Real.sin (θ₂ + α) / Real.sin α)) •
          (P.g i : E) -
        ((Real.sin (θ₁ + α) / Real.sin (θ₂ + α)) * (Real.sin θ₂ / Real.sin α) -
          Real.sin (θ₂ - θ₁) / Real.sin (θ₂ + α)) • (P.xd : E) := by
        rw [hc1, hc2]
    _ = (Real.sin (θ₁ + α) / Real.sin (θ₂ + α)) •
          ((Real.sin (θ₂ + α) / Real.sin α) • (P.g i : E) -
            (Real.sin θ₂ / Real.sin α) • (P.xd : E)) +
        (Real.sin (θ₂ - θ₁) / Real.sin (θ₂ + α)) • (P.xd : E) := by
        module

private lemma starZCurve_mem_geodesicSet_xd_of_nxd_lt_ge (P : StarControlParams E ι) (i : ι)
    {θ₁ θ₂ : ℝ} (hnxd : starZNegXdAngle P i < θ₂) (h21 : θ₂ ≤ θ₁) (hpi : θ₁ ≤ Real.pi) :
    starZCurve P i θ₁ ∈ geodesicSet (starZCurve P i θ₂) P.xd := by
  obtain ⟨α, hα_eq, hangle, hα0, hαpi, hsinα_pos⟩ := starZNegXdAngle_spec P i
  rw [hangle] at hnxd
  have hθ₂_gt : Real.pi < θ₂ + α := by linarith
  have hne : starZCurve P i θ₂ ≠ -P.xd := fun h ↦ by
    have h1 := congrArg (fun w : sphere (0 : E) 1 ↦ ⟪(P.xd : E), (w : E)⟫) h
    rw [inner_xd_starZCurve, ← hα_eq, coe_neg_sphere, inner_neg_right, inner_self_eq_one P.xd] at h1
    have hcos_gt : -1 < Real.cos (θ₂ + α) := by
      rw [← Real.cos_pi]
      nth_rw 2 [← Real.cos_two_pi_sub]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl (by linarith)
    linarith
  have hsin_neg : Real.sin (θ₂ + α) < 0 := by
    rw [← neg_pos, ← Real.sin_sub_pi]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc1_nn : 0 ≤ Real.sin (θ₁ + α) / Real.sin (θ₂ + α) :=
    div_nonneg_of_nonpos (by
      rw [← neg_nonneg, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hsin_neg.le
  have hc2_nn : 0 ≤ Real.sin (θ₂ - θ₁) / Real.sin (θ₂ + α) :=
    div_nonneg_of_nonpos (by
      rw [← neg_nonneg, ← Real.sin_neg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hsin_neg.le
  refine (mem_geodesicSet_iff_mem_convexCone hne).2 (mem_convexCone.2
    ⟨Real.sin (θ₁ + α) / Real.sin (θ₂ + α), Real.sin (θ₂ - θ₁) / Real.sin (θ₂ + α),
      hc1_nn, hc2_nn, ?_⟩)
  rw [starZCurve_eq_sin_comb, starZCurve_eq_sin_comb, ← hα_eq]
  have hc1 : (Real.sin (θ₁ + α) / Real.sin (θ₂ + α)) * (Real.sin (θ₂ + α) / Real.sin α) =
      Real.sin (θ₁ + α) / Real.sin α := by
    field_simp [hsin_neg.ne, hsinα_pos.ne']
  have hc2 : (Real.sin (θ₁ + α) / Real.sin (θ₂ + α)) * (Real.sin θ₂ / Real.sin α) -
      Real.sin (θ₂ - θ₁) / Real.sin (θ₂ + α) = Real.sin θ₁ / Real.sin α := by
    field_simp [hsin_neg.ne, hsinα_pos.ne']
    rw [Real.sin_add, Real.sin_add, Real.sin_sub]
    have hsq := congrArg (fun z ↦ Real.sin θ₁ * Real.sin θ₂ * z) (Real.cos_sq_add_sin_sq α)
    linarith
  calc (Real.sin (θ₁ + α) / Real.sin α) • (P.g i : E) - (Real.sin θ₁ / Real.sin α) • (P.xd : E)
      = ((Real.sin (θ₁ + α) / Real.sin (θ₂ + α)) * (Real.sin (θ₂ + α) / Real.sin α)) •
          (P.g i : E) -
        ((Real.sin (θ₁ + α) / Real.sin (θ₂ + α)) * (Real.sin θ₂ / Real.sin α) -
          Real.sin (θ₂ - θ₁) / Real.sin (θ₂ + α)) • (P.xd : E) := by
        rw [hc1, hc2]
    _ = (Real.sin (θ₁ + α) / Real.sin (θ₂ + α)) •
          ((Real.sin (θ₂ + α) / Real.sin α) • (P.g i : E) -
            (Real.sin θ₂ / Real.sin α) • (P.xd : E)) +
        (Real.sin (θ₂ - θ₁) / Real.sin (θ₂ + α)) • (P.xd : E) := by
        module

private lemma starZCurve_mem_geodesicSet_neg_xd_of_le_nxd (P : StarControlParams E ι) (i : ι)
    {θ : ℝ} (h0 : 0 ≤ θ) (hnxd : θ ≤ starZNegXdAngle P i) :
    starZCurve P i θ ∈ geodesicSet (P.g i) (-P.xd) := by
  obtain ⟨α, hα_eq, hangle, hα0, hαpi, hsinα_pos⟩ := starZNegXdAngle_spec P i
  rw [hangle] at hnxd
  refine (mem_geodesicSet_iff_mem_convexCone
    (fun h ↦ P.g_ne_xd i (by rwa [neg_neg] at h))).2
    (mem_convexCone.2 ⟨Real.sin (θ + α) / Real.sin α, Real.sin θ / Real.sin α,
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hsinα_pos.le,
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)) hsinα_pos.le, ?_⟩)
  rw [starZCurve_eq_sin_comb, ← hα_eq, coe_neg_sphere, smul_neg, sub_eq_add_neg]

private lemma starZCurve_mem_geodesicSet_neg_xd_of_nxd_le_le (P : StarControlParams E ι) (i : ι)
    {θ₁ θ₂ : ℝ} (hnxd : starZNegXdAngle P i ≤ θ₁) (h12 : θ₁ ≤ θ₂) (hpi : θ₂ ≤ Real.pi) :
    starZCurve P i θ₁ ∈ geodesicSet (starZCurve P i θ₂) (-P.xd) := by
  rcases eq_or_lt_of_le h12 with rfl | hlt12
  · exact left_mem_geodesicSet _ _
  · obtain ⟨α, hα_eq, hangle, hα0, hαpi, hsinα_pos⟩ := starZNegXdAngle_spec P i
    rw [hangle] at hnxd
    have hne : starZCurve P i θ₂ ≠ -(-P.xd) := fun h ↦ by
      rw [neg_neg] at h
      have h1 := congrArg (fun w : sphere (0 : E) 1 ↦ ⟪(P.xd : E), (w : E)⟫) h
      rw [inner_xd_starZCurve, ← hα_eq, inner_self_eq_one P.xd] at h1
      have hcos_lt : Real.cos (θ₂ + α) < 1 := by
        rcases le_or_gt (θ₂ + α) Real.pi with hle | hgt
        · rw [← Real.cos_zero]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle (by linarith)
        · rw [← Real.cos_zero, ← Real.cos_two_pi_sub]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
      linarith
    have hsin_pos : 0 < Real.sin (θ₂ + α - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    refine (mem_geodesicSet_iff_mem_convexCone hne).2 (mem_convexCone.2
      ⟨Real.sin (θ₁ + α - Real.pi) / Real.sin (θ₂ + α - Real.pi),
        Real.sin (θ₂ - θ₁) / Real.sin (θ₂ + α - Real.pi),
        div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hsin_pos.le,
        div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hlt12.le) (by linarith))
          hsin_pos.le,
        ?_⟩)
    rw [starZCurve_eq_sin_comb, starZCurve_eq_sin_comb, ← hα_eq, coe_neg_sphere]
    have hc1 : (Real.sin (θ₁ + α - Real.pi) / Real.sin (θ₂ + α - Real.pi)) *
        (Real.sin (θ₂ + α) / Real.sin α) = Real.sin (θ₁ + α) / Real.sin α := by
      field_simp [hsin_pos.ne', hsinα_pos.ne']
      rw [Real.sin_sub_pi, Real.sin_sub_pi]
      ring
    have hc2 : (Real.sin (θ₁ + α - Real.pi) / Real.sin (θ₂ + α - Real.pi)) *
        (Real.sin θ₂ / Real.sin α) +
        Real.sin (θ₂ - θ₁) / Real.sin (θ₂ + α - Real.pi) = Real.sin θ₁ / Real.sin α := by
      field_simp [hsin_pos.ne', hsinα_pos.ne']
      rw [Real.sin_sub_pi, Real.sin_sub_pi, Real.sin_add, Real.sin_add, Real.sin_sub]
      have hsq := congrArg (fun z ↦ Real.sin θ₁ * Real.sin θ₂ * z) (Real.cos_sq_add_sin_sq α)
      linarith
    calc (Real.sin (θ₁ + α) / Real.sin α) • (P.g i : E) - (Real.sin θ₁ / Real.sin α) • (P.xd : E)
        = ((Real.sin (θ₁ + α - Real.pi) / Real.sin (θ₂ + α - Real.pi)) *
            (Real.sin (θ₂ + α) / Real.sin α)) • (P.g i : E) -
          ((Real.sin (θ₁ + α - Real.pi) / Real.sin (θ₂ + α - Real.pi)) *
            (Real.sin θ₂ / Real.sin α) +
            Real.sin (θ₂ - θ₁) / Real.sin (θ₂ + α - Real.pi)) • (P.xd : E) := by
          rw [hc1, hc2]
      _ = (Real.sin (θ₁ + α - Real.pi) / Real.sin (θ₂ + α - Real.pi)) •
            ((Real.sin (θ₂ + α) / Real.sin α) • (P.g i : E) -
              (Real.sin θ₂ / Real.sin α) • (P.xd : E)) +
          (Real.sin (θ₂ - θ₁) / Real.sin (θ₂ + α - Real.pi)) • -(P.xd : E) := by
          module

private lemma starZCurve_mem_starZSet_of_mem_geodesicSet_xd (P : StarControlParams E ι) (i : ι)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi) (hne_nxd : θ ≠ starZNegXdAngle P i)
    {z : sphere (0 : E) 1} (hznxd : z ≠ -P.xd)
    (hz_geo : starZCurve P i θ ∈ geodesicSet z P.xd) :
    ∃ θ_z ∈ Icc (0 : ℝ) Real.pi, z = starZCurve P i θ_z ∧
      (θ < starZNegXdAngle P i → θ ≤ θ_z ∧ θ_z < starZNegXdAngle P i) ∧
      (starZNegXdAngle P i < θ → starZNegXdAngle P i < θ_z ∧ θ_z ≤ θ) := by
  set α := Real.arccos ⟪(P.g i : E), (P.xd : E)⟫
  have hα_ioo := starZNegXdAngle_mem_Ioo P i
  dsimp only [starZNegXdAngle] at hα_ioo hne_nxd
  have hα0 : 0 < α := by linarith [hα_ioo.2]
  have hαpi : α < Real.pi := by linarith [hα_ioo.1]
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  have hy_ne_xd : starZCurve P i θ ≠ P.xd := fun h ↦ by
    have h1 := congrArg (fun w : sphere (0 : E) 1 ↦ ⟪(P.xd : E), (w : E)⟫) h
    rw [inner_xd_starZCurve, inner_self_eq_one P.xd] at h1
    have hcos_lt : Real.cos (θ + α) < 1 := by
      rcases le_or_gt (θ + α) Real.pi with hle | hgt
      · rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle (by linarith [hθ.1])
      · rw [← Real.cos_zero, ← Real.cos_two_pi_sub]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hθ.2]) (by linarith [hθ.2])
    linarith
  obtain ⟨c, d, hc0, hd0, hzc⟩ := (mem_geodesicSet_iff_mem_convexCone hznxd).1 hz_geo
  have hc_pos : 0 < c := lt_of_le_of_ne hc0 fun h0 ↦ by
    apply hy_ne_xd; apply Subtype.ext
    have hn := norm_eq_of_mem_sphere (starZCurve P i θ)
    rw [hzc, ← h0, zero_smul, zero_add, norm_smul, Real.norm_of_nonneg hd0,
      norm_eq_of_mem_sphere P.xd, mul_one] at hn
    rw [hzc, ← h0, zero_smul, zero_add, hn, one_smul]
  have hz_expr : (z : E) = (c⁻¹ * (Real.sin (θ + α) / Real.sin α)) • (P.g i : E) -
      (c⁻¹ * (Real.sin θ / Real.sin α + d)) • (P.xd : E) := by
    have h1 : (z : E) = c⁻¹ • ((starZCurve P i θ : E) - d • (P.xd : E)) := by
      rw [hzc]; simp [hc_pos.ne']
    rw [h1, starZCurve_eq_sin_comb]
    simp only [smul_sub, smul_smul]
    module
  have hB_nn : 0 ≤ c⁻¹ * (Real.sin θ / Real.sin α + d) :=
    mul_nonneg (inv_nonneg.2 hc_pos.le)
      (add_nonneg (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) hsinα_pos.le) hd0)
  have hz_Z : z ∈ starZSet P i := by
    rcases lt_or_gt_of_ne hne_nxd with hlt | hgt
    · left
      have hθa_lt : θ + α < Real.pi := by linarith
      have hA_pos : 0 < c⁻¹ * (Real.sin (θ + α) / Real.sin α) :=
        mul_pos (inv_pos.2 hc_pos)
          (div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) hθa_lt) hsinα_pos)
      refine (mem_geodesicSet_iff_mem_convexCone
        (fun h ↦ P.g_ne_xd i (by rwa [neg_neg] at h))).2
        (mem_convexCone.2 ⟨c⁻¹ * (Real.sin (θ + α) / Real.sin α),
          c⁻¹ * (Real.sin θ / Real.sin α + d), hA_pos.le, hB_nn, ?_⟩)
      rw [hz_expr, coe_neg_sphere, smul_neg, sub_eq_add_neg]
    · right
      have hθa_gt : Real.pi < θ + α := by linarith
      have hsin_neg : Real.sin (θ + α) < 0 := by
        rw [← neg_pos, ← Real.sin_sub_pi]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2])
      have hA_pos : 0 < c⁻¹ * (-Real.sin (θ + α) / Real.sin α) :=
        mul_pos (inv_pos.2 hc_pos) (div_pos (neg_pos.2 hsin_neg) hsinα_pos)
      refine (mem_geodesicSet_iff_mem_convexCone
        (fun h ↦ P.hg_ne_neg_xd i (by have h' := congrArg Neg.neg h; simpa using h'))).2
        (mem_convexCone.2 ⟨c⁻¹ * (-Real.sin (θ + α) / Real.sin α),
          c⁻¹ * (Real.sin θ / Real.sin α + d), hA_pos.le, hB_nn, ?_⟩)
      rw [hz_expr, coe_neg_sphere, coe_neg_sphere, smul_neg, smul_neg]
      module
  set θ_z := Real.arccos ⟪(P.g i : E), (z : E)⟫
  have hθ_z_mem : θ_z ∈ Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hz_eq : z = starZCurve P i θ_z := eq_starZCurve_arccos_of_mem_starZSet P i hz_Z
  have hsin_rel : Real.sin (θ_z + α) / Real.sin α = c⁻¹ * (Real.sin (θ + α) / Real.sin α) := by
    set pg := sphereProj (P.xd : E) (P.g i : E)
    have hpg_ne : pg ≠ 0 := by
      intro h0
      have h1 : ‖pg‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
      rw [norm_sphereProj_sq P.xd.2, norm_eq_of_mem_sphere (P.g i), one_pow] at h1
      rw [real_inner_comm] at h1
      have hsq1 : ⟪(P.g i : E), (P.xd : E)⟫ = 1 ∨ ⟪(P.g i : E), (P.xd : E)⟫ = -1 := by
        rcases mul_eq_zero.1 (show (1 - ⟪(P.g i : E), (P.xd : E)⟫) *
            (1 + ⟪(P.g i : E), (P.xd : E)⟫) = 0 by linarith) with h | h
        · left; linarith
        · right; linarith
      rcases hsq1 with h | h
      · exact P.g_ne_xd i (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
          (norm_eq_of_mem_sphere (P.g i)) (norm_eq_of_mem_sphere P.xd)).1 h))
      · exact P.hg_ne_neg_xd i (Subtype.ext (by
          rw [coe_neg_sphere]; exact (inner_eq_neg_one_iff_of_norm_eq_one
            (norm_eq_of_mem_sphere (P.g i)) (norm_eq_of_mem_sphere P.xd)).1 h))
    have horth : ⟪pg, (P.xd : E)⟫ = 0 := inner_sphereProj_self_of_mem P.xd.2 (P.g i : E)
    have hpg_g : ⟪pg, (P.g i : E)⟫ = ‖pg‖ ^ 2 := by
      calc ⟪pg, (P.g i : E)⟫
          = ⟪pg, pg + ⟪(P.xd : E), (P.g i : E)⟫ • (P.xd : E)⟫ := by simp [pg, sphereProj_apply]
        _ = ‖pg‖ ^ 2 := by
            rw [inner_add_right, real_inner_smul_right, horth, mul_zero, add_zero,
              real_inner_self_eq_norm_sq]
    have h1 := congrArg (fun w : E ↦ ⟪pg, w⟫) hz_expr
    have h2 : (z : E) = (Real.sin (θ_z + α) / Real.sin α) • (P.g i : E) -
        (Real.sin θ_z / Real.sin α) • (P.xd : E) := by
      rw [hz_eq, starZCurve_eq_sin_comb]
    rw [h2] at h1
    simp only [inner_sub_right, real_inner_smul_right, hpg_g, horth, mul_zero, sub_zero] at h1
    exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hpg_ne)) h1
  have hcos_le : Real.cos (θ_z + α) ≤ Real.cos (θ + α) := by
    have hcos_rel : Real.cos (θ + α) = c * Real.cos (θ_z + α) + d := by
      have h1 := congrArg (fun w : E ↦ ⟪(P.xd : E), w⟫) hzc
      rw [inner_xd_starZCurve, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hz_eq, inner_xd_starZCurve, inner_self_eq_one P.xd, mul_one] at h1
      exact h1
    have h1_le_cd : 1 ≤ c + d := by
      calc (1 : ℝ) = ‖(starZCurve P i θ : E)‖ := (norm_eq_of_mem_sphere _).symm
        _ = ‖c • (z : E) + d • (P.xd : E)‖ := by rw [hzc]
        _ ≤ ‖c • (z : E)‖ + ‖d • (P.xd : E)‖ := norm_add_le _ _
        _ = c + d := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hc_pos.le, Real.norm_of_nonneg hd0,
              norm_eq_of_mem_sphere z, norm_eq_of_mem_sphere P.xd, mul_one, mul_one]
    have hc_le_1d : c ≤ 1 + d := by
      have hcz : c • (z : E) = (starZCurve P i θ : E) - d • (P.xd : E) := by
        rw [hzc]; abel
      calc c = ‖c • (z : E)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hc_pos.le, norm_eq_of_mem_sphere z, mul_one]
        _ = ‖(starZCurve P i θ : E) - d • (P.xd : E)‖ := by rw [hcz]
        _ ≤ ‖(starZCurve P i θ : E)‖ + ‖d • (P.xd : E)‖ := norm_sub_le _ _
        _ = 1 + d := by
            rw [norm_smul, Real.norm_of_nonneg hd0, norm_eq_of_mem_sphere _,
              norm_eq_of_mem_sphere P.xd, mul_one]
    have hprod : (1 - c) * Real.cos (θ_z + α) ≤ d := by
      rcases le_or_gt c 1 with hc1 | hc1
      · nlinarith [Real.cos_le_one (θ_z + α)]
      · nlinarith [Real.neg_one_le_cos (θ_z + α)]
    linarith
  refine ⟨θ_z, hθ_z_mem, hz_eq, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · dsimp only [starZNegXdAngle] at hlt ⊢
    have hθa_lt : θ + α < Real.pi := by linarith
    have hsin_z_pos : 0 < Real.sin (θ_z + α) := by
      have h1 : 0 < c⁻¹ * (Real.sin (θ + α) / Real.sin α) :=
        mul_pos (inv_pos.2 hc_pos)
          (div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) hθa_lt) hsinα_pos)
      rw [← hsin_rel, div_pos_iff] at h1
      rcases h1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · linarith
    have hθza_lt : θ_z + α < Real.pi := by
      by_contra! hge
      have : Real.sin (θ_z + α) ≤ 0 := by
        rw [← neg_nonneg, ← Real.sin_sub_pi]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ_z_mem.2])
      linarith
    refine ⟨?_, by linarith⟩
    by_contra! hlt_z
    exact not_lt_of_ge hcos_le
      (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hθ_z_mem.1]) hθa_lt.le (by linarith))
  · dsimp only [starZNegXdAngle] at hgt ⊢
    have hθa_gt : Real.pi < θ + α := by linarith
    have hsin_neg : Real.sin (θ + α) < 0 := by
      rw [← neg_pos, ← Real.sin_sub_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2])
    have hsin_z_neg : Real.sin (θ_z + α) < 0 := by
      have h1 : c⁻¹ * (Real.sin (θ + α) / Real.sin α) < 0 :=
        mul_neg_of_pos_of_neg (inv_pos.2 hc_pos) (div_neg_of_neg_of_pos hsin_neg hsinα_pos)
      rw [← hsin_rel, div_neg_iff] at h1
      rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · exact h
    have hθza_gt : Real.pi < θ_z + α := by
      by_contra! hle
      exact not_lt_of_ge
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ_z_mem.1]) hle) hsin_z_neg
    refine ⟨by linarith, ?_⟩
    by_contra! hgt_z
    have hcos_2pi : Real.cos (2 * Real.pi - (θ_z + α)) ≤ Real.cos (2 * Real.pi - (θ + α)) := by
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub]
      exact hcos_le
    have hα_eq : α = Real.arccos ⟪(P.g i : E), (P.xd : E)⟫ := rfl
    exact not_lt_of_ge hcos_2pi
      (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hθ_z_mem.2, hαpi, hα_eq])
        (by linarith [hθza_gt]) (by linarith [hgt_z]))

private lemma sphericalSep_le_of_mem_geodesicSet {x y b : sphere (0 : E) 1} (hxb : x ≠ -b)
    (hy : y ∈ geodesicSet x b) :
    sphericalSep (b : E) (y : E) ≤ sphericalSep (x : E) (b : E) := by
  by_cases heq : x = b
  · subst heq; simp only [geodesicSet_self, mem_singleton_iff] at hy; subst hy; exact le_rfl
  · obtain ⟨t, ht0, ht1, rfl⟩ := mem_geodesicSet.1 hy
    set φ := Real.arccos ⟪(x : E), (b : E)⟫
    have hφ_pos : 0 < φ := Real.arccos_pos.2
      ((inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere x)
        (norm_eq_of_mem_sphere b)).2 (Subtype.coe_ne_coe.2 heq))
    have hφ_lt_pi : φ < Real.pi := Real.arccos_lt_pi.2 (lt_of_le_of_ne
      (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere b))
      fun h ↦ hxb (Subtype.ext (by
        rw [coe_neg_sphere]
        exact (inner_eq_neg_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x)
          (norm_eq_of_mem_sphere b)).1 h.symm)))
    have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt_pi
    have hcosφ : Real.cos φ = ⟪(x : E), (b : E)⟫ := Real.cos_arccos
      (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere b))
      (real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere b))
    have hbx : ⟪(b : E), (x : E)⟫ = Real.cos φ := by rw [real_inner_comm, hcosφ]
    have hinner : ⟪(b : E), (geodesicParam x b t : E)⟫ = Real.cos ((1 - t) * φ) := by
      rw [coe_geodesicParam_of_ne heq hxb, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, hbx, inner_self_eq_one b, mul_one]
      have htrig : Real.sin ((1 - t) * φ) * Real.cos φ + Real.sin (t * φ) =
          Real.sin φ * Real.cos ((1 - t) * φ) := by
        have h1 : t * φ = φ - (1 - t) * φ := by ring
        rw [h1, Real.sin_sub]
        ring
      calc Real.sin ((1 - t) * φ) / Real.sin φ * Real.cos φ + Real.sin (t * φ) / Real.sin φ
          = (Real.sin ((1 - t) * φ) * Real.cos φ + Real.sin (t * φ)) / Real.sin φ := by ring
        _ = (Real.sin φ * Real.cos ((1 - t) * φ)) / Real.sin φ := by rw [htrig]
        _ = Real.cos ((1 - t) * φ) := mul_div_cancel_left₀ _ hsin_pos.ne'
    rw [sphericalSep_apply, sphericalSep_apply, hinner, ← hcosφ]
    refine sub_le_sub_left ?_ 1
    exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (sub_nonneg.2 ht1) hφ_pos.le)
      hφ_lt_pi.le (mul_le_of_le_one_left hφ_pos.le (sub_le_self 1 ht0))

private lemma mem_geodesicSet_trans_right {w y z b : sphere (0 : E) 1}
    (hyb : y ≠ -b) (hzb : z ≠ -b)
    (hwy : w ∈ geodesicSet y b) (hyz : y ∈ geodesicSet z b) :
    w ∈ geodesicSet z b := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hw_eq⟩ := (mem_geodesicSet_iff_mem_convexCone hyb).1 hwy
  obtain ⟨d₁, d₂, hd₁, hd₂, hy_eq⟩ := (mem_geodesicSet_iff_mem_convexCone hzb).1 hyz
  refine (mem_geodesicSet_iff_mem_convexCone hzb).2 (mem_convexCone.2
    ⟨c₁ * d₁, c₁ * d₂ + c₂, mul_nonneg hc₁ hd₁, add_nonneg (mul_nonneg hc₁ hd₂) hc₂, ?_⟩)
  rw [hw_eq, hy_eq]
  module

private lemma toSphere_starFlow_preimage_singleton_null [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 3 ≤ Module.finrank ℝ E)
    (P : StarControlParams E ι) (p : sphere (0 : E) 1) :
    (volume : Measure E).toSphere
      {x₀ : sphere (0 : E) 1 | ∃ t ≥ (0 : ℝ), starFlow P t x₀ = p} = 0 := by
  let γ : ℝ → sphere (0 : E) 1 := fun t ↦ starFlow P (-t) p
  have hsub : {x₀ : sphere (0 : E) 1 | ∃ t ≥ (0 : ℝ), starFlow P t x₀ = p} ⊆ γ '' Ici 0 := by
    rintro x₀ ⟨t, ht0, htp⟩
    refine ⟨t, ht0, ?_⟩
    dsimp only [γ]
    rw [← htp, ← starFlow_add, neg_add_cancel, starFlow_zero]
  refine measure_mono_null hsub (toSphere_image_locallyLipschitz_Ici_eq_zero hdim fun N ↦ ?_)
  have hvf_cont : Continuous (starVectorFieldAmbient P) :=
    (lipschitzWith_starVectorFieldAmbient P).choose_spec.continuous
  have hflow_cont : Continuous (fun t : ℝ ↦ (γ t : E)) :=
    continuous_subtype_val.comp
      ((continuous_starFlow P).comp (continuous_neg.prodMk continuous_const))
  have hcomp : IsCompact (Icc (0 : ℝ) (N : ℝ)) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
    (hvf_cont.comp hflow_cont).continuousOn
  let C : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  refine ⟨C, ?_⟩
  have hlip_amb : LipschitzOnWith C (fun t : ℝ ↦ (γ t : E)) (Icc 0 (N : ℝ)) := by
    refine (convex_Icc (0 : ℝ) (N : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t ↦ -starVectorFieldAmbient P (γ t : E))
      (fun t _ ↦ ?_) (fun t ht ↦ ?_)
    · have hd1 := hasDerivAt_starAmbientFlow P (p : E) (-t)
      have hd2 : HasDerivAt (fun s : ℝ ↦ (γ s : E))
          (-starVectorFieldAmbient P (γ t : E)) t := by
        convert hd1.scomp t (hasDerivAt_neg t) using 1
        · rfl
        · exact (neg_one_smul ℝ (starVectorFieldAmbient P (γ t : E))).symm
      exact hd2.hasDerivWithinAt
    · rw [← NNReal.coe_le_coe, coe_nnNorm, norm_neg]
      exact (hM t ht).trans (le_max_left _ _)
  exact LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ hlip_amb.dist_le_mul x hx y hy

/-- **Measure-zero reachability of `⋃ i, R_i ∩ Z_i` (`main.tex`, Appendix A.9)**: on unit spheres
of dimension `n ≥ 2` (`3 ≤ Module.finrank ℝ E`), the set of initial conditions in `M₀` whose
closed-loop trajectories enter `R_i ∩ Z_i` at some time `t ≥ 0` has spherical surface measure
zero. -/
theorem toSphere_reach_starFunnel_inter_Z_eq_zero [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Finite ι]
    (P : StarControlParams E ι) (hsep : SufficientSeparation P) :
    (volume : Measure E).toSphere
      {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) |
        ∃ t ≥ (0 : ℝ), ∃ i : ι, starFlow P t x₀ ∈ starFunnelR P i ∩ starZSet P i} = 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsub : {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) |
      ∃ t ≥ (0 : ℝ), ∃ i : ι, starFlow P t x₀ ∈ starFunnelR P i ∩ starZSet P i} ⊆
      ⋃ i : ι, {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) |
        ∃ t ≥ (0 : ℝ), starFlow P t x₀ ∈ starFunnelR P i ∩ starZSet P i} := by
    rintro x₀ ⟨hx₀, t, ht0, i, hmem⟩
    exact Set.mem_iUnion.2 ⟨i, hx₀, t, ht0, hmem⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  let Θ_D_pos : Set ℝ :=
    {θ ∈ Icc (0 : ℝ) (starZNegXdAngle P i) | starZCurve P i θ ∈ dilation P.ε (P.U i)}
  let Θ_R_neg : Set ℝ :=
    {θ ∈ Icc (starZNegXdAngle P i) Real.pi | starZCurve P i θ ∈ starFunnelR P i}
  let p_pos : sphere (0 : E) 1 := starZCurve P i (sSup Θ_D_pos)
  let p_neg_inf : sphere (0 : E) 1 := starZCurve P i (sInf Θ_R_neg)
  let p_neg_sup : sphere (0 : E) 1 := starZCurve P i (sSup Θ_R_neg)
  have hcurve_cont : Continuous (starZCurve P i) := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hΘ_pos_ne : Θ_D_pos.Nonempty := ⟨0, ⟨le_rfl, (starZNegXdAngle_mem_Ioo P i).1.le⟩, by
    rw [starZCurve_zero]
    exact ⟨P.unsafe_nonempty i, ((sphericalSetSep_le_of_mem (P.hg_star i).1.1).trans_eq
      (sphericalSep_self (P.g i).2)).trans P.hε_pos.le⟩⟩
  have hΘ_pos_closed : IsClosed Θ_D_pos :=
    isClosed_Icc.inter ((isClosed_dilation P.ε (P.U i)).preimage hcurve_cont)
  have hΘ_pos_bdd : BddAbove Θ_D_pos := ⟨starZNegXdAngle P i, fun _ h ↦ h.1.2⟩
  have hsup_pos_mem : sSup Θ_D_pos ∈ Θ_D_pos :=
    hΘ_pos_closed.csSup_mem hΘ_pos_ne hΘ_pos_bdd
  have hΘ_R_neg_closed : IsClosed Θ_R_neg :=
    isClosed_Icc.inter ((isClosed_starFunnelR P i).preimage hcurve_cont)
  have hΘ_R_neg_bdd_below : BddBelow Θ_R_neg := ⟨starZNegXdAngle P i, fun _ h ↦ h.1.1⟩
  have hΘ_R_neg_bdd_above : BddAbove Θ_R_neg := ⟨Real.pi, fun _ h ↦ h.1.2⟩
  have hcov : {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) |
      ∃ t ≥ (0 : ℝ), starFlow P t x₀ ∈ starFunnelR P i ∩ starZSet P i} ⊆
      {x : sphere (0 : E) 1 | (x : E) ∈ Submodule.span ℝ {(P.xd : E), (P.g i : E)}} ∪
        ({x₀ : sphere (0 : E) 1 | ∃ t ≥ (0 : ℝ), starFlow P t x₀ = -P.g i} ∪
          ({x₀ : sphere (0 : E) 1 | ∃ t ≥ (0 : ℝ), starFlow P t x₀ = p_pos} ∪
            ({x₀ : sphere (0 : E) 1 | ∃ t ≥ (0 : ℝ), starFlow P t x₀ = p_neg_inf} ∪
              {x₀ : sphere (0 : E) 1 | ∃ t ≥ (0 : ℝ), starFlow P t x₀ = p_neg_sup}))) := by
    rintro x₀ ⟨hx₀, t₀, ht₀0, ht₀_mem⟩
    have hflow_cont : Continuous (fun t : ℝ ↦ starFlow P t x₀) :=
      (continuous_starFlow P).comp (continuous_id.prodMk continuous_const)
    let hitSet : Set ℝ := Ici (0 : ℝ) ∩
      (fun t ↦ starFlow P t x₀) ⁻¹' (starFunnelR P i ∩ starZSet P i)
    have hhit_closed : IsClosed hitSet := isClosed_Ici.inter
      (((isClosed_starFunnelR P i).inter (isClosed_starZSet P i)).preimage hflow_cont)
    have hhit_ne : hitSet.Nonempty := ⟨t₀, ht₀0, ht₀_mem⟩
    have hhit_bdd : BddBelow hitSet := ⟨0, fun _ h ↦ h.1⟩
    set t₁ := sInf hitSet
    have ht₁_mem : t₁ ∈ hitSet := hhit_closed.csInf_mem hhit_ne hhit_bdd
    rcases eq_or_lt_of_le ht₁_mem.1 with h0 | ht₁_pos
    · left
      have hx₀_Z : x₀ ∈ starZSet P i := by
        have h1 := ht₁_mem.2.2
        simp only [t₁, ← h0, starFlow_zero] at h1
        exact h1
      exact starZSet_subset_twoPlane P i hx₀_Z
    · right
      set y₁ := starFlow P t₁ x₀
      by_cases hy₁_ng : y₁ = -P.g i
      · exact Or.inl ⟨t₁, ht₁_mem.1, hy₁_ng⟩
      · right
        let K_other : Set (sphere (0 : E) 1) :=
          ⋃ j ∈ (Finset.univ.erase i), starFunnelR P j
        have hK_closed : IsClosed K_other :=
          isClosed_biUnion_finset fun j _ ↦ isClosed_starFunnelR P j
        have hy₁_not_K : y₁ ∉ K_other := by
          simp only [K_other, mem_iUnion, Finset.mem_erase]
          rintro ⟨j, ⟨hji, _⟩, hj⟩
          exact Set.disjoint_left.1 ((sufficientSeparation_def P).1 hsep j i hji) hj ht₁_mem.2.1
        have hy₁_F : y₁ ∈ starDomainF P i := by
          refine ⟨?_, hy₁_ng⟩
          have hy₁_M₀ := star_forwardInvariant_erodedFreeSpace_flow P hx₀ ht₁_mem.1
          by_cases hMε : y₁ ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U)
          · exact Or.inr hMε
          · left; rw [mem_erodedFreeSpace, not_and_or] at hMε
            rcases hMε with hxi | hall
            · exact False.elim (hy₁_M₀.1 (not_not.1 hxi))
            · push Not at hall; obtain ⟨a, haU, hlt_a⟩ := hall
              obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 haU
              have hy₁Nj : y₁ ∈ pNeighborhood P.ε (P.U j) :=
                ⟨⟨P.unsafe_nonempty j, (sphericalSetSep_le_of_mem hj).trans hlt_a.le⟩,
                  fun hti ↦ hy₁_M₀.1
                    (interior_mono (fun w hw ↦ mem_combinedUnsafeSet.2 ⟨j, hw⟩) hti)⟩
              by_cases hji : j = i
              · rwa [← hji]
              · exfalso; apply hy₁_not_K
                simp only [K_other, mem_iUnion, Finset.mem_erase]
                exact ⟨j, ⟨hji, Finset.mem_univ j⟩, pNeighborhood_subset_starFunnelR P j hy₁Nj⟩
        have hy₁_V : starAngleFunc P i y₁ = -1 :=
          (starAngleFunc_eq_neg_one_iff P i hy₁_F).2 ⟨ht₁_mem.2.2, hy₁_F⟩
        have hopen_t : ∀ᶠ s in 𝓝 t₁,
            starFlow P s x₀ ≠ -P.g i ∧ starFlow P s x₀ ∉ K_other :=
          (hflow_cont.continuousAt (x := t₁)).eventually
            (Filter.inter_mem
              (isClosed_singleton.isOpen_compl.mem_nhds (Set.mem_compl_singleton_iff.2 hy₁_ng))
              (hK_closed.isOpen_compl.mem_nhds hy₁_not_K))
        obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.1 hopen_t
        set δ := min t₁ δ₀
        have hδ_pos : 0 < δ := lt_min ht₁_pos hδ₀_pos
        have hdom_before : ∀ s ∈ Ioo (t₁ - δ) t₁,
            starFlow P s x₀ ∈ starDomainF P i ∧
              starFlow P s x₀ ∉ starFunnelR P i ∩ starZSet P i := by
          intro s hs
          have hs0 : 0 ≤ s := by linarith [hs.1, min_le_left t₁ δ₀]
          have hdist : dist s t₁ < δ₀ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.2 hs.2)]
            linarith [hs.1, min_le_right t₁ δ₀]
          obtain ⟨hng_s, hnotK_s⟩ := hδ₀ hdist
          have hs_M₀ := star_forwardInvariant_erodedFreeSpace_flow P hx₀ hs0
          have hs_F : starFlow P s x₀ ∈ starDomainF P i := by
            refine ⟨?_, hng_s⟩
            by_cases hMε : starFlow P s x₀ ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U)
            · exact Or.inr hMε
            · left; rw [mem_erodedFreeSpace, not_and_or] at hMε
              rcases hMε with hxi | hall
              · exact False.elim (hs_M₀.1 (not_not.1 hxi))
              · push Not at hall; obtain ⟨a, haU, hlt_a⟩ := hall
                obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 haU
                have hsNj : starFlow P s x₀ ∈ pNeighborhood P.ε (P.U j) :=
                  ⟨⟨P.unsafe_nonempty j, (sphericalSetSep_le_of_mem hj).trans hlt_a.le⟩,
                    fun hti ↦ hs_M₀.1
                      (interior_mono (fun w hw ↦ mem_combinedUnsafeSet.2 ⟨j, hw⟩) hti)⟩
                by_cases hji : j = i
                · rwa [← hji]
                · exfalso; apply hnotK_s
                  simp only [K_other, mem_iUnion, Finset.mem_erase]
                  exact ⟨j, ⟨hji, Finset.mem_univ j⟩, pNeighborhood_subset_starFunnelR P j hsNj⟩
          refine ⟨hs_F, fun hhit_s ↦ ?_⟩
          exact not_lt_of_ge (csInf_le hhit_bdd ⟨hs0, hhit_s⟩) hs.2
        have hZ_before : ∀ s ∈ Ioo (t₁ - δ) t₁,
            starFlow P s x₀ ∈ starZSet P i \ starFunnelR P i := by
          intro s hs
          obtain ⟨hs_F, hnot_inter⟩ := hdom_before s hs
          have hs0 : 0 ≤ s := by linarith [hs.1, min_le_left t₁ δ₀]
          have hmono := starAngleFunc_monotoneOn_starDomainF P i hs0 hs.2.le fun τ hτ ↦ by
            rcases eq_or_lt_of_le hτ.2 with rfl | hlt_τ
            · exact hy₁_F
            · exact (hdom_before τ ⟨lt_of_lt_of_le hs.1 hτ.1, hlt_τ⟩).1
          have hVs_le : starAngleFunc P i (starFlow P s x₀) ≤ -1 :=
            hmono.trans_eq hy₁_V
          have hVs_eq : starAngleFunc P i (starFlow P s x₀) = -1 :=
            le_antisymm hVs_le (starAngleFunc_mem_Icc P i hs_F).1
          have hs_Z : starFlow P s x₀ ∈ starZSet P i :=
            ((starAngleFunc_eq_neg_one_iff P i hs_F).1 hVs_eq).1
          exact ⟨hs_Z, fun hs_R ↦ hnot_inter ⟨hs_R, hs_Z⟩⟩
        let θ_fn : ℝ → ℝ := fun s ↦ Real.arccos ⟪(P.g i : E), (starFlow P s x₀ : E)⟫
        have hθ_cont : Continuous θ_fn :=
          Real.continuous_arccos.comp
            (continuous_const.inner (continuous_subtype_val.comp hflow_cont))
        have hy₁_eq : y₁ = starZCurve P i (θ_fn t₁) :=
          eq_starZCurve_arccos_of_mem_starZSet P i ht₁_mem.2.2
        have hθ₁_mem : θ_fn t₁ ∈ Icc (0 : ℝ) Real.pi :=
          ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        have hcurve_in_R : ∀ {θ : ℝ}, θ ∈ Icc (0 : ℝ) Real.pi →
            starZCurve P i θ ∉ interior (P.U i) →
            (θ ≤ sSup Θ_D_pos ∨
              (Θ_R_neg.Nonempty ∧ sInf Θ_R_neg ≤ θ ∧ θ ≤ sSup Θ_R_neg)) →
            starZCurve P i θ ∈ starFunnelR P i := by
          intro θ hθ hnot_int hbranch
          have hg_in_D : P.g i ∈ dilation P.ε (P.U i) :=
            ⟨P.unsafe_nonempty i, ((sphericalSetSep_le_of_mem (P.hg_star i).1.1).trans_eq
              (sphericalSep_self (P.g i).2)).trans P.hε_pos.le⟩
          rcases hbranch with hle_pos | ⟨hneg_ne, hge_neg, hle_neg⟩
          · by_cases hi_act : i ∈ starActiveIndexSet P
            · have hsup_lt : sSup Θ_D_pos < starZNegXdAngle P i :=
                lt_of_le_of_ne hsup_pos_mem.1.2 fun heq ↦ hi_act (by
                  have h1 := hsup_pos_mem.2
                  rw [heq, starZCurve_neg_xd_angle] at h1
                  exact h1)
              have hgeo : starZCurve P i θ ∈ starGeodesicUnion P i P.xd :=
                mem_starGeodesicUnion.2 ⟨starZCurve P i (sSup Θ_D_pos), hsup_pos_mem.2,
                  starZCurve_mem_geodesicSet_xd_of_le_le_nxd P i hθ.1 hle_pos hsup_lt⟩
              rw [starFunnelR_eq_of_mem_active hi_act]
              refine ⟨⟨hgeo, hnot_int⟩, (sphericalSetSep_le_of_mem hg_in_D).trans ?_⟩
              rw [sphericalSep_comm (starZCurve P i θ : E) (P.xd : E),
                sphericalSep_apply, sphericalSep_apply, inner_xd_starZCurve]
              set α := Real.arccos ⟪(P.g i : E), (P.xd : E)⟫
              have hα_eq : α = Real.arccos ⟪(P.g i : E), (P.xd : E)⟫ := rfl
              have hα_ioo := starZNegXdAngle_mem_Ioo P i
              dsimp only [starZNegXdAngle] at hα_ioo hsup_lt
              have hcosα : Real.cos α = ⟪(P.xd : E), (P.g i : E)⟫ := by
                rw [real_inner_comm]
                exact Real.cos_arccos
                  (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere (P.g i))
                    (norm_eq_of_mem_sphere P.xd))
                  (real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere (P.g i))
                    (norm_eq_of_mem_sphere P.xd))
              refine sub_le_sub_left ?_ 1
              rw [← hcosα]
              exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hα_ioo.2, hα_eq])
                (by linarith [hle_pos, hsup_lt, hα_eq]) (by linarith [hθ.1])
            · rw [starFunnelR_eq_of_notMem_active hi_act]
              exact ⟨mem_starGeodesicUnion.2 ⟨P.g i, hg_in_D,
                starZCurve_mem_geodesicSet_neg_xd_of_le_nxd P i hθ.1
                  (hle_pos.trans hsup_pos_mem.1.2)⟩, hnot_int⟩
          · have hinf_mem : sInf Θ_R_neg ∈ Θ_R_neg :=
              hΘ_R_neg_closed.csInf_mem hneg_ne hΘ_R_neg_bdd_below
            have hsup_mem : sSup Θ_R_neg ∈ Θ_R_neg :=
              hΘ_R_neg_closed.csSup_mem hneg_ne hΘ_R_neg_bdd_above
            by_cases hi_act : i ∈ starActiveIndexSet P
            · have hinf_gt : starZNegXdAngle P i < sInf Θ_R_neg :=
                lt_of_le_of_ne hinf_mem.1.1 fun heq ↦ False.elim (by
                  have h1 := hinf_mem.2
                  rw [← heq, starZCurve_neg_xd_angle] at h1
                  exact neg_xd_notMem_starFunnelR_of_mem_active P hi_act h1)
              have hinf_in : starZCurve P i (sInf Θ_R_neg) ∈ starFunnelR P i := hinf_mem.2
              have hsup_in : starZCurve P i (sSup Θ_R_neg) ∈ starFunnelR P i := hsup_mem.2
              rw [starFunnelR_eq_of_mem_active hi_act] at hinf_in hsup_in ⊢
              obtain ⟨z, hzD, hz_geo⟩ := mem_starGeodesicUnion.1 hinf_in.1.1
              have hznxd : z ≠ -P.xd := fun h ↦ hi_act (h ▸ hzD)
              have hinf_ne_nxd : starZCurve P i (sInf Θ_R_neg) ≠ -P.xd := fun h ↦
                False.elim (by
                  have h1 := hinf_mem.2
                  rw [h] at h1
                  exact neg_xd_notMem_starFunnelR_of_mem_active P hi_act h1)
              have hcurve_ne_nxd : starZCurve P i θ ≠ -P.xd := fun h ↦ by
                have hθ_gt : starZNegXdAngle P i < θ := lt_of_lt_of_le hinf_gt hge_neg
                have h2 := congrArg (fun w : sphere (0 : E) 1 ↦ ⟪(P.xd : E), (w : E)⟫) h
                rw [inner_xd_starZCurve, coe_neg_sphere, inner_neg_right,
                  inner_self_eq_one P.xd] at h2
                set α := Real.arccos ⟪(P.g i : E), (P.xd : E)⟫
                have hα_eq : α = Real.arccos ⟪(P.g i : E), (P.xd : E)⟫ := rfl
                have hα_ioo := starZNegXdAngle_mem_Ioo P i
                dsimp only [starZNegXdAngle] at hα_ioo hθ_gt
                have hcos_gt : -1 < Real.cos (θ + α) := by
                  rw [← Real.cos_pi]
                  nth_rw 2 [← Real.cos_two_pi_sub]
                  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hθ.2, hα_ioo.1, hα_eq])
                    le_rfl (by linarith [hθ_gt, hα_eq])
                linarith
              refine ⟨⟨mem_starGeodesicUnion.2 ⟨z, hzD, mem_geodesicSet_trans_right
                hinf_ne_nxd hznxd
                (starZCurve_mem_geodesicSet_xd_of_nxd_lt_ge P i hinf_gt hge_neg hθ.2)
                hz_geo⟩, hnot_int⟩, ?_⟩
              exact hsup_in.2.trans ((sphericalSep_comm _ _).trans_le
                (sphericalSep_le_of_mem_geodesicSet hcurve_ne_nxd
                  (starZCurve_mem_geodesicSet_xd_of_nxd_lt_ge P i
                    (lt_of_lt_of_le hinf_gt hge_neg) hle_neg hsup_mem.1.2)))
            · have hsup_in : starZCurve P i (sSup Θ_R_neg) ∈ starFunnelR P i := hsup_mem.2
              rw [starFunnelR_eq_of_notMem_active hi_act] at hsup_in ⊢
              obtain ⟨z, hzD, hz_geo⟩ := mem_starGeodesicUnion.1 hsup_in.1
              have hznxd : z ≠ -(-P.xd) := by
                rw [neg_neg]
                rintro rfl
                obtain ⟨_, hsep_le⟩ := hzD
                have hsep_mono : sphericalSetSep P.xd (combinedUnsafeSet P.U) ≤
                    sphericalSetSep P.xd (P.U i) :=
                  le_csInf ⟨_, P.g i, (P.hg_star i).1.1, rfl⟩ fun _ ⟨a, ha, heq⟩ ↦
                    heq ▸ sphericalSetSep_le_of_mem (mem_combinedUnsafeSet.2 ⟨i, ha⟩)
                exact P.hxd_safe ⟨⟨P.g i, mem_combinedUnsafeSet.2 ⟨i, (P.hg_star i).1.1⟩⟩,
                  hsep_mono.trans hsep_le⟩
              have hsup_ne_xd : starZCurve P i (sSup Θ_R_neg) ≠ -(-P.xd) := by
                rw [neg_neg]
                intro h
                have h1 := congrArg (fun w : sphere (0 : E) 1 ↦ ⟪(P.xd : E), (w : E)⟫) h
                rw [inner_xd_starZCurve, inner_self_eq_one P.xd] at h1
                set α := Real.arccos ⟪(P.g i : E), (P.xd : E)⟫
                have hα_eq : α = Real.arccos ⟪(P.g i : E), (P.xd : E)⟫ := rfl
                have hα_ioo := starZNegXdAngle_mem_Ioo P i
                have hsup_ge := hsup_mem.1.1
                dsimp only [starZNegXdAngle] at hα_ioo hsup_ge
                have hcos_lt : Real.cos (sSup Θ_R_neg + α) < 1 := by
                  rcases le_or_gt (sSup Θ_R_neg + α) Real.pi with hle | hgt
                  · rw [← Real.cos_zero]
                    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle
                      (by linarith [hsup_ge, hα_eq, Real.pi_pos])
                  · rw [← Real.cos_zero, ← Real.cos_two_pi_sub]
                    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
                      (by linarith [hsup_mem.1.2, hα_ioo.1, hα_eq])
                      (by linarith [hsup_mem.1.2, hα_ioo.1, hα_eq])
                linarith
              exact ⟨mem_starGeodesicUnion.2 ⟨z, hzD, mem_geodesicSet_trans_right
                hsup_ne_xd hznxd
                (starZCurve_mem_geodesicSet_neg_xd_of_nxd_le_le P i
                  (hinf_mem.1.1.trans hge_neg) hle_neg hsup_mem.1.2)
                hz_geo⟩, hnot_int⟩
        have hR_implies_branch : ∀ {θ : ℝ}, θ ∈ Icc (0 : ℝ) Real.pi →
            starZCurve P i θ ∈ starFunnelR P i →
            θ ≤ sSup Θ_D_pos ∨
              (Θ_R_neg.Nonempty ∧ sInf Θ_R_neg ≤ θ ∧ θ ≤ sSup Θ_R_neg) := by
          intro θ hθ hR_θ
          by_cases hle_nxd : θ ≤ starZNegXdAngle P i
          · left
            by_cases hD : starZCurve P i θ ∈ dilation P.ε (P.U i)
            · exact le_csSup hΘ_pos_bdd ⟨⟨hθ.1, hle_nxd⟩, hD⟩
            · by_cases hi_act : i ∈ starActiveIndexSet P
              · have hθ_lt_nxd : θ < starZNegXdAngle P i := lt_of_le_of_ne hle_nxd fun heq ↦ by
                  have h1 : starZCurve P i (starZNegXdAngle P i) ∈ starFunnelR P i := heq ▸ hR_θ
                  rw [starZCurve_neg_xd_angle] at h1
                  exact neg_xd_notMem_starFunnelR_of_mem_active P hi_act h1
                rw [starFunnelR_eq_of_mem_active hi_act] at hR_θ
                obtain ⟨z, hzD, hz_geo⟩ := mem_starGeodesicUnion.1 hR_θ.1.1
                have hznxd : z ≠ -P.xd := fun h ↦ hi_act (h ▸ hzD)
                obtain ⟨θ_z, hθ_z_mem, rfl, hlt_branch, _⟩ :=
                  starZCurve_mem_starZSet_of_mem_geodesicSet_xd P i hθ hθ_lt_nxd.ne hznxd hz_geo
                obtain ⟨hθ_le_z, hz_lt_nxd⟩ := hlt_branch hθ_lt_nxd
                exact hθ_le_z.trans
                  (le_csSup hΘ_pos_bdd ⟨⟨hθ_z_mem.1, hz_lt_nxd.le⟩, hzD⟩)
              · have hnxd_in_D : -P.xd ∈ dilation P.ε (P.U i) := by
                  simpa [mem_starActiveIndexSet] using hi_act
                have hnxd_mem_pos : starZNegXdAngle P i ∈ Θ_D_pos :=
                  ⟨⟨(starZNegXdAngle_mem_Ioo P i).1.le, le_rfl⟩,
                    (starZCurve_neg_xd_angle P i).symm ▸ hnxd_in_D⟩
                exact hle_nxd.trans (le_csSup hΘ_pos_bdd hnxd_mem_pos)
          · right
            push Not at hle_nxd
            have hmem_R_neg : θ ∈ Θ_R_neg := ⟨⟨hle_nxd.le, hθ.2⟩, hR_θ⟩
            exact ⟨⟨θ, hmem_R_neg⟩, csInf_le hΘ_R_neg_bdd_below hmem_R_neg,
              le_csSup hΘ_R_neg_bdd_above hmem_R_neg⟩
        have hbranch_t₁ := hR_implies_branch hθ₁_mem (hy₁_eq ▸ ht₁_mem.2.1)
        rcases hbranch_t₁ with hle_pos | ⟨hneg_ne, hge_neg, hle_neg⟩
        · left
          have hge_pos : sSup Θ_D_pos ≤ θ_fn t₁ := by
            have hlim : Tendsto θ_fn (𝓝[<] t₁) (𝓝 (θ_fn t₁)) :=
              hθ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hev : ∀ᶠ s in 𝓝[<] t₁, sSup Θ_D_pos ≤ θ_fn s := by
              filter_upwards [self_mem_nhdsWithin,
                nhdsWithin_le_nhds (Ioi_mem_nhds (sub_lt_self t₁ hδ_pos))] with s hs_lt hs_gt
              have hs_ioo : s ∈ Ioo (t₁ - δ) t₁ := ⟨hs_gt, hs_lt⟩
              have hs0 : 0 ≤ s := by linarith [hs_ioo.1, min_le_left t₁ δ₀]
              have hs_M₀ := star_forwardInvariant_erodedFreeSpace_flow P hx₀ hs0
              have hs_eq := eq_starZCurve_arccos_of_mem_starZSet P i (hZ_before s hs_ioo).1
              have hs_not_int : starZCurve P i (θ_fn s) ∉ interior (P.U i) := by
                rw [← hs_eq]
                exact fun hti ↦ hs_M₀.1
                  (interior_mono (fun w hw ↦ mem_combinedUnsafeSet.2 ⟨i, hw⟩) hti)
              by_contra! hlt_s
              exact (hZ_before s hs_ioo).2
                (hs_eq ▸ hcurve_in_R ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
                  hs_not_int (Or.inl hlt_s.le))
            exact ge_of_tendsto hlim hev
          refine ⟨t₁, ht₁_mem.1, ?_⟩
          change y₁ = starZCurve P i (sSup Θ_D_pos)
          rw [hy₁_eq, le_antisymm hle_pos hge_pos]
        · right
          by_cases h_at_inf : θ_fn t₁ ≤ sInf Θ_R_neg
          · left
            refine ⟨t₁, ht₁_mem.1, ?_⟩
            change y₁ = starZCurve P i (sInf Θ_R_neg)
            rw [hy₁_eq, le_antisymm h_at_inf hge_neg]
          · right
            push Not at h_at_inf
            have hge_sup : sSup Θ_R_neg ≤ θ_fn t₁ := by
              have hlim : Tendsto θ_fn (𝓝[<] t₁) (𝓝 (θ_fn t₁)) :=
                hθ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
              have hev : ∀ᶠ s in 𝓝[<] t₁, sSup Θ_R_neg ≤ θ_fn s := by
                filter_upwards [self_mem_nhdsWithin,
                  nhdsWithin_le_nhds (Ioi_mem_nhds (sub_lt_self t₁ hδ_pos)),
                  hlim (Ioi_mem_nhds h_at_inf)] with s hs_lt hs_gt hs_gt_inf
                have hs_ioo : s ∈ Ioo (t₁ - δ) t₁ := ⟨hs_gt, hs_lt⟩
                have hs0 : 0 ≤ s := by linarith [hs_ioo.1, min_le_left t₁ δ₀]
                have hs_M₀ := star_forwardInvariant_erodedFreeSpace_flow P hx₀ hs0
                have hs_eq := eq_starZCurve_arccos_of_mem_starZSet P i (hZ_before s hs_ioo).1
                have hs_not_int : starZCurve P i (θ_fn s) ∉ interior (P.U i) := by
                  rw [← hs_eq]
                  exact fun hti ↦ hs_M₀.1
                    (interior_mono (fun w hw ↦ mem_combinedUnsafeSet.2 ⟨i, hw⟩) hti)
                by_contra! hlt_s
                exact (hZ_before s hs_ioo).2
                  (hs_eq ▸ hcurve_in_R ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
                    hs_not_int (Or.inr ⟨hneg_ne, hs_gt_inf.le, hlt_s.le⟩))
              exact ge_of_tendsto hlim hev
            refine ⟨t₁, ht₁_mem.1, ?_⟩
            change y₁ = starZCurve P i (sSup Θ_R_neg)
            rw [hy₁_eq, le_antisymm hle_neg hge_sup]
  refine measure_mono_null hcov (measure_union_null
    (toSphere_image_twoPlane_eq_zero hdim (P.xd : E) (P.g i : E))
    (measure_union_null (toSphere_starFlow_preimage_singleton_null hdim P (-P.g i))
      (measure_union_null (toSphere_starFlow_preimage_singleton_null hdim P p_pos)
        (measure_union_null (toSphere_starFlow_preimage_singleton_null hdim P p_neg_inf)
          (toSphere_starFlow_preimage_singleton_null hdim P p_neg_sup)))))

/-- **Erratum witness (Appendix A.9, lines 1251–1254)**: there exists an inactive star-shaped
obstacle configuration `P : StarControlParams (EuclideanSpace ℝ (Fin 3)) Unit` (`() ∉ I_a`,
i.e., `-P.xd ∈ D_ε(U ())`) for which `∂R () ∩ Z () ∩ M_ε = ∅`, refuting the claim that
`∂R_i ∩ Z_i ∩ M_ε = {s_i}` is always a singleton. -/
theorem exists_inactive_frontier_inter_Z_inter_M_eps_empty :
    ∃ P : StarControlParams (EuclideanSpace ℝ (Fin 3)) Unit,
      () ∉ starActiveIndexSet P ∧
        frontier (starFunnelR P ()) ∩ starZSet P () ∩
          erodedFreeSpace P.ε (combinedUnsafeSet P.U) = ∅ := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₀_inner : ⟪e₀, e₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have he₁_inner : ⟪e₁, e₁⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  have he₀₁ : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have he₁₀ : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm]; exact he₀₁
  let xd₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨e₀, mem_sphere_zero_iff_norm.2 he₀_norm⟩
  let g₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨e₁, mem_sphere_zero_iff_norm.2 he₁_norm⟩
  let bVec : EuclideanSpace ℝ (Fin 3) :=
    (-(1 / 2 : ℝ)) • e₀ + (-(Real.sqrt 3 / 2)) • e₁
  have hb_norm : ‖bVec‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [one_pow, ← real_inner_self_eq_norm_sq]
    simp only [bVec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he₀_inner, he₁_inner, he₀₁, he₁₀]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  let b₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨bVec, mem_sphere_zero_iff_norm.2 hb_norm⟩
  have hgb_inner : ⟪(g₀ : EuclideanSpace ℝ (Fin 3)), (b₀ : EuclideanSpace ℝ (Fin 3))⟫ =
      -(Real.sqrt 3 / 2) := by
    change ⟪e₁, bVec⟫ = -(Real.sqrt 3 / 2)
    simp only [bVec, inner_add_right, real_inner_smul_right, he₁₀, he₁_inner]
    ring
  have hgb_ne : g₀ ≠ b₀ := fun h ↦ by
    have h1 := congrArg (fun w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ⟪(g₀ : EuclideanSpace ℝ (Fin 3)), (w : EuclideanSpace ℝ (Fin 3))⟫) h
    rw [hgb_inner, inner_self_eq_one g₀] at h1
    nlinarith [Real.sqrt_nonneg 3]
  have hgb_ne_neg : g₀ ≠ -b₀ := fun h ↦ by
    have h1 := congrArg (fun w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ⟪(g₀ : EuclideanSpace ℝ (Fin 3)), (w : EuclideanSpace ℝ (Fin 3))⟫) h
    rw [coe_neg_sphere, inner_neg_right, hgb_inner, inner_self_eq_one g₀] at h1
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hgeo_closed : IsClosed (geodesicSet g₀ b₀) := by
    have hcont_coe : Continuous fun t : ℝ ↦ (geodesicParam g₀ b₀ t : EuclideanSpace ℝ (Fin 3)) := by
      rw [show (fun t : ℝ ↦ (geodesicParam g₀ b₀ t : EuclideanSpace ℝ (Fin 3))) =
          fun t : ℝ ↦
            (Real.sin ((1 - t) * Real.arccos ⟪(g₀ : EuclideanSpace ℝ (Fin 3)),
                (b₀ : EuclideanSpace ℝ (Fin 3))⟫) /
              Real.sin (Real.arccos ⟪(g₀ : EuclideanSpace ℝ (Fin 3)),
                (b₀ : EuclideanSpace ℝ (Fin 3))⟫)) • (g₀ : EuclideanSpace ℝ (Fin 3)) +
            (Real.sin (t * Real.arccos ⟪(g₀ : EuclideanSpace ℝ (Fin 3)),
                (b₀ : EuclideanSpace ℝ (Fin 3))⟫) /
              Real.sin (Real.arccos ⟪(g₀ : EuclideanSpace ℝ (Fin 3)),
                (b₀ : EuclideanSpace ℝ (Fin 3))⟫)) • (b₀ : EuclideanSpace ℝ (Fin 3)) from
        funext (coe_geodesicParam_of_ne hgb_ne hgb_ne_neg)]
      fun_prop
    exact (isCompact_Icc.image (Continuous.subtype_mk hcont_coe _)).isClosed
  let U₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    conicObstacle g₀ (Real.pi / 12) ∪ geodesicSet g₀ b₀
  have hξ : 0 < Real.pi / 12 ∧ Real.pi / 12 < Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hg_star : g₀ ∈ starCenterSet U₀ ∩ interior U₀ := by
    refine ⟨mem_starCenterSet.2 ⟨Or.inl (self_mem_conicObstacle g₀ hξ), ?_, ?_⟩,
      interior_mono Set.subset_union_left (self_mem_interior_conicObstacle g₀ hξ)⟩
    · rintro (hcon | hgeo)
      · exact neg_notMem_conicObstacle g₀ hξ hcon
      · obtain ⟨c₁, c₂, hc₁, hc₂, hcomb⟩ :=
          (mem_geodesicSet_iff_mem_convexCone hgb_ne_neg).1 hgeo
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪e₀, v⟫) hcomb
        simp only [coe_neg_sphere, g₀, b₀, bVec, inner_neg_right, inner_add_right,
          real_inner_smul_right, he₀₁, he₀_inner] at h0
        have hc₂0 : c₂ = 0 := by linarith
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪e₁, v⟫) hcomb
        simp only [coe_neg_sphere, g₀, b₀, bVec, hc₂0, zero_smul, add_zero, inner_neg_right,
          real_inner_smul_right, he₁_inner] at h1
        linarith
    · intro x hx
      rcases hx with hcon | hgeo
      · exact ((mem_starCenterSet.1 (self_mem_starCenterSet_conicObstacle g₀ hξ)).2.2 x hcon).trans
          Set.subset_union_left
      · exact (geodesicSet_sub_of_mem hgeo).trans Set.subset_union_right
  have hg_ne_nxd : g₀ ≠ -xd₀ := fun h ↦ by
    have h0 := congrArg (fun w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ⟪e₀, (w : EuclideanSpace ℝ (Fin 3))⟫) h
    simp only [g₀, xd₀, coe_neg_sphere, inner_neg_right, he₀₁, he₀_inner] at h0
    norm_num at h0
  have hε_eq : 1 - Real.cos (Real.pi / 4) = 1 - Real.sqrt 2 / 2 := by
    rw [Real.cos_pi_div_four]
  have h1_lt_sqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hε_pos : 0 < 1 - Real.cos (Real.pi / 4) := by
    rw [hε_eq]
    have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  have hε_delta : 1 - Real.cos (Real.pi / 4) < 1 - Real.cos (Real.pi / 3) := by
    rw [hε_eq, Real.cos_pi_div_three]
    linarith
  have hxd_safe :
      xd₀ ∉ dilation (1 - Real.cos (Real.pi / 4)) (combinedUnsafeSet (fun _ : Unit ↦ U₀)) := by
    rintro ⟨_, hsep_le⟩
    have hlt : sphericalSetSep xd₀ (combinedUnsafeSet (fun _ : Unit ↦ U₀)) < 1 / 2 := by
      refine lt_of_le_of_lt hsep_le ?_
      rw [hε_eq]
      linarith
    have hU_ne : (combinedUnsafeSet (fun _ : Unit ↦ U₀)).Nonempty :=
      ⟨g₀, mem_combinedUnsafeSet.2 ⟨(), Or.inl (self_mem_conicObstacle g₀ hξ)⟩⟩
    have hbdd : BddBelow ((fun a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        sphericalSep (xd₀ : EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℝ (Fin 3))) ''
          combinedUnsafeSet (fun _ : Unit ↦ U₀)) :=
      ⟨0, by rintro _ ⟨a, _, rfl⟩; exact sphericalSep_nonneg xd₀.2 a.2⟩
    obtain ⟨_, ⟨a, haU, rfl⟩, hxa⟩ := (csInf_lt_iff hbdd (hU_ne.image _)).1 hlt
    obtain ⟨_, ha⟩ := mem_combinedUnsafeSet.1 haU
    dsimp only at hxa
    rw [sphericalSep_apply] at hxa
    rcases ha with hcon | hgeo
    · have hle_cos : Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi / 12) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])
      have hag : Real.sqrt 3 / 2 ≤ ⟪(a : EuclideanSpace ℝ (Fin 3)), e₁⟫ := by
        have h12 := mem_conicObstacle.1 hcon
        rw [Real.cos_pi_div_six] at hle_cos
        exact hle_cos.trans h12
      have haxd : 1 / 2 < ⟪(a : EuclideanSpace ℝ (Fin 3)), e₀⟫ := by
        change 1 - ⟪e₀, (a : EuclideanSpace ℝ (Fin 3))⟫ < 1 / 2 at hxa
        rw [real_inner_comm]
        linarith
      have horth : ⟪(a : EuclideanSpace ℝ (Fin 3)), e₀⟫ ^ 2 +
          ⟪(a : EuclideanSpace ℝ (Fin 3)), e₁⟫ ^ 2 ≤ 1 := by
        have hproj := norm_sphereProj_sq (E := EuclideanSpace ℝ (Fin 3)) (x := e₀)
          (mem_sphere_zero_iff_norm.2 he₀_norm) (a : EuclideanSpace ℝ (Fin 3))
        have hproj1 := norm_sphereProj_sq (E := EuclideanSpace ℝ (Fin 3)) (x := e₁)
          (mem_sphere_zero_iff_norm.2 he₁_norm)
          (sphereProj e₀ (a : EuclideanSpace ℝ (Fin 3)))
        have ha_norm : ‖(a : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
          rw [norm_eq_of_mem_sphere a, one_pow]
        have hp_inner : ⟪e₁, sphereProj e₀ (a : EuclideanSpace ℝ (Fin 3))⟫ =
            ⟪e₁, (a : EuclideanSpace ℝ (Fin 3))⟫ := by
          rw [sphereProj_apply, inner_sub_right, real_inner_smul_right, he₁₀, mul_zero, sub_zero]
        have hnonneg : 0 ≤ ‖sphereProj e₁ (sphereProj e₀ (a : EuclideanSpace ℝ (Fin 3)))‖ ^ 2 :=
          sq_nonneg _
        rw [real_inner_comm (a : EuclideanSpace ℝ (Fin 3)) e₀] at hproj
        rw [hp_inner, real_inner_comm (a : EuclideanSpace ℝ (Fin 3)) e₁] at hproj1
        linarith
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [sq_nonneg (⟪(a : EuclideanSpace ℝ (Fin 3)), e₀⟫ - 1 / 2),
        sq_nonneg (⟪(a : EuclideanSpace ℝ (Fin 3)), e₁⟫ - Real.sqrt 3 / 2),
        hsq3, Real.sqrt_nonneg 3]
    · obtain ⟨c₁, c₂, hc₁, hc₂, hac⟩ :=
        (mem_geodesicSet_iff_mem_convexCone hgb_ne_neg).1 hgeo
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪e₀, v⟫) hac
      simp only [g₀, b₀, bVec, inner_add_right, real_inner_smul_right, he₀₁, he₀_inner] at h0
      change 1 - ⟪e₀, (a : EuclideanSpace ℝ (Fin 3))⟫ < 1 / 2 at hxa
      linarith
  let P : StarControlParams (EuclideanSpace ℝ (Fin 3)) Unit :=
    { xd := xd₀
      U := fun _ ↦ U₀
      hU_closed := fun _ ↦ (isClosed_conicObstacle g₀ (Real.pi / 12)).union hgeo_closed
      g := fun _ ↦ g₀
      hg_star := fun _ ↦ hg_star
      hg_ne_neg_xd := fun _ ↦ hg_ne_nxd
      δ := Real.pi / 3
      hnonOverlap := ⟨by positivity, by linarith [Real.pi_pos],
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
      ε := 1 - Real.cos (Real.pi / 4)
      hε_pos := hε_pos
      hε_delta := hε_delta
      hxd_safe := hxd_safe
      k₁ := 1
      hk₁ := zero_lt_one
      κ := 1
      hκ := zero_lt_one }
  have hnxd_in_geo : -xd₀ ∈ geodesicSet g₀ b₀ := by
    refine (mem_geodesicSet_iff_mem_convexCone hgb_ne_neg).2
      ⟨Real.sqrt 3, 2, Real.sqrt_nonneg 3, zero_le_two, ?_⟩
    simp only [coe_neg_sphere, xd₀, g₀, b₀, bVec, smul_add, smul_smul]
    module
  have hnot_act : () ∉ starActiveIndexSet P := by
    rw [mem_starActiveIndexSet, not_not]
    refine ⟨P.unsafe_nonempty (), ?_⟩
    exact (sphericalSetSep_le_of_mem (Or.inr hnxd_in_geo)).trans
      (by rw [sphericalSep_self (-P.xd).2]; exact P.hε_pos.le)
  have hdisj : Disjoint (starZSet P ()) (erodedFreeSpace P.ε (combinedUnsafeSet P.U)) := by
    rw [Set.disjoint_left]
    intro z hzZ hzM
    have hz_all : ∀ a ∈ combinedUnsafeSet P.U,
        P.ε ≤ sphericalSep (z : EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℝ (Fin 3)) := hzM.2
    have hmem_self_false : z ∉ P.U () := fun hzU ↦ by
      have hle := hz_all z (mem_combinedUnsafeSet.2 ⟨(), hzU⟩)
      rw [sphericalSep_self z.2] at hle
      linarith [P.hε_pos]
    rcases hzZ with hz1 | hz2
    · exact hmem_self_false (Or.inr (geodesicSet_sub_of_mem hnxd_in_geo hz1))
    · have hng_nxd : -g₀ ≠ -(-xd₀) := by
        rw [neg_neg]
        intro h
        have h0 := congrArg (fun w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ⟪e₀, (w : EuclideanSpace ℝ (Fin 3))⟫) h
        simp only [g₀, xd₀, coe_neg_sphere, inner_neg_right, he₀₁, he₀_inner] at h0
        norm_num at h0
      obtain ⟨c₁, c₂, hc₁, hc₂, hzc⟩ :=
        (mem_geodesicSet_iff_mem_convexCone hng_nxd).1 hz2
      have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
      have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rcases le_or_gt c₁ (Real.sqrt 3 * c₂) with hle_c | hgt_c
      · apply hmem_self_false
        refine Or.inr (geodesicSet_subset_of_mem_of_mem (right_mem_geodesicSet g₀ b₀)
          hnxd_in_geo ((mem_geodesicSet_iff_mem_convexCone ?_).2
            ⟨2 * c₁ / Real.sqrt 3, c₂ - c₁ / Real.sqrt 3, by positivity, ?_, ?_⟩))
        · intro h
          have h0 := congrArg (fun w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            ⟪e₀, (w : EuclideanSpace ℝ (Fin 3))⟫) h
          simp only [b₀, bVec, xd₀, neg_neg, inner_add_right,
            real_inner_smul_right, he₀_inner, he₀₁] at h0
          norm_num at h0
        · rw [sub_nonneg, div_le_iff₀ hsq3_pos]
          linarith
        · simp only [coe_neg_sphere, g₀, xd₀, b₀, bVec] at hzc ⊢
          rw [hzc]
          have h_e₀ : (-c₂) = (2 * c₁ / Real.sqrt 3) * -(1 / 2 : ℝ) +
              (c₂ - c₁ / Real.sqrt 3) * (-1 : ℝ) := by
            field_simp [hsq3_pos.ne']
            ring
          have h_e₁ : (-c₁) = (2 * c₁ / Real.sqrt 3) * -(Real.sqrt 3 / 2) := by
            field_simp [hsq3_pos.ne']
          calc c₁ • (-e₁) + c₂ • (-e₀)
              = (-c₂) • e₀ + (-c₁) • e₁ := by module
            _ = ((2 * c₁ / Real.sqrt 3) * -(1 / 2 : ℝ) +
                  (c₂ - c₁ / Real.sqrt 3) * (-1 : ℝ)) • e₀ +
                ((2 * c₁ / Real.sqrt 3) * -(Real.sqrt 3 / 2)) • e₁ := by rw [h_e₀, h_e₁]
            _ = (2 * c₁ / Real.sqrt 3) • ((-(1 / 2 : ℝ)) • e₀ + (-(Real.sqrt 3 / 2)) • e₁) +
                (c₂ - c₁ / Real.sqrt 3) • (-e₀) := by module
      · have hnorm_z : c₁ ^ 2 + c₂ ^ 2 = 1 := by
          have h1 : ‖(z : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
            rw [norm_eq_of_mem_sphere z, one_pow]
          rw [← real_inner_self_eq_norm_sq, hzc] at h1
          simp only [coe_neg_sphere, g₀, xd₀, inner_add_left, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, inner_neg_left, inner_neg_right,
            he₁_inner, he₀_inner, he₀₁, he₁₀] at h1
          linarith
        have hzb : ⟪(z : EuclideanSpace ℝ (Fin 3)), (b₀ : EuclideanSpace ℝ (Fin 3))⟫ =
            c₁ * (Real.sqrt 3 / 2) + c₂ * (1 / 2) := by
          rw [hzc]
          simp only [coe_neg_sphere, g₀, xd₀, b₀, bVec, inner_add_left, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, inner_neg_left,
            he₁_inner, he₀_inner, he₀₁, he₁₀]
          ring
        have h34_le : 3 / 4 ≤ c₁ ^ 2 := by
          have hdiff : 0 ≤ (c₁ - Real.sqrt 3 * c₂) * (c₁ + Real.sqrt 3 * c₂) :=
            mul_nonneg (by linarith) (by positivity)
          nlinarith [hsq3_sq]
        have hc₁_ge : Real.sqrt 3 / 2 ≤ c₁ := by
          have hsq_le : (Real.sqrt 3 / 2) ^ 2 ≤ c₁ ^ 2 := by linarith [hsq3_sq]
          nlinarith [Real.sqrt_nonneg 3]
        have hzb_ge :
            3 / 4 ≤ ⟪(z : EuclideanSpace ℝ (Fin 3)), (b₀ : EuclideanSpace ℝ (Fin 3))⟫ := by
          nlinarith [hsq3_sq]
        have hsep_b := hz_all b₀
          (mem_combinedUnsafeSet.2 ⟨(), Or.inr (right_mem_geodesicSet g₀ b₀)⟩)
        rw [sphericalSep_apply] at hsep_b
        have hε_gt : (1 / 4 : ℝ) < P.ε := by
          change (1 / 4 : ℝ) < 1 - Real.cos (Real.pi / 4)
          rw [hε_eq]
          have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          nlinarith [Real.sqrt_nonneg 2]
        linarith
  refine ⟨P, hnot_act, ?_⟩
  ext z
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun ⟨_, hzZ⟩ hzM ↦ Set.disjoint_left.1 hdisj hzZ hzM

end SingularReachability

end Papers.arxiv_2509_02487
