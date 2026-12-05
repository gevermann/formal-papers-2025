module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Papers.arxiv_2509_21604.LocalAsymptotics

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Chart Domain Decomposition and Local Asymptotics (`Section 3.1`–`3.4`)

Section 3 (`\label{delta_def}`–`\label{I_a_final}`) of Alexey Elokhin, *Asymptotics for a class of
singular integrals of quotients with highly degenerate denominators* (`arXiv:2509.21604v1`),
`integrals_en_7_.tex` lines 383–500:

* `Papers.arxiv_2509_21604.localChartSingularIntegral`: the local coordinate oscillatory
  integral `I_\nu^{\mathrm{loc}}`.
* `Papers.arxiv_2509_21604.localChartAsymptoticIntegral`: the local coordinate hypersurface
  integral `I_0^{\mathrm{loc}}`.
* `Papers.arxiv_2509_21604.tubular_setIntegral_eq`: Bochner Fubini disintegration over compact
  slices of the tubular neighborhood `U_\Theta(\Sigma_0)`.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2509_21604

section ChartIntegrals

variable {d : ℕ}

/-- Local coordinate oscillatory integral `I_\nu^{\mathrm{loc}}`. -/
def localChartSingularIntegral (D : Set (EuclideanSpace ℝ (Fin d)))
    (Ω F_g : EuclideanSpace ℝ (Fin d) → ℝ) (ρ ν : ℝ) : ℝ :=
  ∫ x in D, (F_g x * Real.cos (ρ * ν⁻¹ * Ω x)) / (Ω x ^ 2 + ν ^ 2)

/-- Unfolding lemma for `localChartSingularIntegral`. -/
theorem localChartSingularIntegral_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (Ω F_g : EuclideanSpace ℝ (Fin d) → ℝ) (ρ ν : ℝ) :
    localChartSingularIntegral D Ω F_g ρ ν =
      ∫ x in D, (F_g x * Real.cos (ρ * ν⁻¹ * Ω x)) / (Ω x ^ 2 + ν ^ 2) :=
  rfl

/-- Local coordinate asymptotic hypersurface integral `I_0^{\mathrm{loc}}`. -/
def localChartAsymptoticIntegral {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    (F_g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  let _ := euclideanHypersurfaceChartedSpace hD hΩ
  let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel (regularZeroEuclidean D Ω)
  Real.pi * ∫ y : regularZeroEuclidean D Ω,
    F_g y.1 / ‖normalVec Ω y.1‖ ∂euclideanHypersurfaceMeasure hD hΩ

/-- Unfolding lemma for `localChartAsymptoticIntegral`. -/
theorem localChartAsymptoticIntegral_def {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    (F_g : EuclideanSpace ℝ (Fin d) → ℝ) :
    localChartAsymptoticIntegral hD hΩ F_g =
      let _ := euclideanHypersurfaceChartedSpace hD hΩ
      let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel (regularZeroEuclidean D Ω)
      Real.pi * ∫ y : regularZeroEuclidean D Ω,
        F_g y.1 / ‖normalVec Ω y.1‖ ∂euclideanHypersurfaceMeasure hD hΩ :=
  rfl

/-- Trivial ball estimate (`\eqref{int_estimate_1}` and `\eqref{int_estimate_3}`): on any
subset `S \subseteq D`, the oscillatory integral over `S \cap B_r` is bounded by
`M_F \mathrm{vol}(B_1) r^d \nu^{-2}`. -/
lemma abs_setIntegral_oscillatory_inter_ball_le
    {D S : Set (EuclideanSpace ℝ (Fin d))} (hSD : S ⊆ D)
    (Ω F_g : EuclideanSpace ℝ (Fin d) → ℝ)
    {M_F : ℝ} (hM_F : 0 ≤ M_F) (hF_bound : ∀ x ∈ D, |F_g x| ≤ M_F)
    {r ν ρ : ℝ} (hr : 0 < r) (hν : 0 < ν) :
    |∫ x in S ∩ Metric.ball 0 r, (F_g x * Real.cos (ρ * ν⁻¹ * Ω x)) / (Ω x ^ 2 + ν ^ 2)| ≤
      M_F * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
        r ^ d * ν ^ (-2 : ℝ) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (F_g x * Real.cos (ρ * ν⁻¹ * Ω x)) / (Ω x ^ 2 + ν ^ 2)
  have hfin : volume (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top
  have hpt : ∀ x ∈ S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ‖g x‖ ≤ M_F * ν ^ (-2 : ℝ) := by
    intro x hx
    have hden_pos : 0 < Ω x ^ 2 + ν ^ 2 := by positivity
    rw [Real.norm_eq_abs]
    dsimp only [g]
    rw [abs_div, abs_mul, abs_of_pos hden_pos]
    calc |F_g x| * |Real.cos (ρ * ν⁻¹ * Ω x)| / (Ω x ^ 2 + ν ^ 2)
        ≤ M_F * 1 / ν ^ 2 :=
          div_le_div₀ (by positivity)
            (mul_le_mul (hF_bound x (hSD hx.1)) (Real.abs_cos_le_one _) (abs_nonneg _) hM_F)
            (sq_pos_of_pos hν) (by linarith [sq_nonneg (Ω x)])
      _ = M_F * ν ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hν.le]
          norm_cast
          ring
  have hnorm_le := norm_setIntegral_le_of_norm_le_const hfin hpt
  rw [Real.norm_eq_abs] at hnorm_le
  have hvol_le : (volume (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * r ^ d := by
    have h1 : volume (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := measure_mono inter_subset_right
    have h2 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
        ENNReal.ofReal (r ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d)) hr,
        finrank_euclideanSpace_fin]
    have h3 : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal =
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * r ^ d := by
      rw [h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]
    rw [← h3]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne h1
  calc |∫ x in S ∩ Metric.ball 0 r, g x|
      ≤ (M_F * ν ^ (-2 : ℝ)) *
          (volume (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal := hnorm_le
    _ ≤ (M_F * ν ^ (-2 : ℝ)) *
          ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * r ^ d) :=
        mul_le_mul_of_nonneg_left hvol_le (by positivity)
    _ = M_F * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
          r ^ d * ν ^ (-2 : ℝ) := by ring

/-- Continuity of the ambient gradient normal field `N_x = \nabla \Omega(x)` for `C^5` `\Omega`. -/
lemma continuous_normalVec {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    Continuous (normalVec Ω) := by
  have hN_eq : normalVec Ω = gradient Ω := funext fun z ↦ normalVec_def Ω z
  rw [hN_eq]
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    (hΩ.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 5)).continuous

/-- Joint continuity of `normalJacobianFactor Ω x₀ θ` on `{x₀ | gradient Ω x₀ ≠ 0} × ℝ`,
proved by extending `Q(x₀, θ)` by the identity on the normal line `ℝ N_{x₀}`. -/
lemma continuousOn_normalJacobianFactor
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ normalJacobianFactor Ω p.1 p.2)
      ({x₀ : EuclideanSpace ℝ (Fin d) | gradient Ω x₀ ≠ 0} ×ˢ univ) := by
  let projOf : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := fun u ↦
    LinearMap.id -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u).toLinearMap.smulRight u
  have projOf_apply : ∀ u v : EuclideanSpace ℝ (Fin d),
      projOf u v = v - inner ℝ u v • u := fun u v ↦ by
    simp [projOf]
  let ambOp : EuclideanSpace ℝ (Fin d) × ℝ →
      (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := fun p ↦
    LinearMap.id + p.2 • ((projOf (unitNormalVec Ω p.1)).comp
      ((hessianOp Ω p.1).comp (projOf (unitNormalVec Ω p.1))))
  have hdet_eq : ∀ p ∈ ({x₀ : EuclideanSpace ℝ (Fin d) | gradient Ω x₀ ≠ 0} ×ˢ univ),
      normalJacobianFactor Ω p.1 p.2 = LinearMap.det (ambOp p) := by
    rintro ⟨x₀, θ⟩ ⟨hx₀, _⟩
    have hN_ne : normalVec Ω x₀ ≠ 0 := by rwa [normalVec_def]
    let u := unitNormalVec Ω x₀
    have hu_norm : ‖u‖ = 1 := by
      change ‖‖normalVec Ω x₀‖⁻¹ • normalVec Ω x₀‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hN_ne)]
    have hu_inner_self : inner ℝ u u = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hproj_u : projOf u u = 0 := by
      rw [projOf_apply, hu_inner_self, one_smul, sub_self]
    have hproj_orth_u : ∀ z : EuclideanSpace ℝ (Fin d), inner ℝ u (projOf u z) = 0 := by
      intro z
      rw [projOf_apply, inner_sub_right, inner_smul_right, hu_inner_self, mul_one, sub_self]
    let K := tangentHyperplane Ω x₀
    have hK_inner_u : ∀ v : K, inner ℝ u v.1 = 0 := by
      intro v
      have hv : inner ℝ (normalVec Ω x₀) v.1 = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
      change inner ℝ (‖normalVec Ω x₀‖⁻¹ • normalVec Ω x₀) v.1 = 0
      rw [inner_smul_left, RCLike.conj_to_real, hv, mul_zero]
    have hproj_K : ∀ v : K, projOf u v.1 = v.1 := by
      intro v
      rw [projOf_apply, hK_inner_u v, zero_smul, sub_zero]
    have hinner_proj_K : ∀ (v : K) (z : EuclideanSpace ℝ (Fin d)),
        inner ℝ v.1 (projOf u z) = inner ℝ v.1 z := by
      intro v z
      rw [projOf_apply, inner_sub_right, inner_smul_right]
      have hv_u : inner ℝ v.1 u = 0 := by
        rw [real_inner_comm]
        exact hK_inner_u v
      rw [hv_u, mul_zero, sub_zero]
    let u_K : OrthonormalBasis (Fin (finrank ℝ K)) ℝ K := stdOrthonormalBasis ℝ K
    let orth_vecs : Unit ⊕ Fin (finrank ℝ K) → EuclideanSpace ℝ (Fin d) :=
      Sum.elim (fun _ ↦ u) (fun i ↦ (u_K i).1)
    have horthonorm : Orthonormal ℝ orth_vecs := by
      rw [orthonormal_iff_ite]
      rintro (⟨⟩ | i) (⟨⟩ | j)
      · dsimp only [orth_vecs]
        rw [Sum.elim_inl, hu_inner_self]
        rfl
      · simp only [orth_vecs, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
        exact hK_inner_u (u_K j)
      · simp only [orth_vecs, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
        rw [real_inner_comm]
        exact hK_inner_u (u_K i)
      · simp only [orth_vecs, Sum.elim_inr, Sum.inr.injEq]
        exact orthonormal_iff_ite.mp u_K.orthonormal i j
    have hcard : Fintype.card (Unit ⊕ Fin (finrank ℝ K)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      have hdim := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {normalVec Ω x₀})
      rw [finrank_span_singleton hN_ne] at hdim
      simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
      exact hdim
    let b_orth : OrthonormalBasis (Unit ⊕ Fin (finrank ℝ K)) ℝ (EuclideanSpace ℝ (Fin d)) :=
      OrthonormalBasis.mk horthonorm
        (horthonorm.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
    have hb_orth_apply : ∀ p, b_orth p = orth_vecs p := fun p ↦
      congrFun (OrthonormalBasis.coe_mk horthonorm _) p
    have hmat_blk : LinearMap.toMatrix b_orth.toBasis b_orth.toBasis (ambOp (x₀, θ)) =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0
          (LinearMap.toMatrix u_K.toBasis u_K.toBasis (normalJacobianOp Ω x₀ θ)) := by
      ext (⟨⟩ | i) (⟨⟩ | j)
      · rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.coe_toBasis, b_orth.repr_apply_apply, hb_orth_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq]
        change inner ℝ u (ambOp (x₀, θ) u) = 1
        dsimp only [ambOp]
        rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, LinearMap.comp_apply]
        change inner ℝ u (u + θ • projOf u (hessianOp Ω x₀ (projOf u u))) = 1
        rw [hproj_u, map_zero, map_zero, smul_zero, add_zero, hu_inner_self]
      · rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.coe_toBasis, b_orth.repr_apply_apply, hb_orth_apply, hb_orth_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        change inner ℝ u (ambOp (x₀, θ) (u_K j).1) = 0
        dsimp only [ambOp]
        rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, LinearMap.comp_apply, inner_add_right, inner_smul_right]
        change inner ℝ u (u_K j).1 +
          θ * inner ℝ u (projOf u (hessianOp Ω x₀ (projOf u (u_K j).1))) = 0
        rw [hK_inner_u (u_K j), hproj_orth_u, mul_zero, add_zero]
      · rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.coe_toBasis, b_orth.repr_apply_apply, hb_orth_apply, hb_orth_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        change inner ℝ (u_K i).1 (ambOp (x₀, θ) u) = 0
        dsimp only [ambOp]
        rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, LinearMap.comp_apply]
        change inner ℝ (u_K i).1 (u + θ • projOf u (hessianOp Ω x₀ (projOf u u))) = 0
        rw [hproj_u, map_zero, map_zero, smul_zero, add_zero, real_inner_comm, hK_inner_u (u_K i)]
      · rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.coe_toBasis, b_orth.repr_apply_apply, hb_orth_apply, hb_orth_apply,
          Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
          u_K.repr_apply_apply]
        change inner ℝ (u_K i).1 (ambOp (x₀, θ) (u_K j).1) =
          inner ℝ (u_K i) (normalJacobianOp Ω x₀ θ (u_K j))
        dsimp only [ambOp]
        change inner ℝ (u_K i).1
            ((u_K j).1 + θ • projOf u (hessianOp Ω x₀ (projOf u (u_K j).1))) =
          inner ℝ (u_K i).1
            ((u_K j).1 + θ • ((tangentHyperplane Ω x₀).orthogonalProjectionOnto
              (hessianOp Ω x₀ (u_K j).1)).1)
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          hproj_K (u_K j), hinner_proj_K (u_K i)]
        congr 2
        have hsub_orth := (tangentHyperplane Ω x₀).sub_starProjection_mem_orthogonal
          (hessianOp Ω x₀ (u_K j).1)
        have h0 := Submodule.inner_right_of_mem_orthogonal (u_K i).2 hsub_orth
        rw [inner_sub_right, sub_eq_zero] at h0
        exact h0
    rw [← LinearMap.det_toMatrix b_orth.toBasis, hmat_blk, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul, LinearMap.det_toMatrix]
    rfl
  refine ContinuousOn.congr ?_ hdet_eq
  have hN_cont : Continuous (normalVec Ω) := continuous_normalVec hΩ
  have hu_cont : ContinuousOn (unitNormalVec Ω) {x₀ | gradient Ω x₀ ≠ 0} := by
    refine ContinuousOn.smul (ContinuousOn.inv₀ (continuous_norm.comp hN_cont).continuousOn ?_)
      hN_cont.continuousOn
    intro x₀ hx₀
    exact norm_ne_zero_iff.mpr hx₀
  have h2 : Continuous (fderiv ℝ (fderiv ℝ Ω)) :=
    ((hΩ.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 5)).fderiv_right
      (by norm_cast : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  let b_std := EuclideanSpace.basisFun (Fin d) ℝ
  have hhess_entry : ∀ i j : Fin d,
      Continuous (fun x₀ : EuclideanSpace ℝ (Fin d) ↦
        inner ℝ (b_std i) (hessianOp Ω x₀ (b_std j))) := by
    intro i j
    have heq : (fun x₀ : EuclideanSpace ℝ (Fin d) ↦
          inner ℝ (b_std i) (hessianOp Ω x₀ (b_std j))) =
        fun x₀ ↦ fderiv ℝ (fderiv ℝ Ω) x₀ (b_std j) (b_std i) := by
      ext x₀
      change inner ℝ (b_std i) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (fderiv ℝ Ω) x₀ (b_std j))) = fderiv ℝ (fderiv ℝ Ω) x₀ (b_std j) (b_std i)
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (b_std i)).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (b_std j))).continuous.comp h2
  have hproj_coeff : ∀ (l : Fin d) (v : EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun x₀ ↦ inner ℝ (b_std l) (projOf (unitNormalVec Ω x₀) v))
        {x₀ | gradient Ω x₀ ≠ 0} := by
    intro l v
    have heq : (fun x₀ ↦ inner ℝ (b_std l) (projOf (unitNormalVec Ω x₀) v)) =
        fun x₀ ↦ inner ℝ (b_std l) v -
          inner ℝ (unitNormalVec Ω x₀) v * inner ℝ (b_std l) (unitNormalVec Ω x₀) := by
      ext x₀
      rw [projOf_apply, inner_sub_right, inner_smul_right]
    rw [heq]
    exact continuousOn_const.sub
      ((hu_cont.inner continuousOn_const).mul (continuousOn_const.inner hu_cont))
  have hmat_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      LinearMap.toMatrix b_std.toBasis b_std.toBasis (ambOp p))
      ({x₀ : EuclideanSpace ℝ (Fin d) | gradient Ω x₀ ≠ 0} ×ˢ univ) := by
    change ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fun i j : Fin d ↦
      LinearMap.toMatrix b_std.toBasis b_std.toBasis (ambOp p) i j) _
    rw [continuousOn_pi]
    intro i
    rw [continuousOn_pi]
    intro j
    have hentry : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
        LinearMap.toMatrix b_std.toBasis b_std.toBasis (ambOp p) i j =
          (if i = j then (1 : ℝ) else 0) +
          p.2 * ∑ l : Fin d,
            inner ℝ (b_std l) (projOf (unitNormalVec Ω p.1) (b_std j)) *
              (inner ℝ (b_std i) (hessianOp Ω p.1 (b_std l)) -
                inner ℝ (unitNormalVec Ω p.1) (hessianOp Ω p.1 (b_std l)) *
                  inner ℝ (b_std i) (unitNormalVec Ω p.1)) := by
      intro p
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis, b_std.repr_apply_apply]
      change inner ℝ (b_std i) (ambOp p (b_std j)) = _
      dsimp only [ambOp]
      rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.comp_apply, inner_add_right, inner_smul_right,
        orthonormal_iff_ite.mp b_std.orthonormal i j]
      congr 2
      have hdecomp : projOf (unitNormalVec Ω p.1) (b_std j) =
          ∑ l : Fin d, inner ℝ (b_std l) (projOf (unitNormalVec Ω p.1) (b_std j)) • b_std l := by
        conv_lhs => rw [← b_std.sum_repr (projOf (unitNormalVec Ω p.1) (b_std j))]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [b_std.repr_apply_apply]
      conv_lhs => rw [hdecomp, map_sum]
      rw [projOf_apply, inner_sub_right, inner_smul_right,
        inner_sum, inner_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, inner_smul_right, inner_smul_right]
      ring
    simp_rw [hentry]
    have hfst_maps : MapsTo (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))
        ({x₀ : EuclideanSpace ℝ (Fin d) | gradient Ω x₀ ≠ 0} ×ˢ (univ : Set ℝ))
        {x₀ : EuclideanSpace ℝ (Fin d) | gradient Ω x₀ ≠ 0} := fun _ h ↦ h.1
    have hterm_cont : ∀ l : Fin d,
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          inner ℝ (b_std l) (projOf (unitNormalVec Ω p.1) (b_std j)) *
            (inner ℝ (b_std i) (hessianOp Ω p.1 (b_std l)) -
              inner ℝ (unitNormalVec Ω p.1) (hessianOp Ω p.1 (b_std l)) *
                inner ℝ (b_std i) (unitNormalVec Ω p.1)))
          ({x₀ : EuclideanSpace ℝ (Fin d) | gradient Ω x₀ ≠ 0} ×ˢ univ) := by
      intro l
      refine ((hproj_coeff l (b_std j)).comp continuousOn_fst hfst_maps).mul ?_
      have h1 := (hhess_entry i l).continuousOn.comp continuousOn_fst hfst_maps
      have hu_fst := hu_cont.comp continuousOn_fst hfst_maps
      have hhess_vec : Continuous (fun x₀ ↦ hessianOp Ω x₀ (b_std l)) := by
        have heq : (fun x₀ ↦ hessianOp Ω x₀ (b_std l)) =
            fun x₀ ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
              (fderiv ℝ (fderiv ℝ Ω) x₀ (b_std l)) := rfl
        rw [heq]
        exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
            (b_std l)).continuous.comp h2)
      have h2' := hu_fst.inner (𝕜 := ℝ) (hhess_vec.continuousOn.comp continuousOn_fst hfst_maps)
      have h3' := (continuousOn_const (c := b_std i)).inner (𝕜 := ℝ) hu_fst
      exact h1.sub (h2'.mul h3')
    have hsum_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ∑ l : Fin d,
          inner ℝ (b_std l) (projOf (unitNormalVec Ω p.1) (b_std j)) *
            (inner ℝ (b_std i) (hessianOp Ω p.1 (b_std l)) -
              inner ℝ (unitNormalVec Ω p.1) (hessianOp Ω p.1 (b_std l)) *
                inner ℝ (b_std i) (unitNormalVec Ω p.1)))
        ({x₀ : EuclideanSpace ℝ (Fin d) | gradient Ω x₀ ≠ 0} ×ˢ univ) := by
      refine Finset.induction_on (Finset.univ : Finset (Fin d)) ?_ ?_
      · simpa using continuousOn_const
      · intro a s ha ih
        simp_rw [Finset.sum_insert ha]
        exact (hterm_cont a).add ih
    exact continuousOn_const.add (continuousOn_snd.mul hsum_cont)
  have hdet_mat : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      LinearMap.det (ambOp p) =
        (LinearMap.toMatrix b_std.toBasis b_std.toBasis (ambOp p)).det := fun p ↦
    (LinearMap.det_toMatrix b_std.toBasis (ambOp p)).symm
  simp_rw [hdet_mat]
  exact continuous_id.matrix_det.comp_continuousOn hmat_cont

/-- Compactness criterion for subsets of `regularZeroEuclidean D Ω` carved out by a compact
subset of `D` disjoint from critical zeros. -/
lemma isCompact_regularZeroEuclidean_of_compact
    {D K₀ : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ D)
    (hK₀_reg : ∀ x ∈ K₀, Ω x = 0 → gradient Ω x ≠ 0) :
    IsCompact {y : regularZeroEuclidean D Ω | y.1 ∈ K₀} := by
  let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
  have hemb := (isSmoothEmbedding_coe_regularZeroEuclidean hD_open hΩ).isEmbedding
  rw [hemb.isInducing.isCompact_iff]
  have him : (Subtype.val : regularZeroEuclidean D Ω → EuclideanSpace ℝ (Fin d)) ''
      {y : regularZeroEuclidean D Ω | y.1 ∈ K₀} = zeroLevelSet Ω ∩ K₀ := by
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_inter_iff, mem_zeroLevelSet, Subtype.exists]
    constructor
    · rintro ⟨w, hw_reg, hwK, rfl⟩; exact ⟨(mem_regularZeroEuclidean.mp hw_reg).2.1, hwK⟩
    · rintro ⟨hΩx, hxK⟩
      exact ⟨x, mem_regularZeroEuclidean.mpr ⟨hK₀_sub hxK, hΩx, hK₀_reg x hxK hΩx⟩, hxK, rfl⟩
  rw [him]
  exact hK₀_comp.inter_left (isClosed_eq hΩ.continuous continuous_const)

/-- Measurability of a compact slice `W` of `U_\Theta(\Sigma_0)`. -/
lemma measurableSet_tubularSlice
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    {Θ : ℝ} (hΘ_pos : 0 < Θ)
    {S_sub : Set (regularZeroEuclidean D Ω)}
    (hS_comp : IsCompact S_sub)
    (hmapD : ∀ y ∈ S_sub, ∀ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) ∈ D) :
    MeasurableSet {x ∈ tubularNeighborhood D Ω Θ |
      ∃ y ∈ S_sub, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x} := by
  let W : Set (EuclideanSpace ℝ (Fin d)) :=
    {x ∈ tubularNeighborhood D Ω Θ |
      ∃ y ∈ S_sub, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x}
  have hsub_prod : Continuous (fun p : regularZeroEuclidean D Ω × ℝ ↦ (p.1.1, p.2)) :=
    continuous_subtype_val.prodMap continuous_id
  have hcont_map :
      Continuous (fun p : regularZeroEuclidean D Ω × ℝ ↦ normalParamMap Ω (p.1.1, p.2)) := by
    have hN_cont : Continuous (normalVec Ω) := continuous_normalVec hΩ
    have heq_map : (fun p : regularZeroEuclidean D Ω × ℝ ↦ normalParamMap Ω (p.1.1, p.2)) =
        fun p ↦ p.1.1 + p.2 • normalVec Ω p.1.1 :=
      funext fun p ↦ normalParamMap_def Ω (p.1.1, p.2)
    rw [heq_map]
    exact hsub_prod.fst.add (hsub_prod.snd.smul (hN_cont.comp hsub_prod.fst))
  let I_n : ℕ → Set ℝ := fun n ↦ Icc (-Θ + Θ / ((n : ℝ) + 2)) (Θ - Θ / ((n : ℝ) + 2))
  have hI_union : (⋃ n : ℕ, I_n n) = Ioo (-Θ) Θ := by
    ext θ
    simp only [I_n, mem_iUnion, mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨n, h1, h2⟩
      have hpos : 0 < Θ / ((n : ℝ) + 2) := by positivity
      exact ⟨by linarith only [h1, hpos], by linarith only [h2, hpos]⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (Θ / min (θ + Θ) (Θ - θ))
      have hm_pos : 0 < min (θ + Θ) (Θ - θ) :=
        lt_min (by linarith only [h1]) (by linarith only [h2])
      have hdiv : Θ / ((n : ℝ) + 2) ≤ min (θ + Θ) (Θ - θ) := by
        rw [div_le_iff₀ (by positivity)]
        have hlt : Θ < (n : ℝ) * min (θ + Θ) (Θ - θ) := (div_lt_iff₀ hm_pos).mp hn
        have hmn_pos : 0 < min (θ + Θ) (Θ - θ) := hm_pos
        linarith only [hlt, hmn_pos]
      exact ⟨n, by linarith only [hdiv, min_le_left (θ + Θ) (Θ - θ)],
        by linarith only [hdiv, min_le_right (θ + Θ) (Θ - θ)]⟩
  have hW_union : W = ⋃ n : ℕ,
      (fun p : regularZeroEuclidean D Ω × ℝ ↦ normalParamMap Ω (p.1.1, p.2)) ''
        (S_sub ×ˢ I_n n) := by
    ext x
    simp only [W, mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨_, y, hyS, θ, hθ, rfl⟩
      rw [← hI_union, mem_iUnion] at hθ
      obtain ⟨n, hθn⟩ := hθ
      exact ⟨n, y, θ, ⟨hyS, hθn⟩, rfl⟩
    · rintro ⟨n, y, θ, ⟨hyS, hθn⟩, rfl⟩
      have hθ : θ ∈ Ioo (-Θ) Θ := by rw [← hI_union, mem_iUnion]; exact ⟨n, hθn⟩
      exact ⟨⟨hmapD y hyS θ hθ, y.1, y.2, θ, hθ, rfl⟩, y, hyS, θ, hθ, rfl⟩
  change MeasurableSet W
  rw [hW_union]
  exact MeasurableSet.iUnion fun n ↦
    ((hS_comp.prod isCompact_Icc).image hcont_map).isClosed.measurableSet

/-- Lower Lebesgue Fubini identity on a compact slice `W` of `U_\Theta(\Sigma_0)`. -/
lemma tubular_setLIntegral_eq
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    {Θ : ℝ} (hΘ_pos : 0 < Θ)
    {mS : MeasurableSpace (regularZeroEuclidean D Ω)} [BorelSpace (regularZeroEuclidean D Ω)]
    (μ_S : @Measure (regularZeroEuclidean D Ω) mS)
    (hinj : InjOn (normalParamMap Ω) (regularZeroEuclidean D Ω ×ˢ Ioo (-Θ) Θ))
    (hμ_nn : ∀ x₀ ∈ D, ∀ θ ∈ Ioo (-Θ) Θ, 0 ≤ normalJacobianFactor Ω x₀ θ)
    (htub : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞), Measurable f →
      ∫⁻ x in tubularNeighborhood D Ω Θ, f x =
        ∫⁻ y : regularZeroEuclidean D Ω,
          (∫⁻ θ in Ioo (-Θ) Θ,
            D.indicator (fun z ↦
              ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
              (normalParamMap Ω (y.1, θ)) ∂volume)
          ∂μ_S)
    {S_sub : Set (regularZeroEuclidean D Ω)}
    (hS_comp : IsCompact S_sub)
    (hmapD : ∀ y ∈ S_sub, ∀ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) ∈ D)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_cont : Continuous h) :
    ∫⁻ x in {x ∈ tubularNeighborhood D Ω Θ |
        ∃ y ∈ S_sub, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x}, ENNReal.ofReal (h x) =
      ∫⁻ y in S_sub,
        (∫⁻ θ in Ioo (-Θ) Θ,
          ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ *
            h (normalParamMap Ω (y.1, θ))))
        ∂μ_S := by
  let W : Set (EuclideanSpace ℝ (Fin d)) :=
    {x ∈ tubularNeighborhood D Ω Θ |
      ∃ y ∈ S_sub, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x}
  change ∫⁻ x in W, ENNReal.ofReal (h x) = _
  have hS_meas : MeasurableSet S_sub := hS_comp.isClosed.measurableSet
  have hW_sub_tub : W ⊆ tubularNeighborhood D Ω Θ := fun _ hx ↦ hx.1
  have hW_meas : MeasurableSet W := measurableSet_tubularSlice hΩ hΘ_pos hS_comp hmapD
  have hind_eq : ∀ (y : regularZeroEuclidean D Ω), ∀ θ ∈ Ioo (-Θ) Θ,
      ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞),
      W.indicator φ (normalParamMap Ω (y.1, θ)) =
        S_sub.indicator (fun y' ↦ φ (normalParamMap Ω (y'.1, θ))) y := by
    intro y θ hθ φ
    by_cases hy : y ∈ S_sub
    · have hzW : normalParamMap Ω (y.1, θ) ∈ W :=
        ⟨⟨hmapD y hy θ hθ, y.1, y.2, θ, hθ, rfl⟩, y, hy, θ, hθ, rfl⟩
      rw [indicator_of_mem hzW, indicator_of_mem hy]
    · have hzW : normalParamMap Ω (y.1, θ) ∉ W := by
        rintro ⟨_, y', hy', θ', hθ', hxy⟩
        have h1 := hinj ⟨y'.2, hθ'⟩ ⟨y.2, hθ⟩ hxy
        have hy_eq : y' = y := Subtype.ext (Prod.mk.inj h1).1
        subst hy_eq
        exact hy hy'
      rw [indicator_of_notMem hzW, indicator_of_notMem hy]
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := W.indicator (fun z ↦ ENNReal.ofReal (h z))
  have hf_meas : Measurable f :=
    (ENNReal.measurable_ofReal.comp hh_cont.measurable).indicator hW_meas
  have hlhs : ∫⁻ x in tubularNeighborhood D Ω Θ, f x = ∫⁻ x in W, ENNReal.ofReal (h x) := by
    dsimp only [f]
    rw [lintegral_indicator hW_meas, Measure.restrict_restrict hW_meas,
      inter_eq_left.mpr hW_sub_tub]
  rw [← hlhs, htub f hf_meas, ← lintegral_indicator hS_meas]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ S_sub
  · rw [indicator_of_mem hy]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    rw [indicator_of_mem (hmapD y hy θ hθ)]
    dsimp only [f]
    rw [hind_eq y θ hθ (fun z ↦ ENNReal.ofReal (h z)), indicator_of_mem hy,
      ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (hμ_nn y.1 y.2.1 θ hθ))]
  · rw [indicator_of_notMem hy]
    have hzero_θ : ∀ θ ∈ Ioo (-Θ) Θ,
        D.indicator (fun z ↦
          ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
          (normalParamMap Ω (y.1, θ)) = 0 := by
      intro θ hθ
      by_cases hzD : normalParamMap Ω (y.1, θ) ∈ D
      · rw [indicator_of_mem hzD]
        dsimp only [f]
        rw [hind_eq y θ hθ (fun z ↦ ENNReal.ofReal (h z)), indicator_of_notMem hy, mul_zero]
      · exact indicator_of_notMem hzD _
    rw [setLIntegral_congr_fun measurableSet_Ioo hzero_θ, lintegral_zero]

/-- Joint continuity of the tubular Jacobian weight `‖∇Ω(y)‖ · μ(y, θ)` on `Σ₀ × ℝ`. -/
lemma continuous_normalParamWeight
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    Continuous (fun p : regularZeroEuclidean D Ω × ℝ ↦
      ‖normalVec Ω p.1.1‖ * normalJacobianFactor Ω p.1.1 p.2) := by
  have hsub_prod : Continuous (fun p : regularZeroEuclidean D Ω × ℝ ↦ (p.1.1, p.2)) :=
    continuous_subtype_val.prodMap continuous_id
  have hN_cont : Continuous (normalVec Ω) := continuous_normalVec hΩ
  have hμ_contOn : ContinuousOn
      ((fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ normalJacobianFactor Ω q.1 q.2) ∘
        (fun p : regularZeroEuclidean D Ω × ℝ ↦ (p.1.1, p.2))) univ :=
    (continuousOn_normalJacobianFactor hΩ).comp hsub_prod.continuousOn
      (fun p _ ↦ ⟨p.1.2.2.2, mem_univ _⟩)
  exact (continuous_norm.comp (hN_cont.comp hsub_prod.fst)).mul (continuousOn_univ.mp hμ_contOn)

/-- Joint continuity of the tubular parameterization `(y, θ) ↦ x_y + θ ∇Ω(y)` on `Σ₀ × ℝ`. -/
lemma continuous_normalParamMap_subtype
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    Continuous (fun p : regularZeroEuclidean D Ω × ℝ ↦ normalParamMap Ω (p.1.1, p.2)) := by
  have hsub_prod : Continuous (fun p : regularZeroEuclidean D Ω × ℝ ↦ (p.1.1, p.2)) :=
    continuous_subtype_val.prodMap continuous_id
  have hN_cont : Continuous (normalVec Ω) := continuous_normalVec hΩ
  have heq_map : (fun p : regularZeroEuclidean D Ω × ℝ ↦ normalParamMap Ω (p.1.1, p.2)) =
      fun p ↦ p.1.1 + p.2 • normalVec Ω p.1.1 :=
    funext fun p ↦ normalParamMap_def Ω (p.1.1, p.2)
  rw [heq_map]
  exact hsub_prod.fst.add (hsub_prod.snd.smul (hN_cont.comp hsub_prod.fst))

/-- Nonnegative Bochner Fubini identity on a measurable slice `W` from a Lebesgue Fubini
identity. -/
lemma tubular_setIntegral_nonneg
    {α : Type*} [TopologicalSpace α] [T2Space α]
    {Θ : ℝ} (hΘ_pos : 0 < Θ)
    {mS : MeasurableSpace α} [BorelSpace α]
    (μ_S : @Measure α mS)
    {S_sub : Set α} (hS_comp : IsCompact S_sub)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    {w : α → ℝ → ℝ}
    (hw_joint_cont : Continuous (fun p : α × ℝ ↦ w p.1 p.2))
    (hw_nn : ∀ y : α, ∀ θ ∈ Ioo (-Θ) Θ, 0 ≤ w y θ)
    {φ : α → ℝ → EuclideanSpace ℝ (Fin d)}
    (hφ_joint_cont : Continuous (fun p : α × ℝ ↦ φ p.1 p.2))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_cont : Continuous h) (hh_nn : ∀ x, 0 ≤ h x)
    (hhW_int : IntegrableOn h W)
    (hpart_h : ∫⁻ x in W, ENNReal.ofReal (h x) =
      ∫⁻ y in S_sub,
        (∫⁻ θ in Ioo (-Θ) Θ, ENNReal.ofReal (w y θ * h (φ y θ))) ∂μ_S) :
    ∫ x in W, h x =
      ∫ y in S_sub, (∫ θ in (-Θ)..Θ, w y θ * h (φ y θ)) ∂μ_S := by
  have hS_meas : MeasurableSet S_sub := hS_comp.isClosed.measurableSet
  have hw_cont : ∀ y : α, Continuous (w y) := fun y ↦
    hw_joint_cont.comp (continuous_const.prodMk continuous_id)
  have hray_cont : ∀ y : α, Continuous (φ y) := fun y ↦
    hφ_joint_cont.comp (continuous_const.prodMk continuous_id)
  have hw_nn_icc : ∀ y : α, ∀ θ ∈ Icc (-Θ) Θ, 0 ≤ w y θ := by
    intro y θ hθ
    have hcl : θ ∈ closure (Ioo (-Θ) Θ) := by
      rw [closure_Ioo (by linarith : (-Θ) ≠ Θ)]
      exact hθ
    exact ((isClosed_Ici.preimage (hw_cont y)).closure_subset_iff.mpr (hw_nn y)) hcl
  have hF_nn : ∀ y ∈ S_sub, 0 ≤ ∫ θ in (-Θ)..Θ, w y θ * h (φ y θ) := fun y _ ↦
    intervalIntegral.integral_nonneg (by linarith) fun θ hθ ↦
      mul_nonneg (hw_nn_icc y θ hθ) (hh_nn _)
  have hF_cont : Continuous (fun y : α ↦ ∫ θ in (-Θ)..Θ, w y θ * h (φ y θ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hw_joint_cont.mul (hh_cont.comp hφ_joint_cont)) (-Θ) Θ
  have hF_lint : ∀ y ∈ S_sub,
      ENNReal.ofReal (∫ θ in (-Θ)..Θ, w y θ * h (φ y θ)) =
        ∫⁻ θ in Ioo (-Θ) Θ, ENNReal.ofReal (w y θ * h (φ y θ)) := by
    intro y _
    have hint_ioc : IntegrableOn (fun θ ↦ w y θ * h (φ y θ)) (Ioc (-Θ) Θ) :=
      ((hw_cont y).mul (hh_cont.comp (hray_cont y))).integrableOn_Ioc
    have hnn_ae : ∀ᵐ θ ∂volume.restrict (Ioc (-Θ) Θ), 0 ≤ w y θ * h (φ y θ) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun θ hθ ↦
        mul_nonneg (hw_nn_icc y θ (Ioc_subset_Icc_self hθ)) (hh_nn _)
    have hrest : volume.restrict (Ioc (-Θ) Θ) = volume.restrict (Ioo (-Θ) Θ) := by
      rw [← Ioo_union_right (by linarith : (-Θ) < Θ),
        Measure.restrict_union (disjoint_singleton_right.mpr right_notMem_Ioo)
          (measurableSet_singleton Θ),
        Measure.restrict_singleton, measure_singleton, zero_smul, add_zero]
    rw [intervalIntegral.integral_of_le (by linarith),
      ofReal_integral_eq_lintegral_ofReal hint_ioc hnn_ae, hrest]
  have hF_int : IntegrableOn (fun y : α ↦ ∫ θ in (-Θ)..Θ, w y θ * h (φ y θ)) S_sub μ_S := by
    refine ⟨hF_cont.measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem hS_meas fun y hy ↦ hF_nn y hy),
      setLIntegral_congr_fun hS_meas hF_lint, ← hpart_h]
    calc ∫⁻ x in W, ENNReal.ofReal (h x)
        ≤ ∫⁻ x in W, ‖h x‖₊ := by
          refine setLIntegral_mono' hW_meas fun x _ ↦ ?_
          rw [ENNReal.ofReal_eq_coe_nnreal (hh_nn x)]
          exact ENNReal.coe_le_coe.mpr (Real.le_norm_self _)
      _ < ⊤ := hhW_int.2
  calc ∫ x in W, h x
      = (∫⁻ x in W, ENNReal.ofReal (h x)).toReal :=
          integral_eq_lintegral_of_nonneg_ae
            (Filter.Eventually.of_forall hh_nn) hhW_int.aestronglyMeasurable
    _ = (∫⁻ y in S_sub,
          (∫⁻ θ in Ioo (-Θ) Θ, ENNReal.ofReal (w y θ * h (φ y θ))) ∂μ_S).toReal := by
          rw [hpart_h]
    _ = (∫⁻ y in S_sub,
          ENNReal.ofReal (∫ θ in (-Θ)..Θ, w y θ * h (φ y θ)) ∂μ_S).toReal := by
          congr 1
          exact (setLIntegral_congr_fun hS_meas hF_lint).symm
    _ = ∫ y in S_sub, (∫ θ in (-Θ)..Θ, w y θ * h (φ y θ)) ∂μ_S :=
          (integral_eq_lintegral_of_nonneg_ae
            (ae_restrict_of_forall_mem hS_meas hF_nn) hF_int.aestronglyMeasurable).symm

/-- Signed Bochner Fubini identity on a measurable slice `W` for general continuous `(w, φ)`. -/
lemma tubular_setIntegral_of_lintegral
    {α : Type*} [TopologicalSpace α] [T2Space α]
    {Θ : ℝ} (hΘ_pos : 0 < Θ)
    {mS : MeasurableSpace α} [BorelSpace α]
    (μ_S : @Measure α mS) [IsLocallyFiniteMeasure μ_S]
    {S_sub : Set α} (hS_comp : IsCompact S_sub)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    {w : α → ℝ → ℝ}
    (hw_joint_cont : Continuous (fun p : α × ℝ ↦ w p.1 p.2))
    (hw_nn : ∀ y : α, ∀ θ ∈ Ioo (-Θ) Θ, 0 ≤ w y θ)
    {φ : α → ℝ → EuclideanSpace ℝ (Fin d)}
    (hφ_joint_cont : Continuous (fun p : α × ℝ ↦ φ p.1 p.2))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
    (hgW_int : IntegrableOn g W)
    (hpart_pos : ∫⁻ x in W, ENNReal.ofReal (max (g x) 0) =
      ∫⁻ y in S_sub,
        (∫⁻ θ in Ioo (-Θ) Θ, ENNReal.ofReal (w y θ * max (g (φ y θ)) 0)) ∂μ_S)
    (hpart_neg : ∫⁻ x in W, ENNReal.ofReal (max (-g x) 0) =
      ∫⁻ y in S_sub,
        (∫⁻ θ in Ioo (-Θ) Θ, ENNReal.ofReal (w y θ * max (-g (φ y θ)) 0)) ∂μ_S) :
    ∫ x in W, g x =
      ∫ y in S_sub, (∫ θ in (-Θ)..Θ, w y θ * g (φ y θ)) ∂μ_S := by
  have hS_meas : MeasurableSet S_sub := hS_comp.isClosed.measurableSet
  have hsplit_pt : ∀ x : EuclideanSpace ℝ (Fin d), g x = max (g x) 0 - max (-g x) 0 := by
    intro x
    rcases le_total 0 (g x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
  have hpos_eq : ∫ x in W, max (g x) 0 =
      ∫ y in S_sub, (∫ θ in (-Θ)..Θ, w y θ * max (g (φ y θ)) 0) ∂μ_S :=
    tubular_setIntegral_nonneg hΘ_pos μ_S hS_comp hW_meas hw_joint_cont hw_nn hφ_joint_cont
      (hg_cont.max continuous_const) (fun _ ↦ le_max_right _ _) hgW_int.pos_part hpart_pos
  have hneg_eq : ∫ x in W, max (-g x) 0 =
      ∫ y in S_sub, (∫ θ in (-Θ)..Θ, w y θ * max (-g (φ y θ)) 0) ∂μ_S :=
    tubular_setIntegral_nonneg hΘ_pos μ_S hS_comp hW_meas hw_joint_cont hw_nn hφ_joint_cont
      (hg_cont.neg.max continuous_const) (fun _ ↦ le_max_right _ _) hgW_int.neg_part hpart_neg
  have hF_pos_cont : Continuous (fun y : α ↦ ∫ θ in (-Θ)..Θ, w y θ * max (g (φ y θ)) 0) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hw_joint_cont.mul ((hg_cont.max continuous_const).comp hφ_joint_cont)) (-Θ) Θ
  have hF_neg_cont : Continuous (fun y : α ↦ ∫ θ in (-Θ)..Θ, w y θ * max (-g (φ y θ)) 0) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hw_joint_cont.mul ((hg_cont.neg.max continuous_const).comp hφ_joint_cont)) (-Θ) Θ
  have hF_pos_int : IntegrableOn (fun y : α ↦
      ∫ θ in (-Θ)..Θ, w y θ * max (g (φ y θ)) 0) S_sub μ_S :=
    hF_pos_cont.continuousOn.integrableOn_compact hS_comp
  have hF_neg_int : IntegrableOn (fun y : α ↦
      ∫ θ in (-Θ)..Θ, w y θ * max (-g (φ y θ)) 0) S_sub μ_S :=
    hF_neg_cont.continuousOn.integrableOn_compact hS_comp
  have hw_cont : ∀ y : α, Continuous (w y) := fun y ↦
    hw_joint_cont.comp (continuous_const.prodMk continuous_id)
  have hray_cont : ∀ y : α, Continuous (φ y) := fun y ↦
    hφ_joint_cont.comp (continuous_const.prodMk continuous_id)
  calc ∫ x in W, g x
      = ∫ x in W, (max (g x) 0 - max (-g x) 0) :=
          setIntegral_congr_fun hW_meas fun x _ ↦ hsplit_pt x
    _ = (∫ x in W, max (g x) 0) - (∫ x in W, max (-g x) 0) :=
          integral_sub hgW_int.pos_part hgW_int.neg_part
    _ = (∫ y in S_sub, (∫ θ in (-Θ)..Θ, w y θ * max (g (φ y θ)) 0) ∂μ_S) -
        (∫ y in S_sub, (∫ θ in (-Θ)..Θ, w y θ * max (-g (φ y θ)) 0) ∂μ_S) := by
          rw [hpos_eq, hneg_eq]
    _ = ∫ y in S_sub,
          ((∫ θ in (-Θ)..Θ, w y θ * max (g (φ y θ)) 0) -
            (∫ θ in (-Θ)..Θ, w y θ * max (-g (φ y θ)) 0)) ∂μ_S :=
          (integral_sub hF_pos_int hF_neg_int).symm
    _ = ∫ y in S_sub, (∫ θ in (-Θ)..Θ, w y θ * g (φ y θ)) ∂μ_S := by
          refine setIntegral_congr_fun hS_meas fun y _ ↦ ?_
          have hp_int : IntervalIntegrable (fun θ ↦
              w y θ * max (g (φ y θ)) 0) volume (-Θ) Θ :=
            ((hw_cont y).mul ((hg_cont.max continuous_const).comp (hray_cont y))).intervalIntegrable
              _ _
          have hn_int : IntervalIntegrable (fun θ ↦
              w y θ * max (-g (φ y θ)) 0) volume (-Θ) Θ :=
            ((hw_cont y).mul
              ((hg_cont.neg.max continuous_const).comp (hray_cont y))).intervalIntegrable _ _
          rw [← intervalIntegral.integral_sub hp_int hn_int]
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          conv_rhs => rw [hsplit_pt (φ y θ)]
          ring

/-- Bochner Fubini identity on a compact slice `W` of `U_\Theta(\Sigma_0)` derived from
`tubular_lintegral_eq` (`\eqref{Q_int_xi_theta}`). -/
lemma tubular_setIntegral_eq
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    {Θ : ℝ} (hΘ_pos : 0 < Θ)
    {mS : MeasurableSpace (regularZeroEuclidean D Ω)} [BorelSpace (regularZeroEuclidean D Ω)]
    (μ_S : @Measure (regularZeroEuclidean D Ω) mS) [IsLocallyFiniteMeasure μ_S]
    (hinj : InjOn (normalParamMap Ω) (regularZeroEuclidean D Ω ×ˢ Ioo (-Θ) Θ))
    (hμ_nn : ∀ x₀ ∈ D, ∀ θ ∈ Ioo (-Θ) Θ, 0 ≤ normalJacobianFactor Ω x₀ θ)
    (htub : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞), Measurable f →
      ∫⁻ x in tubularNeighborhood D Ω Θ, f x =
        ∫⁻ y : regularZeroEuclidean D Ω,
          (∫⁻ θ in Ioo (-Θ) Θ,
            D.indicator (fun z ↦
              ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
              (normalParamMap Ω (y.1, θ)) ∂volume)
          ∂μ_S)
    {S_sub : Set (regularZeroEuclidean D Ω)}
    (hS_comp : IsCompact S_sub)
    (hmapD : ∀ y ∈ S_sub, ∀ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) ∈ D)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
    (hg_int_tub : IntegrableOn g (tubularNeighborhood D Ω Θ)) :
    MeasurableSet {x ∈ tubularNeighborhood D Ω Θ |
        ∃ y ∈ S_sub, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x} ∧
      ∫ x in {x ∈ tubularNeighborhood D Ω Θ |
          ∃ y ∈ S_sub, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x}, g x =
        ∫ y in S_sub,
          (∫ θ in (-Θ)..Θ, ‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ *
            g (normalParamMap Ω (y.1, θ)))
          ∂μ_S := by
  have hW_meas : MeasurableSet {x ∈ tubularNeighborhood D Ω Θ |
      ∃ y ∈ S_sub, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x} :=
    measurableSet_tubularSlice hΩ hΘ_pos hS_comp hmapD
  refine ⟨hW_meas, ?_⟩
  exact tubular_setIntegral_of_lintegral hΘ_pos μ_S hS_comp hW_meas
    (continuous_normalParamWeight hΩ)
    (fun y θ hθ ↦ mul_nonneg (norm_nonneg _) (hμ_nn y.1 y.2.1 θ hθ))
    (continuous_normalParamMap_subtype hΩ)
    hg_cont
    (hg_int_tub.mono_set fun _ hx ↦ hx.1)
    (tubular_setLIntegral_eq hΩ hΘ_pos μ_S hinj hμ_nn htub hS_comp hmapD
      (hg_cont.max continuous_const))
    (tubular_setLIntegral_eq hΩ hΘ_pos μ_S hinj hμ_nn htub hS_comp hmapD
      (hg_cont.neg.max continuous_const))

end ChartIntegrals

end Papers.arxiv_2509_21604
