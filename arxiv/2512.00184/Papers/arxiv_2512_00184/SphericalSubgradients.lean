module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze, "On
   Subgradients of Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions",
   arXiv:2512.00184 (v3), https://arxiv.org/abs/2512.00184. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00184.MeasurableSubgradients
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Spherical Directional-Derivative Averages, Steiner Identity, and Ball-Averaged Gradients

This module formalizes Section 4 of Sergey G. Bobkov and Friedrich Götze, *On Subgradients of
Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions* (`arXiv:2512.00184v3`,
`Orlicz-norms6-Revision2.tex`, lines 411–548).

## Main declarations

- `Papers.arxiv_2512_00184.sphericalDirDerivAvg`: eq. (4.1),
  $y(x) = n \int_{S^{n-1}} L'(x, \theta)\,\theta\,d\sigma_{n-1}(\theta)$, together with
  `sphericalDirDerivAvg_eq_gradient_of_differentiableAt` and 1D evaluation
  `sphericalDirDerivAvg_real`.
- `Papers.arxiv_2512_00184.steinerPoint_eq_sphericalSupportAvg`,
  `Papers.arxiv_2512_00184.sphericalDirDerivAvg_eq_steinerPoint`,
  `Papers.arxiv_2512_00184.sphericalDirDerivAvg_mem_subdiff`, and
  `Papers.arxiv_2512_00184.measurable_sphericalDirDerivAvg`: unconditional resolution of the
  first part of **Conjecture 4.1**, proving that (4.1) equals the Steiner point
  $\mathrm{St}(\partial L(x))$ and therefore belongs to $\partial L(x)$ for every finite convex
  $L : E \to \mathbb{R}$ and every $x \in E$.
- `Papers.arxiv_2512_00184.conjecture_4_1_second_part_counterexample` and
  `Papers.arxiv_2512_00184.not_forall_sphericalDirDerivAvg_eq_subdiffBarycenter`: formal
  refutation of the second part of **Conjecture 4.1** in dimension $n = 2$, showing that (4.1) does
  not coincide with the subdifferential Lebesgue barycenter (3.1) (`subdiffBarycenter` /
  `⨍ z in subdiff L 0, z ∂volume`) for $L(x) = \max(0, \max(x_0, 2 x_1))$ at $x = 0$.
- `Papers.arxiv_2512_00184.ballAvgGrad`,
  `Papers.arxiv_2512_00184.continuous_ballAvgGrad`,
  `Papers.arxiv_2512_00184.prop_4_2_measurable_and_mem_subdiff`,
  `Papers.arxiv_2512_00184.prop_4_2_nonempty_witness`, and
  `Papers.arxiv_2512_00184.ballAvgGrad_eq_sphericalIntegral`: eq. (4.2), **Proposition 4.2**
  (together with an unconditional quadratic non-vacuity witness) on Borel measurability and
  subdifferential membership of $\varepsilon \to 0^+$ limits of ball-averaged gradients, and
  **Remark 4.3** rewriting $T_\varepsilon(x)$ as a spherical average of ball-integrated
  directional derivatives.

## Source correspondence

- `Orlicz-norms6-Revision2.tex`, Section 4 (lines 411–548):
  - Eq. (4.1) (lines 455–461, 469–473): `sphericalDirDerivAvg`,
    `sphericalDirDerivAvg_eq_gradient_of_differentiableAt`, `sphericalDirDerivAvg_real`.
  - Conjecture 4.1 (lines 464–466): `steinerPoint_eq_sphericalSupportAvg`,
    `sphericalDirDerivAvg_eq_steinerPoint`, `sphericalDirDerivAvg_mem_subdiff`,
    `measurable_sphericalDirDerivAvg`, `conjecture_4_1_second_part_counterexample`,
    `not_forall_sphericalDirDerivAvg_eq_subdiffBarycenter`.
  - Eq. (4.2)–(4.4) & Proposition 4.2 (lines 476–540): `ballAvgGrad`, `continuous_ballAvgGrad`,
    `prop_4_2_measurable_and_mem_subdiff`, `prop_4_2_nonempty_witness`.
  - Remark 4.3 (lines 543–548): `ballAvgGrad_eq_sphericalIntegral`.

## Formalization notes

- **Section 4, Conjecture 4.1** (`Orlicz-norms6-Revision2.tex:464–466`, `arXiv:2512.00184v3`):
  the first question ($y_{(4.1)}(x) \in \partial L(x)$) holds unconditionally for every finite
  convex function $L$ in every dimension because (4.1) equals the Steiner point
  $\mathrm{St}(\partial L(x))$ (`sphericalDirDerivAvg_eq_steinerPoint`,
  `sphericalDirDerivAvg_mem_subdiff`), whereas the second question ("Is that map identical to
  the map defined in (3.1)?") has a negative answer in dimension $n = 2$
  (`conjecture_4_1_second_part_counterexample`,
  `not_forall_sphericalDirDerivAvg_eq_subdiffBarycenter`).
-/

public section

namespace Papers.arxiv_2512_00184

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Spherical Directional-Derivative Averages (Eq. (4.1)) -/

section SphericalAvg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Spherical directional-derivative average** (eq. (4.1)):
$y(x) = n \int_{S^{n-1}} L'(x, \theta)\,\theta\,d\sigma_{n-1}(\theta)$,
where $n = \dim_{\mathbb{R}} E$ and $\sigma_{n-1}$ is the uniform probability measure on the unit
sphere $S^{n-1}$. -/
@[expose] noncomputable def sphericalDirDerivAvg (L : E → ℝ) (x : E) : E :=
  (Module.finrank ℝ E : ℝ) •
    ∫ θ : sphere (0 : E) 1, dirDeriv L x (θ : E) • (θ : E)
      ∂TauCeti.Probability.uniformSphereMeasure E

/-- Definitional unfolding of `sphericalDirDerivAvg`. -/
lemma sphericalDirDerivAvg_def (L : E → ℝ) (x : E) :
    sphericalDirDerivAvg L x =
      (Module.finrank ℝ E : ℝ) •
        ∫ θ : sphere (0 : E) 1, dirDeriv L x (θ : E) • (θ : E)
          ∂TauCeti.Probability.uniformSphereMeasure E :=
  rfl

/-- At every Fréchet differentiability point $x$ of a finite convex function $L$, the spherical
directional-derivative average (4.1) equals $\nabla L(x)$ (line 460). -/
theorem sphericalDirDerivAvg_eq_gradient_of_differentiableAt {L : E → ℝ} (hL : ConvexOn ℝ univ L)
    {x : E} (hd : DifferentiableAt ℝ L x) :
    sphericalDirDerivAvg L x = gradient L x := by
  by_cases hrank : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.1 hrank
    exact Subsingleton.elim _ _
  · have hdim_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 (by omega)
    have hdir : ∀ θ : E, dirDeriv L x θ = ⟪gradient L x, θ⟫ := by
      intro θ
      have hsing := (differentiableAt_iff_subdiff_singleton hL x).1 hd
      have hg := isGreatest_inner_subdiff_eq_dirDeriv hL x θ
      rw [hsing, image_singleton] at hg
      exact (isGreatest_singleton.unique hg).symm
    have hint : Integrable (fun θ : sphere (0 : E) 1 ↦ ⟪gradient L x, (θ : E)⟫ • (θ : E))
        (TauCeti.Probability.uniformSphereMeasure E) := by
      refine Integrable.of_bound (by fun_prop) ‖gradient L x‖
        (Filter.Eventually.of_forall fun θ ↦ ?_)
      have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
      rw [norm_smul, Real.norm_eq_abs, hθ, mul_one]
      simpa [hθ] using abs_real_inner_le_norm (gradient L x) (θ : E)
    refine ext_inner_left ℝ fun v ↦ ?_
    rw [sphericalDirDerivAvg_def, inner_smul_right]
    simp_rw [hdir]
    change (Module.finrank ℝ E : ℝ) *
        (innerSL ℝ v) (∫ θ : sphere (0 : E) 1, ⟪gradient L x, (θ : E)⟫ • (θ : E)
          ∂TauCeti.Probability.uniformSphereMeasure E) = ⟪v, gradient L x⟫
    rw [← (innerSL ℝ v).integral_comp_comm hint]
    simp only [innerSL_apply_apply, inner_smul_right]
    have hmom : ∫ θ : sphere (0 : E) 1, ⟪gradient L x, (θ : E)⟫ * ⟪v, (θ : E)⟫
        ∂TauCeti.Probability.uniformSphereMeasure E =
        ⟪gradient L x, v⟫ / (Module.finrank ℝ E : ℝ) := by
      simpa [real_inner_comm] using
        TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure
          (E := E) (gradient L x) v
    rw [hmom, mul_div_cancel₀ _ hdim_pos.ne', real_inner_comm]

end SphericalAvg

/-- **One-dimensional evaluation of (4.1)** (lines 469–473): for $E = \mathbb{R}$,
$y(x) = \frac{1}{2}(L'(x+) + L'(x-))$ and $y(x) \in \partial L(x)$. -/
theorem sphericalDirDerivAvg_real {L : ℝ → ℝ} (hL : ConvexOn ℝ univ L) (x : ℝ) :
    sphericalDirDerivAvg L x = (dirDeriv L x 1 + leftDirDeriv L x 1) / 2 ∧
      sphericalDirDerivAvg L x ∈ subdiff L x := by
  let e : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
  have hmeas : TauCeti.Probability.uniformSphereMeasure ℝ =
      (1 / 2 : ℝ≥0∞) • Measure.dirac e + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e) :=
    TauCeti.Probability.uniformSphereMeasure_eq_of_finrank_eq_one (Module.finrank_self ℝ) e
  let f : sphere (0 : ℝ) 1 → ℝ := fun θ ↦ dirDeriv L x (θ : ℝ) • (θ : ℝ)
  have hf_int_e : Integrable f (Measure.dirac e) := integrable_dirac eNorm_lt_top
  have hf_int_nege : Integrable f (Measure.dirac (-e)) := integrable_dirac eNorm_lt_top
  have hnege_val : ((-e : sphere (0 : ℝ) 1) : ℝ) = -1 := rfl
  have heval : sphericalDirDerivAvg L x = (dirDeriv L x 1 + leftDirDeriv L x 1) / 2 := by
    rw [sphericalDirDerivAvg_def, Module.finrank_self, Nat.cast_one, one_smul]
    change ∫ θ : sphere (0 : ℝ) 1, f θ ∂TauCeti.Probability.uniformSphereMeasure ℝ = _
    rw [hmeas, integral_add_measure (hf_int_e.smul_measure (by simp))
      (hf_int_nege.smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, f, hnege_val,
      smul_eq_mul, mul_neg_one]
    have hleft : leftDirDeriv L x 1 = -dirDeriv L x (-1) :=
      TauCeti.leftDirDeriv_eq_neg_rightDirDeriv_neg L x 1
    linarith
  refine ⟨heval, ?_⟩
  rw [heval, mem_subdiff_iff]
  intro z
  have hle_lr : leftDirDeriv L x 1 ≤ dirDeriv L x 1 :=
    TauCeti.leftDirDeriv_le_rightDirDeriv hL x 1
  simp only [RCLike.inner_apply, conj_trivial]
  rcases le_total x z with hxz | hzx
  · rcases eq_or_lt_of_le hxz with rfl | hlt
    · simp
    · have hpos : 0 < z - x := sub_pos.2 hlt
      have hsec : dirDeriv L x 1 ≤ (L z - L x) / (z - x) := by
        simpa [dirDeriv_def, smul_eq_mul] using
          TauCeti.rightDirDerivOn_le_secant (f := L) (S := univ) (x := x) (u := (1 : ℝ))
            hL ⟨1, zero_lt_one, mem_univ _⟩ hpos (mem_univ _)
      have hmul : dirDeriv L x 1 * (z - x) ≤ L z - L x := (le_div_iff₀ hpos).1 hsec
      nlinarith
  · rcases eq_or_lt_of_le hzx with rfl | hlt
    · simp
    · have hpos : 0 < x - z := sub_pos.2 hlt
      have hsec : (L x - L z) / (x - z) ≤ leftDirDeriv L x 1 := by
        simpa [leftDirDeriv_def, smul_eq_mul] using
          TauCeti.secant_le_leftDirDerivOn (f := L) (S := univ) (x := x) (u := (1 : ℝ))
            hL ⟨1, zero_lt_one, mem_univ _⟩ hpos (mem_univ _)
      have hmul : L x - L z ≤ leftDirDeriv L x 1 * (x - z) := (div_le_iff₀ hpos).1 hsec
      nlinarith

/-! ### 2. Resolution of Conjecture 4.1: Steiner Identity and Planar Refutation of Equality -/

section SteinerSphericalIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma supportGrad_smul_eq_of_differentiableAt (C : ConvexBody E) {u : E}
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) (hd₀ : DifferentiableAt ℝ C.innerSupportFun (r₀ • u)) :
    supportGrad C (r • u) = supportGrad C (r₀ • u) := by
  let c : ℝ := r / r₀
  have hc : 0 < c := div_pos hr hr₀
  have hfun : C.innerSupportFun = fun z : E ↦ c * C.innerSupportFun (c⁻¹ • z) := by
    ext z
    have hsm := C.innerSupportFun_smul_of_nonneg (c⁻¹ • z) hc.le
    rw [smul_inv_smul₀ hc.ne' z] at hsm
    exact hsm
  have hpt : c⁻¹ • (r • u) = r₀ • u := by
    rw [smul_smul]
    congr 1
    simp only [c]
    field_simp [hr.ne', hr₀.ne']
  have hlin : HasFDerivAt (fun z : E ↦ c⁻¹ • z) (c⁻¹ • ContinuousLinearMap.id ℝ E) (r • u) :=
    (ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul c⁻¹
  have hd_pt : HasFDerivAt C.innerSupportFun (fderiv ℝ C.innerSupportFun (r₀ • u))
      (c⁻¹ • (r • u)) := by
    rw [hpt]
    exact hd₀.hasFDerivAt
  have hcomp : HasFDerivAt C.innerSupportFun
      (c • ((fderiv ℝ C.innerSupportFun (r₀ • u)).comp (c⁻¹ • ContinuousLinearMap.id ℝ E)))
      (r • u) := by
    have h1 : HasFDerivAt (fun z : E ↦ c * C.innerSupportFun (c⁻¹ • z))
        (c • ((fderiv ℝ C.innerSupportFun (r₀ • u)).comp (c⁻¹ • ContinuousLinearMap.id ℝ E)))
        (r • u) :=
      (hd_pt.comp (r • u) hlin).const_mul c
    rwa [← hfun] at h1
  have hfd_eq : fderiv ℝ C.innerSupportFun (r • u) = fderiv ℝ C.innerSupportFun (r₀ • u) := by
    rw [hcomp.fderiv]
    ext w
    simp [smul_inv_smul₀ hc.ne']
  simp [supportGrad_eq_toDual_symm_fderiv, hfd_eq]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma weighted_chord_integral_eq_zero (C : ConvexBody E) {v : E} (hv : ‖v‖ = 1)
    {z : (ℝ ∙ v)ᗮ} (hz_ball : z ∈ Metric.ball (0 : (ℝ ∙ v)ᗮ) 1)
    (hz_ae : ∀ᵐ s : ℝ ∂MeasureTheory.volume,
      DifferentiableAt ℝ C.innerSupportFun ((z : E) + s • v)) :
    (∫ s : ℝ, ((TauCeti.orthogonalLineEquiv v hv ⁻¹' Metric.ball (0 : E) 1).indicator
      (fun p : (ℝ ∙ v)ᗮ × ℝ ↦
        let y := TauCeti.orthogonalLineEquiv v hv p
        ((1 - ‖y‖ ^ 2) / 2) * ⟪v, supportGrad C y⟫ -
          ⟪v, y⟫ * C.innerSupportFun y)) (z, s)) = 0 := by
  let Φ := TauCeti.orthogonalLineEquiv v hv
  let F : E → ℝ := fun y ↦
    ((1 - ‖y‖ ^ 2) / 2) * ⟪v, supportGrad C y⟫ - ⟪v, y⟫ * C.innerSupportFun y
  let U : Set ((ℝ ∙ v)ᗮ × ℝ) := Φ ⁻¹' Metric.ball (0 : E) 1
  rw [mem_ball_zero_iff] at hz_ball
  set ℓ : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
  have h1_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hℓ_pos : 0 < ℓ := Real.sqrt_pos.mpr h1_pos
  have hℓ_sq : ℓ ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt h1_pos.le
  have hℓ_le_one : ℓ ≤ 1 := by
    have : ℓ ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ‖z‖]
    nlinarith [hℓ_pos]
  have hU_slice : (fun s : ℝ ↦ U.indicator (fun p ↦ F (Φ p)) (z, s)) =
      (Ioo (-ℓ) ℓ).indicator fun s ↦ F ((z : E) + s • v) := by
    ext s
    have hmem_iff : (z, s) ∈ U ↔ s ∈ Ioo (-ℓ) ℓ := by
      simp only [U, mem_preimage, mem_ball_zero_iff, Φ, TauCeti.orthogonalLineEquiv_apply,
        ← sq_lt_one_iff₀ (norm_nonneg _), TauCeti.norm_add_smul_sq v hv z s]
      refine ⟨fun hsq ↦ ?_, fun hs ↦ ?_⟩
      · have hs2 : s ^ 2 < ℓ ^ 2 := by linarith
        exact abs_lt.mp ((sq_lt_sq.mp hs2).trans_eq (abs_of_pos hℓ_pos))
      · have hs2 : s ^ 2 < ℓ ^ 2 := by rw [sq_lt_sq, abs_of_pos hℓ_pos]; exact abs_lt.mpr hs
        linarith
    by_cases hs : s ∈ Ioo (-ℓ) ℓ
    · rw [indicator_of_mem (hmem_iff.mpr hs), indicator_of_mem hs]
      simp [Φ, TauCeti.orthogonalLineEquiv_apply]
    · rw [indicator_of_notMem (mt hmem_iff.mp hs), indicator_of_notMem hs]
  let line : ℝ → E := fun s ↦ (z : E) + s • v
  let ψ : ℝ → ℝ := fun s ↦ ((ℓ ^ 2 - s ^ 2) / 2) * C.innerSupportFun (line s)
  let M : ℝ := sSup ((‖·‖) '' (C : Set E))
  have hM_nonneg : 0 ≤ M := C.sSup_norm_image_nonneg
  have hσ0 : C.innerSupportFun 0 = 0 := by
    simp [ConvexBody.innerSupportFun_def, C.nonempty]
  have hψ_lip : LipschitzOnWith ⟨2 * M, by positivity⟩ ψ (uIcc (-ℓ) ℓ) := by
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
    rw [uIcc_of_le (by linarith : -ℓ ≤ ℓ)] at hs₁ hs₂
    have hs₁_sq : s₁ ^ 2 ≤ ℓ ^ 2 := by
      rw [sq_le_sq, abs_of_pos hℓ_pos]
      exact abs_le.2 hs₁
    have hw_bdd : |(ℓ ^ 2 - s₁ ^ 2) / 2| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      nlinarith [sq_nonneg ‖z‖, sq_nonneg s₁]
    have hw_lip : |(ℓ ^ 2 - s₁ ^ 2) / 2 - (ℓ ^ 2 - s₂ ^ 2) / 2| ≤ |s₁ - s₂| := by
      have hdiff : (ℓ ^ 2 - s₁ ^ 2) / 2 - (ℓ ^ 2 - s₂ ^ 2) / 2 =
          (-(s₁ + s₂) / 2) * (s₁ - s₂) := by ring
      have hsum_abs : |-(s₁ + s₂) / 2| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [hs₁.2, hs₂.2], by linarith [hs₁.1, hs₂.1]⟩
      rw [hdiff, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hsum_abs
    have hnorm₂ : ‖line s₂‖ ≤ 1 := by
      have hs₂_sq : s₂ ^ 2 ≤ ℓ ^ 2 := by
        rw [sq_le_sq, abs_of_pos hℓ_pos]
        exact abs_le.2 hs₂
      have hsq : ‖line s₂‖ ^ 2 ≤ 1 := by
        dsimp only [line]
        rw [TauCeti.norm_add_smul_sq v hv z s₂]
        linarith
      nlinarith [norm_nonneg (line s₂)]
    have hσ_bdd : |C.innerSupportFun (line s₂)| ≤ M := by
      have h1 := abs_innerSupportFun_sub_le C (line s₂) 0
      rw [hσ0, sub_zero, sub_zero] at h1
      exact h1.trans (mul_le_of_le_one_right hM_nonneg hnorm₂)
    have hσ_lip : |C.innerSupportFun (line s₁) - C.innerSupportFun (line s₂)| ≤
        M * |s₁ - s₂| := by
      have h1 := abs_innerSupportFun_sub_le C (line s₁) (line s₂)
      have hln : ‖line s₁ - line s₂‖ = |s₁ - s₂| := by
        simp [line, ← sub_smul, norm_smul, hv]
      rwa [hln] at h1
    change dist (ψ s₁) (ψ s₂) ≤ (2 * M) * dist s₁ s₂
    rw [Real.dist_eq, Real.dist_eq]
    have hdecomp : ψ s₁ - ψ s₂ =
        ((ℓ ^ 2 - s₁ ^ 2) / 2) * (C.innerSupportFun (line s₁) - C.innerSupportFun (line s₂)) +
          ((ℓ ^ 2 - s₁ ^ 2) / 2 - (ℓ ^ 2 - s₂ ^ 2) / 2) * C.innerSupportFun (line s₂) := by
      simp only [ψ]; ring
    rw [hdecomp]
    calc |((ℓ ^ 2 - s₁ ^ 2) / 2) * (C.innerSupportFun (line s₁) - C.innerSupportFun (line s₂)) +
            ((ℓ ^ 2 - s₁ ^ 2) / 2 - (ℓ ^ 2 - s₂ ^ 2) / 2) * C.innerSupportFun (line s₂)|
        ≤ |((ℓ ^ 2 - s₁ ^ 2) / 2) * (C.innerSupportFun (line s₁) - C.innerSupportFun (line s₂))| +
            |((ℓ ^ 2 - s₁ ^ 2) / 2 - (ℓ ^ 2 - s₂ ^ 2) / 2) * C.innerSupportFun (line s₂)| :=
          abs_add_le _ _
      _ = |(ℓ ^ 2 - s₁ ^ 2) / 2| * |C.innerSupportFun (line s₁) - C.innerSupportFun (line s₂)| +
            |(ℓ ^ 2 - s₁ ^ 2) / 2 - (ℓ ^ 2 - s₂ ^ 2) / 2| * |C.innerSupportFun (line s₂)| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * (M * |s₁ - s₂|) + |s₁ - s₂| * M := by gcongr
      _ = 2 * M * |s₁ - s₂| := by ring
  have hψ_ac : AbsolutelyContinuousOnInterval ψ (-ℓ) ℓ := hψ_lip.absolutelyContinuousOnInterval
  have hvz : ⟪v, (z : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 z.2
  have hderiv_ae : ∀ᵐ s : ℝ ∂MeasureTheory.volume, F ((z : E) + s • v) = deriv ψ s := by
    filter_upwards [hz_ae] with s hd
    have hlin : HasDerivAt line v s := by
      simpa [line] using (hasDerivAt_id s).smul_const v |>.const_add (z : E)
    have hσ_deriv : HasDerivAt (fun t ↦ C.innerSupportFun (line t))
        (fderiv ℝ C.innerSupportFun (line s) v) s :=
      hd.hasFDerivAt.comp_hasDerivAt s hlin
    have hw_deriv : HasDerivAt (fun t : ℝ ↦ (ℓ ^ 2 - t ^ 2) / 2) (-s) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ℓ ^ 2 - t ^ 2) (0 - (2 : ℕ) * s ^ (2 - 1)) s :=
        (hasDerivAt_const s (ℓ ^ 2)).sub (hasDerivAt_pow 2 s)
      have h2 := h1.div_const 2
      convert h2 using 1
      ring
    have hprod : HasDerivAt ψ
        ((-s) * C.innerSupportFun (line s) +
          ((ℓ ^ 2 - s ^ 2) / 2) * (fderiv ℝ C.innerSupportFun (line s) v)) s :=
      hw_deriv.mul hσ_deriv
    rw [hprod.deriv, ← toDual_gradient (𝕜 := ℝ) (f := C.innerSupportFun),
      InnerProductSpace.toDual_apply_apply]
    have hnorm_line : 1 - ‖(z : E) + s • v‖ ^ 2 = ℓ ^ 2 - s ^ 2 := by
      rw [TauCeti.norm_add_smul_sq v hv z s, hℓ_sq]; ring
    have hinner_line : ⟪v, (z : E) + s • v⟫ = s := by
      rw [inner_add_right, inner_smul_right, hvz, real_inner_self_eq_norm_sq, hv]
      ring
    simp only [F, line, supportGrad_def, hnorm_line, hinner_line,
      real_inner_comm (gradient C.innerSupportFun _) v]
    ring
  change (∫ s : ℝ, U.indicator (fun p ↦ F (Φ p)) (z, s)) = 0
  rw [hU_slice, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -ℓ ≤ ℓ),
    intervalIntegral.integral_congr_ae (hderiv_ae.mono fun s hs _ ↦ hs),
    hψ_ac.integral_deriv_eq_sub]
  simp [ψ]

private lemma inner_steinerPoint_eq_of_norm_eq_one [Nontrivial E] (C : ConvexBody E) {v : E}
    (hv : ‖v‖ = 1) :
    ⟪v, steinerPoint C⟫ =
      ⟪v, (Module.finrank ℝ E : ℝ) •
        ∫ θ : sphere (0 : E) 1, C.innerSupportFun (θ : E) • (θ : E)
          ∂TauCeti.Probability.uniformSphereMeasure E⟫ := by
  set n : ℕ := Module.finrank ℝ E
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  let G : E → ℝ := fun y ↦ ⟪v, supportGrad C y⟫
  let wG : E → ℝ := fun y ↦ ((1 - ‖y‖ ^ 2) / 2) * G y
  let H : E → ℝ := fun y ↦ ⟪v, y⟫ * C.innerSupportFun y
  have hG_int : IntegrableOn G (ball (0 : E) 1) MeasureTheory.volume :=
    (innerSL ℝ v).integrable_comp (integrableOn_supportGrad_ball C)
  have hwG_int : IntegrableOn wG (ball (0 : E) 1) MeasureTheory.volume := by
    have hfin : MeasureTheory.volume (ball (0 : E) 1) < ⊤ := measure_ball_lt_top
    have _ : IsFiniteMeasure (MeasureTheory.volume.restrict (ball (0 : E) 1)) := ⟨by simp [hfin]⟩
    refine Integrable.of_bound
      ((((continuous_const.sub (continuous_norm.pow 2)).div_const 2).measurable.mul
        ((innerSL ℝ v).continuous.measurable.comp (measurable_supportGrad C))).aestronglyMeasurable)
      (sSup ((‖·‖) '' (C : Set E))) ?_
    rw [ae_restrict_iff' measurableSet_ball]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    rw [mem_ball_zero_iff] at hy
    have hw1 : |(1 - ‖y‖ ^ 2) / 2| ≤ 1 := by
      have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
      rw [abs_of_nonneg (by linarith)]
      nlinarith [sq_nonneg ‖y‖]
    have hGy : |G y| ≤ sSup ((‖·‖) '' (C : Set E)) := by
      calc |⟪v, supportGrad C y⟫| ≤ ‖v‖ * ‖supportGrad C y‖ := abs_real_inner_le_norm _ _
        _ = ‖supportGrad C y‖ := by rw [hv, one_mul]
        _ ≤ sSup ((‖·‖) '' (C : Set E)) := norm_supportGrad_le C y
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hw1 hGy (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hσ_cont : Continuous C.innerSupportFun := (lipschitzWith_innerSupportFun C).continuous
  have hH_cont : Continuous H := ((innerSL ℝ v).continuous).mul hσ_cont
  have hH_int : IntegrableOn H (ball (0 : E) 1) MeasureTheory.volume :=
    (hH_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 1)).mono_set
      ball_subset_closedBall
  -- 1. Almost-everywhere ray 0-homogeneity of `supportGrad C`
  have hae_ray : ∀ᵐ θ : sphere (0 : E) 1 ∂(MeasureTheory.volume : Measure E).toSphere,
      ∀ r : ℝ, 0 < r → supportGrad C (r • (θ : E)) = supportGrad C (θ : E) := by
    filter_upwards [Measure.ae_toSphere_ae_Ioi_of_ae MeasureTheory.volume
      (ae_differentiableAt_innerSupportFun C)] with θ hθ
    have hex : ∃ r₀ ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ C.innerSupportFun (r₀ • (θ : E)) := by
      by_contra hno
      push Not at hno
      have hsub : Ioo (0 : ℝ) 1 ⊆
          {t : ℝ | ¬(0 < t → DifferentiableAt ℝ C.innerSupportFun (t • (θ : E)))} :=
        fun t ht h ↦ hno t ht (h ht.1)
      have hnull : MeasureTheory.volume
          {t : ℝ | ¬(0 < t → DifferentiableAt ℝ C.innerSupportFun (t • (θ : E)))} = 0 :=
        ae_iff.1 hθ
      have h0 : MeasureTheory.volume (Ioo (0 : ℝ) 1) = 0 := measure_mono_null hsub hnull
      simp [Real.volume_Ioo] at h0
    obtain ⟨r₀, hr₀, hd₀⟩ := hex
    intro r hr
    rw [supportGrad_smul_eq_of_differentiableAt C hr₀.1 hr hd₀,
      ← supportGrad_smul_eq_of_differentiableAt C hr₀.1 zero_lt_one hd₀, one_smul]
  -- 2. Polar coordinate evaluations on `ball 0 1`
  set IG : ℝ := ∫ θ : sphere (0 : E) 1, G (θ : E) ∂(MeasureTheory.volume : Measure E).toSphere
  set IH : ℝ := ∫ θ : sphere (0 : E) 1, C.innerSupportFun (θ : E) * ⟪v, (θ : E)⟫
    ∂(MeasureTheory.volume : Measure E).toSphere
  have hG_polar : (∫ y in ball (0 : E) 1, G y) = (1 / (n : ℝ)) * IG := by
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hG_int]
    have hcongr : ∀ s ∈ Ioo (0 : ℝ) 1,
        s ^ (n - 1) • (∫ θ : sphere (0 : E) 1, G (s • (θ : E))
          ∂(MeasureTheory.volume : Measure E).toSphere) = s ^ (n - 1) * IG := by
      intro s hs
      rw [smul_eq_mul]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hae_ray] with θ hθ
      simp [G, hθ s hs.1]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_mul_const,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    have hn_sub : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel hn1
    have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn_sub
    rw [hn_cast, one_pow, zero_pow (by omega), sub_zero]
  have hwG_polar : (∫ y in ball (0 : E) 1, wG y) =
      (1 / ((n : ℝ) + 2)) * ∫ y in ball (0 : E) 1, G y := by
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hwG_int]
    have hcongr : ∀ s ∈ Ioo (0 : ℝ) 1,
        s ^ (n - 1) • (∫ θ : sphere (0 : E) 1, wG (s • (θ : E))
          ∂(MeasureTheory.volume : Measure E).toSphere) =
          (s ^ (n - 1) * ((1 - s ^ 2) / 2)) * IG := by
      intro s hs
      have hinner : ∀ᵐ θ : sphere (0 : E) 1 ∂(MeasureTheory.volume : Measure E).toSphere,
          wG (s • (θ : E)) = ((1 - s ^ 2) / 2) * G (θ : E) := by
        filter_upwards [hae_ray] with θ hθ
        have hθ1 : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
        simp [wG, G, norm_smul, hθ1, Real.norm_of_nonneg hs.1.le, hθ s hs.1]
      rw [integral_congr_ae hinner, integral_const_mul, smul_eq_mul, mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_mul_const,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hrad : (∫ s in (0 : ℝ)..1, s ^ (n - 1) * ((1 - s ^ 2) / 2)) =
        1 / ((n : ℝ) * ((n : ℝ) + 2)) := by
      have hexp : (∫ s in (0 : ℝ)..1, s ^ (n - 1) * ((1 - s ^ 2) / 2)) =
          (1 / 2) * ((∫ s in (0 : ℝ)..1, s ^ (n - 1)) - ∫ s in (0 : ℝ)..1, s ^ (n + 1)) := by
        rw [← intervalIntegral.integral_sub ((continuous_pow (n - 1)).intervalIntegrable 0 1)
          ((continuous_pow (n + 1)).intervalIntegrable 0 1), ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hp : s ^ (n - 1) * s ^ 2 = s ^ (n + 1) := by
          rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
        linarith
      rw [hexp, integral_pow, integral_pow]
      have hn_sub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hn1
      have hn_add : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      have h0a : (0 : ℝ) ^ ((n - 1) + 1) = 0 := zero_pow (by omega)
      have h0b : (0 : ℝ) ^ ((n + 1) + 1) = 0 := zero_pow (by positivity)
      rw [h0a, h0b, hn_sub, hn_add, one_pow, one_pow]
      field_simp [hn_pos.ne', hn2_pos.ne']
      ring
    rw [hrad, hG_polar]
    field_simp [hn_pos.ne', hn2_pos.ne']
  have hH_polar : (∫ y in ball (0 : E) 1, H y) = (1 / ((n : ℝ) + 2)) * IH := by
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hH_int]
    have hcongr : ∀ s ∈ Ioo (0 : ℝ) 1,
        s ^ (n - 1) • (∫ θ : sphere (0 : E) 1, H (s • (θ : E))
          ∂(MeasureTheory.volume : Measure E).toSphere) = s ^ (n + 1) * IH := by
      intro s hs
      have hpt : ∀ θ : sphere (0 : E) 1,
          H (s • (θ : E)) = s ^ 2 * (C.innerSupportFun (θ : E) * ⟪v, (θ : E)⟫) := fun θ ↦ by
        have hsm := C.innerSupportFun_smul_of_nonneg (θ : E) hs.1.le
        simp only [H, inner_smul_right, hsm]
        ring
      simp_rw [hpt]
      rw [integral_const_mul, smul_eq_mul, ← mul_assoc, ← pow_add,
        show n - 1 + 2 = n + 1 by omega]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_mul_const,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    have hn_add : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [hn_add, one_pow, zero_pow (by positivity), sub_zero]
  -- 3. Fubini + weighted chord FTC equates `∫_B wG = ∫_B H`
  have hwG_eq_H : (∫ y in ball (0 : E) 1, wG y) = ∫ y in ball (0 : E) 1, H y := by
    let Φ := TauCeti.orthogonalLineEquiv v hv
    have hmp : MeasurePreserving Φ (MeasureTheory.volume.prod MeasureTheory.volume)
        MeasureTheory.volume :=
      TauCeti.measurePreserving_orthogonalLineEquiv v hv
    let F : E → ℝ := fun y ↦ wG y - H y
    have hF_ball_int : IntegrableOn F (ball (0 : E) 1) MeasureTheory.volume :=
      hwG_int.sub hH_int
    let U : Set ((ℝ ∙ v)ᗮ × ℝ) := Φ ⁻¹' ball (0 : E) 1
    have hU_meas : MeasurableSet U := measurableSet_ball.preimage Φ.continuous.measurable
    have hFU_int : Integrable (U.indicator fun p : (ℝ ∙ v)ᗮ × ℝ ↦ F (Φ p))
        (MeasureTheory.volume.prod MeasureTheory.volume) := by
      rw [integrable_indicator_iff hU_meas]
      exact (hmp.integrableOn_comp_preimage Φ.toHomeomorph.measurableEmbedding).mpr hF_ball_int
    have hfubini : (∫ y in ball (0 : E) 1, F y) =
        ∫ z : (ℝ ∙ v)ᗮ, ∫ s : ℝ, U.indicator (fun p : (ℝ ∙ v)ᗮ × ℝ ↦ F (Φ p)) (z, s) := by
      rw [← hmp.setIntegral_preimage_emb Φ.toHomeomorph.measurableEmbedding F (ball (0 : E) 1),
        ← integral_indicator hU_meas, MeasureTheory.integral_prod _ hFU_int]
    have hae_diff_slice : ∀ᵐ z : (ℝ ∙ v)ᗮ ∂MeasureTheory.volume, ∀ᵐ s : ℝ ∂MeasureTheory.volume,
        DifferentiableAt ℝ C.innerSupportFun ((z : E) + s • v) := by
      have hae_prod :=
        hmp.quasiMeasurePreserving.ae (ae_differentiableAt_innerSupportFun C)
      filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with z hz
      filter_upwards [hz] with s hs
      simpa [Φ, TauCeti.orthogonalLineEquiv_apply] using hs
    have hae_zero : ∀ᵐ z : (ℝ ∙ v)ᗮ ∂MeasureTheory.volume,
        (∫ s : ℝ, U.indicator (fun p : (ℝ ∙ v)ᗮ × ℝ ↦ F (Φ p)) (z, s)) = 0 := by
      filter_upwards [hae_diff_slice] with z hz_ae
      by_cases hz : z ∈ ball (0 : (ℝ ∙ v)ᗮ) 1
      · exact weighted_chord_integral_eq_zero C hv hz hz_ae
      · have hz1 : 1 ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz
        have h0 : (fun s : ℝ ↦ U.indicator (fun p : (ℝ ∙ v)ᗮ × ℝ ↦ F (Φ p)) (z, s)) = 0 := by
          ext s
          have hnot : (z, s) ∉ U := by
            simp only [U, mem_preimage, mem_ball_zero_iff, Φ, TauCeti.orthogonalLineEquiv_apply,
              not_lt, ← one_le_sq_iff₀ (norm_nonneg _), TauCeti.norm_add_smul_sq v hv z s]
            have : 1 ≤ ‖z‖ ^ 2 := by nlinarith
            nlinarith [sq_nonneg s]
          simp [hnot]
        simp [h0]
    have hdiff_zero : (∫ y in ball (0 : E) 1, F y) = 0 := by
      rw [hfubini, integral_congr_ae hae_zero, integral_zero]
    rw [← sub_eq_zero, ← integral_sub hwG_int hH_int]
    exact hdiff_zero
  -- 4. Conclude `∫_B G = IH` and match normalization constants
  have hG_eq_IH : (∫ y in ball (0 : E) 1, G y) = IH := by
    have h1 : (1 / ((n : ℝ) + 2)) * (∫ y in ball (0 : E) 1, G y) = (1 / ((n : ℝ) + 2)) * IH := by
      rw [← hwG_polar, hwG_eq_H, hH_polar]
    exact mul_left_cancel₀ (one_div_ne_zero hn2_pos.ne') h1
  have hvol_pos : 0 < MeasureTheory.volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos
      (isOpen_ball.measure_ne_zero MeasureTheory.volume (Metric.nonempty_ball.2 zero_lt_one))
      (measure_ball_lt_top (x := (0 : E)) (r := 1)).ne
  have hInt_sph : Integrable
      (fun θ : sphere (0 : E) 1 ↦ C.innerSupportFun (θ : E) • (θ : E))
      (TauCeti.Probability.uniformSphereMeasure E) := by
    have hcont : Continuous fun θ : sphere (0 : E) 1 ↦ C.innerSupportFun (θ : E) • (θ : E) :=
      ((lipschitzWith_innerSupportFun C).continuous.comp continuous_subtype_val).smul
        continuous_subtype_val
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [steinerPoint_eq_inv_volume_smul_integral, inner_smul_right]
  change (MeasureTheory.volume.real (ball (0 : E) 1))⁻¹ *
      (innerSL ℝ v) (∫ y in ball (0 : E) 1, supportGrad C y) = _
  rw [← (innerSL ℝ v).integral_comp_comm (integrableOn_supportGrad_ball C)]
  change (MeasureTheory.volume.real (ball (0 : E) 1))⁻¹ * (∫ y in ball (0 : E) 1, G y) = _
  rw [hG_eq_IH, inner_smul_right]
  change _ = (n : ℝ) *
    (innerSL ℝ v) (∫ θ : sphere (0 : E) 1, C.innerSupportFun (θ : E) • (θ : E)
      ∂TauCeti.Probability.uniformSphereMeasure E)
  rw [← (innerSL ℝ v).integral_comp_comm hInt_sph]
  simp only [innerSL_apply_apply, inner_smul_right,
    TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ← MeasureTheory.measureReal_def, Measure.toSphere_real_apply_univ]
  change (MeasureTheory.volume.real (ball (0 : E) 1))⁻¹ * IH =
    (n : ℝ) * (((n : ℝ) * MeasureTheory.volume.real (ball (0 : E) 1))⁻¹ * IH)
  field_simp [hn_pos.ne', hvol_pos.ne']

/-- **Spherical support-function formula for the Steiner point**: for every convex body
$C \subseteq E$ in a finite-dimensional real inner product space,
$\mathrm{St}(C) = (\dim_{\mathbb{R}} E) \int_{S^{n-1}} \sigma_C(\theta)\,\theta\,d\sigma_{n-1}$. -/
theorem steinerPoint_eq_sphericalSupportAvg (C : ConvexBody E) :
    steinerPoint C =
      (Module.finrank ℝ E : ℝ) •
        ∫ θ : sphere (0 : E) 1, C.innerSupportFun (θ : E) • (θ : E)
          ∂TauCeti.Probability.uniformSphereMeasure E := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim _ _
  · refine ext_inner_left ℝ fun v ↦ ?_
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
      let u : E := ‖v‖⁻¹ • v
      have hu : ‖u‖ = 1 := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hv_lhs : ⟪v, steinerPoint C⟫ = ‖v‖ * ⟪u, steinerPoint C⟫ := by
        have hv_eq : v = ‖v‖ • u := by simp [u, smul_inv_smul₀ hnorm_pos.ne']
        conv_lhs => rw [hv_eq]
        exact real_inner_smul_left u (steinerPoint C) ‖v‖
      have hv_rhs : ⟪v, (Module.finrank ℝ E : ℝ) •
            ∫ θ : sphere (0 : E) 1, C.innerSupportFun (θ : E) • (θ : E)
              ∂TauCeti.Probability.uniformSphereMeasure E⟫ =
          ‖v‖ * ⟪u, (Module.finrank ℝ E : ℝ) •
            ∫ θ : sphere (0 : E) 1, C.innerSupportFun (θ : E) • (θ : E)
              ∂TauCeti.Probability.uniformSphereMeasure E⟫ := by
        have hv_eq : v = ‖v‖ • u := by simp [u, smul_inv_smul₀ hnorm_pos.ne']
        conv_lhs => rw [hv_eq]
        exact real_inner_smul_left u _ ‖v‖
      rw [hv_lhs, hv_rhs, inner_steinerPoint_eq_of_norm_eq_one C hu]

/-- **Conjecture 4.1 (first part — Steiner identity)** (`Orlicz-norms6-Revision2.tex:464–466`):
for every finite convex function $L : E \to \mathbb{R}$ and every $x \in E$, the spherical
directional-derivative average (4.1) coincides with the Steiner point of $\partial L(x)$. -/
theorem sphericalDirDerivAvg_eq_steinerPoint {L : E → ℝ} (hL : ConvexOn ℝ univ L) (x : E) :
    sphericalDirDerivAvg L x = steinerPoint (subdiffBody L hL x) := by
  rw [steinerPoint_eq_sphericalSupportAvg (subdiffBody L hL x), sphericalDirDerivAvg_def]
  have hsup : ∀ θ : E, (subdiffBody L hL x).innerSupportFun θ = dirDeriv L x θ := fun θ ↦ by
    rw [ConvexBody.innerSupportFun_def, coe_subdiffBody]
    exact (isGreatest_inner_subdiff_eq_dirDeriv hL x θ).csSup_eq
  simp_rw [hsup]

/-- **Conjecture 4.1 (first part — subdifferential membership)**
(`Orlicz-norms6-Revision2.tex:464–466`): for every finite convex function $L : E \to \mathbb{R}$ and
every $x \in E$, the spherical directional-derivative average (4.1) belongs to $\partial L(x)$. -/
theorem sphericalDirDerivAvg_mem_subdiff {L : E → ℝ} (hL : ConvexOn ℝ univ L) (x : E) :
    sphericalDirDerivAvg L x ∈ subdiff L x := by
  rw [sphericalDirDerivAvg_eq_steinerPoint hL x]
  exact steinerPoint_mem (subdiffBody L hL x)

/-- Borel measurability of $x \mapsto \mathtt{sphericalDirDerivAvg}\ L\ x$ for any finite convex
function $L : E \to \mathbb{R}$. -/
theorem measurable_sphericalDirDerivAvg {L : E → ℝ} (hL : ConvexOn ℝ univ L) :
    Measurable (sphericalDirDerivAvg L) := by
  have heq : sphericalDirDerivAvg L = fun x ↦ steinerPoint (subdiffBody L hL x) :=
    funext (sphericalDirDerivAvg_eq_steinerPoint hL)
  rw [heq]
  exact measurable_steinerPoint_subdiffBody hL

end SteinerSphericalIdentity

section Conjecture41SecondPartRefutation

private noncomputable def flipFirstLIE :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![-x 0, x 1]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp
  invFun x := WithLp.toLp 2 ![-x 0, x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

private noncomputable def flipSecondLIE :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0, -x 1]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp
  invFun x := WithLp.toLp 2 ![x 0, -x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

private noncomputable def swapCoordsLIE :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  invFun x := WithLp.toLp 2 ![x 1, x 0]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, add_comm]

private lemma unit_disc_sector_volume_ge :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let W : Set (EuclideanSpace ℝ (Fin 2)) := {y ∈ B | y 0 < y 1 ∧ 0 < y 1}
    (3 / 8 : ℝ) * MeasureTheory.volume.real B ≤ MeasureTheory.volume.real W := by
  intro B W
  have hB_open : IsOpen B := isOpen_ball
  let Q1 : Set (EuclideanSpace ℝ (Fin 2)) := {y ∈ B | 0 < y 0 ∧ 0 < y 1}
  let Q2 : Set (EuclideanSpace ℝ (Fin 2)) := {y ∈ B | y 0 < 0 ∧ 0 < y 1}
  let Q3 : Set (EuclideanSpace ℝ (Fin 2)) := {y ∈ B | y 0 < 0 ∧ y 1 < 0}
  let Q4 : Set (EuclideanSpace ℝ (Fin 2)) := {y ∈ B | 0 < y 0 ∧ y 1 < 0}
  let Q1h : Set (EuclideanSpace ℝ (Fin 2)) := {y ∈ B | 0 < y 0 ∧ y 0 < y 1}
  let Q1l : Set (EuclideanSpace ℝ (Fin 2)) := {y ∈ B | 0 < y 1 ∧ y 1 < y 0}
  have hQ1_open : IsOpen Q1 := hB_open.inter
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous))
  have hQ2_open : IsOpen Q2 := hB_open.inter
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous))
  have hQ3_open : IsOpen Q3 := hB_open.inter
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous continuous_const))
  have hQ4_open : IsOpen Q4 := hB_open.inter
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous continuous_const))
  have hQ1h_open : IsOpen Q1h := hB_open.inter
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous))
  have hQ1l_open : IsOpen Q1l := hB_open.inter
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
        (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous))
  have hker0 : MeasureTheory.volume
      (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap :
        Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
    refine Measure.addHaar_submodule MeasureTheory.volume _ fun htop ↦ ?_
    have hmem : WithLp.toLp 2 ![1, 0] ∈
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap := by
      rw [htop]; trivial
    simp at hmem
  have hker1 : MeasureTheory.volume
      (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap :
        Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
    refine Measure.addHaar_submodule MeasureTheory.volume _ fun htop ↦ ?_
    have hmem : WithLp.toLp 2 ![0, 1] ∈
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap := by
      rw [htop]; trivial
    simp at hmem
  have hker_diag : MeasureTheory.volume
      (LinearMap.ker ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap -
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap) :
        Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
    refine Measure.addHaar_submodule MeasureTheory.volume _ fun htop ↦ ?_
    have hmem : WithLp.toLp 2 ![1, 0] ∈
        LinearMap.ker ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap -
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap) := by
      rw [htop]; trivial
    simp at hmem
  have hQ2_eq : MeasureTheory.volume Q2 = MeasureTheory.volume Q1 := by
    have hpre : flipFirstLIE ⁻¹' Q1 = Q2 := by
      ext y
      have hn : ‖flipFirstLIE y‖ = ‖y‖ := flipFirstLIE.norm_map y
      simp only [mem_preimage, Q1, Q2, B, mem_ofPred_eq, mem_ball_zero_iff, hn]
      simp [flipFirstLIE]
    rw [← hpre,
      flipFirstLIE.measurePreserving.measure_preimage hQ1_open.measurableSet.nullMeasurableSet]
  have hQ4_eq : MeasureTheory.volume Q4 = MeasureTheory.volume Q1 := by
    have hpre : flipSecondLIE ⁻¹' Q1 = Q4 := by
      ext y
      have hn : ‖flipSecondLIE y‖ = ‖y‖ := flipSecondLIE.norm_map y
      simp only [mem_preimage, Q1, Q4, B, mem_ofPred_eq, mem_ball_zero_iff, hn]
      simp [flipSecondLIE]
    rw [← hpre,
      flipSecondLIE.measurePreserving.measure_preimage hQ1_open.measurableSet.nullMeasurableSet]
  have hQ3_eq : MeasureTheory.volume Q3 = MeasureTheory.volume Q2 := by
    have hpre : flipSecondLIE ⁻¹' Q2 = Q3 := by
      ext y
      have hn : ‖flipSecondLIE y‖ = ‖y‖ := flipSecondLIE.norm_map y
      simp only [mem_preimage, Q2, Q3, B, mem_ofPred_eq, mem_ball_zero_iff, hn]
      simp [flipSecondLIE]
    rw [← hpre,
      flipSecondLIE.measurePreserving.measure_preimage hQ2_open.measurableSet.nullMeasurableSet]
  have hB_le : MeasureTheory.volume B ≤
      MeasureTheory.volume (Q1 ∪ Q2 ∪ Q3 ∪ Q4) := by
    have hcov : B ⊆ ((Q1 ∪ Q2 ∪ Q3 ∪ Q4) ∪
        (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap : Set _)) ∪
        (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap : Set _) := by
      intro y hy
      rcases lt_trichotomy (y 0) 0 with hx_neg | hx_zero | hx_pos
      · rcases lt_trichotomy (y 1) 0 with hy_neg | hy_zero | hy_pos
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hy, hx_neg, hy_neg⟩)))
        · exact Or.inr (by simp [hy_zero])
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hy, hx_neg, hy_pos⟩))))
      · exact Or.inl (Or.inr (by simp [hx_zero]))
      · rcases lt_trichotomy (y 1) 0 with hy_neg | hy_zero | hy_pos
        · exact Or.inl (Or.inl (Or.inr ⟨hy, hx_pos, hy_neg⟩))
        · exact Or.inr (by simp [hy_zero])
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hy, hx_pos, hy_pos⟩))))
    calc MeasureTheory.volume B ≤ _ := measure_mono hcov
      _ ≤ (MeasureTheory.volume (Q1 ∪ Q2 ∪ Q3 ∪ Q4) + 0) + 0 := by
          refine (measure_union_le _ _).trans ?_
          rw [hker1]
          gcongr
          refine (measure_union_le _ _).trans ?_
          rw [hker0]
      _ = MeasureTheory.volume (Q1 ∪ Q2 ∪ Q3 ∪ Q4) := by simp
  have hB_union : MeasureTheory.volume (Q1 ∪ Q2 ∪ Q3 ∪ Q4) ≤
      4 * MeasureTheory.volume Q1 := by
    calc MeasureTheory.volume (Q1 ∪ Q2 ∪ Q3 ∪ Q4)
        ≤ MeasureTheory.volume (Q1 ∪ Q2 ∪ Q3) + MeasureTheory.volume Q4 := measure_union_le _ _
      _ ≤ (MeasureTheory.volume (Q1 ∪ Q2) + MeasureTheory.volume Q3) +
            MeasureTheory.volume Q4 := by gcongr; exact measure_union_le _ _
      _ ≤ ((MeasureTheory.volume Q1 + MeasureTheory.volume Q2) + MeasureTheory.volume Q3) +
            MeasureTheory.volume Q4 := by gcongr; exact measure_union_le _ _
      _ = 4 * MeasureTheory.volume Q1 := by
          rw [hQ3_eq, hQ2_eq, hQ4_eq]; ring
  have hQ1l_eq : MeasureTheory.volume Q1l = MeasureTheory.volume Q1h := by
    have hpre : swapCoordsLIE ⁻¹' Q1h = Q1l := by
      ext y
      have hn : ‖swapCoordsLIE y‖ = ‖y‖ := swapCoordsLIE.norm_map y
      simp only [mem_preimage, Q1h, Q1l, B, mem_ofPred_eq, mem_ball_zero_iff, hn]
      simp [swapCoordsLIE]
    rw [← hpre, swapCoordsLIE.measurePreserving.measure_preimage
      hQ1h_open.measurableSet.nullMeasurableSet]
  have hQ1_le : MeasureTheory.volume Q1 ≤ 2 * MeasureTheory.volume Q1h := by
    have hcov : Q1 ⊆ (Q1h ∪ Q1l) ∪
        (LinearMap.ker ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap -
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap) : Set _) := by
      rintro y ⟨hyB, hx0, hy0⟩
      rcases lt_trichotomy (y 0) (y 1) with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hyB, hx0, hlt⟩)
      · exact Or.inr (by simp [heq])
      · exact Or.inl (Or.inr ⟨hyB, hy0, hgt⟩)
    calc MeasureTheory.volume Q1 ≤ _ := measure_mono hcov
      _ ≤ MeasureTheory.volume (Q1h ∪ Q1l) + 0 := by
          refine (measure_union_le _ _).trans ?_
          rw [hker_diag]
      _ ≤ MeasureTheory.volume Q1h + MeasureTheory.volume Q1l := by
          rw [add_zero]; exact measure_union_le _ _
      _ = 2 * MeasureTheory.volume Q1h := by rw [hQ1l_eq, two_mul]
  have hdisj : Disjoint Q2 Q1h :=
    Set.disjoint_left.2 fun y hy2 hy1h ↦ (lt_irrefl (0 : ℝ)) (hy1h.2.1.trans hy2.2.1)
  have hsubW : Q2 ∪ Q1h ⊆ W := by
    rintro y (⟨hyB, hx0, hy0⟩ | ⟨hyB, hx0, hlt⟩)
    · exact ⟨hyB, hx0.trans hy0, hy0⟩
    · exact ⟨hyB, hlt, hx0.trans hlt⟩
  have hB_fin : MeasureTheory.volume B < ⊤ := measure_ball_lt_top
  have hW_fin : MeasureTheory.volume W < ⊤ :=
    (measure_mono (fun _ hy ↦ hy.1 : W ⊆ B)).trans_lt hB_fin
  have hQ1_fin : MeasureTheory.volume Q1 < ⊤ :=
    (measure_mono (fun _ hy ↦ hy.1 : Q1 ⊆ B)).trans_lt hB_fin
  have hQ1h_fin : MeasureTheory.volume Q1h < ⊤ :=
    (measure_mono (fun _ hy ↦ hy.1 : Q1h ⊆ B)).trans_lt hB_fin
  have hQ2_fin : MeasureTheory.volume Q2 < ⊤ :=
    (measure_mono (fun _ hy ↦ hy.1 : Q2 ⊆ B)).trans_lt hB_fin
  have hB_r : MeasureTheory.volume.real B ≤ 4 * MeasureTheory.volume.real Q1 := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hQ1_fin.ne)
      (hB_le.trans hB_union)
    simpa [MeasureTheory.measureReal_def, ENNReal.toReal_mul] using h
  have hQ1_r : MeasureTheory.volume.real Q1 ≤ 2 * MeasureTheory.volume.real Q1h := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hQ1h_fin.ne) hQ1_le
    simpa [MeasureTheory.measureReal_def, ENNReal.toReal_mul] using h
  have hQ2_r : MeasureTheory.volume.real Q2 = MeasureTheory.volume.real Q1 := by
    simp [MeasureTheory.measureReal_def, hQ2_eq]
  have hW_r : MeasureTheory.volume.real Q2 + MeasureTheory.volume.real Q1h ≤
      MeasureTheory.volume.real W := by
    have hu : MeasureTheory.volume (Q2 ∪ Q1h) =
        MeasureTheory.volume Q2 + MeasureTheory.volume Q1h :=
      measure_union hdisj hQ1h_open.measurableSet
    have h := ENNReal.toReal_mono hW_fin.ne (measure_mono hsubW)
    rw [hu, ENNReal.toReal_add hQ2_fin.ne hQ1h_fin.ne] at h
    simpa [MeasureTheory.measureReal_def] using h
  linarith

/-- **Counterexample to the second part of Conjecture 4.1**
(`Orlicz-norms6-Revision2.tex:464–466`): for $L(x) = \max(0, \max(x_0, 2 x_1))$ on
$\mathbb{R}^2$ at $x = 0$, $L$ is convex,
$\partial L(0) = \{z \in \mathbb{R}^2 \mid z_0 \ge 0,\ z_1 \ge 0,\ z_0 + z_1 / 2 \le 1\}$ has
positive 2D Lebesgue area $1$ with Lebesgue barycenter (3.1) equal to $(1 / 3, 2 / 3)$, whereas the
spherical directional-derivative average (4.1) satisfies $y_{(4.1)}(0)_1 \ge 3 / 4 > 2 / 3$ and
hence $y_{(4.1)}(0) \neq y_{(3.1)}(0)$. -/
theorem conjecture_4_1_second_part_counterexample :
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ max 0 (max (x 0) (2 * x 1))
    ConvexOn ℝ univ L ∧
      0 < MeasureTheory.volume (subdiff L 0) ∧
      subdiffBarycenter L 0 = WithLp.toLp 2 ![1 / 3, 2 / 3] ∧
      (⨍ z in subdiff L 0, z ∂MeasureTheory.volume) = WithLp.toLp 2 ![1 / 3, 2 / 3] ∧
      3 / 4 ≤ (sphericalDirDerivAvg L 0) 1 ∧
      sphericalDirDerivAvg L 0 ≠ subdiffBarycenter L 0 ∧
      sphericalDirDerivAvg L 0 ≠ ⨍ z in subdiff L 0, z ∂MeasureTheory.volume := by
  intro L
  have hL : ConvexOn ℝ univ L := by
    have h2 : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 1) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap.convexOn convex_univ).smul
        zero_le_two
    exact (convexOn_const 0 convex_univ).sup
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap.convexOn convex_univ).sup h2)
  have hsub : subdiff L 0 =
      {z : EuclideanSpace ℝ (Fin 2) |
        0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 2 * (1 - z 0)} := by
    ext z
    rw [mem_subdiff_iff]
    have hL0 : L 0 = 0 := by simp [L]
    constructor
    · intro hz
      have h1 := hz (WithLp.toLp 2 ![-1, 0])
      have h2 := hz (WithLp.toLp 2 ![0, -1])
      have h3 := hz (WithLp.toLp 2 ![1, 1 / 2])
      simp only [hL0, zero_add, sub_zero, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial, L, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h1 h2 h3
      have hz0 : 0 ≤ z 0 := by norm_num at h1; linarith
      have hz1 : 0 ≤ z 1 := by norm_num at h2; linarith
      have hz_sum : z 0 + z 1 / 2 ≤ 1 := by norm_num at h3; linarith
      exact ⟨hz0, by linarith, hz1, by linarith⟩
    · rintro ⟨hz0, hz0_le, hz1, hz1_le⟩ x
      simp only [hL0, zero_add, sub_zero, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial]
      set M : ℝ := L x
      have hM0 : 0 ≤ M := le_max_left 0 _
      have hx0 : x 0 ≤ M := (le_max_left _ _).trans (le_max_right 0 _)
      have hx1 : 2 * x 1 ≤ M := (le_max_right _ _).trans (le_max_right 0 _)
      nlinarith
  obtain ⟨hvol_real, hint0, hint1⟩ := planar_ordinate_volume_and_integrals
    (g := fun t ↦ 2 * (1 - t)) (by fun_prop) (fun t ht ↦ by linarith [ht.2])
  rw [← hsub] at hvol_real hint0 hint1
  have hvol_eval : (∫ t in (0 : ℝ)..1, 2 * (1 - t)) = 1 := by
    have hc : (∫ t in (0 : ℝ)..1, 2 * (1 - t)) =
        (∫ _ in (0 : ℝ)..1, (2 : ℝ)) - 2 * ∫ t in (0 : ℝ)..1, t := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun t : ℝ ↦ 2 * t).intervalIntegrable 0 1)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hc, intervalIntegral.integral_const, integral_id]
    norm_num
  have hint0_eval : (∫ t in (0 : ℝ)..1, t * (2 * (1 - t))) = 1 / 3 := by
    have hc : (∫ t in (0 : ℝ)..1, t * (2 * (1 - t))) =
        2 * (∫ t in (0 : ℝ)..1, t) - 2 * ∫ t in (0 : ℝ)..1, t ^ 2 := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun t : ℝ ↦ 2 * t).intervalIntegrable 0 1)
          ((by fun_prop : Continuous fun t : ℝ ↦ 2 * t ^ 2).intervalIntegrable 0 1)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hc, integral_id, integral_pow]
    norm_num
  have hint1_eval : (∫ t in (0 : ℝ)..1, (2 * (1 - t)) ^ 2 / 2) = 2 / 3 := by
    have hc : (∫ t in (0 : ℝ)..1, (2 * (1 - t)) ^ 2 / 2) =
        ((∫ _ in (0 : ℝ)..1, (2 : ℝ)) - 4 * ∫ t in (0 : ℝ)..1, t) +
          2 * ∫ t in (0 : ℝ)..1, t ^ 2 := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun t : ℝ ↦ 4 * t).intervalIntegrable 0 1),
        ← intervalIntegral.integral_add
          ((by fun_prop : Continuous fun t : ℝ ↦ 2 - 4 * t).intervalIntegrable 0 1)
          ((by fun_prop : Continuous fun t : ℝ ↦ 2 * t ^ 2).intervalIntegrable 0 1)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hc, intervalIntegral.integral_const, integral_id, integral_pow]
    norm_num
  rw [hvol_eval] at hvol_real
  rw [hint0_eval] at hint0
  rw [hint1_eval] at hint1
  have hvol_pos : 0 < MeasureTheory.volume (subdiff L 0) := by
    by_contra h0
    have hvr0 : MeasureTheory.volume.real (subdiff L 0) = 0 := by
      simp [MeasureTheory.measureReal_def, nonpos_iff_eq_zero.1 (not_lt.1 h0)]
    linarith
  have havg_eq : (⨍ z in subdiff L 0, z ∂MeasureTheory.volume) =
      WithLp.toLp 2 ![1 / 3, 2 / 3] := by
    have hfin : MeasureTheory.volume (subdiff L 0) < ⊤ :=
      (subdiff_isCompact hL 0).isBounded.measure_lt_top
    have _ : IsFiniteMeasure (MeasureTheory.volume.restrict (subdiff L 0)) := ⟨by simp [hfin]⟩
    obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.1 (subdiff_isCompact hL 0).isBounded
    have hint_id : IntegrableOn (fun z ↦ z) (subdiff L 0) MeasureTheory.volume := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable B₀ ?_
      rw [ae_restrict_iff' (subdiff_isClosed L 0).measurableSet]
      exact Filter.Eventually.of_forall fun z hz ↦ hB₀ z hz
    rw [MeasureTheory.average_eq, MeasureTheory.measureReal_restrict_apply_univ, hvol_real,
      inv_one, one_smul]
    ext i
    fin_cases i
    · have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_comm hint_id
      exact hp.symm.trans hint0
    · have hp := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integral_comp_comm hint_id
      exact hp.symm.trans hint1
  have hbary_eq : subdiffBarycenter L 0 = WithLp.toLp 2 ![1 / 3, 2 / 3] := by
    rw [subdiffBarycenter_eq_average_volume_of_volume_pos hvol_pos, havg_eq]
  -- Lower bound `(sphericalDirDerivAvg L 0) 1 ≥ 3 / 4` via the Steiner ball average
  have hsph_ge : 3 / 4 ≤ (sphericalDirDerivAvg L 0) 1 := by
    rw [sphericalDirDerivAvg_eq_steinerPoint hL 0]
    set C₀ : ConvexBody (EuclideanSpace ℝ (Fin 2)) := subdiffBody L hL 0
    set B : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    have hB_open : IsOpen B := isOpen_ball
    set W : Set (EuclideanSpace ℝ (Fin 2)) := {y ∈ B | y 0 < y 1 ∧ 0 < y 1}
    have hW_meas : MeasurableSet W :=
      (hB_open.inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
          (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).inter
          (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous))).measurableSet
    have hW_sub : W ⊆ B := fun _ hy ↦ hy.1
    have hgrad_W : ∀ y ∈ W, (supportGrad C₀ y) 1 = 2 := by
      intro y hy
      let UW : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 < z 1 ∧ 0 < z 1}
      have hUW_open : IsOpen UW :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
          (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).inter
          (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
      have hev : C₀.innerSupportFun =ᶠ[𝓝 y]
          fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪WithLp.toLp 2 ![0, 2], z⟫ := by
        filter_upwards [hUW_open.mem_nhds hy.2] with z ⟨hz_lt, hz_pos⟩
        have hpt_mem : WithLp.toLp 2 ![0, 2] ∈ (C₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [coe_subdiffBody, hsub]
          simp
        have hge : ⟪WithLp.toLp 2 ![0, 2], z⟫ ≤ C₀.innerSupportFun z :=
          C₀.inner_le_innerSupportFun z hpt_mem
        have hle : C₀.innerSupportFun z ≤ ⟪WithLp.toLp 2 ![0, 2], z⟫ := by
          refine C₀.innerSupportFun_le_iff.2 fun u hu ↦ ?_
          rw [mem_subdiffBody_iff, hsub] at hu
          rcases hu with ⟨hu0, _, hu1, hu1_le⟩
          simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          nlinarith
        exact le_antisymm hle hge
      have hfd : fderiv ℝ C₀.innerSupportFun y =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![0, 2]) := by
        rw [hev.fderiv_eq]
        change fderiv ℝ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          (WithLp.toLp 2 ![0, 2])) y = _
        exact ContinuousLinearMap.fderiv _
      have hsg : supportGrad C₀ y = WithLp.toLp 2 ![0, 2] := by
        rw [supportGrad_eq_toDual_symm_fderiv, hfd,
          LinearIsometryEquiv.symm_apply_apply]
      simp [hsg]
    have hae_nonneg : ∀ᵐ y ∂MeasureTheory.volume.restrict B, 0 ≤ (supportGrad C₀ y) 1 := by
      refine ae_restrict_of_ae ?_
      filter_upwards [ae_supportGrad_mem C₀] with y hy
      rw [coe_subdiffBody, hsub] at hy
      exact hy.2.2.1
    have hg1_int : IntegrableOn (fun y ↦ (supportGrad C₀ y) 1) B MeasureTheory.volume :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integrable_comp (integrableOn_supportGrad_ball C₀)
    have hint_ge : 2 * MeasureTheory.volume.real W ≤
        ∫ y in B, (supportGrad C₀ y) 1 ∂MeasureTheory.volume := by
      have hind_le : ∀ᵐ y ∂MeasureTheory.volume.restrict B,
          W.indicator (fun _ ↦ (2 : ℝ)) y ≤ (supportGrad C₀ y) 1 := by
        filter_upwards [hae_nonneg] with y hy0
        by_cases hyW : y ∈ W
        · rw [indicator_of_mem hyW, hgrad_W y hyW]
        · rw [indicator_of_notMem hyW]; exact hy0
      have hind_int : IntegrableOn (W.indicator fun _ ↦ (2 : ℝ)) B MeasureTheory.volume := by
        have hW_lt : MeasureTheory.volume W < ⊤ :=
          (measure_mono hW_sub).trans_lt measure_ball_lt_top
        exact ((integrableOn_const hW_lt.ne).integrable_indicator hW_meas).integrableOn
      have hmono := integral_mono_ae hind_int hg1_int hind_le
      have heval_ind : (∫ y in B, W.indicator (fun _ ↦ (2 : ℝ)) y ∂MeasureTheory.volume) =
          2 * MeasureTheory.volume.real W := by
        rw [setIntegral_indicator hW_meas, inter_eq_right.2 hW_sub, setIntegral_const,
          smul_eq_mul, mul_comm]
      linarith
    have hB_pos : 0 < MeasureTheory.volume.real B :=
      ENNReal.toReal_pos
        (isOpen_ball.measure_ne_zero MeasureTheory.volume (Metric.nonempty_ball.2 zero_lt_one))
        (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)).ne
    have hW_vol : (3 / 8 : ℝ) * MeasureTheory.volume.real B ≤ MeasureTheory.volume.real W :=
      unit_disc_sector_volume_ge
    rw [steinerPoint_eq_inv_volume_smul_integral]
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integral_comp_comm
      (integrableOn_supportGrad_ball C₀)
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hp' : ((∫ y in B, supportGrad C₀ y) : EuclideanSpace ℝ (Fin 2)) 1 =
        ∫ y in B, (supportGrad C₀ y) 1 := hp.symm
    rw [hp']
    rw [le_inv_mul_iff₀ hB_pos]
    linarith
  have hne_bary : sphericalDirDerivAvg L 0 ≠ subdiffBarycenter L 0 := by
    intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    rw [hbary_eq] at h1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith
  have hne_avg : sphericalDirDerivAvg L 0 ≠ ⨍ z in subdiff L 0, z ∂MeasureTheory.volume := by
    rwa [← subdiffBarycenter_eq_average_volume_of_volume_pos hvol_pos]
  exact ⟨hL, hvol_pos, hbary_eq, havg_eq, hsph_ge, hne_bary, hne_avg⟩

/-- **Refutation of the second clause of Conjecture 4.1**
(`Orlicz-norms6-Revision2.tex:464–466`): in dimension $n = 2$, the spherical directional-derivative
average (4.1) is not identically equal to the subdifferential Lebesgue barycenter (3.1) for all
finite convex functions $L : \mathbb{R}^2 \to \mathbb{R}$. -/
theorem not_forall_sphericalDirDerivAvg_eq_subdiffBarycenter :
    ¬ ∀ (L : EuclideanSpace ℝ (Fin 2) → ℝ), ConvexOn ℝ univ L →
        ∀ x : EuclideanSpace ℝ (Fin 2), sphericalDirDerivAvg L x = subdiffBarycenter L x := by
  intro hall
  obtain ⟨hL, -, -, -, -, hne, -⟩ := conjecture_4_1_second_part_counterexample
  exact hne (hall _ hL 0)

end Conjecture41SecondPartRefutation

/-! ### 3. Ball-Averaged Gradients, Proposition 4.2, and Remark 4.3 (Eqs. (4.2)–(4.4)) -/

section BallAvg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Ball-averaged gradient** (eq. (4.2)):
$T_\varepsilon(x) = \frac{1}{|B(x, \varepsilon)|} \int_{B(x, \varepsilon)} \nabla L(z)\,dz$. -/
@[expose] noncomputable def ballAvgGrad (L : E → ℝ) (ε : ℝ) (x : E) : E :=
  ⨍ z in ball x ε, gradient L z ∂MeasureTheory.volume

/-- Definitional unfolding of `ballAvgGrad`. -/
lemma ballAvgGrad_def (L : E → ℝ) (ε : ℝ) (x : E) :
    ballAvgGrad L ε x = ⨍ z in ball x ε, gradient L z ∂MeasureTheory.volume :=
  rfl

private lemma measurable_gradient (L : E → ℝ) : Measurable (gradient L) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ L)

private lemma integrableOn_gradient_ball {L : E → ℝ} (hL : ConvexOn ℝ univ L)
    (x : E) (ε : ℝ) :
    IntegrableOn (gradient L) (ball x ε) MeasureTheory.volume := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_gradient_closedBall hL x (max ε 0)
  have hfin : MeasureTheory.volume (ball x ε) < ⊤ := measure_ball_lt_top
  have _ : IsFiniteMeasure (MeasureTheory.volume.restrict (ball x ε)) := ⟨by simp [hfin]⟩
  refine Integrable.of_bound (measurable_gradient L).aestronglyMeasurable C ?_
  rw [ae_restrict_iff' measurableSet_ball]
  refine Filter.Eventually.of_forall fun z hz ↦ hC z ?_
  rw [mem_ball] at hz
  rw [mem_closedBall]
  exact hz.le.trans (le_max_left ε 0)

/-- **Continuity of $x \mapsto T_\varepsilon(x)$** (line 496): for every fixed $\varepsilon > 0$
and convex $L : E \to \mathbb{R}$, the ball-averaged gradient $T_\varepsilon(x)$ is continuous on
$E$. -/
theorem continuous_ballAvgGrad {L : E → ℝ} (hL : ConvexOn ℝ univ L) {ε : ℝ} (hε : 0 < ε) :
    Continuous (ballAvgGrad L ε) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨C, hC0, hC⟩ := exists_bound_gradient_closedBall hL x₀ (ε + 1)
  have hvol_eq : ∀ x : E, MeasureTheory.volume.real (ball x ε) =
      MeasureTheory.volume.real (ball x₀ ε) := fun x ↦ by
    simp [MeasureTheory.measureReal_def, MeasureTheory.Measure.addHaar_ball_center]
  have hrewrite : ∀ x : E, ballAvgGrad L ε x =
      (MeasureTheory.volume.real (ball x₀ ε))⁻¹ •
        ∫ z : E, (ball x ε).indicator (gradient L) z ∂MeasureTheory.volume := by
    intro x
    rw [ballAvgGrad_def, MeasureTheory.average_eq, MeasureTheory.measureReal_restrict_apply_univ,
      hvol_eq, integral_indicator measurableSet_ball]
  rw [show ballAvgGrad L ε = fun x ↦
      (MeasureTheory.volume.real (ball x₀ ε))⁻¹ •
        ∫ z : E, (ball x ε).indicator (gradient L) z ∂MeasureTheory.volume from funext hrewrite]
  refine ContinuousAt.const_smul ?_ _
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ (closedBall x₀ (ε + 1)).indicator (fun _ ↦ C) z) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact ((measurable_gradient L).indicator measurableSet_ball).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    refine Filter.Eventually.of_forall fun z ↦ ?_
    by_cases hz : z ∈ ball x ε
    · have hz₀ : z ∈ closedBall x₀ (ε + 1) := by
        rw [mem_ball] at hx hz
        rw [mem_closedBall]
        linarith [dist_triangle z x x₀]
      rw [indicator_of_mem hz, indicator_of_mem hz₀]
      exact hC z hz₀
    · rw [indicator_of_notMem hz, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ hC0) z
  · exact (integrableOn_const
      (hs := (measure_closedBall_lt_top (x := x₀) (r := ε + 1)).ne)
      (hC := eNorm_ne_top)).integrable_indicator measurableSet_closedBall
  · have hsphere_null : MeasureTheory.volume (sphere x₀ ε) = 0 := by
      by_cases hE : Nontrivial E
      · exact MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume x₀ ε
      · rw [not_nontrivial_iff_subsingleton] at hE
        have hemp : sphere x₀ ε = ∅ := by
          ext z
          have hz0 : z = x₀ := Subsingleton.elim z x₀
          simp [hz0, hε.ne]
        simp [hemp]
    have hae_not_sph : ∀ᵐ z ∂MeasureTheory.volume, z ∉ sphere x₀ ε := by
      simp only [ae_iff, not_not]
      exact hsphere_null
    filter_upwards [hae_not_sph] with z hz_not_sph
    by_cases hz_in : z ∈ ball x₀ ε
    · rw [indicator_of_mem hz_in]
      have hopen : IsOpen (ball z ε) := isOpen_ball
      have hx₀_mem : x₀ ∈ ball z ε := by
        rw [mem_ball, dist_comm]
        exact hz_in
      have hev : ∀ᶠ x in 𝓝 x₀, (ball x ε).indicator (gradient L) z = gradient L z := by
        filter_upwards [hopen.mem_nhds hx₀_mem] with x hx
        have hmem : z ∈ ball x ε := by
          rw [mem_ball] at hx ⊢
          rwa [dist_comm]
        exact indicator_of_mem hmem (gradient L)
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · rw [indicator_of_notMem hz_in]
      have hdist_gt : ε < dist z x₀ := by
        rw [mem_ball] at hz_in
        rw [mem_sphere] at hz_not_sph
        exact lt_of_le_of_ne (not_lt.1 hz_in) (Ne.symm hz_not_sph)
      have hopen : IsOpen (closedBall z ε)ᶜ := isClosed_closedBall.isOpen_compl
      have hx₀_mem : x₀ ∈ (closedBall z ε)ᶜ := by
        rw [mem_compl_iff, mem_closedBall, dist_comm]
        exact not_le.2 hdist_gt
      have hev : ∀ᶠ x in 𝓝 x₀, (ball x ε).indicator (gradient L) z = 0 := by
        filter_upwards [hopen.mem_nhds hx₀_mem] with x hx
        have hnot : z ∉ ball x ε := by
          rw [mem_compl_iff, mem_closedBall, dist_comm, not_le] at hx
          rw [mem_ball, not_lt]
          exact hx.le
        exact indicator_of_notMem hnot (gradient L)
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Proposition 4.2** (`Orlicz-norms6-Revision2.tex:486–540`): suppose that for every $x \in E$,
the ball-averaged gradients $T_\varepsilon(x)$ converge to $y(x)$ as $\varepsilon \to 0^+$. Then
$y : E \to E$ is Borel measurable and $y(x) \in \partial L(x)$ for every $x \in E$. -/
theorem prop_4_2_measurable_and_mem_subdiff {L : E → ℝ} (hL : ConvexOn ℝ univ L) {y : E → E}
    (hlim : ∀ x : E, Tendsto (fun ε ↦ ballAvgGrad L ε x) (𝓝[>] 0) (𝓝 (y x))) :
    Measurable y ∧ ∀ x : E, y x ∈ subdiff L x := by
  refine ⟨?_, ?_⟩
  · have hseq_tendsto : Tendsto (fun k : ℕ ↦ ballAvgGrad L ((1 : ℝ) / ((k : ℝ) + 1)))
        atTop (𝓝 y) := by
      rw [tendsto_pi_nhds]
      intro x
      have hε : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun k ↦ div_pos zero_lt_one (by positivity)⟩
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact (hlim x).comp hε
    exact measurable_of_tendsto_metrizable
      (fun k ↦ (continuous_ballAvgGrad hL
        (div_pos zero_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 1))).measurable)
      hseq_tendsto
  · intro x
    rw [(subdiff_isClosed L x).mem_iff_infDist_zero (subdiff_nonempty hL x)]
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) Metric.infDist_nonneg
    rw [zero_add]
    obtain ⟨η, hη, hη_sub⟩ := hausdorffUpperSemicontinuous_subdiff hL δ hδ x
    let Cδ : ConvexBody E := subdiffBody L hL x + ConvexBody.closedBall (0 : E) δ hδ.le
    have hthick_sub : Metric.thickening δ (subdiff L x) ⊆ (Cδ : Set E) := by
      intro w hw
      rw [Metric.mem_thickening_iff] at hw
      obtain ⟨u, hu, hwu⟩ := hw
      rw [ConvexBody.coe_add, ConvexBody.coe_closedBall, Set.mem_add]
      refine ⟨u, hu, w - u, ?_, add_sub_cancel u w⟩
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact hwu.le
    have havg_mem : ∀ ε ∈ Ioo (0 : ℝ) η, ballAvgGrad L ε x ∈ (Cδ : Set E) := by
      intro ε hε
      refine Cδ.convex.set_average_mem Cδ.isClosed
        (isOpen_ball.measure_ne_zero MeasureTheory.volume (Metric.nonempty_ball.2 hε.1))
        (measure_ball_lt_top (x := x) (r := ε)).ne ?_
        (integrableOn_gradient_ball hL x ε)
      rw [ae_restrict_iff' measurableSet_ball]
      filter_upwards [ae_differentiableAt_of_convexOn hL] with z hzd hz_ball
      have hgrad_mem : gradient L z ∈ subdiff L z :=
        gradient_mem_subdiff_of_differentiableAt hL hzd
      rw [mem_ball] at hz_ball
      exact hthick_sub (hη_sub z (hz_ball.trans hε.2) hgrad_mem)
    have hy_mem_Cδ : y x ∈ (Cδ : Set E) :=
      Cδ.isClosed.mem_of_tendsto (hlim x) (Filter.eventually_of_mem (Ioo_mem_nhdsGT hη) havg_mem)
    rw [ConvexBody.coe_add, ConvexBody.coe_closedBall, Set.mem_add] at hy_mem_Cδ
    obtain ⟨u, hu, v, hv, huv⟩ := hy_mem_Cδ
    rw [mem_closedBall, dist_zero_right] at hv
    calc Metric.infDist (y x) (subdiff L x) ≤ dist (y x) u := Metric.infDist_le_dist_of_mem hu
      _ = ‖y x - u‖ := dist_eq_norm _ _
      _ = ‖v‖ := by rw [← huv, add_sub_cancel_left]
      _ ≤ δ := hv

/-- **Remark 4.3** (`Orlicz-norms6-Revision2.tex:543–548`): for a finite convex function
$L : E \to \mathbb{R}$ on a finite-dimensional real inner product space,
$\varepsilon > 0$, and $x \in E$, the ball-averaged gradient (4.2) equals the spherical average of
ball-integrated directional derivatives:
$T_\varepsilon(x) = \frac{n}{|B(x,\varepsilon)|} \int_{S^{n-1}}
\left(\int_{B(x,\varepsilon)} L'(z,\theta)\,dz\right) \theta\,d\sigma_{n-1}(\theta)$. -/
theorem ballAvgGrad_eq_sphericalIntegral {L : E → ℝ} (hL : ConvexOn ℝ univ L)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    ballAvgGrad L ε x =
      ((Module.finrank ℝ E : ℝ) / MeasureTheory.volume.real (Metric.ball x ε)) •
        ∫ θ : Metric.sphere (0 : E) 1,
          (∫ z in Metric.ball x ε, dirDeriv L z (θ : E) ∂MeasureTheory.volume) • (θ : E)
            ∂TauCeti.Probability.uniformSphereMeasure E := by
  let μ : Measure E := MeasureTheory.volume.restrict (Metric.ball x ε)
  let σ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  have hμ_fin : MeasureTheory.volume (Metric.ball x ε) < ⊤ := measure_ball_lt_top
  have _ : IsFiniteMeasure μ := ⟨by simp [μ, hμ_fin]⟩
  let F : E → Metric.sphere (0 : E) 1 → E := fun z θ ↦ dirDeriv L z (θ : E) • (θ : E)
  have hcontL : Continuous L := continuous_of_convexOn_univ hL
  let g : ℕ → E × Metric.sphere (0 : E) 1 → ℝ := fun k p ↦
    ((k : ℝ) + 1) * (L (p.1 + ((k : ℝ) + 1)⁻¹ • (p.2 : E)) - L p.1)
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦ by
    refine (continuous_const.mul ((hcontL.comp ?_).sub (hcontL.comp continuous_fst))).measurable
    exact continuous_fst.add (continuous_const.smul (continuous_subtype_val.comp continuous_snd))
  have hg_tend : Tendsto g atTop (𝓝 fun p : E × Metric.sphere (0 : E) 1 ↦
      dirDeriv L p.1 (p.2 : E)) := by
    rw [tendsto_pi_nhds]
    intro p
    have ht_seq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun k ↦ inv_pos.2 (by positivity)⟩
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hdir_lim : Tendsto (fun t : ℝ ↦ (L (p.1 + t • (p.2 : E)) - L p.1) / t) (𝓝[>] 0)
        (𝓝 (dirDeriv L p.1 (p.2 : E))) := by
      rw [dirDeriv_def, TauCeti.rightDirDeriv_eq_rightDirDerivOn_univ]
      exact TauCeti.tendsto_rightDirDerivOn hL (mem_univ p.1)
        ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩
    refine (hdir_lim.comp ht_seq).congr fun k ↦ ?_
    simp [g, div_inv_eq_mul, mul_comm]
  have hdir_meas : Measurable (fun p : E × Metric.sphere (0 : E) 1 ↦ dirDeriv L p.1 (p.2 : E)) :=
    measurable_of_tendsto_metrizable hg_meas hg_tend
  have hF_meas : Measurable (Function.uncurry F) :=
    hdir_meas.smul (continuous_subtype_val.comp continuous_snd).measurable
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_convexOn hL x (ε + 1)
  have hF_bound : ∀ p : E × Metric.sphere (0 : E) 1, p.1 ∈ Metric.ball x ε →
      ‖Function.uncurry F p‖ ≤ (K : ℝ) := by
    rintro ⟨z, θ⟩ hz
    have hθ1 : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
    have hz_cb : z ∈ closedBall x (ε + 1) := by
      rw [mem_ball] at hz
      rw [mem_closedBall]
      linarith
    have hzp_cb : z + (θ : E) ∈ closedBall x (ε + 1) := by
      rw [mem_closedBall]
      calc dist (z + (θ : E)) x ≤ dist (z + (θ : E)) z + dist z x := dist_triangle _ _ _
        _ = ‖(θ : E)‖ + dist z x := by simp [dist_eq_norm]
        _ ≤ 1 + ε := by linarith [mem_ball.1 hz]
        _ = ε + 1 := by ring
    have hzm_cb : z - (θ : E) ∈ closedBall x (ε + 1) := by
      rw [mem_closedBall]
      calc dist (z - (θ : E)) x ≤ dist (z - (θ : E)) z + dist z x := dist_triangle _ _ _
        _ = ‖-(θ : E)‖ + dist z x := by simp [dist_eq_norm, sub_eq_add_neg]
        _ ≤ 1 + ε := by rw [norm_neg, hθ1]; linarith [mem_ball.1 hz]
        _ = ε + 1 := by ring
    obtain ⟨y, hy, hy_eq⟩ := (isGreatest_inner_subdiff_eq_dirDeriv hL z (θ : E)).1
    change ⟪y, (θ : E)⟫ = dirDeriv L z (θ : E) at hy_eq
    have hle_pos : dirDeriv L z (θ : E) ≤ (K : ℝ) := by
      have hsub := (mem_subdiff_iff.1 hy) (z + (θ : E))
      have hlip := hK.dist_le_mul (z + (θ : E)) hzp_cb z hz_cb
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, hθ1, mul_one] at hlip
      rw [add_sub_cancel_left, real_inner_comm, hy_eq] at hsub
      exact (show dirDeriv L z (θ : E) ≤ L (z + (θ : E)) - L z by linarith).trans
        ((le_abs_self _).trans hlip)
    have hle_neg : -(K : ℝ) ≤ dirDeriv L z (θ : E) := by
      have hsub := (mem_subdiff_iff.1 hy) (z - (θ : E))
      have hlip := hK.dist_le_mul (z - (θ : E)) hzm_cb z hz_cb
      rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg, hθ1, mul_one] at hlip
      rw [sub_sub_cancel_left, inner_neg_left, real_inner_comm, hy_eq] at hsub
      linarith [le_abs_self (L (z - (θ : E)) - L z)]
    have habs : |dirDeriv L z (θ : E)| ≤ (K : ℝ) := abs_le.2 ⟨hle_neg, hle_pos⟩
    simpa [Function.uncurry, F, norm_smul, Real.norm_eq_abs, hθ1, mul_one] using habs
  have hF_int : Integrable (Function.uncurry F) (μ.prod σ) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable (K : ℝ) ?_
    have hae : ∀ᵐ p ∂(μ.prod σ), p.1 ∈ Metric.ball x ε :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_ball)
    exact hae.mono fun p hp ↦ hF_bound p hp
  have hgrad_eq : (∫ z in Metric.ball x ε, gradient L z ∂MeasureTheory.volume) =
      (Module.finrank ℝ E : ℝ) •
        ∫ z in Metric.ball x ε,
          (∫ θ : Metric.sphere (0 : E) 1, F z θ ∂σ) ∂MeasureTheory.volume := by
    have hae : ∀ᵐ z ∂μ,
        gradient L z = (Module.finrank ℝ E : ℝ) • ∫ θ : Metric.sphere (0 : E) 1, F z θ ∂σ := by
      refine ae_restrict_of_ae ?_
      filter_upwards [ae_differentiableAt_of_convexOn hL] with z hzd
      rw [← sphericalDirDerivAvg_eq_gradient_of_differentiableAt hL hzd, sphericalDirDerivAvg_def]
    calc (∫ z in Metric.ball x ε, gradient L z ∂MeasureTheory.volume)
        = ∫ z in Metric.ball x ε,
            (Module.finrank ℝ E : ℝ) • ∫ θ : Metric.sphere (0 : E) 1, F z θ ∂σ
              ∂MeasureTheory.volume := integral_congr_ae hae
      _ = (Module.finrank ℝ E : ℝ) •
            ∫ z in Metric.ball x ε,
              (∫ θ : Metric.sphere (0 : E) 1, F z θ ∂σ) ∂MeasureTheory.volume :=
          MeasureTheory.integral_smul _ _
  have hswap : (∫ z in Metric.ball x ε,
        (∫ θ : Metric.sphere (0 : E) 1, F z θ ∂σ) ∂MeasureTheory.volume) =
      ∫ θ : Metric.sphere (0 : E) 1,
        (∫ z in Metric.ball x ε, dirDeriv L z (θ : E) ∂MeasureTheory.volume) • (θ : E) ∂σ := by
    rw [MeasureTheory.integral_integral_swap hF_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    exact integral_smul_const (fun z ↦ dirDeriv L z (θ : E)) (θ : E)
  have hvol_pos : 0 < MeasureTheory.volume.real (Metric.ball x ε) :=
    ENNReal.toReal_pos
      (isOpen_ball.measure_ne_zero MeasureTheory.volume (Metric.nonempty_ball.2 hε))
      (measure_ball_lt_top (x := x) (r := ε)).ne
  rw [ballAvgGrad_def, MeasureTheory.average_eq, MeasureTheory.measureReal_restrict_apply_univ,
    hgrad_eq, hswap, smul_smul]
  congr 1
  exact eq_div_of_mul_eq hvol_pos.ne'
    (by rw [mul_right_comm, inv_mul_cancel₀ hvol_pos.ne', one_mul])

end BallAvg

/-- Unconditional non-vacuity witness for Proposition 4.2 (`prop_4_2_measurable_and_mem_subdiff`):
for $L(x) = x^2$ on $\mathbb{R}$, $L$ is convex and $T_\varepsilon(x) \to \nabla L(x)$ as
$\varepsilon \to 0^+$ at every $x \in \mathbb{R}$. -/
theorem prop_4_2_nonempty_witness :
    let L : ℝ → ℝ := fun x ↦ x ^ 2
    ConvexOn ℝ univ L ∧
      ∀ x : ℝ, Tendsto (fun ε ↦ ballAvgGrad L ε x) (𝓝[>] 0) (𝓝 (gradient L x)) := by
  intro L
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun x ↦ ?_⟩
  · simp only [L, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  · have hgrad : ∀ z : ℝ, gradient L z = 2 * z := fun z ↦ by
      have hd : HasDerivAt L (2 * z) z := by
        simpa [L] using hasDerivAt_pow 2 z
      refine (InnerProductSpace.toDual ℝ ℝ).injective ?_
      rw [gradient, hd.hasFDerivAt.fderiv, LinearIsometryEquiv.apply_symm_apply]
      apply ContinuousLinearMap.ext_ring
      simp
    have hconst : ∀ ε : ℝ, 0 < ε → ballAvgGrad L ε x = gradient L x := fun ε hε ↦ by
      have hvol : MeasureTheory.volume.real (ball x ε) = 2 * ε := by
        rw [Real.ball_eq_Ioo, Real.volume_real_Ioo, max_eq_left (by linarith)]
        ring
      have hint_ball : (∫ z in ball x ε, gradient L z ∂MeasureTheory.volume) = 4 * x * ε := by
        simp_rw [hgrad]
        rw [Real.ball_eq_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith : x - ε ≤ x + ε),
          intervalIntegral.integral_const_mul, integral_id]
        ring
      rw [ballAvgGrad_def, MeasureTheory.average_eq, MeasureTheory.measureReal_restrict_apply_univ,
        hvol, hint_ball, hgrad x, smul_eq_mul]
      field_simp [hε.ne']
      ring
    exact tendsto_const_nhds.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (hconst ε hε).symm)

end Papers.arxiv_2512_00184
