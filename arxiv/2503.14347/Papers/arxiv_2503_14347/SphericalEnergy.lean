module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Sam Power, Yongxin Chen, "A New
   Proof of Sub-Gaussian Norm Concentration Inequality", arXiv:2503.14347,
   https://arxiv.org/abs/2503.14347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spherical Energy Function and Rotational Symmetry

This module defines the normalized uniform probability measure on the Euclidean unit sphere
$\mathcal{S}^{n-1} \subset \mathbb{R}^n$, the spherical energy function
$\Phi_n(v) = \mathbb{E}_{\ell \sim \mathcal{S}^{n-1}}[\exp(\langle \ell, v \rangle)]$, and its
radial profile $\phi_n(z)$ satisfying $\Phi_n(v) = \phi_n(\|v\|)$ and $\phi_1(z) = \cosh(z)$.

## Main declarations

- `Papers.arxiv_2503_14347.sphereUniformMeasure`: normalized uniform probability measure on
  $\mathcal{S}^{n-1} \subset \mathbb{R}^n$.
- `Papers.arxiv_2503_14347.sphericalEnergy`: the spherical energy $\Phi_n(v)$.
- `Papers.arxiv_2503_14347.sphericalEnergyRadial`: the radial profile $\phi_n(z)$.
- `Papers.arxiv_2503_14347.sphericalEnergy_eq_radial_norm`: rotational invariance
  $\Phi_n(v) = \phi_n(\|v\|)$.
- `Papers.arxiv_2503_14347.sphericalEnergyRadial_one`: closed form $\phi_1(z) = \cosh(z)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.14347`, Section 2):
- `\label{def: amgf}`: `sphericalEnergy`.
- `\label{eq: def phi}`: `sphericalEnergy_eq_radial_norm`, `sphericalEnergyRadial_one`.

## Formalization Notes

None.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Pointwise Real Topology

namespace Papers.arxiv_2503_14347

public section

/-! ### 1. Normalized Uniform Probability Measure on the Euclidean Unit Sphere -/

section SphereMeasure

/-- Normalized uniform probability measure on the Euclidean unit sphere
$\mathcal{S}^{n-1} = \{x \in \mathbb{R}^n : \|x\| = 1\}$. -/
noncomputable def sphereUniformMeasure (n : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional equality for `sphereUniformMeasure`. -/
lemma sphereUniformMeasure_def (n : ℕ) :
    sphereUniformMeasure n =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by rfl

private lemma toSphere_univ_ne_zero (n : ℕ) [NeZero n] :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ ≠ 0 := by
  have hne : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ≠ 0 :=
    Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
  exact Measure.measure_univ_ne_zero.mpr hne

private lemma toSphere_univ_ne_top (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ ≠ ∞ :=
  measure_ne_top _ _

/-- For every $n \ge 1$ (`[NeZero n]`), `sphereUniformMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureSphereUniformMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (sphereUniformMeasure n) where
  measure_univ := by
    rw [sphereUniformMeasure_def, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (toSphere_univ_ne_zero n) (toSphere_univ_ne_top n)

/-- Restriction of a linear isometry equivalence `U : ℝ^n ≃ₗᵢ[ℝ] ℝ^n` to the unit sphere. -/
noncomputable def sphereIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun ℓ := ⟨U ℓ.1, by simp⟩
  invFun ℓ := ⟨U.symm ℓ.1, by simp⟩
  left_inv ℓ := Subtype.ext (U.symm_apply_apply ℓ.1)
  right_inv ℓ := Subtype.ext (U.apply_symm_apply ℓ.1)

@[simp] lemma sphereIsometryEquiv_apply_coe {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ((sphereIsometryEquiv U ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) = U ℓ.1 := by rfl

private lemma continuous_sphereIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Continuous (sphereIsometryEquiv U) :=
  (U.continuous.comp continuous_subtype_val).subtype_mk _

private lemma measurableEmbedding_sphereIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurableEmbedding (sphereIsometryEquiv U) := by
  let h : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    { toEquiv := sphereIsometryEquiv U
      continuous_toFun := continuous_sphereIsometryEquiv U
      continuous_invFun := continuous_sphereIsometryEquiv U.symm }
  exact h.measurableEmbedding

/-- Orthogonal invariance: every linear isometry equivalence `U : ℝ^n ≃ₗᵢ[ℝ] ℝ^n` preserves
`sphereUniformMeasure n`. -/
theorem measurePreserving_sphereIsometryEquiv (n : ℕ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (sphereIsometryEquiv U)
      (sphereUniformMeasure n) (sphereUniformMeasure n) := by
  have memb := measurableEmbedding_sphereIsometryEquiv U
  refine ⟨memb.measurable, ?_⟩
  ext s hs
  rw [memb.map_apply, sphereUniformMeasure_def, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  congr 1
  have hpre : sphereIsometryEquiv U ⁻¹' s = sphereIsometryEquiv U.symm '' s := by
    ext ℓ
    simp only [Set.mem_preimage, Set.mem_image, Subtype.ext_iff, sphereIsometryEquiv_apply_coe]
    constructor
    · intro hℓ
      exact ⟨⟨U ℓ.1, by simp⟩, hℓ, U.symm_apply_apply ℓ.1⟩
    · rintro ⟨m, hm, hml⟩
      have hm' : U ℓ.1 = m.1 := by rw [← hml, U.apply_symm_apply]
      convert hm using 1
      exact Subtype.ext hm'
  rw [hpre, Measure.toSphere_apply' (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    ((measurableEmbedding_sphereIsometryEquiv U.symm).measurableSet_image.mpr hs),
    Measure.toSphere_apply' (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hs]
  congr 1
  have him : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereIsometryEquiv U.symm '' s)) =
      U ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    change (∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ y ∈ Subtype.val '' (sphereIsometryEquiv U.symm '' s),
        r • y = x) ↔
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ z ∈ Subtype.val '' s, r • z = U x
    constructor
    · rintro ⟨r, hr, y, ⟨ℓ, ⟨m, hm, rfl⟩, rfl⟩, rfl⟩
      refine ⟨r, hr, m.1, ⟨m, hm, rfl⟩, ?_⟩
      rw [sphereIsometryEquiv_apply_coe, map_smul, U.apply_symm_apply]
    · rintro ⟨r, hr, z, ⟨m, hm, rfl⟩, hUx⟩
      have hx : x = r • U.symm m.1 := by
        calc x = U.symm (U x) := (U.symm_apply_apply x).symm
          _ = U.symm (r • m.1) := by rw [hUx]
          _ = r • U.symm m.1 := map_smul U.symm r m.1
      exact ⟨r, hr, U.symm m.1, ⟨sphereIsometryEquiv U.symm m, ⟨m, hm, rfl⟩, rfl⟩, hx.symm⟩
  rw [him]
  have hmp : MeasurePreserving U volume volume := LinearIsometryEquiv.measurePreserving U
  have hmeas_set : MeasurableSet (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    have hemb : MeasurableEmbedding
        (Subtype.val ∘ (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).symm) :=
      (MeasurableEmbedding.subtype_coe
        (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin n))).compl).comp
        (Homeomorph.measurableEmbedding _)
    have himg : (Subtype.val ∘ (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).symm) ''
        (s ×ˢ Set.Iio (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ))) =
        Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s) := by
      ext x
      simp only [Function.comp_apply, Set.mem_image, Set.mem_prod, Set.mem_Iio, Prod.exists]
      constructor
      · rintro ⟨ℓ, ⟨r, hr0⟩, ⟨hℓ, hr1⟩, rfl⟩
        exact ⟨r, ⟨hr0, hr1⟩, ℓ.1, ⟨ℓ, hℓ, rfl⟩, rfl⟩
      · rintro ⟨r, ⟨hr0, hr1⟩, y, ⟨ℓ, hℓ, rfl⟩, rfl⟩
        exact ⟨ℓ, ⟨r, hr0⟩, ⟨hℓ, hr1⟩, rfl⟩
    rw [← himg]
    exact hemb.measurableSet_image.mpr (hs.prod isOpen_Iio.measurableSet)
  exact hmp.measure_preimage hmeas_set.nullMeasurableSet

/-- Change-of-variables formula for integrals over `sphereUniformMeasure n` under an orthogonal
transformation `U : ℝ^n ≃ₗᵢ[ℝ] ℝ^n`. -/
theorem integral_sphereIsometryEquiv (n : ℕ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (sphereIsometryEquiv U ℓ) ∂sphereUniformMeasure n =
      ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f ℓ ∂sphereUniformMeasure n :=
  (measurePreserving_sphereIsometryEquiv n U).integral_comp
    (measurableEmbedding_sphereIsometryEquiv U) f

end SphereMeasure

/-! ### 2. Spherical Energy Function and Rotational Symmetry -/

section SphericalEnergy

/-- The spherical energy function
$\Phi_n(v) = \mathbb{E}_{\ell \sim \mathcal{S}^{n-1}}[\exp(\langle \ell, v \rangle)]$. -/
noncomputable def sphericalEnergy (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    Real.exp (inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) v) ∂sphereUniformMeasure n

/-- Definitional equality for `sphericalEnergy`. -/
lemma sphericalEnergy_def (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    sphericalEnergy n v =
      ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.exp (inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) v) ∂sphereUniformMeasure n := by rfl

/-- Integrability of $\ell \mapsto \exp(\langle \ell, v \rangle)$ on the compact unit sphere. -/
lemma integrable_exp_inner_sphere (n : ℕ) [NeZero n] (v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.exp (inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) v)) (sphereUniformMeasure n) := by
  have hcont : Continuous (fun ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.exp (inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) v)) := by
    fun_prop
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- At $v = 0$, $\Phi_n(0) = 1$ for $n \ge 1$. -/
@[simp] theorem sphericalEnergy_zero (n : ℕ) [NeZero n] :
    sphericalEnergy n 0 = 1 := by
  simp [sphericalEnergy_def]

/-- Positivity of the spherical energy function for $n \ge 1$. -/
theorem sphericalEnergy_pos (n : ℕ) [NeZero n] (v : EuclideanSpace ℝ (Fin n)) :
    0 < sphericalEnergy n v := by
  rw [sphericalEnergy_def]
  have hle : Real.exp (-‖v‖) ≤ sphericalEnergy n v := by
    have hpt : ∀ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.exp (-‖v‖) ≤ Real.exp (inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) v) := fun ℓ ↦ by
      apply Real.exp_le_exp.mpr
      have hℓ1 : ‖(ℓ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
      have hcs : |inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) v| ≤ ‖v‖ := by
        simpa [hℓ1] using abs_real_inner_le_norm (ℓ : EuclideanSpace ℝ (Fin n)) v
      linarith [neg_le_of_abs_le hcs]
    simpa [sphericalEnergy_def] using
      integral_mono (integrable_const _) (integrable_exp_inner_sphere n v) hpt
  exact (Real.exp_pos (-‖v‖)).trans_le hle

/-- Orthogonal invariance of $\Phi_n$: $\Phi_n(U v) = \Phi_n(v)$ for every linear isometry
equivalence $U : \mathbb{R}^n \simeq_{\mathrm{li}} \mathbb{R}^n$. -/
theorem sphericalEnergy_map_linearIsometryEquiv (n : ℕ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    sphericalEnergy n (U v) = sphericalEnergy n v := by
  rw [sphericalEnergy_def, sphericalEnergy_def]
  have hmp := measurePreserving_sphereIsometryEquiv n U
  rw [← hmp.integral_comp (measurableEmbedding_sphereIsometryEquiv U)]
  congr 1 with ℓ
  simp [sphereIsometryEquiv_apply_coe, U.inner_map_map]

/-- Evenness of $\Phi_n$: $\Phi_n(-v) = \Phi_n(v)$. -/
theorem sphericalEnergy_neg (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    sphericalEnergy n (-v) = sphericalEnergy n v := by
  simpa using sphericalEnergy_map_linearIsometryEquiv n (LinearIsometryEquiv.neg ℝ) v

/-- Radial profile $\phi_n(z) = \Phi_n(z e_0)$ of the spherical energy function for $n \ge 1$. -/
noncomputable def sphericalEnergyRadial (n : ℕ) [NeZero n] (z : ℝ) : ℝ :=
  sphericalEnergy n (z • EuclideanSpace.single (0 : Fin n) (1 : ℝ))

/-- Definitional equality for `sphericalEnergyRadial`. -/
lemma sphericalEnergyRadial_def (n : ℕ) [NeZero n] (z : ℝ) :
    sphericalEnergyRadial n z =
      sphericalEnergy n (z • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) := by rfl

@[simp] theorem sphericalEnergyRadial_zero (n : ℕ) [NeZero n] :
    sphericalEnergyRadial n 0 = 1 := by
  simp [sphericalEnergyRadial_def]

theorem sphericalEnergyRadial_pos (n : ℕ) [NeZero n] (z : ℝ) :
    0 < sphericalEnergyRadial n z :=
  sphericalEnergy_pos n _

theorem sphericalEnergyRadial_neg (n : ℕ) [NeZero n] (z : ℝ) :
    sphericalEnergyRadial n (-z) = sphericalEnergyRadial n z := by
  rw [sphericalEnergyRadial_def, neg_smul, sphericalEnergy_neg, ← sphericalEnergyRadial_def]

/-- Continuity of the radial profile $\phi_n$ on $\mathbb{R}$. -/
theorem continuous_sphericalEnergyRadial (n : ℕ) [NeZero n] :
    Continuous (sphericalEnergyRadial n) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  refine continuousAt_of_dominated (bound := fun _ ↦ Real.exp (|z₀| + 1)) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun z ↦
      (integrable_exp_inner_sphere n (z • EuclideanSpace.single 0 1)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
    filter_upwards with ℓ
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have hℓ0 : |(ℓ : EuclideanSpace ℝ (Fin n)) 0| ≤ 1 := by
      have hℓ1 : ‖(ℓ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
      calc |(ℓ : EuclideanSpace ℝ (Fin n)) 0|
        _ ≤ ‖(ℓ : EuclideanSpace ℝ (Fin n))‖ :=
            PiLp.norm_apply_le (ℓ : EuclideanSpace ℝ (Fin n)) (0 : Fin n)
        _ = 1 := hℓ1
    have hinner : inner ℝ (ℓ : EuclideanSpace ℝ (Fin n))
        (z • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) =
        z * (ℓ : EuclideanSpace ℝ (Fin n)) 0 := by
      rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp
    rw [hinner]
    have hz_abs : |z| ≤ |z₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hz
      linarith [abs_sub_abs_le_abs_sub z z₀]
    calc z * (ℓ : EuclideanSpace ℝ (Fin n)) 0
      _ ≤ |z * (ℓ : EuclideanSpace ℝ (Fin n)) 0| := le_abs_self _
      _ = |z| * |(ℓ : EuclideanSpace ℝ (Fin n)) 0| := abs_mul _ _
      _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left hℓ0 (abs_nonneg _)
      _ ≤ |z₀| + 1 := by linarith
  · exact integrable_const _
  · refine Filter.Eventually.of_forall fun ℓ ↦ ?_
    fun_prop

/-- Rotational symmetry: $\Phi_n(v) = \phi_n(\|v\|)$ for every $v \in \mathbb{R}^n$ ($n \ge 1$). -/
theorem sphericalEnergy_eq_radial_norm (n : ℕ) [NeZero n]
    (v : EuclideanSpace ℝ (Fin n)) :
    sphericalEnergy n v = sphericalEnergyRadial n ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
    let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
    let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (ℝ ∙ (e₀ - u))ᗮ.reflection
    have hUe₀ : U e₀ = u := Submodule.reflection_sub (he₀.trans hu.symm)
    have hUv : U (‖v‖ • e₀) = v := by
      rw [map_smul, hUe₀]
      simp [u, hpos.ne']
    calc sphericalEnergy n v
      _ = sphericalEnergy n (U (‖v‖ • e₀)) := by rw [hUv]
      _ = sphericalEnergy n (‖v‖ • e₀) := sphericalEnergy_map_linearIsometryEquiv n U _
      _ = sphericalEnergyRadial n ‖v‖ := rfl

/-- For $n = 1$, $\phi_1(z) = \cosh(z)$. -/
theorem sphericalEnergyRadial_one (z : ℝ) :
    sphericalEnergyRadial 1 z = Real.cosh z := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨e₀, by simp [e₀]⟩
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨-e₀, by simp [e₀]⟩
  have hpq : p ≠ q := by
    intro h
    have h0 : e₀ 0 = (-e₀) 0 :=
      congrArg (fun x : Metric.sphere _ 1 ↦ (x.1 : EuclideanSpace ℝ (Fin 1)) 0) h
    simp [e₀] at h0
    norm_num at h0
  have huniv : (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) = {p, q} := by
    ext ⟨x, hx⟩
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq,
      true_iff, p, q]
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq] at hx
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_eq (zero_le_one : (0 : ℝ) ≤ 1)] at hx
    rcases hx with hx1 | hxm1
    · left; ext i; fin_cases i; simp [e₀, hx1]
    · right; ext i; fin_cases i; simp [e₀, hxm1]
  have hmp := measurePreserving_sphereIsometryEquiv 1 (LinearIsometryEquiv.neg ℝ)
  have hpre_q : sphereIsometryEquiv (LinearIsometryEquiv.neg ℝ) ⁻¹' {q} = {p} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff,
      sphereIsometryEquiv_apply_coe]
    constructor
    · intro hx
      have hx' : (- (x.1 : EuclideanSpace ℝ (Fin 1))) = -e₀ := hx
      exact neg_inj.mp hx'
    · intro hx
      simp [p, q, hx]
  have hq_eq_p : sphereUniformMeasure 1 {q} = sphereUniformMeasure 1 {p} := by
    rw [← hmp.measure_preimage (measurableSet_singleton q).nullMeasurableSet, hpre_q]
  have hsum : sphereUniformMeasure 1 {p} + sphereUniformMeasure 1 {q} = 1 := by
    have hunion : ({p} : Set _) ∪ {q} = Set.univ := by
      rw [huniv]
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    rw [← measure_union (Set.disjoint_singleton.mpr hpq) (measurableSet_singleton q), hunion,
      measure_univ]
  have hp_real : (sphereUniformMeasure 1).real {p} = 1 / 2 := by
    have h2 : (sphereUniformMeasure 1).real {p} + (sphereUniformMeasure 1).real {q} = 1 := by
      have := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
      exact this
    have heq : (sphereUniformMeasure 1).real {q} = (sphereUniformMeasure 1).real {p} :=
      congrArg ENNReal.toReal hq_eq_p
    linarith
  have hq_real : (sphereUniformMeasure 1).real {q} = 1 / 2 := by
    have heq : (sphereUniformMeasure 1).real {q} = (sphereUniformMeasure 1).real {p} :=
      congrArg ENNReal.toReal hq_eq_p
    linarith
  have hpair : ({p, q} : Set _) = {p} ∪ {q} := Set.insert_eq p {q}
  rw [sphericalEnergyRadial_def, sphericalEnergy_def, ← setIntegral_univ, huniv, hpair,
    setIntegral_union (Set.disjoint_singleton.mpr hpq) (measurableSet_singleton q)
      (integrable_exp_inner_sphere 1 _).integrableOn
      (integrable_exp_inner_sphere 1 _).integrableOn,
    integral_singleton, integral_singleton]
  simp only [hp_real, hq_real, p, q]
  have hip : inner ℝ e₀ (z • e₀) = z := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp [e₀]
  have hiq : inner ℝ (-e₀) (z • e₀) = -z := by
    rw [inner_neg_left, hip]
  rw [hip, hiq, Real.cosh_eq]
  ring

end SphericalEnergy

end

end Papers.arxiv_2503_14347
