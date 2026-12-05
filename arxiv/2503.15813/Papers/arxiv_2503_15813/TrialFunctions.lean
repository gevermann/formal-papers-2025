module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Gao, Kui Wang, "An isoperimetric
   inequality for lower order Neumann eigenvalues in Gauss space", arXiv:2503.15813,
   https://arxiv.org/abs/2503.15813. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_15813/README.md.
-/

public import Papers.arxiv_2503_15813.GaussianSobolev
public import Papers.arxiv_2503_15813.RadialBallODE

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Smooth Test-Function Density and Radial Trial Functions in `GaussianH1`

This module provides two analytic pillars for the spectral identification on $B_R$ and the
main isoperimetric theorem:

1. **Smooth density up to the boundary**: on any bounded Lipschitz domain
   $\Omega \subset \mathbb{R}^m$ ($1 \le m$), restrictions of global compactly supported smooth
   test functions $\varphi \in \mathcal{D}(\mathbb{R}^m)$ are dense in $H^1(\Omega, d\gamma_m)$.
2. **Global $C^1$ bounded trial functions**: for any $R > 0$ and vector $a \in \mathbb{R}^m$,
   $$v_a(x) = Y_{\mathrm{ext}}(\|x\|) \langle a, x \rangle =
     G(\|x\|) \frac{\langle a, x \rangle}{\|x\|}$$
   belongs to $C^1(\mathbb{R}^m) \cap H^1(\Omega, d\gamma_m)$ on every open set $\Omega$ (bounded
   or unbounded), admits an explicit orthogonal decomposition of $\|\nabla v_a(x)\|^2$, and obeys
   reflection and coordinate-permutation symmetries under `gaussianMeasure m`.

## Main declarations

* `Papers.arxiv_2503_15813.restrictTestFunction`,
  `Papers.arxiv_2503_15813.denseRange_restrictTestFunction_of_isBounded`:
  restriction of $\varphi \in \mathcal{D}(\mathbb{R}^m)$ into `GaussianH1 m Ω` and density on
  bounded Lipschitz domains.
* `Papers.arxiv_2503_15813.trialFunVal`,
  `Papers.arxiv_2503_15813.trialGradVal`,
  `Papers.arxiv_2503_15813.trialGaussianH1`: global $C^1$ bounded trial vector functions in
  `GaussianH1 m Ω` with exact gradient norm-squared splitting.
* `Papers.arxiv_2503_15813.setIntegral_gaussian_comp_linearIsometryEquiv`,
  `Papers.arxiv_2503_15813.coordNegEquiv`,
  `Papers.arxiv_2503_15813.coordSwapEquiv`: orthogonal invariance helpers under
  `gaussianMeasure m`.

## Source correspondence

* `main.tex` (`arXiv:2503.15813`), Section 2 (Rayleigh variational
  lower bound on $B_R$) and Section 3 (`v_i(x)` trial functions and gradient formula `(3.4)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2503_15813

/-! ### 1. Restriction of Global Smooth Test Functions and Bounded-Domain Density -/

section TestDensity

private lemma memLp_gaussian_of_memLp_vol' {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    {F : Type*} [NormedAddCommGroup F]
    (f : Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    MemLp f 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  let c₁ : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2)
  have h2 : Integrable (fun x ↦ ‖f x‖ ^ 2) (volume.restrict (Ω : Set _)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hμ_int : Integrable (fun x ↦ ‖f x‖ ^ 2)
      ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
    rw [gaussianMeasure_eq_withDensity, restrict_withDensity Ω.isOpen.measurableSet,
      integrable_withDensity_iff (measurable_gaussianDensityReal m).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (h2.const_mul c₁).mono'
      (((Lp.aestronglyMeasurable f).norm.pow 2).mul
        (measurable_gaussianDensityReal m).ennreal_ofReal.ennreal_toReal.aestronglyMeasurable) ?_
    filter_upwards with x
    change ‖‖f x‖ ^ 2 * (ENNReal.ofReal (gaussianDensityReal m x)).toReal‖ ≤ c₁ * ‖f x‖ ^ 2
    rw [ENNReal.toReal_ofReal (gaussianDensityReal_pos m x).le, Real.norm_of_nonneg
      (mul_nonneg (sq_nonneg _) (gaussianDensityReal_pos m x).le), mul_comm c₁]
    exact mul_le_mul_of_nonneg_left (gaussianDensityReal_le m x) (sq_nonneg ‖f x‖)
  exact (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable f).mono_ac
    ((gaussianMeasure_absolutelyContinuous_volume m).restrict _))).2 hμ_int

private noncomputable def volToGaussianW1pFun {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (u : W1p volume Ω 2) : GaussianH1 m Ω :=
  GaussianH1.mk (memLp_gaussian_of_memLp_vol' Ω (W1p.value u)).toLp
    (memLp_gaussian_of_memLp_vol' Ω (W1p.gradient u)).toLp <| by
      have hvol : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) ≪
          (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) :=
        (volume_absolutelyContinuous_gaussianMeasure m).restrict _
      refine ((W1p.hasWeakFDerivOn u).congr_ae
        (hvol (memLp_gaussian_of_memLp_vol' Ω (W1p.value u)).coeFn_toLp.symm)).congr_ae_deriv ?_
      filter_upwards [hvol (memLp_gaussian_of_memLp_vol' Ω (W1p.gradient u)).coeFn_toLp]
        with x hx
      rw [hx]

private lemma volToGaussianW1pFun_value_ae {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (u : W1p volume Ω 2) :
    GaussianH1.value (volToGaussianW1pFun Ω u) =ᵐ[
      (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] W1p.value u := by
  dsimp only [volToGaussianW1pFun]
  rw [GaussianH1.value_mk]
  exact (memLp_gaussian_of_memLp_vol' Ω (W1p.value u)).coeFn_toLp

private noncomputable def volToGaussianW1pLM (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    W1p volume Ω 2 →ₗ[ℝ] GaussianH1 m Ω where
  toFun := volToGaussianW1pFun Ω
  map_add' := fun u v ↦ by
    apply GaussianH1.ext_value
    apply Lp.ext
    have hadd : GaussianH1.value (volToGaussianW1pFun Ω u + volToGaussianW1pFun Ω v) =
        GaussianH1.value (volToGaussianW1pFun Ω u) +
          GaussianH1.value (volToGaussianW1pFun Ω v) := by
      rw [← GaussianH1.valueL_apply, map_add, GaussianH1.valueL_apply, GaussianH1.valueL_apply]
    have hval_add : W1p.value (u + v) = W1p.value u + W1p.value v := by
      rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
    have hval_add_ae : W1p.value (u + v) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ W1p.value u x + W1p.value v x := by
      rw [hval_add]
      exact Lp.coeFn_add (W1p.value u) (W1p.value v)
    rw [hadd]
    filter_upwards [volToGaussianW1pFun_value_ae Ω (u + v),
      Lp.coeFn_add (GaussianH1.value (volToGaussianW1pFun Ω u))
        (GaussianH1.value (volToGaussianW1pFun Ω v)),
      volToGaussianW1pFun_value_ae Ω u,
      volToGaussianW1pFun_value_ae Ω v,
      (gaussianMeasure_absolutelyContinuous_volume m).restrict _ hval_add_ae]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5]
  map_smul' := fun r u ↦ by
    apply GaussianH1.ext_value
    apply Lp.ext
    have hsmul : GaussianH1.value (r • volToGaussianW1pFun Ω u) =
        r • GaussianH1.value (volToGaussianW1pFun Ω u) := by
      rw [← GaussianH1.valueL_apply, map_smul, GaussianH1.valueL_apply]
    have hval_smul : W1p.value (r • u) = r • W1p.value u := by
      rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    have hval_smul_ae : W1p.value (r • u) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ r • W1p.value u x := by
      rw [hval_smul]
      exact Lp.coeFn_smul r (W1p.value u)
    rw [RingHom.id_apply, hsmul]
    filter_upwards [volToGaussianW1pFun_value_ae Ω (r • u),
      Lp.coeFn_smul r (GaussianH1.value (volToGaussianW1pFun Ω u)),
      volToGaussianW1pFun_value_ae Ω u,
      (gaussianMeasure_absolutelyContinuous_volume m).restrict _ hval_smul_ae]
      with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4]

private lemma norm_toLp_memLp_gaussian_of_memLp_vol'_le {m : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) {F : Type*} [NormedAddCommGroup F]
    (f : Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    ‖(memLp_gaussian_of_memLp_vol' Ω f).toLp f‖ ≤
      Real.sqrt ((2 * Real.pi) ^ (-(m : ℝ) / 2)) * ‖f‖ := by
  let c₁ : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2)
  have hc₁ : 0 < c₁ := by positivity
  change ‖(memLp_gaussian_of_memLp_vol' Ω f).toLp f‖ ≤ Real.sqrt c₁ * ‖f‖
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg f),
    ← Real.sqrt_mul hc₁.le]
  refine Real.sqrt_le_sqrt ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
  have hcongr : (fun x ↦ ‖(memLp_gaussian_of_memLp_vol' Ω f).toLp f x‖ ^ 2) =ᵐ[
      (gaussianMeasure m).restrict (Ω : Set _)] fun x ↦ ‖f x‖ ^ 2 := by
    filter_upwards [(memLp_gaussian_of_memLp_vol' Ω f).coeFn_toLp] with x hx
    rw [hx]
  rw [integral_congr_ae hcongr, gaussianMeasure_eq_withDensity,
    restrict_withDensity Ω.isOpen.measurableSet,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianDensityReal m).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦
    mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1
      (Lp.memLp f)).const_mul c₁)
    (ae_of_all _ fun x ↦ ?_)
  change (ENNReal.ofReal (gaussianDensityReal m x)).toReal • ‖f x‖ ^ 2 ≤ c₁ * ‖f x‖ ^ 2
  rw [ENNReal.toReal_ofReal (gaussianDensityReal_pos m x).le, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (gaussianDensityReal_le m x) (sq_nonneg _)

private lemma norm_volToGaussianW1pLM_le (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (u : W1p volume Ω 2) :
    ‖volToGaussianW1pLM m Ω u‖ ≤ Real.sqrt ((2 * Real.pi) ^ (-(m : ℝ) / 2)) * ‖u‖ := by
  let c₁ : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2)
  have hc₁ : 0 < c₁ := by positivity
  change ‖volToGaussianW1pFun Ω u‖ ≤ Real.sqrt c₁ * ‖u‖
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
    Real.sq_sqrt hc₁.le]
  refine Real.sqrt_le_sqrt ?_
  dsimp only [volToGaussianW1pFun]
  rw [GaussianH1.norm_sq_eq, GaussianH1.value_mk, GaussianH1.gradient_mk,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  have hv2 : ‖(memLp_gaussian_of_memLp_vol' Ω (W1p.value u)).toLp _‖ ^ 2 ≤
      c₁ * ‖W1p.value u‖ ^ 2 := by
    calc
      ‖(memLp_gaussian_of_memLp_vol' Ω (W1p.value u)).toLp _‖ ^ 2
        ≤ (Real.sqrt c₁ * ‖W1p.value u‖) ^ 2 := by
          gcongr
          exact norm_toLp_memLp_gaussian_of_memLp_vol'_le Ω (W1p.value u)
      _ = c₁ * ‖W1p.value u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hc₁.le]
  have hg2 : ‖(memLp_gaussian_of_memLp_vol' Ω (W1p.gradient u)).toLp _‖ ^ 2 ≤
      c₁ * ‖W1p.gradient u‖ ^ 2 := by
    calc
      ‖(memLp_gaussian_of_memLp_vol' Ω (W1p.gradient u)).toLp _‖ ^ 2
        ≤ (Real.sqrt c₁ * ‖W1p.gradient u‖) ^ 2 := by
          gcongr
          exact norm_toLp_memLp_gaussian_of_memLp_vol'_le Ω (W1p.gradient u)
      _ = c₁ * ‖W1p.gradient u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hc₁.le]
  linarith

private noncomputable def volToGaussianW1pL (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    W1p volume Ω 2 →L[ℝ] GaussianH1 m Ω :=
  (volToGaussianW1pLM m Ω).mkContinuous (Real.sqrt ((2 * Real.pi) ^ (-(m : ℝ) / 2)))
    (norm_volToGaussianW1pLM_le m Ω)

private lemma memLp_vol_of_memLp_gaussian' {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {F : Type*} [NormedAddCommGroup F]
    (f : Lp F 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  let c₀ : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-R ^ 2 / 2)
  have hc₀ : 0 < c₀ := by positivity
  have h2 : Integrable (fun x ↦ ‖f x‖ ^ 2)
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))).withDensity
        (fun x ↦ ENNReal.ofReal (gaussianDensityReal m x))) := by
    rw [← restrict_withDensity Ω.isOpen.measurableSet, ← gaussianMeasure_eq_withDensity]
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  rw [integrable_withDensity_iff (measurable_gaussianDensityReal m).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h2
  have hvol_int : Integrable (fun x ↦ ‖f x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
    refine (h2.const_mul c₀⁻¹).mono' (((Lp.aestronglyMeasurable f).mono_ac
      ((volume_absolutelyContinuous_gaussianMeasure m).restrict _)).norm.pow 2) ?_
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), ENNReal.toReal_ofReal (gaussianDensityReal_pos m x).le]
    have hdens : c₀ ≤ gaussianDensityReal m x := gaussianDensityReal_ge_of_norm_le m (hR x hx)
    calc
      ‖f x‖ ^ 2 = c₀⁻¹ * (c₀ * ‖f x‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul]
      _ ≤ c₀⁻¹ * (gaussianDensityReal m x * ‖f x‖ ^ 2) := by gcongr
      _ = c₀⁻¹ * (‖f x‖ ^ 2 * gaussianDensityReal m x) := by ring
  exact (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable f).mono_ac
    ((volume_absolutelyContinuous_gaussianMeasure m).restrict _))).2 hvol_int

private lemma surjective_volToGaussianW1pL_of_isBounded (m : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    Function.Surjective (volToGaussianW1pL m Ω) := by
  intro u
  let uV : W1p volume Ω 2 := W1p.mk (memLp_vol_of_memLp_gaussian' Ω hb (GaussianH1.value u)).toLp
    (memLp_vol_of_memLp_gaussian' Ω hb (GaussianH1.gradient u)).toLp <| by
      refine ((GaussianH1.hasWeakFDerivOn u).congr_ae
        (memLp_vol_of_memLp_gaussian' Ω hb (GaussianH1.value u)).coeFn_toLp.symm).congr_ae_deriv
        ?_
      filter_upwards [(memLp_vol_of_memLp_gaussian' Ω hb (GaussianH1.gradient u)).coeFn_toLp]
        with x hx
      rw [hx]
  refine ⟨uV, GaussianH1.ext_value (Lp.ext ?_)⟩
  have h1 : W1p.value uV =ᵐ[volume.restrict (Ω : Set _)] GaussianH1.value u := by
    have hv : W1p.value uV =
        (memLp_vol_of_memLp_gaussian' Ω hb (GaussianH1.value u)).toLp (GaussianH1.value u) :=
      W1p.value_mk _ _ _
    rw [hv]
    exact MemLp.coeFn_toLp _
  have h1' : W1p.value uV =ᵐ[(gaussianMeasure m).restrict (Ω : Set _)] GaussianH1.value u :=
    (gaussianMeasure_absolutelyContinuous_volume m).restrict _ h1
  exact (volToGaussianW1pFun_value_ae Ω uV).trans h1'

/-- Restriction of a compactly supported smooth function $\varphi \in \mathcal{D}(\mathbb{R}^m)$
into `GaussianH1 m Ω`. -/
@[expose] def restrictTestFunction (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) : GaussianH1 m Ω :=
  let μ := (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  let hv : MemLp (φ : EuclideanSpace ℝ (Fin m) → ℝ) 2 μ :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  let hg : MemLp (∇ (φ : EuclideanSpace ℝ (Fin m) → ℝ)) 2 μ :=
    (φ.contDiff.continuous_gradient (by simp)).memLp_of_hasCompactSupport
      φ.hasCompactSupport.gradient
  GaussianH1.mk (hv.toLp φ) (hg.toLp (∇ (φ : EuclideanSpace ℝ (Fin m) → ℝ))) (by
    have hvol : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) ≪ μ :=
      (volume_absolutelyContinuous_gaussianMeasure m).restrict _
    refine (((hasWeakFDerivOn_testFunction (μ := volume) φ).mono le_top).congr_ae
      (hvol hv.coeFn_toLp.symm)).congr_ae_deriv ?_
    filter_upwards [hvol hg.coeFn_toLp] with x hx
    rw [hx])

theorem value_restrictTestFunction_ae {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) :
    GaussianH1.value (restrictTestFunction m Ω φ) =ᵐ[
      (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      (φ : EuclideanSpace ℝ (Fin m) → ℝ) := by
  dsimp only [restrictTestFunction]
  rw [GaussianH1.value_mk]
  exact (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).coeFn_toLp

theorem gradient_restrictTestFunction_ae {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) :
    GaussianH1.gradient (restrictTestFunction m Ω φ) =ᵐ[
      (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      ∇ (φ : EuclideanSpace ℝ (Fin m) → ℝ) := by
  dsimp only [restrictTestFunction]
  rw [GaussianH1.gradient_mk]
  exact ((φ.contDiff.continuous_gradient (by simp)).memLp_of_hasCompactSupport
    φ.hasCompactSupport.gradient).coeFn_toLp

/-- **Density of global smooth test functions up to the boundary**: on any bounded Lipschitz
domain $\Omega \subset \mathbb{R}^m$ ($1 \le m$), `restrictTestFunction m Ω` has dense range in
`GaussianH1 m Ω`. -/
theorem denseRange_restrictTestFunction_of_isBounded {m : ℕ} (hm : 1 ≤ m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin m))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (m - 1))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    DenseRange (restrictTestFunction m Ω) := by
  let eLin : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))) :=
    splitFirstCoordEquiv hm
  let e : EuclideanSpace ℝ (Fin m) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))) :=
    eLin.toAffineIsometryEquiv
  let eCLE : EuclideanSpace ℝ (Fin m) ≃L[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))) :=
    eLin.toContinuousLinearEquiv
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))) :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin m))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hb' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))) :=
    e.isometry.lipschitzWith.isBounded_image hb
  obtain ⟨L, hLip'⟩ := ((Set.isLipschitzDomain_image_iff e).2 hLip).exists_isLipschitzDomainWith
    (Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb'.closure.subset frontier_subset_closure))
  have hUV : (Ω : Set (EuclideanSpace ℝ (Fin m))) = e ⁻¹' (Ω' : Set _) :=
    (e.preimage_image (Ω : Set _)).symm
  have hVU : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))) =
      e.symm ⁻¹' (Ω : Set _) :=
    e.image_eq_preimage_symm (Ω : Set _)
  let compInv : W1p volume Ω' 2 →L[ℝ] W1p volume Ω 2 :=
    W1p.compAffineIsometryEquivL (p := 2) (U := Ω) (V := Ω') e hUV
  let compFwd : W1p volume Ω 2 →L[ℝ] W1p volume Ω' 2 :=
    W1p.compAffineIsometryEquivL (p := 2) (U := Ω') (V := Ω) e.symm hVU
  have hmp : MeasurePreserving e (volume.restrict (Ω : Set _)) (volume.restrict (Ω' : Set _)) :=
    hUV ▸ eLin.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  have hcompInv_surj : Function.Surjective compInv := by
    intro u
    refine ⟨compFwd u, ?_⟩
    apply W1p.ext_value
    apply Lp.ext
    have h1 := W1p.value_compAffineIsometryEquivL_ae e hUV (compFwd u)
    have h2 := W1p.value_compAffineIsometryEquivL_ae e.symm hVU u
    filter_upwards [h1, hmp.quasiMeasurePreserving.ae h2] with x hx1 hx2
    exact (hx1.trans hx2).trans (congrArg _ (e.symm_apply_apply x))
  have hdense_Ω' : DenseRange fun ψ :
      𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))), ℝ) ↦
      W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ) :=
    W1p.denseRange_restrictL_ofTestFunctionₗ_top (by norm_num) hLip' hb'
  have hdense_comp : DenseRange fun ψ :
      𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))), ℝ) ↦
      volToGaussianW1pL m Ω
        (compInv (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))) :=
    ((surjective_volToGaussianW1pL_of_isBounded m Ω hb).denseRange.comp
      (hcompInv_surj.denseRange.comp hdense_Ω' compInv.continuous)
      (volToGaussianW1pL m Ω).continuous)
  let transportBack :
      𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))), ℝ) →
        𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ) :=
    eCLE.symm.transportTestFunction (mapsTo_univ _ _)
  have hcomp_eq : ∀ ψ, volToGaussianW1pL m Ω
      (compInv (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))) =
      restrictTestFunction m Ω (transportBack ψ) := by
    intro ψ
    apply GaussianH1.ext_value
    apply Lp.ext
    have hac := (gaussianMeasure_absolutelyContinuous_volume m).restrict
      (Ω : Set (EuclideanSpace ℝ (Fin m)))
    have h1 : GaussianH1.value (volToGaussianW1pL m Ω
        (compInv (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)))) =ᵐ[
        (gaussianMeasure m).restrict (Ω : Set _)]
        W1p.value (compInv (W1p.restrictL (le_top : Ω' ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))) :=
      volToGaussianW1pFun_value_ae Ω _
    have h2 : W1p.value (compInv (W1p.restrictL (le_top : Ω' ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ W1p.value (W1p.restrictL (le_top : Ω' ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) (e x) :=
      W1p.value_compAffineIsometryEquivL_ae e hUV _
    have h3 : W1p.value (W1p.restrictL (le_top : Ω' ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) =ᵐ[volume.restrict (Ω' : Set _)]
        (ψ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))) → ℝ) :=
      W1p.value_restrictL_ofTestFunctionₗ_ae le_top ψ
    have h3' := hmp.quasiMeasurePreserving.ae h3
    filter_upwards [h1, hac h2, hac h3',
      value_restrictTestFunction_ae Ω (transportBack ψ)] with x hx1 hx2 hx3 hx4
    have htr : (transportBack ψ : EuclideanSpace ℝ (Fin m) → ℝ) x = ψ (e x) := by
      dsimp only [transportBack]
      rw [ContinuousLinearEquiv.transportTestFunction_apply]
      rfl
    exact hx1.trans (hx2.trans (hx3.trans (htr.symm.trans hx4.symm)))
  have hsub : range (fun ψ ↦ volToGaussianW1pL m Ω
      (compInv (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)))) ⊆
      range (restrictTestFunction m Ω) := by
    rintro _ ⟨ψ, rfl⟩
    exact ⟨transportBack ψ, (hcomp_eq ψ).symm⟩
  intro u
  exact closure_mono hsub (hdense_comp u)

end TestDensity

/-! ### 2. Global $C^1$ Bounded Trial Vector Functions $v_a$ -/

section TrialFunctions

/-- Pointwise value $v_a(x) = Y_{\mathrm{ext}}(\|x\|) \langle a, x \rangle$ ($= G(\|x\|)
\langle a, x \rangle / \|x\|$ for $x \ne 0$). -/
@[expose] def trialFunVal (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  radialDivExtension m hm hR ‖x‖ * ⟪a, x⟫_ℝ

theorem trialFunVal_def (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a x : EuclideanSpace ℝ (Fin m)) :
    trialFunVal m hm hR a x = radialDivExtension m hm hR ‖x‖ * ⟪a, x⟫_ℝ := rfl

@[simp]
theorem trialFunVal_zero (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin m)) :
    trialFunVal m hm hR a 0 = 0 := by
  simp [trialFunVal_def]

@[simp]
theorem trialFunVal_neg (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a x : EuclideanSpace ℝ (Fin m)) :
    trialFunVal m hm hR a (-x) = -trialFunVal m hm hR a x := by
  simp [trialFunVal_def, inner_neg_right]

theorem trialFunVal_add_left (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a b x : EuclideanSpace ℝ (Fin m)) :
    trialFunVal m hm hR (a + b) x = trialFunVal m hm hR a x + trialFunVal m hm hR b x := by
  simp only [trialFunVal_def, inner_add_left, mul_add]

theorem trialFunVal_smul_left (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (c : ℝ) (a x : EuclideanSpace ℝ (Fin m)) :
    trialFunVal m hm hR (c • a) x = c * trialFunVal m hm hR a x := by
  simp only [trialFunVal_def, real_inner_smul_left]
  ring

/-- Pointwise gradient $\nabla v_a(x)$ of `trialFunVal m hm hR a`. -/
@[expose] def trialGradVal (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  if x = 0 then a
  else radialDivExtension m hm hR ‖x‖ • a +
    (deriv (radialDivExtension m hm hR) ‖x‖ * (⟪a, x⟫_ℝ / ‖x‖)) • x

theorem trialGradVal_def (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a x : EuclideanSpace ℝ (Fin m)) :
    trialGradVal m hm hR a x =
      if x = 0 then a
      else radialDivExtension m hm hR ‖x‖ • a +
        (deriv (radialDivExtension m hm hR) ‖x‖ * (⟪a, x⟫_ℝ / ‖x‖)) • x := rfl

@[simp]
theorem trialGradVal_zero (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin m)) :
    trialGradVal m hm hR a 0 = a := by
  simp [trialGradVal_def]

theorem trialGradVal_of_ne (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin m)) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    trialGradVal m hm hR a x =
      radialDivExtension m hm hR ‖x‖ • a +
        (deriv (radialDivExtension m hm hR) ‖x‖ * (⟪a, x⟫_ℝ / ‖x‖)) • x :=
  ite_eq_right hx

@[simp]
theorem trialGradVal_neg (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a x : EuclideanSpace ℝ (Fin m)) :
    trialGradVal m hm hR a (-x) = trialGradVal m hm hR a x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.2 hx
    rw [trialGradVal_of_ne m hm hR a hnx, trialGradVal_of_ne m hm hR a hx]
    simp only [norm_neg, inner_neg_right, neg_div, mul_neg, neg_smul, smul_neg, neg_neg]

theorem trialGradVal_add_left (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a b x : EuclideanSpace ℝ (Fin m)) :
    trialGradVal m hm hR (a + b) x = trialGradVal m hm hR a x + trialGradVal m hm hR b x := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp only [trialGradVal_of_ne m hm hR _ hx, smul_add, inner_add_left, add_div, mul_add,
      add_smul]
    abel

theorem trialGradVal_smul_left (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (c : ℝ) (a x : EuclideanSpace ℝ (Fin m)) :
    trialGradVal m hm hR (c • a) x = c • trialGradVal m hm hR a x := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp only [trialGradVal_of_ne m hm hR _ hx, smul_add, smul_smul, real_inner_smul_left]
    congr 2 <;> ring

private lemma hasFDerivAt_euclideanNorm {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ Real.sqrt (‖y‖ ^ 2)) _ x at hcomp
  rw [show (fun y : EuclideanSpace ℝ (Fin m) ↦ Real.sqrt (‖y‖ ^ 2)) =
        fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖ from
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hpos.le] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

/-- Exact Fréchet derivative of `trialFunVal m hm hR a` at every point of $\mathbb{R}^m$. -/
theorem hasFDerivAt_trialFunVal (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (trialFunVal m hm hR a) (innerSL ℝ (trialGradVal m hm hR a x)) x := by
  set Y := radialDivExtension m hm hR
  have hY_c1 := contDiff_one_radialDivExtension m hm hR
  by_cases hx : x = 0
  · subst hx
    rw [trialGradVal_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    have hY_cont : ContinuousAt Y ‖(0 : EuclideanSpace ℝ (Fin m))‖ :=
      hY_c1.continuous.continuousAt
    have hcomp : ContinuousAt (fun y : EuclideanSpace ℝ (Fin m) ↦ Y ‖y‖) 0 :=
      hY_cont.comp continuous_norm.continuousAt
    have hY0 : Y 0 = 1 := by
      simp [Y, hR.le]
    rcases Metric.continuousAt_iff.1 hcomp (c / (‖a‖ + 1)) (by positivity) with ⟨δ, hδ, hBall⟩
    rw [_root_.eventually_nhds_iff]
    refine ⟨ball 0 δ, fun y (hy : dist y 0 < δ) ↦ ?_, isOpen_ball, mem_ball_self hδ⟩
    have hdiff : |Y ‖y‖ - 1| < c / (‖a‖ + 1) := by
      simpa [Real.dist_eq, hY0] using hBall hy
    have hsub : trialFunVal m hm hR a (0 + y) - trialFunVal m hm hR a 0 -
        innerSL ℝ a y = (Y ‖y‖ - 1) * ⟪a, y⟫_ℝ := by
      rw [zero_add, trialFunVal_zero, sub_zero, trialFunVal_def, innerSL_apply_apply]
      ring
    rw [hsub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hinner : |⟪a, y⟫_ℝ| ≤ ‖a‖ * ‖y‖ := abs_real_inner_le_norm a y
    have hca : (c / (‖a‖ + 1)) * ‖a‖ ≤ c := by
      have h1 : ‖a‖ ≤ ‖a‖ + 1 := by linarith
      calc
        (c / (‖a‖ + 1)) * ‖a‖ ≤ (c / (‖a‖ + 1)) * (‖a‖ + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c := div_mul_cancel₀ _ (by positivity)
    calc
      |Y ‖y‖ - 1| * |⟪a, y⟫_ℝ| ≤ (c / (‖a‖ + 1)) * (‖a‖ * ‖y‖) :=
        mul_le_mul hdiff.le hinner (abs_nonneg _) (by positivity)
      _ = ((c / (‖a‖ + 1)) * ‖a‖) * ‖y‖ := by ring
      _ ≤ c * ‖y‖ := mul_le_mul_of_nonneg_right hca (norm_nonneg y)
  · have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x :=
      hasFDerivAt_euclideanNorm hx
    have hY_at : HasDerivAt Y (deriv Y ‖x‖) ‖x‖ :=
      (hY_c1.differentiable (by norm_num) ‖x‖).hasDerivAt
    have hcomp := hY_at.comp_hasFDerivAt x hnorm
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ ⟪a, y⟫_ℝ) (innerSL ℝ a) x :=
      (innerSL ℝ a).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ innerSL_apply_apply ℝ a y)
    have hmul := hcomp.mul hlin
    refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [trialGradVal_of_ne m hm hR a hx]
    dsimp only [Y]
    simp only [add_apply, smul_apply, Function.comp_apply, innerSL_apply_apply, smul_eq_mul,
      inner_add_left, real_inner_smul_left]
    ring

/-- Continuity of `trialGradVal m hm hR a` on all of $\mathbb{R}^m$. -/
theorem continuous_trialGradVal (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin m)) :
    Continuous (trialGradVal m hm hR a) := by
  set Y := radialDivExtension m hm hR
  have hY_c1 := contDiff_one_radialDivExtension m hm hR
  have hY_cont : Continuous Y := hY_c1.continuous
  have hdY_cont : Continuous (deriv Y) := (contDiff_one_iff_deriv.1 hY_c1).2
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hdY0 : ContinuousAt (deriv Y) 0 := hdY_cont.continuousAt
    obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.continuousAt_iff.1 hdY0 1 one_pos
    have hY0 : Y 0 = 1 := by simp [Y, hR.le]
    obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.continuousAt_iff.1 (hY_cont.continuousAt (x := (0 : ℝ)))
      (ε / (2 * (‖a‖ + 1))) (by positivity)
    let M : ℝ := |deriv Y 0| + 1
    have hM : 0 < M := by positivity
    let δ : ℝ := min (min δ₁ δ₂) (ε / (2 * (M * ‖a‖ + 1)))
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by positivity)
    refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
    rw [dist_zero_right] at hy
    by_cases hy0 : y = 0
    · subst hy0; simpa [dist_self] using hε
    · have hnorm_lt : ‖y‖ < δ := hy
      have h1 : ‖y‖ < δ₁ := hnorm_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : ‖y‖ < δ₂ := hnorm_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have h3 : ‖y‖ < ε / (2 * (M * ‖a‖ + 1)) := hnorm_lt.trans_le (min_le_right _ _)
      have hdY_le : |deriv Y ‖y‖| ≤ M := by
        have hd := hB₁ (x := ‖y‖)
          (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg y)] using h1)
        rw [Real.dist_eq] at hd
        linarith [abs_sub_abs_le_abs_sub (deriv Y ‖y‖) (deriv Y 0)]
      have hY_lt : |Y ‖y‖ - 1| < ε / (2 * (‖a‖ + 1)) := by
        simpa [Real.dist_eq, hY0] using
          hB₂ (x := ‖y‖) (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg y)] using h2)
      rw [dist_eq_norm, trialGradVal_zero, trialGradVal_of_ne m hm hR a hy0]
      have hdiff : Y ‖y‖ • a + (deriv Y ‖y‖ * (⟪a, y⟫_ℝ / ‖y‖)) • y - a =
          (Y ‖y‖ - 1) • a + (deriv Y ‖y‖ * (⟪a, y⟫_ℝ / ‖y‖)) • y := by
        rw [sub_smul, one_smul]
        abel
      rw [hdiff]
      have hnorm_y_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
      have ht1 : ‖(Y ‖y‖ - 1) • a‖ < ε / 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        by_cases ha0 : ‖a‖ = 0
        · simp [ha0, hε]
        · have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
          calc
            |Y ‖y‖ - 1| * ‖a‖ < (ε / (2 * (‖a‖ + 1))) * ‖a‖ :=
              mul_lt_mul_of_pos_right hY_lt ha_pos
            _ ≤ (ε / (2 * (‖a‖ + 1))) * (‖a‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = ε / 2 := by field_simp
      have ht2 : ‖(deriv Y ‖y‖ * (⟪a, y⟫_ℝ / ‖y‖)) • y‖ < ε / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hnorm_y_pos]
        have hinner : |⟪a, y⟫_ℝ| ≤ ‖a‖ * ‖y‖ := abs_real_inner_le_norm a y
        have hfrac : |deriv Y ‖y‖| * (|⟪a, y⟫_ℝ| / ‖y‖) * ‖y‖ = |deriv Y ‖y‖| * |⟪a, y⟫_ℝ| := by
          field_simp [hnorm_y_pos.ne']
        rw [hfrac]
        calc
          |deriv Y ‖y‖| * |⟪a, y⟫_ℝ| ≤ M * (‖a‖ * ‖y‖) :=
            mul_le_mul hdY_le hinner (abs_nonneg _) hM.le
          _ = (M * ‖a‖) * ‖y‖ := by ring
          _ ≤ (M * ‖a‖ + 1) * ‖y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)
          _ < (M * ‖a‖ + 1) * (ε / (2 * (M * ‖a‖ + 1))) :=
            mul_lt_mul_of_pos_left h3 (by positivity)
          _ = ε / 2 := by field_simp
      exact (norm_add_le _ _).trans_lt (by linarith)
  · have hev : trialGradVal m hm hR a =ᶠ[𝓝 x] fun y ↦
        Y ‖y‖ • a + (deriv Y ‖y‖ * (⟪a, y⟫_ℝ / ‖y‖)) • y := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
      exact trialGradVal_of_ne m hm hR a hy
    refine ContinuousAt.congr ?_ hev.symm
    have hdiv : ContinuousAt (fun y : EuclideanSpace ℝ (Fin m) ↦ ⟪a, y⟫_ℝ / ‖y‖) x :=
      ((innerSL ℝ a).continuous.continuousAt).div continuous_norm.continuousAt
        (norm_ne_zero_iff.2 hx)
    have hY1 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin m) ↦ Y ‖y‖) x :=
      hY_cont.continuousAt.comp continuous_norm.continuousAt
    have hY2 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin m) ↦ deriv Y ‖y‖) x :=
      hdY_cont.continuousAt.comp continuous_norm.continuousAt
    exact (hY1.smul continuousAt_const).add ((hY2.mul hdiv).smul continuousAt_id)

/-- `trialFunVal m hm hR a` is globally $C^1(\mathbb{R}^m)$. -/
theorem contDiff_one_trialFunVal (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ 1 (trialFunVal m hm hR a) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_trialFunVal m hm hR a x).differentiableAt, ?_⟩
  have heq : fderiv ℝ (trialFunVal m hm hR a) =
      fun x ↦ innerSL ℝ (trialGradVal m hm hR a x) :=
    funext fun x ↦ (hasFDerivAt_trialFunVal m hm hR a x).fderiv
  rw [heq]
  exact (innerSL ℝ (E := EuclideanSpace ℝ (Fin m))).continuous.comp
    (continuous_trialGradVal m hm hR a)

/-- Global uniform bound `|trialFunVal m hm hR a x| ≤ g(R) ‖a‖` on all of $\mathbb{R}^m$. -/
theorem norm_trialFunVal_le (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a x : EuclideanSpace ℝ (Fin m)) :
    |trialFunVal m hm hR a x| ≤ radialBallEigenfun m hm hR R * ‖a‖ := by
  by_cases hx : x = 0
  · subst hx
    rw [trialFunVal_zero, abs_zero]
    exact mul_nonneg (radialBallEigenfun_pos m hm hR R ⟨hR, le_rfl⟩).le (norm_nonneg a)
  · have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [trialFunVal_def, abs_mul]
    have hmul := mul_radialDivExtension_eq m hm hR hpos
    have hY_nn : 0 ≤ radialDivExtension m hm hR ‖x‖ :=
      (radialDivExtension_pos m hm hR (norm_nonneg x)).le
    have hG_le : radialExtension m hm hR ‖x‖ ≤ radialBallEigenfun m hm hR R := by
      rcases le_or_gt ‖x‖ R with hxR | hxR
      · rw [radialExtension_of_le m hm hR hxR]
        exact (strictMonoOn_radialBallEigenfun m hm hR).monotoneOn
          ⟨norm_nonneg x, hxR⟩ ⟨hR.le, le_rfl⟩ hxR
      · rw [radialExtension_of_gt m hm hR hxR]
    calc
      |radialDivExtension m hm hR ‖x‖| * |⟪a, x⟫_ℝ|
        = radialDivExtension m hm hR ‖x‖ * |⟪a, x⟫_ℝ| := by rw [abs_of_nonneg hY_nn]
      _ ≤ radialDivExtension m hm hR ‖x‖ * (‖a‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a x) hY_nn
      _ = (‖x‖ * radialDivExtension m hm hR ‖x‖) * ‖a‖ := by ring
      _ = radialExtension m hm hR ‖x‖ * ‖a‖ := by rw [hmul]
      _ ≤ radialBallEigenfun m hm hR R * ‖a‖ :=
          mul_le_mul_of_nonneg_right hG_le (norm_nonneg a)

/-- Global uniform bound on `‖trialGradVal m hm hR a x‖` across all of $\mathbb{R}^m$ (including
outside $B_R$ for unbounded domains). -/
theorem exists_bound_trialGradVal (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin m)) :
    ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin m), ‖trialGradVal m hm hR a x‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).exists_bound_of_continuousOn
      (continuous_trialGradVal m hm hR a).continuousOn
  let C₁ : ℝ := 2 * (radialBallEigenfun m hm hR R / R) * ‖a‖
  refine ⟨max C₀ C₁, fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ R with hxR | hxR
  · exact (hC₀ x (mem_closedBall_zero_iff.2 hxR)).trans (le_max_left _ _)
  · have hx0 : x ≠ 0 := by
      intro h0
      subst h0
      rw [norm_zero] at hxR
      linarith
    have hpos : 0 < ‖x‖ := hR.trans hxR
    have hY_eq : radialDivExtension m hm hR ‖x‖ = radialBallEigenfun m hm hR R / ‖x‖ :=
      radialDivExtension_of_gt m hm hR hxR
    have hdY_eq : deriv (radialDivExtension m hm hR) ‖x‖ =
        -(radialBallEigenfun m hm hR R / ‖x‖ ^ 2) := by
      have hev : radialDivExtension m hm hR =ᶠ[𝓝 ‖x‖] fun r ↦ radialBallEigenfun m hm hR R / r := by
        filter_upwards [isOpen_Ioi.mem_nhds hxR] with r hr
        exact radialDivExtension_of_gt m hm hR hr
      have hd : HasDerivAt (fun r : ℝ ↦ radialBallEigenfun m hm hR R / r)
          (-(radialBallEigenfun m hm hR R / ‖x‖ ^ 2)) ‖x‖ := by
        have h0 := (hasDerivAt_const ‖x‖ (radialBallEigenfun m hm hR R)).div
          (hasDerivAt_id' ‖x‖) hpos.ne'
        refine h0.congr_deriv ?_
        ring
      exact (hd.congr_of_eventuallyEq hev).deriv
    rw [trialGradVal_of_ne m hm hR a hx0, hY_eq, hdY_eq]
    have hgR : 0 ≤ radialBallEigenfun m hm hR R :=
      (radialBallEigenfun_pos m hm hR R ⟨hR, le_rfl⟩).le
    have h1 : ‖(radialBallEigenfun m hm hR R / ‖x‖) • a‖ ≤
        (radialBallEigenfun m hm hR R / R) * ‖a‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hgR hpos.le)]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hgR hR hxR.le) (norm_nonneg a)
    have h2 : ‖(-(radialBallEigenfun m hm hR R / ‖x‖ ^ 2) * (⟪a, x⟫_ℝ / ‖x‖)) • x‖ ≤
        (radialBallEigenfun m hm hR R / R) * ‖a‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (div_nonneg hgR (sq_nonneg ‖x‖)), abs_div, abs_of_pos hpos]
      have hinner : |⟪a, x⟫_ℝ| ≤ ‖a‖ * ‖x‖ := abs_real_inner_le_norm a x
      calc
        radialBallEigenfun m hm hR R / ‖x‖ ^ 2 * (|⟪a, x⟫_ℝ| / ‖x‖) * ‖x‖
          ≤ radialBallEigenfun m hm hR R / ‖x‖ ^ 2 * (‖a‖ * ‖x‖ / ‖x‖) * ‖x‖ := by gcongr
        _ = (radialBallEigenfun m hm hR R / ‖x‖) * ‖a‖ := by
            field_simp [hpos.ne']
        _ ≤ (radialBallEigenfun m hm hR R / R) * ‖a‖ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hgR hR hxR.le) (norm_nonneg a)
    have hle : ‖(radialBallEigenfun m hm hR R / ‖x‖) • a +
        (-(radialBallEigenfun m hm hR R / ‖x‖ ^ 2) * (⟪a, x⟫_ℝ / ‖x‖)) • x‖ ≤ C₁ := by
      calc
        ‖_‖ ≤ ‖(radialBallEigenfun m hm hR R / ‖x‖) • a‖ +
            ‖(-(radialBallEigenfun m hm hR R / ‖x‖ ^ 2) * (⟪a, x⟫_ℝ / ‖x‖)) • x‖ :=
          norm_add_le _ _
        _ ≤ (radialBallEigenfun m hm hR R / R) * ‖a‖ +
            (radialBallEigenfun m hm hR R / R) * ‖a‖ := add_le_add h1 h2
        _ = C₁ := by dsimp only [C₁]; ring
    exact hle.trans (le_max_right _ _)

/-- Exact orthogonal gradient splitting at any $x \ne 0$:
$\|\nabla v_a(x)\|^2 = G'(\|x\|)^2 \frac{\langle a, x \rangle^2}{\|x\|^2} +
Y_{\mathrm{ext}}(\|x\|)^2 \left(\|a\|^2 - \frac{\langle a, x \rangle^2}{\|x\|^2}\right)$. -/
theorem norm_sq_trialGradVal_eq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin m)) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    ‖trialGradVal m hm hR a x‖ ^ 2 =
      radialExtensionDeriv m hm hR ‖x‖ ^ 2 * (⟪a, x⟫_ℝ ^ 2 / ‖x‖ ^ 2) +
        radialDivExtension m hm hR ‖x‖ ^ 2 * (‖a‖ ^ 2 - ⟪a, x⟫_ℝ ^ 2 / ‖x‖ ^ 2) := by
  set r := ‖x‖
  have hr : 0 < r := norm_pos_iff.2 hx
  have hr0 : r ≠ 0 := hr.ne'
  set Y := radialDivExtension m hm hR
  set G' := radialExtensionDeriv m hm hR
  have hrel : r * deriv Y r + Y r = G' r := by
    have heq : (fun s : ℝ ↦ s * Y s) = radialExtension m hm hR := by
      ext s
      dsimp only [Y]
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · have h0 : s ≤ R := hs.le.trans hR.le
        rw [radialExtension_of_le m hm hR h0, radialDivExtension_of_le m hm hR h0,
          ← radialBallEigenfun_eq_mul_factor]
      · simp [radialExtension_of_le m hm hR hR.le]
      · exact mul_radialDivExtension_eq m hm hR hs
    have hd : HasDerivAt (fun s : ℝ ↦ s * Y s) (1 * Y r + r * deriv Y r) r :=
      (hasDerivAt_id' r).mul
        ((contDiff_one_radialDivExtension m hm hR).differentiable (by norm_num) r).hasDerivAt
    have hd' := hd.unique ((hasDerivAt_radialExtension m hm hR r).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ congrFun heq s))
    linarith
  let c : ℝ := ⟪a, x⟫_ℝ / r ^ 2
  let rad : EuclideanSpace ℝ (Fin m) := (G' r * c) • x
  let tan : EuclideanSpace ℝ (Fin m) := Y r • (a - c • x)
  have hsplit : trialGradVal m hm hR a x = rad + tan := by
    rw [trialGradVal_of_ne m hm hR a hx]
    dsimp only [rad, tan, c]
    rw [show radialDivExtension m hm hR ‖x‖ = Y r from rfl,
      show deriv (radialDivExtension m hm hR) ‖x‖ = deriv Y r from rfl,
      show ⟪a, x⟫_ℝ / ‖x‖ = ⟪a, x⟫_ℝ / r from rfl]
    rw [smul_sub, ← hrel, add_mul, add_smul, smul_smul]
    have hcoeff : deriv Y r * (⟪a, x⟫_ℝ / r) = r * deriv Y r * (⟪a, x⟫_ℝ / r ^ 2) := by
      field_simp [hr0]
    rw [hcoeff]
    abel
  have horth : ⟪rad, tan⟫_ℝ = 0 := by
    dsimp only [rad, tan, c]
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, show ‖x‖ = r from rfl, real_inner_comm x a,
      div_mul_cancel₀ _ (pow_ne_zero 2 hr0), sub_self, mul_zero, mul_zero]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  have hrad_sq : ‖rad‖ ^ 2 = G' r ^ 2 * (⟪a, x⟫_ℝ ^ 2 / r ^ 2) := by
    dsimp only [rad, c]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, show ‖x‖ = r from rfl]
    field_simp [hr0]
  have htan_sq : ‖tan‖ ^ 2 = Y r ^ 2 * (‖a‖ ^ 2 - ⟪a, x⟫_ℝ ^ 2 / r ^ 2) := by
    dsimp only [tan, c]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    congr 1
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      show ‖x‖ = r from rfl]
    field_simp [hr0]
    ring
  rw [hrad_sq, htan_sq]

/-- Bundle `trialFunVal m hm hR a` into `GaussianH1 m Ω` for every open
$\Omega \subseteq \mathbb{R}^m$ and direction vector $a \in \mathbb{R}^m$. -/
@[expose] def trialGaussianH1 (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m)) : GaussianH1 m Ω :=
  let μ := (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  let hv : MemLp (trialFunVal m hm hR a) 2 μ :=
    MemLp.of_bound
      ((contDiff_one_trialFunVal m hm hR a).continuous.aestronglyMeasurable)
      (radialBallEigenfun m hm hR R * ‖a‖)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact norm_trialFunVal_le m hm hR a x)
  let Cgrad : ℝ := Classical.choose (exists_bound_trialGradVal m hm hR a)
  have hCgrad : ∀ x, ‖trialGradVal m hm hR a x‖ ≤ Cgrad :=
    Classical.choose_spec (exists_bound_trialGradVal m hm hR a)
  let hg : MemLp (trialGradVal m hm hR a) 2 μ :=
    MemLp.of_bound (continuous_trialGradVal m hm hR a).aestronglyMeasurable Cgrad
      (ae_of_all _ hCgrad)
  GaussianH1.mk (hv.toLp (trialFunVal m hm hR a)) (hg.toLp (trialGradVal m hm hR a)) (by
    have hvol : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) ≪ μ :=
      (volume_absolutelyContinuous_gaussianMeasure m).restrict _
    have hdiff : HasWeakFDerivOn volume Ω (trialFunVal m hm hR a)
        (fun x ↦ innerSL ℝ (trialGradVal m hm hR a x)) :=
      LocallyLipschitzOn.hasWeakFDerivOn
        (((contDiff_one_trialFunVal m hm hR a).contDiffOn.locallyLipschitzOn convex_univ).mono
          (subset_univ _))
        (ae_of_all _ fun x _ ↦ hasFDerivAt_trialFunVal m hm hR a x)
    refine (hdiff.congr_ae (hvol hv.coeFn_toLp.symm)).congr_ae_deriv ?_
    filter_upwards [hvol hg.coeFn_toLp] with x hx
    rw [hx])

theorem value_trialGaussianH1_ae (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m)) :
    GaussianH1.value (trialGaussianH1 m hm hR Ω a) =ᵐ[
      (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      trialFunVal m hm hR a := by
  dsimp only [trialGaussianH1]
  rw [GaussianH1.value_mk]
  exact MemLp.coeFn_toLp _

theorem gradient_trialGaussianH1_ae (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m)) :
    GaussianH1.gradient (trialGaussianH1 m hm hR Ω a) =ᵐ[
      (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      trialGradVal m hm hR a := by
  dsimp only [trialGaussianH1]
  rw [GaussianH1.gradient_mk]
  exact MemLp.coeFn_toLp _

theorem trialGaussianH1_add (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) (a b : EuclideanSpace ℝ (Fin m)) :
    trialGaussianH1 m hm hR Ω (a + b) =
      trialGaussianH1 m hm hR Ω a + trialGaussianH1 m hm hR Ω b := by
  apply GaussianH1.ext_value
  apply Lp.ext
  have hadd : GaussianH1.value (trialGaussianH1 m hm hR Ω a + trialGaussianH1 m hm hR Ω b) =
      GaussianH1.value (trialGaussianH1 m hm hR Ω a) +
        GaussianH1.value (trialGaussianH1 m hm hR Ω b) := by
    rw [← GaussianH1.valueL_apply, map_add, GaussianH1.valueL_apply, GaussianH1.valueL_apply]
  rw [hadd]
  filter_upwards [value_trialGaussianH1_ae m hm hR Ω (a + b),
    Lp.coeFn_add (GaussianH1.value (trialGaussianH1 m hm hR Ω a))
      (GaussianH1.value (trialGaussianH1 m hm hR Ω b)),
    value_trialGaussianH1_ae m hm hR Ω a,
    value_trialGaussianH1_ae m hm hR Ω b] with x hxab hxp hxa hxb
  rw [hxab, hxp, Pi.add_apply, hxa, hxb, trialFunVal_add_left]

theorem trialGaussianH1_smul (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) (c : ℝ) (a : EuclideanSpace ℝ (Fin m)) :
    trialGaussianH1 m hm hR Ω (c • a) = c • trialGaussianH1 m hm hR Ω a := by
  apply GaussianH1.ext_value
  apply Lp.ext
  have hsmul : GaussianH1.value (c • trialGaussianH1 m hm hR Ω a) =
      c • GaussianH1.value (trialGaussianH1 m hm hR Ω a) := by
    rw [← GaussianH1.valueL_apply, map_smul, GaussianH1.valueL_apply]
  rw [hsmul]
  filter_upwards [value_trialGaussianH1_ae m hm hR Ω (c • a),
    Lp.coeFn_smul c (GaussianH1.value (trialGaussianH1 m hm hR Ω a)),
    value_trialGaussianH1_ae m hm hR Ω a] with x hxca hxp hxa
  rw [hxca, hxp, Pi.smul_apply, smul_eq_mul, hxa, trialFunVal_smul_left]

end TrialFunctions

/-! ### 3. Gaussian Orthogonal Isometry Helpers -/

section OrthogonalSymmetries

/-- Invariance of restricted Gaussian integrals under any linear isometry equivalence preserving
the measurable domain `s`. -/
theorem setIntegral_gaussian_comp_linearIsometryEquiv {m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    {s : Set (EuclideanSpace ℝ (Fin m))} (hs : MeasurableSet s) (hTs : T ⁻¹' s = s)
    (f : EuclideanSpace ℝ (Fin m) → F) :
    ∫ x in s, f (T x) ∂gaussianMeasure m = ∫ x in s, f x ∂gaussianMeasure m := by
  have hmp : MeasurePreserving T ((gaussianMeasure m).restrict s)
      ((gaussianMeasure m).restrict s) := by
    have hT : MeasurePreserving T (gaussianMeasure m) (gaussianMeasure m) :=
      ⟨T.continuous.measurable, by rw [gaussianMeasure_def]; exact stdGaussian_map T⟩
    have hpre := hT.restrict_preimage hs
    rw [hTs] at hpre
    exact hpre
  exact hmp.integral_comp T.toHomeomorph.toMeasurableEquiv.measurableEmbedding f

/-- Coordinate reflection across the $i$-th hyperplane $x_i \mapsto -x_i$. -/
@[expose] def coordNegEquiv (m : ℕ) (i : Fin m) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := WithLp.toLp 2 (fun j ↦ if j = i then -x j else x j)
  invFun x := WithLp.toLp 2 (fun j ↦ if j = i then -x j else x j)
  left_inv x := by ext j; dsimp; split_ifs <;> simp
  right_inv x := by ext j; dsimp; split_ifs <;> simp
  map_add' x y := by ext j; dsimp; split_ifs <;> simp; ring
  map_smul' c x := by ext j; dsimp; split_ifs <;> simp
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
    change ‖if j = i then -x j else x j‖ ^ 2 = ‖x j‖ ^ 2
    split_ifs <;> simp

@[simp]
theorem coordNegEquiv_apply (m : ℕ) (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    coordNegEquiv m i x j = if j = i then -x j else x j := rfl

@[simp]
theorem coordNegEquiv_involutive (m : ℕ) (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    coordNegEquiv m i (coordNegEquiv m i x) = x := by
  ext j
  rw [coordNegEquiv_apply, coordNegEquiv_apply]
  split_ifs <;> simp

@[simp]
theorem coordNegEquiv_single_self (m : ℕ) (i : Fin m) :
    coordNegEquiv m i (EuclideanSpace.single i (1 : ℝ)) = -EuclideanSpace.single i (1 : ℝ) := by
  ext j
  rw [coordNegEquiv_apply]
  by_cases hj : j = i
  · subst hj; simp
  · simp [EuclideanSpace.single, hj]

@[simp]
theorem coordNegEquiv_single_ne (m : ℕ) {i j : Fin m} (hij : j ≠ i) :
    coordNegEquiv m i (EuclideanSpace.single j (1 : ℝ)) = EuclideanSpace.single j (1 : ℝ) := by
  ext k
  rw [coordNegEquiv_apply]
  by_cases hk : k = i
  · subst hk; simp [EuclideanSpace.single, hij]
  · simp [EuclideanSpace.single, hk]

/-- Coordinate swap $e_i \leftrightarrow e_j$ as a linear isometry equivalence. -/
@[expose] def coordSwapEquiv (m : ℕ) (i j : Fin m) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

@[simp]
theorem coordSwapEquiv_apply (m : ℕ) (i j : Fin m) (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    coordSwapEquiv m i j x k = x ((Equiv.swap i j).symm k) := by
  simp [coordSwapEquiv, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

@[simp]
theorem coordSwapEquiv_single_left (m : ℕ) (i j : Fin m) :
    coordSwapEquiv m i j (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single j (1 : ℝ) := by
  simp [coordSwapEquiv]

theorem trialFunVal_coordNeg_self (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    trialFunVal m hm hR (EuclideanSpace.single i 1) (coordNegEquiv m i x) =
      -trialFunVal m hm hR (EuclideanSpace.single i 1) x := by
  have hinner : ⟪EuclideanSpace.single i (1 : ℝ), coordNegEquiv m i x⟫_ℝ =
      -⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ := by
    calc
      ⟪EuclideanSpace.single i (1 : ℝ), coordNegEquiv m i x⟫_ℝ
        = -⟪-EuclideanSpace.single i (1 : ℝ), coordNegEquiv m i x⟫_ℝ := by
            rw [inner_neg_left, neg_neg]
      _ = -⟪coordNegEquiv m i (EuclideanSpace.single i (1 : ℝ)), coordNegEquiv m i x⟫_ℝ := by
            rw [coordNegEquiv_single_self]
      _ = -⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ := by
            rw [(coordNegEquiv m i).inner_map_map]
  simp only [trialFunVal_def, LinearIsometryEquiv.norm_map, hinner, mul_neg]

theorem trialFunVal_coordNeg_ne (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {i j : Fin m} (hij : j ≠ i) (x : EuclideanSpace ℝ (Fin m)) :
    trialFunVal m hm hR (EuclideanSpace.single j 1) (coordNegEquiv m i x) =
      trialFunVal m hm hR (EuclideanSpace.single j 1) x := by
  have hinner : ⟪EuclideanSpace.single j (1 : ℝ), coordNegEquiv m i x⟫_ℝ =
      ⟪EuclideanSpace.single j (1 : ℝ), x⟫_ℝ := by
    calc
      ⟪EuclideanSpace.single j (1 : ℝ), coordNegEquiv m i x⟫_ℝ
        = ⟪coordNegEquiv m i (EuclideanSpace.single j (1 : ℝ)), coordNegEquiv m i x⟫_ℝ := by
            rw [coordNegEquiv_single_ne m hij]
      _ = ⟪EuclideanSpace.single j (1 : ℝ), x⟫_ℝ := (coordNegEquiv m i).inner_map_map _ _
  simp only [trialFunVal_def, LinearIsometryEquiv.norm_map, hinner]

theorem trialGradVal_coordNeg_self (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    trialGradVal m hm hR (EuclideanSpace.single i 1) (coordNegEquiv m i x) =
      -(coordNegEquiv m i (trialGradVal m hm hR (EuclideanSpace.single i 1) x)) := by
  by_cases hx : x = 0
  · subst hx
    simp [map_zero, coordNegEquiv_single_self]
  · have hTx : coordNegEquiv m i x ≠ 0 :=
      fun h ↦ hx ((coordNegEquiv m i).injective (h.trans (map_zero _).symm))
    have hinner : ⟪EuclideanSpace.single i (1 : ℝ), coordNegEquiv m i x⟫_ℝ =
        -⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ := by
      calc
        ⟪EuclideanSpace.single i (1 : ℝ), coordNegEquiv m i x⟫_ℝ
          = -⟪-EuclideanSpace.single i (1 : ℝ), coordNegEquiv m i x⟫_ℝ := by
              rw [inner_neg_left, neg_neg]
        _ = -⟪coordNegEquiv m i (EuclideanSpace.single i (1 : ℝ)), coordNegEquiv m i x⟫_ℝ := by
              rw [coordNegEquiv_single_self]
        _ = -⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ := by
              rw [(coordNegEquiv m i).inner_map_map]
    rw [trialGradVal_of_ne m hm hR _ hTx, trialGradVal_of_ne m hm hR _ hx, map_add, map_smul,
      map_smul, coordNegEquiv_single_self, LinearIsometryEquiv.norm_map, hinner, smul_neg,
      neg_add, neg_div, mul_neg, neg_smul, neg_neg]

theorem trialGradVal_coordNeg_ne (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {i j : Fin m} (hij : j ≠ i) (x : EuclideanSpace ℝ (Fin m)) :
    trialGradVal m hm hR (EuclideanSpace.single j 1) (coordNegEquiv m i x) =
      coordNegEquiv m i (trialGradVal m hm hR (EuclideanSpace.single j 1) x) := by
  by_cases hx : x = 0
  · subst hx
    simp [map_zero, coordNegEquiv_single_ne m hij]
  · have hTx : coordNegEquiv m i x ≠ 0 :=
      fun h ↦ hx ((coordNegEquiv m i).injective (h.trans (map_zero _).symm))
    have hinner : ⟪EuclideanSpace.single j (1 : ℝ), coordNegEquiv m i x⟫_ℝ =
        ⟪EuclideanSpace.single j (1 : ℝ), x⟫_ℝ := by
      calc
        ⟪EuclideanSpace.single j (1 : ℝ), coordNegEquiv m i x⟫_ℝ
          = ⟪coordNegEquiv m i (EuclideanSpace.single j (1 : ℝ)), coordNegEquiv m i x⟫_ℝ := by
              rw [coordNegEquiv_single_ne m hij]
        _ = ⟪EuclideanSpace.single j (1 : ℝ), x⟫_ℝ := (coordNegEquiv m i).inner_map_map _ _
    rw [trialGradVal_of_ne m hm hR _ hTx, trialGradVal_of_ne m hm hR _ hx, map_add, map_smul,
      map_smul, coordNegEquiv_single_ne m hij, LinearIsometryEquiv.norm_map, hinner]

theorem trialFunVal_coordSwap (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (i j : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    trialFunVal m hm hR (EuclideanSpace.single j 1) (coordSwapEquiv m i j x) =
      trialFunVal m hm hR (EuclideanSpace.single i 1) x := by
  have hinner : ⟪EuclideanSpace.single j (1 : ℝ), coordSwapEquiv m i j x⟫_ℝ =
      ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ := by
    calc
      ⟪EuclideanSpace.single j (1 : ℝ), coordSwapEquiv m i j x⟫_ℝ
        = ⟪coordSwapEquiv m i j (EuclideanSpace.single i (1 : ℝ)), coordSwapEquiv m i j x⟫_ℝ := by
            rw [coordSwapEquiv_single_left]
      _ = ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ := (coordSwapEquiv m i j).inner_map_map _ _
  simp only [trialFunVal_def, LinearIsometryEquiv.norm_map, hinner]

theorem trialGradVal_coordSwap (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (i j : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    trialGradVal m hm hR (EuclideanSpace.single j 1) (coordSwapEquiv m i j x) =
      coordSwapEquiv m i j (trialGradVal m hm hR (EuclideanSpace.single i 1) x) := by
  by_cases hx : x = 0
  · subst hx
    simp [map_zero]
  · have hTx : coordSwapEquiv m i j x ≠ 0 :=
      fun h ↦ hx ((coordSwapEquiv m i j).injective (h.trans (map_zero _).symm))
    have hinner : ⟪EuclideanSpace.single j (1 : ℝ), coordSwapEquiv m i j x⟫_ℝ =
        ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ := by
      calc
        ⟪EuclideanSpace.single j (1 : ℝ), coordSwapEquiv m i j x⟫_ℝ
          = ⟪coordSwapEquiv m i j (EuclideanSpace.single i (1 : ℝ)),
              coordSwapEquiv m i j x⟫_ℝ := by rw [coordSwapEquiv_single_left]
        _ = ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ := (coordSwapEquiv m i j).inner_map_map _ _
    rw [trialGradVal_of_ne m hm hR _ hTx, trialGradVal_of_ne m hm hR _ hx, map_add, map_smul,
      map_smul, coordSwapEquiv_single_left, LinearIsometryEquiv.norm_map, hinner]

end OrthogonalSymmetries

end Papers.arxiv_2503_15813

end
