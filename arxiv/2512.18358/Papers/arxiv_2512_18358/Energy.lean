module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau and Hansol Park,
   "Ground states and phase transitions for an aggregation model with fast diffusion on sphere",
   arXiv:2512.18358 (v1), https://arxiv.org/abs/2512.18358v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.CapMeasure
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Aggregation-Diffusion Free Energy on the Unit Sphere and Admissible Measures

This module formalizes the fast-diffusion aggregation free energy functional on the unit sphere
`S^d ⊆ ℝ^{d+1}`, its center-of-mass reformulations, orthogonal invariance, uniform lower bound,
and mixed absolutely-continuous/single-Dirac probability measures in `P_sym(S^d)`.

## Main declarations

* `Papers.arxiv_2512_18358.sphereAcDensity`,
  `Papers.arxiv_2512_18358.sphereBarycenter`,
  `Papers.arxiv_2512_18358.densityBarycenter`: absolutely continuous density `ρ`, center of
  mass `c_μ` and `c_ρ`, orthogonal equivariance, and `‖c_μ‖ = 1 ↔ ∃ x₀, μ = δ_{x₀}`.
* `Papers.arxiv_2512_18358.sphereFastDiffusionEnergy`,
  `Papers.arxiv_2512_18358.IsGlobalEnergyMinimizer`: free energy `E[μ]`, dipolar and
  center-of-mass forms, orthogonal invariance, uniform lower bound, and global minimizers.
* `Papers.arxiv_2512_18358.IsSphereProbDensity`,
  `Papers.arxiv_2512_18358.acSphereMeasure`,
  `Papers.arxiv_2512_18358.mixedSphereMeasure`,
  `Papers.arxiv_2512_18358.admissibleSymSet`: mixed measures `α δ_{x₀} + (1 - α) ρ dS` and
  the aligned admissible set `P_sym(S^d)`.

## Source correspondence

* `Sphere-fast_diffusion_Final.tex` (`arXiv:2512.18358v1`):
  - `\label{energy-sphere}`,
    `\label{eqn:energy-s}`: `sphereAcDensity`, `sphereBarycenter`, `densityBarycenter`,
    `norm_sphereBarycenter_sq_eq_double_integral_inner`, `sphereFastDiffusionEnergy`,
    `IsGlobalEnergyMinimizer`, `sphereFastDiffusionEnergy_eq_inner_form`,
    `sphereFastDiffusionEnergy_eq_barycenter_form`.
  - `\label{eqn:Psym}`, `\label{eqn:energy-mu-s2}`: `IsSphereProbDensity`,
    `acSphereMeasure`, `mixedSphereMeasure`, `admissibleSymSet`,
    `sphereBarycenter_mixedSphereMeasure`, `sphereFastDiffusionEnergy_mixedSphereMeasure`,
    `sphereFastDiffusionEnergy_mixedSphereMeasure_aligned`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_18358

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

local notation3 "E(" d ")" => EuclideanSpace ℝ (Fin (d + 1))
local notation3 "S(" d ")" => sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation3 "dS(" d ")" => (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

/-! ### Surface-measure helpers and orthogonal maps -/

section SphereHelpers

private lemma nontrivial_euclideanFinSucc (d : ℕ) : Nontrivial E(d) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)

theorem neZero_toSphere_euclideanFinSucc (d : ℕ) : NeZero dS(d) :=
  have := nontrivial_euclideanFinSucc d
  ⟨Measure.toSphere_ne_zero _⟩

theorem toSphere_univ_eq_ofReal_vol (d : ℕ) :
    dS(d) univ = ENNReal.ofReal (TauCeti.roundSphereVolume d) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one,
    ← TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]

theorem toSphere_real_univ_eq_vol (d : ℕ) :
    dS(d).real univ = TauCeti.roundSphereVolume d := by
  rw [measureReal_def, toSphere_univ_eq_ofReal_vol,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos d).le]

theorem mutuallySingular_dirac_toSphere {d : ℕ} (hd : 1 ≤ d) (x₀ : S(d)) :
    Measure.dirac x₀ ⟂ₘ dS(d) := by
  have h := TauCeti.Probability.uniformSphereMeasure_singleton (E := E(d))
    (by rw [finrank_euclideanSpace_fin]; omega) x₀
  rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero] at h
  refine ⟨{x₀}ᶜ, (measurableSet_singleton x₀).compl, by simp, ?_⟩
  simpa only [compl_compl] using h.resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

private def sphereIso {d : ℕ} (R : E(d) ≃ₗᵢ[ℝ] E(d)) : S(d) ≃ᵐ S(d) where
  toFun := Subtype.map R fun _ hx ↦ by simpa only [mem_sphere_zero_iff_norm, R.norm_map] using hx
  invFun := Subtype.map R.symm fun _ hx ↦ by
    simpa only [mem_sphere_zero_iff_norm, R.symm.norm_map] using hx
  left_inv x := Subtype.ext (R.symm_apply_apply _)
  right_inv x := Subtype.ext (R.apply_symm_apply _)
  measurable_toFun := R.continuous.measurable.subtype_map
    (fun _ hx ↦ by simpa only [mem_sphere_zero_iff_norm, R.norm_map] using hx)
  measurable_invFun := R.symm.continuous.measurable.subtype_map
    (fun _ hx ↦ by simpa only [mem_sphere_zero_iff_norm, R.symm.norm_map] using hx)

private lemma sphereIso_coe {d : ℕ} (R : E(d) ≃ₗᵢ[ℝ] E(d)) (x : S(d)) :
    (sphereIso R x : E(d)) = R (x : E(d)) := rfl

private lemma sphereIso_eq_subtypeMap {d : ℕ} (R : E(d) ≃ₗᵢ[ℝ] E(d))
    (h : ∀ x ∈ sphere (0 : E(d)) 1, R x ∈ sphere (0 : E(d)) 1) :
    (sphereIso R : S(d) → S(d)) = Subtype.map R h := rfl

private lemma sphereIso_symm_eq {d : ℕ} (R : E(d) ≃ₗᵢ[ℝ] E(d)) :
    (sphereIso R).symm = sphereIso R.symm := rfl

private lemma measurePreserving_sphereIso {d : ℕ} (R : E(d) ≃ₗᵢ[ℝ] E(d)) :
    MeasurePreserving (sphereIso R) dS(d) dS(d) :=
  ⟨(sphereIso R).measurable, by
    rw [sphereIso_eq_subtypeMap R (fun _ hx ↦ by simpa using hx), R.map_toSphere,
      R.measurePreserving.map_eq]⟩

private lemma map_withDensity_sphereIso {d : ℕ} (R : E(d) ≃ₗᵢ[ℝ] E(d)) (f : S(d) → ℝ≥0∞) :
    (dS(d).withDensity f).map (sphereIso R) = dS(d).withDensity (f ∘ (sphereIso R).symm) := by
  let ge := sphereIso R; have hmp := measurePreserving_sphereIso R; ext A hA
  rw [Measure.map_apply ge.measurable hA, withDensity_apply _ (ge.measurable hA),
    withDensity_apply _ hA, ← lintegral_indicator (ge.measurable hA), ← lintegral_indicator hA]
  conv_rhs => rw [← hmp.map_eq, ge.measurableEmbedding.lintegral_map]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : ge x ∈ A
  · simp [indicator_of_mem hx, indicator_of_mem (show x ∈ ge ⁻¹' A from hx), ge]
  · simp [indicator_of_notMem hx, indicator_of_notMem (show x ∉ ge ⁻¹' A from hx)]

theorem measurePreserving_subtypeMap_linearIsometryEquiv {d : ℕ} (R : E(d) ≃ₗᵢ[ℝ] E(d)) :
    MeasurePreserving (Subtype.map R fun _ hx ↦ by simpa using hx) dS(d) dS(d) :=
  measurePreserving_sphereIso R

theorem measurableEmbedding_subtypeMap_linearIsometryEquiv {d : ℕ} (R : E(d) ≃ₗᵢ[ℝ] E(d)) :
    MeasurableEmbedding (Subtype.map R (fun _ hx ↦ by simpa using hx) : S(d) → S(d)) := by
  change MeasurableEmbedding (sphereIso R)
  exact (sphereIso R).measurableEmbedding

theorem map_withDensity_subtypeMap_linearIsometryEquiv {d : ℕ} (R : E(d) ≃ₗᵢ[ℝ] E(d))
    (f : S(d) → ℝ≥0∞) :
    (dS(d).withDensity f).map (Subtype.map R fun _ hx ↦ by simpa using hx) =
      dS(d).withDensity (fun x ↦ f (Subtype.map R.symm (fun _ hx ↦ by simpa using hx) x)) :=
  map_withDensity_sphereIso R f

theorem integrable_coe_sphere (d : ℕ) (μ : Measure S(d)) [IsFiniteMeasure μ] :
    Integrable (fun x : S(d) ↦ (x : E(d))) μ :=
  Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by simp [norm_eq_of_mem_sphere])

theorem integrable_rpow_of_integrable_nonneg {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {f : α → ℝ} (hf_nn : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hf_int : Integrable f ν) {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) :
    Integrable (fun x ↦ f x ^ m) ν := by
  refine ((integrable_const (1 : ℝ)).add hf_int).mono'
    (hf_int.1.aemeasurable.pow_const m).aestronglyMeasurable (hf_nn.mono fun x hnn ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn m), Pi.add_apply]
  rcases le_or_gt (f x) 1 with hle | hgt
  · linarith [Real.rpow_le_one hnn hle hm₀.le]
  · have h1 := Real.rpow_le_rpow_of_exponent_le hgt.le hm₁.le; rw [Real.rpow_one] at h1; linarith

end SphereHelpers

/-! ### Absolutely continuous sphere density -/

section SphereAcDensity

/-- Density `ρ` of the absolutely continuous part of `μ` on `S^d` wrt `volume.toSphere`. -/
def sphereAcDensity (d : ℕ) (μ : Measure S(d)) (x : S(d)) : ℝ := (μ.rnDeriv dS(d) x).toReal

theorem sphereAcDensity_def (d : ℕ) (μ : Measure S(d)) (x : S(d)) :
    sphereAcDensity d μ x = (μ.rnDeriv dS(d) x).toReal := by rfl

theorem sphereAcDensity_nonneg (d : ℕ) (μ : Measure S(d)) (x : S(d)) :
    0 ≤ sphereAcDensity d μ x := ENNReal.toReal_nonneg

@[fun_prop]
theorem measurable_sphereAcDensity (d : ℕ) (μ : Measure S(d)) :
    Measurable (sphereAcDensity d μ) := (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- For a finite measure `μ` on `S^d`, `sphereAcDensity d μ` is `volume.toSphere`-integrable. -/
theorem integrable_sphereAcDensity (d : ℕ) (μ : Measure S(d)) [IsFiniteMeasure μ] :
    Integrable (sphereAcDensity d μ) dS(d) :=
  integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top _ _).ne

/-- The surface integral of `sphereAcDensity d μ` equals the total minus singular mass of `μ`. -/
theorem integral_sphereAcDensity_eq (d : ℕ) (μ : Measure S(d)) [IsFiniteMeasure μ] :
    ∫ x, sphereAcDensity d μ x ∂dS(d) = μ.real Set.univ - (μ.singularPart dS(d)).real Set.univ :=
  Measure.integral_toReal_rnDeriv'

/-- For any probability measure `μ` on `S^d`, `∫ sphereAcDensity d μ dS ≤ 1`. -/
theorem integral_sphereAcDensity_le_one (d : ℕ) (μ : Measure S(d)) [IsProbabilityMeasure μ] :
    ∫ x, sphereAcDensity d μ x ∂dS(d) ≤ 1 := by
  rw [integral_sphereAcDensity_eq, probReal_univ]
  linarith [measureReal_nonneg (μ := μ.singularPart dS(d)) (s := Set.univ)]

/-- For a finite measure `μ` on `S^d` and `0 < m < 1`, `sphereAcDensity d μ · ^ m` is integrable. -/
theorem integrable_rpow_sphereAcDensity (d : ℕ) (μ : Measure S(d)) [IsFiniteMeasure μ]
    {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) : Integrable (fun x ↦ sphereAcDensity d μ x ^ m) dS(d) :=
  integrable_rpow_of_integrable_nonneg (Eventually.of_forall (sphereAcDensity_nonneg d μ))
    (integrable_sphereAcDensity d μ) hm₀ hm₁

/-- Concavity bound `∫ ρ(x)^m dS ≤ (∫ ρ(x) dS)^m * |S^d|^{1 - m}` for `0 < m < 1`. -/
theorem integral_rpow_sphereAcDensity_le (d : ℕ) (μ : Measure S(d)) [IsFiniteMeasure μ]
    {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) :
    ∫ x, sphereAcDensity d μ x ^ m ∂dS(d) ≤
      (∫ x, sphereAcDensity d μ x ∂dS(d)) ^ m * TauCeti.roundSphereVolume d ^ (1 - m) := by
  have := neZero_toSphere_euclideanFinSucc d
  have hj := (Real.concaveOn_rpow hm₀.le hm₁.le).le_map_average
    (Real.continuous_rpow_const hm₀.le).continuousOn isClosed_Ici
    (Eventually.of_forall (sphereAcDensity_nonneg d μ))
    (integrable_sphereAcDensity d μ) (integrable_rpow_sphereAcDensity d μ hm₀ hm₁)
  simp only [average_eq, smul_eq_mul, toSphere_real_univ_eq_vol] at hj
  set V := TauCeti.roundSphereVolume d; have hV := TauCeti.roundSphereVolume_pos d
  rw [Real.mul_rpow (inv_nonneg.mpr hV.le) (integral_nonneg (sphereAcDensity_nonneg d μ))] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hV.le
  rw [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul] at hmul
  have hVpow : V * V⁻¹ ^ m = V ^ (1 - m) := by
    rw [Real.inv_rpow hV.le, Real.rpow_sub hV, Real.rpow_one, div_eq_mul_inv]
  exact hmul.trans_eq (by
    calc V * (V⁻¹ ^ m * (∫ x, sphereAcDensity d μ x ∂dS(d)) ^ m)
        = (∫ x, sphereAcDensity d μ x ∂dS(d)) ^ m * (V * V⁻¹ ^ m) := by ring
      _ = _ := by rw [hVpow])

/-- In dimension `d ≥ 1`, a Dirac delta mass on `S^d` has zero absolutely continuous density a.e. -/
theorem sphereAcDensity_dirac_ae_eq_zero {d : ℕ} (hd : 1 ≤ d) (x₀ : S(d)) :
    sphereAcDensity d (Measure.dirac x₀) =ᵐ[dS(d)] 0 :=
  (mutuallySingular_dirac_toSphere hd x₀).rnDeriv_ae_eq_zero.mono fun _ hx ↦ by
    simp [sphereAcDensity_def, hx]

/-- The absolutely continuous density of `uniformSphereMeasure` on `S^d` equals `|S^d|⁻¹` a.e. -/
theorem sphereAcDensity_uniformSphereMeasure_ae_eq (d : ℕ) :
    sphereAcDensity d (TauCeti.Probability.uniformSphereMeasure E(d)) =ᵐ[dS(d)]
      fun _ ↦ (TauCeti.roundSphereVolume d)⁻¹ := by
  rw [TauCeti.Probability.uniformSphereMeasure_def]
  have htop : (dS(d) univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by
    have := neZero_toSphere_euclideanFinSucc d
    exact Measure.measure_univ_ne_zero.mpr (NeZero.ne _))
  filter_upwards [Measure.rnDeriv_smul_left_of_ne_top' dS(d) dS(d) (hr := htop),
    dS(d).rnDeriv_self] with x hx₁ hx₂
  rw [sphereAcDensity_def, hx₁, Pi.smul_apply, hx₂, smul_eq_mul, mul_one,
    toSphere_univ_eq_ofReal_vol, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos d).le]

/-- For an a.e. nonnegative integrable `ρ`, `sphereAcDensity` of `ρ dS` recovers `ρ` a.e. -/
theorem sphereAcDensity_withDensity_ae_eq (d : ℕ) {ρ : S(d) → ℝ}
    (hρ_nn : ∀ᵐ x ∂dS(d), 0 ≤ ρ x) (hρ_int : Integrable ρ dS(d)) :
    sphereAcDensity d (dS(d).withDensity fun x ↦ ENNReal.ofReal (ρ x)) =ᵐ[dS(d)] ρ := by
  filter_upwards [Measure.rnDeriv_withDensity₀ dS(d) hρ_int.1.aemeasurable.ennreal_ofReal, hρ_nn]
    with x hx hnn using by rw [sphereAcDensity_def, hx, ENNReal.toReal_ofReal hnn]

private lemma haveLebesgueDecomposition_map_sphereIso {d : ℕ} (R : E(d) ≃ₗᵢ[ℝ] E(d))
    {μ : Measure S(d)} (h : μ.HaveLebesgueDecomposition dS(d)) :
    (μ.map (sphereIso R)).HaveLebesgueDecomposition dS(d) ∧
    (μ.rnDeriv dS(d)) ∘ (sphereIso R).symm =ᵐ[dS(d)] (μ.map (sphereIso R)).rnDeriv dS(d) := by
  let ge := sphereIso R; have hmp := measurePreserving_sphereIso R
  obtain ⟨hmeas, ⟨S, hS_m, hS_sing, hS_dS⟩, hdecomp⟩ :=
    Measure.haveLebesgueDecomposition_spec μ dS(d)
  have hsing : (μ.singularPart dS(d)).map ge ⟂ₘ dS(d) := ⟨ge.symm ⁻¹' S, ge.symm.measurable hS_m,
    by rw [Measure.map_apply ge.measurable (ge.symm.measurable hS_m),
      show ge ⁻¹' (ge.symm ⁻¹' S) = S by ext x; simp, hS_sing],
    by rw [← hmp.map_eq, Measure.map_apply ge.measurable (ge.symm.measurable hS_m).compl,
      show ge ⁻¹' (ge.symm ⁻¹' S)ᶜ = Sᶜ by ext x; simp, hS_dS]⟩
  have hadd : μ.map ge =
      (μ.singularPart dS(d)).map ge + dS(d).withDensity ((μ.rnDeriv dS(d)) ∘ ge.symm) := by
    conv_lhs => rw [hdecomp]; rw [Measure.map_add _ _ ge.measurable, map_withDensity_sphereIso]
  exact ⟨⟨⟨((μ.singularPart dS(d)).map ge, (μ.rnDeriv dS(d)) ∘ ge.symm),
    hmeas.comp ge.symm.measurable, hsing, hadd⟩⟩,
    Measure.eq_rnDeriv (hmeas.comp ge.symm.measurable) hsing hadd⟩

/-- Orthogonal pushforward equivariance of `sphereAcDensity` under `R : E(d) ≃ₗᵢ[ℝ] E(d)`. -/
theorem sphereAcDensity_map_linearIsometryEquiv (d : ℕ) (R : E(d) ≃ₗᵢ[ℝ] E(d)) (μ : Measure S(d)) :
    sphereAcDensity d (μ.map (Subtype.map R fun _ hx ↦ by simpa using hx)) =ᵐ[dS(d)]
      fun x ↦ sphereAcDensity d μ (Subtype.map R.symm (fun _ hx ↦ by simpa using hx) x) := by
  rw [← sphereIso_eq_subtypeMap R, ← sphereIso_eq_subtypeMap R.symm, ← sphereIso_symm_eq R]
  by_cases h : μ.HaveLebesgueDecomposition dS(d)
  · exact (haveLebesgueDecomposition_map_sphereIso R h).2.mono fun _ hx ↦
      congrArg ENNReal.toReal hx.symm
  · have h' : ¬ (μ.map (sphereIso R)).HaveLebesgueDecomposition dS(d) := fun hm ↦ by
      have hback := (haveLebesgueDecomposition_map_sphereIso R.symm hm).1
      rw [← sphereIso_symm_eq R, (sphereIso R).map_symm_map] at hback; exact h hback
    have hrn1 := Measure.rnDeriv_of_not_haveLebesgueDecomposition h
    have hrn2 := Measure.rnDeriv_of_not_haveLebesgueDecomposition h'
    exact Eventually.of_forall fun _ ↦ by simp [sphereAcDensity_def, hrn1, hrn2]

end SphereAcDensity

/-! ### Center of mass on the unit sphere -/

section SphereBarycenter

/-- Euclidean center of mass `c_μ = ∫_{S^d} x dμ(x) ∈ ℝ^{d+1}` of a measure `μ` on `S^d`. -/
def sphereBarycenter (d : ℕ) (μ : Measure S(d)) : E(d) := ∫ x, (x : E(d)) ∂μ

theorem sphereBarycenter_def (d : ℕ) (μ : Measure S(d)) :
    sphereBarycenter d μ = ∫ x, (x : E(d)) ∂μ := by rfl

/-- Euclidean center of mass `c_ρ = ∫_{S^d} ρ(x) x dS(x) ∈ ℝ^{d+1}` of a density `ρ` on `S^d`. -/
def densityBarycenter (d : ℕ) (ρ : S(d) → ℝ) : E(d) := ∫ x, ρ x • (x : E(d)) ∂dS(d)

theorem densityBarycenter_def (d : ℕ) (ρ : S(d) → ℝ) :
    densityBarycenter d ρ = ∫ x, ρ x • (x : E(d)) ∂dS(d) := by rfl

@[simp, grind =]
theorem sphereBarycenter_dirac (d : ℕ) (x₀ : S(d)) :
    sphereBarycenter d (Measure.dirac x₀) = (x₀ : E(d)) := by
  rw [sphereBarycenter_def, integral_dirac _ x₀]

@[simp, grind =]
theorem sphereBarycenter_uniformSphereMeasure (d : ℕ) :
    sphereBarycenter d (TauCeti.Probability.uniformSphereMeasure E(d)) = 0 := by
  rw [sphereBarycenter_def]; exact TauCeti.Probability.integral_coe_uniformSphereMeasure

theorem sphereBarycenter_add (d : ℕ) (μ ν : Measure S(d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    sphereBarycenter d (μ + ν) = sphereBarycenter d μ + sphereBarycenter d ν := by
  rw [sphereBarycenter_def, sphereBarycenter_def, sphereBarycenter_def]
  exact integral_add_measure (integrable_coe_sphere d μ) (integrable_coe_sphere d ν)

theorem sphereBarycenter_smul (d : ℕ) {c : ℝ} (hc : 0 ≤ c) (μ : Measure S(d)) :
    sphereBarycenter d (ENNReal.ofReal c • μ) = c • sphereBarycenter d μ := by
  rw [sphereBarycenter_def, sphereBarycenter_def, integral_smul_measure, ENNReal.toReal_ofReal hc]

theorem sphereBarycenter_map_linearIsometryEquiv (d : ℕ) (R : E(d) ≃ₗᵢ[ℝ] E(d))
    (μ : Measure S(d)) :
    sphereBarycenter d (μ.map (Subtype.map R fun _ hx ↦ by simpa using hx)) =
      R (sphereBarycenter d μ) := by
  rw [sphereBarycenter_def, sphereBarycenter_def,
    integral_map (R.continuous.measurable.subtype_map _).aemeasurable
      continuous_subtype_val.aestronglyMeasurable]
  simp only [Subtype.map_coe]; exact R.toContinuousLinearEquiv.integral_comp_comm _

theorem sphereBarycenter_withDensity_eq_densityBarycenter (d : ℕ) {ρ : S(d) → ℝ}
    (hρ_nn : ∀ᵐ x ∂dS(d), 0 ≤ ρ x) (hρ_int : Integrable ρ dS(d)) :
    sphereBarycenter d (dS(d).withDensity fun x ↦ ENNReal.ofReal (ρ x)) =
      densityBarycenter d ρ := by
  rw [sphereBarycenter_def, densityBarycenter_def,
    integral_withDensity_eq_integral_toReal_smul₀ hρ_int.1.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hρ_nn.mono fun x hx ↦ by dsimp only; rw [ENNReal.toReal_ofReal hx])

theorem norm_sphereBarycenter_le_one (d : ℕ) (μ : Measure S(d)) [IsProbabilityMeasure μ] :
    ‖sphereBarycenter d μ‖ ≤ 1 := by
  rw [sphereBarycenter_def]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [norm_eq_of_mem_sphere])

/-- Double inner-product representation `‖c_μ‖² = ∬_{S^d × S^d} ⟪x, y⟫ dμ(x) dμ(y)`. -/
theorem norm_sphereBarycenter_sq_eq_double_integral_inner (d : ℕ) (μ : Measure S(d))
    [IsFiniteMeasure μ] :
    ‖sphereBarycenter d μ‖ ^ 2 = ∫ x, (∫ y, inner ℝ (x : E(d)) (y : E(d)) ∂μ) ∂μ := by
  have hint := integrable_coe_sphere d μ; rw [← real_inner_self_eq_norm_sq, sphereBarycenter_def]
  have hleft : inner ℝ (∫ x, (x : E(d)) ∂μ) (∫ y, (y : E(d)) ∂μ) =
      ∫ x, inner ℝ (x : E(d)) (∫ y, (y : E(d)) ∂μ) ∂μ := by
    rw [real_inner_comm]
    simpa [real_inner_comm] using ((innerSL ℝ (∫ y, (y : E(d)) ∂μ)).integral_comp_comm hint).symm
  rw [hleft]
  exact integral_congr_ae (Eventually.of_forall fun x ↦
    ((innerSL ℝ (x : E(d))).integral_comp_comm hint).symm)

/-- A probability measure `μ` on `S^d` satisfies `‖c_μ‖ = 1` iff `μ` is a Dirac delta mass. -/
theorem norm_sphereBarycenter_eq_one_iff_exists_dirac (d : ℕ) (μ : Measure S(d))
    [IsProbabilityMeasure μ] :
    ‖sphereBarycenter d μ‖ = 1 ↔ ∃ x₀ : S(d), μ = Measure.dirac x₀ := by
  refine ⟨fun hnorm ↦ ?_, fun ⟨x₀, hx₀⟩ ↦ by
    rw [hx₀, sphereBarycenter_dirac, norm_eq_of_mem_sphere]⟩
  let z : S(d) := ⟨sphereBarycenter d μ, mem_sphere_zero_iff_norm.mpr hnorm⟩
  let g : S(d) → ℝ := fun x ↦ inner ℝ (z : E(d)) (x : E(d))
  let f : S(d) → ℝ := fun x ↦ 1 - g x
  have hf_eq : ∀ x, f x = ‖(x : E(d)) - (z : E(d))‖ ^ 2 / 2 := fun x ↦ by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere z]
    dsimp only [f, g]; rw [real_inner_comm (x : E(d)) (z : E(d))]; ring
  have hg_int : Integrable g μ := (innerSL ℝ (z : E(d))).integrable_comp (integrable_coe_sphere d μ)
  have hf_zero : ∫ x, f x ∂μ = 0 := by
    have h1 := (innerSL ℝ (z : E(d))).integral_comp_comm (integrable_coe_sphere d μ)
    rw [← sphereBarycenter_def] at h1
    change ∫ x, g x ∂μ = inner ℝ (sphereBarycenter d μ) (sphereBarycenter d μ) at h1
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow] at h1
    change ∫ x, (1 - g x) ∂μ = 0
    rw [integral_sub (integrable_const (1 : ℝ)) hg_int, integral_const, probReal_univ, smul_eq_mul,
      mul_one, h1, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg (f := f) (fun x ↦ by rw [hf_eq]; positivity)
    ((integrable_const 1).sub hg_int)).mp hf_zero
  have hcompl : μ ({z}ᶜ) = 0 := by
    have hae_eq : ∀ᵐ x ∂μ, x = z := hae.mono fun x hx ↦ by
      change f x = 0 at hx; rw [hf_eq] at hx
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))))
    rw [ae_iff] at hae_eq; rwa [show ({z}ᶜ : Set _) = {a | ¬ a = z} from rfl]
  refine ⟨z, Measure.ext fun A hA ↦ ?_⟩
  by_cases hzA : z ∈ A
  · have hAc : μ Aᶜ = 0 := measure_mono_null (show Aᶜ ⊆ ({z} : Set S(d))ᶜ from
      fun y hy hzy ↦ hy (hzy ▸ hzA)) hcompl
    have huniv : μ A + μ Aᶜ = 1 := by rw [measure_add_measure_compl hA, measure_univ]
    rw [hAc, add_zero] at huniv
    rw [huniv, Measure.dirac_apply' z hA, indicator_of_mem hzA, Pi.one_apply]
  · rw [measure_mono_null (show A ⊆ ({z} : Set S(d))ᶜ from fun y hy hzy ↦ hzA (hzy ▸ hy)) hcompl,
      Measure.dirac_apply' z hA, indicator_of_notMem hzA]

end SphereBarycenter

/-! ### Fast-diffusion aggregation free energy and global minimizers -/

section Energy

/-- Fast-diffusion aggregation free energy functional
`E[μ] = (1 / (m - 1)) ∫_{S^d} ρ(x)^m dS(x) + (κ / 4) ∬_{S^d × S^d} ‖x - y‖² dμ(x) dμ(y)`. -/
def sphereFastDiffusionEnergy (d : ℕ) (m κ : ℝ) (μ : Measure S(d)) : ℝ :=
  1 / (m - 1) * (∫ x, sphereAcDensity d μ x ^ m ∂dS(d)) +
    κ / 4 * ∫ x, (∫ y, ‖(x : E(d)) - (y : E(d))‖ ^ 2 ∂μ) ∂μ

theorem sphereFastDiffusionEnergy_def (d : ℕ) (m κ : ℝ) (μ : Measure S(d)) :
    sphereFastDiffusionEnergy d m κ μ = 1 / (m - 1) * (∫ x, sphereAcDensity d μ x ^ m ∂dS(d)) +
        κ / 4 * ∫ x, (∫ y, ‖(x : E(d)) - (y : E(d))‖ ^ 2 ∂μ) ∂μ := by rfl

/-- Global energy minimizer predicate on `P(S^d)` for `sphereFastDiffusionEnergy d m κ`. -/
def IsGlobalEnergyMinimizer (d : ℕ) (m κ : ℝ) (μ : Measure S(d)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ ν : Measure S(d), IsProbabilityMeasure ν →
    sphereFastDiffusionEnergy d m κ μ ≤ sphereFastDiffusionEnergy d m κ ν

theorem isGlobalEnergyMinimizer_def (d : ℕ) (m κ : ℝ) (μ : Measure S(d)) :
    IsGlobalEnergyMinimizer d m κ μ =
      (IsProbabilityMeasure μ ∧ ∀ ν : Measure S(d), IsProbabilityMeasure ν →
        sphereFastDiffusionEnergy d m κ μ ≤ sphereFastDiffusionEnergy d m κ ν) := by rfl

@[simp, grind =]
theorem isGlobalEnergyMinimizer_iff (d : ℕ) (m κ : ℝ) {μ : Measure S(d)} :
    IsGlobalEnergyMinimizer d m κ μ ↔
      IsProbabilityMeasure μ ∧ ∀ ν : Measure S(d), IsProbabilityMeasure ν →
        sphereFastDiffusionEnergy d m κ μ ≤ sphereFastDiffusionEnergy d m κ ν := Iff.rfl

/-- Dipolar inner-product representation of `sphereFastDiffusionEnergy` on `P(S^d)`. -/
theorem sphereFastDiffusionEnergy_eq_inner_form (d : ℕ) (m κ : ℝ) (μ : Measure S(d))
    [IsProbabilityMeasure μ] :
    sphereFastDiffusionEnergy d m κ μ = 1 / (m - 1) * (∫ x, sphereAcDensity d μ x ^ m ∂dS(d)) -
        κ / 2 * (∫ x, (∫ y, inner ℝ (x : E(d)) (y : E(d)) ∂μ) ∂μ) + κ / 2 := by
  have hint_coe := integrable_coe_sphere d μ
  have hinner_eq : ∀ x : S(d), (∫ y, ‖(x : E(d)) - (y : E(d))‖ ^ 2 ∂μ) =
      2 - 2 * ∫ y, inner ℝ (x : E(d)) (y : E(d)) ∂μ := fun x ↦ by
    have hcon : (fun y : S(d) ↦ ‖(x : E(d)) - (y : E(d))‖ ^ 2) =
        fun y : S(d) ↦ 2 - 2 * inner ℝ (x : E(d)) (y : E(d)) := by
      ext y; rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]; ring
    have hy_int : Integrable (fun y : S(d) ↦ inner ℝ (x : E(d)) (y : E(d))) μ :=
      (innerSL ℝ (x : E(d))).integrable_comp hint_coe
    rw [hcon, integral_sub (integrable_const 2) (hy_int.const_mul 2), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  have hx_int : Integrable (fun x : S(d) ↦ ∫ y, inner ℝ (x : E(d)) (y : E(d)) ∂μ) μ := by
    have hcon : (fun x : S(d) ↦ ∫ y, inner ℝ (x : E(d)) (y : E(d)) ∂μ) =
        fun x : S(d) ↦ inner ℝ (sphereBarycenter d μ) (x : E(d)) := by
      ext x; rw [real_inner_comm, sphereBarycenter_def]
      exact (innerSL ℝ (x : E(d))).integral_comp_comm hint_coe
    rw [hcon]; exact (innerSL ℝ (sphereBarycenter d μ)).integrable_comp hint_coe
  rw [sphereFastDiffusionEnergy_def]; simp_rw [hinner_eq]
  rw [integral_sub (integrable_const 2) (hx_int.const_mul 2), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul]; ring

/-- Center-of-mass representation `E[μ] = (1 / (m - 1)) ∫ ρ(x)^m dS - (κ / 2) ‖c_μ‖² + κ / 2`. -/
theorem sphereFastDiffusionEnergy_eq_barycenter_form (d : ℕ) (m κ : ℝ) (μ : Measure S(d))
    [IsProbabilityMeasure μ] :
    sphereFastDiffusionEnergy d m κ μ = 1 / (m - 1) * (∫ x, sphereAcDensity d μ x ^ m ∂dS(d)) -
        κ / 2 * ‖sphereBarycenter d μ‖ ^ 2 + κ / 2 := by
  rw [sphereFastDiffusionEnergy_eq_inner_form, ← norm_sphereBarycenter_sq_eq_double_integral_inner]

/-- Orthogonal invariance of `sphereFastDiffusionEnergy` under `R : E(d) ≃ₗᵢ[ℝ] E(d)`. -/
theorem sphereFastDiffusionEnergy_map_linearIsometryEquiv (d : ℕ) (m κ : ℝ)
    (R : E(d) ≃ₗᵢ[ℝ] E(d)) (μ : Measure S(d)) :
    sphereFastDiffusionEnergy d m κ (μ.map (Subtype.map R fun _ hx ↦ by simpa using hx)) =
      sphereFastDiffusionEnergy d m κ μ := by
  rw [← sphereIso_eq_subtypeMap R]; let ge := sphereIso R
  have hent : ∫ x, sphereAcDensity d (μ.map ge) x ^ m ∂dS(d) =
      ∫ x, sphereAcDensity d μ x ^ m ∂dS(d) := by
    have hdens := sphereAcDensity_map_linearIsometryEquiv d R μ
    rw [← sphereIso_eq_subtypeMap R, ← sphereIso_eq_subtypeMap R.symm] at hdens
    rw [integral_congr_ae (hdens.mono fun x hx ↦ congrArg (· ^ m) hx)]
    exact (measurePreserving_sphereIso R.symm).integral_comp
      (sphereIso R.symm).measurableEmbedding (fun y ↦ sphereAcDensity d μ y ^ m)
  have hint : ∫ x, (∫ y, ‖(x : E(d)) - (y : E(d))‖ ^ 2 ∂(μ.map ge)) ∂(μ.map ge) =
      ∫ x, (∫ y, ‖(x : E(d)) - (y : E(d))‖ ^ 2 ∂μ) ∂μ := by
    rw [ge.measurableEmbedding.integral_map]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [ge.measurableEmbedding.integral_map]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [sphereIso_coe, sphereIso_coe, ← R.map_sub, R.norm_map]
  rw [sphereFastDiffusionEnergy_def, sphereFastDiffusionEnergy_def, hent, hint]

/-- Global energy minimizers are preserved under orthogonal pushforwards on `S^d`. -/
theorem isGlobalEnergyMinimizer_map_linearIsometryEquiv (d : ℕ) (m κ : ℝ)
    (R : E(d) ≃ₗᵢ[ℝ] E(d)) {μ : Measure S(d)} (hμ : IsGlobalEnergyMinimizer d m κ μ) :
    IsGlobalEnergyMinimizer d m κ (μ.map (Subtype.map R fun _ hx ↦ by simpa using hx)) := by
  have := hμ.1
  have hprob : IsProbabilityMeasure (μ.map (sphereIso R)) := ⟨by
    rw [Measure.map_apply (sphereIso R).measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [← sphereIso_eq_subtypeMap R, isGlobalEnergyMinimizer_iff]
  refine ⟨hprob, fun ν hν ↦ ?_⟩
  rw [sphereIso_eq_subtypeMap R (fun _ hx ↦ by simpa using hx),
    sphereFastDiffusionEnergy_map_linearIsometryEquiv]
  exact hμ.2 ν hν

/-- Equivalence of `IsGlobalEnergyMinimizer` under orthogonal pushforwards on `S^d`. -/
theorem isGlobalEnergyMinimizer_map_linearIsometryEquiv_iff (d : ℕ) (m κ : ℝ)
    (R : E(d) ≃ₗᵢ[ℝ] E(d)) {μ : Measure S(d)} :
    IsGlobalEnergyMinimizer d m κ (μ.map (Subtype.map R fun _ hx ↦ by simpa using hx)) ↔
      IsGlobalEnergyMinimizer d m κ μ := by
  refine ⟨fun h ↦ ?_, isGlobalEnergyMinimizer_map_linearIsometryEquiv d m κ R⟩
  have h' := isGlobalEnergyMinimizer_map_linearIsometryEquiv d m κ R.symm h
  rw [← sphereIso_eq_subtypeMap R, ← sphereIso_eq_subtypeMap R.symm, ← sphereIso_symm_eq R] at h'
  rwa [(sphereIso R).map_symm_map] at h'

/-- In dimension `d ≥ 1` with `0 < m`, `E[δ_{x₀}] = 0`. -/
theorem sphereFastDiffusionEnergy_dirac {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m) (κ : ℝ)
    (x₀ : S(d)) : sphereFastDiffusionEnergy d m κ (Measure.dirac x₀) = 0 := by
  rw [sphereFastDiffusionEnergy_eq_barycenter_form, sphereBarycenter_dirac, norm_eq_of_mem_sphere]
  have hae : (fun x ↦ sphereAcDensity d (Measure.dirac x₀) x ^ m) =ᵐ[dS(d)] 0 :=
    (sphereAcDensity_dirac_ae_eq_zero hd x₀).mono fun _ hx ↦ by
      dsimp only; rw [hx, Pi.zero_apply, Real.zero_rpow hm₀.ne']
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero]; ring

/-- Exact free energy `E[σ] = (1 / (m - 1)) |S^d|^{1 - m} + κ / 2` of the uniform sphere measure. -/
theorem sphereFastDiffusionEnergy_uniformSphereMeasure (d : ℕ) (m κ : ℝ) :
    sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) =
      1 / (m - 1) * TauCeti.roundSphereVolume d ^ (1 - m) + κ / 2 := by
  have := nontrivial_euclideanFinSucc d
  rw [sphereFastDiffusionEnergy_eq_barycenter_form, sphereBarycenter_uniformSphereMeasure,
    norm_zero, integral_congr_ae ((sphereAcDensity_uniformSphereMeasure_ae_eq d).mono
      fun _ hx ↦ congrArg (· ^ m) hx), integral_const, smul_eq_mul, toSphere_real_univ_eq_vol]
  have hV := TauCeti.roundSphereVolume_pos d
  have hpow : TauCeti.roundSphereVolume d * (TauCeti.roundSphereVolume d)⁻¹ ^ m =
      TauCeti.roundSphereVolume d ^ (1 - m) := by
    rw [Real.inv_rpow hV.le, Real.rpow_sub hV, Real.rpow_one, div_eq_mul_inv]
  rw [hpow]; ring

/-- Uniform lower bound `(1 / (m - 1)) |S^d|^{1 - m} ≤ E[μ]` for `0 < m < 1`, `0 ≤ κ`. -/
theorem le_sphereFastDiffusionEnergy (d : ℕ) {m κ : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hκ : 0 ≤ κ)
    (μ : Measure S(d)) [IsProbabilityMeasure μ] :
    1 / (m - 1) * TauCeti.roundSphereVolume d ^ (1 - m) ≤ sphereFastDiffusionEnergy d m κ μ := by
  rw [sphereFastDiffusionEnergy_eq_barycenter_form]
  have hcm : ‖sphereBarycenter d μ‖ ^ 2 ≤ 1 := by
    nlinarith [norm_sphereBarycenter_le_one d μ, norm_nonneg (sphereBarycenter d μ)]
  have hint_le : ∫ x, sphereAcDensity d μ x ^ m ∂dS(d) ≤ TauCeti.roundSphereVolume d ^ (1 - m) := by
    have h1 := integral_rpow_sphereAcDensity_le d μ hm₀ hm₁
    have h2 := Real.rpow_le_one (integral_nonneg (sphereAcDensity_nonneg d μ))
      (integral_sphereAcDensity_le_one d μ) hm₀.le
    have hV := Real.rpow_nonneg (TauCeti.roundSphereVolume_pos d).le (1 - m)
    exact h1.trans (by nlinarith)
  have hent := mul_le_mul_of_nonpos_left hint_le
    (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith) : 1 / (m - 1) ≤ 0)
  nlinarith

/-- For `0 < m < 1` and `0 ≤ κ`, `sphereFastDiffusionEnergy d m κ` is bounded below on `P(S^d)`. -/
theorem bddBelow_sphereFastDiffusionEnergy (d : ℕ) {m κ : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hκ : 0 ≤ κ) :
    BddBelow (sphereFastDiffusionEnergy d m κ '' {μ : Measure S(d) | IsProbabilityMeasure μ}) :=
  ⟨1 / (m - 1) * TauCeti.roundSphereVolume d ^ (1 - m),
    fun _ ⟨μ, hμ, h⟩ ↦ h ▸ @le_sphereFastDiffusionEnergy d m κ hm₀ hm₁ hκ μ hμ⟩

end Energy

/-! ### Absolutely continuous and single-delta mixed probability measures -/

section MixedSphereMeasure

/-- Probability density predicate on `S^d` with respect to `volume.toSphere`. -/
def IsSphereProbDensity (d : ℕ) (ρ : S(d) → ℝ) : Prop :=
  (∀ᵐ x ∂dS(d), 0 ≤ ρ x) ∧ Integrable ρ dS(d) ∧ ∫ x, ρ x ∂dS(d) = 1

theorem isSphereProbDensity_def (d : ℕ) (ρ : S(d) → ℝ) : IsSphereProbDensity d ρ =
      ((∀ᵐ x ∂dS(d), 0 ≤ ρ x) ∧ Integrable ρ dS(d) ∧ ∫ x, ρ x ∂dS(d) = 1) := by rfl

@[simp, grind =]
theorem isSphereProbDensity_iff (d : ℕ) {ρ : S(d) → ℝ} : IsSphereProbDensity d ρ ↔
      (∀ᵐ x ∂dS(d), 0 ≤ ρ x) ∧ Integrable ρ dS(d) ∧ ∫ x, ρ x ∂dS(d) = 1 := Iff.rfl

/-- Absolutely continuous measure `ρ dS` on `S^d` associated to a density `ρ : S^d → ℝ`. -/
def acSphereMeasure (d : ℕ) (ρ : S(d) → ℝ) : Measure S(d) :=
  dS(d).withDensity fun x ↦ ENNReal.ofReal (ρ x)

theorem acSphereMeasure_def (d : ℕ) (ρ : S(d) → ℝ) :
    acSphereMeasure d ρ = dS(d).withDensity fun x ↦ ENNReal.ofReal (ρ x) := by rfl

/-- Single-delta mixed measure `μ_α = α δ_{x₀} + (1 - α) ρ dS` on `S^d`. -/
def mixedSphereMeasure (d : ℕ) (α : ℝ) (x₀ : S(d)) (ρ : S(d) → ℝ) : Measure S(d) :=
  ENNReal.ofReal α • Measure.dirac x₀ + ENNReal.ofReal (1 - α) • acSphereMeasure d ρ

theorem mixedSphereMeasure_def (d : ℕ) (α : ℝ) (x₀ : S(d)) (ρ : S(d) → ℝ) :
    mixedSphereMeasure d α x₀ ρ =
      ENNReal.ofReal α • Measure.dirac x₀ + ENNReal.ofReal (1 - α) • acSphereMeasure d ρ := by rfl

/-- Aligned admissible set `P_sym(S^d)` of mixed measures `α δ_{x₀} + (1 - α) ρ dS` with
`0 ≤ α < 1`, `ρ ∈ P_ac(S^d)`, and `c_ρ = ‖c_ρ‖ x₀`. -/
def admissibleSymSet (d : ℕ) (x₀ : S(d)) : Set (Measure S(d)) :=
  {μ | ∃ α ρ, 0 ≤ α ∧ α < 1 ∧ IsSphereProbDensity d ρ ∧
    densityBarycenter d ρ = ‖densityBarycenter d ρ‖ • (x₀ : E(d)) ∧
    μ = mixedSphereMeasure d α x₀ ρ}

theorem admissibleSymSet_def (d : ℕ) (x₀ : S(d)) :
    admissibleSymSet d x₀ = {μ | ∃ α ρ, 0 ≤ α ∧ α < 1 ∧ IsSphereProbDensity d ρ ∧
      densityBarycenter d ρ = ‖densityBarycenter d ρ‖ • (x₀ : E(d)) ∧
      μ = mixedSphereMeasure d α x₀ ρ} := by rfl

@[simp, grind =]
theorem mem_admissibleSymSet_iff (d : ℕ) (x₀ : S(d)) {μ : Measure S(d)} :
    μ ∈ admissibleSymSet d x₀ ↔ ∃ α ρ, 0 ≤ α ∧ α < 1 ∧ IsSphereProbDensity d ρ ∧
      densityBarycenter d ρ = ‖densityBarycenter d ρ‖ • (x₀ : E(d)) ∧
      μ = mixedSphereMeasure d α x₀ ρ := Iff.rfl

theorem isProbabilityMeasure_acSphereMeasure (d : ℕ) {ρ : S(d) → ℝ} (hρ : IsSphereProbDensity d ρ) :
    IsProbabilityMeasure (acSphereMeasure d ρ) where
  measure_univ := by
    rw [acSphereMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ.2.1 hρ.1, hρ.2.2, ENNReal.ofReal_one]

theorem isProbabilityMeasure_mixedSphereMeasure (d : ℕ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (x₀ : S(d)) {ρ : S(d) → ℝ} (hρ : IsSphereProbDensity d ρ) :
    IsProbabilityMeasure (mixedSphereMeasure d α x₀ ρ) where
  measure_univ := by
    have := isProbabilityMeasure_acSphereMeasure d hρ
    rw [mixedSphereMeasure_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add hα₀ (sub_nonneg.mpr hα₁), add_sub_cancel, ENNReal.ofReal_one]

@[simp, grind =]
theorem mixedSphereMeasure_zero (d : ℕ) (x₀ : S(d)) (ρ : S(d) → ℝ) :
    mixedSphereMeasure d 0 x₀ ρ = acSphereMeasure d ρ := by simp [mixedSphereMeasure_def]

@[simp, grind =]
theorem mixedSphereMeasure_one (d : ℕ) (x₀ : S(d)) (ρ : S(d) → ℝ) :
    mixedSphereMeasure d 1 x₀ ρ = Measure.dirac x₀ := by simp [mixedSphereMeasure_def]

theorem sphereAcDensity_acSphereMeasure_ae_eq (d : ℕ) {ρ : S(d) → ℝ}
    (hρ : IsSphereProbDensity d ρ) : sphereAcDensity d (acSphereMeasure d ρ) =ᵐ[dS(d)] ρ :=
  sphereAcDensity_withDensity_ae_eq d hρ.1 hρ.2.1

theorem sphereAcDensity_mixedSphereMeasure_ae_eq {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα₁ : α ≤ 1)
    (x₀ : S(d)) {ρ : S(d) → ℝ} (hρ : IsSphereProbDensity d ρ) :
    sphereAcDensity d (mixedSphereMeasure d α x₀ ρ) =ᵐ[dS(d)] fun x ↦ (1 - α) * ρ x := by
  have := isProbabilityMeasure_acSphereMeasure d hρ
  have : IsFiniteMeasure (ENNReal.ofReal (1 - α) • acSphereMeasure d ρ) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal α • Measure.dirac x₀) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hadd := Measure.rnDeriv_add_of_mutuallySingular
    (ENNReal.ofReal (1 - α) • acSphereMeasure d ρ) (ENNReal.ofReal α • Measure.dirac x₀) dS(d)
    ((mutuallySingular_dirac_toSphere hd x₀).smul (ENNReal.ofReal α))
  have hcomm : mixedSphereMeasure d α x₀ ρ =
      ENNReal.ofReal (1 - α) • acSphereMeasure d ρ + ENNReal.ofReal α • Measure.dirac x₀ := by
    rw [mixedSphereMeasure_def, add_comm (ENNReal.ofReal α • Measure.dirac x₀)]
  filter_upwards [hadd, Measure.rnDeriv_smul_left_of_ne_top' (acSphereMeasure d ρ) dS(d)
    (r := ENNReal.ofReal (1 - α)) ENNReal.ofReal_ne_top,
    Measure.rnDeriv_withDensity₀ dS(d) hρ.2.1.1.aemeasurable.ennreal_ofReal, hρ.1]
    with x hx₁ hx₂ hx₃ hnn
  rw [hcomm, sphereAcDensity_def, hx₁, hx₂, Pi.smul_apply, acSphereMeasure_def, hx₃, smul_eq_mul,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hα₁),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hα₁) hnn)]

theorem sphereBarycenter_acSphereMeasure (d : ℕ) {ρ : S(d) → ℝ} (hρ : IsSphereProbDensity d ρ) :
    sphereBarycenter d (acSphereMeasure d ρ) = densityBarycenter d ρ :=
  sphereBarycenter_withDensity_eq_densityBarycenter d hρ.1 hρ.2.1

/-- Center-of-mass formula `c_{μ_α} = α x₀ + (1 - α) c_ρ` for `mixedSphereMeasure d α x₀ ρ`. -/
theorem sphereBarycenter_mixedSphereMeasure (d : ℕ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (x₀ : S(d)) {ρ : S(d) → ℝ} (hρ : IsSphereProbDensity d ρ) :
    sphereBarycenter d (mixedSphereMeasure d α x₀ ρ) =
      α • (x₀ : E(d)) + (1 - α) • densityBarycenter d ρ := by
  have := isProbabilityMeasure_acSphereMeasure d hρ
  have : IsFiniteMeasure (ENNReal.ofReal α • Measure.dirac x₀) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal (1 - α) • acSphereMeasure d ρ) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [mixedSphereMeasure_def, sphereBarycenter_add, sphereBarycenter_smul d hα₀,
    sphereBarycenter_smul d (sub_nonneg.mpr hα₁), sphereBarycenter_dirac,
    sphereBarycenter_acSphereMeasure d hρ]

theorem sphereFastDiffusionEnergy_acSphereMeasure (d : ℕ) (m κ : ℝ) {ρ : S(d) → ℝ}
    (hρ : IsSphereProbDensity d ρ) :
    sphereFastDiffusionEnergy d m κ (acSphereMeasure d ρ) =
      1 / (m - 1) * (∫ x, ρ x ^ m ∂dS(d)) - κ / 2 * ‖densityBarycenter d ρ‖ ^ 2 + κ / 2 := by
  have := isProbabilityMeasure_acSphereMeasure d hρ
  rw [sphereFastDiffusionEnergy_eq_barycenter_form, sphereBarycenter_acSphereMeasure d hρ]
  exact congrArg (fun t ↦ 1 / (m - 1) * t - κ / 2 * ‖densityBarycenter d ρ‖ ^ 2 + κ / 2)
    (integral_congr_ae ((sphereAcDensity_acSphereMeasure_ae_eq d hρ).mono
      fun _ hx ↦ congrArg (· ^ m) hx))

/-- Free energy formula for a single-delta mixed probability measure (`d ≥ 1`). -/
theorem sphereFastDiffusionEnergy_mixedSphereMeasure {d : ℕ} (hd : 1 ≤ d) (m κ : ℝ) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (x₀ : S(d)) {ρ : S(d) → ℝ} (hρ : IsSphereProbDensity d ρ) :
    sphereFastDiffusionEnergy d m κ (mixedSphereMeasure d α x₀ ρ) =
      1 / (m - 1) * (∫ x, (1 - α) ^ m * ρ x ^ m ∂dS(d)) -
        κ / 2 * ‖sphereBarycenter d (mixedSphereMeasure d α x₀ ρ)‖ ^ 2 + κ / 2 := by
  have := isProbabilityMeasure_mixedSphereMeasure d hα₀ hα₁ x₀ hρ
  rw [sphereFastDiffusionEnergy_eq_barycenter_form]
  refine congrArg (fun t ↦ 1 / (m - 1) * t -
    κ / 2 * ‖sphereBarycenter d (mixedSphereMeasure d α x₀ ρ)‖ ^ 2 + κ / 2) (integral_congr_ae ?_)
  filter_upwards [sphereAcDensity_mixedSphereMeasure_ae_eq hd hα₁ x₀ hρ, hρ.1] with x hx hnn
  rw [hx, Real.mul_rpow (sub_nonneg.mpr hα₁) hnn]

/-- Free energy formula for an aligned mixed probability measure (`c_ρ = ‖c_ρ‖ x₀`, `d ≥ 1`). -/
theorem sphereFastDiffusionEnergy_mixedSphereMeasure_aligned {d : ℕ} (hd : 1 ≤ d) (m κ : ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (x₀ : S(d)) {ρ : S(d) → ℝ} (hρ : IsSphereProbDensity d ρ)
    (halign : densityBarycenter d ρ = ‖densityBarycenter d ρ‖ • (x₀ : E(d))) :
    sphereFastDiffusionEnergy d m κ (mixedSphereMeasure d α x₀ ρ) =
      1 / (m - 1) * (∫ x, (1 - α) ^ m * ρ x ^ m ∂dS(d)) -
        κ / 2 * (α ^ 2 + 2 * α * (1 - α) * ‖densityBarycenter d ρ‖ +
          (1 - α) ^ 2 * ‖densityBarycenter d ρ‖ ^ 2) + κ / 2 := by
  set r : ℝ := ‖densityBarycenter d ρ‖
  have hnorm : ‖sphereBarycenter d (mixedSphereMeasure d α x₀ ρ)‖ ^ 2 = (α + (1 - α) * r) ^ 2 := by
    rw [sphereBarycenter_mixedSphereMeasure d hα₀ hα₁ x₀ hρ, halign, smul_smul, ← add_smul,
      norm_smul, norm_eq_of_mem_sphere x₀, mul_one, Real.norm_eq_abs, sq_abs]
  rw [sphereFastDiffusionEnergy_mixedSphereMeasure hd m κ hα₀ hα₁ x₀ hρ, hnorm]; ring

theorem isSphereProbDensity_comp_linearIsometryEquiv {d : ℕ} (R : E(d) ≃ₗᵢ[ℝ] E(d))
    {ρ : S(d) → ℝ} (hρ : IsSphereProbDensity d ρ) :
    IsSphereProbDensity d (ρ ∘ Subtype.map R fun _ hx ↦ by simpa using hx) := by
  have hmp := measurePreserving_subtypeMap_linearIsometryEquiv R
  have hemb := measurableEmbedding_subtypeMap_linearIsometryEquiv R
  refine ⟨hmp.quasiMeasurePreserving.ae hρ.1, (hmp.integrable_comp_emb hemb).mpr hρ.2.1, ?_⟩
  simpa only [Function.comp_apply] using (hmp.integral_comp hemb ρ).trans hρ.2.2

theorem densityBarycenter_comp_linearIsometryEquiv {d : ℕ} (R : E(d) ≃ₗᵢ[ℝ] E(d))
    {ρ : S(d) → ℝ} (hρ : IsSphereProbDensity d ρ) :
    densityBarycenter d (ρ ∘ Subtype.map R fun _ hx ↦ by simpa using hx) =
      R.symm (densityBarycenter d ρ) := by
  have hρ' := isSphereProbDensity_comp_linearIsometryEquiv R hρ
  have hmap : (acSphereMeasure d ρ).map (Subtype.map R.symm fun _ hx ↦ by simpa using hx) =
      acSphereMeasure d (ρ ∘ Subtype.map R fun _ hx ↦ by simpa using hx) := by
    rw [acSphereMeasure_def, acSphereMeasure_def,
      map_withDensity_subtypeMap_linearIsometryEquiv R.symm]
    congr 1
  rw [← sphereBarycenter_acSphereMeasure d hρ', ← hmap, ← sphereBarycenter_acSphereMeasure d hρ]
  exact sphereBarycenter_map_linearIsometryEquiv d R.symm (acSphereMeasure d ρ)

theorem isSphereProbDensity_unif (d : ℕ) :
    IsSphereProbDensity d (fun _ ↦ (TauCeti.roundSphereVolume d)⁻¹) :=
  have hV := TauCeti.roundSphereVolume_pos d
  ⟨Eventually.of_forall fun _ ↦ inv_nonneg.mpr hV.le, integrable_const _, by
    rw [integral_const, smul_eq_mul, toSphere_real_univ_eq_vol, mul_inv_cancel₀ hV.ne']⟩

theorem uniformSphereMeasure_eq_acSphereMeasure (d : ℕ) :
    TauCeti.Probability.uniformSphereMeasure E(d) =
      acSphereMeasure d (fun _ ↦ (TauCeti.roundSphereVolume d)⁻¹) := by
  have hV := TauCeti.roundSphereVolume_pos d
  rw [acSphereMeasure_def, TauCeti.Probability.uniformSphereMeasure_def,
    toSphere_univ_eq_ofReal_vol, ← ENNReal.ofReal_inv_of_pos hV]
  ext A hA; rw [withDensity_apply _ hA, setLIntegral_const, smul_apply, smul_eq_mul]

theorem densityBarycenter_unif (d : ℕ) :
    densityBarycenter d (fun _ ↦ (TauCeti.roundSphereVolume d)⁻¹) = 0 := by
  rw [← sphereBarycenter_acSphereMeasure d (isSphereProbDensity_unif d),
    ← uniformSphereMeasure_eq_acSphereMeasure d, sphereBarycenter_uniformSphereMeasure]

end MixedSphereMeasure

end Papers.arxiv_2512_18358

end
