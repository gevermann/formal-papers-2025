/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "An \textsf{AT1} phase-field framework for quasi-static anti-plane shear fracture: Unifying
   $\xi$-based adaptivity and nonlinear strain energy density function", arXiv:2506.23249 (v1),
   https://arxiv.org/abs/2506.23249. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23249.ModeIIIReduction

import TauCeti.Analysis.BoundedVariation.WeakDerivative
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Sharp and Regularized Energy Functionals for Strain-Limiting Brittle Fracture

Formalization of Sections 2.3 and 2.4 (`\eqref{eq:tenergy}`–`\label{reg:energya}` and
`\label{reg:energy}`) of Fernando and Mallikarjunaiah (`arXiv:2506.23249v1`,
`P2-MPF-SMM.tex`): sharp modified Francfort–Marigo fracture
energy, `AT1` phase-field regularization with constant length scale, and three-field adaptive
energy functional.

## Main declarations

- **Sharp density & nullity**: `sharpStrainDensity`,
  `sharpStrainDensity_nonneg`, `sharpStrainDensity_le_norm_sq`,
  `sharpStrainDensity_le_inv`,
  `sharpStrainDensity_eq_norm_sq_mul_two_mul_psi1`,
  `volume_eq_zero_of_countablyRectifiable_one`.
- **Sharp energies & evolution**: `sbvApproxGrad`,
  `sharpBulkEnergyEN`, `sharpBulkEnergy`,
  `sharpSurfaceEnergyEN`, `sharpSurfaceEnergy`,
  `sharpTotalEnergyEN`, `sharpTotalEnergy`,
  `admissibleSBVSet`, `IsAdmissibleLoading`,
  `IsSharpQuasiStaticStep`.
- **AT1 integrand & integrability**: `degrad`,
  `degrad_max_zero_le`, `regElasticIntegrand`, `regElasticIntegrand_le_bound`,
  `regElasticIntegrand_mono_degrad`, `regElasticIntegrand_max_zero_le`,
  `integrable_regElasticIntegrand_of_beta_pos`, `integrable_regElasticIntegrand_of_ae_bdd`.
- **Regularized & three-field functionals**: `regElasticEnergyEN`,
  `regElasticEnergy`, `at1SurfaceEnergyEN`,
  `at1SurfaceEnergy`, `constXiTotalEnergyEN`,
  `constXiTotalEnergy`, `threeFieldSurfaceIntegrand`,
  `threeFieldTotalEnergyEN`, `threeFieldTotalEnergy`,
  `regElasticEnergyEN_eq_ofReal`,
  `at1SurfaceEnergyEN_eq_ofReal`,
  `constXiTotalEnergyEN_eq_ofReal`,
  `threeFieldTotalEnergyEN_eq_ofReal`,
  `threeFieldTotalEnergy_const_eq`,
  `exists_affine_undamaged_energy_unitSquareOpen`.

## Source correspondence

Read against `P2-MPF-SMM.tex`:
- `\label{eq:tenergy}`, `\label{eq:bulk_energy}`: `sharpStrainDensity` (pointwise density on
  `\mathbb{R}^2`), `sbvApproxGrad`, `sharpBulkEnergyEN`, `sharpBulkEnergy`,
  `setIntegral_sdiff_sharpStrainDensity_of_countablyRectifiable`.
- `\label{eq:surface_energy}`, `\label{eq:total_energy}`: `sharpSurfaceEnergyEN`,
  `sharpSurfaceEnergy` (using `\mathcal{H}^1` on `\Lambda \subset \mathbb{R}^2`),
  `sharpTotalEnergyEN`, `sharpTotalEnergy`.
- `\label{eq:boundary_set}`, line 363, `\label{eq:minimization}`: `admissibleSBVSet`,
  `IsAdmissibleLoading`, `IsSharpQuasiStaticStep` (using `J(v) \cup \Gamma(t_{k-1})`).
- `\label{eq:regularization}`–`\label{reg:energya}`: `degrad` (`\varphi = 1` intact,
  `\varphi = 0` fractured), `regStrainDensity`, `regElasticIntegrand`, `regElasticEnergyEN`
  (valued in `\mathbb{R}_{\ge 0}^\infty`), `regElasticEnergy`, `at1SurfaceEnergyEN`,
  `at1SurfaceEnergy`, `constXiTotalEnergyEN`, `constXiTotalEnergy`.
- `\label{reg:energy}`: `threeFieldSurfaceIntegrand`, `threeFieldTotalEnergyEN`,
  `threeFieldTotalEnergy`, `threeFieldTotalEnergy_const_eq`.
-/

namespace Papers.arxiv_2506_23249

@[expose] public section

open MeasureTheory Set TopologicalSpace Filter
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Sharp Strain-Energy Density and Rectifiable Nullity -/

section SharpDensityAndNullity

/-- Sharp strain-energy density `\widehat{\mathcal{W}}(p) = ‖p‖² / (1 + β^α ‖p‖^{2α})^{1/α}`. -/
noncomputable def sharpStrainDensity (α β : ℝ) (p : PlanarE2) : ℝ :=
  ‖p‖ ^ 2 / (1 + β ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α)
/-- Defining formula for `sharpStrainDensity`. -/
theorem sharpStrainDensity_def (α β : ℝ) (p : PlanarE2) :
    sharpStrainDensity α β p = ‖p‖ ^ 2 / (1 + β ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α) := rfl
/-- Nonnegativity of `sharpStrainDensity` for `β ≥ 0`. -/
theorem sharpStrainDensity_nonneg {α β : ℝ} (hβ : 0 ≤ β) (p : PlanarE2) :
    0 ≤ sharpStrainDensity α β p := by
  rw [sharpStrainDensity_def]
  have h1 : 0 ≤ 1 + β ^ α * ‖p‖ ^ (2 * α) := by
    linarith [mul_nonneg (Real.rpow_nonneg hβ α) (Real.rpow_nonneg (norm_nonneg p) (2 * α))]
  exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg h1 _)
/-- Vanishing of `sharpStrainDensity` at zero gradient. -/
@[simp, grind =] theorem sharpStrainDensity_zero (α β : ℝ) : sharpStrainDensity α β 0 = 0 := by
  simp [sharpStrainDensity_def]
/-- Linear-elastic limit `β = 0` of `sharpStrainDensity` for `α ≠ 0`. -/
@[simp, grind =] theorem sharpStrainDensity_beta_zero {α : ℝ} (hα : α ≠ 0) (p : PlanarE2) :
    sharpStrainDensity α 0 p = ‖p‖ ^ 2 := by
  rw [sharpStrainDensity_def, Real.zero_rpow hα, zero_mul, add_zero, Real.one_rpow, div_one]
/-- Upper bound `sharpStrainDensity α β p ≤ ‖p‖²` for `α > 0` and `β ≥ 0`. -/
theorem sharpStrainDensity_le_norm_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (p : PlanarE2) :
    sharpStrainDensity α β p ≤ ‖p‖ ^ 2 := by
  rw [sharpStrainDensity_def]
  have h1 : 1 ≤ 1 + β ^ α * ‖p‖ ^ (2 * α) := by
    linarith [mul_nonneg (Real.rpow_nonneg hβ α) (Real.rpow_nonneg (norm_nonneg p) (2 * α))]
  exact div_le_self (sq_nonneg _) (Real.one_le_rpow h1 (by positivity))
/-- Uniform upper bound `sharpStrainDensity α β p ≤ 1 / β` for `α > 0` and `β > 0`. -/
theorem sharpStrainDensity_le_inv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p : PlanarE2) :
    sharpStrainDensity α β p ≤ 1 / β := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [sharpStrainDensity_zero]; positivity
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hba : 0 < β ^ α := Real.rpow_pos_of_pos hβ α
  have hpa : 0 < ‖p‖ ^ (2 * α) := Real.rpow_pos_of_pos hn (2 * α)
  have hprod : (β ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α) = β * ‖p‖ ^ 2 := by
    rw [Real.mul_rpow hba.le hpa.le, ← Real.rpow_mul hβ.le, ← Real.rpow_mul hn.le]
    simp only [mul_one_div_cancel hα.ne', Real.rpow_one]
    rw [show 2 * α * (1 / α) = ((2 : ℕ) : ℝ) by field_simp; norm_num, Real.rpow_natCast]
  have hden : β * ‖p‖ ^ 2 ≤ (1 + β ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α) :=
    hprod ▸ Real.rpow_le_rpow (mul_pos hba hpa).le (by linarith) (by positivity)
  rw [sharpStrainDensity_def]
  calc ‖p‖ ^ 2 / (1 + β ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α)
      ≤ ‖p‖ ^ 2 / (β * ‖p‖ ^ 2) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    _ = 1 / β := by field_simp [hn.ne', hβ.ne']
/-- Relation `sharpStrainDensity α β p = 2 * μ * ‖p‖² * psi1 μ α β ‖p‖` for `μ ≠ 0`. -/
theorem sharpStrainDensity_eq_norm_sq_mul_two_mul_psi1 {μ : ℝ} (hμ : μ ≠ 0) (α β : ℝ)
    (p : PlanarE2) : sharpStrainDensity α β p = 2 * μ * ‖p‖ ^ 2 * psi1 μ α β ‖p‖ := by
  rw [sharpStrainDensity_def, psi1_def, mul_one_div]
  rcases eq_or_ne ((1 + β ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α)) 0 with h0 | hne
  · rw [h0, div_zero, mul_zero, div_zero]
  · field_simp [hμ, hne]

private lemma measurable_sharpStrainDensity (α β : ℝ) : Measurable (sharpStrainDensity α β) := by
  change Measurable (fun p : PlanarE2 ↦ ‖p‖ ^ 2 / (1 + β ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α))
  exact (measurable_norm.pow_const 2).div
    ((measurable_const.add (measurable_const.mul (measurable_norm.pow_const _))).pow_const _)

/-- Every countably `1`-rectifiable subset of `PlanarE2` has two-dimensional Lebesgue measure
`0`. -/
theorem volume_eq_zero_of_countablyRectifiable_one {S : Set PlanarE2}
    (hS : TauCeti.CountablyRectifiable 1 S) : (volume : Measure PlanarE2) S = 0 := by
  obtain ⟨F, hF, hnull⟩ := hS.exists_lipschitzWith_cover
  choose K hK using hF
  have hR : (volume : Measure PlanarE2) (S \ ⋃ n, Set.range (F n)) = 0 := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
    exact (Measure.euclideanHausdorffMeasure_zero_or_top
      (by norm_num : 1 < 2) _).resolve_right (by simp [hnull])
  have hBall (n m : ℕ) :
      (volume : Measure PlanarE2) (F n '' Metric.closedBall 0 (m : ℝ)) = 0 := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
    have h1 : μHE[1] (F n '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (m : ℝ)) ≠ ⊤ := by
      have hle := (hK n).lipschitzOnWith.euclideanHausdorffMeasure_image_le 1
        (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (m : ℝ))
      have hv : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 1)))
          (Metric.closedBall 0 (m : ℝ)) < ⊤ := by
        rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1]
        exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (m : ℝ)).measure_lt_top
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hv.ne) hle
    exact (Measure.euclideanHausdorffMeasure_zero_or_top (by norm_num : 1 < 2) _).resolve_right h1
  have hRng (n : ℕ) : (volume : Measure PlanarE2) (Set.range (F n)) = 0 := by
    rw [show Set.range (F n) = ⋃ m : ℕ, F n '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) m
      by rw [← Set.image_iUnion, Metric.iUnion_closedBall_nat, Set.image_univ]]
    exact measure_iUnion_null (hBall n)
  have hSub : S ⊆ (S \ ⋃ n, Set.range (F n)) ∪ ⋃ n, Set.range (F n) := fun x hx ↦ by
    by_cases hxU : x ∈ ⋃ n, Set.range (F n)
    · exact Or.inr hxU
    · exact Or.inl ⟨hx, hxU⟩
  exact measure_mono_null hSub (measure_union_null hR (measure_iUnion_null hRng))

/-- Removing a countably `1`-rectifiable set leaves a set integral on `PlanarE2` unchanged. -/
theorem setIntegral_sdiff_eq_of_countablyRectifiable {S : Set PlanarE2}
    (hS : TauCeti.CountablyRectifiable 1 S) (A : Set PlanarE2) (f : PlanarE2 → ℝ) :
    ∫ x in A \ S, f x = ∫ x in A, f x := by
  refine setIntegral_congr_set (eventuallyEqSet_iff.mpr ?_)
  filter_upwards [compl_mem_ae_iff.mpr (volume_eq_zero_of_countablyRectifiable_one hS)] with x hxS
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hxS⟩⟩

end SharpDensityAndNullity

/-! ### Section 2: Sharp Francfort–Marigo Energies and Quasi-Static Evolution -/

section SharpEnergies

/-- Planar extension by `0` outside `Ω` of the absolutely continuous `BV` derivative density. -/
noncomputable def sbvApproxGrad (Ω : Opens PlanarE2) (Φ : PlanarE2 → ℝ) : PlanarE2 → PlanarE2 :=
  Function.extend Subtype.val
    (TauCeti.acDerivativeDensity (volume : Measure PlanarE2) Ω Φ (volume.comap Subtype.val))
    (fun _ ↦ 0)
/-- Defining formula for `sbvApproxGrad`. -/
theorem sbvApproxGrad_def (Ω : Opens PlanarE2) (Φ : PlanarE2 → ℝ) :
    sbvApproxGrad Ω Φ = Function.extend Subtype.val
      (TauCeti.acDerivativeDensity (volume : Measure PlanarE2) Ω Φ (volume.comap Subtype.val))
      (fun _ ↦ 0) := rfl
/-- Evaluation of `sbvApproxGrad` at `x ∈ Ω`. -/
@[simp, grind =] theorem sbvApproxGrad_apply_mem {Ω : Opens PlanarE2} {Φ : PlanarE2 → ℝ}
    {x : PlanarE2} (hx : x ∈ Ω) : sbvApproxGrad Ω Φ x =
      TauCeti.acDerivativeDensity (volume : Measure PlanarE2) Ω Φ
        (volume.comap Subtype.val) ⟨x, hx⟩ := Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩
/-- Evaluation of `sbvApproxGrad` outside `Ω` vanishes. -/
@[simp, grind =] theorem sbvApproxGrad_apply_notMem {Ω : Opens PlanarE2} {Φ : PlanarE2 → ℝ}
    {x : PlanarE2} (hx : x ∉ (Ω : Set PlanarE2)) : sbvApproxGrad Ω Φ x = 0 := by
  rw [sbvApproxGrad_def, Function.extend_apply']; rintro ⟨y, rfl⟩; exact hx y.2

private lemma measurable_sbvApproxGrad (Ω : Opens PlanarE2) (Φ : PlanarE2 → ℝ) :
    Measurable (sbvApproxGrad Ω Φ) :=
  (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).measurable_extend
    (TauCeti.measurable_acDerivativeDensity _) measurable_const

private lemma ae_restrict_of_ae_comap {Ω : Opens PlanarE2} {f g : PlanarE2 → PlanarE2}
    (h : (fun x : Ω ↦ f x.1) =ᵐ[volume.comap (Subtype.val : Ω → PlanarE2)] fun x : Ω ↦ g x.1) :
    f =ᵐ[volume.restrict (Ω : Set PlanarE2)] g :=
  (ae_restrict_iff_subtype Ω.isOpen.measurableSet).mpr h

/-- `sbvApproxGrad` is invariant under almost-everywhere modification on `Ω`. -/
theorem sbvApproxGrad_congr_ae {Ω : Opens PlanarE2} {Φ₁ Φ₂ : PlanarE2 → ℝ}
    (h : Φ₁ =ᵐ[volume.restrict (Ω : Set PlanarE2)] Φ₂) :
    sbvApproxGrad Ω Φ₁ =ᵐ[volume.restrict (Ω : Set PlanarE2)] sbvApproxGrad Ω Φ₂ := by
  refine ae_restrict_of_ae_comap ?_
  filter_upwards [TauCeti.acDerivativeDensity_congr_ae (μ := volume) (Ω := Ω)
    (ν := volume.comap (Subtype.val : Ω → PlanarE2)) h] with x hx
  rw [sbvApproxGrad_apply_mem x.2, sbvApproxGrad_apply_mem x.2, hx]

/-- For `Φ ∈ H¹(Ω)`, `sbvApproxGrad Ω (TauCeti.W1p.value Φ)` agrees a.e. on `Ω` with
`TauCeti.W1p.gradient Φ`. -/
theorem sbvApproxGrad_h1_ae_eq {Ω : Opens PlanarE2} (Φ : H1Space Ω) :
    sbvApproxGrad Ω (TauCeti.W1p.value Φ) =ᵐ[volume.restrict (Ω : Set PlanarE2)]
      TauCeti.W1p.gradient Φ := by
  let _ : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let _ : SigmaFinite (volume.comap (Subtype.val : Ω → PlanarE2)) :=
    (isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance).sigmaFinite_comap
  have hw := TauCeti.W1p.hasWeakFDerivOn Φ
  have hrep : ∀ φ : 𝓓(Ω, PlanarE2),
      ∫ x, TestFunction.divergenceCLM φ x * TauCeti.W1p.value Φ x =
        -(∫ x : Ω, ⟪(φ : PlanarE2 → PlanarE2) x.1, TauCeti.W1p.gradient Φ x.1⟫_ℝ
          ∂volume.comap Subtype.val) -
          ∫ x : Ω, ⟪φ x, (0 : PlanarE2)⟫_ℝ ∂(0 : Measure Ω) := fun φ ↦ by
    have hsub : (∫ x : Ω, ⟪(φ : PlanarE2 → PlanarE2) x.1, TauCeti.W1p.gradient Φ x.1⟫_ℝ
        ∂volume.comap Subtype.val) =
        ∫ x in (Ω : Set PlanarE2), ⟪φ x, TauCeti.W1p.gradient Φ x⟫_ℝ := by
      convert MeasureTheory.integral_subtype_comap (μ := volume) Ω.isOpen.measurableSet
        (fun x ↦ ⟪(φ : PlanarE2 → PlanarE2) x, TauCeti.W1p.gradient Φ x⟫_ℝ)
    rw [integral_zero_measure, sub_zero, hsub,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm), inner_zero_left]]
    simpa [real_inner_comm] using hw.integral_divergenceCLM_smul_eq_neg_integral φ
  have hae := TauCeti.ae_eq_acDerivativeDensity hw.locallyIntegrableOn
    (fun K hK hKΩ ↦ hw.exists_totalVariationOn_ne_top hK hKΩ)
    (volume.comap (Subtype.val : Ω → PlanarE2))
    ((locallyIntegrable_comap Ω.isOpen.measurableSet).mpr
      (TauCeti.W1p.locallyIntegrableOn_gradient Φ))
    (locallyIntegrable_iff.2 fun _ _ ↦ integrableOn_zero) Measure.MutuallySingular.zero_left hrep
  refine ae_restrict_of_ae_comap ?_
  filter_upwards [hae] with x hx
  rw [sbvApproxGrad_apply_mem x.2, ← hx]

/-- Extended-real sharp bulk energy `E_B(Φ)` on `Ω`. -/
noncomputable def sharpBulkEnergyEN (Ω : Opens PlanarE2) (α β : ℝ) (Φ : PlanarE2 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in (Ω : Set PlanarE2), ENNReal.ofReal (sharpStrainDensity α β (sbvApproxGrad Ω Φ x))
/-- Defining formula for `sharpBulkEnergyEN`. -/
theorem sharpBulkEnergyEN_def (Ω : Opens PlanarE2) (α β : ℝ) (Φ : PlanarE2 → ℝ) :
    sharpBulkEnergyEN Ω α β Φ = ∫⁻ x in (Ω : Set PlanarE2),
      ENNReal.ofReal (sharpStrainDensity α β (sbvApproxGrad Ω Φ x)) := rfl
/-- Real-valued sharp bulk energy `E_B(Φ)` on `Ω`. -/
noncomputable def sharpBulkEnergy (Ω : Opens PlanarE2) (α β : ℝ) (Φ : PlanarE2 → ℝ) : ℝ :=
  ∫ x in (Ω : Set PlanarE2), sharpStrainDensity α β (sbvApproxGrad Ω Φ x)
/-- Defining formula for `sharpBulkEnergy`. -/
theorem sharpBulkEnergy_def (Ω : Opens PlanarE2) (α β : ℝ) (Φ : PlanarE2 → ℝ) :
    sharpBulkEnergy Ω α β Φ =
      ∫ x in (Ω : Set PlanarE2), sharpStrainDensity α β (sbvApproxGrad Ω Φ x) := rfl
/-- Nonnegativity of `sharpBulkEnergy` for `β ≥ 0`. -/
theorem sharpBulkEnergy_nonneg (Ω : Opens PlanarE2) {α β : ℝ} (hβ : 0 ≤ β) (Φ : PlanarE2 → ℝ) :
    0 ≤ sharpBulkEnergy Ω α β Φ := integral_nonneg fun _ ↦ sharpStrainDensity_nonneg hβ _
/-- Integrating `sharpStrainDensity` over `Ω \ (Subtype.val '' J)` equals `sharpBulkEnergy`
when `Subtype.val '' J` is countably `1`-rectifiable. -/
theorem setIntegral_sdiff_sharpStrainDensity_of_countablyRectifiable {Ω : Opens PlanarE2}
    (α β : ℝ) (Φ : PlanarE2 → ℝ) {J : Set Ω}
    (hJ : TauCeti.CountablyRectifiable 1 (Subtype.val '' J)) :
    ∫ x in (Ω : Set PlanarE2) \ (Subtype.val '' J),
        sharpStrainDensity α β (sbvApproxGrad Ω Φ x) = sharpBulkEnergy Ω α β Φ :=
  setIntegral_sdiff_eq_of_countablyRectifiable hJ Ω _
/-- Integrability of the sharp bulk integrand on finite-volume `Ω` for `α > 0`, `β > 0`. -/
theorem integrableOn_sharpStrainDensity_of_beta_pos {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (Φ : PlanarE2 → ℝ) :
    IntegrableOn (fun x ↦ sharpStrainDensity α β (sbvApproxGrad Ω Φ x)) Ω volume := by
  refine Measure.integrableOn_of_bounded hΩ
    ((measurable_sharpStrainDensity α β).comp (measurable_sbvApproxGrad Ω Φ)).aestronglyMeasurable
    (M := 1 / β) (ae_of_all _ fun _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sharpStrainDensity_nonneg hβ.le _)]
  exact sharpStrainDensity_le_inv hα hβ _
/-- Agreement `sharpBulkEnergyEN = ENNReal.ofReal sharpBulkEnergy` under integrability. -/
theorem sharpBulkEnergyEN_eq_ofReal {Ω : Opens PlanarE2} {α β : ℝ} (hβ : 0 ≤ β) {Φ : PlanarE2 → ℝ}
    (hint : IntegrableOn (fun x ↦ sharpStrainDensity α β (sbvApproxGrad Ω Φ x)) Ω volume) :
    sharpBulkEnergyEN Ω α β Φ = ENNReal.ofReal (sharpBulkEnergy Ω α β Φ) := by
  rw [sharpBulkEnergyEN_def, sharpBulkEnergy_def,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sharpStrainDensity_nonneg hβ _)]
/-- For `Φ ∈ H¹(Ω)`, `sharpBulkEnergy` reduces to the integral over `TauCeti.W1p.gradient Φ`. -/
theorem sharpBulkEnergy_eq_of_h1 {Ω : Opens PlanarE2} (α β : ℝ) (Φ : H1Space Ω) :
    sharpBulkEnergy Ω α β (TauCeti.W1p.value Φ) =
      ∫ x in (Ω : Set PlanarE2), sharpStrainDensity α β (TauCeti.W1p.gradient Φ x) :=
  integral_congr_ae ((sbvApproxGrad_h1_ae_eq Φ).mono fun _ hx ↦ congrArg _ hx)

/-- Extended-real sharp surface energy `E_S(Γ) = G_c * μHE[1] Γ`. -/
noncomputable def sharpSurfaceEnergyEN (Gc : ℝ) (Γ : Set PlanarE2) : ℝ≥0∞ :=
  ENNReal.ofReal Gc * μHE[1] Γ
/-- Defining formula for `sharpSurfaceEnergyEN`. -/
theorem sharpSurfaceEnergyEN_def (Gc : ℝ) (Γ : Set PlanarE2) :
    sharpSurfaceEnergyEN Gc Γ = ENNReal.ofReal Gc * μHE[1] Γ := rfl
/-- Empty crack has zero surface energy. -/
@[simp, grind =] theorem sharpSurfaceEnergyEN_empty (Gc : ℝ) : sharpSurfaceEnergyEN Gc ∅ = 0 := by
  simp [sharpSurfaceEnergyEN_def]
/-- Monotonicity of `sharpSurfaceEnergyEN` under crack-set inclusion. -/
theorem sharpSurfaceEnergyEN_mono (Gc : ℝ) {Γ₁ Γ₂ : Set PlanarE2} (h : Γ₁ ⊆ Γ₂) :
    sharpSurfaceEnergyEN Gc Γ₁ ≤ sharpSurfaceEnergyEN Gc Γ₂ :=
  mul_le_mul_of_nonneg_left (measure_mono h) zero_le
/-- Real-valued sharp crack-surface energy `(sharpSurfaceEnergyEN Gc Γ).toReal`. -/
noncomputable def sharpSurfaceEnergy (Gc : ℝ) (Γ : Set PlanarE2) : ℝ :=
  (sharpSurfaceEnergyEN Gc Γ).toReal
/-- Defining formula for `sharpSurfaceEnergy`. -/
theorem sharpSurfaceEnergy_def (Gc : ℝ) (Γ : Set PlanarE2) :
    sharpSurfaceEnergy Gc Γ = (sharpSurfaceEnergyEN Gc Γ).toReal := rfl
/-- Exact real conversion for `sharpSurfaceEnergyEN` when `0 ≤ Gc` and `μHE[1] Γ ≠ ⊤`. -/
theorem sharpSurfaceEnergyEN_eq_ofReal {Gc : ℝ} (hGc : 0 ≤ Gc) {Γ : Set PlanarE2}
    (hΓ : μHE[1] Γ ≠ ⊤) : sharpSurfaceEnergyEN Gc Γ = ENNReal.ofReal (Gc * (μHE[1] Γ).toReal) := by
  rw [sharpSurfaceEnergyEN_def, ENNReal.ofReal_mul hGc, ENNReal.ofReal_toReal hΓ]
/-- Product formula `sharpSurfaceEnergy Gc Γ = Gc * (μHE[1] Γ).toReal`. -/
theorem sharpSurfaceEnergy_eq_mul {Gc : ℝ} (hGc : 0 ≤ Gc) {Γ : Set PlanarE2} (hΓ : μHE[1] Γ ≠ ⊤) :
    sharpSurfaceEnergy Gc Γ = Gc * (μHE[1] Γ).toReal := by
  rw [sharpSurfaceEnergy_def, sharpSurfaceEnergyEN_eq_ofReal hGc hΓ,
    ENNReal.toReal_ofReal (mul_nonneg hGc ENNReal.toReal_nonneg)]

/-- Extended-real sharp total energy `E(Φ, Γ)`. -/
noncomputable def sharpTotalEnergyEN (Ω : Opens PlanarE2) (α β Gc : ℝ) (Φ : PlanarE2 → ℝ)
    (J : Set Ω) (Γ : Set PlanarE2) : ℝ≥0∞ :=
  (sharpBulkEnergyEN Ω α β Φ + sharpSurfaceEnergyEN Gc Γ) +
    ⨆ (_ : μHE[1] (Subtype.val '' J \ Γ) ≠ 0), (⊤ : ℝ≥0∞)
/-- Defining formula for `sharpTotalEnergyEN`. -/
theorem sharpTotalEnergyEN_def (Ω : Opens PlanarE2) (α β Gc : ℝ) (Φ : PlanarE2 → ℝ)
    (J : Set Ω) (Γ : Set PlanarE2) :
    sharpTotalEnergyEN Ω α β Gc Φ J Γ = (sharpBulkEnergyEN Ω α β Φ + sharpSurfaceEnergyEN Gc Γ) +
      ⨆ (_ : μHE[1] (Subtype.val '' J \ Γ) ≠ 0), (⊤ : ℝ≥0∞) := rfl
/-- Finite jump-inclusion branch of `sharpTotalEnergyEN`. -/
theorem sharpTotalEnergyEN_eq_add_of_null {Ω : Opens PlanarE2} (α β Gc : ℝ) (Φ : PlanarE2 → ℝ)
    {J : Set Ω} {Γ : Set PlanarE2} (hJΓ : μHE[1] (Subtype.val '' J \ Γ) = 0) :
    sharpTotalEnergyEN Ω α β Gc Φ J Γ = sharpBulkEnergyEN Ω α β Φ + sharpSurfaceEnergyEN Gc Γ := by
  have hsup : (⨆ (_ : μHE[1] (Subtype.val '' J \ Γ) ≠ 0), (⊤ : ℝ≥0∞)) = 0 :=
    le_antisymm (iSup_le fun hne ↦ (hne hJΓ).elim) zero_le
  rw [sharpTotalEnergyEN_def, hsup, add_zero]
/-- Infinite-energy branch of `sharpTotalEnergyEN` when `μHE[1] (Subtype.val '' J \ Γ) ≠ 0`. -/
theorem sharpTotalEnergyEN_eq_top_of_not_null {Ω : Opens PlanarE2} (α β Gc : ℝ) (Φ : PlanarE2 → ℝ)
    {J : Set Ω} {Γ : Set PlanarE2} (hJΓ : μHE[1] (Subtype.val '' J \ Γ) ≠ 0) :
    sharpTotalEnergyEN Ω α β Gc Φ J Γ = ⊤ := by
  have hsup : (⨆ (_ : μHE[1] (Subtype.val '' J \ Γ) ≠ 0), (⊤ : ℝ≥0∞)) = ⊤ :=
    top_le_iff.mp (le_iSup (fun _ ↦ (⊤ : ℝ≥0∞)) hJΓ)
  rw [sharpTotalEnergyEN_def, hsup, add_top]
/-- Real-valued sharp total energy `(sharpTotalEnergyEN Ω α β Gc Φ J Γ).toReal`. -/
noncomputable def sharpTotalEnergy (Ω : Opens PlanarE2) (α β Gc : ℝ) (Φ : PlanarE2 → ℝ)
    (J : Set Ω) (Γ : Set PlanarE2) : ℝ := (sharpTotalEnergyEN Ω α β Gc Φ J Γ).toReal
/-- Defining formula for `sharpTotalEnergy`. -/
theorem sharpTotalEnergy_def (Ω : Opens PlanarE2) (α β Gc : ℝ) (Φ : PlanarE2 → ℝ)
    (J : Set Ω) (Γ : Set PlanarE2) :
    sharpTotalEnergy Ω α β Gc Φ J Γ = (sharpTotalEnergyEN Ω α β Gc Φ J Γ).toReal := rfl
/-- Exact finite-energy agreement for `sharpTotalEnergyEN`. -/
theorem sharpTotalEnergyEN_eq_ofReal_add {Ω : Opens PlanarE2} {α β Gc : ℝ} (hβ : 0 ≤ β)
    (hGc : 0 ≤ Gc) {Φ : PlanarE2 → ℝ} {J : Set Ω} {Γ : Set PlanarE2}
    (hint : IntegrableOn (fun x ↦ sharpStrainDensity α β (sbvApproxGrad Ω Φ x)) Ω volume)
    (hΓ : μHE[1] Γ ≠ ⊤) (hJΓ : μHE[1] (Subtype.val '' J \ Γ) = 0) :
    sharpTotalEnergyEN Ω α β Gc Φ J Γ =
      ENNReal.ofReal (sharpBulkEnergy Ω α β Φ + sharpSurfaceEnergy Gc Γ) := by
  rw [sharpTotalEnergyEN_eq_add_of_null _ _ _ _ hJΓ, sharpBulkEnergyEN_eq_ofReal hβ hint,
    sharpSurfaceEnergyEN_eq_ofReal hGc hΓ, sharpSurfaceEnergy_eq_mul hGc hΓ,
    ENNReal.ofReal_add (sharpBulkEnergy_nonneg Ω hβ Φ) (mul_nonneg hGc ENNReal.toReal_nonneg)]
/-- Real-valued finite-energy formula `sharpTotalEnergy = sharpBulkEnergy + sharpSurfaceEnergy`. -/
theorem sharpTotalEnergy_eq_add {Ω : Opens PlanarE2} {α β Gc : ℝ} (hβ : 0 ≤ β)
    (hGc : 0 ≤ Gc) {Φ : PlanarE2 → ℝ} {J : Set Ω} {Γ : Set PlanarE2}
    (hint : IntegrableOn (fun x ↦ sharpStrainDensity α β (sbvApproxGrad Ω Φ x)) Ω volume)
    (hΓ : μHE[1] Γ ≠ ⊤) (hJΓ : μHE[1] (Subtype.val '' J \ Γ) = 0) :
    sharpTotalEnergy Ω α β Gc Φ J Γ = sharpBulkEnergy Ω α β Φ + sharpSurfaceEnergy Gc Γ := by
  rw [sharpTotalEnergy_def, sharpTotalEnergyEN_eq_ofReal_add hβ hGc hint hΓ hJΓ,
    ENNReal.toReal_ofReal (add_nonneg (sharpBulkEnergy_nonneg Ω hβ Φ)
      (by rw [sharpSurfaceEnergy_eq_mul hGc hΓ]; exact mul_nonneg hGc ENNReal.toReal_nonneg))]

/-- Admissible `SBV` boundary set `\mathcal{D}(g)` on `Ω_D`. -/
def admissibleSBVSet (Ω Ω_D : Opens PlanarE2) (g : PlanarE2 → ℝ) :
    Set ((PlanarE2 → ℝ) × Set Ω) :=
  {p | IsSBV Ω p.1 p.2 ∧ p.1 =ᵐ[volume.restrict (Ω_D : Set PlanarE2)] g}
/-- Defining formula for `admissibleSBVSet`. -/
theorem admissibleSBVSet_def (Ω Ω_D : Opens PlanarE2) (g : PlanarE2 → ℝ) :
    admissibleSBVSet Ω Ω_D g =
      {p | IsSBV Ω p.1 p.2 ∧ p.1 =ᵐ[volume.restrict (Ω_D : Set PlanarE2)] g} := rfl
/-- Membership characterization for `admissibleSBVSet`. -/
@[simp, grind =] theorem mem_admissibleSBVSet_iff {Ω Ω_D : Opens PlanarE2} {g : PlanarE2 → ℝ}
    {p : (PlanarE2 → ℝ) × Set Ω} : p ∈ admissibleSBVSet Ω Ω_D g ↔
      IsSBV Ω p.1 p.2 ∧ p.1 =ᵐ[volume.restrict (Ω_D : Set PlanarE2)] g := Iff.rfl
/-- `admissibleSBVSet` depends only on the a.e. equivalence class of `g` on `Ω_D`. -/
theorem admissibleSBVSet_congr_ae {Ω Ω_D : Opens PlanarE2} {g₁ g₂ : PlanarE2 → ℝ}
    (h : g₁ =ᵐ[volume.restrict (Ω_D : Set PlanarE2)] g₂) :
    admissibleSBVSet Ω Ω_D g₁ = admissibleSBVSet Ω Ω_D g₂ := by
  ext p; exact and_congr Iff.rfl ⟨fun hp ↦ hp.trans h, fun hp ↦ hp.trans h.symm⟩

/-- Admissible boundary loading `g ∈ L^∞(0, T; W^{1,∞}(Ω)) ∩ W^{1,1}(0, T; H¹(Ω))`. -/
def IsAdmissibleLoading (Ω : Opens PlanarE2) (T : ℝ) (g : ℝ → H1Space Ω) : Prop :=
  (∃ gInf : ℝ → TauCeti.W1p (volume : Measure PlanarE2) Ω ⊤,
    MemLp gInf ⊤ (volume.restrict (Ioo 0 T)) ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (TauCeti.W1p.value (gInf t) : PlanarE2 → ℝ) =ᵐ[volume.restrict (Ω : Set PlanarE2)]
        TauCeti.W1p.value (g t)) ∧ IntegrableOn g (Ioo 0 T) volume ∧
  ∃ g' : ℝ → H1Space Ω, IntegrableOn g' (Ioo 0 T) volume ∧
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ g g' 1
/-- Defining formula for `IsAdmissibleLoading`. -/
theorem isAdmissibleLoading_def (Ω : Opens PlanarE2) (T : ℝ) (g : ℝ → H1Space Ω) :
    IsAdmissibleLoading Ω T g =
      ((∃ gInf : ℝ → TauCeti.W1p (volume : Measure PlanarE2) Ω ⊤,
        MemLp gInf ⊤ (volume.restrict (Ioo 0 T)) ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          (TauCeti.W1p.value (gInf t) : PlanarE2 → ℝ) =ᵐ[volume.restrict (Ω : Set PlanarE2)]
            TauCeti.W1p.value (g t)) ∧ IntegrableOn g (Ioo 0 T) volume ∧
      ∃ g' : ℝ → H1Space Ω, IntegrableOn g' (Ioo 0 T) volume ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ g g' 1) := rfl
/-- Characterization of `IsAdmissibleLoading`. -/
@[simp, grind =] theorem isAdmissibleLoading_iff {Ω : Opens PlanarE2} {T : ℝ}
    {g : ℝ → H1Space Ω} : IsAdmissibleLoading Ω T g ↔
      (∃ gInf : ℝ → TauCeti.W1p (volume : Measure PlanarE2) Ω ⊤,
        MemLp gInf ⊤ (volume.restrict (Ioo 0 T)) ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          (TauCeti.W1p.value (gInf t) : PlanarE2 → ℝ) =ᵐ[volume.restrict (Ω : Set PlanarE2)]
            TauCeti.W1p.value (g t)) ∧ IntegrableOn g (Ioo 0 T) volume ∧
      ∃ g' : ℝ → H1Space Ω, IntegrableOn g' (Ioo 0 T) volume ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ g g' 1 := Iff.rfl
/-- Every admissible loading has a representative continuous on `[0, T]` valued in `H1Space Ω`. -/
theorem IsAdmissibleLoading.exists_continuousOn_ae_eq {Ω : Opens PlanarE2} {T : ℝ}
    {g : ℝ → H1Space Ω} (hg : IsAdmissibleLoading Ω T g) :
    ∃ w : ℝ → H1Space Ω, ContinuousOn w (Icc 0 T) ∧ g =ᵐ[volume.restrict (Ioo 0 T)] w := by
  obtain ⟨_, _, g', hg', hderiv⟩ := (isAdmissibleLoading_iff).1 hg
  exact hderiv.exists_continuousOn_ae_eq hg'
/-- A time-independent loading `g₀ ∈ W^{1,∞}(Ω)` on a finite-volume domain is admissible. -/
theorem isAdmissibleLoading_const {Ω : Opens PlanarE2} (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤)
    (T : ℝ) (g₀ : TauCeti.W1p (volume : Measure PlanarE2) Ω ⊤) :
    let _ : IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hΩ⟩
    IsAdmissibleLoading Ω T (fun _ ↦ TauCeti.W1p.ofExponentLE le_top g₀) := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hΩ⟩
  refine ⟨⟨fun _ ↦ g₀, memLp_const g₀, ae_of_all _ fun _ ↦
    Filter.EventuallyEq.of_eq (TauCeti.W1p.coeFn_value_ofExponentLE le_top g₀).symm⟩,
    integrableOn_const (by simp [Real.volume_Ioo]), 0,
    (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : H1Space Ω)) (Ioo 0 T) volume),
    TauCeti.hasWeakLineDerivOn_const _⟩

/-- Quasi-static sharp Francfort–Marigo minimization step on `SBV(Ω)`. -/
def IsSharpQuasiStaticStep (Ω Ω_D : Opens PlanarE2) (α β Gc : ℝ) (g_k : PlanarE2 → ℝ)
    (Γ_prev : Set PlanarE2) (Φ_k : PlanarE2 → ℝ) (J_k : Set Ω) (Γ_k : Set PlanarE2) : Prop :=
  (Φ_k, J_k) ∈ admissibleSBVSet Ω Ω_D g_k ∧ Γ_k = Subtype.val '' J_k ∪ Γ_prev ∧
    ∀ v J_v, (v, J_v) ∈ admissibleSBVSet Ω Ω_D g_k →
      sharpBulkEnergyEN Ω α β Φ_k + sharpSurfaceEnergyEN Gc Γ_k ≤
        sharpBulkEnergyEN Ω α β v + sharpSurfaceEnergyEN Gc (Subtype.val '' J_v ∪ Γ_prev)
/-- Defining formula for `IsSharpQuasiStaticStep`. -/
theorem isSharpQuasiStaticStep_def (Ω Ω_D : Opens PlanarE2) (α β Gc : ℝ) (g_k : PlanarE2 → ℝ)
    (Γ_prev : Set PlanarE2) (Φ_k : PlanarE2 → ℝ) (J_k : Set Ω) (Γ_k : Set PlanarE2) :
    IsSharpQuasiStaticStep Ω Ω_D α β Gc g_k Γ_prev Φ_k J_k Γ_k =
      ((Φ_k, J_k) ∈ admissibleSBVSet Ω Ω_D g_k ∧ Γ_k = Subtype.val '' J_k ∪ Γ_prev ∧
        ∀ v J_v, (v, J_v) ∈ admissibleSBVSet Ω Ω_D g_k →
          sharpBulkEnergyEN Ω α β Φ_k + sharpSurfaceEnergyEN Gc Γ_k ≤ sharpBulkEnergyEN Ω α β v +
            sharpSurfaceEnergyEN Gc (Subtype.val '' J_v ∪ Γ_prev)) := rfl
/-- Characterization of `IsSharpQuasiStaticStep`. -/
@[simp, grind =] theorem isSharpQuasiStaticStep_iff {Ω Ω_D : Opens PlanarE2} {α β Gc : ℝ}
    {g_k : PlanarE2 → ℝ} {Γ_prev : Set PlanarE2} {Φ_k : PlanarE2 → ℝ} {J_k : Set Ω}
    {Γ_k : Set PlanarE2} : IsSharpQuasiStaticStep Ω Ω_D α β Gc g_k Γ_prev Φ_k J_k Γ_k ↔
      (Φ_k, J_k) ∈ admissibleSBVSet Ω Ω_D g_k ∧ Γ_k = Subtype.val '' J_k ∪ Γ_prev ∧
        ∀ v J_v, (v, J_v) ∈ admissibleSBVSet Ω Ω_D g_k →
          sharpBulkEnergyEN Ω α β Φ_k + sharpSurfaceEnergyEN Gc Γ_k ≤ sharpBulkEnergyEN Ω α β v +
            sharpSurfaceEnergyEN Gc (Subtype.val '' J_v ∪ Γ_prev) := Iff.rfl
/-- Crack irreversibility for a sharp quasi-static step: `Γ_prev ⊆ Γ_k`. -/
theorem IsSharpQuasiStaticStep.crack_subset {Ω Ω_D : Opens PlanarE2} {α β Gc : ℝ}
    {g_k : PlanarE2 → ℝ} {Γ_prev : Set PlanarE2} {Φ_k : PlanarE2 → ℝ} {J_k : Set Ω}
    {Γ_k : Set PlanarE2} (h : IsSharpQuasiStaticStep Ω Ω_D α β Gc g_k Γ_prev Φ_k J_k Γ_k) :
    Γ_prev ⊆ Γ_k := h.2.1 ▸ Set.subset_union_right
/-- Total-energy comparison along a sharp quasi-static step. -/
theorem IsSharpQuasiStaticStep.energy_le_total {Ω Ω_D : Opens PlanarE2} {α β Gc : ℝ}
    {g_k : PlanarE2 → ℝ} {Γ_prev : Set PlanarE2} {Φ_k : PlanarE2 → ℝ} {J_k : Set Ω}
    {Γ_k : Set PlanarE2} (h : IsSharpQuasiStaticStep Ω Ω_D α β Gc g_k Γ_prev Φ_k J_k Γ_k)
    {v : PlanarE2 → ℝ} {J_v : Set Ω} (hv : (v, J_v) ∈ admissibleSBVSet Ω Ω_D g_k) :
    sharpTotalEnergyEN Ω α β Gc Φ_k J_k Γ_k ≤
      sharpTotalEnergyEN Ω α β Gc v J_v (Subtype.val '' J_v ∪ Γ_prev) := by
  have hk : μHE[1] (Subtype.val '' J_k \ Γ_k) = 0 := by
    rw [h.2.1, Set.sdiff_eq_empty.mpr Set.subset_union_left, measure_empty]
  have hv0 : μHE[1] (Subtype.val '' J_v \ (Subtype.val '' J_v ∪ Γ_prev)) = 0 := by
    rw [Set.sdiff_eq_empty.mpr Set.subset_union_left, measure_empty]
  rw [sharpTotalEnergyEN_eq_add_of_null _ _ _ _ hk, sharpTotalEnergyEN_eq_add_of_null _ _ _ _ hv0]
  exact h.2.2 v J_v hv

end SharpEnergies

/-! ### Section 3: AT1 Degradation, Regularized Strain Density, and Integrability -/

section RegularizedDensity

/-- Phase-field degradation factor `(1 - κ) v² + κ`. -/
def degrad (κ v : ℝ) : ℝ := (1 - κ) * v ^ 2 + κ
/-- Defining formula for `degrad`. -/
theorem degrad_def (κ v : ℝ) : degrad κ v = (1 - κ) * v ^ 2 + κ := rfl
/-- Nonnegativity of `degrad κ v` for `0 ≤ κ ≤ 1`. -/
theorem degrad_nonneg {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (v : ℝ) : 0 ≤ degrad κ v :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hκ₁) (sq_nonneg v)) hκ₀
/-- Strict positivity of `degrad κ v` for `0 < κ ≤ 1`. -/
theorem degrad_pos {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) (v : ℝ) : 0 < degrad κ v := by
  rw [degrad_def]; linarith [mul_nonneg (sub_nonneg.mpr hκ₁) (sq_nonneg v)]
/-- Upper bound `degrad κ v ≤ 1` for `κ ≤ 1` and `|v| ≤ 1`. -/
theorem degrad_le_one {κ : ℝ} (hκ₁ : κ ≤ 1) {v : ℝ} (hv : |v| ≤ 1) : degrad κ v ≤ 1 := by
  rw [degrad_def]; have hv2 : v ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg v]
  nlinarith [sub_nonneg.mpr hκ₁]
/-- Value of `degrad` at `v = 1`. -/
@[simp, grind =] theorem degrad_one (κ : ℝ) : degrad κ 1 = 1 := by simp [degrad_def]
/-- Value of `degrad` at `v = 0`. -/
@[simp, grind =] theorem degrad_zero (κ : ℝ) : degrad κ 0 = κ := by simp [degrad_def]
/-- Truncating `v` below at `0` does not increase `degrad κ` for `κ ≤ 1`. -/
theorem degrad_max_zero_le {κ : ℝ} (hκ₁ : κ ≤ 1) (v : ℝ) : degrad κ (max v 0) ≤ degrad κ v := by
  rcases le_total 0 v with hv | hv
  · rw [max_eq_left hv]
  · rw [max_eq_right hv, degrad_zero, degrad_def]
    linarith [mul_nonneg (sub_nonneg.mpr hκ₁) (sq_nonneg v)]

/-- Regularized nonlinear strain-energy density `\mathcal{W}(p, v)`. -/
noncomputable def regStrainDensity (α β κ : ℝ) (p : PlanarE2) (v : ℝ) : ℝ :=
  ‖p‖ ^ 2 / (1 + β ^ α * (degrad κ v) ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α)
/-- Defining formula for `regStrainDensity`. -/
theorem regStrainDensity_def (α β κ : ℝ) (p : PlanarE2) (v : ℝ) : regStrainDensity α β κ p v =
    ‖p‖ ^ 2 / (1 + β ^ α * (degrad κ v) ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α) := rfl
/-- Nonnegativity of `regStrainDensity` for `β ≥ 0` and `0 ≤ κ ≤ 1`. -/
theorem regStrainDensity_nonneg {α β κ : ℝ} (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (p : PlanarE2) (v : ℝ) : 0 ≤ regStrainDensity α β κ p v := by
  rw [regStrainDensity_def]
  have h1 : 0 ≤ 1 + β ^ α * (degrad κ v) ^ α * ‖p‖ ^ (2 * α) := by
    linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ α)
      (Real.rpow_nonneg (degrad_nonneg hκ₀ hκ₁ v) α)) (Real.rpow_nonneg (norm_nonneg p) (2 * α))]
  exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg h1 _)
/-- Linear-elastic limit `β = 0` of `regStrainDensity`. -/
@[simp, grind =] theorem regStrainDensity_beta_zero {α : ℝ} (hα : α ≠ 0) (κ : ℝ) (p : PlanarE2)
    (v : ℝ) : regStrainDensity α 0 κ p v = ‖p‖ ^ 2 := by
  rw [regStrainDensity_def, Real.zero_rpow hα, zero_mul, zero_mul, add_zero, Real.one_rpow,
    div_one]
/-- At `v = 1`, `regStrainDensity` coincides with `sharpStrainDensity`. -/
@[simp, grind =] theorem regStrainDensity_one (α β κ : ℝ) (p : PlanarE2) :
    regStrainDensity α β κ p 1 = sharpStrainDensity α β p := by
  rw [regStrainDensity_def, degrad_one, Real.one_rpow, mul_one, sharpStrainDensity_def]
/-- Upper bound `regStrainDensity α β κ p v ≤ ‖p‖²` for `α > 0`, `β ≥ 0`, `0 ≤ κ ≤ 1`. -/
theorem regStrainDensity_le_norm_sq {α β κ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ)
    (hκ₁ : κ ≤ 1) (p : PlanarE2) (v : ℝ) : regStrainDensity α β κ p v ≤ ‖p‖ ^ 2 := by
  rw [regStrainDensity_def]
  have h1 : 1 ≤ 1 + β ^ α * (degrad κ v) ^ α * ‖p‖ ^ (2 * α) := by
    linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ α)
      (Real.rpow_nonneg (degrad_nonneg hκ₀ hκ₁ v) α)) (Real.rpow_nonneg (norm_nonneg p) (2 * α))]
  exact div_le_self (sq_nonneg _) (Real.one_le_rpow h1 (by positivity))
private lemma measurable_regStrainDensity (α β κ : ℝ) :
    Measurable (fun z : PlanarE2 × ℝ ↦ regStrainDensity α β κ z.1 z.2) := by
  simp only [regStrainDensity_def, degrad_def]
  have hm_deg : Measurable (fun z : PlanarE2 × ℝ ↦ (1 - κ) * z.2 ^ 2 + κ) :=
    (measurable_const.mul (measurable_snd.pow_const 2)).add measurable_const
  exact ((measurable_norm.comp measurable_fst).pow_const 2).div
    ((measurable_const.add ((measurable_const.mul (hm_deg.pow_const α)).mul
      ((measurable_norm.comp measurable_fst).pow_const _))).pow_const _)

/-- Regularized elastic integrand `(μ / 2) * degrad κ v * regStrainDensity α β κ p v`. -/
noncomputable def regElasticIntegrand (μ α β κ : ℝ) (p : PlanarE2) (v : ℝ) : ℝ :=
  (μ / 2) * degrad κ v * regStrainDensity α β κ p v
/-- Defining formula for `regElasticIntegrand`. -/
theorem regElasticIntegrand_def (μ α β κ : ℝ) (p : PlanarE2) (v : ℝ) :
    regElasticIntegrand μ α β κ p v = (μ / 2) * degrad κ v * regStrainDensity α β κ p v := rfl
/-- Nonnegativity of `regElasticIntegrand` for `μ ≥ 0`, `β ≥ 0`, `0 ≤ κ ≤ 1`. -/
theorem regElasticIntegrand_nonneg {μ α β κ : ℝ} (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ)
    (hκ₁ : κ ≤ 1) (p : PlanarE2) (v : ℝ) : 0 ≤ regElasticIntegrand μ α β κ p v :=
  mul_nonneg (mul_nonneg (by positivity) (degrad_nonneg hκ₀ hκ₁ v))
    (regStrainDensity_nonneg hβ hκ₀ hκ₁ p v)
/-- Linear-elastic limit `β = 0` of `regElasticIntegrand`. -/
theorem regElasticIntegrand_beta_zero (μ : ℝ) {α : ℝ} (hα : α ≠ 0) (κ : ℝ) (p : PlanarE2)
    (v : ℝ) : regElasticIntegrand μ α 0 κ p v = (μ / 2) * degrad κ v * ‖p‖ ^ 2 := by
  rw [regElasticIntegrand_def, regStrainDensity_beta_zero hα]
/-- At `v = 1`, `regElasticIntegrand` equals `(μ / 2) * sharpStrainDensity α β p`. -/
theorem regElasticIntegrand_one_eq (μ α β κ : ℝ) (p : PlanarE2) :
    regElasticIntegrand μ α β κ p 1 = (μ / 2) * sharpStrainDensity α β p := by
  rw [regElasticIntegrand_def, degrad_one, mul_one, regStrainDensity_one]
/-- Uniform upper bound `regElasticIntegrand μ α β κ p v ≤ μ / (2 * β)` for `μ ≥ 0`, `α > 0`,
`β > 0`, `0 ≤ κ ≤ 1`. -/
theorem regElasticIntegrand_le_bound {μ α β κ : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 < β)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (p : PlanarE2) (v : ℝ) :
    regElasticIntegrand μ α β κ p v ≤ μ / (2 * β) := by
  rw [regElasticIntegrand_def, regStrainDensity_def]
  have hq : 0 ≤ degrad κ v := degrad_nonneg hκ₀ hκ₁ v
  rcases eq_or_lt_of_le hq with hq0 | hqpos
  · rw [← hq0, mul_zero, zero_mul]; positivity
  rcases eq_or_ne p 0 with rfl | hp
  · rw [norm_zero, zero_pow two_ne_zero, zero_div, mul_zero]; positivity
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hba : 0 < β ^ α := Real.rpow_pos_of_pos hβ α
  have hqa : 0 < degrad κ v ^ α := Real.rpow_pos_of_pos hqpos α
  have hpa : 0 < ‖p‖ ^ (2 * α) := Real.rpow_pos_of_pos hn (2 * α)
  have hprod : (β ^ α * degrad κ v ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α) = β * degrad κ v * ‖p‖ ^ 2 := by
    rw [Real.mul_rpow (mul_pos hba hqa).le hpa.le, Real.mul_rpow hba.le hqa.le,
      ← Real.rpow_mul hβ.le, ← Real.rpow_mul hqpos.le, ← Real.rpow_mul hn.le]
    simp only [mul_one_div_cancel hα.ne', Real.rpow_one]
    rw [show 2 * α * (1 / α) = ((2 : ℕ) : ℝ) by field_simp; norm_num, Real.rpow_natCast]
  have hden : β * degrad κ v * ‖p‖ ^ 2 ≤ (1 + β ^ α * degrad κ v ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α) :=
    hprod ▸ Real.rpow_le_rpow (mul_pos (mul_pos hba hqa) hpa).le (by linarith) (by positivity)
  have hfrac : degrad κ v *
      (‖p‖ ^ 2 / (1 + β ^ α * degrad κ v ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α)) ≤ 1 / β := by
    rw [← mul_div_assoc]
    calc degrad κ v * ‖p‖ ^ 2 / (1 + β ^ α * degrad κ v ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α)
        ≤ degrad κ v * ‖p‖ ^ 2 / (β * degrad κ v * ‖p‖ ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg hqpos.le (sq_nonneg _)) (by positivity) hden
      _ = 1 / β := by field_simp [hqpos.ne', hn.ne', hβ.ne']
  calc (μ / 2) * degrad κ v * (‖p‖ ^ 2 / (1 + β ^ α * degrad κ v ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α))
      = (μ / 2) * (degrad κ v *
          (‖p‖ ^ 2 / (1 + β ^ α * degrad κ v ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α))) := by ring
    _ ≤ (μ / 2) * (1 / β) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = μ / (2 * β) := by ring
/-- Exact monotonicity in a degradation scalar `0 ≤ q₁ ≤ q₂` for `α > 0` and `β ≥ 0`. -/
theorem mul_regStrainKernel_mono {α β q₁ q₂ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hq₁ : 0 ≤ q₁)
    (hq : q₁ ≤ q₂) (p : PlanarE2) :
    q₁ * (‖p‖ ^ 2 / (1 + β ^ α * q₁ ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α)) ≤
      q₂ * (‖p‖ ^ 2 / (1 + β ^ α * q₂ ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α)) := by
  have hq₂ : 0 ≤ q₂ := hq₁.trans hq
  rcases eq_or_lt_of_le hq₁ with rfl | hq₁pos
  · rw [zero_mul]
    have h1 : 0 ≤ 1 + β ^ α * q₂ ^ α * ‖p‖ ^ (2 * α) := by
      linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ α) (Real.rpow_nonneg hq₂ α))
        (Real.rpow_nonneg (norm_nonneg p) (2 * α))]
    exact mul_nonneg hq₂ (div_nonneg (sq_nonneg _) (Real.rpow_nonneg h1 _))
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hq₂pos : 0 < q₂ := hq₁pos.trans_le hq
  have hrew (q : ℝ) (hqpos : 0 < q) :
      q * (‖p‖ ^ 2 / (1 + β ^ α * q ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α)) =
        ‖p‖ ^ 2 / (q ^ (-α) + β ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α) := by
    have hq_inv : q⁻¹ = (q ^ (-α)) ^ (1 / α) := by
      rw [← Real.rpow_mul hqpos.le, neg_mul, mul_one_div_cancel hα.ne', Real.rpow_neg_one]
    have hbase_pos : 0 < 1 + β ^ α * q ^ α * ‖p‖ ^ (2 * α) := by
      linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ α) (Real.rpow_nonneg hqpos.le α))
        (Real.rpow_nonneg (norm_nonneg p) (2 * α))]
    have hmul : q⁻¹ * (1 + β ^ α * q ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α) =
        (q ^ (-α) + β ^ α * ‖p‖ ^ (2 * α)) ^ (1 / α) := by
      rw [hq_inv, ← Real.mul_rpow (Real.rpow_nonneg hqpos.le _) hbase_pos.le, mul_add, mul_one]
      congr 1
      have hc : q ^ (-α) * (β ^ α * q ^ α * ‖p‖ ^ (2 * α)) =
          (q ^ (-α) * q ^ α) * (β ^ α * ‖p‖ ^ (2 * α)) := by ring
      rw [hc, ← Real.rpow_add hqpos, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [← hmul]; field_simp [hqpos.ne', hbase_pos.ne']
  rw [hrew q₁ hq₁pos, hrew q₂ hq₂pos]
  have hneg : q₂ ^ (-α) ≤ q₁ ^ (-α) := by
    rw [Real.rpow_neg hq₂pos.le, Real.rpow_neg hq₁pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hq₁pos α) (Real.rpow_le_rpow hq₁pos.le hq hα.le)
  have hbase₂ : 0 < q₂ ^ (-α) + β ^ α * ‖p‖ ^ (2 * α) := by
    linarith [Real.rpow_pos_of_pos hq₂pos (-α),
      mul_nonneg (Real.rpow_nonneg hβ α) (Real.rpow_nonneg (norm_nonneg p) (2 * α))]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hbase₂ _)
    (Real.rpow_le_rpow hbase₂.le (by linarith) (by positivity))
/-- Monotonicity of `regElasticIntegrand` in `degrad`: if `0 ≤ degrad κ₁ v₁ ≤ degrad κ₂ v₂`,
`μ ≥ 0`, `α > 0`, `β ≥ 0`, then `regElasticIntegrand` increases. -/
theorem regElasticIntegrand_mono_degrad {μ α β κ₁ κ₂ : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α)
    (hβ : 0 ≤ β) {p : PlanarE2} {v₁ v₂ : ℝ} (hq₁ : 0 ≤ degrad κ₁ v₁)
    (hq : degrad κ₁ v₁ ≤ degrad κ₂ v₂) :
    regElasticIntegrand μ α β κ₁ p v₁ ≤ regElasticIntegrand μ α β κ₂ p v₂ := by
  simp only [regElasticIntegrand_def, regStrainDensity_def]
  rw [mul_assoc (μ / 2), mul_assoc (μ / 2)]
  exact mul_le_mul_of_nonneg_left (mul_regStrainKernel_mono hα hβ hq₁ hq p) (by positivity)
/-- Truncating `v` below at `0` does not increase `regElasticIntegrand` (`0 ≤ κ ≤ 1`). -/
theorem regElasticIntegrand_max_zero_le {μ α β κ : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 ≤ β)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (p : PlanarE2) (v : ℝ) :
    regElasticIntegrand μ α β κ p (max v 0) ≤ regElasticIntegrand μ α β κ p v :=
  regElasticIntegrand_mono_degrad hμ hα hβ (degrad_nonneg hκ₀ hκ₁ _) (degrad_max_zero_le hκ₁ v)

private lemma aestronglyMeasurable_regElasticIntegrand {Ω : Opens PlanarE2} (μ α β κ : ℝ)
    (Φ φ : H1Space Ω) :
    AEStronglyMeasurable (fun x ↦ regElasticIntegrand μ α β κ
      (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x)) (volume.restrict (Ω : Set PlanarE2)) := by
  have hm : Measurable (fun z : PlanarE2 × ℝ ↦ regElasticIntegrand μ α β κ z.1 z.2) := by
    simp only [regElasticIntegrand_def, degrad_def]
    exact (measurable_const.mul ((measurable_const.mul (measurable_snd.pow_const 2)).add
      measurable_const)).mul (measurable_regStrainDensity α β κ)
  exact (hm.comp_aemeasurable ((Lp.memLp (TauCeti.W1p.gradient Φ)).aestronglyMeasurable.prodMk
    (Lp.memLp (TauCeti.W1p.value φ)).aestronglyMeasurable).aemeasurable).aestronglyMeasurable

/-- Exact integrability of `regElasticIntegrand` for all `Φ, φ ∈ H¹(Ω)` when `volume Ω ≠ ⊤`,
`μ ≥ 0`, `α > 0`, `β > 0`, and `0 ≤ κ ≤ 1`. -/
theorem integrable_regElasticIntegrand_of_beta_pos {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {μ α β κ : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 < β)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (Φ φ : H1Space Ω) :
    Integrable (fun x ↦ regElasticIntegrand μ α β κ
      (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x)) (volume.restrict (Ω : Set PlanarE2)) := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hΩ⟩
  refine Integrable.of_bound (aestronglyMeasurable_regElasticIntegrand μ α β κ Φ φ) (μ / (2 * β))
    (ae_of_all _ fun _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (regElasticIntegrand_nonneg hμ hβ.le hκ₀ hκ₁ _ _)]
  exact regElasticIntegrand_le_bound hμ hα hβ hκ₀ hκ₁ _ _
/-- Exact integrability of `regElasticIntegrand` for `Φ, φ ∈ H¹(Ω)` with `|φ| ≤ M` a.e.
(covering `β = 0`). -/
theorem integrable_regElasticIntegrand_of_ae_bdd {Ω : Opens PlanarE2} {μ α β κ M : ℝ}
    (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (Φ φ : H1Space Ω)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value φ x| ≤ M) :
    Integrable (fun x ↦ regElasticIntegrand μ α β κ
      (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x)) (volume.restrict (Ω : Set PlanarE2)) := by
  refine ((Lp.memLp (TauCeti.W1p.gradient Φ)).norm.integrable_sq.const_mul
    ((μ / 2) * ((1 - κ) * M ^ 2 + κ))).mono'
    (aestronglyMeasurable_regElasticIntegrand μ α β κ Φ φ) ?_
  filter_upwards [hφ] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (regElasticIntegrand_nonneg hμ hβ hκ₀ hκ₁ _ _),
    regElasticIntegrand_def]
  have hdeg_le : degrad κ (TauCeti.W1p.value φ x) ≤ (1 - κ) * M ^ 2 + κ := by
    rw [degrad_def]
    have hsq : TauCeti.W1p.value φ x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (TauCeti.W1p.value φ x)]
      exact sq_le_sq' (by linarith [abs_nonneg (TauCeti.W1p.value φ x)]) hx
    nlinarith [sub_nonneg.mpr hκ₁]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hdeg_le (by positivity : 0 ≤ μ / 2))
    (regStrainDensity_le_norm_sq hα hβ hκ₀ hκ₁ _ _) (regStrainDensity_nonneg hβ hκ₀ hκ₁ _ _)
    (mul_nonneg (by positivity) (by positivity : 0 ≤ (1 - κ) * M ^ 2 + κ))
/-- Integrability of `regElasticIntegrand` when `0 ≤ φ ≤ 1` a.e. on `Ω`. -/
theorem integrable_regElasticIntegrand_of_ae_mem_Icc {Ω : Opens PlanarE2} {μ α β κ : ℝ}
    (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (Φ φ : H1Space Ω)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x ∈ Set.Icc 0 1) :
    Integrable (fun x ↦ regElasticIntegrand μ α β κ
      (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x)) (volume.restrict (Ω : Set PlanarE2)) :=
  integrable_regElasticIntegrand_of_ae_bdd hμ hα hβ hκ₀ hκ₁ Φ φ (M := 1)
    (hφ.mono fun _ hx ↦ abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)

end RegularizedDensity

/-! ### Section 4: AT1 Regularized and Three-Field Energy Functionals -/

section RegularizedEnergies

/-- Extended-real regularized elastic energy `\widetilde{\mathcal{E}}(Φ, φ)`. -/
noncomputable def regElasticEnergyEN {Ω : Opens PlanarE2} (μ α β κ : ℝ)
    (Φ φ : H1Space Ω) : ℝ≥0∞ := ∫⁻ x in (Ω : Set PlanarE2), ENNReal.ofReal
  (regElasticIntegrand μ α β κ (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x))
/-- Defining formula for `regElasticEnergyEN`. -/
theorem regElasticEnergyEN_def {Ω : Opens PlanarE2} (μ α β κ : ℝ) (Φ φ : H1Space Ω) :
    regElasticEnergyEN μ α β κ Φ φ = ∫⁻ x in (Ω : Set PlanarE2), ENNReal.ofReal
      (regElasticIntegrand μ α β κ (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x)) := rfl
/-- Real-valued regularized elastic energy `\widetilde{\mathcal{E}}(Φ, φ)`. -/
noncomputable def regElasticEnergy {Ω : Opens PlanarE2} (μ α β κ : ℝ) (Φ φ : H1Space Ω) : ℝ :=
  ∫ x in (Ω : Set PlanarE2),
    regElasticIntegrand μ α β κ (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x)
/-- Defining formula for `regElasticEnergy`. -/
theorem regElasticEnergy_def {Ω : Opens PlanarE2} (μ α β κ : ℝ) (Φ φ : H1Space Ω) :
    regElasticEnergy μ α β κ Φ φ = ∫ x in (Ω : Set PlanarE2),
      regElasticIntegrand μ α β κ (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x) := rfl
/-- Nonnegativity of `regElasticEnergy` for `μ ≥ 0`, `β ≥ 0`, `0 ≤ κ ≤ 1`. -/
theorem regElasticEnergy_nonneg {Ω : Opens PlanarE2} {μ α β κ : ℝ} (hμ : 0 ≤ μ) (hβ : 0 ≤ β)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (Φ φ : H1Space Ω) : 0 ≤ regElasticEnergy μ α β κ Φ φ :=
  integral_nonneg fun _ ↦ regElasticIntegrand_nonneg hμ hβ hκ₀ hκ₁ _ _
/-- Exact agreement `regElasticEnergyEN = ENNReal.ofReal regElasticEnergy` under integrability. -/
theorem regElasticEnergyEN_eq_ofReal {Ω : Opens PlanarE2} {μ α β κ : ℝ} (hμ : 0 ≤ μ)
    (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) {Φ φ : H1Space Ω}
    (hint : Integrable (fun x ↦ regElasticIntegrand μ α β κ
      (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x)) (volume.restrict (Ω : Set PlanarE2))) :
    regElasticEnergyEN μ α β κ Φ φ = ENNReal.ofReal (regElasticEnergy μ α β κ Φ φ) := by
  rw [regElasticEnergyEN_def, regElasticEnergy_def, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ regElasticIntegrand_nonneg hμ hβ hκ₀ hκ₁ _ _)]

/-- Extended-real `AT1` regularized surface energy `\mathcal{H}(φ)`. -/
noncomputable def at1SurfaceEnergyEN {Ω : Opens PlanarE2} (cw ξ : ℝ) (φ : H1Space Ω) : ℝ≥0∞ :=
  ∫⁻ x in (Ω : Set PlanarE2), ENNReal.ofReal
    ((1 / cw) * ((1 - TauCeti.W1p.value φ x) / ξ + ξ * ‖TauCeti.W1p.gradient φ x‖ ^ 2))
/-- Defining formula for `at1SurfaceEnergyEN`. -/
theorem at1SurfaceEnergyEN_def {Ω : Opens PlanarE2} (cw ξ : ℝ) (φ : H1Space Ω) :
    at1SurfaceEnergyEN cw ξ φ = ∫⁻ x in (Ω : Set PlanarE2), ENNReal.ofReal ((1 / cw) *
      ((1 - TauCeti.W1p.value φ x) / ξ + ξ * ‖TauCeti.W1p.gradient φ x‖ ^ 2)) := rfl
/-- Real-valued `AT1` regularized surface energy `\mathcal{H}(φ)`. -/
noncomputable def at1SurfaceEnergy {Ω : Opens PlanarE2} (cw ξ : ℝ) (φ : H1Space Ω) : ℝ :=
  (1 / cw) * ∫ x in (Ω : Set PlanarE2),
    ((1 - TauCeti.W1p.value φ x) / ξ + ξ * ‖TauCeti.W1p.gradient φ x‖ ^ 2)
/-- Defining formula for `at1SurfaceEnergy`. -/
theorem at1SurfaceEnergy_def {Ω : Opens PlanarE2} (cw ξ : ℝ) (φ : H1Space Ω) :
    at1SurfaceEnergy cw ξ φ = (1 / cw) * ∫ x in (Ω : Set PlanarE2),
      ((1 - TauCeti.W1p.value φ x) / ξ + ξ * ‖TauCeti.W1p.gradient φ x‖ ^ 2) := rfl
/-- Integrability of the AT1 surface-energy integrand on finite-volume `Ω`. -/
theorem integrable_at1Surface {Ω : Opens PlanarE2} (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤)
    (cw ξ : ℝ) (φ : H1Space Ω) : Integrable (fun x ↦ (1 / cw) *
      ((1 - TauCeti.W1p.value φ x) / ξ + ξ * ‖TauCeti.W1p.gradient φ x‖ ^ 2))
      (volume.restrict (Ω : Set PlanarE2)) := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hΩ⟩
  have h1 : Integrable (fun _ : PlanarE2 ↦ (1 : ℝ)) (volume.restrict (Ω : Set PlanarE2)) :=
    integrableOn_const hΩ
  have hφ : Integrable (TauCeti.W1p.value φ) (volume.restrict (Ω : Set PlanarE2)) :=
    ((Lp.memLp (TauCeti.W1p.value φ)).mono_exponent one_le_two).integrable le_rfl
  exact (((h1.sub hφ).div_const ξ).add
    ((Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq.const_mul ξ)).const_mul (1 / cw)
/-- Nonnegativity of `at1SurfaceEnergy` when `0 ≤ cw`, `0 < ξ`, and `φ ≤ 1` a.e. -/
theorem at1SurfaceEnergy_nonneg {Ω : Opens PlanarE2} {cw ξ : ℝ} (hcw : 0 ≤ cw) (hξ : 0 < ξ)
    {φ : H1Space Ω} (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x ≤ 1) :
    0 ≤ at1SurfaceEnergy cw ξ φ := by
  rw [at1SurfaceEnergy_def]; refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
  filter_upwards [hφ] with _ hx
  exact add_nonneg (div_nonneg (sub_nonneg.mpr hx) hξ.le) (mul_nonneg hξ.le (sq_nonneg _))

private lemma at1Surface_const_one_ae {Ω : Opens PlanarE2}
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))] (ξ : ℝ) :
    (fun x ↦ (1 - (TauCeti.W1p.value (TauCeti.W1p.const 1 : H1Space Ω)) x) / ξ +
      ξ * ‖(TauCeti.W1p.gradient (TauCeti.W1p.const 1 : H1Space Ω)) x‖ ^ 2) =ᵐ[volume.restrict
      (Ω : Set PlanarE2)] fun _ ↦ 0 := by
  rw [TauCeti.W1p.value_const, TauCeti.W1p.gradient_const]
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set PlanarE2)) (1 : ℝ),
    Lp.coeFn_zero PlanarE2 2 (volume.restrict (Ω : Set PlanarE2))] with x h1 h0
  rw [h1, h0]; simp
/-- Undamaged constant phase-field `φ = 1` has zero `at1SurfaceEnergy`. -/
@[simp] theorem at1SurfaceEnergy_const_one (Ω : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))] (cw ξ : ℝ) :
    at1SurfaceEnergy cw ξ (TauCeti.W1p.const 1 : H1Space Ω) = 0 := by
  rw [at1SurfaceEnergy_def, integral_congr_ae (at1Surface_const_one_ae ξ), integral_zero, mul_zero]
/-- Undamaged constant phase-field `φ = 1` has zero `at1SurfaceEnergyEN`. -/
@[simp] theorem at1SurfaceEnergyEN_const_one (Ω : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))] (cw ξ : ℝ) :
    at1SurfaceEnergyEN cw ξ (TauCeti.W1p.const 1 : H1Space Ω) = 0 := by
  rw [at1SurfaceEnergyEN_def]
  have h0 : (fun x ↦ ENNReal.ofReal ((1 / cw) *
      ((1 - (TauCeti.W1p.value (TauCeti.W1p.const 1 : H1Space Ω)) x) / ξ +
        ξ * ‖(TauCeti.W1p.gradient (TauCeti.W1p.const 1 : H1Space Ω)) x‖ ^ 2))) =ᵐ[volume.restrict
      (Ω : Set PlanarE2)] fun _ ↦ 0 := by
    filter_upwards [at1Surface_const_one_ae ξ] with x hx
    rw [hx, mul_zero, ENNReal.ofReal_zero]
  rw [lintegral_congr_ae h0, lintegral_zero]
/-- Exact agreement `at1SurfaceEnergyEN = ENNReal.ofReal at1SurfaceEnergy`. -/
theorem at1SurfaceEnergyEN_eq_ofReal {Ω : Opens PlanarE2} (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤)
    {cw ξ : ℝ} (hcw : 0 < cw) (hξ : 0 < ξ) {φ : H1Space Ω}
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x ≤ 1) :
    at1SurfaceEnergyEN cw ξ φ = ENNReal.ofReal (at1SurfaceEnergy cw ξ φ) := by
  rw [at1SurfaceEnergyEN_def, at1SurfaceEnergy_def, ← integral_const_mul]
  refine (ofReal_integral_eq_lintegral_ofReal (integrable_at1Surface hΩ cw ξ φ) ?_).symm
  filter_upwards [hφ] with _ hx
  exact mul_nonneg (by positivity)
    (add_nonneg (div_nonneg (sub_nonneg.mpr hx) hξ.le) (mul_nonneg hξ.le (sq_nonneg _)))

/-- Extended-real constant-length-scale total energy `E_ξ(Φ, φ)`. -/
noncomputable def constXiTotalEnergyEN {Ω : Opens PlanarE2} (μ α β κ Gc cw ξ : ℝ)
    (Φ φ : H1Space Ω) : ℝ≥0∞ :=
  regElasticEnergyEN μ α β κ Φ φ + ENNReal.ofReal Gc * at1SurfaceEnergyEN cw ξ φ
/-- Defining formula for `constXiTotalEnergyEN`. -/
theorem constXiTotalEnergyEN_def {Ω : Opens PlanarE2} (μ α β κ Gc cw ξ : ℝ) (Φ φ : H1Space Ω) :
    constXiTotalEnergyEN μ α β κ Gc cw ξ Φ φ =
      regElasticEnergyEN μ α β κ Φ φ + ENNReal.ofReal Gc * at1SurfaceEnergyEN cw ξ φ := rfl
/-- Real-valued constant-length-scale total energy `E_ξ(Φ, φ)`. -/
noncomputable def constXiTotalEnergy {Ω : Opens PlanarE2} (μ α β κ Gc cw ξ : ℝ)
    (Φ φ : H1Space Ω) : ℝ := regElasticEnergy μ α β κ Φ φ + Gc * at1SurfaceEnergy cw ξ φ
/-- Defining formula for `constXiTotalEnergy`. -/
theorem constXiTotalEnergy_def {Ω : Opens PlanarE2} (μ α β κ Gc cw ξ : ℝ) (Φ φ : H1Space Ω) :
    constXiTotalEnergy μ α β κ Gc cw ξ Φ φ =
      regElasticEnergy μ α β κ Φ φ + Gc * at1SurfaceEnergy cw ξ φ := rfl
/-- Exact agreement `constXiTotalEnergyEN = ENNReal.ofReal constXiTotalEnergy` for `0 ≤ φ ≤ 1`
a.e. on a finite-volume domain. -/
theorem constXiTotalEnergyEN_eq_ofReal {Ω : Opens PlanarE2} (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤)
    {μ α β κ Gc cw ξ : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hGc : 0 ≤ Gc) (hcw : 0 < cw) (hξ : 0 < ξ) {Φ φ : H1Space Ω}
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x ∈ Set.Icc 0 1) :
    constXiTotalEnergyEN μ α β κ Gc cw ξ Φ φ =
      ENNReal.ofReal (constXiTotalEnergy μ α β κ Gc cw ξ Φ φ) := by
  have hφ1 : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x ≤ 1 :=
    hφ.mono fun _ hx ↦ hx.2
  rw [constXiTotalEnergyEN_def, constXiTotalEnergy_def,
    regElasticEnergyEN_eq_ofReal hμ hβ hκ₀ hκ₁
      (integrable_regElasticIntegrand_of_ae_mem_Icc hμ hα hβ hκ₀ hκ₁ Φ φ hφ),
    at1SurfaceEnergyEN_eq_ofReal hΩ hcw hξ hφ1, ← ENNReal.ofReal_mul hGc,
    ENNReal.ofReal_add (regElasticEnergy_nonneg hμ hβ hκ₀ hκ₁ Φ φ)
      (mul_nonneg hGc (at1SurfaceEnergy_nonneg hcw.le hξ hφ1))]

/-- Three-field surface integrand `(G_c / c_w) * ((1 - v + η) / ξ + ξ * ‖g‖²)`. -/
noncomputable def threeFieldSurfaceIntegrand (Gc cw eta xi v : ℝ) (g : PlanarE2) : ℝ :=
  (Gc / cw) * ((1 - v + eta) / xi + xi * ‖g‖ ^ 2)
/-- Defining formula for `threeFieldSurfaceIntegrand`. -/
theorem threeFieldSurfaceIntegrand_def (Gc cw eta xi v : ℝ) (g : PlanarE2) :
    threeFieldSurfaceIntegrand Gc cw eta xi v g =
      (Gc / cw) * ((1 - v + eta) / xi + xi * ‖g‖ ^ 2) := rfl
/-- Nonnegativity of `threeFieldSurfaceIntegrand`. -/
theorem threeFieldSurfaceIntegrand_nonneg {Gc cw eta xi v : ℝ} (hGc : 0 ≤ Gc) (hcw : 0 < cw)
    (hξ : 0 < xi) (hnum : 0 ≤ 1 - v + eta) (g : PlanarE2) :
    0 ≤ threeFieldSurfaceIntegrand Gc cw eta xi v g :=
  mul_nonneg (div_nonneg hGc hcw.le)
    (add_nonneg (div_nonneg hnum hξ.le) (mul_nonneg hξ.le (sq_nonneg _)))

/-- Extended-real three-field adaptive fracture energy functional `E_ξ(Φ, φ, ξ)`. -/
noncomputable def threeFieldTotalEnergyEN {Ω : Opens PlanarE2}
    (μ α β κ Gc cw eta delta : ℝ) (Φ φ : H1Space Ω) (xiField : PlanarE2 → ℝ) : ℝ≥0∞ :=
  regElasticEnergyEN μ α β κ Φ φ +
    (∫⁻ x in (Ω : Set PlanarE2), ENNReal.ofReal (threeFieldSurfaceIntegrand Gc cw eta (xiField x)
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x))) +
    ∫⁻ x in (Ω : Set PlanarE2), ENNReal.ofReal (delta * xiField x)
/-- Defining formula for `threeFieldTotalEnergyEN`. -/
theorem threeFieldTotalEnergyEN_def {Ω : Opens PlanarE2} (μ α β κ Gc cw eta delta : ℝ)
    (Φ φ : H1Space Ω) (xiField : PlanarE2 → ℝ) :
    threeFieldTotalEnergyEN μ α β κ Gc cw eta delta Φ φ xiField =
      regElasticEnergyEN μ α β κ Φ φ + (∫⁻ x in (Ω : Set PlanarE2), ENNReal.ofReal
        (threeFieldSurfaceIntegrand Gc cw eta (xiField x) (TauCeti.W1p.value φ x)
          (TauCeti.W1p.gradient φ x))) +
      ∫⁻ x in (Ω : Set PlanarE2), ENNReal.ofReal (delta * xiField x) := rfl
/-- Real-valued three-field adaptive fracture energy functional `E_ξ(Φ, φ, ξ)`. -/
noncomputable def threeFieldTotalEnergy {Ω : Opens PlanarE2}
    (μ α β κ Gc cw eta delta : ℝ) (Φ φ : H1Space Ω) (xiField : PlanarE2 → ℝ) : ℝ :=
  regElasticEnergy μ α β κ Φ φ +
    (∫ x in (Ω : Set PlanarE2), threeFieldSurfaceIntegrand Gc cw eta (xiField x)
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x)) +
    ∫ x in (Ω : Set PlanarE2), delta * xiField x
/-- Defining formula for `threeFieldTotalEnergy`. -/
theorem threeFieldTotalEnergy_def {Ω : Opens PlanarE2} (μ α β κ Gc cw eta delta : ℝ)
    (Φ φ : H1Space Ω) (xiField : PlanarE2 → ℝ) :
    threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ xiField =
      regElasticEnergy μ α β κ Φ φ + (∫ x in (Ω : Set PlanarE2),
        threeFieldSurfaceIntegrand Gc cw eta (xiField x) (TauCeti.W1p.value φ x)
          (TauCeti.W1p.gradient φ x)) +
      ∫ x in (Ω : Set PlanarE2), delta * xiField x := rfl
/-- Reduction of `threeFieldTotalEnergy` with `η = 0`, `δ = 0`, and `ξ` constant to
`constXiTotalEnergy`. -/
theorem threeFieldTotalEnergy_const_eq {Ω : Opens PlanarE2} (μ α β κ Gc cw ξ : ℝ)
    (Φ φ : H1Space Ω) :
    threeFieldTotalEnergy μ α β κ Gc cw 0 0 Φ φ (fun _ ↦ ξ) =
      constXiTotalEnergy μ α β κ Gc cw ξ Φ φ := by
  rw [threeFieldTotalEnergy_def, constXiTotalEnergy_def, at1SurfaceEnergy_def]
  simp_rw [threeFieldSurfaceIntegrand_def, add_zero, zero_mul, integral_zero, add_zero]
  have hmul : (fun x ↦ (Gc / cw) * ((1 - TauCeti.W1p.value φ x) / ξ +
      ξ * ‖TauCeti.W1p.gradient φ x‖ ^ 2)) = fun x ↦ (Gc * (1 / cw)) *
      ((1 - TauCeti.W1p.value φ x) / ξ + ξ * ‖TauCeti.W1p.gradient φ x‖ ^ 2) := by
    ext x; rw [div_eq_mul_one_div Gc cw]
  rw [hmul, integral_const_mul, mul_assoc]
/-- Extended-real reduction of `threeFieldTotalEnergyEN` to `constXiTotalEnergyEN`. -/
theorem threeFieldTotalEnergyEN_const_eq {Ω : Opens PlanarE2} (μ α β κ : ℝ) {Gc cw : ℝ}
    (hGc : 0 ≤ Gc) (ξ : ℝ) (Φ φ : H1Space Ω) :
    threeFieldTotalEnergyEN μ α β κ Gc cw 0 0 Φ φ (fun _ ↦ ξ) =
      constXiTotalEnergyEN μ α β κ Gc cw ξ Φ φ := by
  rw [threeFieldTotalEnergyEN_def, constXiTotalEnergyEN_def, at1SurfaceEnergyEN_def]
  simp only [zero_mul, ENNReal.ofReal_zero, lintegral_zero, add_zero]
  congr 1
  have hmul : (fun x ↦ ENNReal.ofReal (threeFieldSurfaceIntegrand Gc cw 0 ξ
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x))) =
      fun x ↦ ENNReal.ofReal Gc * ENNReal.ofReal ((1 / cw) *
        ((1 - TauCeti.W1p.value φ x) / ξ + ξ * ‖TauCeti.W1p.gradient φ x‖ ^ 2)) := by
    ext x; rw [threeFieldSurfaceIntegrand_def, add_zero, ← ENNReal.ofReal_mul hGc]; congr 1; ring
  rw [hmul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
/-- Exact agreement `threeFieldTotalEnergyEN = ENNReal.ofReal threeFieldTotalEnergy` on a
finite-volume domain for `0 ≤ φ ≤ 1` a.e. and `xiField` bounded in `[m, M]` (`0 < m`). -/
theorem threeFieldTotalEnergyEN_eq_ofReal {Ω : Opens PlanarE2} (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤)
    {μ α β κ Gc cw eta delta m M : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 ≤ β)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hGc : 0 ≤ Gc) (hcw : 0 < cw) (heta : 0 ≤ eta)
    (hdelta : 0 ≤ delta) (hm : 0 < m) {Φ φ : H1Space Ω} {xiField : PlanarE2 → ℝ}
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x ∈ Set.Icc 0 1)
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (Ω : Set PlanarE2)))
    (hxi_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), xiField x ∈ Set.Icc m M) :
    threeFieldTotalEnergyEN μ α β κ Gc cw eta delta Φ φ xiField =
      ENNReal.ofReal (threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ xiField) := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hΩ⟩
  have hφm := (Lp.memLp (TauCeti.W1p.value φ)).aestronglyMeasurable.aemeasurable
  have hgm := ((Lp.memLp (TauCeti.W1p.gradient φ)).aestronglyMeasurable.norm.pow 2).aemeasurable
  have hS1 : Integrable (fun x ↦ (Gc / cw) * ((1 - TauCeti.W1p.value φ x + eta) / xiField x))
      (volume.restrict (Ω : Set PlanarE2)) := by
    refine Integrable.of_bound ((aemeasurable_const.mul (((aemeasurable_const.sub hφm).add
      aemeasurable_const).div hxi_meas.aemeasurable)).aestronglyMeasurable)
      ((Gc / cw) * ((1 + eta) / m)) ?_
    filter_upwards [hφ, hxi_bounds] with x hxφ hxxi
    have hnn : 0 ≤ (Gc / cw) * ((1 - TauCeti.W1p.value φ x + eta) / xiField x) :=
      mul_nonneg (div_nonneg hGc hcw.le) (div_nonneg (by linarith [hxφ.2]) (hm.trans_le hxxi.1).le)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left
      (div_le_div₀ (by linarith) (by linarith [hxφ.1]) hm hxxi.1) (div_nonneg hGc hcw.le)
  have hS2 : Integrable (fun x ↦ (Gc / cw) * (xiField x * ‖TauCeti.W1p.gradient φ x‖ ^ 2))
      (volume.restrict (Ω : Set PlanarE2)) := by
    refine ((Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq.const_mul
      ((Gc / cw) * max M 0)).mono'
      (aemeasurable_const.mul (hxi_meas.aemeasurable.mul hgm)).aestronglyMeasurable ?_
    filter_upwards [hxi_bounds] with x hxxi
    have hnn : 0 ≤ (Gc / cw) * (xiField x * ‖TauCeti.W1p.gradient φ x‖ ^ 2) :=
      mul_nonneg (div_nonneg hGc hcw.le) (mul_nonneg (hm.le.trans hxxi.1) (sq_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hxxi.2.trans (le_max_left M 0)) (sq_nonneg _))
      (div_nonneg hGc hcw.le)
  have hintS : Integrable (fun x ↦ threeFieldSurfaceIntegrand Gc cw eta (xiField x)
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x)) (volume.restrict (Ω : Set PlanarE2)) := by
    refine (hS1.add hS2).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]; rw [threeFieldSurfaceIntegrand_def, mul_add]
  have hnnS : 0 ≤ᵐ[volume.restrict (Ω : Set PlanarE2)] fun x ↦ threeFieldSurfaceIntegrand Gc cw eta
      (xiField x) (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) := by
    filter_upwards [hφ, hxi_bounds] with x hxφ hxxi
    exact threeFieldSurfaceIntegrand_nonneg hGc hcw (hm.trans_le hxxi.1) (by linarith [hxφ.2]) _
  have hintP : Integrable (fun x ↦ delta * xiField x) (volume.restrict (Ω : Set PlanarE2)) := by
    refine Integrable.of_bound (hxi_meas.const_mul delta) (delta * max M 0) ?_
    filter_upwards [hxi_bounds] with x hxxi
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdelta (hm.le.trans hxxi.1))]
    exact mul_le_mul_of_nonneg_left (hxxi.2.trans (le_max_left M 0)) hdelta
  have hnnP : 0 ≤ᵐ[volume.restrict (Ω : Set PlanarE2)] fun x ↦ delta * xiField x :=
    hxi_bounds.mono fun _ hxxi ↦ mul_nonneg hdelta (hm.le.trans hxxi.1)
  rw [threeFieldTotalEnergyEN_def, threeFieldTotalEnergy_def,
    regElasticEnergyEN_eq_ofReal hμ hβ hκ₀ hκ₁
      (integrable_regElasticIntegrand_of_ae_mem_Icc hμ hα hβ hκ₀ hκ₁ Φ φ hφ),
    ← ofReal_integral_eq_lintegral_ofReal hintS hnnS,
    ← ofReal_integral_eq_lintegral_ofReal hintP hnnP,
    ENNReal.ofReal_add (add_nonneg (regElasticEnergy_nonneg hμ hβ hκ₀ hκ₁ Φ φ)
      (integral_nonneg_of_ae hnnS)) (integral_nonneg_of_ae hnnP),
    ENNReal.ofReal_add (regElasticEnergy_nonneg hμ hβ hκ₀ hκ₁ Φ φ) (integral_nonneg_of_ae hnnS)]

end RegularizedEnergies

/-! ### Section 5: Concrete Evaluation Witnesses on `unitSquareOpen` -/

section UnitSquareWitnesses

/-- Exact closed-form evaluation on `unitSquareOpen` for any `Φ ∈ H¹(unitSquareOpen)` with
constant weak gradient `v₀` a.e. and undamaged phase-field `φ = 1`. -/
theorem constXiTotalEnergy_unitSquareOpen_const_one_of_grad_ae_eq (μ α β κ Gc cw ξ eta delta : ℝ)
    (v₀ : PlanarE2) {Φ : H1Space unitSquareOpen}
    (hgrad : TauCeti.W1p.gradient Φ =ᵐ[volume.restrict (unitSquareOpen : Set PlanarE2)]
      fun _ ↦ v₀) :
    let _ : IsFiniteMeasure (volume.restrict (unitSquareOpen : Set PlanarE2)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_unitSquareOpen_eq_one]; exact ENNReal.one_lt_top⟩
    regElasticEnergy μ α β κ Φ (TauCeti.W1p.const 1) = (μ / 2) * sharpStrainDensity α β v₀ ∧
    constXiTotalEnergy μ α β κ Gc cw ξ Φ (TauCeti.W1p.const 1) =
      (μ / 2) * sharpStrainDensity α β v₀ ∧
    threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ (TauCeti.W1p.const 1) (fun _ ↦ ξ) =
      (μ / 2) * sharpStrainDensity α β v₀ + (Gc / cw) * (eta / ξ) + delta * ξ ∧
    sharpBulkEnergy unitSquareOpen α β (TauCeti.W1p.value Φ) = sharpStrainDensity α β v₀ := by
  let _ : IsFiniteMeasure (volume.restrict (unitSquareOpen : Set PlanarE2)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitSquareOpen_eq_one]; exact ENNReal.one_lt_top⟩
  have hreal_vol : (volume : Measure PlanarE2).real (unitSquareOpen : Set PlanarE2) = 1 := by
    rw [Measure.real_def, volume_unitSquareOpen_eq_one, ENNReal.toReal_one]
  have hconst1 : (TauCeti.W1p.value (TauCeti.W1p.const 1 : H1Space unitSquareOpen) :
      PlanarE2 → ℝ) =ᵐ[volume.restrict (unitSquareOpen : Set PlanarE2)] fun _ ↦ 1 := by
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict (unitSquareOpen : Set PlanarE2)) (1 : ℝ)
  have hreg : regElasticEnergy μ α β κ Φ (TauCeti.W1p.const 1) =
      (μ / 2) * sharpStrainDensity α β v₀ := by
    rw [regElasticEnergy_def]
    have hae : (fun x ↦ regElasticIntegrand μ α β κ (TauCeti.W1p.gradient Φ x)
        (TauCeti.W1p.value (TauCeti.W1p.const 1 : H1Space unitSquareOpen) x)) =ᵐ[volume.restrict
        (unitSquareOpen : Set PlanarE2)] fun _ ↦ (μ / 2) * sharpStrainDensity α β v₀ := by
      filter_upwards [hgrad, hconst1] with x hxg hx1; rw [hxg, hx1, regElasticIntegrand_one_eq]
    rw [integral_congr_ae hae, setIntegral_const, hreal_vol, smul_eq_mul, one_mul]
  refine ⟨hreg, ?_, ?_, ?_⟩
  · rw [constXiTotalEnergy_def, hreg, at1SurfaceEnergy_const_one, mul_zero, add_zero]
  · rw [threeFieldTotalEnergy_def, hreg]
    have hsurf_ae : (fun x ↦ threeFieldSurfaceIntegrand Gc cw eta ξ
        (TauCeti.W1p.value (TauCeti.W1p.const 1 : H1Space unitSquareOpen) x)
        (TauCeti.W1p.gradient (TauCeti.W1p.const 1 : H1Space unitSquareOpen) x)) =ᵐ[volume.restrict
        (unitSquareOpen : Set PlanarE2)] fun _ ↦ (Gc / cw) * (eta / ξ) := by
      rw [TauCeti.W1p.gradient_const]
      filter_upwards [hconst1, Lp.coeFn_zero PlanarE2 2
        (volume.restrict (unitSquareOpen : Set PlanarE2))] with x hx1 hxg0
      rw [hx1, hxg0, Pi.zero_apply, threeFieldSurfaceIntegrand_def, sub_self, zero_add, norm_zero,
        zero_pow two_ne_zero, mul_zero, add_zero]
    rw [integral_congr_ae hsurf_ae, setIntegral_const, setIntegral_const, hreal_vol, smul_eq_mul,
      smul_eq_mul, one_mul, one_mul]
  · rw [sharpBulkEnergy_eq_of_h1, integral_congr_ae (hgrad.mono fun _ hx ↦ congrArg _ hx),
      setIntegral_const, hreal_vol, smul_eq_mul, one_mul]

/-- Explicit affine witness on `unitSquareOpen` with `‖∇Φ‖ = 1` a.e. and `φ = 1`. -/
theorem exists_affine_undamaged_energy_unitSquareOpen :
    let _ : IsFiniteMeasure (volume.restrict (unitSquareOpen : Set PlanarE2)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_unitSquareOpen_eq_one]; exact ENNReal.one_lt_top⟩
    ∃ Φ : H1Space unitSquareOpen,
      ∀ {μ α β κ Gc cw ξ eta delta : ℝ}, 0 ≤ μ → 0 ≤ β → 0 ≤ κ → κ ≤ 1 →
        constXiTotalEnergy μ α β κ Gc cw ξ Φ (TauCeti.W1p.const 1) =
          (μ / 2) / (1 + β ^ α) ^ (1 / α) ∧
        constXiTotalEnergyEN μ α β κ Gc cw ξ Φ (TauCeti.W1p.const 1) =
          ENNReal.ofReal ((μ / 2) / (1 + β ^ α) ^ (1 / α)) ∧
        threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ (TauCeti.W1p.const 1) (fun _ ↦ ξ) =
          (μ / 2) / (1 + β ^ α) ^ (1 / α) + (Gc / cw) * (eta / ξ) + delta * ξ ∧
        sharpBulkEnergy unitSquareOpen α β (TauCeti.W1p.value Φ) = 1 / (1 + β ^ α) ^ (1 / α) := by
  let _ : IsFiniteMeasure (volume.restrict (unitSquareOpen : Set PlanarE2)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitSquareOpen_eq_one]; exact ENNReal.one_lt_top⟩
  let v₀ : PlanarE2 := PiLp.single 2 0 (1 : ℝ)
  let ℓ : StrongDual ℝ PlanarE2 := innerSL ℝ v₀
  obtain ⟨Φ, _, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (p := 2) isBounded_unitSquareOpen ℓ
  have hdual : (InnerProductSpace.toDual ℝ PlanarE2).symm ℓ = v₀ :=
    (InnerProductSpace.toDual ℝ PlanarE2).symm_apply_eq.mpr (by ext w; simp [ℓ])
  rw [hdual] at hgrad
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀, PiLp.norm_single]
  refine ⟨Φ, fun {μ α β κ Gc cw ξ eta delta} hμ hβ hκ₀ hκ₁ ↦ ?_⟩
  have heval := constXiTotalEnergy_unitSquareOpen_const_one_of_grad_ae_eq
    μ α β κ Gc cw ξ eta delta v₀ hgrad
  have hsd : sharpStrainDensity α β v₀ = 1 / (1 + β ^ α) ^ (1 / α) := by
    rw [sharpStrainDensity_def, hv₀_norm, one_pow, Real.one_rpow, mul_one]
  have hconst_mem : (TauCeti.W1p.value (TauCeti.W1p.const 1 : H1Space unitSquareOpen) :
      PlanarE2 → ℝ) =ᵐ[volume.restrict (unitSquareOpen : Set PlanarE2)] fun _ ↦ 1 := by
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict (unitSquareOpen : Set PlanarE2)) (1 : ℝ)
  have hreg_int : Integrable (fun x ↦ regElasticIntegrand μ α β κ (TauCeti.W1p.gradient Φ x)
      (TauCeti.W1p.value (TauCeti.W1p.const 1 : H1Space unitSquareOpen) x))
      (volume.restrict (unitSquareOpen : Set PlanarE2)) := by
    refine (integrableOn_const (by rw [volume_unitSquareOpen_eq_one]; exact ENNReal.one_ne_top) :
      Integrable (fun _ ↦ (μ / 2) * sharpStrainDensity α β v₀)
        (volume.restrict (unitSquareOpen : Set PlanarE2))).congr ?_
    filter_upwards [hgrad, hconst_mem] with x hxg hx1; rw [hxg, hx1, regElasticIntegrand_one_eq]
  have hEN : constXiTotalEnergyEN μ α β κ Gc cw ξ Φ (TauCeti.W1p.const 1) =
      ENNReal.ofReal ((μ / 2) / (1 + β ^ α) ^ (1 / α)) := by
    rw [constXiTotalEnergyEN_def, regElasticEnergyEN_eq_ofReal hμ hβ hκ₀ hκ₁ hreg_int,
      at1SurfaceEnergyEN_const_one, mul_zero, add_zero, heval.1, hsd, mul_one_div]
  exact ⟨by rw [heval.2.1, hsd, mul_one_div], hEN,
    by rw [heval.2.2.1, hsd, mul_one_div], by rw [heval.2.2.2, hsd]⟩

/-- Non-vacuity witness for `admissibleSBVSet` and `IsSharpQuasiStaticStep` on `unitSquareOpen`
with zero boundary datum and empty pre-existing crack. -/
theorem isSharpQuasiStaticStep_zero_unitSquareOpen (Ω_D : Opens PlanarE2) (α β Gc : ℝ) :
    IsSharpQuasiStaticStep unitSquareOpen Ω_D α β Gc 0 ∅ 0 ∅ ∅ := by
  let _ : IsFiniteMeasure (volume.restrict (unitSquareOpen : Set PlanarE2)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitSquareOpen_eq_one]; exact ENNReal.one_lt_top⟩
  have hzero_sbv : IsSBV unitSquareOpen (0 : PlanarE2 → ℝ) ∅ := by
    have h0 : (TauCeti.W1p.value (0 : H1Space unitSquareOpen) : PlanarE2 → ℝ) =ᵐ[volume.restrict
        (unitSquareOpen : Set PlanarE2)] (0 : PlanarE2 → ℝ) := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
    exact (isSBV_congr_ae h0).mp (isSBV_empty_of_h1_of_isBounded isBounded_unitSquareOpen 0)
  have hbulk0 : sharpBulkEnergyEN unitSquareOpen α β 0 = 0 := by
    have h0grad : sbvApproxGrad unitSquareOpen (0 : PlanarE2 → ℝ) =ᵐ[volume.restrict
        (unitSquareOpen : Set PlanarE2)] 0 := by
      have h0val : (0 : PlanarE2 → ℝ) =ᵐ[volume.restrict (unitSquareOpen : Set PlanarE2)]
          TauCeti.W1p.value (0 : H1Space unitSquareOpen) := by
        rw [← TauCeti.W1p.valueL_apply, map_zero]; exact (Lp.coeFn_zero ℝ 2 _).symm
      refine (sbvApproxGrad_congr_ae h0val).trans ((sbvApproxGrad_h1_ae_eq 0).trans ?_)
      rw [← TauCeti.W1p.gradientL_apply, map_zero]; exact Lp.coeFn_zero PlanarE2 2 _
    rw [sharpBulkEnergyEN_def]
    have hae : (fun x ↦ ENNReal.ofReal (sharpStrainDensity α β
        (sbvApproxGrad unitSquareOpen (0 : PlanarE2 → ℝ) x))) =ᵐ[volume.restrict
        (unitSquareOpen : Set PlanarE2)] fun _ ↦ 0 := by
      filter_upwards [h0grad] with x hx
      rw [hx, Pi.zero_apply, sharpStrainDensity_zero, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hae, lintegral_zero]
  refine ⟨⟨hzero_sbv, EventuallyEq.rfl⟩, by simp, fun v J_v _ ↦ ?_⟩
  rw [hbulk0, sharpSurfaceEnergyEN_empty, zero_add]; exact zero_le

end UnitSquareWitnesses

end

end Papers.arxiv_2506_23249
