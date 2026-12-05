/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Francesca Cavallini,
   Svetlana Dubinkina, Gabriel J. Lord, "Neural Field Equations with random data",
   arXiv:2505.16343, https://arxiv.org/abs/2505.16343. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2505_16343.FiniteDimensionalNoise
public import Papers.arxiv_2505_16343.ProjectedSubSigma

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Spatially-Projected Finite-Dimensional Noise Reduction (§6.2)

Formalizes the finite-dimensional parametric projected problem and reduction theorems from Section 6
of *Neural Field Equations with random data* (`arXiv:2505.16343`, `manuscript.tex:2731-2745` and
`3033-3056`) under standard Lean axioms:

1. **Parametric projected problem (`prob:FiniteDimNRNF_Pn` / `eq:unEquation`)**:
   `IsFiniteDimNRNFProjSolution`, pointwise correspondence with `IsNRNFProjPathSolution`,
   `ρ`-a.s. uniqueness (`eq_of_isFiniteDimNRNFProjSolution`), and pullback transfer
   (`isFiniteDimNRNFProjSolution_of_isNRNFProjSolution_comp`).
2. **Finite-dimensional noise solution in the projected problem (`lem:finDimNoise_Pn`)**:
   `finDimNoise_proj_linear` and `finDimNoise_proj_nonlinear`.
3. **`L^p_ρ`-regularity in the projected problem (`cor:uLRho_Pn`)**:
   `cor_uLRho_proj_linear` and `cor_uLRho_proj_nonlinear`.

## Main declarations

* `Papers.arxiv_2505_16343.IsFiniteDimNRNFProjSolution`,
  `Papers.arxiv_2505_16343.eq_of_isFiniteDimNRNFProjSolution`,
  `Papers.arxiv_2505_16343.isFiniteDimNRNFProjSolution_of_isNRNFProjSolution_comp`.
* `Papers.arxiv_2505_16343.finDimNoise_proj_linear`,
  `Papers.arxiv_2505_16343.finDimNoise_proj_nonlinear`.
* `Papers.arxiv_2505_16343.cor_uLRho_proj_linear`,
  `Papers.arxiv_2505_16343.cor_uLRho_proj_nonlinear`.

## Source correspondence

* `prob:FiniteDimNRNF_Pn`, `eq:unEquation` (`manuscript.tex:2731-2745`):
  `IsFiniteDimNRNFProjSolution`.
* `lem:finDimNoise_Pn` (`manuscript.tex:3033-3049`): `finDimNoise_proj_linear`,
  `finDimNoise_proj_nonlinear`.
* `cor:uLRho_Pn` (`manuscript.tex:3051-3056`): `cor_uLRho_proj_linear`,
  `cor_uLRho_proj_nonlinear`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_16343

universe u

section ProjectedFinDimNoise

/-- Solution predicate for **`prob:FiniteDimNRNF_Pn`** (`eq:unEquation`): `utilde` is strongly
`ρ`-measurable in `C¹([0, T], X)` and solves `u_n'(t, y) = P_n N(t, u_n(t, y), y)`,
`u_n(0, y) = P_n v_hat(y)` `ρ`-almost everywhere. -/
def IsFiniteDimNRNFProjSolution {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice) {mw mf mg mv : ℕ}
    (ρ : Measure (Fin (jointDim mode mw mf mg mv) → ℝ))
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) (wtilde : (Fin mw → ℝ) → KernelSpace D c)
    (ftilde : (Fin mf → ℝ) → BoundedContDiffOne)
    (gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (vtilde : (Fin mv → ℝ) → PhaseSpace D c)
    (utilde : (Fin (jointDim mode mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c)) :
    Prop :=
  IsStrongRandomVariable ρ utilde ∧
  ∀ᵐ y ∂ρ, utilde y ⟨0, left_mem_Icc.mpr hT.le⟩ = P (paramV mode vtilde y) ∧
    ∀ t : Set.Icc (0 : ℝ) T, (utilde y).derivFun t = P (vectorField mode c (utilde y t)
      (paramW mode wtilde y) (paramF mode ftilde y) (paramG mode gtilde y t))

theorem isFiniteDimNRNFProjSolution_def {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice) {mw mf mg mv : ℕ}
    (ρ : Measure (Fin (jointDim mode mw mf mg mv) → ℝ))
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) (wtilde : (Fin mw → ℝ) → KernelSpace D c)
    (ftilde : (Fin mf → ℝ) → BoundedContDiffOne)
    (gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (vtilde : (Fin mv → ℝ) → PhaseSpace D c)
    (utilde : (Fin (jointDim mode mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsFiniteDimNRNFProjSolution hT mode c ρ P wtilde ftilde gtilde vtilde utilde =
      (IsStrongRandomVariable ρ utilde ∧
      ∀ᵐ y ∂ρ, utilde y ⟨0, left_mem_Icc.mpr hT.le⟩ = P (paramV mode vtilde y) ∧
        ∀ t : Set.Icc (0 : ℝ) T, (utilde y).derivFun t = P (vectorField mode c (utilde y t)
          (paramW mode wtilde y) (paramF mode ftilde y) (paramG mode gtilde y t))) := by rfl

@[simp, grind =] theorem isFiniteDimNRNFProjSolution_iff {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {T : ℝ} (hT : 0 < T) (mode : ModelMode)
    (c : PhaseChoice) {mw mf mg mv : ℕ} (ρ : Measure (Fin (jointDim mode mw mf mg mv) → ℝ))
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) (wtilde : (Fin mw → ℝ) → KernelSpace D c)
    (ftilde : (Fin mf → ℝ) → BoundedContDiffOne)
    (gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (vtilde : (Fin mv → ℝ) → PhaseSpace D c)
    (utilde : (Fin (jointDim mode mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsFiniteDimNRNFProjSolution hT mode c ρ P wtilde ftilde gtilde vtilde utilde ↔
      IsStrongRandomVariable ρ utilde ∧
      ∀ᵐ y ∂ρ, utilde y ⟨0, left_mem_Icc.mpr hT.le⟩ = P (paramV mode vtilde y) ∧
        ∀ t : Set.Icc (0 : ℝ) T, (utilde y).derivFun t = P (vectorField mode c (utilde y t)
          (paramW mode wtilde y) (paramF mode ftilde y) (paramG mode gtilde y t)) := by
  exact Iff.rfl

theorem isFiniteDimNRNFProjSolution_linear_ftilde_congr {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {T : ℝ} (hT : 0 < T) (c : PhaseChoice)
    {mw mf mg mv : ℕ} (ρ : Measure (Fin (jointDim .linear mw mf mg mv) → ℝ))
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) (wtilde : (Fin mw → ℝ) → KernelSpace D c)
    (ftilde₁ ftilde₂ : (Fin mf → ℝ) → BoundedContDiffOne)
    (gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (vtilde : (Fin mv → ℝ) → PhaseSpace D c)
    (utilde : (Fin (jointDim .linear mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsFiniteDimNRNFProjSolution hT .linear c ρ P wtilde ftilde₁ gtilde vtilde utilde ↔
      IsFiniteDimNRNFProjSolution hT .linear c ρ P wtilde ftilde₂ gtilde vtilde utilde := by
  simp only [isFiniteDimNRNFProjSolution_iff, paramF_linear]

theorem isFiniteDimNRNFProjSolution_pointwise_iff_isNRNFProjPathSolution
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {T : ℝ} (hT : 0 < T)
    (mode : ModelMode) (c : PhaseChoice) {mw mf mg mv : ℕ}
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) (wtilde : (Fin mw → ℝ) → KernelSpace D c)
    (ftilde : (Fin mf → ℝ) → BoundedContDiffOne)
    (gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (vtilde : (Fin mv → ℝ) → PhaseSpace D c) (y : Fin (jointDim mode mw mf mg mv) → ℝ)
    (u₀ : ContDiffOneIcc T hT (PhaseSpace D c)) :
    (u₀ ⟨0, left_mem_Icc.mpr hT.le⟩ = P (paramV mode vtilde y) ∧
      ∀ t : Set.Icc (0 : ℝ) T, u₀.derivFun t = P (vectorField mode c (u₀ t)
        (paramW mode wtilde y) (paramF mode ftilde y) (paramG mode gtilde y t))) ↔
      IsNRNFProjPathSolution hT mode c P wtilde ftilde gtilde vtilde
        ((jointParamEquiv mode mw mf mg mv).symm y) u₀ := by
  rw [isNRNFProjPathSolution_iff]
  have hv : paramV mode vtilde y =
      vtilde (eventV mode ((jointParamEquiv mode mw mf mg mv).symm y)) := by
    rw [paramV_def, extractV_def]
  have hvf : ∀ t : Set.Icc (0 : ℝ) T, vectorField mode c (u₀ t) (paramW mode wtilde y)
      (paramF mode ftilde y) (paramG mode gtilde y t) = randVectorField D mode c wtilde ftilde
        gtilde t (u₀ t) ((jointParamEquiv mode mw mf mg mv).symm y) := fun t ↦ by
    rw [randVectorField_def, paramW_def, paramG_def, extractW_def, extractG_def]
    cases mode with
    | linear => rw [paramF_linear, eventFOrZero_linear]
    | nonlinear => rw [paramF_nonlinear, eventFOrZero_nonlinear, extractF_def]
  simp only [hv, hvf, projVectorField_def]

/-- `ρ`-almost sure uniqueness of solutions to `prob:FiniteDimNRNF_Pn`. -/
theorem eq_of_isFiniteDimNRNFProjSolution {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice) {mw mf mg mv : ℕ}
    {ρ : Measure (Fin (jointDim mode mw mf mg mv) → ℝ)}
    {P : PhaseSpace D c →L[ℝ] PhaseSpace D c} {wtilde : (Fin mw → ℝ) → KernelSpace D c}
    {ftilde : (Fin mf → ℝ) → BoundedContDiffOne}
    {gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {vtilde : (Fin mv → ℝ) → PhaseSpace D c}
    {u₁ u₂ : (Fin (jointDim mode mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu₁ : IsFiniteDimNRNFProjSolution hT mode c ρ P wtilde ftilde gtilde vtilde u₁)
    (hu₂ : IsFiniteDimNRNFProjSolution hT mode c ρ P wtilde ftilde gtilde vtilde u₂) :
    u₁ =ᵐ[ρ] u₂ := by
  filter_upwards [hu₁.2, hu₂.2] with y hy₁ hy₂
  rw [isFiniteDimNRNFProjSolution_pointwise_iff_isNRNFProjPathSolution] at hy₁ hy₂
  exact eq_of_isNRNFProjPathSolution hT mode c P wtilde ftilde gtilde vtilde hy₁ hy₂

theorem isNRNFProjSolution_congr_ae {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} {hT : 0 < T} {mode : ModelMode} {c : PhaseChoice} {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    {μw : Measure Ωw} {μf : Measure Ωf} {μg : Measure Ωg} {μv : Measure Ωv}
    {P : PhaseSpace D c →L[ℝ] PhaseSpace D c} {w : Ωw → KernelSpace D c}
    {f : Ωf → BoundedContDiffOne} {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {v : Ωv → PhaseSpace D c}
    {u u' : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFProjSolution hT mode c μw μf μg μv P w f g v u)
    (hae : u' =ᵐ[eventMeasure mode μw μf μg μv] u) :
    IsNRNFProjSolution hT mode c μw μf μg μv P w f g v u' := by
  rw [isNRNFProjSolution_iff] at hu ⊢
  refine ⟨hu.1.congr hae.symm, ?_⟩
  filter_upwards [hu.2, hae] with ω hω heq; rwa [heq]

private theorem aestronglyMeasurable_of_ae_separable_factor {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B : Type*} [TopologicalSpace B] [TopologicalSpace.PseudoMetrizableSpace B]
    [MeasurableSpace B] [BorelSpace B] {m : ℕ} {y : Fin m → Ω → ℝ} (hy : ∀ k, Measurable (y k))
    {f : Ω → B} {ftilde : (Fin m → ℝ) → B} (hf_strong : AEStronglyMeasurable f μ)
    (hftilde_meas : Measurable ftilde) (hf_eq : f = fun ω ↦ ftilde (fun k ↦ y k ω)) :
    AEStronglyMeasurable ftilde (μ.map (fun ω k ↦ y k ω)) := by
  obtain ⟨t, ht_sep, ht_ae⟩ := hf_strong.isSeparable_ae_range
  have hnull : (μ.map (fun ω k ↦ y k ω)) (ftilde ⁻¹' closure t)ᶜ = 0 := by
    rw [Measure.map_apply (measurable_pi_iff.mpr hy)
      (hftilde_meas isClosed_closure.measurableSet).compl]
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp ht_ae)
    change ftilde (fun k ↦ y k ω) ∉ closure t at hω
    rw [← congrFun hf_eq ω] at hω; exact fun ht ↦ hω (subset_closure ht)
  exact aestronglyMeasurable_iff_aemeasurable_separable.mpr
    ⟨hftilde_meas.aemeasurable, closure t, ht_sep.closure, ae_iff.mpr hnull⟩

/-- Transfer lemma: if `utilde` is strongly measurable and `utilde ∘ jointNoiseVec` solves
`eq:NRNFOp_Pn`, then `utilde` solves `prob:FiniteDimNRNF_Pn` with respect to `jointNoiseMeasure`. -/
theorem isFiniteDimNRNFProjSolution_of_isNRNFProjSolution_comp
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {T : ℝ} (hT : 0 < T)
    (mode : ModelMode) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) [IsProbabilityMeasure μw]
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c)
    {mw mf mg mv : ℕ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ} {yg : Fin mg → Ωg → ℝ}
    {yv : Fin mv → Ωv → ℝ} (hyw_meas : ∀ k, Measurable (yw k))
    (hyf_meas : mode = .nonlinear → ∀ k, Measurable (yf k)) (hyg_meas : ∀ k, Measurable (yg k))
    (hyv_meas : ∀ k, Measurable (yv k)) {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {wtilde : (Fin mw → ℝ) → KernelSpace D c} {ftilde : (Fin mf → ℝ) → BoundedContDiffOne}
    {gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {vtilde : (Fin mv → ℝ) → PhaseSpace D c} (hw_sm : StronglyMeasurable wtilde)
    (hw_eq : w = fun ω ↦ wtilde (fun k ↦ yw k ω))
    (hf_strong : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hftilde_meas : mode = .nonlinear → Measurable ftilde)
    (hf_eq : mode = .nonlinear → f = fun ω ↦ ftilde (fun k ↦ yf k ω))
    (hg_sm : StronglyMeasurable gtilde) (hg_eq : g = fun ω ↦ gtilde (fun k ↦ yg k ω))
    (hv_sm : StronglyMeasurable vtilde) (hv_eq : v = fun ω ↦ vtilde (fun k ↦ yv k ω))
    {utilde : (Fin (jointDim mode mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c)}
    (hutilde_sm : StronglyMeasurable utilde)
    (hsol : IsNRNFProjSolution hT mode c μw μf μg μv P w f g v
      (fun ω ↦ utilde (jointNoiseVec mode yw yf yg yv ω))) :
    IsFiniteDimNRNFProjSolution hT mode c
      (jointNoiseMeasure mode μw μf μg μv yw yf yg yv) P wtilde ftilde gtilde vtilde utilde := by
  let ρ := jointNoiseMeasure mode μw μf μg μv yw yf yg yv
  let Φ : (Fin (jointDim mode mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c) :=
    fun y ↦ projVolterraPhi hT mode c P wtilde ftilde gtilde vtilde (utilde y).toFun
      ((jointParamEquiv mode mw mf mg mv).symm y)
  have hmp_param := measurePreserving_jointParamEquiv mode μw μf μg μv
    hyw_meas hyf_meas hyg_meas hyv_meas
  have hΦ_meas : AEStronglyMeasurable Φ ρ := by
    have hcomp_meas := aestronglyMeasurable_projVolterraPhi_comp_contDiffOne hT mode c
      (μw.map fun ω k ↦ yw k ω) (μf.map fun ω k ↦ yf k ω)
      (μg.map fun ω k ↦ yg k ω) (μv.map fun ω k ↦ yv k ω) P hw_sm.aestronglyMeasurable
      (fun hm ↦ aestronglyMeasurable_of_ae_separable_factor (hyf_meas hm) (hf_strong hm)
        (hftilde_meas hm) (hf_eq hm)) hg_sm.aestronglyMeasurable hv_sm.aestronglyMeasurable
      (hutilde_sm.comp_measurable
        (measurable_jointParamEquiv mode mw mf mg mv)).aestronglyMeasurable
    rw [show Φ = (fun ξ ↦ projVolterraPhi hT mode c P wtilde ftilde gtilde vtilde
        (utilde (jointParamEquiv mode mw mf mg mv ξ)).toFun ξ) ∘
        (jointParamEquiv mode mw mf mg mv).symm from by
      ext y; simp only [Φ, Function.comp_apply, MeasurableEquiv.apply_symm_apply]]
    exact hcomp_meas.comp_quasiMeasurePreserving hmp_param.symm.quasiMeasurePreserving
  have hΦ_pullback : ∀ ω, Φ (jointNoiseVec mode yw yf yg yv ω) =
      projVolterraPhi hT mode c P w f g v (utilde (jointNoiseVec mode yw yf yg yv ω)).toFun ω :=
    fun ω ↦ by
      dsimp only [Φ]; ext t; rw [projVolterraPhi_apply, projVolterraPhi_apply]
      rw [show vtilde (eventV mode ((jointParamEquiv mode mw mf mg mv).symm
          (jointNoiseVec mode yw yf yg yv ω))) = v (eventV mode ω) from by
        rw [← extractV_def mode, extractV_jointNoiseVec, congrFun hv_eq _]]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [projVectorField_def, projVectorField_def, randVectorField_def, randVectorField_def]
      have hw_pt : wtilde (eventW mode ((jointParamEquiv mode mw mf mg mv).symm
          (jointNoiseVec mode yw yf yg yv ω))) = w (eventW mode ω) := by
        rw [← extractW_def mode, extractW_jointNoiseVec, congrFun hw_eq _]
      have hg_pt : gtilde (eventG mode ((jointParamEquiv mode mw mf mg mv).symm
          (jointNoiseVec mode yw yf yg yv ω))) = g (eventG mode ω) := by
        rw [← extractG_def mode, extractG_jointNoiseVec, congrFun hg_eq _]
      have hf_pt : eventFOrZero mode ftilde ((jointParamEquiv mode mw mf mg mv).symm
          (jointNoiseVec mode yw yf yg yv ω)) = eventFOrZero mode f ω := by
        cases mode with
        | linear => rfl
        | nonlinear =>
            rw [eventFOrZero_nonlinear, eventFOrZero_nonlinear, ← extractF_def,
              extractF_jointNoiseVec, congrFun (hf_eq rfl) (eventF ω)]
      rw [hw_pt, hg_pt, hf_pt]
  have hsol_vol := (isNRNFProjSolution_iff_ae_eq_projVolterraPhi hT mode c μw μf μg μv P
    w f g v _).mp hsol
  have hdiff_ae_zero :
      (fun ω ↦ (utilde - Φ) (jointNoiseVec mode yw yf yg yv ω)) =ᵐ[eventMeasure mode μw μf μg μv]
        0 := by
    filter_upwards [hsol_vol.2] with ω hω
    change utilde (jointNoiseVec mode yw yf yg yv ω) - Φ (jointNoiseVec mode yw yf yg yv ω) = 0
    rw [hΦ_pullback ω, ← hω, sub_self]
  have hnorm_zero : eLpNorm (utilde - Φ) 1 ρ = 0 := by
    dsimp only [ρ] at hΦ_meas ⊢
    rw [jointNoiseMeasure_def] at hΦ_meas ⊢
    rw [eLpNorm_map_measure (hutilde_sm.aestronglyMeasurable.sub hΦ_meas)
      (measurable_jointNoiseVec mode hyw_meas hyf_meas hyg_meas hyv_meas).aemeasurable]
    exact eLpNorm_eq_zero_of_ae_zero hdiff_ae_zero
  refine ⟨hutilde_sm.aestronglyMeasurable, ?_⟩
  filter_upwards [((eLpNorm_eq_zero_iff (μ := ρ) (f := utilde - Φ) one_ne_zero).mp hnorm_zero).mono
    fun _ hy ↦ sub_eq_zero.mp hy] with y hy
  rw [isFiniteDimNRNFProjSolution_pointwise_iff_isNRNFProjPathSolution]
  exact (isNRNFProjPathSolution_iff_eq_projVolterraPhi hT mode c P wtilde ftilde gtilde vtilde
    ((jointParamEquiv mode mw mf mg mv).symm y) (utilde y)).mpr hy

private theorem memLp_param_of_extract {mode : ModelMode} {Ωw Ωf Ωg Ωv Ωα : Type u}
    {B : Type*} [NormedAddCommGroup B] [MeasurableSpace Ωw] [MeasurableSpace Ωf]
    [MeasurableSpace Ωg] [MeasurableSpace Ωv] [MeasurableSpace Ωα]
    {μw : Measure Ωw} {μf : Measure Ωf} {μg : Measure Ωg} {μv : Measure Ωv} {μα : Measure Ωα}
    {mw mf mg mv mα : ℕ} {p : ℝ≥0∞} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ}
    {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ}
    (hy_aem : AEMeasurable (jointNoiseVec mode yw yf yg yv) (eventMeasure mode μw μf μg μv))
    {ev : EventOmega mode Ωw Ωf Ωg Ωv → Ωα}
    (hmp_ev : MeasurePreserving ev (eventMeasure mode μw μf μg μv) μα)
    {ex : (Fin (jointDim mode mw mf mg mv) → ℝ) → Fin mα → ℝ} (hex : Measurable ex)
    {φtil : (Fin mα → ℝ) → B} (hφtil_sm : StronglyMeasurable φtil) {g : Ωα → B}
    (hg_mem : MemLp g p μα) {yα : Fin mα → Ωα → ℝ}
    (hex_eq : ∀ ω, ex (jointNoiseVec mode yw yf yg yv ω) = fun k ↦ yα k (ev ω))
    (hg_eq : g = fun ω ↦ φtil (fun k ↦ yα k ω))
    {φ : (Fin (jointDim mode mw mf mg mv) → ℝ) → B} (hφ_eq : φ = φtil ∘ ex) :
    MemLp φ p (jointNoiseMeasure mode μw μf μg μv yw yf yg yv) := by
  rw [hφ_eq, jointNoiseMeasure_def, memLp_map_measure_iff
    (hφtil_sm.comp_measurable hex).aestronglyMeasurable hy_aem,
    show (φtil ∘ ex) ∘ jointNoiseVec mode yw yf yg yv = g ∘ ev from funext fun ω ↦ by
      simp only [Function.comp_apply, hex_eq, congrFun hg_eq (ev ω)]]
  exact hg_mem.comp_measurePreserving hmp_ev

/-- **`lem:finDimNoise_Pn` (part 1, linear case)**: under `hyp:finDimNoise` with `1 ≤ p < ∞` and
`L = 1`, there exists a `C¹([0, T], X_n)`-valued solution `u₀` of `eq:NRNFOp_Pn` factoring strongly
measurably through `Y = (Y_w, Y_g, Y_v)`, yielding `m`-dimensional `p`th-order noise in both
`C¹(J, X)` and `C¹(J, X_n)` that coincides `ℙ`-a.s. with `nrnfProjSol` and every solution. -/
theorem finDimNoise_proj_linear {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) [IsProbabilityMeasure μw]
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (Xn : Submodule ℝ (PhaseSpace D c)) {P : PhaseSpace D c →L[ℝ] PhaseSpace D c}
    (hP_mem : ∀ x, P x ∈ Xn) (hP_idem : P.comp P = P)
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {mw mf mg mv : ℕ} {Γw : Fin mw → Set ℝ} (Γf : Fin mf → Set ℝ)
    {Γg : Fin mg → Set ℝ} {Γv : Fin mv → Set ℝ} {yw : Fin mw → Ωw → ℝ} (yf : Fin mf → Ωf → ℝ)
    {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ} (hw : IsFinDimNoise μw ∞ mw Γw yw w)
    (hg : IsFinDimNoise μg p mg Γg yg g) (hv : IsFinDimNoise μv p mv Γv yv v) :
    ∃ (u₀ : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c))
      (utilde : (Fin (jointDim .linear mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c)),
      StronglyMeasurable utilde ∧
      (∀ y (t : Set.Icc (0 : ℝ) T), utilde y t ∈ Xn ∧ (utilde y).derivFun t ∈ Xn) ∧
      u₀ = (fun ω ↦ utilde (jointNoiseVec .linear yw yf yg yv ω)) ∧
      IsNRNFProjSolution hT .linear c μw μf μg μv P w f g v u₀ ∧
      IsFinDimNoise (eventMeasure .linear μw μf μg μv) p (jointDim .linear mw mf mg mv)
        (jointDomain .linear Γw Γf Γg Γv) (jointNoiseCoord .linear yw yf yg yv) u₀ ∧
      IsFinDimNoise (eventMeasure .linear μw μf μg μv) p (jointDim .linear mw mf mg mv)
        (jointDomain .linear Γw Γf Γg Γv) (jointNoiseCoord .linear yw yf yg yv)
        (fun ω ↦ projC1Sub hT Xn P hP_mem (u₀ ω)) ∧
      u₀ =ᵐ[eventMeasure .linear μw μf μg μv] nrnfProjSol hT .linear c P w f g v ∧
      ∀ u : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFProjSolution hT .linear c μw μf μg μv P w f g v u →
        u =ᵐ[eventMeasure .linear μw μf μg μv] u₀ := by
  obtain ⟨_, _, _, u₀_raw, hu₀_meas, _, _, hu₀_ae_raw, _⟩ := subSigma_proj_linear hT c
    (MeasurableSpace.comap (fun ω k ↦ yw k ω) inferInstance)
    (MeasurableSpace.comap (fun ω k ↦ yg k ω) inferInstance)
    (MeasurableSpace.comap (fun ω k ↦ yv k ω) inferInstance)
    μw μf μg μv hw.comap_le hg.comap_le hv.comap_le Xn hP_mem hP_idem f hp1 hptop hw.memLp
    hg.memLp hv.memLp hw.measurable_comap_borel hg.measurable_comap_borel hv.measurable_comap_borel
  have : Nonempty (ContDiffOneIcc T hT (PhaseSpace D c)) := ⟨0⟩
  obtain ⟨utilde_raw, hutilde_raw_sm, hu₀_raw_eq⟩ :=
    exists_stronglyMeasurable_comp_of_measurable_prodSubSigma_comap (yf := yf) hu₀_meas
  let utilde : (Fin (jointDim .linear mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c) :=
    fun y ↦ projC1 hT P (utilde_raw y)
  let u₀ : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c) :=
    fun ω ↦ utilde (jointNoiseVec .linear yw yf yg yv ω)
  have hutilde_sm : StronglyMeasurable utilde :=
    (projC1 hT P).continuous.comp_stronglyMeasurable hutilde_raw_sm
  have hu₀_ae : u₀ =ᵐ[eventMeasure .linear μw μf μg μv] nrnfProjSol hT .linear c P w f g v := by
    filter_upwards [hu₀_ae_raw] with ω hω
    change projC1 hT P (utilde_raw (jointNoiseVec .linear yw yf yg yv ω)) =
      nrnfProjSol hT .linear c P w f g v ω
    rw [← congrFun hu₀_raw_eq ω, hω, projC1_nrnfProjSol_eq_self hT .linear c hP_idem w f g v ω]
  have hmem_lp := (lpRegularity_proj_linear hT c μw μf μg μv Xn hP_mem hP_idem f hp1 hptop
    hw.memLp hg.memLp hv.memLp).1.ae_eq hu₀_ae.symm
  have hfin : IsFinDimNoise (eventMeasure .linear μw μf μg μv) p (jointDim .linear mw mf mg mv)
      (jointDomain .linear Γw Γf Γg Γv) (jointNoiseCoord .linear yw yf yg yv) u₀ :=
    (isFinDimNoise_iff _ _ _ _ _ _).mpr
      ⟨jointNoiseCoord_mem_jointDomain .linear hw.mem_domain (fun h ↦ by cases h)
        hg.mem_domain hv.mem_domain (Γf := Γf),
       iIndepFun_jointNoiseCoord .linear μw μf μg μv yw yf yg yv hw.iIndepFun
        (fun h ↦ by cases h) hg.iIndepFun hv.iIndepFun hw.measurable_coord (fun h ↦ by cases h)
        hg.measurable_coord hv.measurable_coord,
       measurable_jointNoiseCoord .linear hw.measurable_coord (fun h ↦ by cases h)
        hg.measurable_coord hv.measurable_coord,
       hmem_lp, utilde, hutilde_sm,
        funext fun ω ↦ by simp only [u₀, jointNoiseCoord_apply]⟩
  refine ⟨u₀, utilde, hutilde_sm, fun y t ↦ ?_, rfl, isNRNFProjSolution_congr_ae
    (isNRNFProjSolution_nrnfProjSol hT .linear c μw μf μg μv P hw.aestronglyMeasurable
      (fun h ↦ by cases h) hg.aestronglyMeasurable hv.aestronglyMeasurable) hu₀_ae,
    hfin, hfin.comp_continuousLinearMap (projC1Sub hT Xn P hP_mem), hu₀_ae, fun u hu ↦ ?_⟩
  · rw [show utilde y t = P (utilde_raw y t) from projC1_apply hT P (utilde_raw y) t,
      show (utilde y).derivFun t = P ((utilde_raw y).derivFun t) from
        DFunLike.congr_fun (derivFun_projC1 hT P (utilde_raw y)) t]
    exact ⟨hP_mem _, hP_mem _⟩
  · exact (nrnfProjSol_ae_unique hT .linear c μw μf μg μv P hu).trans hu₀_ae.symm

/-- **`lem:finDimNoise_Pn` (part 2, nonlinear case)**: under `hyp:finDimNoise` with `1 ≤ p < ∞`
and `L = 0`, there exists a `C¹([0, T], X_n)`-valued solution `u₀` of `eq:NRNFOp_Pn` factoring
strongly measurably through `Y = (Y_w, Y_f, Y_g, Y_v)`, yielding `m`-dimensional `p`th-order noise
in both `C¹(J, X)` and `C¹(J, X_n)` that coincides `ℙ`-a.s. with `nrnfProjSol` and every
solution. -/
theorem finDimNoise_proj_nonlinear {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) [IsProbabilityMeasure μw]
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (Xn : Submodule ℝ (PhaseSpace D c)) {P : PhaseSpace D c →L[ℝ] PhaseSpace D c}
    (hP_mem : ∀ x, P x ∈ Xn) (hP_idem : P.comp P = P)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {mw mf mg mv : ℕ} {Γw : Fin mw → Set ℝ} {Γf : Fin mf → Set ℝ}
    {Γg : Fin mg → Set ℝ} {Γv : Fin mv → Set ℝ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ}
    {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ} (hw : IsFinDimNoise μw p mw Γw yw w)
    (hf : IsFinDimNoiseF μf p mf Γf yf f) (hg : IsFinDimNoise μg p mg Γg yg g)
    (hv : IsFinDimNoise μv p mv Γv yv v) :
    ∃ (u₀ : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c))
      (utilde :
        (Fin (jointDim .nonlinear mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c)),
      StronglyMeasurable utilde ∧
      (∀ y (t : Set.Icc (0 : ℝ) T), utilde y t ∈ Xn ∧ (utilde y).derivFun t ∈ Xn) ∧
      u₀ = (fun ω ↦ utilde (jointNoiseVec .nonlinear yw yf yg yv ω)) ∧
      IsNRNFProjSolution hT .nonlinear c μw μf μg μv P w f g v u₀ ∧
      IsFinDimNoise (eventMeasure .nonlinear μw μf μg μv) p (jointDim .nonlinear mw mf mg mv)
        (jointDomain .nonlinear Γw Γf Γg Γv) (jointNoiseCoord .nonlinear yw yf yg yv) u₀ ∧
      IsFinDimNoise (eventMeasure .nonlinear μw μf μg μv) p (jointDim .nonlinear mw mf mg mv)
        (jointDomain .nonlinear Γw Γf Γg Γv) (jointNoiseCoord .nonlinear yw yf yg yv)
        (fun ω ↦ projC1Sub hT Xn P hP_mem (u₀ ω)) ∧
      u₀ =ᵐ[eventMeasure .nonlinear μw μf μg μv] nrnfProjSol hT .nonlinear c P w f g v ∧
      ∀ u : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFProjSolution hT .nonlinear c μw μf μg μv P w f g v u →
        u =ᵐ[eventMeasure .nonlinear μw μf μg μv] u₀ := by
  obtain ⟨_, _, _, u₀_raw, hu₀_meas, _, _, hu₀_ae_raw, _⟩ := subSigma_proj_nonlinear hT c
    (MeasurableSpace.comap (fun ω k ↦ yw k ω) inferInstance)
    (MeasurableSpace.comap (fun ω k ↦ yf k ω) inferInstance)
    (MeasurableSpace.comap (fun ω k ↦ yg k ω) inferInstance)
    (MeasurableSpace.comap (fun ω k ↦ yv k ω) inferInstance)
    μw μf μg μv hw.comap_le hf.comap_le hg.comap_le hv.comap_le Xn hP_mem hP_idem hp1 hptop
    hw.memLp hf.isStrongRandomVariable hf.memLp_toBCF hg.memLp hv.memLp
    hw.measurable_comap_borel hf.measurable_comap hg.measurable_comap_borel
    hv.measurable_comap_borel
  have : Nonempty (ContDiffOneIcc T hT (PhaseSpace D c)) := ⟨0⟩
  obtain ⟨utilde_raw, hutilde_raw_sm, hu₀_raw_eq⟩ :=
    exists_stronglyMeasurable_comp_of_measurable_prodSubSigma_comap hu₀_meas
  let utilde :
      (Fin (jointDim .nonlinear mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c) :=
    fun y ↦ projC1 hT P (utilde_raw y)
  let u₀ : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c) :=
    fun ω ↦ utilde (jointNoiseVec .nonlinear yw yf yg yv ω)
  have hutilde_sm : StronglyMeasurable utilde :=
    (projC1 hT P).continuous.comp_stronglyMeasurable hutilde_raw_sm
  have hu₀_ae :
      u₀ =ᵐ[eventMeasure .nonlinear μw μf μg μv] nrnfProjSol hT .nonlinear c P w f g v := by
    filter_upwards [hu₀_ae_raw] with ω hω
    change projC1 hT P (utilde_raw (jointNoiseVec .nonlinear yw yf yg yv ω)) =
      nrnfProjSol hT .nonlinear c P w f g v ω
    rw [← congrFun hu₀_raw_eq ω, hω, projC1_nrnfProjSol_eq_self hT .nonlinear c hP_idem w f g v ω]
  have hmem_lp := (lpRegularity_proj_nonlinear hT c μw μf μg μv Xn hP_mem hP_idem hp1 hptop
    hw.memLp hf.isStrongRandomVariable hf.memLp_toBCF hg.memLp hv.memLp).1.ae_eq hu₀_ae.symm
  have hfin : IsFinDimNoise (eventMeasure .nonlinear μw μf μg μv) p
      (jointDim .nonlinear mw mf mg mv) (jointDomain .nonlinear Γw Γf Γg Γv)
      (jointNoiseCoord .nonlinear yw yf yg yv) u₀ :=
    (isFinDimNoise_iff _ _ _ _ _ _).mpr
      ⟨jointNoiseCoord_mem_jointDomain .nonlinear hw.mem_domain (fun _ ↦ hf.mem_domain)
        hg.mem_domain hv.mem_domain,
       iIndepFun_jointNoiseCoord .nonlinear μw μf μg μv yw yf yg yv hw.iIndepFun
        (fun _ ↦ hf.iIndepFun) hg.iIndepFun hv.iIndepFun hw.measurable_coord
        (fun _ ↦ hf.measurable_coord) hg.measurable_coord hv.measurable_coord,
       measurable_jointNoiseCoord .nonlinear hw.measurable_coord (fun _ ↦ hf.measurable_coord)
        hg.measurable_coord hv.measurable_coord,
       hmem_lp, utilde, hutilde_sm,
        funext fun ω ↦ by simp only [u₀, jointNoiseCoord_apply]⟩
  refine ⟨u₀, utilde, hutilde_sm, fun y t ↦ ?_, rfl, isNRNFProjSolution_congr_ae
    (isNRNFProjSolution_nrnfProjSol hT .nonlinear c μw μf μg μv P hw.aestronglyMeasurable
      (fun _ ↦ hf.isStrongRandomVariable) hg.aestronglyMeasurable hv.aestronglyMeasurable) hu₀_ae,
    hfin, hfin.comp_continuousLinearMap (projC1Sub hT Xn P hP_mem), hu₀_ae, fun u hu ↦ ?_⟩
  · rw [show utilde y t = P (utilde_raw y t) from projC1_apply hT P (utilde_raw y) t,
      show (utilde y).derivFun t = P ((utilde_raw y).derivFun t) from
        DFunLike.congr_fun (derivFun_projC1 hT P (utilde_raw y)) t]
    exact ⟨hP_mem _, hP_mem _⟩
  · exact (nrnfProjSol_ae_unique hT .nonlinear c μw μf μg μv P hu).trans hu₀_ae.symm

/-- **`cor:uLRho_Pn` (part 1, linear case)**: under `hyp:finDimNoise` with `1 ≤ p < ∞` and `L = 1`,
`prob:FiniteDimNRNF_Pn` (`eq:unEquation`) admits a unique solution `u_tilde` taking values in
`C¹(J, X_n)` with `u_tilde ∈ L^p_ρ(Γ, C¹(J, X))`, `projC1Sub ∘ u_tilde ∈ L^p_ρ(Γ, C¹(J, X_n))`,
and corresponding `C⁰` `L^p_ρ`-regularity. -/
theorem cor_uLRho_proj_linear {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) [IsProbabilityMeasure μw]
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (Xn : Submodule ℝ (PhaseSpace D c)) {P : PhaseSpace D c →L[ℝ] PhaseSpace D c}
    (hP_mem : ∀ x, P x ∈ Xn) (hP_idem : P.comp P = P)
    {w : Ωw → KernelSpace D c} {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {mw mf mg mv : ℕ}
    {Γw : Fin mw → Set ℝ} {Γg : Fin mg → Set ℝ} {Γv : Fin mv → Set ℝ} {yw : Fin mw → Ωw → ℝ}
    (yf : Fin mf → Ωf → ℝ) {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ}
    {wtilde : (Fin mw → ℝ) → KernelSpace D c} (ftilde : (Fin mf → ℝ) → BoundedContDiffOne)
    {gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {vtilde : (Fin mv → ℝ) → PhaseSpace D c}
    (hw_dom : ∀ k ω, yw k ω ∈ Γw k) (hw_indep : ProbabilityTheory.iIndepFun yw μw)
    (hw_meas : ∀ k, Measurable (yw k)) (hw_mem : MemLp w ∞ μw) (hw_sm : StronglyMeasurable wtilde)
    (hw_eq : w = fun ω ↦ wtilde (fun k ↦ yw k ω))
    (hg_dom : ∀ k ω, yg k ω ∈ Γg k) (hg_indep : ProbabilityTheory.iIndepFun yg μg)
    (hg_meas : ∀ k, Measurable (yg k)) (hg_mem : MemLp g p μg) (hg_sm : StronglyMeasurable gtilde)
    (hg_eq : g = fun ω ↦ gtilde (fun k ↦ yg k ω))
    (hv_dom : ∀ k ω, yv k ω ∈ Γv k) (hv_indep : ProbabilityTheory.iIndepFun yv μv)
    (hv_meas : ∀ k, Measurable (yv k)) (hv_mem : MemLp v p μv) (hv_sm : StronglyMeasurable vtilde)
    (hv_eq : v = fun ω ↦ vtilde (fun k ↦ yv k ω)) :
    let ρ := jointNoiseMeasure .linear μw μf μg μv yw yf yg yv
    MemLp (paramW .linear wtilde) ∞ ρ ∧ MemLp (paramG .linear gtilde) p ρ ∧
    MemLp (paramV .linear vtilde) p ρ ∧
    ∃ utilde : (Fin (jointDim .linear mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c),
      IsFiniteDimNRNFProjSolution hT .linear c ρ P wtilde ftilde gtilde vtilde utilde ∧
      (∀ y (t : Set.Icc (0 : ℝ) T), utilde y t ∈ Xn ∧ (utilde y).derivFun t ∈ Xn) ∧
      MemLp utilde p ρ ∧ MemLp (fun y ↦ (utilde y).toFun) p ρ ∧
      MemLp (fun y ↦ projC1Sub hT Xn P hP_mem (utilde y)) p ρ ∧
      MemLp (fun y ↦ (projC1Sub hT Xn P hP_mem (utilde y)).toFun) p ρ ∧
      ∀ uhat : (Fin (jointDim .linear mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c),
        IsFiniteDimNRNFProjSolution hT .linear c ρ P wtilde ftilde gtilde vtilde uhat →
        uhat =ᵐ[ρ] utilde := by
  let ρ := jointNoiseMeasure .linear μw μf μg μv yw yf yg yv
  have hjoint_aem : AEMeasurable (jointNoiseVec .linear yw yf yg yv)
      (eventMeasure .linear μw μf μg μv) :=
    (measurable_jointNoiseVec .linear hw_meas (fun h ↦ by cases h) hg_meas hv_meas).aemeasurable
  obtain ⟨u₀, utilde, hutilde_sm, hutilde_mem_Xn, hu₀_eq, hu₀_sol, hu₀_fin, _, _, _⟩ :=
    finDimNoise_proj_linear hT c μw μf μg μv Xn hP_mem hP_idem (fun _ ↦ 0) hp1 hptop
      (fun _ ↦ Set.univ) yf
      ((isFinDimNoise_iff _ _ _ _ _ _).mpr
        ⟨hw_dom, hw_indep, hw_meas, hw_mem, wtilde, hw_sm, hw_eq⟩)
      ((isFinDimNoise_iff _ _ _ _ _ _).mpr
        ⟨hg_dom, hg_indep, hg_meas, hg_mem, gtilde, hg_sm, hg_eq⟩)
      ((isFinDimNoise_iff _ _ _ _ _ _).mpr
        ⟨hv_dom, hv_indep, hv_meas, hv_mem, vtilde, hv_sm, hv_eq⟩)
  rw [hu₀_eq] at hu₀_sol
  have hfd_sol := isFiniteDimNRNFProjSolution_of_isNRNFProjSolution_comp (ftilde := ftilde) hT
    .linear c μw μf μg μv P hw_meas (fun h ↦ by cases h) hg_meas hv_meas hw_sm hw_eq
    (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
    hg_sm hg_eq hv_sm hv_eq hutilde_sm hu₀_sol
  have hutilde_mem : MemLp utilde p ρ := by
    dsimp only [ρ]
    rw [jointNoiseMeasure_def, memLp_map_measure_iff hutilde_sm.aestronglyMeasurable hjoint_aem]
    simpa only [Function.comp_def, ← hu₀_eq] using hu₀_fin.memLp
  have hutilde_sub_mem : MemLp (fun y ↦ projC1Sub hT Xn P hP_mem (utilde y)) p ρ :=
    (projC1Sub hT Xn P hP_mem).comp_memLp' hutilde_mem
  exact ⟨memLp_param_of_extract hjoint_aem (measurePreserving_eventW .linear μw μf μg μv)
      (measurable_extractW .linear mw mf mg mv) hw_sm hw_mem
      (extractW_jointNoiseVec .linear yw yf yg yv) hw_eq
      (funext fun y ↦ paramW_def .linear wtilde y),
    memLp_param_of_extract hjoint_aem (measurePreserving_eventG .linear μw μf μg μv)
      (measurable_extractG .linear mw mf mg mv) hg_sm hg_mem
      (extractG_jointNoiseVec .linear yw yf yg yv) hg_eq
      (funext fun y ↦ paramG_def .linear gtilde y),
    memLp_param_of_extract hjoint_aem (measurePreserving_eventV .linear μw μf μg μv)
      (measurable_extractV .linear mw mf mg mv) hv_sm hv_mem
      (extractV_jointNoiseVec .linear yw yf yg yv) hv_eq
      (funext fun y ↦ paramV_def .linear vtilde y),
    utilde, hfd_sol, hutilde_mem_Xn, hutilde_mem,
    (ContDiffOneIcc.toC0CLM (T := T) (hT := hT) (Y := PhaseSpace D c)).comp_memLp' hutilde_mem,
    hutilde_sub_mem,
    (ContDiffOneIcc.toC0CLM (T := T) (hT := hT) (Y := Xn)).comp_memLp' hutilde_sub_mem,
    fun _ huhat ↦ eq_of_isFiniteDimNRNFProjSolution hT .linear c huhat hfd_sol⟩

/-- **`cor:uLRho_Pn` (part 2, nonlinear case)**: under `hyp:finDimNoise` with `1 ≤ p < ∞` and
`L = 0`, `prob:FiniteDimNRNF_Pn` (`eq:unEquation`) admits a unique solution `u_tilde` taking values
in `C¹(J, X_n)` with `u_tilde ∈ L^p_ρ(Γ, C¹(J, X))`, `projC1Sub ∘ u_tilde ∈ L^p_ρ(Γ, C¹(J, X_n))`,
and corresponding `C⁰` `L^p_ρ`-regularity. -/
theorem cor_uLRho_proj_nonlinear {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) [IsProbabilityMeasure μw]
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (Xn : Submodule ℝ (PhaseSpace D c)) {P : PhaseSpace D c →L[ℝ] PhaseSpace D c}
    (hP_mem : ∀ x, P x ∈ Xn) (hP_idem : P.comp P = P)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {mw mf mg mv : ℕ} {Γw : Fin mw → Set ℝ} {Γf : Fin mf → Set ℝ}
    {Γg : Fin mg → Set ℝ} {Γv : Fin mv → Set ℝ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ}
    {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ} {wtilde : (Fin mw → ℝ) → KernelSpace D c}
    {ftilde : (Fin mf → ℝ) → BoundedContDiffOne}
    {gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {vtilde : (Fin mv → ℝ) → PhaseSpace D c}
    (hw_dom : ∀ k ω, yw k ω ∈ Γw k) (hw_indep : ProbabilityTheory.iIndepFun yw μw)
    (hw_meas : ∀ k, Measurable (yw k)) (hw_mem : MemLp w p μw) (hw_sm : StronglyMeasurable wtilde)
    (hw_eq : w = fun ω ↦ wtilde (fun k ↦ yw k ω))
    (hf_dom : ∀ k ω, yf k ω ∈ Γf k) (hf_indep : ProbabilityTheory.iIndepFun yf μf)
    (hf_meas : ∀ k, Measurable (yf k)) (hf_strong : IsStrongRandomVariable μf f)
    (hf_bcf : MemLp (fun ω ↦ (f ω).toBCF) p μf) (hftilde_meas : Measurable ftilde)
    (hf_eq : f = fun ω ↦ ftilde (fun k ↦ yf k ω))
    (hg_dom : ∀ k ω, yg k ω ∈ Γg k) (hg_indep : ProbabilityTheory.iIndepFun yg μg)
    (hg_meas : ∀ k, Measurable (yg k)) (hg_mem : MemLp g p μg) (hg_sm : StronglyMeasurable gtilde)
    (hg_eq : g = fun ω ↦ gtilde (fun k ↦ yg k ω))
    (hv_dom : ∀ k ω, yv k ω ∈ Γv k) (hv_indep : ProbabilityTheory.iIndepFun yv μv)
    (hv_meas : ∀ k, Measurable (yv k)) (hv_mem : MemLp v p μv) (hv_sm : StronglyMeasurable vtilde)
    (hv_eq : v = fun ω ↦ vtilde (fun k ↦ yv k ω)) :
    let ρ := jointNoiseMeasure .nonlinear μw μf μg μv yw yf yg yv
    MemLp (paramW .nonlinear wtilde) p ρ ∧
    MemLp (fun y ↦ (paramF .nonlinear ftilde y).toBCF) p ρ ∧
    MemLp (paramG .nonlinear gtilde) p ρ ∧ MemLp (paramV .nonlinear vtilde) p ρ ∧
    ∃ utilde :
        (Fin (jointDim .nonlinear mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c),
      IsFiniteDimNRNFProjSolution hT .nonlinear c ρ P wtilde ftilde gtilde vtilde utilde ∧
      (∀ y (t : Set.Icc (0 : ℝ) T), utilde y t ∈ Xn ∧ (utilde y).derivFun t ∈ Xn) ∧
      MemLp utilde p ρ ∧ MemLp (fun y ↦ (utilde y).toFun) p ρ ∧
      MemLp (fun y ↦ projC1Sub hT Xn P hP_mem (utilde y)) p ρ ∧
      MemLp (fun y ↦ (projC1Sub hT Xn P hP_mem (utilde y)).toFun) p ρ ∧
      ∀ uhat : (Fin (jointDim .nonlinear mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c),
        IsFiniteDimNRNFProjSolution hT .nonlinear c ρ P wtilde ftilde gtilde vtilde uhat →
        uhat =ᵐ[ρ] utilde := by
  let ρ := jointNoiseMeasure .nonlinear μw μf μg μv yw yf yg yv
  have hjoint_aem : AEMeasurable (jointNoiseVec .nonlinear yw yf yg yv)
      (eventMeasure .nonlinear μw μf μg μv) :=
    (measurable_jointNoiseVec .nonlinear hw_meas (fun _ ↦ hf_meas) hg_meas hv_meas).aemeasurable
  have hf_param : MemLp (fun y ↦ (paramF .nonlinear ftilde y).toBCF) p ρ := by
    have hftilde_sm := aestronglyMeasurable_of_ae_separable_factor hf_meas hf_strong
      hftilde_meas hf_eq
    have hmp_f := measurePreserving_extractF μw μf μg μv hw_meas hf_meas hg_meas hv_meas
    have hsub : AEStronglyMeasurable (ftilde ∘ extractF)
        (jointNoiseMeasure .nonlinear μw μf μg μv yw yf yg yv) :=
      hftilde_sm.comp_quasiMeasurePreserving hmp_f.quasiMeasurePreserving
    have hsm : AEStronglyMeasurable (fun y ↦ (paramF .nonlinear ftilde y).toBCF) ρ := by
      refine (BoundedContDiffOne.toBCFCLM.continuous.comp_aestronglyMeasurable hsub).congr
        (.of_forall fun y ↦ ?_)
      simp only [Function.comp_apply, BoundedContDiffOne.toBCFCLM_apply, paramF_nonlinear]
    dsimp only [ρ] at hsm ⊢
    rw [jointNoiseMeasure_def] at hsm ⊢
    rw [memLp_map_measure_iff hsm hjoint_aem]
    have hcomp : (fun y ↦ (paramF .nonlinear ftilde y).toBCF) ∘
        jointNoiseVec .nonlinear yw yf yg yv = (fun ω ↦ (f ω).toBCF) ∘ eventF :=
      funext fun ω ↦ by
        simp only [Function.comp_apply, paramF_jointNoiseVec_nonlinear, congrFun hf_eq (eventF ω)]
    rw [hcomp]; exact hf_bcf.comp_measurePreserving (measurePreserving_eventF μw μf μg μv)
  obtain ⟨u₀, utilde, hutilde_sm, hutilde_mem_Xn, hu₀_eq, hu₀_sol, hu₀_fin, _, _, _⟩ :=
    finDimNoise_proj_nonlinear hT c μw μf μg μv Xn hP_mem hP_idem hp1 hptop
      ((isFinDimNoise_iff _ _ _ _ _ _).mpr
        ⟨hw_dom, hw_indep, hw_meas, hw_mem, wtilde, hw_sm, hw_eq⟩)
      ((isFinDimNoiseF_iff _ _ _ _ _ _).mpr
        ⟨hf_dom, hf_indep, hf_meas, hf_strong, hf_bcf, ftilde, hftilde_meas, hf_eq⟩)
      ((isFinDimNoise_iff _ _ _ _ _ _).mpr
        ⟨hg_dom, hg_indep, hg_meas, hg_mem, gtilde, hg_sm, hg_eq⟩)
      ((isFinDimNoise_iff _ _ _ _ _ _).mpr
        ⟨hv_dom, hv_indep, hv_meas, hv_mem, vtilde, hv_sm, hv_eq⟩)
  rw [hu₀_eq] at hu₀_sol
  have hfd_sol := isFiniteDimNRNFProjSolution_of_isNRNFProjSolution_comp hT .nonlinear c
    μw μf μg μv P hw_meas (fun _ ↦ hf_meas) hg_meas hv_meas hw_sm hw_eq (fun _ ↦ hf_strong)
    (fun _ ↦ hftilde_meas) (fun _ ↦ hf_eq) hg_sm hg_eq hv_sm hv_eq hutilde_sm hu₀_sol
  have hutilde_mem : MemLp utilde p ρ := by
    dsimp only [ρ]
    rw [jointNoiseMeasure_def, memLp_map_measure_iff hutilde_sm.aestronglyMeasurable hjoint_aem]
    simpa only [Function.comp_def, ← hu₀_eq] using hu₀_fin.memLp
  have hutilde_sub_mem : MemLp (fun y ↦ projC1Sub hT Xn P hP_mem (utilde y)) p ρ :=
    (projC1Sub hT Xn P hP_mem).comp_memLp' hutilde_mem
  exact ⟨memLp_param_of_extract hjoint_aem (measurePreserving_eventW .nonlinear μw μf μg μv)
      (measurable_extractW .nonlinear mw mf mg mv) hw_sm hw_mem
      (extractW_jointNoiseVec .nonlinear yw yf yg yv) hw_eq
      (funext fun y ↦ paramW_def .nonlinear wtilde y),
    hf_param,
    memLp_param_of_extract hjoint_aem (measurePreserving_eventG .nonlinear μw μf μg μv)
      (measurable_extractG .nonlinear mw mf mg mv) hg_sm hg_mem
      (extractG_jointNoiseVec .nonlinear yw yf yg yv) hg_eq
      (funext fun y ↦ paramG_def .nonlinear gtilde y),
    memLp_param_of_extract hjoint_aem (measurePreserving_eventV .nonlinear μw μf μg μv)
      (measurable_extractV .nonlinear mw mf mg mv) hv_sm hv_mem
      (extractV_jointNoiseVec .nonlinear yw yf yg yv) hv_eq
      (funext fun y ↦ paramV_def .nonlinear vtilde y),
    utilde, hfd_sol, hutilde_mem_Xn, hutilde_mem,
    (ContDiffOneIcc.toC0CLM (T := T) (hT := hT) (Y := PhaseSpace D c)).comp_memLp' hutilde_mem,
    hutilde_sub_mem,
    (ContDiffOneIcc.toC0CLM (T := T) (hT := hT) (Y := Xn)).comp_memLp' hutilde_sub_mem,
    fun _ huhat ↦ eq_of_isFiniteDimNRNFProjSolution hT .nonlinear c huhat hfd_sol⟩

end ProjectedFinDimNoise

end Papers.arxiv_2505_16343
