module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Davoud Ataee Tarzanagh, Ankit
   Singh Rawat, Maryam Fazel, Samet Oymak, "Gating is Weighting: Understanding Gated Linear
   Attention through In-context Learning", arXiv:2504.04308 (v1),
   https://arxiv.org/abs/2504.04308. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04308.WpgdLandscape

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.Matrix.PosDef

/-!
# Counterexample to the Printed Preconditioner Formula in `arXiv:2504.04308v1`

This module constructs a genuine non-isotropic `IsMultitaskLaw` probability space (`ceCovXSpace`
with `d = 2`, `n = 1`, `covX = diag(1, 2)`, `noiseStd = 0`, and `taskCorrVec = ![1]`) satisfying
all hypotheses of `thm:station:wpgd` and `thm:unique:wpgd` in `arXiv:2504.04308v1`, and proves that
the printed preconditioner expression `Σ^{-1/2} ((γ* / M) Σ + I)⁻¹ Σ^{-1/2}` in
`eqn:pstar_and_wstar` is neither stationary under any nonzero rescaling `(α, β)` nor a global
minimizer under any rescaling `(α, β)`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_04308.ceCovX`, `Papers.arxiv_2504_04308.ceCovXSpace`,
  `Papers.arxiv_2504_04308.ceCovXSpace_isMultitaskLaw`,
  `Papers.arxiv_2504_04308.ceCovXSpace_specGap`: concrete non-isotropic `IsMultitaskLaw` witness.
* `Papers.arxiv_2504_04308.thm_station_wpgd_paper_formula_false`: refutation of the printed
  `eqn:pstar_and_wstar` preconditioner formula on `ceCovXSpace`.

## Source correspondence

* Section `Optimization landscape of WPGD` (`sec/wpgd.tex`): `eqn:pstar_and_wstar` in
  `thm:station:wpgd` and `thm:unique:wpgd`.
* Appendix `Optimization landscape of WPGD` (`supp/supp_wpgd_unique.tex`): `eqn:p:opt1` and
  inversion from `P̃ = Σ^{1/2} P Σ^{1/2}` to `P`.

## Formalization Notes

* In `sec/wpgd.tex` (`eqn:pstar_and_wstar`) and `supp/supp_wpgd_unique.tex`, inverting
  `P̃ = ((γ* / M) I + Σ⁻¹)⁻¹` via `P = Σ^{-1/2} P̃ Σ^{-1/2}` was written as
  `Σ^{-1/2} ((γ* / M) Σ + I)⁻¹ Σ^{-1/2}` instead of `((γ* / M) Σ + I)⁻¹`, introducing an extra
  factor of `Σ⁻¹`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal MatrixOrder

namespace Papers.arxiv_2504_04308

/-! ## Counterexample for the Printed `P*` Formula (`eqn:pstar_and_wstar`) -/

section Counterexample

/-- Diagonal covariance matrix `diag(1, 2)` in dimension `2`. -/
def ceCovX : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]

/-- Explicit `n = 1, d = 2` multitask space with `covX = diag(1, 2)`, `noiseStd = 0`, and
identical standard Gaussian tasks `θ_0 = θ_1` (so `taskCorrFull = 1_{2×2}` and
`taskCorrVec = ![1]`). -/
def ceCovXSpace :
    MultitaskSpace 1 2 (EuclideanSpace ℝ (Fin 2) × (Fin 2 → EuclideanSpace ℝ (Fin 2))) where
  μ := (stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
    (Measure.pi fun _ : Fin 2 ↦ multivariateGaussian 0 ceCovX)
  θ := fun _ z ↦ z.1.ofLp
  x := fun i z ↦ (z.2 i).ofLp
  ξ := 0
  covX := ceCovX
  noiseStd := 0
  taskCorrFull := Matrix.of fun _ _ ↦ 1

/-- `ceCovXSpace` has correlation vector `![1]`. -/
theorem ceCovXSpace_taskCorrVec : ceCovXSpace.taskCorrVec = ![1] := by
  ext i; fin_cases i; simp [MultitaskSpace.taskCorrVec_apply, ceCovXSpace]

/-- `ceCovXSpace` satisfies `IsMultitaskLaw`. -/
theorem ceCovXSpace_isMultitaskLaw : IsMultitaskLaw ceCovXSpace := by
  have hceCovX : ceCovX.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have : IsProbabilityMeasure (stdGaussian (EuclideanSpace ℝ (Fin 2))) := inferInstance
  have : ∀ _ : Fin 2, IsProbabilityMeasure (multivariateGaussian 0 ceCovX) := fun _ ↦ inferInstance
  have : IsProbabilityMeasure ceCovXSpace.μ := by dsimp only [ceCovXSpace]; infer_instance
  have hθ_std : ∀ i : Fin 2, HasLaw (fun z ↦ WithLp.toLp 2 (ceCovXSpace.θ i z))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) ceCovXSpace.μ := fun _ ↦
    MeasureTheory.measurePreserving_fst.hasLaw
  have hθ_joint : HasGaussianLaw
      (fun z ↦ WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦ ceCovXSpace.θ p.1 z p.2))
      ceCovXSpace.μ := by
    have hfst : HasGaussianLaw (Prod.fst : EuclideanSpace ℝ (Fin 2) ×
        (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)) ceCovXSpace.μ :=
      (hθ_std 0).hasGaussianLaw
    let X : EuclideanSpace ℝ (Fin 2) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) →
        WithLp 2 (Fin 2 × Fin 2 → ℝ) :=
      fun z ↦ WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦ ceCovXSpace.θ p.1 z p.2)
    have hX_meas : Measurable X :=
      (WithLp.measurable_toLp 2 (Fin 2 × Fin 2 → ℝ)).comp
        (measurable_pi_iff.mpr fun p ↦ (continuous_apply p.2).measurable.comp
          ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp measurable_fst))
    refine ⟨hX_meas.aemeasurable, ⟨fun L ↦ ?_⟩⟩
    let L' : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      { toFun := fun v ↦ L (WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦ v.ofLp p.2))
        map_add' := fun u v ↦ by
          rw [show WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦ (u + v).ofLp p.2) =
            WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦ u.ofLp p.2) +
            WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦ v.ofLp p.2) from rfl, L.map_add]
        map_smul' := fun c u ↦ by
          rw [show WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦ (c • u).ofLp p.2) =
            c • WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦ u.ofLp p.2) from rfl, L.map_smul]
          rfl
        cont := L.continuous.comp ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun p ↦ (continuous_apply p.2).comp (PiLp.continuous_ofLp 2 _))) }
    have hgauss_L' := (hfst.map L').isGaussian_map
    have hL_meas : Measurable (L : WithLp 2 (Fin 2 × Fin 2 → ℝ) → ℝ) := L.continuous.measurable
    have hL'_meas : Measurable (L' : EuclideanSpace ℝ (Fin 2) → ℝ) := L'.continuous.measurable
    have hid := hgauss_L'.map_eq_gaussianReal (ContinuousLinearMap.id ℝ ℝ)
    have hmap1 : Measure.map (⇑L) (Measure.map X ceCovXSpace.μ) =
        Measure.map (⇑(ContinuousLinearMap.id ℝ ℝ))
          (Measure.map (⇑L' ∘ Prod.fst) ceCovXSpace.μ) := by
      rw [Measure.map_map hL_meas hX_meas, ContinuousLinearMap.coe_id', Measure.map_id]; rfl
    have hint_eq : ∫ x, L x ∂Measure.map X ceCovXSpace.μ =
        ∫ x, (ContinuousLinearMap.id ℝ ℝ) x ∂Measure.map (⇑L' ∘ Prod.fst) ceCovXSpace.μ := by
      rw [integral_map hX_meas.aemeasurable hL_meas.aestronglyMeasurable,
        integral_map (hL'_meas.comp measurable_fst).aemeasurable
          (ContinuousLinearMap.id ℝ ℝ).continuous.aestronglyMeasurable]
      rfl
    have hvar_eq : Var[⇑L; Measure.map X ceCovXSpace.μ] =
        Var[⇑(ContinuousLinearMap.id ℝ ℝ); Measure.map (⇑L' ∘ Prod.fst) ceCovXSpace.μ] := by
      rw [variance_map hL_meas.aemeasurable hX_meas.aemeasurable,
        variance_map (ContinuousLinearMap.id ℝ ℝ).continuous.measurable.aemeasurable
          (hL'_meas.comp measurable_fst).aemeasurable]
      rfl
    rw [hmap1, hint_eq, hvar_eq]
    exact hid
  have hcorr_eq : ∀ i j : Fin 2, ceCovXSpace.taskCorrFull i j =
      (∫ z, ceCovXSpace.θ i z ⬝ᵥ ceCovXSpace.θ j z ∂ceCovXSpace.μ) / (2 : ℕ) := fun i j ↦ by
    have hmem : ∀ a : Fin 2, Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp a * v.ofLp a)
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) := fun a ↦
      (IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace.proj a) 2 (by simp)).integrable_mul
        (IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin 2)))
          (EuclideanSpace.proj a) 2 (by simp))
    have hmap : ∫ z, ceCovXSpace.θ i z ⬝ᵥ ceCovXSpace.θ j z ∂ceCovXSpace.μ =
        ∫ v : EuclideanSpace ℝ (Fin 2), v.ofLp ⬝ᵥ v.ofLp
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
      have hcomp := (hθ_std 0).integral_comp
        (f := fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp ⬝ᵥ v.ofLp) (by fun_prop)
      simpa [ceCovXSpace] using hcomp
    have hcov_ab : ∀ a : Fin 2, ∫ v : EuclideanSpace ℝ (Fin 2), v.ofLp a * v.ofLp a
        ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) = 1 := fun a ↦ by
      have hstd := multivariateGaussian_zero_one (ι := Fin 2)
      have hlaw : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by rw [hstd]; exact HasLaw.id
      have hce := hlaw.covariance_fun_comp (f := fun v : EuclideanSpace ℝ (Fin 2) ↦ v a)
        (g := fun v : EuclideanSpace ℝ (Fin 2) ↦ v a) (by fun_prop) (by fun_prop)
      have hmean : ∫ v : EuclideanSpace ℝ (Fin 2) , v.ofLp a
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) = 0 := by
        simpa using integral_strongDual_stdGaussian (EuclideanSpace.proj a)
      have hmem_a : MemLp (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp a) 2
          (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
        IsGaussian.memLp_dual _ (EuclideanSpace.proj a) 2 (by simp)
      have hvar : cov[fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp a,
          fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp a;
          stdGaussian (EuclideanSpace ℝ (Fin 2))] =
          ∫ v : EuclideanSpace ℝ (Fin 2), v.ofLp a * v.ofLp a
            ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
        rw [covariance_eq_sub hmem_a hmem_a, Pi.mul_def]
        simp [hmean]
      rw [← hvar, show (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp a) =
          fun ω ↦ (id ω).ofLp a from rfl, hce,
        covariance_eval_multivariateGaussian PosSemidef.one a a]
      simp
    rw [hmap]
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue]
    rw [integral_add (hmem 0) (hmem 1), hcov_ab 0, hcov_ab 1]
    simp [ceCovXSpace]
  have hres : ∀ i j : Fin 2, IndepFun (fun z ↦ ceCovXSpace.θ i z -
      ceCovXSpace.taskCorrFull i j • ceCovXSpace.θ j z) (ceCovXSpace.θ j) ceCovXSpace.μ :=
    fun i j ↦ by
      rw [show (fun z ↦ ceCovXSpace.θ i z - ceCovXSpace.taskCorrFull i j • ceCovXSpace.θ j z) =
        fun _ ↦ (0 : Fin 2 → ℝ) from by ext z a; simp [ceCovXSpace]]
      exact indepFun_const_left _ _
  have hx_law : ∀ i : Fin 2, HasLaw (fun z ↦ WithLp.toLp 2 (ceCovXSpace.x i z))
      (multivariateGaussian 0 ceCovX) ceCovXSpace.μ := fun i ↦
    (MeasureTheory.measurePreserving_eval
      (fun _ : Fin 2 ↦ multivariateGaussian 0 ceCovX) i).hasLaw.comp
      (MeasureTheory.measurePreserving_snd.hasLaw)
  have hx_indep : iIndepFun (fun i z ↦ WithLp.toLp 2 (ceCovXSpace.x i z)) ceCovXSpace.μ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hx_law i).aemeasurable)]
    have hright : ∀ i : Fin 2, ceCovXSpace.μ.map (fun z ↦ WithLp.toLp 2 (ceCovXSpace.x i z)) =
        multivariateGaussian 0 ceCovX := fun i ↦ (hx_law i).map_eq
    simp_rw [hright]
    simp [ceCovXSpace, WithLp.toLp_ofLp]
  have hξ_law : ∀ i : Fin 2, HasLaw (ceCovXSpace.ξ i)
      (gaussianReal 0 ⟨ceCovXSpace.noiseStd ^ 2, sq_nonneg _⟩) ceCovXSpace.μ := fun i ↦ by
    have hv0 : (⟨ceCovXSpace.noiseStd ^ 2, sq_nonneg _⟩ : ℝ≥0) = (0 : ℝ≥0) := by
      ext; simp [ceCovXSpace]
    rw [hv0, gaussianReal_zero_var]
    refine ⟨aemeasurable_const, ?_⟩
    change Measure.map (fun _ ↦ (0 : ℝ)) ceCovXSpace.μ = Measure.dirac 0
    rw [Measure.map_const, measure_univ, one_smul]
  have hξ_indep : iIndepFun ceCovXSpace.ξ ceCovXSpace.μ := by
    classical
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S s _
    have hpre : ∀ i : Fin 2, (ceCovXSpace.ξ i ⁻¹' s i) = if 0 ∈ s i then Set.univ else ∅ :=
      fun i ↦ by ext z; simp [ceCovXSpace]
    by_cases hmem : ∀ i ∈ S, 0 ∈ s i
    · have hinter : (⋂ i ∈ S, ceCovXSpace.ξ i ⁻¹' s i) = Set.univ := by
        ext z; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
        intro i hi; simpa [ceCovXSpace] using hmem i hi
      have hprod : ∏ i ∈ S, ceCovXSpace.μ (ceCovXSpace.ξ i ⁻¹' s i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [hpre i, hmem i hi]
      rw [hinter, hprod, measure_univ]
    · push Not at hmem
      obtain ⟨i₀, hi₀, hi₀_nmem⟩ := hmem
      have hinter : (⋂ i ∈ S, ceCovXSpace.ξ i ⁻¹' s i) = ∅ := by
        ext z; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_forall]
        exact ⟨i₀, hi₀, by simpa [ceCovXSpace] using hi₀_nmem⟩
      have hprod : ∏ i ∈ S, ceCovXSpace.μ (ceCovXSpace.ξ i ⁻¹' s i) = 0 :=
        Finset.prod_eq_zero hi₀ (by simp [hpre i₀, hi₀_nmem])
      rw [hinter, hprod, measure_empty]
  have hθx : IndepFun (fun z i ↦ WithLp.toLp 2 (ceCovXSpace.θ i z))
      (fun z i ↦ WithLp.toLp 2 (ceCovXSpace.x i z)) ceCovXSpace.μ :=
    (indepFun_prod₀ (μ := stdGaussian (EuclideanSpace ℝ (Fin 2)))
      (ν := Measure.pi fun _ : Fin 2 ↦ multivariateGaussian 0 ceCovX)
      aemeasurable_id aemeasurable_id).comp
      (by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 2) ↦ fun _ : Fin 2 ↦ v)
      (measurable_id)
  have hθx_ξ : IndepFun (fun z ↦ (fun i ↦ WithLp.toLp 2 (ceCovXSpace.θ i z),
      fun i ↦ WithLp.toLp 2 (ceCovXSpace.x i z))) (fun z i ↦ ceCovXSpace.ξ i z) ceCovXSpace.μ := by
    rw [show (fun z i ↦ ceCovXSpace.ξ i z) = fun _ _ ↦ (0 : ℝ) from by ext z i; simp [ceCovXSpace]]
    exact indepFun_const_right _ _
  exact ⟨⟨by norm_num, inferInstance, hθ_joint, hθ_std, hcorr_eq, hres⟩,
    by norm_num, hceCovX, le_rfl, hx_indep, hx_law, hξ_indep, hξ_law, hθx, hθx_ξ⟩

/-- Spectral gaps of `ceCovXSpace` satisfy `Δ_Σ * Δ_R = 1 * 0 = 0 < 3 + 1`. -/
theorem ceCovXSpace_specGap :
    specGap ceCovXSpace_isMultitaskLaw.covX_posDef.isHermitian.eigenvalues = 1 ∧
    nzSpecGap
      ceCovXSpace_isMultitaskLaw.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues =
      0 := by
  have hdiagX : ceCovXSpace.covX = 1 * Matrix.diagonal ![1, 2] * 1ᵀ := by
    simp [ceCovXSpace, ceCovX]
  have hdiagR : ceCovXSpace.taskCorrMat = 1 * Matrix.diagonal ![1] * 1ᵀ := by
    ext i j; fin_cases i; fin_cases j; simp [ceCovXSpace]
  constructor
  · rw [specGap_eq_of_orth_diag ceCovXSpace_isMultitaskLaw.covX_posDef.isHermitian (by simp) hdiagX]
    have hmax : specMax (![(1 : ℝ), 2]) = 2 := by
      refine le_antisymm (specMax_le_iff.mpr fun i ↦ ?_)
        (by simpa using le_specMax (![(1 : ℝ), 2]) 1)
      fin_cases i <;> norm_num
    have hmin : specMin (![(1 : ℝ), 2]) = 1 := by
      refine le_antisymm (by simpa using specMin_le (![(1 : ℝ), 2]) 0)
        (le_specMin_iff.mpr fun i ↦ ?_)
      fin_cases i <;> norm_num
    rw [specGap_def, hmax, hmin]; norm_num
  · rw [nzSpecGap_eq_of_orth_diag
      ceCovXSpace_isMultitaskLaw.correlatedTask.taskCorrMat_posSemidef.isHermitian (by simp) hdiagR,
      nzSpecGap_def]
    simp

/-- Refutation of the printed `eqn:pstar_and_wstar` formula on the genuine `IsMultitaskLaw` space
`ceCovXSpace`: `γStar = 2` is the unique fixed point, yet `P_paper := (CFC.sqrt covX)⁻¹ *
((γStar / M) • covX + 1)⁻¹ * (CFC.sqrt covX)⁻¹` is neither stationary under any nonzero rescaling
`(α, β)` nor a global minimizer under any rescaling `(α, β)`. -/
theorem thm_station_wpgd_paper_formula_false :
    let γStar : ℝ := 2
    let M := ceCovXSpace.covX.trace + ceCovXSpace.noiseStd ^ 2
    let P_paper := (CFC.sqrt ceCovXSpace.covX)⁻¹ * ((γStar / M) • ceCovXSpace.covX + 1)⁻¹ *
      (CFC.sqrt ceCovXSpace.covX)⁻¹
    let ωStar := wpgdWeightOfGamma ceCovXSpace γStar
    1 ≤ γStar ∧
      h1Mat ceCovXSpace.taskCorrMat ceCovXSpace.taskCorrVec
        (h2Mat ceCovXSpace.covX ceCovXSpace.noiseStd γStar) + 1 = γStar ∧
      (∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) →
        ¬ IsWpgdStationary ceCovXSpace (α • P_paper) (β • ωStar)) ∧
      (∀ α β : ℝ, α * β = wpgdScaleConst ceCovXSpace ωStar →
        ¬ IsWpgdStationary ceCovXSpace (α • P_paper) (β • ωStar)) ∧
      (∀ α β : ℝ, ¬ IsWpgdGlobalMin ceCovXSpace (α • P_paper) (β • ωStar)) := by
  let γStar : ℝ := 2; let M := ceCovXSpace.covX.trace + ceCovXSpace.noiseStd ^ 2
  let PStar := wpgdPrecondOfGamma ceCovXSpace γStar
  let P_paper := (CFC.sqrt ceCovXSpace.covX)⁻¹ * PStar * (CFC.sqrt ceCovXSpace.covX)⁻¹
  let ωStar := wpgdWeightOfGamma ceCovXSpace γStar
  have hS := ceCovXSpace_isMultitaskLaw
  have hr : ceCovXSpace.taskCorrVec ≠ 0 := by
    rw [ceCovXSpace_taskCorrVec]; intro h0; simpa using congrFun h0 0
  have hM : M = 3 := by
    dsimp only [M, ceCovXSpace, ceCovX]; simp [Matrix.trace, Fin.sum_univ_two]; norm_num
  have hfix : h1Mat ceCovXSpace.taskCorrMat ceCovXSpace.taskCorrVec
      (h2Mat ceCovXSpace.covX ceCovXSpace.noiseStd γStar) + 1 = γStar := by
    have hdiagR : ceCovXSpace.taskCorrMat = 1 * Matrix.diagonal ![1] * 1ᵀ := by
      ext i j; fin_cases i; fin_cases j; simp [ceCovXSpace]
    have hr1 : ceCovXSpace.taskCorrVec = 1 *ᵥ ![1] := by
      rw [ceCovXSpace_taskCorrVec, one_mulVec]
    have hh2_nn := (h2Mat_pos hS.covX_posDef hS.noiseStd_nonneg (γ := γStar) (by norm_num)).le
    rw [h1Mat_eq_h1_of_orth_diag hS.correlatedTask.taskCorrMat_posSemidef (by simp) hdiagR hr1
      hh2_nn, h1_def]
    have hpos : 0 < 1 + h2Mat ceCovXSpace.covX ceCovXSpace.noiseStd γStar := by linarith
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, cons_val_fin_one, one_pow,
      mul_one, one_mul, Finset.sum_const, Finset.card_singleton, one_smul]
    rw [div_self (div_ne_zero one_ne_zero (pow_ne_zero 2 hpos.ne'))]; norm_num [γStar]
  have hPStar_eq : PStar = Matrix.diagonal ![(3 / 5 : ℝ), (3 / 7 : ℝ)] := by
    dsimp only [PStar]; rw [wpgdPrecondOfGamma_def, show ceCovXSpace.covX.trace +
      ceCovXSpace.noiseStd ^ 2 = M from rfl, hM]
    change ((2 / 3 : ℝ) • Matrix.diagonal ![(1 : ℝ), 2] + 1)⁻¹ = _
    rw [show (2 / 3 : ℝ) • Matrix.diagonal ![(1 : ℝ), 2] + 1 =
        Matrix.diagonal ![(5 / 3 : ℝ), (7 / 3 : ℝ)] from by
          ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcov_inv : ceCovXSpace.covX⁻¹ = Matrix.diagonal ![(1 : ℝ), (1 / 2 : ℝ)] := by
    change (Matrix.diagonal ![(1 : ℝ), 2])⁻¹ = _
    apply Matrix.inv_eq_right_inv; rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hP_paper_eq : P_paper = Matrix.diagonal ![(3 / 5 : ℝ), (3 / 14 : ℝ)] := by
    have hsq : CFC.sqrt ceCovXSpace.covX * CFC.sqrt ceCovXSpace.covX = ceCovXSpace.covX :=
      CFC.sqrt_mul_sqrt_self _ hS.covX_posDef.posSemidef.nonneg
    let _ := (cfcSqrt_isUnit hS.covX_posDef).invertible
    have hcov_inv_sqrt := cfcSqrt_inv_mul_inv hS.covX_posDef
    have hcomm1 : CFC.sqrt ceCovXSpace.covX * ceCovXSpace.covX =
        ceCovXSpace.covX * CFC.sqrt ceCovXSpace.covX := by
      conv_lhs => arg 2; rw [← hsq]
      rw [← Matrix.mul_assoc, hsq]
    let A := (γStar / M) • ceCovXSpace.covX + 1
    have hcomm_sqrt : CFC.sqrt ceCovXSpace.covX * A = A * CFC.sqrt ceCovXSpace.covX := by
      simp only [A, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, hcomm1]
    have hA_pos : A.PosDef := Matrix.posDef_inv_iff.mp (wpgdPrecondOfGamma_posDef hS (by norm_num))
    let _ := hA_pos.isUnit.invertible
    have hPA : PStar * A = 1 := Matrix.inv_mul_of_invertible _
    have hAP : A * PStar = 1 := Matrix.mul_inv_of_invertible _
    have hcomm_P : PStar * CFC.sqrt ceCovXSpace.covX = CFC.sqrt ceCovXSpace.covX * PStar := by
      calc
        PStar * CFC.sqrt ceCovXSpace.covX
            = PStar * (CFC.sqrt ceCovXSpace.covX * (A * PStar)) := by rw [hAP, Matrix.mul_one]
        _ = (PStar * A) * (CFC.sqrt ceCovXSpace.covX * PStar) := by
            rw [← Matrix.mul_assoc (CFC.sqrt ceCovXSpace.covX) A, hcomm_sqrt,
              Matrix.mul_assoc A, ← Matrix.mul_assoc PStar A]
        _ = CFC.sqrt ceCovXSpace.covX * PStar := by rw [hPA, Matrix.one_mul]
    have hcomm_inv : (CFC.sqrt ceCovXSpace.covX)⁻¹ * PStar =
        PStar * (CFC.sqrt ceCovXSpace.covX)⁻¹ := by
      calc
        (CFC.sqrt ceCovXSpace.covX)⁻¹ * PStar
            = (CFC.sqrt ceCovXSpace.covX)⁻¹ *
                ((CFC.sqrt ceCovXSpace.covX * PStar) * (CFC.sqrt ceCovXSpace.covX)⁻¹) := by
              rw [← hcomm_P, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
        _ = PStar * (CFC.sqrt ceCovXSpace.covX)⁻¹ := by
              rw [Matrix.mul_assoc (CFC.sqrt ceCovXSpace.covX) PStar,
                ← Matrix.mul_assoc (CFC.sqrt ceCovXSpace.covX)⁻¹ (CFC.sqrt ceCovXSpace.covX),
                Matrix.inv_mul_of_invertible, Matrix.one_mul]
    calc
      P_paper = PStar * ((CFC.sqrt ceCovXSpace.covX)⁻¹ * (CFC.sqrt ceCovXSpace.covX)⁻¹) := by
          dsimp only [P_paper]; rw [hcomm_inv, Matrix.mul_assoc]
      _ = PStar * ceCovXSpace.covX⁻¹ := by rw [← hcov_inv_sqrt]
      _ = Matrix.diagonal ![(3 / 5 : ℝ), (3 / 14 : ℝ)] := by
          rw [hPStar_eq, hcov_inv, Matrix.diagonal_mul_diagonal]
          ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hP_ne : P_paper ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; rw [hP_paper_eq] at h00; norm_num at h00
  have hω_ne := wpgdWeightOfGamma_ne_zero hS hr (γ := γStar) (by norm_num)
  have hnot_smul : ∀ α c : ℝ, α ≠ 0 → α • P_paper ≠ c • PStar := fun α c hα hEq ↦ by
    have h00 := congrFun (congrFun hEq 0) 0; have h11 := congrFun (congrFun hEq 1) 1
    rw [hP_paper_eq, hPStar_eq] at h00 h11
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11
    have hc_eq : α = c := by linarith
    subst hc_eq; exact hα (by linarith)
  have hgap : specGap hS.covX_posDef.isHermitian.eigenvalues *
      nzSpecGap hS.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues <
      (ceCovXSpace.noiseStd ^ 2 + ceCovXSpace.covX.trace) +
        specMin hS.covX_posDef.isHermitian.eigenvalues := by
    rw [ceCovXSpace_specGap.1, ceCovXSpace_specGap.2, mul_zero]
    linarith [hS.covX_posDef.trace_pos, sq_nonneg ceCovXSpace.noiseStd,
      specMin_pos hS.covX_eigenvalues_pos]
  obtain ⟨huniq, _, hT2⟩ := thm_unique_wpgd hS hr hgap
  obtain ⟨hc_pos, _, hiff_min⟩ := hT2 γStar (by norm_num) hfix
  have hstat_false : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) →
      ¬ IsWpgdStationary ceCovXSpace (α • P_paper) (β • ωStar) := by
    have hnot_α : ∀ α β : ℝ, α ≠ 0 →
        ¬ IsWpgdStationary ceCovXSpace (α • P_paper) (β • ωStar) := by
      intro α β hα hst
      by_cases hβ : β = 0
      · subst hβ; rw [zero_smul, isWpgdStationary_iff_grad hS] at hst
        obtain ⟨_, hgradW⟩ := hst
        rw [wpgdRiskGradW_def] at hgradW
        simp only [Matrix.mulVec_zero, smul_zero, add_zero] at hgradW
        have htr_val : (ceCovXSpace.covX * ceCovXSpace.covX * (α • P_paper)).trace =
            α * (3 / 5 + 6 / 7) := by
          rw [hP_paper_eq]
          simp [ceCovXSpace, ceCovX, Matrix.trace, Fin.sum_univ_two]; ring
        have h0 : (-2 * (ceCovXSpace.covX * ceCovXSpace.covX * (α • P_paper)).trace) * 1 = 0 := by
          simpa [ceCovXSpace_taskCorrVec] using congrFun hgradW 0
        rw [htr_val] at h0; exact hα (by linarith)
      · obtain ⟨γ, hγ1, hfix', c₁, _, _, hP_eq, _⟩ :=
          (isWpgdStationary_nonzero_iff hS hr (α • P_paper) (β • ωStar)).mp
            ⟨⟨smul_ne_zero hα hP_ne, smul_ne_zero hβ hω_ne⟩, hst⟩
        have hγ_eq : γ = γStar := huniq.unique ⟨hγ1, hfix'⟩ ⟨by norm_num, hfix⟩
        subst hγ_eq; exact hnot_smul α c₁ hα hP_eq
    intro α β hnz hstat
    rcases hnz with hα | hβ
    · exact hnot_α α β hα hstat
    · by_cases hα : α = 0
      · subst hα; rw [zero_smul, isWpgdStationary_iff_grad hS] at hstat
        obtain ⟨hgradP, _⟩ := hstat
        rw [wpgdRiskGradP_def] at hgradP
        simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero] at hgradP
        have hωr_pos : 0 < ωStar ⬝ᵥ ceCovXSpace.taskCorrVec := by
          simpa [ωStar, wpgdWeightOfGamma_def, dotProduct_comm] using
            (wpgdWeightOfGamma_posDef_mat hS (by norm_num)).inv.dotProduct_mulVec_pos hr
        have hcov00 : (ceCovXSpace.covX * ceCovXSpace.covX) 0 0 = 1 := by
          simp [ceCovXSpace, ceCovX, Matrix.mul_apply, Fin.sum_univ_two]
        have h00 : -2 * (β * (ωStar ⬝ᵥ ceCovXSpace.taskCorrVec)) = 0 := by
          simpa [smul_dotProduct, hcov00] using congrFun (congrFun hgradP 0) 0
        rcases mul_eq_zero.mp (by linarith : β * (ωStar ⬝ᵥ ceCovXSpace.taskCorrVec) = 0) with h | h
        · exact hβ h
        · linarith
      · exact hnot_α α β hα hstat
  refine ⟨by norm_num, hfix, hstat_false, fun α β hαβ ↦
      hstat_false α β (Or.inl fun h ↦ by rw [h, zero_mul] at hαβ; linarith), fun α β hmin ↦ ?_⟩
  rw [hiff_min] at hmin
  obtain ⟨c₁, c₂, hc₁₂, hP_eq, _⟩ := hmin
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hP_eq
    have h00 : (c₁ • PStar) 0 0 = 0 := by rw [← hP_eq]; simp
    rw [hPStar_eq] at h00
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul,
      Matrix.cons_val_zero] at h00
    have hc₁_0 : c₁ = 0 := by linarith
    rw [hc₁_0, zero_mul] at hc₁₂; linarith
  exact hnot_smul α c₁ hα_ne hP_eq

end Counterexample

end Papers.arxiv_2504_04308
