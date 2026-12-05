module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorje C. Brody, Tomooki Yuasa, "How fake
   news can turn against its spreader", arXiv:2504.17820 (v1), https://arxiv.org/abs/2504.17820v1,
   DOI: https://doi.org/10.1371/journal.pone.0331608. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import Papers.arxiv_2504_17820.TwoSourceFusion
public import TauCeti.Probability.Distributions.Categorical.Basic

import PaperLib.Probability.FiltrationEnlargement.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Two-Source Bayesian Sufficiency and Disinformation Reversal

Formalizes the second half of Section *"Combining different information sources"* (Eqs. (12.5)–(14))
of Dorje C. Brody and Tomooki Yuasa, *How fake news can turn against its spreader*
(`arXiv:2504.17820v1`), including the proportional boundary `σ₂ = ρ * σ₁` and a concrete
intended-domain witness on `(Fin 3) × (ℝ × ℝ)`.

## Main declarations

- `Papers.arxiv_2504_17820.measurableSpace_comap_pair_eq_comap_combined_pureNoise`,
  `Papers.arxiv_2504_17820.condExp_pair_eq_condExp_combined`,
  `Papers.arxiv_2504_17820.condExp_indicator_twoSource_eq_bayesUpdate`,
  `Papers.arxiv_2504_17820.condExp_pair_eq_condExp_combined_of_proportional`: Bayesian
  sufficiency of the combined channel `ξ` for `(ξ₁, ξ₂)`, including the proportional boundary
  `σ₂ = ρ * σ₁`.
- `Papers.arxiv_2504_17820.combinedChannel_biased`,
  `Papers.arxiv_2504_17820.combinedChannel_biased_eq_signal_shift`,
  `Papers.arxiv_2504_17820.disinfoShiftCoeffs_pos_of_nonpos_corr`,
  `Papers.arxiv_2504_17820.not_both_disinfoShiftCoeffs_nonpos`,
  `Papers.arxiv_2504_17820.disinfoShiftCoeff2_neg_iff`,
  `Papers.arxiv_2504_17820.reversal_regime_of_gt_div`: algebraic properties of the two-source
  disinformation shift coefficients and the counter-disinformation threshold `σ₁ > σ₂ / ρ`.
- `Papers.arxiv_2504_17820.twoSource_reversal_combined_obs`,
  `Papers.arxiv_2504_17820.twoSource_reversal_posteriorMean`,
  `Papers.arxiv_2504_17820.twoSource_reversal_posteriorMean_gaussian`,
  `Papers.arxiv_2504_17820.twoSource_reversal_extreme`,
  `Papers.arxiv_2504_17820.twoSource_reversal_extreme_gaussian`: contrary posterior reversal
  when `0 < σ₁` and `σ₂ < ρ * σ₁`.
- `Papers.arxiv_2504_17820.twoSource_nonvacuity_witness`,
  `Papers.arxiv_2504_17820.exists_concrete_twoSource_reversal_witness`: intended-domain
  non-vacuity construction on `(Fin 3) × (ℝ × ℝ)`.

## Source correspondence

- `FN_Reversal.tex` Eq. (12.5) & lines 291–315:
  `measurableSpace_comap_pair_eq_comap_combined_pureNoise`, `condExp_pair_eq_condExp_combined`,
  `condExp_indicator_twoSource_eq_bayesUpdate`.
- `FN_Reversal.tex` Eqs. (13)–(14) & lines 316–420: `combinedChannel_biased`,
  `combinedChannel_biased_eq_signal_shift`, `disinfoShiftCoeffs_pos_of_nonpos_corr`,
  `not_both_disinfoShiftCoeffs_nonpos`, `disinfoShiftCoeff2_neg_iff`,
  `reversal_regime_of_gt_div`, `twoSource_reversal_combined_obs`,
  `twoSource_reversal_posteriorMean`, `twoSource_reversal_extreme`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_17820

/-! ### 1. Bayesian Sufficiency of the Combined Channel (and Proportional Boundary) -/

section BayesianSufficiency

variable {Ω : Type*}

/-- Equivalence of σ-algebras `σ(ξ₁, ξ₂) = σ(ξ, δ)` (`FN_Reversal.tex` lines 291–305). -/
theorem measurableSpace_comap_pair_eq_comap_combined_pureNoise {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1)
    (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁) (ξ₁ ξ₂ : Ω → ℝ) :
    MeasurableSpace.comap (fun ω ↦ (ξ₁ ω, ξ₂ ω)) inferInstance =
      MeasurableSpace.comap
        (fun ω ↦ (combinedChannel σ₁ σ₂ ρ ξ₁ ξ₂ ω, pureNoiseResidual σ₁ σ₂ ρ ξ₁ ξ₂ ω))
        inferInstance := by
  let A := fusionMatrix σ₁ σ₂ ρ
  let B := fusionMatrixInv σ₁ σ₂ ρ
  refine comap_pair_eq_of_linear _ _
    (fun p : ℝ × ℝ ↦ (A 0 0 * p.1 + A 0 1 * p.2, A 1 0 * p.1 + A 1 1 * p.2))
    (fun q : ℝ × ℝ ↦ (B 0 0 * q.1 + B 0 1 * q.2, B 1 0 * q.1 + B 1 1 * q.2))
    (by fun_prop) (by fun_prop) ?_ ?_
  · ext ω
    · simp [A, combinedChannel_apply]
    · rw [pureNoiseResidual_eq_matrix_row hρ hσ₁ hσ_nd]
      simp [A]
  · ext ω
    · have h0 := congrFun (fusionMatrixInv_mulVec hρ hσ₁ hσ_nd ξ₁ ξ₂ ω) 0
      simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.symm
    · have h1 := congrFun (fusionMatrixInv_mulVec hρ hσ₁ hσ_nd ξ₁ ξ₂ ω) 1
      simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1.symm

private lemma condExp_pair_eq_condExp_combined_of_factor {α : Type*} [MeasurableSpace α]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z : Ω → α} {ψ : α → ℝ} {ε₁ ε₂ : Ω → ℝ}
    {v : ℝ≥0} {σ₁ σ₂ ρ : ℝ}
    (hρ : |ρ| < 1) (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁)
    (hZ : Measurable Z) (hψ : Measurable ψ) (hε₁_meas : Measurable ε₁)
    (hε₂_meas : Measurable ε₂) (hε : HasGaussianLaw (fun ω ↦ (ε₁ ω, ε₂ ω)) P)
    (hε₁_mean : P[ε₁] = 0) (hε₂_mean : P[ε₂] = 0)
    (hε₁_var : Var[ε₁; P] = (v : ℝ)) (hε₂_var : Var[ε₂; P] = (v : ℝ))
    (hcov : cov[ε₁, ε₂; P] = ρ * (v : ℝ))
    (hIndep : IndepFun Z (fun ω ↦ (ε₁ ω, ε₂ ω)) P)
    {f : Ω → ℝ} (hf : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] f)
    (hint : Integrable f P) :
    let X := ψ ∘ Z
    let ξ₁ := singleChannel σ₁ X ε₁
    let ξ₂ := singleChannel σ₂ X ε₂
    let ξ := combinedChannel σ₁ σ₂ ρ ξ₁ ξ₂
    P[f | MeasurableSpace.comap (fun ω ↦ (ξ₁ ω, ξ₂ ω)) inferInstance] =ᵐ[P]
      P[f | MeasurableSpace.comap ξ inferInstance] := by
  intro X ξ₁ ξ₂ ξ
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  let ε := combinedNoise σ₁ σ₂ ρ ε₁ ε₂
  let δ := pureNoiseResidual σ₁ σ₂ ρ ε₁ ε₂
  let σ := combinedSNR σ₁ σ₂ ρ
  have hX_meas : Measurable X := hψ.comp hZ
  have hε_meas : Measurable ε := by
    change Measurable fun ω ↦
      disinfoShiftCoeff1 σ₁ σ₂ ρ * ε₁ ω + disinfoShiftCoeff2 σ₁ σ₂ ρ * ε₂ ω
    fun_prop
  have hδ_eq : δ = fun ω ↦ (σ₂ / (σ₁ * (σ₂ - ρ * σ₁))) * ε₁ ω +
      (-(1 / (σ₂ - ρ * σ₁))) * ε₂ ω :=
    funext (pureNoiseResidual_eq_matrix_row hρ hσ₁ hσ_nd ε₁ ε₂)
  have hδ_meas : Measurable δ := by rw [hδ_eq]; fun_prop
  have hξ_meas : Measurable ξ := by
    change Measurable fun ω ↦
      disinfoShiftCoeff1 σ₁ σ₂ ρ * (σ₁ * X ω + ε₁ ω) +
        disinfoShiftCoeff2 σ₁ σ₂ ρ * (σ₂ * X ω + ε₂ ω)
    fun_prop
  have hξ_eq : ξ = fun ω ↦ singleChannel σ X ε ω :=
    funext (combinedChannel_eq_singleChannel hρ (Or.inl hσ₁) X ε₁ ε₂)
  have hδ_eq_res : pureNoiseResidual σ₁ σ₂ ρ ξ₁ ξ₂ = δ :=
    funext (pureNoiseResidual_eq_noise hρ hσ₁ hσ_nd X ε₁ ε₂)
  have hpair_comap :
      MeasurableSpace.comap (fun ω ↦ (ξ₁ ω, ξ₂ ω)) inferInstance =
        MeasurableSpace.comap ξ inferInstance ⊔ MeasurableSpace.comap δ inferInstance := by
    rw [measurableSpace_comap_pair_eq_comap_combined_pureNoise hρ hσ₁ hσ_nd ξ₁ ξ₂,
      show (inferInstance : MeasurableSpace (ℝ × ℝ)) =
        MeasurableSpace.prod inferInstance inferInstance from rfl,
      MeasurableSpace.comap_prodMk, hδ_eq_res]
  have hgauss_pair : HasGaussianLaw (fun ω ↦ (ε ω, δ ω)) P := by
    rw [show (fun ω ↦ (ε ω, δ ω)) = fun ω ↦
        (disinfoShiftCoeff1 σ₁ σ₂ ρ * ε₁ ω + disinfoShiftCoeff2 σ₁ σ₂ ρ * ε₂ ω,
          (σ₂ / (σ₁ * (σ₂ - ρ * σ₁))) * ε₁ ω + (-(1 / (σ₂ - ρ * σ₁))) * ε₂ ω) by
      ext ω
      · rfl
      · exact congrFun hδ_eq ω]
    exact hasGaussianLaw_pair_linearComb hε _ _ _ _
  have hε_law : HasLaw ε (gaussianReal 0 v) P :=
    combinedNoise_hasLaw hε hε₁_mean hε₂_mean hε₁_var hε₂_var hcov hρ (Or.inl hσ₁)
  have hcov0 : cov[ε, δ; P] = 0 :=
    cov_combinedNoise_pureNoiseResidual_eq_zero hε.fst.memLp_two hε.snd.memLp_two
      hε₁_meas.aemeasurable hε₂_meas.aemeasurable hε₁_var hε₂_var hcov hρ hσ₁ hσ_nd
  have hε_δ : IndepFun ε δ P := hgauss_pair.indepFun_of_covariance_eq_zero hcov0
  have hε_le : MeasurableSpace.comap ε inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (ε₁ ω, ε₂ ω)) inferInstance := by
    have hcomp : ε = (fun p : ℝ × ℝ ↦
        disinfoShiftCoeff1 σ₁ σ₂ ρ * p.1 + disinfoShiftCoeff2 σ₁ σ₂ ρ * p.2) ∘
        fun ω ↦ (ε₁ ω, ε₂ ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (by fun_prop : Measurable fun p : ℝ × ℝ ↦ _).comap_le
  have hδ_le : MeasurableSpace.comap δ inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (ε₁ ω, ε₂ ω)) inferInstance := by
    have hcomp : δ = (fun p : ℝ × ℝ ↦
        (σ₂ / (σ₁ * (σ₂ - ρ * σ₁))) * p.1 + (-(1 / (σ₂ - ρ * σ₁))) * p.2) ∘
        fun ω ↦ (ε₁ ω, ε₂ ω) := by
      ext ω; exact congrFun hδ_eq ω
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (by fun_prop : Measurable fun p : ℝ × ℝ ↦ _).comap_le
  have hInd_sup : Indep
      (MeasurableSpace.comap ε inferInstance ⊔ MeasurableSpace.comap Z inferInstance)
      (MeasurableSpace.comap δ inferInstance) P := by
    refine Indep.sup_left ((IndepFun_iff_Indep _ _ P).mp hε_δ) ?_
      hε_meas.comap_le hZ.comap_le hδ_meas.comap_le
    exact indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ P).mp hIndep)
      (sup_le hε_le hδ_le)
  have hξ_le : MeasurableSpace.comap ξ inferInstance ≤
      MeasurableSpace.comap ε inferInstance ⊔ MeasurableSpace.comap Z inferInstance := by
    have hcomp : ξ = (fun p : ℝ × α ↦ σ * ψ p.2 + p.1) ∘ fun ω ↦ (ε ω, Z ω) := by
      ext ω; rw [hξ_eq]; simp [singleChannel_apply, X]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    refine (MeasurableSpace.comap_mono
      (by fun_prop : Measurable fun p : ℝ × α ↦ _).comap_le).trans ?_
    rw [show (Prod.instMeasurableSpace : MeasurableSpace (ℝ × α)) =
      MeasurableSpace.prod inferInstance inferInstance from rfl,
      MeasurableSpace.comap_prodMk]
  rw [hpair_comap]
  exact MeasureTheory.condExp_sup_eq_of_indep hInd_sup hξ_le
    (sup_le hε_meas.comap_le hZ.comap_le) hδ_meas.comap_le (hf.mono le_sup_right) hint

/-- **Bayesian sufficiency of the combined channel (`FN_Reversal.tex` lines 306–310)**:
for any integrable measurable functional `g ∘ X` of the signal, conditioning on `(ξ₁, ξ₂)`
equals conditioning on the single combined channel `ξ` almost everywhere. -/
theorem condExp_pair_eq_condExp_combined {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X ε₁ ε₂ : Ω → ℝ} {v : ℝ≥0} {σ₁ σ₂ ρ : ℝ}
    (hρ : |ρ| < 1) (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁)
    (hX_meas : Measurable X) (hε₁_meas : Measurable ε₁) (hε₂_meas : Measurable ε₂)
    (hε : HasGaussianLaw (fun ω ↦ (ε₁ ω, ε₂ ω)) P)
    (hε₁_mean : P[ε₁] = 0) (hε₂_mean : P[ε₂] = 0)
    (hε₁_var : Var[ε₁; P] = (v : ℝ)) (hε₂_var : Var[ε₂; P] = (v : ℝ))
    (hcov : cov[ε₁, ε₂; P] = ρ * (v : ℝ))
    (hIndep : IndepFun X (fun ω ↦ (ε₁ ω, ε₂ ω)) P)
    {g : ℝ → ℝ} (hg : Measurable g) (hint : Integrable (g ∘ X) P) :
    let ξ₁ := singleChannel σ₁ X ε₁
    let ξ₂ := singleChannel σ₂ X ε₂
    let ξ := combinedChannel σ₁ σ₂ ρ ξ₁ ξ₂
    P[g ∘ X | MeasurableSpace.comap (fun ω ↦ (ξ₁ ω, ξ₂ ω)) inferInstance] =ᵐ[P]
      P[g ∘ X | MeasurableSpace.comap ξ inferInstance] := by
  have hf : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (g ∘ X) :=
    (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  exact condExp_pair_eq_condExp_combined_of_factor hρ hσ₁ hσ_nd hX_meas measurable_id
    hε₁_meas hε₂_meas hε hε₁_mean hε₂_mean hε₁_var hε₂_var hcov hIndep hf hint

/-- **Discrete-signal two-source Bayes formula (`FN_Reversal.tex` lines 306–310 & Eq. (2))**:
for a discrete signal `S` with prior `p` and equal-variance bivariate Gaussian noise (`0 < v`),
conditioning `1_{S = k}` on `(ξ₁, ξ₂)` equals `bayesUpdate p x (combinedSNR σ₁ σ₂ ρ)
(gaussianPDFReal 0 v) (ξ ω) k` almost everywhere. -/
theorem condExp_indicator_twoSource_eq_bayesUpdate
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {p : ι → ℝ} {S : Ω → ι} (hS : Measurable S) (hp : ∀ j, P.real (S ⁻¹' {j}) = p j)
    {ε₁ ε₂ : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v) {σ₁ σ₂ ρ : ℝ}
    (hρ : |ρ| < 1) (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁)
    (hε₁_meas : Measurable ε₁) (hε₂_meas : Measurable ε₂)
    (hε : HasGaussianLaw (fun ω ↦ (ε₁ ω, ε₂ ω)) P)
    (hε₁_mean : P[ε₁] = 0) (hε₂_mean : P[ε₂] = 0)
    (hε₁_var : Var[ε₁; P] = (v : ℝ)) (hε₂_var : Var[ε₂; P] = (v : ℝ))
    (hcov : cov[ε₁, ε₂; P] = ρ * (v : ℝ))
    (hIndep : IndepFun S (fun ω ↦ (ε₁ ω, ε₂ ω)) P) (x : ι → ℝ) (k : ι) :
    let ξ₁ := singleChannel σ₁ (x ∘ S) ε₁
    let ξ₂ := singleChannel σ₂ (x ∘ S) ε₂
    let ξ := combinedChannel σ₁ σ₂ ρ ξ₁ ξ₂
    P[(S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (fun ω ↦ (ξ₁ ω, ξ₂ ω)) inferInstance] =ᵐ[P]
      fun ω ↦ bayesUpdate p x (combinedSNR σ₁ σ₂ ρ) (gaussianPDFReal 0 v) (ξ ω) k := by
  classical
  intro ξ₁ ξ₂ ξ
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  let ε := combinedNoise σ₁ σ₂ ρ ε₁ ε₂
  let σ := combinedSNR σ₁ σ₂ ρ
  have hx_meas : Measurable x := by
    intro A _
    have hpre : x ⁻¹' A = ⋃ j ∈ Finset.univ.filter (fun j : ι ↦ x j ∈ A), ({j} : Set ι) := by
      ext j; simp
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_singleton j
  have hf_sm : StronglyMeasurable[MeasurableSpace.comap S inferInstance]
      ((S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ))) := by
    have hs : MeasurableSet[MeasurableSpace.comap S inferInstance] (S ⁻¹' {k}) :=
      ⟨{k}, measurableSet_singleton k, rfl⟩
    exact stronglyMeasurable_const.indicator hs
  have hf_int : Integrable ((S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hS (measurableSet_singleton k))
  have hsuff := condExp_pair_eq_condExp_combined_of_factor hρ hσ₁ hσ_nd hS hx_meas
    hε₁_meas hε₂_meas hε hε₁_mean hε₂_mean hε₁_var hε₂_var hcov hIndep hf_sm hf_int
  have hε_meas : Measurable ε := by
    change Measurable fun ω ↦
      disinfoShiftCoeff1 σ₁ σ₂ ρ * ε₁ ω + disinfoShiftCoeff2 σ₁ σ₂ ρ * ε₂ ω
    fun_prop
  have hε_law : HasLaw ε (gaussianReal 0 v) P :=
    combinedNoise_hasLaw hε hε₁_mean hε₂_mean hε₁_var hε₂_var hcov hρ (Or.inl hσ₁)
  have hInd_Sε : IndepFun S ε P :=
    hIndep.comp measurable_id (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      disinfoShiftCoeff1 σ₁ σ₂ ρ * p.1 + disinfoShiftCoeff2 σ₁ σ₂ ρ * p.2)
  have hsingle := condExp_indicator_singleChannel_eq_bayesUpdate hS hp hv hε_meas hε_law
    hInd_Sε σ x k
  have hξ_eq : ξ = singleChannel σ (x ∘ S) ε :=
    funext (combinedChannel_eq_singleChannel hρ (Or.inl hσ₁) (x ∘ S) ε₁ ε₂)
  rw [← hξ_eq] at hsingle
  exact hsuff.trans hsingle

/-- At the proportional boundary `σ₂ = ρ * σ₁`, the auxiliary SNR `auxSignalRate` vanishes. -/
theorem auxSignalRate_eq_zero_of_proportional (σ₁ ρ : ℝ) :
    auxSignalRate σ₁ (ρ * σ₁) ρ = 0 := by
  simp [auxSignalRate_def]

/-- At `σ₂ = ρ * σ₁`, `auxChannel` contains no signal and reduces identically to pure noise
`auxNoise`. -/
theorem auxChannel_eq_auxNoise_of_proportional (σ₁ ρ : ℝ) (X ε₁ ε₂ : Ω → ℝ) (ω : Ω) :
    auxChannel ρ (singleChannel σ₁ X ε₁) (singleChannel (ρ * σ₁) X ε₂) ω =
      auxNoise ρ ε₁ ε₂ ω := by
  rw [auxChannel_eq_singleChannel, auxSignalRate_eq_zero_of_proportional]
  simp [singleChannel_apply]

/-- At `σ₂ = ρ * σ₁` with `0 < σ₁` and `|ρ| < 1`, `combinedChannel` reduces to `ξ₁`. -/
theorem combinedChannel_eq_left_of_proportional {σ₁ ρ : ℝ} (hσ₁ : 0 < σ₁) (hρ : |ρ| < 1)
    (ξ₁ ξ₂ : Ω → ℝ) (ω : Ω) :
    combinedChannel σ₁ (ρ * σ₁) ρ ξ₁ ξ₂ ω = ξ₁ ω := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  rw [combinedChannel_apply, disinfoShiftCoeff1_def, disinfoShiftCoeff2_def,
    combinedSNR_eq_of_proportional σ₁ hρ, abs_of_pos hσ₁]
  have hc1 : (σ₁ - ρ * (ρ * σ₁)) / (σ₁ * (1 - ρ ^ 2)) = 1 := by
    field_simp [hσ₁.ne', h1]
  have hc2 : (ρ * σ₁ - ρ * σ₁) / (σ₁ * (1 - ρ ^ 2)) = 0 := by
    simp
  rw [hc1, hc2, one_mul, zero_mul, add_zero]

/-- **Proportional-boundary Bayesian sufficiency (`σ₂ = ρ * σ₁`, `0 < σ₁`)**:
at the boundary where `auxChannel` itself is pure noise `auxNoise`, conditioning `g ∘ X` on
`(ξ₁, ξ₂)` collapses almost everywhere to conditioning on `ξ = ξ₁`. -/
theorem condExp_pair_eq_condExp_combined_of_proportional {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X ε₁ ε₂ : Ω → ℝ} {v : ℝ≥0} {σ₁ ρ : ℝ}
    (hρ : |ρ| < 1) (hσ₁ : 0 < σ₁)
    (hX_meas : Measurable X) (hε₁_meas : Measurable ε₁) (hε₂_meas : Measurable ε₂)
    (hε : HasGaussianLaw (fun ω ↦ (ε₁ ω, ε₂ ω)) P)
    (hε₁_mean : P[ε₁] = 0) (hε₂_mean : P[ε₂] = 0)
    (hε₁_var : Var[ε₁; P] = (v : ℝ)) (hε₂_var : Var[ε₂; P] = (v : ℝ))
    (hcov : cov[ε₁, ε₂; P] = ρ * (v : ℝ))
    (hIndep : IndepFun X (fun ω ↦ (ε₁ ω, ε₂ ω)) P)
    {g : ℝ → ℝ} (hg : Measurable g) (hint : Integrable (g ∘ X) P) :
    let ξ₁ := singleChannel σ₁ X ε₁
    let ξ₂ := singleChannel (ρ * σ₁) X ε₂
    let ξ := combinedChannel σ₁ (ρ * σ₁) ρ ξ₁ ξ₂
    P[g ∘ X | MeasurableSpace.comap (fun ω ↦ (ξ₁ ω, ξ₂ ω)) inferInstance] =ᵐ[P]
      P[g ∘ X | MeasurableSpace.comap ξ inferInstance] := by
  intro ξ₁ ξ₂ ξ
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  let εbar := auxNoise ρ ε₁ ε₂
  have haux := auxNoise_hasLaw_and_indepFun hε hε₁_meas hε₂_meas hε₁_mean hε₂_mean
    hε₁_var hε₂_var hcov hρ
  have hεbar_meas : Measurable εbar := by
    change Measurable fun ω ↦ (ε₂ ω - ρ * ε₁ ω) / Real.sqrt (1 - ρ ^ 2)
    fun_prop
  have hξ₁_meas : Measurable ξ₁ := (measurable_const.mul hX_meas).add hε₁_meas
  have hξ_eq : ξ = ξ₁ := funext (combinedChannel_eq_left_of_proportional hσ₁ hρ ξ₁ ξ₂)
  have haux_eq : auxChannel ρ ξ₁ ξ₂ = εbar :=
    funext (auxChannel_eq_auxNoise_of_proportional σ₁ ρ X ε₁ ε₂)
  have hpair_comap :
      MeasurableSpace.comap (fun ω ↦ (ξ₁ ω, ξ₂ ω)) inferInstance =
        MeasurableSpace.comap ξ inferInstance ⊔ MeasurableSpace.comap εbar inferInstance := by
    rw [measurableSpace_comap_pair_eq_comap_auxChannel hρ ξ₁ ξ₂,
      show (inferInstance : MeasurableSpace (ℝ × ℝ)) =
        MeasurableSpace.prod inferInstance inferInstance from rfl,
      MeasurableSpace.comap_prodMk, haux_eq, hξ_eq]
  have hε₁_le : MeasurableSpace.comap ε₁ inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (ε₁ ω, ε₂ ω)) inferInstance := by
    rw [show ε₁ = Prod.fst ∘ (fun ω ↦ (ε₁ ω, ε₂ ω)) from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hεbar_le : MeasurableSpace.comap εbar inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (ε₁ ω, ε₂ ω)) inferInstance := by
    have hcomp : εbar = (fun p : ℝ × ℝ ↦ (p.2 - ρ * p.1) / Real.sqrt (1 - ρ ^ 2)) ∘
        fun ω ↦ (ε₁ ω, ε₂ ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (by fun_prop : Measurable fun p : ℝ × ℝ ↦ _).comap_le
  have hInd_sup : Indep
      (MeasurableSpace.comap ε₁ inferInstance ⊔ MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap εbar inferInstance) P := by
    refine ((IndepFun_iff_Indep _ _ P).mp haux.2.2).sup_left ?_
      hε₁_meas.comap_le hX_meas.comap_le hεbar_meas.comap_le
    exact indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ P).mp hIndep)
      (sup_le hε₁_le hεbar_le)
  have hξ_le : MeasurableSpace.comap ξ inferInstance ≤
      MeasurableSpace.comap ε₁ inferInstance ⊔ MeasurableSpace.comap X inferInstance := by
    have hcomp : ξ = (fun p : ℝ × ℝ ↦ σ₁ * p.2 + p.1) ∘ fun ω ↦ (ε₁ ω, X ω) := by
      ext ω; rw [hξ_eq]; rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    refine (MeasurableSpace.comap_mono
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ _).comap_le).trans ?_
    rw [show (Prod.instMeasurableSpace : MeasurableSpace (ℝ × ℝ)) =
      MeasurableSpace.prod inferInstance inferInstance from rfl,
      MeasurableSpace.comap_prodMk]
  have hf_sm : StronglyMeasurable[MeasurableSpace.comap ε₁ inferInstance ⊔
      MeasurableSpace.comap X inferInstance] (g ∘ X) :=
    (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.mono le_sup_right
  rw [hpair_comap]
  exact MeasureTheory.condExp_sup_eq_of_indep hInd_sup hξ_le
    (sup_le hε₁_meas.comap_le hX_meas.comap_le) hεbar_meas.comap_le hf_sm hint

end BayesianSufficiency

/-! ### 2. Two-Source Disinformation Shift and Reversal Theorem -/

section DisinformationReversal

variable {Ω : Type*}

/-- Additive disinformation shift on the combined channel (`FN_Reversal.tex` Eq. (13)):
noise biases `f₁`, `f₂` shift `ξ` by `disinfoShiftCoeff1 * f₁ + disinfoShiftCoeff2 * f₂`. -/
theorem combinedChannel_biased (σ₁ σ₂ ρ f₁ f₂ : ℝ) (X ε₁ ε₂ : Ω → ℝ) (ω : Ω) :
    combinedChannel σ₁ σ₂ ρ (biasedChannel σ₁ f₁ X ε₁) (biasedChannel σ₂ f₂ X ε₂) ω =
      combinedChannel σ₁ σ₂ ρ (singleChannel σ₁ X ε₁) (singleChannel σ₂ X ε₂) ω +
        (disinfoShiftCoeff1 σ₁ σ₂ ρ * f₁ + disinfoShiftCoeff2 σ₁ σ₂ ρ * f₂) := by
  simp only [combinedChannel_apply, biasedChannel_apply, singleChannel_apply]
  ring

/-- Effective signal shift under two-source disinformation (`FN_Reversal.tex` Eq. (14)):
`X` shifts to `X + ((σ₁ - ρ * σ₂) * f₁ + (σ₂ - ρ * σ₁) * f₂) / (σ^2 * (1 - ρ^2))`. -/
theorem combinedChannel_biased_eq_signal_shift {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1)
    (hσ : σ₁ ≠ 0 ∨ σ₂ ≠ 0) (f₁ f₂ : ℝ) (X ε₁ ε₂ : Ω → ℝ) (ω : Ω) :
    combinedChannel σ₁ σ₂ ρ (biasedChannel σ₁ f₁ X ε₁) (biasedChannel σ₂ f₂ X ε₂) ω =
      singleChannel (combinedSNR σ₁ σ₂ ρ)
        (fun ω' ↦ X ω' +
          (((σ₁ - ρ * σ₂) / (combinedSNR σ₁ σ₂ ρ ^ 2 * (1 - ρ ^ 2))) * f₁ +
            ((σ₂ - ρ * σ₁) / (combinedSNR σ₁ σ₂ ρ ^ 2 * (1 - ρ ^ 2))) * f₂))
        (combinedNoise σ₁ σ₂ ρ ε₁ ε₂) ω := by
  have hs : combinedSNR σ₁ σ₂ ρ ≠ 0 := (combinedSNR_pos hρ hσ).ne'
  rw [combinedChannel_biased, combinedChannel_eq_singleChannel hρ hσ]
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  have hshift :
      disinfoShiftCoeff1 σ₁ σ₂ ρ * f₁ + disinfoShiftCoeff2 σ₁ σ₂ ρ * f₂ =
        combinedSNR σ₁ σ₂ ρ *
          (((σ₁ - ρ * σ₂) / (combinedSNR σ₁ σ₂ ρ ^ 2 * (1 - ρ ^ 2))) * f₁ +
            ((σ₂ - ρ * σ₁) / (combinedSNR σ₁ σ₂ ρ ^ 2 * (1 - ρ ^ 2))) * f₂) := by
    rw [disinfoShiftCoeff1_def, disinfoShiftCoeff2_def]
    field_simp [hs, h1]
  simp only [singleChannel_apply]
  rw [hshift]
  ring

/-- Under non-positive noise correlation `-1 < ρ ≤ 0` and positive SNRs `σ₁, σ₂ > 0`, both
disinformation shift coefficients are strictly positive (`FN_Reversal.tex` lines 326–327). -/
theorem disinfoShiftCoeffs_pos_of_nonpos_corr {σ₁ σ₂ ρ : ℝ}
    (hρ_gt : -1 < ρ) (hρ_le : ρ ≤ 0) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    0 < disinfoShiftCoeff1 σ₁ σ₂ ρ ∧ 0 < disinfoShiftCoeff2 σ₁ σ₂ ρ := by
  have hρ : |ρ| < 1 := abs_lt.mpr ⟨hρ_gt, lt_of_le_of_lt hρ_le zero_lt_one⟩
  have hden : 0 < combinedSNR σ₁ σ₂ ρ * (1 - ρ ^ 2) :=
    mul_pos (combinedSNR_pos hρ (Or.inl hσ₁.ne')) (one_sub_sq_pos_of_abs_lt_one hρ)
  have h1 : 0 < σ₁ - ρ * σ₂ := by nlinarith
  have h2 : 0 < σ₂ - ρ * σ₁ := by nlinarith
  exact ⟨div_pos h1 hden, div_pos h2 hden⟩

/-- The two disinformation shift coefficients cannot both be non-positive when `|ρ| < 1` and
`σ₁, σ₂ > 0` (`FN_Reversal.tex` lines 344–346). -/
theorem not_both_disinfoShiftCoeffs_nonpos {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    ¬ (disinfoShiftCoeff1 σ₁ σ₂ ρ ≤ 0 ∧ disinfoShiftCoeff2 σ₁ σ₂ ρ ≤ 0) := by
  intro ⟨hc1, hc2⟩
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  have hs_pos : 0 < combinedSNR σ₁ σ₂ ρ := combinedSNR_pos hρ (Or.inl hσ₁.ne')
  have hsq := combinedSNR_sq (σ₁ := σ₁) (σ₂ := σ₂) hρ
  have hid : disinfoShiftCoeff1 σ₁ σ₂ ρ * σ₁ + disinfoShiftCoeff2 σ₁ σ₂ ρ * σ₂ =
      combinedSNR σ₁ σ₂ ρ := by
    rw [disinfoShiftCoeff1_def, disinfoShiftCoeff2_def]
    field_simp [hs_pos.ne', h1]
    have hnum : σ₁ * (σ₁ - ρ * σ₂) + σ₂ * (σ₂ - σ₁ * ρ) =
        (1 - ρ ^ 2) * combinedSNR σ₁ σ₂ ρ ^ 2 := by
      rw [hsq]; field_simp [h1]; ring
    rw [hnum]
    ring
  have hle : disinfoShiftCoeff1 σ₁ σ₂ ρ * σ₁ + disinfoShiftCoeff2 σ₁ σ₂ ρ * σ₂ ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonpos_of_nonneg hc1 hσ₁.le)
      (mul_nonpos_of_nonpos_of_nonneg hc2 hσ₂.le)
  linarith

/-- Necessary and sufficient condition for source-2 disinformation reversal:
when `|ρ| < 1` and `0 < σ₁`, `disinfoShiftCoeff2 σ₁ σ₂ ρ < 0 ↔ σ₂ < ρ * σ₁`. -/
theorem disinfoShiftCoeff2_neg_iff {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) (hσ₁ : 0 < σ₁) :
    disinfoShiftCoeff2 σ₁ σ₂ ρ < 0 ↔ σ₂ < ρ * σ₁ := by
  have hden : 0 < combinedSNR σ₁ σ₂ ρ * (1 - ρ ^ 2) :=
    mul_pos (combinedSNR_pos hρ (Or.inl hσ₁.ne')) (one_sub_sq_pos_of_abs_lt_one hρ)
  rw [disinfoShiftCoeff2_def, div_neg_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hden_neg⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inr ⟨sub_neg.mpr hlt, hden⟩

/-- Counter-disinformation threshold (`FN_Reversal.tex` lines 378–382): whenever `0 < ρ < 1`
and source 1 strengthens its signal above `σ₂ / ρ`, the reversal regime `σ₂ < ρ * σ₁` holds. -/
theorem reversal_regime_of_gt_div {σ₁ σ₂ ρ : ℝ} (hρ : 0 < ρ) (hgt : σ₂ / ρ < σ₁) :
    σ₂ < ρ * σ₁ :=
  (div_lt_iff₀' hρ).mp hgt

/-- **Two-source combined observation reversal (`FN_Reversal.tex` lines 350–353, 373–377)**:
when `|ρ| < 1`, `0 < σ₁`, and `σ₂ < ρ * σ₁`, positive disinformation `f₂ > 0` in source 2 strictly
decreases the combined observation `ξ`, while `f₂ < 0` strictly increases it. -/
theorem twoSource_reversal_combined_obs {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1)
    (hσ₁ : 0 < σ₁) (hrev : σ₂ < ρ * σ₁) (X ε₁ ε₂ : Ω → ℝ) (f₂ : ℝ) (ω : Ω) :
    (0 < f₂ →
        combinedChannel σ₁ σ₂ ρ (singleChannel σ₁ X ε₁) (biasedChannel σ₂ f₂ X ε₂) ω <
          combinedChannel σ₁ σ₂ ρ (singleChannel σ₁ X ε₁) (singleChannel σ₂ X ε₂) ω) ∧
      (f₂ < 0 →
        combinedChannel σ₁ σ₂ ρ (singleChannel σ₁ X ε₁) (singleChannel σ₂ X ε₂) ω <
          combinedChannel σ₁ σ₂ ρ (singleChannel σ₁ X ε₁) (biasedChannel σ₂ f₂ X ε₂) ω) := by
  have hc2 : disinfoShiftCoeff2 σ₁ σ₂ ρ < 0 := (disinfoShiftCoeff2_neg_iff hρ hσ₁).mpr hrev
  have hadd :
      combinedChannel σ₁ σ₂ ρ (singleChannel σ₁ X ε₁) (biasedChannel σ₂ f₂ X ε₂) ω =
        combinedChannel σ₁ σ₂ ρ (singleChannel σ₁ X ε₁) (singleChannel σ₂ X ε₂) ω +
          disinfoShiftCoeff2 σ₁ σ₂ ρ * f₂ := by
    have h0 : singleChannel σ₁ X ε₁ = biasedChannel σ₁ 0 X ε₁ := by
      ext ω'; simp [singleChannel_apply, biasedChannel_apply]
    rw [h0, combinedChannel_biased, mul_zero, zero_add]
    simp [singleChannel_apply, biasedChannel_apply]
  rw [hadd]
  exact ⟨fun hf ↦ by nlinarith, fun hf ↦ by nlinarith⟩

section PosteriorReversal

variable {ι : Type*} [Fintype ι]

/-- **Two-source posterior mean reversal (`FN_Reversal.tex` lines 350–377)**:
under `|ρ| < 1`, `0 < σ₁`, `σ₂ < ρ * σ₁`, positive prior weights `p`, and non-degenerate signal
values `x i ≠ x j`, positive source-2 disinformation `f₂ > 0` strictly *decreases* the Wonham
posterior expectation of `X`, while `f₂ < 0` strictly *increases* it. -/
theorem twoSource_reversal_posteriorMean {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {i j : ι} (hij : x i ≠ x j) {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) (hσ₁ : 0 < σ₁)
    (hrev : σ₂ < ρ * σ₁) (X ε₁ ε₂ : Ω → ℝ) (f₂ : ℝ) (ω : Ω) :
    let σ := combinedSNR σ₁ σ₂ ρ
    let ξ := combinedChannel σ₁ σ₂ ρ (singleChannel σ₁ X ε₁) (singleChannel σ₂ X ε₂) ω
    let ξ_bias := combinedChannel σ₁ σ₂ ρ (singleChannel σ₁ X ε₁)
      (biasedChannel σ₂ f₂ X ε₂) ω
    (0 < f₂ → posteriorMean p x σ 1 ξ_bias < posteriorMean p x σ 1 ξ) ∧
      (f₂ < 0 → posteriorMean p x σ 1 ξ < posteriorMean p x σ 1 ξ_bias) := by
  intro σ ξ ξ_bias
  have hσ_pos : 0 < σ := combinedSNR_pos hρ (Or.inl hσ₁.ne' : σ₁ ≠ 0 ∨ σ₂ ≠ 0)
  have hmono := strictMono_posteriorMean hp hij hσ_pos 1
  have hobs := twoSource_reversal_combined_obs hρ hσ₁ hrev X ε₁ ε₂ f₂ ω
  exact ⟨fun hf ↦ hmono (hobs.1 hf), fun hf ↦ hmono (hobs.2 hf)⟩

/-- General-variance Gaussian `bayesUpdate` posterior mean reversal (`0 < v`). -/
theorem twoSource_reversal_posteriorMean_gaussian {p : ι → ℝ} (hp : ∀ j, 0 < p j)
    {x : ι → ℝ} {i j : ι} (hij : x i ≠ x j) {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) (hσ₁ : 0 < σ₁)
    (hrev : σ₂ < ρ * σ₁) {v : ℝ≥0} (hv : 0 < v) (X ε₁ ε₂ : Ω → ℝ) (f₂ : ℝ) (ω : Ω) :
    let σ := combinedSNR σ₁ σ₂ ρ
    let ξ := combinedChannel σ₁ σ₂ ρ (singleChannel σ₁ X ε₁) (singleChannel σ₂ X ε₂) ω
    let ξ_bias := combinedChannel σ₁ σ₂ ρ (singleChannel σ₁ X ε₁)
      (biasedChannel σ₂ f₂ X ε₂) ω
    (0 < f₂ →
        ∑ k, x k * bayesUpdate p x σ (gaussianPDFReal 0 v) ξ_bias k <
          ∑ k, x k * bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k) ∧
      (f₂ < 0 →
        ∑ k, x k * bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k <
          ∑ k, x k * bayesUpdate p x σ (gaussianPDFReal 0 v) ξ_bias k) := by
  intro σ ξ ξ_bias
  have hs_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  have hσ_pos : 0 < σ := combinedSNR_pos hρ (Or.inl hσ₁.ne' : σ₁ ≠ 0 ∨ σ₂ ≠ 0)
  have hmono := strictMono_posteriorMean hp hij (div_pos hσ_pos hs_pos) 1
  have hobs := twoSource_reversal_combined_obs hρ hσ₁ hrev X ε₁ ε₂ f₂ ω
  simp_rw [bayesUpdate_gaussianPDFReal p x σ hv, ← posteriorMean_def]
  exact ⟨fun hf ↦ hmono (div_lt_div_of_pos_right (hobs.1 hf) hs_pos),
    fun hf ↦ hmono (div_lt_div_of_pos_right (hobs.2 hf) hs_pos)⟩

/-- **Two-source extreme-alternative reversal (`FN_Reversal.tex` lines 363–377)**:
for extreme alternatives `x k_min ≤ x j ≤ x k_max` (`x k_min < x k_max`), when `|ρ| < 1`,
`0 < σ₁`, and `σ₂ < ρ * σ₁`, positive source-2 disinformation `f₂ > 0` strictly *decreases*
the Wonham posterior probability of `k_max` and strictly *increases* that of `k_min`. -/
theorem twoSource_reversal_extreme {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k_min k_max : ι} (hmin : ∀ j, x k_min ≤ x j) (hmax : ∀ j, x j ≤ x k_max)
    (hstrict : x k_min < x k_max) {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) (hσ₁ : 0 < σ₁)
    (hrev : σ₂ < ρ * σ₁) (X ε₁ ε₂ : Ω → ℝ) (f₂ : ℝ) (ω : Ω) :
    let σ := combinedSNR σ₁ σ₂ ρ
    let ξ := combinedChannel σ₁ σ₂ ρ (singleChannel σ₁ X ε₁) (singleChannel σ₂ X ε₂) ω
    let ξ_bias := combinedChannel σ₁ σ₂ ρ (singleChannel σ₁ X ε₁)
      (biasedChannel σ₂ f₂ X ε₂) ω
    (0 < f₂ →
        wonhamPosterior p x σ 1 ξ k_min < wonhamPosterior p x σ 1 ξ_bias k_min ∧
          wonhamPosterior p x σ 1 ξ_bias k_max < wonhamPosterior p x σ 1 ξ k_max) ∧
      (f₂ < 0 →
        wonhamPosterior p x σ 1 ξ_bias k_min < wonhamPosterior p x σ 1 ξ k_min ∧
          wonhamPosterior p x σ 1 ξ k_max < wonhamPosterior p x σ 1 ξ_bias k_max) := by
  intro σ ξ ξ_bias
  have hσ_pos : 0 < σ := combinedSNR_pos hρ (Or.inl hσ₁.ne' : σ₁ ≠ 0 ∨ σ₂ ≠ 0)
  have hanti := strictAnti_wonhamPosterior_of_min hp hmin ⟨k_max, hstrict⟩ hσ_pos 1
  have hmono := strictMono_wonhamPosterior_of_max hp hmax ⟨k_min, hstrict⟩ hσ_pos 1
  have hobs := twoSource_reversal_combined_obs hρ hσ₁ hrev X ε₁ ε₂ f₂ ω
  exact ⟨fun hf ↦ ⟨hanti (hobs.1 hf), hmono (hobs.1 hf)⟩,
    fun hf ↦ ⟨hanti (hobs.2 hf), hmono (hobs.2 hf)⟩⟩

/-- General-variance Gaussian `bayesUpdate` extreme-alternative reversal (`0 < v`). -/
theorem twoSource_reversal_extreme_gaussian {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k_min k_max : ι} (hmin : ∀ j, x k_min ≤ x j) (hmax : ∀ j, x j ≤ x k_max)
    (hstrict : x k_min < x k_max) {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) (hσ₁ : 0 < σ₁)
    (hrev : σ₂ < ρ * σ₁) {v : ℝ≥0} (hv : 0 < v) (X ε₁ ε₂ : Ω → ℝ) (f₂ : ℝ) (ω : Ω) :
    let σ := combinedSNR σ₁ σ₂ ρ
    let ξ := combinedChannel σ₁ σ₂ ρ (singleChannel σ₁ X ε₁) (singleChannel σ₂ X ε₂) ω
    let ξ_bias := combinedChannel σ₁ σ₂ ρ (singleChannel σ₁ X ε₁)
      (biasedChannel σ₂ f₂ X ε₂) ω
    (0 < f₂ →
        bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k_min <
          bayesUpdate p x σ (gaussianPDFReal 0 v) ξ_bias k_min ∧
          bayesUpdate p x σ (gaussianPDFReal 0 v) ξ_bias k_max <
            bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k_max) ∧
      (f₂ < 0 →
        bayesUpdate p x σ (gaussianPDFReal 0 v) ξ_bias k_min <
          bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k_min ∧
          bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k_max <
            bayesUpdate p x σ (gaussianPDFReal 0 v) ξ_bias k_max) := by
  intro σ ξ ξ_bias
  have hs_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  have hσ_pos : 0 < σ / Real.sqrt (v : ℝ) :=
    div_pos (combinedSNR_pos hρ (Or.inl hσ₁.ne' : σ₁ ≠ 0 ∨ σ₂ ≠ 0)) hs_pos
  have hanti := strictAnti_wonhamPosterior_of_min hp hmin ⟨k_max, hstrict⟩ hσ_pos 1
  have hmono := strictMono_wonhamPosterior_of_max hp hmax ⟨k_min, hstrict⟩ hσ_pos 1
  have hobs := twoSource_reversal_combined_obs hρ hσ₁ hrev X ε₁ ε₂ f₂ ω
  simp_rw [bayesUpdate_gaussianPDFReal p x σ hv]
  exact ⟨fun hf ↦ ⟨hanti (div_lt_div_of_pos_right (hobs.1 hf) hs_pos),
      hmono (div_lt_div_of_pos_right (hobs.1 hf) hs_pos)⟩,
    fun hf ↦ ⟨hanti (div_lt_div_of_pos_right (hobs.2 hf) hs_pos),
      hmono (div_lt_div_of_pos_right (hobs.2 hf) hs_pos)⟩⟩

end PosteriorReversal

end DisinformationReversal

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private lemma bivariateStdNormal_gauss_and_moments {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    HasGaussianLaw (id : ℝ × ℝ → ℝ × ℝ) (bivariateStdNormal ρ) ∧
      (bivariateStdNormal ρ)[Prod.fst] = 0 ∧
      (bivariateStdNormal ρ)[Prod.snd] = 0 ∧
      Var[Prod.fst; bivariateStdNormal ρ] = 1 ∧
      Var[Prod.snd; bivariateStdNormal ρ] = 1 ∧
      cov[Prod.fst, Prod.snd; bivariateStdNormal ρ] = ρ := by
  let μ0 : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let s : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hs_sq : s ^ 2 = 1 - ρ ^ 2 := by
    rw [Real.sq_sqrt (by rw [← sq_abs]; nlinarith [abs_nonneg ρ])]
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, ρ * p.1 + s * p.2)
  have hlaw : bivariateStdNormal ρ = μ0.map φ :=
    bivariateStdGaussian_eq_map_prod_gaussianReal hρ
  have hμ_fst : HasGaussianLaw (Prod.fst : ℝ × ℝ → ℝ) μ0 :=
    HasLaw.hasGaussianLaw (μ := gaussianReal 0 1)
      ⟨measurable_fst.aemeasurable, by simp [μ0, Measure.map_fst_prod]⟩
  have hμ_snd : HasGaussianLaw (Prod.snd : ℝ × ℝ → ℝ) μ0 :=
    HasLaw.hasGaussianLaw (μ := gaussianReal 0 1)
      ⟨measurable_snd.aemeasurable, by simp [μ0, Measure.map_snd_prod]⟩
  have hμ_id : HasGaussianLaw (id : ℝ × ℝ → ℝ × ℝ) μ0 :=
    (indepFun_prod measurable_id measurable_id).hasGaussianLaw hμ_fst hμ_snd
  have hφ_gauss : HasGaussianLaw φ μ0 :=
    hasGaussianLaw_pair_linearComb (ε₁ := Prod.fst) (ε₂ := Prod.snd) hμ_id 1 0 ρ s |>.congr
      (Filter.Eventually.of_forall fun p ↦ by ext <;> simp [φ])
  have hgauss_id : HasGaussianLaw (id : ℝ × ℝ → ℝ × ℝ) (bivariateStdNormal ρ) := by
    rw [hlaw]
    exact ⟨aemeasurable_id, by rw [Measure.map_id]; exact hφ_gauss.isGaussian_map⟩
  have hv₁ : Var[Prod.fst; μ0] = 1 := by
    have hl : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) μ0 :=
      ⟨measurable_fst.aemeasurable, by simp [μ0, Measure.map_fst_prod]⟩
    rw [hl.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hv₂ : Var[Prod.snd; μ0] = 1 := by
    have hl : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1) μ0 :=
      ⟨measurable_snd.aemeasurable, by simp [μ0, Measure.map_snd_prod]⟩
    rw [hl.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hm₁ : μ0[Prod.fst] = 0 := by
    have hl : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) μ0 :=
      ⟨measurable_fst.aemeasurable, by simp [μ0, Measure.map_fst_prod]⟩
    rw [hl.integral_eq, integral_id_gaussianReal]
  have hm₂ : μ0[Prod.snd] = 0 := by
    have hl : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1) μ0 :=
      ⟨measurable_snd.aemeasurable, by simp [μ0, Measure.map_snd_prod]⟩
    rw [hl.integral_eq, integral_id_gaussianReal]
  have hcov0 : cov[Prod.fst, Prod.snd; μ0] = 0 :=
    covariance_fst_snd_prod (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)
  have hL2_1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 μ0 := hμ_fst.memLp_two
  have hL2_2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 μ0 := hμ_snd.memLp_two
  refine ⟨hgauss_id, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlaw, integral_map (by fun_prop) measurable_fst.aestronglyMeasurable]
    exact hm₁
  · rw [hlaw, integral_map (by fun_prop) measurable_snd.aestronglyMeasurable]
    have h := integral_linearComb hμ_fst.integrable hμ_snd.integrable hm₁ hm₂ ρ s
    simpa [φ, Function.comp_def] using h
  · rw [hlaw, variance_map measurable_fst.aemeasurable (by fun_prop)]
    exact hv₁
  · rw [hlaw, variance_map measurable_snd.aemeasurable (by fun_prop)]
    have h := var_linearComb hL2_1 hL2_2 hv₁ hv₂ (by simpa using hcov0) ρ s
    simp only [Function.comp_def, φ]
    rw [h]
    nlinarith [hs_sq]
  · rw [hlaw, covariance_map measurable_fst.aestronglyMeasurable
        measurable_snd.aestronglyMeasurable (by fun_prop : Measurable φ).aemeasurable]
    have h := cov_linearComb hL2_1 hL2_2 hv₁ hv₂ (by simpa using hcov0)
      measurable_fst.aemeasurable measurable_snd.aemeasurable 1 0 ρ s
    have hsub1 : (fun p : ℝ × ℝ ↦ (1 : ℝ) * p.1 + 0 * p.2) = Prod.fst := by ext p; simp
    rw [hsub1] at h
    simpa [φ, Function.comp_def] using h

/-- **Intended-domain non-vacuity witness**: on `(Fin 3) × (ℝ × ℝ)` equipped with
`(categoricalMeasure p).prod (bivariateStdNormal (1 / 2))`, setting `σ₁ = 2`, `σ₂ = 1 / 2`,
`ρ = 1 / 2` satisfies ALL hypotheses of the two-source sufficiency and reversal theorems jointly
(`σ₂ < ρ * σ₁`, `|ρ| < 1`, joint Gaussianity, independence, conditional expectation equality,
and posterior reversal). -/
theorem twoSource_nonvacuity_witness (p : Convexity.StdSimplex ℝ≥0 (Fin 3))
    (hp_pos : ∀ j, 0 < (p.weights j : ℝ)) (x : Fin 3 → ℝ)
    (hmin : ∀ j, x 0 ≤ x j) (hmax : ∀ j, x j ≤ x 2) (hstrict : x 0 < x 2)
    (f₂ : ℝ) (hf₂ : 0 < f₂) (k : Fin 3) :
    let Ω := (Fin 3) × (ℝ × ℝ)
    let P : Measure Ω := (categoricalMeasure p).prod (bivariateStdNormal (1 / 2 : ℝ))
    let S : Ω → Fin 3 := Prod.fst
    let ε₁ : Ω → ℝ := fun ω ↦ ω.2.1
    let ε₂ : Ω → ℝ := fun ω ↦ ω.2.2
    let σ₁ : ℝ := 2
    let σ₂ : ℝ := 1 / 2
    let ρ : ℝ := 1 / 2
    let ξ₁ := singleChannel σ₁ (x ∘ S) ε₁
    let ξ₂ := singleChannel σ₂ (x ∘ S) ε₂
    let ξ := combinedChannel σ₁ σ₂ ρ ξ₁ ξ₂
    let ξ_bias := combinedChannel σ₁ σ₂ ρ ξ₁ (biasedChannel σ₂ f₂ (x ∘ S) ε₂)
    IsProbabilityMeasure P ∧
      |ρ| < 1 ∧
      σ₂ < ρ * σ₁ ∧
      HasGaussianLaw (fun ω ↦ (ε₁ ω, ε₂ ω)) P ∧
      IndepFun S (fun ω ↦ (ε₁ ω, ε₂ ω)) P ∧
      (∀ j, P.real (S ⁻¹' {j}) = (p.weights j : ℝ)) ∧
      (P[(S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap (fun ω ↦ (ξ₁ ω, ξ₂ ω)) inferInstance] =ᵐ[P]
        fun ω ↦ bayesUpdate (fun j ↦ (p.weights j : ℝ)) x
          (combinedSNR σ₁ σ₂ ρ) (gaussianPDFReal 0 (1 : ℝ≥0)) (ξ ω) k) ∧
      (∀ ω : Ω,
        posteriorMean (fun j ↦ (p.weights j : ℝ)) x (combinedSNR σ₁ σ₂ ρ) 1 (ξ_bias ω) <
          posteriorMean (fun j ↦ (p.weights j : ℝ)) x (combinedSNR σ₁ σ₂ ρ) 1 (ξ ω) ∧
        wonhamPosterior (fun j ↦ (p.weights j : ℝ)) x (combinedSNR σ₁ σ₂ ρ) 1 (ξ ω) 0 <
          wonhamPosterior (fun j ↦ (p.weights j : ℝ)) x (combinedSNR σ₁ σ₂ ρ) 1
            (ξ_bias ω) 0 ∧
        wonhamPosterior (fun j ↦ (p.weights j : ℝ)) x (combinedSNR σ₁ σ₂ ρ) 1
            (ξ_bias ω) 2 <
          wonhamPosterior (fun j ↦ (p.weights j : ℝ)) x (combinedSNR σ₁ σ₂ ρ) 1 (ξ ω) 2) := by
  intro Ω P S ε₁ ε₂ σ₁ σ₂ ρ ξ₁ ξ₂ ξ ξ_bias
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hρ : |ρ| < 1 := by norm_num [ρ]
  have hrev : σ₂ < ρ * σ₁ := by norm_num [σ₁, σ₂, ρ]
  have hσ₁ : σ₁ ≠ 0 := by norm_num [σ₁]
  have hσ₁_pos : 0 < σ₁ := by norm_num [σ₁]
  have hσ_nd : σ₂ ≠ ρ * σ₁ := hrev.ne
  have hmp : MeasurePreserving Prod.snd P (bivariateStdNormal ρ) := by
    dsimp [P, ρ]; exact measurePreserving_snd
  have hlaw_pair : HasLaw (fun ω : Ω ↦ (ε₁ ω, ε₂ ω)) (bivariateStdNormal ρ) P := hmp.hasLaw
  have hbm := bivariateStdNormal_gauss_and_moments (ρ := ρ) hρ.le
  have hε_gauss : HasGaussianLaw (fun ω ↦ (ε₁ ω, ε₂ ω)) P :=
    ⟨((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_snd)).aemeasurable,
      by rw [hlaw_pair.map_eq]; simpa using hbm.1.isGaussian_map⟩
  have hm₁ : P[ε₁] = 0 := by
    rw [show ε₁ = Prod.fst ∘ (fun ω : Ω ↦ (ε₁ ω, ε₂ ω)) from rfl,
      hlaw_pair.integral_comp measurable_fst.aestronglyMeasurable, hbm.2.1]
  have hm₂ : P[ε₂] = 0 := by
    rw [show ε₂ = Prod.snd ∘ (fun ω : Ω ↦ (ε₁ ω, ε₂ ω)) from rfl,
      hlaw_pair.integral_comp measurable_snd.aestronglyMeasurable, hbm.2.2.1]
  have hv₁ : Var[ε₁; P] = ((1 : ℝ≥0) : ℝ) := by
    have hl : HasLaw ε₁ ((bivariateStdNormal ρ).map Prod.fst) P :=
      (⟨measurable_fst.aemeasurable, rfl⟩ : HasLaw Prod.fst _ _).comp hlaw_pair
    rw [hl.variance_eq, variance_id_map measurable_fst.aemeasurable, hbm.2.2.2.1, NNReal.coe_one]
  have hv₂ : Var[ε₂; P] = ((1 : ℝ≥0) : ℝ) := by
    have hl : HasLaw ε₂ ((bivariateStdNormal ρ).map Prod.snd) P :=
      (⟨measurable_snd.aemeasurable, rfl⟩ : HasLaw Prod.snd _ _).comp hlaw_pair
    rw [hl.variance_eq, variance_id_map measurable_snd.aemeasurable, hbm.2.2.2.2.1, NNReal.coe_one]
  have hcov : cov[ε₁, ε₂; P] = ρ * ((1 : ℝ≥0) : ℝ) := by
    rw [hlaw_pair.covariance_fun_comp measurable_fst.aemeasurable measurable_snd.aemeasurable,
      hbm.2.2.2.2.2, NNReal.coe_one, mul_one]
  have hIndep : IndepFun S (fun ω ↦ (ε₁ ω, ε₂ ω)) P :=
    indepFun_prod measurable_id measurable_id
  have hp : ∀ j, P.real (S ⁻¹' {j}) = (p.weights j : ℝ) := fun j ↦ by
    have hset : S ⁻¹' {j} = ({j} : Set (Fin 3)) ×ˢ Set.univ := by rw [Set.prod_univ]
    rw [measureReal_def, hset, Measure.prod_prod, measure_univ, mul_one,
      categoricalMeasure_singleton, ENNReal.coe_toReal]
  have hcond := condExp_indicator_twoSource_eq_bayesUpdate (measurable_fst : Measurable S) hp
    (zero_lt_one : (0 : ℝ≥0) < 1) hρ hσ₁ hσ_nd
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    hε_gauss hm₁ hm₂ hv₁ hv₂ hcov hIndep x k
  refine ⟨hP, hρ, hrev, hε_gauss, hIndep, hp, hcond, fun ω ↦ ?_⟩
  refine ⟨(twoSource_reversal_posteriorMean hp_pos hstrict.ne hρ hσ₁_pos hrev
    (x ∘ S) ε₁ ε₂ f₂ ω).1 hf₂, ?_⟩
  exact (twoSource_reversal_extreme hp_pos hmin hmax hstrict hρ hσ₁_pos hrev
    (x ∘ S) ε₁ ε₂ f₂ ω).1 hf₂

/-- Concrete non-vacuous instantiation with uniform prior `(1 / 3, 1 / 3, 1 / 3)` and
`x = ![(-1), 0, 1]`. -/
theorem exists_concrete_twoSource_reversal_witness :
    ∃ p : Convexity.StdSimplex ℝ≥0 (Fin 3),
      (∀ j, 0 < (p.weights j : ℝ)) ∧
      ∃ x : Fin 3 → ℝ, (∀ j, x 0 ≤ x j) ∧ (∀ j, x j ≤ x 2) ∧ x 0 < x 2 := by
  let w : Fin 3 →₀ ℝ≥0 := Finsupp.equivFunOnFinite.symm (fun _ ↦ (1 / 3 : ℝ≥0))
  have hw_nonneg : 0 ≤ w := fun _ ↦ zero_le
  have hw_total : w.sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp [w]
  refine ⟨⟨w, hw_nonneg, hw_total⟩, fun j ↦ ?_, ![(-1 : ℝ), 0, 1], ?_, ?_, by norm_num⟩
  · simp [w]
  · intro j; fin_cases j <;> norm_num
  · intro j; fin_cases j <;> norm_num

end NonVacuityWitness

end Papers.arxiv_2504_17820
