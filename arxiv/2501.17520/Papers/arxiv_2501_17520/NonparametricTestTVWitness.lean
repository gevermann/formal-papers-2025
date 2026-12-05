module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520 (v5), https://arxiv.org/abs/2501.17520v5. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.GaussianCondReg
public import Papers.arxiv_2501_17520.NonparametricTestTV

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.Conditional

/-!
# Bivariate Gaussian Total-Variation Witness (`arXiv:2501.17520v5`)

Bivariate Gaussian conditional-sampler witness for the repaired finite-sample total-variation
Type-I error bounds from `NonparametricTestTV.lean` (Section 5 `\label{th:wcx_TV}` and
Appendix G.3), for Reyero-Lobo, Neuvial, and Thirion (`arXiv:2501.17520v5`). The
single-observation counterexample lives in `NonparametricTestTVCounterexample.lean`.

## Main declarations

- `bivariateGaussian_wcx_TV_witness`
-/

public section

namespace Papers.arxiv_2501_17520

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

section Witness

private lemma condIndepFun_of_indepFun_fst_snd {ι : Type*}
    [StandardBorelSpace (EuclideanSpace ℝ ι)] (j : ι)
    (P₀ : Measure (EuclideanSpace ℝ ι × ℝ)) [IsProbabilityMeasure P₀]
    (hInd : IndepFun (Prod.fst : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι)
      (Prod.snd : EuclideanSpace ℝ ι × ℝ → ℝ) P₀) :
    (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j) ⟂ᵢ[fun z : EuclideanSpace ℝ ι × ℝ ↦
      dropCoord j z.1,
      (measurable_dropCoord j).comp (measurable_fst (α := EuclideanSpace ℝ ι) (β := ℝ)); P₀]
      (Prod.snd : EuclideanSpace ℝ ι × ℝ → ℝ) := by
  have hX0 : Measurable fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j :=
    (measurable_eval_euclideanSpace j).comp measurable_fst
  have hZ : Measurable fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1 :=
    (measurable_dropCoord j).comp measurable_fst
  have hmXZ : MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j) inferInstance ⊔
      MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1) inferInstance ≤
      MeasurableSpace.comap (Prod.fst : EuclideanSpace ℝ ι × ℝ → _) inferInstance := by
    refine sup_le ?_ ?_
    · rw [show MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j) Real.measurableSpace =
        (MeasurableSpace.comap (fun x : EuclideanSpace ℝ ι ↦ x j) inferInstance).comap Prod.fst
        from by rw [MeasurableSpace.comap_comp]; rfl]
      exact MeasurableSpace.comap_mono (measurable_eval_euclideanSpace j).comap_le
    · rw [show MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1)
        inferInstance = (MeasurableSpace.comap (dropCoord j) inferInstance).comap Prod.fst
        from by rw [MeasurableSpace.comap_comp]; rfl]
      exact MeasurableSpace.comap_mono (measurable_dropCoord j).comap_le
  rw [condIndepFun_iff_condIndep]
  exact TauCeti.Probability.condIndep_of_indicator_condExp_eq hX0.comap_le hZ.comap_le
    measurable_snd.comap_le fun H hH ↦
      (indep_of_indep_of_le_left hInd hmXZ).condExp_eq_of_le_of_stronglyMeasurable_sup
        le_sup_right (sup_le hX0.comap_le hZ.comap_le) measurable_snd.comap_le
        ((stronglyMeasurable_const.indicator hH).mono le_sup_right)
        ((integrable_const 1).indicator (measurable_snd.comap_le H hH))

local instance instIsProbBivariateGaussianMeasure :
    IsProbabilityMeasure bivariateGaussianMeasure := by
  dsimp [bivariateGaussianMeasure]; infer_instance

/-- Bivariate Gaussian witness on `bivariateGaussianMeasure` and `bivariateGaussianCov`. -/
theorem bivariateGaussian_wcx_TV_witness :
    let v : ℝ≥0 := ⟨gaussianCoordCondVar 0 bivariateGaussianCov,
      gaussianCoordCondVar_nonneg 0 bivariateGaussianCov_posDef.posSemidef⟩
    let κStar : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → Measure ℝ :=
      fun u ↦ gaussianReal (gaussianCoordRegMean 0 0 bivariateGaussianCov u) v
    let κPrime : ℝ → EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → Measure ℝ :=
      fun δ u ↦ gaussianReal (gaussianCoordRegMean 0 0 bivariateGaussianCov u + δ) v
    ((fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 0) ⟂ᵢ[fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      dropCoord 0 z.1,
      (measurable_dropCoord 0).comp (measurable_fst (α := EuclideanSpace ℝ (Fin 2)) (β := ℝ));
      bivariateGaussianMeasure] (Prod.snd : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)) ∧
    HasAdditiveInnovation bivariateGaussianMeasure Prod.fst 0
      (gaussianCoordRegMean 0 0 bivariateGaussianCov) ∧
    0 < gaussianCoordCondVar 0 bivariateGaussianCov ∧
    (∀ δ u, probTvDist (κPrime δ u) (κStar u) ≤ |δ| / Real.sqrt 3) ∧
    (∀ (nTest : ℕ) (δ : ℝ) (xMinus : Fin nTest → EuclideanSpace ℝ {l : Fin 2 // l ≠ 0})
      (y : Fin nTest → ℝ) (mHat : EuclideanSpace ℝ (Fin 2) → ℝ) (ℓ : ℝ → ℝ → ℝ)
      {α : ℝ}, 0 ≤ α → Measurable (fun p : ℝ × ℝ ↦ ℓ p.1 p.2) → Measurable mHat →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {xJ xTildeJ' : Ω → Fin nTest → ℝ},
      HasLaw (fun ω ↦ (xJ ω, xTildeJ' ω))
        ((Measure.pi fun i ↦ κStar (xMinus i)).prod
          (Measure.pi fun i ↦ κPrime δ (xMinus i))) P →
      P.real {ω | scpiSignOneSidedPValue ℓ mHat (fun i ↦ reassembleCoord 0 (xMinus i) (xJ ω i))
          (fun i ↦ reassembleCoord 0 (xMinus i) (xTildeJ' ω i)) y ≤ α} ≤
        α + (nTest : ℝ) * (|δ| / Real.sqrt 3) ∧
      P.real {ω | scpiWilcoxonOneSidedPValue ℓ mHat (fun i ↦ reassembleCoord 0 (xMinus i) (xJ ω i))
          (fun i ↦ reassembleCoord 0 (xMinus i) (xTildeJ' ω i)) y ≤ α} ≤
        α + (nTest : ℝ) * (|δ| / Real.sqrt 3)) ∧
    (∀ (δ : ℝ) (xMinus : Fin 1 → EuclideanSpace ℝ {l : Fin 2 // l ≠ 0}) (y : Fin 1 → ℝ)
      (mHat : EuclideanSpace ℝ (Fin 2) → ℝ) (ℓ : ℝ → ℝ → ℝ) {α : ℝ}, 0 ≤ α →
      Measurable (fun p : ℝ × ℝ ↦ ℓ p.1 p.2) → Measurable mHat →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {xJ xTildeJ' : Ω → Fin 1 → ℝ},
      HasLaw (fun ω ↦ (xJ ω, xTildeJ' ω))
        ((Measure.pi fun i ↦ κStar (xMinus i)).prod
          (Measure.pi fun i ↦ κPrime δ (xMinus i))) P →
      P.real {ω | scpiSignOneSidedPValue ℓ mHat (fun i ↦ reassembleCoord 0 (xMinus i) (xJ ω i))
          (fun i ↦ reassembleCoord 0 (xMinus i) (xTildeJ' ω i)) y ≤ α} ≤
        α + |δ| / Real.sqrt 3 ∧
      P.real {ω | scpiWilcoxonOneSidedPValue ℓ mHat (fun i ↦ reassembleCoord 0 (xMinus i) (xJ ω i))
          (fun i ↦ reassembleCoord 0 (xMinus i) (xTildeJ' ω i)) y ≤ α} ≤
        α + |δ| / Real.sqrt 3) ∧
    (∀ nTest : ℕ, Tendsto (fun δ : ℝ ↦ (nTest : ℝ) * (|δ| / Real.sqrt 3)) (𝓝 0) (𝓝 0)) := by
  intro v κStar κPrime
  have hv_val : (v : ℝ) = 3 / 4 := gaussianCoordCondVar_bivariateGaussianCov
  have hv_pos : 0 < gaussianCoordCondVar 0 bivariateGaussianCov := by
    rw [gaussianCoordCondVar_bivariateGaussianCov]; norm_num
  have hv_ne : v ≠ 0 := fun h ↦ by have hv0 : (v : ℝ) = 0 := congrArg NNReal.toReal h; linarith
  have htv : ∀ δ u, probTvDist (κPrime δ u) (κStar u) ≤ |δ| / Real.sqrt 3 := fun δ u ↦ by
    have hpinsker := InformationTheory.probTvDist_le_sqrt_half_klDiv
      (InformationTheory.klDiv_gaussianReal_ne_top (m₁ :=
        gaussianCoordRegMean 0 0 bivariateGaussianCov u + δ)
        (m₂ := gaussianCoordRegMean 0 0 bivariateGaussianCov u) hv_ne hv_ne)
    rw [InformationTheory.toReal_klDiv_gaussianReal_same_var _ _ hv_ne, hv_val] at hpinsker
    have halg : ((gaussianCoordRegMean 0 0 bivariateGaussianCov u + δ -
        gaussianCoordRegMean 0 0 bivariateGaussianCov u) ^ 2 / (2 * (3 / 4 : ℝ))) / 2 =
        δ ^ 2 / 3 := by ring
    rwa [halg, Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq_eq_abs] at hpinsker
  refine ⟨condIndepFun_of_indepFun_fst_snd 0 bivariateGaussianMeasure
      indepFun_fst_snd_bivariateGaussianMeasure,
    bivariateGaussian_witness_hasAdditiveInnovation, hv_pos, htv, ?_, ?_, ?_⟩
  · intro nTest δ xMinus y mHat ℓ α hα hℓ hmHat Ω _ P _ xJ xTildeJ' hLaw
    obtain ⟨⟨h1, _, h3, _⟩, _⟩ := th_wcx_TV_sum_of_hasLaw 0 hLaw xMinus y ℓ mHat hℓ hmHat hα
    have hsum_le : min (1 : ℝ) (∑ i : Fin nTest, probTvDist (κPrime δ (xMinus i))
        (κStar (xMinus i))) ≤ (nTest : ℝ) * (|δ| / Real.sqrt 3) :=
      (min_le_right _ _).trans ((Finset.sum_le_sum fun i _ ↦ htv δ (xMinus i)).trans_eq (by simp))
    have hadd := add_le_add (le_refl α) hsum_le
    exact ⟨h1.trans hadd, h3.trans hadd⟩
  · intro δ xMinus y mHat ℓ α hα hℓ hmHat Ω _ P _ xJ xTildeJ' hLaw
    have h1 := (th_wcx_TV_single 0 hLaw xMinus y ℓ mHat hℓ hmHat hα).1
    have h3 := (th_wcx_TV_single 0 hLaw xMinus y ℓ mHat hℓ hmHat hα).2.2.1
    have hadd := add_le_add (le_refl α) (htv δ (xMinus 0))
    exact ⟨h1.trans hadd, h3.trans hadd⟩
  · intro nTest
    have hc : Continuous fun δ : ℝ ↦ (nTest : ℝ) * (|δ| / Real.sqrt 3) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto

end Witness

end Papers.arxiv_2501_17520

end
