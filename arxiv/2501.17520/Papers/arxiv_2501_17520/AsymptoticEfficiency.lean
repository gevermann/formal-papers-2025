module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520, https://arxiv.org/abs/2501.17520v5. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.SobolCpiCalibrationRate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Nonparametric Asymptotic Efficiency of Sobol-CPI (`arXiv:2501.17520`)

Nonparametric asymptotic linearity (`sobolCpi_asymptotic_linearity`,
`sobolCpi_asymptotic_linearity_of_lipschitzWith`), Gaussian limit law
(`sobolCpi_tendstoInDistribution_gaussian`), combined nonparametric efficiency
(`sobolCpi_nonparametric_efficiency`, `sobolCpi_nonparametric_efficiency_of_lipschitzWith`),
quadratic-loss regularity on bounded-density and factoring `L²` classes (`BoundedDensityClass`,
`FactoringL2Class`, `mem_boundedDensityClass_self`, `quadraticLoss_regularity_of_condExp`),
counterexamples (`fixed_nCal_not_asymptotically_unbiased_counterexample`,
`nonLipschitz_mHat_not_asymptotically_linear_counterexample`), and joint non-degenerate bivariate
Gaussian witness (`quadraticLoss_gaussian_asymptoticEfficiency_witness`) for Section 4.1
(`\label{th:asymp_eff}`, lines 502–520), Appendix E (`\label{sect:proofTheo}`, lines 1186–1255),
and Appendix I (line 1442) of `arXiv:2501.17520` (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2501_17520

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Asymptotic linearity and Gaussian limit law of Sobol-CPI -/

section AsymptoticLinearity

private lemma sobolCpi_asymptotic_linearity_of_hB1Red {ι : Type*} [Finite ι] {Ω Θ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] {P₀ : Measure (EuclideanSpace ℝ ι × ℝ)}
    [IsProbabilityMeasure P₀] (j : ι) {ℓ : ℝ → ℝ → ℝ}
    {FFull FRed : Set (EuclideanSpace ℝ ι → ℝ)} {nCal : ℕ → ℕ}
    {θHat : ∀ n, Ω n → Θ n} {mHatParam : ∀ n, Θ n → EuclideanSpace ℝ ι → ℝ}
    {νHatParam : ∀ n, Θ n → EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {XCal : ∀ n, Fin (nCal n) → Ω n → EuclideanSpace ℝ ι}
    {ZTest : ∀ n, Fin n → Ω n → EuclideanSpace ℝ ι × ℝ} {m : EuclideanSpace ℝ ι → ℝ}
    {mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hmF : ∀ n θ, mHatParam n θ ∈ FFull)
    (hRedF : ∀ n θ (xCal : Fin (nCal n) → EuclideanSpace ℝ ι),
      sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal ∈ FRed)
    (hIntFull₀ : Integrable (fun z ↦ ℓ (m z.1) z.2) P₀)
    (hMeasFull₀ : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ ℓ (m z.1) z.2))
    (hIntFullParam : ∀ n θ, Integrable (fun z ↦ ℓ (mHatParam n θ z.1) z.2) P₀)
    (hMeasLossFull : ∀ n, Measurable (fun q : Θ n × (EuclideanSpace ℝ ι × ℝ) ↦
      ℓ (mHatParam n q.1 q.2.1) q.2.2))
    (hIntRed₀ : Integrable (fun z ↦ ℓ (mMinus (dropCoord j z.1)) z.2) P₀)
    (hMeasRed₀ : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ ℓ (mMinus (dropCoord j z.1)) z.2))
    (hIntRedParam : ∀ n θ (xCal : Fin (nCal n) → EuclideanSpace ℝ ι), Integrable (fun z ↦
      ℓ (sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal z.1) z.2) P₀)
    (hMeasLossRed : ∀ n, Measurable (fun q : (Θ n × (Fin (nCal n) → EuclideanSpace ℝ ι)) ×
      (EuclideanSpace ℝ ι × ℝ) ↦
        ℓ (sobolCpiReducedPred j (mHatParam n q.1.1) (νHatParam n q.1.1) q.1.2 q.2.1) q.2.2))
    (hθ : ∀ n, Measurable (θHat n))
    (hCalMeas : ∀ n k, Measurable (XCal n k))
    (hZMeas : ∀ n i, Measurable (ZTest n i)) (hZLaw : ∀ n i, HasLaw (ZTest n i) P₀ (P n))
    (hZIndep : ∀ n, iIndepFun (ZTest n) (P n))
    (hCross : ∀ n, IndepFun (fun ω ↦ (θHat n ω, fun k ↦ XCal n k ω)) (fun ω i ↦ ZTest n i ω) (P n))
    (hA1Full : HasSecondOrderLossOptimality ℓ FFull P₀ (fun d ↦ l2PredDist P₀ d 0) m)
    (hB1 : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0)
      (fun n ω ↦ mHatParam n (θHat n ω)) m)
    (hB2Full : HasWeakInfluenceConsistency P ℓ P₀ (fun n ω ↦ mHatParam n (θHat n ω)) m)
    (hA1Red : HasSecondOrderLossOptimality ℓ FRed P₀ (fun d ↦ l2PredDist P₀ d 0)
      (fun x ↦ mMinus (dropCoord j x)))
    (hB1Red : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0) (fun n ω ↦ sobolCpiReducedPred j
      (mHatParam n (θHat n ω)) (νHatParam n (θHat n ω)) (fun k ↦ XCal n k ω))
      (fun x ↦ mMinus (dropCoord j x)))
    (hB2Red : HasWeakInfluenceConsistency P ℓ P₀ (fun n ω ↦ sobolCpiReducedPred j
      (mHatParam n (θHat n ω)) (νHatParam n (θHat n ω)) (fun k ↦ XCal n k ω))
      (fun x ↦ mMinus (dropCoord j x))) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ √(n : ℝ) *
      |sobolCpiEstimator j ℓ (mHatParam n (θHat n ω)) (νHatParam n (θHat n ω))
          (fun i ↦ (ZTest n i ω).1) (fun _ k ↦ XCal n k ω) (fun i ↦ (ZTest n i ω).2) -
        totalSobolIndex P₀ Prod.fst Prod.snd j ℓ m mMinus - (1 / (n : ℝ)) * ∑ i : Fin n,
          tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀ (ZTest n i ω)|})
      atTop (𝓝 0) := by
  let _ := Fintype.ofFinite ι
  have hLinFull := tendsto_prob_sqrt_empiricalLoss_sub_influence P (fun d ↦ l2PredDist P₀ d 0)
    (fun g ↦ l2PredDist_nonneg P₀ g 0) hmF hIntFull₀ hMeasFull₀ hIntFullParam hMeasLossFull hθ
    hZMeas hZLaw hZIndep (fun n ↦ (hCross n).comp measurable_fst measurable_id) hA1Full hB1 hB2Full
  have hLinRed := tendsto_prob_sqrt_empiricalLoss_sub_influence P (fun d ↦ l2PredDist P₀ d 0)
    (fun g ↦ l2PredDist_nonneg P₀ g 0)
    (Θ := fun n ↦ Θ n × (Fin (nCal n) → EuclideanSpace ℝ ι))
    (fParam := fun n q ↦ sobolCpiReducedPred j (mHatParam n q.1) (νHatParam n q.1) q.2)
    (θHat := fun n ω ↦ (θHat n ω, fun k ↦ XCal n k ω)) (fun n q ↦ hRedF n q.1 q.2) hIntRed₀
    hMeasRed₀ (fun n q ↦ hIntRedParam n q.1 q.2) hMeasLossRed
    (fun n ↦ (hθ n).prodMk (measurable_pi_iff.2 (hCalMeas n))) hZMeas hZLaw hZIndep hCross
    hA1Red hB1Red hB2Red
  intro ε hε; refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hLinRed (ε / 2) (half_pos hε)).add (hLinFull (ε / 2) (half_pos hε)))
    (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
  refine measureReal_le_add_of_subset (P n) fun ω hω ↦ ?_; change ε ≤ _ at hω
  let A : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (sobolCpiReducedPred j (mHatParam n (θHat n ω))
      (νHatParam n (θHat n ω)) (fun k ↦ XCal n k ω) (ZTest n i ω).1) (ZTest n i ω).2 -
    expectedLoss ℓ (fun x ↦ mMinus (dropCoord j x)) P₀ - (1 / (n : ℝ)) * ∑ i : Fin n,
      lossGateauxDeriv ℓ (fun x ↦ mMinus (dropCoord j x)) P₀ (ZTest n i ω)
  let B : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n,
      ℓ (mHatParam n (θHat n ω) (ZTest n i ω).1) (ZTest n i ω).2 -
    expectedLoss ℓ m P₀ - (1 / (n : ℝ)) * ∑ i : Fin n, lossGateauxDeriv ℓ m P₀ (ZTest n i ω)
  have hAlg : sobolCpiEstimator j ℓ (mHatParam n (θHat n ω)) (νHatParam n (θHat n ω))
      (fun i ↦ (ZTest n i ω).1) (fun _ k ↦ XCal n k ω) (fun i ↦ (ZTest n i ω).2) -
      totalSobolIndex P₀ Prod.fst Prod.snd j ℓ m mMinus - (1 / (n : ℝ)) * ∑ i : Fin n,
        tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀ (ZTest n i ω) = A - B := by
    dsimp [A, B]; rw [sobolCpiEstimator_const_cal_eq, totalSobolIndex_def, expectedLoss_def,
      expectedLoss_def]; simp_rw [tsiInfluenceFunction_def, Finset.sum_sub_distrib]; ring
  rw [hAlg] at hω
  have htri : √(n : ℝ) * |A - B| ≤ √(n : ℝ) * |A| + √(n : ℝ) * |B| :=
    (mul_le_mul_of_nonneg_left (abs_sub A B) (Real.sqrt_nonneg _)).trans_eq (mul_add _ _ _)
  by_cases hA : ε / 2 ≤ √(n : ℝ) * |A|
  · exact Or.inl (by simpa only [Set.mem_ofPred_eq, A, one_div] using hA)
  · exact Or.inr (by simpa only [Set.mem_ofPred_eq, B, one_div] using
      show ε / 2 ≤ √(n : ℝ) * |B| by linarith [hω.trans htri, not_le.mp hA])

/-- Nonparametric asymptotic linearity of `sobolCpiEstimator` around `totalSobolIndex` with
influence function `tsiInfluenceFunction`, without assuming `mHatParam` is Lipschitz. -/
theorem sobolCpi_asymptotic_linearity {ι : Type*} [Fintype ι] {Ω Θ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    {P₀ : Measure (EuclideanSpace ℝ ι × ℝ)} [IsProbabilityMeasure P₀] (j : ι) {ℓ : ℝ → ℝ → ℝ}
    {FFull FRed : Set (EuclideanSpace ℝ ι → ℝ)} {nCal : ℕ → ℕ} (hnCal : ∀ n, 1 ≤ nCal n)
    {θHat : ∀ n, Ω n → Θ n} {mHatParam : ∀ n, Θ n → EuclideanSpace ℝ ι → ℝ}
    {νHatParam : ∀ n, Θ n → EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {XCal : ∀ n, Fin (nCal n) → Ω n → EuclideanSpace ℝ ι}
    {ZTest : ∀ n, Fin n → Ω n → EuclideanSpace ℝ ι × ℝ} {m : EuclideanSpace ℝ ι → ℝ}
    {mMinus ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {K : ℝ≥0}
    (hInn : HasAdditiveInnovation P₀ Prod.fst j ν)
    (hResL2 : MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j - ν (dropCoord j z.1)) 2 P₀)
    (hmLip : LipschitzWith K m)
    (hmMinusMeas : Measurable mMinus) (hmL2 : MemLp (fun z ↦ m z.1) 2 P₀)
    (hmMinusEq : P₀[fun z ↦ m z.1 |
      MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1) inferInstance] =ᵐ[P₀]
      fun z ↦ mMinus (dropCoord j z.1))
    (hmF : ∀ n θ, mHatParam n θ ∈ FFull)
    (hRedF : ∀ n θ (xCal : Fin (nCal n) → EuclideanSpace ℝ ι),
      sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal ∈ FRed)
    (hIntFull₀ : Integrable (fun z ↦ ℓ (m z.1) z.2) P₀)
    (hMeasFull₀ : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ ℓ (m z.1) z.2))
    (hIntFullParam : ∀ n θ, Integrable (fun z ↦ ℓ (mHatParam n θ z.1) z.2) P₀)
    (hMeasLossFull : ∀ n, Measurable (fun q : Θ n × (EuclideanSpace ℝ ι × ℝ) ↦
      ℓ (mHatParam n q.1 q.2.1) q.2.2))
    (hIntRed₀ : Integrable (fun z ↦ ℓ (mMinus (dropCoord j z.1)) z.2) P₀)
    (hMeasRed₀ : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ ℓ (mMinus (dropCoord j z.1)) z.2))
    (hIntRedParam : ∀ n θ (xCal : Fin (nCal n) → EuclideanSpace ℝ ι), Integrable (fun z ↦
      ℓ (sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal z.1) z.2) P₀)
    (hMeasLossRed : ∀ n, Measurable (fun q : (Θ n × (Fin (nCal n) → EuclideanSpace ℝ ι)) ×
      (EuclideanSpace ℝ ι × ℝ) ↦
        ℓ (sobolCpiReducedPred j (mHatParam n q.1.1) (νHatParam n q.1.1) q.1.2 q.2.1) q.2.2))
    (hθ : ∀ n, Measurable (θHat n))
    (hMeas_mHat : ∀ n, Measurable (fun q : Θ n × EuclideanSpace ℝ ι ↦ mHatParam n q.1 q.2))
    (hMeas_νHat : ∀ n, Measurable (fun q : Θ n × EuclideanSpace ℝ {l : ι // l ≠ j} ↦
      νHatParam n q.1 q.2))
    (hCalMeas : ∀ n k, Measurable (XCal n k))
    (hCalLaw : ∀ n k, HasLaw (XCal n k) (P₀.map Prod.fst) (P n))
    (hCalIndep : ∀ n, iIndepFun (XCal n) (P n))
    (hθCalIndep : ∀ n, IndepFun (θHat n) (fun ω k ↦ XCal n k ω) (P n))
    (hZMeas : ∀ n i, Measurable (ZTest n i)) (hZLaw : ∀ n i, HasLaw (ZTest n i) P₀ (P n))
    (hZIndep : ∀ n, iIndepFun (ZTest n) (P n))
    (hCross : ∀ n, IndepFun (fun ω ↦ (θHat n ω, fun k ↦ XCal n k ω)) (fun ω i ↦ ZTest n i ω) (P n))
    (hνDiffL2 : ∀ n θ, MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦
      νHatParam n θ (dropCoord j z.1) - ν (dropCoord j z.1)) 2 P₀)
    (hmCpiL2 : ∀ n θ, MemLp (fun p : (EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι ↦
      mHatParam n θ (cpiSample j (νHatParam n θ) p.1.1 p.2) -
        m (cpiSample j (νHatParam n θ) p.1.1 p.2)) 2 (P₀.prod (P₀.map Prod.fst)))
    (hmCpiRate : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) *
      √(∫ p : (EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι,
        (mHatParam n (θHat n ω) (cpiSample j (νHatParam n (θHat n ω)) p.1.1 p.2) -
          m (cpiSample j (νHatParam n (θHat n ω)) p.1.1 p.2)) ^ 2
        ∂(P₀.prod (P₀.map Prod.fst)))})
      atTop (𝓝 0))
    (hA1Full : HasSecondOrderLossOptimality ℓ FFull P₀ (fun d ↦ l2PredDist P₀ d 0) m)
    (hB1 : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0) (fun n ω ↦ mHatParam n (θHat n ω)) m)
    (hB2Full : HasWeakInfluenceConsistency P ℓ P₀ (fun n ω ↦ mHatParam n (θHat n ω)) m)
    (hA1Red : HasSecondOrderLossOptimality ℓ FRed P₀ (fun d ↦ l2PredDist P₀ d 0)
      (fun x ↦ mMinus (dropCoord j x)))
    (hB2Red : HasWeakInfluenceConsistency P ℓ P₀ (fun n ω ↦ sobolCpiReducedPred j
      (mHatParam n (θHat n ω)) (νHatParam n (θHat n ω)) (fun k ↦ XCal n k ω))
      (fun x ↦ mMinus (dropCoord j x)))
    (hB3 : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0)
      (fun n ω x ↦ νHatParam n (θHat n ω) (dropCoord j x)) (fun x ↦ ν (dropCoord j x)))
    (hnCalRate : Tendsto (fun n : ℕ ↦ √(n : ℝ) / (nCal n : ℝ)) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ √(n : ℝ) *
      |sobolCpiEstimator j ℓ (mHatParam n (θHat n ω)) (νHatParam n (θHat n ω))
          (fun i ↦ (ZTest n i ω).1) (fun _ k ↦ XCal n k ω) (fun i ↦ (ZTest n i ω).2) -
        totalSobolIndex P₀ Prod.fst Prod.snd j ℓ m mMinus - (1 / (n : ℝ)) * ∑ i : Fin n,
          tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀ (ZTest n i ω)|})
      atTop (𝓝 0) :=
  sobolCpi_asymptotic_linearity_of_hB1Red P j hmF hRedF hIntFull₀ hMeasFull₀ hIntFullParam
    hMeasLossFull hIntRed₀ hMeasRed₀ hIntRedParam hMeasLossRed hθ hCalMeas hZMeas hZLaw hZIndep
    hCross hA1Full hB1 hB2Full hA1Red
    (hasQuarterRootRate_sobolCpiReducedPred P j hnCal hInn hResL2 hmLip hmMinusMeas hmL2 hmMinusEq
      hθ hMeas_mHat hMeas_νHat hCalMeas hCalLaw hCalIndep hθCalIndep hνDiffL2 hmCpiL2 hmCpiRate hB3
      hnCalRate)
    hB2Red

/-- Lipschitz `mHatParam` specialization of `sobolCpi_asymptotic_linearity`, deriving `hmCpiL2`
and `hmCpiRate` from `hmHatLip`, `hmLip`, `hB1`, and `hB3`. -/
theorem sobolCpi_asymptotic_linearity_of_lipschitzWith {ι : Type*} [Fintype ι] {Ω Θ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] {P₀ : Measure (EuclideanSpace ℝ ι × ℝ)}
    [IsProbabilityMeasure P₀] (j : ι) {ℓ : ℝ → ℝ → ℝ}
    {FFull FRed : Set (EuclideanSpace ℝ ι → ℝ)} {nCal : ℕ → ℕ} (hnCal : ∀ n, 1 ≤ nCal n)
    {θHat : ∀ n, Ω n → Θ n} {mHatParam : ∀ n, Θ n → EuclideanSpace ℝ ι → ℝ}
    {νHatParam : ∀ n, Θ n → EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {XCal : ∀ n, Fin (nCal n) → Ω n → EuclideanSpace ℝ ι}
    {ZTest : ∀ n, Fin n → Ω n → EuclideanSpace ℝ ι × ℝ} {m : EuclideanSpace ℝ ι → ℝ}
    {mMinus ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {K K' : ℝ≥0}
    (hInn : HasAdditiveInnovation P₀ Prod.fst j ν)
    (hResL2 : MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j - ν (dropCoord j z.1)) 2 P₀)
    (hmLip : LipschitzWith K m) (hmHatLip : ∀ n θ, LipschitzWith K' (mHatParam n θ))
    (hmMinusMeas : Measurable mMinus) (hmL2 : MemLp (fun z ↦ m z.1) 2 P₀)
    (hmMinusEq : P₀[fun z ↦ m z.1 |
      MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1) inferInstance] =ᵐ[P₀]
      fun z ↦ mMinus (dropCoord j z.1))
    (hmF : ∀ n θ, mHatParam n θ ∈ FFull)
    (hRedF : ∀ n θ (xCal : Fin (nCal n) → EuclideanSpace ℝ ι),
      sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal ∈ FRed)
    (hIntFull₀ : Integrable (fun z ↦ ℓ (m z.1) z.2) P₀)
    (hMeasFull₀ : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ ℓ (m z.1) z.2))
    (hIntFullParam : ∀ n θ, Integrable (fun z ↦ ℓ (mHatParam n θ z.1) z.2) P₀)
    (hMeasLossFull : ∀ n, Measurable (fun q : Θ n × (EuclideanSpace ℝ ι × ℝ) ↦
      ℓ (mHatParam n q.1 q.2.1) q.2.2))
    (hIntRed₀ : Integrable (fun z ↦ ℓ (mMinus (dropCoord j z.1)) z.2) P₀)
    (hMeasRed₀ : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ ℓ (mMinus (dropCoord j z.1)) z.2))
    (hIntRedParam : ∀ n θ (xCal : Fin (nCal n) → EuclideanSpace ℝ ι), Integrable (fun z ↦
      ℓ (sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal z.1) z.2) P₀)
    (hMeasLossRed : ∀ n, Measurable (fun q : (Θ n × (Fin (nCal n) → EuclideanSpace ℝ ι)) ×
      (EuclideanSpace ℝ ι × ℝ) ↦
        ℓ (sobolCpiReducedPred j (mHatParam n q.1.1) (νHatParam n q.1.1) q.1.2 q.2.1) q.2.2))
    (hθ : ∀ n, Measurable (θHat n))
    (hMeas_mHat : ∀ n, Measurable (fun q : Θ n × EuclideanSpace ℝ ι ↦ mHatParam n q.1 q.2))
    (hMeas_νHat : ∀ n, Measurable (fun q : Θ n × EuclideanSpace ℝ {l : ι // l ≠ j} ↦
      νHatParam n q.1 q.2))
    (hCalMeas : ∀ n k, Measurable (XCal n k))
    (hCalLaw : ∀ n k, HasLaw (XCal n k) (P₀.map Prod.fst) (P n))
    (hCalIndep : ∀ n, iIndepFun (XCal n) (P n))
    (hθCalIndep : ∀ n, IndepFun (θHat n) (fun ω k ↦ XCal n k ω) (P n))
    (hZMeas : ∀ n i, Measurable (ZTest n i)) (hZLaw : ∀ n i, HasLaw (ZTest n i) P₀ (P n))
    (hZIndep : ∀ n, iIndepFun (ZTest n) (P n))
    (hCross : ∀ n, IndepFun (fun ω ↦ (θHat n ω, fun k ↦ XCal n k ω)) (fun ω i ↦ ZTest n i ω) (P n))
    (hνDiffL2 : ∀ n θ, MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦
      νHatParam n θ (dropCoord j z.1) - ν (dropCoord j z.1)) 2 P₀)
    (hmDiffL2 : ∀ n θ, MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦ mHatParam n θ z.1 - m z.1) 2 P₀)
    (hA1Full : HasSecondOrderLossOptimality ℓ FFull P₀ (fun d ↦ l2PredDist P₀ d 0) m)
    (hB1 : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0) (fun n ω ↦ mHatParam n (θHat n ω)) m)
    (hB2Full : HasWeakInfluenceConsistency P ℓ P₀ (fun n ω ↦ mHatParam n (θHat n ω)) m)
    (hA1Red : HasSecondOrderLossOptimality ℓ FRed P₀ (fun d ↦ l2PredDist P₀ d 0)
      (fun x ↦ mMinus (dropCoord j x)))
    (hB2Red : HasWeakInfluenceConsistency P ℓ P₀ (fun n ω ↦ sobolCpiReducedPred j
      (mHatParam n (θHat n ω)) (νHatParam n (θHat n ω)) (fun k ↦ XCal n k ω))
      (fun x ↦ mMinus (dropCoord j x)))
    (hB3 : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0)
      (fun n ω x ↦ νHatParam n (θHat n ω) (dropCoord j x)) (fun x ↦ ν (dropCoord j x)))
    (hnCalRate : Tendsto (fun n : ℕ ↦ √(n : ℝ) / (nCal n : ℝ)) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ √(n : ℝ) *
      |sobolCpiEstimator j ℓ (mHatParam n (θHat n ω)) (νHatParam n (θHat n ω))
          (fun i ↦ (ZTest n i ω).1) (fun _ k ↦ XCal n k ω) (fun i ↦ (ZTest n i ω).2) -
        totalSobolIndex P₀ Prod.fst Prod.snd j ℓ m mMinus - (1 / (n : ℝ)) * ∑ i : Fin n,
          tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀ (ZTest n i ω)|})
      atTop (𝓝 0) :=
  sobolCpi_asymptotic_linearity_of_hB1Red P j hmF hRedF hIntFull₀ hMeasFull₀ hIntFullParam
    hMeasLossFull hIntRed₀ hMeasRed₀ hIntRedParam hMeasLossRed hθ hCalMeas hZMeas hZLaw hZIndep
    hCross hA1Full hB1 hB2Full hA1Red
    (hasQuarterRootRate_sobolCpiReducedPred_of_lipschitzWith P j hnCal hInn hResL2 hmLip hmHatLip
      hmMinusMeas hmL2 hmMinusEq hθ hMeas_mHat hMeas_νHat hCalMeas hCalLaw hCalIndep hθCalIndep
      hνDiffL2 hmDiffL2 hB1 hB3 hnCalRate)
    hB2Red
end AsymptoticLinearity

section GaussianLimit
private lemma integral_comp_measurePreserving_real {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  rw [← integral_map hf.measurable.aemeasurable (hf.map_eq ▸ hg), hf.map_eq]
/-- Asymptotic Gaussian limit law of `√(n + 1) * (psiHat (n + 1) - totalSobolIndex)` with
asymptotic variance `∫ z, tsiInfluenceFunction ℓ m (mMinus ∘ dropCoord j) P₀ z ^ 2 ∂P₀`. -/
theorem sobolCpi_tendstoInDistribution_gaussian {ι : Type*} [Finite ι] {Ω : ℕ → Type*} {Ω' : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω'] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (P' : Measure Ω') [IsProbabilityMeasure P']
    {P₀ : Measure (EuclideanSpace ℝ ι × ℝ)} [IsProbabilityMeasure P₀] (j : ι) {ℓ : ℝ → ℝ → ℝ}
    {psiHat : ∀ n, Ω n → ℝ} {ZTest : ∀ n, Fin n → Ω n → EuclideanSpace ℝ ι × ℝ}
    {m : EuclideanSpace ℝ ι → ℝ} {mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {G : Ω' → ℝ}
    (hIntFull₀ : Integrable (fun z ↦ ℓ (m z.1) z.2) P₀)
    (hMeasFull₀ : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ ℓ (m z.1) z.2))
    (hIntRed₀ : Integrable (fun z ↦ ℓ (mMinus (dropCoord j z.1)) z.2) P₀)
    (hMeasRed₀ : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ ℓ (mMinus (dropCoord j z.1)) z.2))
    (hEstMeas : ∀ n, AEMeasurable (psiHat n) (P n)) (hZMeas : ∀ n i, Measurable (ZTest n i))
    (hZLaw : ∀ n i, HasLaw (ZTest n i) P₀ (P n)) (hZIndep : ∀ n, iIndepFun (ZTest n) (P n))
    (hPhiL2 : MemLp (tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀) 2 P₀)
    (hG : HasLaw G (gaussianReal 0 ⟨∫ z, tsiInfluenceFunction ℓ m
      (fun x ↦ mMinus (dropCoord j x)) P₀ z ^ 2 ∂P₀, integral_nonneg fun _ ↦ sq_nonneg _⟩) P')
    (hLin : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ √(n : ℝ) *
      |psiHat n ω - totalSobolIndex P₀ Prod.fst Prod.snd j ℓ m mMinus - (1 / (n : ℝ)) * ∑ i : Fin n,
        tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀ (ZTest n i ω)|})
      atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ √((n + 1 : ℕ) : ℝ) *
      (psiHat (n + 1) ω - totalSobolIndex P₀ Prod.fst Prod.snd j ℓ m mMinus))
      atTop G (fun n ↦ P (n + 1)) P' := by
  let _ := Fintype.ofFinite ι; let E := EuclideanSpace ℝ ι
  let φ : E × ℝ → ℝ := tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀
  have hφEq : φ = fun z ↦ (ℓ (mMinus (dropCoord j z.1)) z.2 - ℓ (m z.1) z.2) -
      (expectedLoss ℓ (fun x ↦ mMinus (dropCoord j x)) P₀ - expectedLoss ℓ m P₀) :=
    funext fun z ↦
      tsiInfluenceFunction_eq ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀ z hIntRed₀ hIntFull₀
  have hφMeas : Measurable φ := by rw [hφEq]; exact (hMeasRed₀.sub hMeasFull₀).sub measurable_const
  let P_inf := Measure.infinitePi (fun _ : ℕ ↦ P₀); let ξ : ℕ → (ℕ → E × ℝ) → ℝ := fun k w ↦ φ (w k)
  have hmp0 : MeasurePreserving (Function.eval 0) P_inf P₀ :=
    ⟨measurable_pi_apply 0, Measure.infinitePi_map_eval _ 0⟩
  have hξ0Mean : P_inf[ξ 0] = 0 := (integral_comp_measurePreserving_real hmp0
    hφMeas.aestronglyMeasurable).trans
      (integral_tsiInfluenceFunction_eq_zero ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀
        hIntRed₀ hIntFull₀)
  have hξ0Var : Var[ξ 0; P_inf].toNNReal =
      ⟨∫ z, φ z ^ 2 ∂P₀, integral_nonneg fun _ ↦ sq_nonneg _⟩ := by
    ext; rw [Real.coe_toNNReal _ (variance_nonneg _ _)]; change Var[ξ 0; P_inf] = ∫ z, φ z ^ 2 ∂P₀
    rw [show Var[ξ 0; P_inf] = ∫ x, (ξ 0 x) ^ 2 ∂P_inf from
        variance_of_integral_eq_zero (hφMeas.comp (measurable_pi_apply 0)).aemeasurable hξ0Mean]
    exact integral_comp_measurePreserving_real (g := fun z ↦ φ z ^ 2) hmp0
      (hφMeas.pow_const 2).aestronglyMeasurable
  have hCLT := tendstoInDistribution_inv_sqrt_mul_sum_sub (hξ0Var.symm ▸ hG)
    (hPhiL2.comp_measurePreserving hmp0) (iIndepFun_infinitePi fun _ ↦ hφMeas) fun k ↦
      ⟨(hφMeas.comp (measurable_pi_apply k)).aemeasurable,
        (hφMeas.comp (measurable_pi_apply 0)).aemeasurable, by
        change Measure.map (φ ∘ Function.eval k) P_inf = Measure.map (φ ∘ Function.eval 0) P_inf
        rw [← Measure.map_map hφMeas (measurable_pi_apply k), ← Measure.map_map hφMeas
          (measurable_pi_apply 0), Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  let STest : ∀ n, Ω (n + 1) → ℝ := fun n ω ↦ √((n + 1 : ℕ) : ℝ) *
    ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), φ (ZTest (n + 1) i ω))
  have hSTestCLT : TendstoInDistribution STest atTop G (fun n ↦ P (n + 1)) P' := by
    refine ⟨fun n ↦ (measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ hφMeas.comp (hZMeas (n + 1) i)))).aemeasurable,
      hG.aemeasurable, (hCLT.tendsto.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ Subtype.ext ?_⟩
    let F : (Fin (n + 1) → E × ℝ) → ℝ := fun v ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i, φ (v i)
    have hFM : Measurable F :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hφMeas.comp (measurable_pi_apply i))
    have h1 : P_inf.map (fun w ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ *
        (∑ k ∈ Finset.range (n + 1), ξ k w - ((n + 1 : ℕ) : ℝ) * P_inf[ξ 0])) =
        (Measure.infinitePi fun _ : Fin (n + 1) ↦ P₀).map F := by
      rw [show (fun w : ℕ → E × ℝ ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ *
          (∑ k ∈ Finset.range (n + 1), ξ k w - ((n + 1 : ℕ) : ℝ) * P_inf[ξ 0])) =
          F ∘ fun w (i : Fin (n + 1)) ↦ w i.1 by
        ext w; simp only [Function.comp_apply, F, ξ, hξ0Mean, mul_zero, sub_zero,
          Fin.sum_univ_eq_sum_range (fun k ↦ φ (w k)) (n + 1)],
        ← Measure.map_map hFM (by fun_prop),
        Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective]
    have h2 : (P (n + 1)).map (STest n) = (Measure.infinitePi fun _ : Fin (n + 1) ↦ P₀).map F := by
      have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hsr : √((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
      rw [show STest n = F ∘ fun ω i ↦ ZTest (n + 1) i ω by
          ext ω; dsimp [STest, F]; rw [← mul_assoc]; congr 1
          field_simp [hsr, hn0.ne']; exact Real.sq_sqrt hn0.le,
        ← Measure.map_map hFM (measurable_pi_iff.2 (hZMeas (n + 1))),
        ((hZIndep (n + 1)).hasLaw_infinitePi (hZLaw (n + 1))
          (measurable_pi_iff.2 (hZMeas (n + 1))).aemeasurable).map_eq]
    exact h1.trans h2.symm
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hSTestCLT
    (fun n ↦ (hEstMeas (n + 1) |>.sub_const _).const_mul _) fun ε hε ↦
    ((hLin ε hε).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  suffices {ω | ε ≤ √((n + 1 : ℕ) : ℝ) * |psiHat (n + 1) ω -
      totalSobolIndex P₀ Prod.fst Prod.snd j ℓ m mMinus - (1 / ((n + 1 : ℕ) : ℝ)) *
        ∑ i : Fin (n + 1), φ (ZTest (n + 1) i ω)|} =
    {ω | ε ≤ dist (√((n + 1 : ℕ) : ℝ) *
      (psiHat (n + 1) ω - totalSobolIndex P₀ Prod.fst Prod.snd j ℓ m mMinus)) (STest n ω)} by
    rw [this]
  ext ω; change _ ↔ ε ≤ dist _ (STest n ω)
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; rfl

/-- Full nonparametric efficiency theorem: under regularity A1–A4 on
`(FFull, FRed, M)`, convergence rates B1–B3, `L²` calibration consistency `hmCpiRate`, Lipschitz
`m`, and `√n / nCal(n) → 0`, `totalSobolIndex` has pathwise derivative `∫ φ dQ` along submodels,
`sobolCpiEstimator` is asymptotically linear with influence function `φ`, and
`√(n + 1) * (sobolCpiEstimator - totalSobolIndex)` converges in distribution to `N(0, ∫ φ² dP₀)`.
-/
theorem sobolCpi_nonparametric_efficiency {ι : Type*} [Fintype ι] {Ω Θ : ℕ → Type*} {Ω' : Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)] [MeasurableSpace Ω']
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (P' : Measure Ω')
    [IsProbabilityMeasure P'] {P₀ : Measure (EuclideanSpace ℝ ι × ℝ)} [IsProbabilityMeasure P₀]
    (j : ι) {ℓ : ℝ → ℝ → ℝ} {FFull FRed : Set (EuclideanSpace ℝ ι → ℝ)}
    {M : Set (Measure (EuclideanSpace ℝ ι × ℝ))} {nCal : ℕ → ℕ} (hnCal : ∀ n, 1 ≤ nCal n)
    {θHat : ∀ n, Ω n → Θ n} {mHatParam : ∀ n, Θ n → EuclideanSpace ℝ ι → ℝ}
    {νHatParam : ∀ n, Θ n → EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {XCal : ∀ n, Fin (nCal n) → Ω n → EuclideanSpace ℝ ι}
    {ZTest : ∀ n, Fin n → Ω n → EuclideanSpace ℝ ι × ℝ} {m : EuclideanSpace ℝ ι → ℝ}
    {mMinus ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {G : Ω' → ℝ} {K : ℝ≥0}
    (hP₀M : P₀ ∈ M) (hInn : HasAdditiveInnovation P₀ Prod.fst j ν)
    (hResL2 : MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j - ν (dropCoord j z.1)) 2 P₀)
    (hmLip : LipschitzWith K m)
    (hmMinusMeas : Measurable mMinus) (hmL2 : MemLp (fun z ↦ m z.1) 2 P₀)
    (hmMinusEq : P₀[fun z ↦ m z.1 |
      MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1) inferInstance] =ᵐ[P₀]
      fun z ↦ mMinus (dropCoord j z.1))
    (hmF₀ : m ∈ FFull) (hmMinusF₀ : (fun x ↦ mMinus (dropCoord j x)) ∈ FRed)
    (hmF : ∀ n θ, mHatParam n θ ∈ FFull)
    (hRedF : ∀ n θ (xCal : Fin (nCal n) → EuclideanSpace ℝ ι),
      sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal ∈ FRed)
    (hIntFull₀ : Integrable (fun z ↦ ℓ (m z.1) z.2) P₀)
    (hMeasFull₀ : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ ℓ (m z.1) z.2))
    (hIntFullParam : ∀ n θ, Integrable (fun z ↦ ℓ (mHatParam n θ z.1) z.2) P₀)
    (hMeasLossFull : ∀ n, Measurable (fun q : Θ n × (EuclideanSpace ℝ ι × ℝ) ↦
      ℓ (mHatParam n q.1 q.2.1) q.2.2))
    (hIntRed₀ : Integrable (fun z ↦ ℓ (mMinus (dropCoord j z.1)) z.2) P₀)
    (hMeasRed₀ : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ ℓ (mMinus (dropCoord j z.1)) z.2))
    (hIntRedParam : ∀ n θ (xCal : Fin (nCal n) → EuclideanSpace ℝ ι), Integrable (fun z ↦
      ℓ (sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal z.1) z.2) P₀)
    (hMeasLossRed : ∀ n, Measurable (fun q : (Θ n × (Fin (nCal n) → EuclideanSpace ℝ ι)) ×
      (EuclideanSpace ℝ ι × ℝ) ↦
        ℓ (sobolCpiReducedPred j (mHatParam n q.1.1) (νHatParam n q.1.1) q.1.2 q.2.1) q.2.2))
    (hEstMeas : ∀ n, AEMeasurable (fun ω ↦ sobolCpiEstimator j ℓ (mHatParam n (θHat n ω))
      (νHatParam n (θHat n ω)) (fun i ↦ (ZTest n i ω).1) (fun _ k ↦ XCal n k ω)
      (fun i ↦ (ZTest n i ω).2)) (P n))
    (hθ : ∀ n, Measurable (θHat n))
    (hMeas_mHat : ∀ n, Measurable (fun q : Θ n × EuclideanSpace ℝ ι ↦ mHatParam n q.1 q.2))
    (hMeas_νHat : ∀ n, Measurable (fun q : Θ n × EuclideanSpace ℝ {l : ι // l ≠ j} ↦
      νHatParam n q.1 q.2))
    (hCalMeas : ∀ n k, Measurable (XCal n k))
    (hCalLaw : ∀ n k, HasLaw (XCal n k) (P₀.map Prod.fst) (P n))
    (hCalIndep : ∀ n, iIndepFun (XCal n) (P n))
    (hθCalIndep : ∀ n, IndepFun (θHat n) (fun ω k ↦ XCal n k ω) (P n))
    (hZMeas : ∀ n i, Measurable (ZTest n i)) (hZLaw : ∀ n i, HasLaw (ZTest n i) P₀ (P n))
    (hZIndep : ∀ n, iIndepFun (ZTest n) (P n))
    (hCross : ∀ n, IndepFun (fun ω ↦ (θHat n ω, fun k ↦ XCal n k ω)) (fun ω i ↦ ZTest n i ω) (P n))
    (hνDiffL2 : ∀ n θ, MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦
      νHatParam n θ (dropCoord j z.1) - ν (dropCoord j z.1)) 2 P₀)
    (hmCpiL2 : ∀ n θ, MemLp (fun p : (EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι ↦
      mHatParam n θ (cpiSample j (νHatParam n θ) p.1.1 p.2) -
        m (cpiSample j (νHatParam n θ) p.1.1 p.2)) 2 (P₀.prod (P₀.map Prod.fst)))
    (hmCpiRate : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) *
      √(∫ p : (EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι,
        (mHatParam n (θHat n ω) (cpiSample j (νHatParam n (θHat n ω)) p.1.1 p.2) -
          m (cpiSample j (νHatParam n (θHat n ω)) p.1.1 p.2)) ^ 2
        ∂(P₀.prod (P₀.map Prod.fst)))})
      atTop (𝓝 0))
    (hA1Full : HasSecondOrderLossOptimality ℓ FFull P₀ (fun d ↦ l2PredDist P₀ d 0) m)
    (hA2Full : HasUniformLossGateauxDiff ℓ FFull M P₀ (fun d ↦ l2PredDist P₀ d 0) m)
    (hA3Full : HasLipschitzRiskMinimizer ℓ FFull M P₀ (fun d ↦ l2PredDist P₀ d 0) m)
    (hA4Full : HasContinuousLossGateauxDeriv ℓ FFull M P₀ (fun d ↦ l2PredDist P₀ d 0) m)
    (hA1Red : HasSecondOrderLossOptimality ℓ FRed P₀ (fun d ↦ l2PredDist P₀ d 0)
      (fun x ↦ mMinus (dropCoord j x)))
    (hA2Red : HasUniformLossGateauxDiff ℓ FRed M P₀ (fun d ↦ l2PredDist P₀ d 0)
      (fun x ↦ mMinus (dropCoord j x)))
    (hA3Red : HasLipschitzRiskMinimizer ℓ FRed M P₀ (fun d ↦ l2PredDist P₀ d 0)
      (fun x ↦ mMinus (dropCoord j x)))
    (hA4Red : HasContinuousLossGateauxDeriv ℓ FRed M P₀ (fun d ↦ l2PredDist P₀ d 0)
      (fun x ↦ mMinus (dropCoord j x)))
    (hB1 : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0) (fun n ω ↦ mHatParam n (θHat n ω)) m)
    (hB2Full : HasWeakInfluenceConsistency P ℓ P₀ (fun n ω ↦ mHatParam n (θHat n ω)) m)
    (hB2Red : HasWeakInfluenceConsistency P ℓ P₀ (fun n ω ↦ sobolCpiReducedPred j
      (mHatParam n (θHat n ω)) (νHatParam n (θHat n ω)) (fun k ↦ XCal n k ω))
      (fun x ↦ mMinus (dropCoord j x)))
    (hB3 : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0)
      (fun n ω x ↦ νHatParam n (θHat n ω) (dropCoord j x)) (fun x ↦ ν (dropCoord j x)))
    (hnCalRate : Tendsto (fun n : ℕ ↦ √(n : ℝ) / (nCal n : ℝ)) atTop (𝓝 0))
    (hPhiL2 : MemLp (tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀) 2 P₀)
    (hG : HasLaw G (gaussianReal 0 ⟨∫ z, tsiInfluenceFunction ℓ m
      (fun x ↦ mMinus (dropCoord j x)) P₀ z ^ 2 ∂P₀, integral_nonneg fun _ ↦ sq_nonneg _⟩) P') :
    (∀ Q ∈ M, ∀ [IsProbabilityMeasure Q], Integrable (fun z ↦ ℓ (m z.1) z.2) Q →
      Integrable (fun z ↦ ℓ (mMinus (dropCoord j z.1)) z.2) Q →
      ∃ mStar mRedStar : ℝ → EuclideanSpace ℝ ι → ℝ, ∃ η > 0,
        (∀ ε ∈ Set.Icc (0 : ℝ) (min η 1), mStar ε ∈ FFull ∧ mRedStar ε ∈ FRed ∧
          (∀ f ∈ FFull,
            expectedLoss ℓ (mStar ε) (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q) ≤
              expectedLoss ℓ f (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q)) ∧
          (∀ f ∈ FRed,
            expectedLoss ℓ (mRedStar ε) (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q) ≤
              expectedLoss ℓ f (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q))) ∧
        HasDerivWithinAt (fun ε : ℝ ↦
          expectedLoss ℓ (mRedStar ε) (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q) -
            expectedLoss ℓ (mStar ε) (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q))
          (∫ z, tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀ z ∂Q)
          (Set.Icc 0 1) 0) ∧
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ √(n : ℝ) *
      |sobolCpiEstimator j ℓ (mHatParam n (θHat n ω)) (νHatParam n (θHat n ω))
          (fun i ↦ (ZTest n i ω).1) (fun _ k ↦ XCal n k ω) (fun i ↦ (ZTest n i ω).2) -
        totalSobolIndex P₀ Prod.fst Prod.snd j ℓ m mMinus - (1 / (n : ℝ)) * ∑ i : Fin n,
          tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀ (ZTest n i ω)|})
      atTop (𝓝 0)) ∧
    TendstoInDistribution (fun n ω ↦ √((n + 1 : ℕ) : ℝ) *
      (sobolCpiEstimator j ℓ (mHatParam (n + 1) (θHat (n + 1) ω))
        (νHatParam (n + 1) (θHat (n + 1) ω)) (fun i ↦ (ZTest (n + 1) i ω).1)
        (fun _ k ↦ XCal (n + 1) k ω) (fun i ↦ (ZTest (n + 1) i ω).2) -
        totalSobolIndex P₀ Prod.fst Prod.snd j ℓ m mMinus))
      atTop G (fun n ↦ P (n + 1)) P' := by
  have hLin := sobolCpi_asymptotic_linearity P j hnCal hInn hResL2 hmLip hmMinusMeas hmL2 hmMinusEq
    hmF hRedF hIntFull₀ hMeasFull₀ hIntFullParam hMeasLossFull hIntRed₀ hMeasRed₀ hIntRedParam
    hMeasLossRed hθ hMeas_mHat hMeas_νHat hCalMeas hCalLaw hCalIndep hθCalIndep hZMeas hZLaw hZIndep
    hCross hνDiffL2 hmCpiL2 hmCpiRate hA1Full hB1 hB2Full hA1Red hB2Red hB3 hnCalRate
  exact ⟨fun Q hQM _ hIQ hIRQ ↦ hasDerivWithinAt_totalSobolIndex_submodel j
      (fun d ↦ l2PredDist P₀ d 0) (fun g ↦ l2PredDist_nonneg P₀ g 0) hmF₀ hmMinusF₀ hP₀M hQM
      hIntFull₀ hIQ hIntRed₀ hIRQ hA1Full hA2Full hA3Full hA4Full hA1Red hA2Red hA3Red hA4Red,
    hLin, sobolCpi_tendstoInDistribution_gaussian P P' j hIntFull₀ hMeasFull₀ hIntRed₀ hMeasRed₀
      hEstMeas hZMeas hZLaw hZIndep hPhiL2 hG hLin⟩

/-- Lipschitz `mHatParam` specialization of `sobolCpi_nonparametric_efficiency`. -/
theorem sobolCpi_nonparametric_efficiency_of_lipschitzWith {ι : Type*} [Fintype ι]
    {Ω Θ : ℕ → Type*} {Ω' : Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)] [MeasurableSpace Ω']
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (P' : Measure Ω')
    [IsProbabilityMeasure P'] {P₀ : Measure (EuclideanSpace ℝ ι × ℝ)} [IsProbabilityMeasure P₀]
    (j : ι) {ℓ : ℝ → ℝ → ℝ} {FFull FRed : Set (EuclideanSpace ℝ ι → ℝ)}
    {M : Set (Measure (EuclideanSpace ℝ ι × ℝ))} {nCal : ℕ → ℕ} (hnCal : ∀ n, 1 ≤ nCal n)
    {θHat : ∀ n, Ω n → Θ n} {mHatParam : ∀ n, Θ n → EuclideanSpace ℝ ι → ℝ}
    {νHatParam : ∀ n, Θ n → EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {XCal : ∀ n, Fin (nCal n) → Ω n → EuclideanSpace ℝ ι}
    {ZTest : ∀ n, Fin n → Ω n → EuclideanSpace ℝ ι × ℝ} {m : EuclideanSpace ℝ ι → ℝ}
    {mMinus ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {G : Ω' → ℝ} {K K' : ℝ≥0}
    (hP₀M : P₀ ∈ M) (hInn : HasAdditiveInnovation P₀ Prod.fst j ν)
    (hResL2 : MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j - ν (dropCoord j z.1)) 2 P₀)
    (hmLip : LipschitzWith K m) (hmHatLip : ∀ n θ, LipschitzWith K' (mHatParam n θ))
    (hmMinusMeas : Measurable mMinus) (hmL2 : MemLp (fun z ↦ m z.1) 2 P₀)
    (hmMinusEq : P₀[fun z ↦ m z.1 |
      MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1) inferInstance] =ᵐ[P₀]
      fun z ↦ mMinus (dropCoord j z.1))
    (hmF₀ : m ∈ FFull) (hmMinusF₀ : (fun x ↦ mMinus (dropCoord j x)) ∈ FRed)
    (hmF : ∀ n θ, mHatParam n θ ∈ FFull)
    (hRedF : ∀ n θ (xCal : Fin (nCal n) → EuclideanSpace ℝ ι),
      sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal ∈ FRed)
    (hIntFull₀ : Integrable (fun z ↦ ℓ (m z.1) z.2) P₀)
    (hMeasFull₀ : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ ℓ (m z.1) z.2))
    (hIntFullParam : ∀ n θ, Integrable (fun z ↦ ℓ (mHatParam n θ z.1) z.2) P₀)
    (hMeasLossFull : ∀ n, Measurable (fun q : Θ n × (EuclideanSpace ℝ ι × ℝ) ↦
      ℓ (mHatParam n q.1 q.2.1) q.2.2))
    (hIntRed₀ : Integrable (fun z ↦ ℓ (mMinus (dropCoord j z.1)) z.2) P₀)
    (hMeasRed₀ : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ ℓ (mMinus (dropCoord j z.1)) z.2))
    (hIntRedParam : ∀ n θ (xCal : Fin (nCal n) → EuclideanSpace ℝ ι), Integrable (fun z ↦
      ℓ (sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal z.1) z.2) P₀)
    (hMeasLossRed : ∀ n, Measurable (fun q : (Θ n × (Fin (nCal n) → EuclideanSpace ℝ ι)) ×
      (EuclideanSpace ℝ ι × ℝ) ↦
        ℓ (sobolCpiReducedPred j (mHatParam n q.1.1) (νHatParam n q.1.1) q.1.2 q.2.1) q.2.2))
    (hEstMeas : ∀ n, AEMeasurable (fun ω ↦ sobolCpiEstimator j ℓ (mHatParam n (θHat n ω))
      (νHatParam n (θHat n ω)) (fun i ↦ (ZTest n i ω).1) (fun _ k ↦ XCal n k ω)
      (fun i ↦ (ZTest n i ω).2)) (P n))
    (hθ : ∀ n, Measurable (θHat n))
    (hMeas_mHat : ∀ n, Measurable (fun q : Θ n × EuclideanSpace ℝ ι ↦ mHatParam n q.1 q.2))
    (hMeas_νHat : ∀ n, Measurable (fun q : Θ n × EuclideanSpace ℝ {l : ι // l ≠ j} ↦
      νHatParam n q.1 q.2))
    (hCalMeas : ∀ n k, Measurable (XCal n k))
    (hCalLaw : ∀ n k, HasLaw (XCal n k) (P₀.map Prod.fst) (P n))
    (hCalIndep : ∀ n, iIndepFun (XCal n) (P n))
    (hθCalIndep : ∀ n, IndepFun (θHat n) (fun ω k ↦ XCal n k ω) (P n))
    (hZMeas : ∀ n i, Measurable (ZTest n i)) (hZLaw : ∀ n i, HasLaw (ZTest n i) P₀ (P n))
    (hZIndep : ∀ n, iIndepFun (ZTest n) (P n))
    (hCross : ∀ n, IndepFun (fun ω ↦ (θHat n ω, fun k ↦ XCal n k ω)) (fun ω i ↦ ZTest n i ω) (P n))
    (hνDiffL2 : ∀ n θ, MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦
      νHatParam n θ (dropCoord j z.1) - ν (dropCoord j z.1)) 2 P₀)
    (hmDiffL2 : ∀ n θ, MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦ mHatParam n θ z.1 - m z.1) 2 P₀)
    (hA1Full : HasSecondOrderLossOptimality ℓ FFull P₀ (fun d ↦ l2PredDist P₀ d 0) m)
    (hA2Full : HasUniformLossGateauxDiff ℓ FFull M P₀ (fun d ↦ l2PredDist P₀ d 0) m)
    (hA3Full : HasLipschitzRiskMinimizer ℓ FFull M P₀ (fun d ↦ l2PredDist P₀ d 0) m)
    (hA4Full : HasContinuousLossGateauxDeriv ℓ FFull M P₀ (fun d ↦ l2PredDist P₀ d 0) m)
    (hA1Red : HasSecondOrderLossOptimality ℓ FRed P₀ (fun d ↦ l2PredDist P₀ d 0)
      (fun x ↦ mMinus (dropCoord j x)))
    (hA2Red : HasUniformLossGateauxDiff ℓ FRed M P₀ (fun d ↦ l2PredDist P₀ d 0)
      (fun x ↦ mMinus (dropCoord j x)))
    (hA3Red : HasLipschitzRiskMinimizer ℓ FRed M P₀ (fun d ↦ l2PredDist P₀ d 0)
      (fun x ↦ mMinus (dropCoord j x)))
    (hA4Red : HasContinuousLossGateauxDeriv ℓ FRed M P₀ (fun d ↦ l2PredDist P₀ d 0)
      (fun x ↦ mMinus (dropCoord j x)))
    (hB1 : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0) (fun n ω ↦ mHatParam n (θHat n ω)) m)
    (hB2Full : HasWeakInfluenceConsistency P ℓ P₀ (fun n ω ↦ mHatParam n (θHat n ω)) m)
    (hB2Red : HasWeakInfluenceConsistency P ℓ P₀ (fun n ω ↦ sobolCpiReducedPred j
      (mHatParam n (θHat n ω)) (νHatParam n (θHat n ω)) (fun k ↦ XCal n k ω))
      (fun x ↦ mMinus (dropCoord j x)))
    (hB3 : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0)
      (fun n ω x ↦ νHatParam n (θHat n ω) (dropCoord j x)) (fun x ↦ ν (dropCoord j x)))
    (hnCalRate : Tendsto (fun n : ℕ ↦ √(n : ℝ) / (nCal n : ℝ)) atTop (𝓝 0))
    (hPhiL2 : MemLp (tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀) 2 P₀)
    (hG : HasLaw G (gaussianReal 0 ⟨∫ z, tsiInfluenceFunction ℓ m
      (fun x ↦ mMinus (dropCoord j x)) P₀ z ^ 2 ∂P₀, integral_nonneg fun _ ↦ sq_nonneg _⟩) P') :
    (∀ Q ∈ M, ∀ [IsProbabilityMeasure Q], Integrable (fun z ↦ ℓ (m z.1) z.2) Q →
      Integrable (fun z ↦ ℓ (mMinus (dropCoord j z.1)) z.2) Q →
      ∃ mStar mRedStar : ℝ → EuclideanSpace ℝ ι → ℝ, ∃ η > 0,
        (∀ ε ∈ Set.Icc (0 : ℝ) (min η 1), mStar ε ∈ FFull ∧ mRedStar ε ∈ FRed ∧
          (∀ f ∈ FFull,
            expectedLoss ℓ (mStar ε) (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q) ≤
              expectedLoss ℓ f (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q)) ∧
          (∀ f ∈ FRed,
            expectedLoss ℓ (mRedStar ε) (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q) ≤
              expectedLoss ℓ f (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q))) ∧
        HasDerivWithinAt (fun ε : ℝ ↦
          expectedLoss ℓ (mRedStar ε) (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q) -
            expectedLoss ℓ (mStar ε) (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q))
          (∫ z, tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀ z ∂Q)
          (Set.Icc 0 1) 0) ∧
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ √(n : ℝ) *
      |sobolCpiEstimator j ℓ (mHatParam n (θHat n ω)) (νHatParam n (θHat n ω))
          (fun i ↦ (ZTest n i ω).1) (fun _ k ↦ XCal n k ω) (fun i ↦ (ZTest n i ω).2) -
        totalSobolIndex P₀ Prod.fst Prod.snd j ℓ m mMinus - (1 / (n : ℝ)) * ∑ i : Fin n,
          tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀ (ZTest n i ω)|})
      atTop (𝓝 0)) ∧
    TendstoInDistribution (fun n ω ↦ √((n + 1 : ℕ) : ℝ) *
      (sobolCpiEstimator j ℓ (mHatParam (n + 1) (θHat (n + 1) ω))
        (νHatParam (n + 1) (θHat (n + 1) ω)) (fun i ↦ (ZTest (n + 1) i ω).1)
        (fun _ k ↦ XCal (n + 1) k ω) (fun i ↦ (ZTest (n + 1) i ω).2) -
        totalSobolIndex P₀ Prod.fst Prod.snd j ℓ m mMinus))
      atTop G (fun n ↦ P (n + 1)) P' := by
  have hLin := sobolCpi_asymptotic_linearity_of_lipschitzWith P j hnCal hInn hResL2 hmLip hmHatLip
    hmMinusMeas hmL2 hmMinusEq hmF hRedF hIntFull₀ hMeasFull₀ hIntFullParam hMeasLossFull hIntRed₀
    hMeasRed₀ hIntRedParam hMeasLossRed hθ hMeas_mHat hMeas_νHat hCalMeas hCalLaw hCalIndep
    hθCalIndep hZMeas hZLaw hZIndep hCross hνDiffL2 hmDiffL2 hA1Full hB1 hB2Full hA1Red hB2Red hB3
    hnCalRate
  exact ⟨fun Q hQM _ hIQ hIRQ ↦ hasDerivWithinAt_totalSobolIndex_submodel j
      (fun d ↦ l2PredDist P₀ d 0) (fun g ↦ l2PredDist_nonneg P₀ g 0) hmF₀ hmMinusF₀ hP₀M hQM
      hIntFull₀ hIQ hIntRed₀ hIRQ hA1Full hA2Full hA3Full hA4Full hA1Red hA2Red hA3Red hA4Red,
    hLin, sobolCpi_tendstoInDistribution_gaussian P P' j hIntFull₀ hMeasFull₀ hIntRed₀ hMeasRed₀
      hEstMeas hZMeas hZLaw hZIndep hPhiL2 hG hLin⟩
end GaussianLimit

/-! ### 2. Quadratic-loss regularity on factoring `L²` and bounded-density classes -/

section QuadraticLossRegularity
/-- Nonparametric class of probability measures admitting a bounded measurable density over `P₀`. -/
def BoundedDensityClass {α : Type*} [MeasurableSpace α] (P₀ : Measure (α × ℝ)) :
    Set (Measure (α × ℝ)) :=
  {Q | IsProbabilityMeasure Q ∧ ∃ (w : α × ℝ → ℝ≥0) (B : ℝ≥0),
    Measurable w ∧ (∀ z, w z ≤ B) ∧ Q = P₀.withDensity (fun z ↦ (w z : ℝ≥0∞))}
/-- Class of measurable `L²(P₀)` predictors factoring measurably through `π : α → β`. -/
def FactoringL2Class {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₀ : Measure (α × ℝ)) (π : α → β) : Set (α → ℝ) :=
  {f | Measurable f ∧ MemLp (fun z ↦ f z.1) 2 P₀ ∧ ∃ g : β → ℝ, Measurable g ∧ f = g ∘ π}
/-- `P₀` belongs to `BoundedDensityClass P₀` for any probability measure `P₀`. -/
theorem mem_boundedDensityClass_self {α : Type*} [MeasurableSpace α] (P₀ : Measure (α × ℝ))
    [IsProbabilityMeasure P₀] : P₀ ∈ BoundedDensityClass P₀ :=
  ⟨inferInstance, fun _ ↦ 1, 1, measurable_const, fun _ ↦ le_rfl, by simp⟩
/-- Unified verification of all four regularity conditions for quadratic loss on
`FactoringL2Class P₀ π` and `BoundedDensityClass P₀`. -/
theorem quadraticLoss_regularity_of_condExp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P₀ : Measure (α × ℝ)} [IsProbabilityMeasure P₀] {π : α → β} (hπ : Measurable π) {f₀ : α → ℝ}
    (hf₀ : f₀ ∈ FactoringL2Class P₀ π) (hYL2 : MemLp Prod.snd 2 P₀)
    (hCE : P₀[Prod.snd | MeasurableSpace.comap (fun z : α × ℝ ↦ π z.1) inferInstance] =ᵐ[P₀]
      fun z ↦ f₀ z.1) :
    let sqL : ℝ → ℝ → ℝ := fun a b ↦ (a - b) ^ 2
    HasSecondOrderLossOptimality sqL (FactoringL2Class P₀ π) P₀ (fun d ↦ l2PredDist P₀ d 0) f₀ ∧
      HasUniformLossGateauxDiff sqL (FactoringL2Class P₀ π) (BoundedDensityClass P₀) P₀
        (fun d ↦ l2PredDist P₀ d 0) f₀ ∧
      HasLipschitzRiskMinimizer sqL (FactoringL2Class P₀ π) (BoundedDensityClass P₀) P₀
        (fun d ↦ l2PredDist P₀ d 0) f₀ ∧
      HasContinuousLossGateauxDeriv sqL (FactoringL2Class P₀ π) (BoundedDensityClass P₀) P₀
        (fun d ↦ l2PredDist P₀ d 0) f₀ := by
  intro sqL; let F := FactoringL2Class P₀ π; obtain ⟨g₀, hg₀M, hf₀_eq⟩ := hf₀.2.2
  have hA1 : HasSecondOrderLossOptimality sqL F P₀ (fun d ↦ l2PredDist P₀ d 0) f₀ := by
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun f hf _ ↦ ?_⟩
    obtain ⟨g, hgM, rfl⟩ := hf.2.2; subst hf₀_eq
    have horth := integral_sq_sub_eq_of_condExp hπ hg₀M hgM hf₀.2.1 hf.2.1 hYL2 hCE
    dsimp only; rw [l2PredDist_sub_zero, expectedLoss_def, expectedLoss_def]
    dsimp only [Function.comp_apply]
    rw [horth, show ∫ z, (g (π z.1) - g₀ (π z.1)) ^ 2 ∂P₀ = l2PredSqDist P₀ (g ∘ π) (g₀ ∘ π)
      from rfl, sq_l2PredDist, abs_of_nonneg (l2PredSqDist_nonneg _ _ _), one_mul]
  have hA2 : HasUniformLossGateauxDiff sqL F (BoundedDensityClass P₀) P₀
      (fun d ↦ l2PredDist P₀ d 0) f₀ := by
    refine hasUniformLossGateauxDiff_of_integrable sqL F (BoundedDensityClass P₀) P₀
      (fun d ↦ l2PredDist P₀ d 0) f₀ inferInstance (fun _ hQ ↦ have := hQ.1; inferInstance)
      zero_lt_one fun f hf _ ↦ ⟨?_, fun Q hQ ↦ ?_⟩
    · exact (hf.2.1.sub hYL2).integrable_sq
    · obtain ⟨_, w, B, hw, hwB, rfl⟩ := hQ
      rw [integrable_withDensity_iff_integrable_coe_smul hw]
      exact ((hf.2.1.sub hYL2).integrable_sq.const_mul (B : ℝ)).mono'
        (hw.coe_nnreal_real.aestronglyMeasurable.smul
          (hf.2.1.sub hYL2).integrable_sq.aestronglyMeasurable)
        (.of_forall fun z ↦ by
          rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
          change (w z : ℝ) * |(f z.1 - z.2) ^ 2| ≤ (B : ℝ) * (f z.1 - z.2) ^ 2
          rw [abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hwB z)) (sq_nonneg _))
  exact ⟨hA1, hA2,
    hasLipschitzRiskMinimizer_sq_withDensity_of_condExp hπ hf₀.2.1 hg₀M hf₀_eq
      (fun _ hf ↦ ⟨hf.2.1, hf.2.2⟩) (fun g hgM hMem ↦ ⟨hgM.comp hπ, hMem, g, hgM, rfl⟩)
      hYL2 hCE (fun _ hQ ↦ hQ.2),
    hasContinuousLossGateauxDeriv_sq_withDensity (fun _ hf ↦ hf.2.1) hf₀.2.1 hYL2 (fun _ hQ ↦ hQ.2)⟩
end QuadraticLossRegularity

/-! ### 3. Fixed-`nCal` counterexample and joint bivariate Gaussian witness -/

section BivariateGaussianCounterexampleAndWitness

private noncomputable abbrev bgE : Type := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev bgRedE : Type := EuclideanSpace ℝ {l : Fin 2 // l ≠ 0}
private noncomputable abbrev bgBeta : bgE := !₂[2, 1]
private noncomputable abbrev bgMap (p : bgE × ℝ) : bgE × ℝ := (p.1, ⟪p.1, bgBeta⟫ + p.2)
private noncomputable abbrev bgJoint : Measure (bgE × ℝ) := bivariateGaussianMeasure.map bgMap
private noncomputable abbrev bgM (x : bgE) : ℝ := ⟪x, bgBeta⟫
private noncomputable abbrev bgMMinus (u : bgRedE) : ℝ := 2 * u ⟨1, by decide⟩
private noncomputable abbrev bgNu : bgRedE → ℝ := gaussianCoordRegMean 0 0 bivariateGaussianCov
private abbrev sqLoss (a b : ℝ) : ℝ := (a - b) ^ 2
private noncomputable abbrev bgTSI : ℝ :=
  totalSobolIndex bgJoint Prod.fst Prod.snd 0 sqLoss bgM bgMMinus
private noncomputable abbrev bgIF : bgE × ℝ → ℝ :=
  tsiInfluenceFunction sqLoss bgM (fun x ↦ bgMMinus (dropCoord 0 x)) bgJoint
private abbrev HasQuadReg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₀ : Measure (α × ℝ)) (π : α → β) (f₀ : α → ℝ) : Prop :=
  HasSecondOrderLossOptimality sqLoss (FactoringL2Class P₀ π) P₀ (fun d ↦ l2PredDist P₀ d 0) f₀ ∧
    HasUniformLossGateauxDiff sqLoss (FactoringL2Class P₀ π) (BoundedDensityClass P₀) P₀
      (fun d ↦ l2PredDist P₀ d 0) f₀ ∧
    HasLipschitzRiskMinimizer sqLoss (FactoringL2Class P₀ π) (BoundedDensityClass P₀) P₀
      (fun d ↦ l2PredDist P₀ d 0) f₀ ∧
    HasContinuousLossGateauxDeriv sqLoss (FactoringL2Class P₀ π) (BoundedDensityClass P₀) P₀
      (fun d ↦ l2PredDist P₀ d 0) f₀

private lemma bgNu_eq (u : bgRedE) : bgNu u = (1 / 2) * u ⟨1, by decide⟩ := by
  have heq1 : ∀ v : {l : Fin 2 // l ≠ 0}, v = ⟨1, by decide⟩
    | ⟨0, hv⟩ => (hv rfl).elim | ⟨1, _⟩ => rfl
  have hsub : (bivariateGaussianCov.submatrix Subtype.val Subtype.val :
      Matrix {l : Fin 2 // l ≠ 0} {l : Fin 2 // l ≠ 0} ℝ) = 1 := by
    ext v w; rw [heq1 v, heq1 w]; simp [bivariateGaussianCov_apply]
  rw [bgNu, gaussianCoordRegMean_zero_eq_dotProduct]
  simp only [dotProduct, show (Finset.univ : Finset {l : Fin 2 // l ≠ 0}) = {⟨1, by decide⟩} by
      ext v; simp [heq1 v], Finset.sum_singleton,
    gaussianCoordRegSlope_of_posDef 0 (hsub ▸ Matrix.PosDef.one), hsub, inv_one,
    Matrix.one_apply_eq, bivariateGaussianCov_apply, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
  ring
private lemma bgM_eq (x : bgE) : bgM x = 2 * x 0 + x 1 := by
  rw [bgM, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  simp
private lemma bgM_sub_bgMMinus (x : bgE) :
    bgM x - bgMMinus (dropCoord 0 x) = 2 * (x 0 - bgNu (dropCoord 0 x)) := by
  rw [bgM_eq, bgMMinus, bgNu_eq]; simp; ring
private lemma bgM_lip : LipschitzWith 3 bgM := LipschitzWith.of_dist_le_mul fun x y ↦ by
  have h0 : |x 0 - y 0| ≤ dist x y := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have h1 : |x 1 - y 1| ≤ dist x y := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  rw [Real.dist_eq, bgM_eq, bgM_eq,
    show 2 * x 0 + x 1 - (2 * y 0 + y 1) = 2 * (x 0 - y 0) + (x 1 - y 1) by ring]
  have habs := (abs_add_le (2 * (x 0 - y 0)) (x 1 - y 1)).trans_eq
    (by rw [abs_mul, abs_of_pos (a := (2 : ℝ)) zero_lt_two])
  push_cast; linarith
private lemma measurable_bgMap : Measurable bgMap :=
  measurable_fst.prodMk ((bgM_lip.continuous.measurable.comp measurable_fst).add measurable_snd)
private lemma hasQuarterRootRate_const {α : Type*} [MeasurableSpace α] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) {P₀ : Measure (α × ℝ)}
    {f : ℕ → α → ℝ} {f₀ : α → ℝ}
    (hRate :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 4 : ℝ)) * l2PredDist P₀ (f n) f₀) atTop (𝓝 0)) :
    HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0) (fun n _ ↦ f n) f₀ := by
  intro ε hε; refine tendsto_const_nhds.congr' ?_
  filter_upwards [hRate.eventually (gt_mem_nhds hε)] with n hn
  have hEmpty : {ω : Ω n | ε ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) *
      l2PredDist P₀ (fun x ↦ f n x - f₀ x) 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ by
      rw [l2PredDist_sub_zero] at h; exact not_lt_of_ge h hn
  rw [hEmpty, measureReal_empty]
private lemma isProb_bivariateGaussianMeasure : IsProbabilityMeasure bivariateGaussianMeasure :=
  ⟨by rw [← Set.preimage_univ (f := Prod.snd), ← Measure.map_apply measurable_snd .univ,
    hasLaw_snd_bivariateGaussianMeasure.map_eq, measure_univ]⟩
private lemma isProb_bgJoint : IsProbabilityMeasure bgJoint := by
  have := isProb_bivariateGaussianMeasure
  exact ⟨by rw [Measure.map_apply measurable_bgMap .univ, Set.preimage_univ, measure_univ]⟩
private lemma integrable_pow_four_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (h4 : MemLp X (4 : ℝ≥0) μ) : Integrable (fun ω ↦ X ω ^ 4) μ :=
  (h4.integrable_norm_rpow (by simp : ((4 : ℝ≥0) : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top).congr
    (.of_forall fun ω ↦ by
      dsimp only; rw [ENNReal.coe_toReal, show ((4 : ℝ≥0) : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.norm_eq_abs, Even.pow_abs (by decide)])
private lemma hasLaw_gaussianReal_zero_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hLaw : HasLaw X (gaussianReal 0 v) μ) :
    MemLp X 2 μ ∧ MemLp X (4 : ℝ≥0) μ ∧ (∫ ω, X ω ∂μ = 0) ∧ (∫ ω, X ω ^ 2 ∂μ = (v : ℝ)) := by
  have hMean : ∫ ω, X ω ∂μ = 0 := hLaw.integral_eq.trans integral_id_gaussianReal
  exact ⟨by simpa using hLaw.memLp (memLp_id_gaussianReal (2 : ℝ≥0)),
    hLaw.memLp (memLp_id_gaussianReal (4 : ℝ≥0)), hMean, by
      rw [← variance_of_integral_eq_zero hLaw.aemeasurable hMean, hLaw.variance_eq,
        variance_id_gaussianReal]⟩
private lemma hasLaw_coord_bgJoint (i : Fin 2) :
    HasLaw (fun z : bgE × ℝ ↦ z.1 i) (gaussianReal 0 1) bgJoint := by
  have hm : Measurable (fun x : bgE ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x i) := by fun_prop
  have hex : Measurable (fun z : bgE × ℝ ↦ z.1 i) :=
    (measurable_eval_euclideanSpace i).comp measurable_fst
  have h1 := TauCeti.Probability.map_comp_multivariateGaussian (0 : bgE)
    bivariateGaussianCov_posDef.posSemidef (fun _ : Fin 1 ↦ i)
  rw [show (WithLp.toLp 2 fun _ : Fin 1 ↦ (0 : bgE).ofLp i) = 0 by ext a; simp,
    show bivariateGaussianCov.submatrix (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ i) = 1 by
      ext a b; fin_cases a; fin_cases b; simp [bivariateGaussianCov_apply],
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi] at h1
  refine ⟨hex.aemeasurable, ?_⟩
  rw [bgJoint, Measure.map_map hex measurable_bgMap,
    show ((fun z : bgE × ℝ ↦ z.1 i) ∘ bgMap) = (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) ∘
      (fun x : bgE ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x i) ∘ Prod.fst from rfl,
    ← Measure.map_map (by fun_prop) (hm.comp measurable_fst), ← Measure.map_map hm measurable_fst,
    hasLaw_fst_bivariateGaussianMeasure.map_eq, h1, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
private lemma hasLaw_res_bgJoint :
    HasLaw (fun z : bgE × ℝ ↦ z.1 0 - bgNu (dropCoord 0 z.1))
      (gaussianReal 0 ⟨3 / 4, by norm_num⟩) bgJoint := by
  have h1 := hasLaw_gaussianResidual 0 hasLaw_fst_bivariateGaussianMeasure
    bivariateGaussianCov_posDef.posSemidef
  have hm : Measurable (fun z : bgE × ℝ ↦ z.1 0 - bgNu (dropCoord 0 z.1)) :=
    (show Measurable fun z : bgE × ℝ ↦ z.1 0 from
      (measurable_eval_euclideanSpace 0).comp measurable_fst).sub
      ((measurable_gaussianCoordRegMean 0 0 bivariateGaussianCov).comp
        ((measurable_dropCoord 0).comp measurable_fst))
  exact ⟨hm.aemeasurable, by
    rw [bgJoint, Measure.map_map hm measurable_bgMap]
    exact h1.map_eq.trans
      (congrArg (gaussianReal 0) (NNReal.eq gaussianCoordCondVar_bivariateGaussianCov))⟩
private lemma hasLaw_noise_bgJoint :
    HasLaw (fun z : bgE × ℝ ↦ z.2 - bgM z.1) (gaussianReal 0 1) bgJoint := by
  have hm : Measurable (fun z : bgE × ℝ ↦ z.2 - bgM z.1) :=
    measurable_snd.sub (bgM_lip.continuous.measurable.comp measurable_fst)
  exact ⟨hm.aemeasurable, by
    rw [bgJoint, Measure.map_map hm measurable_bgMap,
      show (fun z : bgE × ℝ ↦ z.2 - bgM z.1) ∘ bgMap = Prod.snd by ext p; simp [bgM]]
    exact hasLaw_snd_bivariateGaussianMeasure.map_eq⟩
private lemma indep_fst_noise_bgJoint :
    IndepFun Prod.fst (fun z : bgE × ℝ ↦ z.2 - bgM z.1) bgJoint := by
  let _ := isProb_bivariateGaussianMeasure; let _ := isProb_bgJoint
  have hm : Measurable (fun z : bgE × ℝ ↦ z.2 - bgM z.1) :=
    measurable_snd.sub (bgM_lip.continuous.measurable.comp measurable_fst)
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable hm.aemeasurable, bgJoint,
    Measure.map_map (measurable_fst.prodMk hm) measurable_bgMap, Measure.map_map measurable_fst
    measurable_bgMap, Measure.map_map hm measurable_bgMap, show (fun x : bgE × ℝ ↦
      (x.1, x.2 - bgM x.1)) ∘ bgMap = fun p ↦ (p.1, p.2) by ext p <;> simp [bgM],
    show Prod.fst ∘ bgMap = Prod.fst from rfl,
    show (fun z : bgE × ℝ ↦ z.2 - bgM z.1) ∘ bgMap = Prod.snd by ext p; simp [bgM]]
  exact (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable).mp indepFun_fst_snd_bivariateGaussianMeasure
private lemma bgJoint_model_props :
    let _ := isProb_bgJoint
    HasAdditiveInnovation bgJoint Prod.fst 0 bgNu ∧
    MemLp (fun z : bgE × ℝ ↦ bgM z.1) 2 bgJoint ∧ MemLp Prod.snd 2 bgJoint ∧
    Integrable (fun z : bgE × ℝ ↦ (bgM z.1 - z.2) ^ 4) bgJoint ∧
    Integrable (fun z : bgE × ℝ ↦ (bgMMinus (dropCoord 0 z.1) - z.2) ^ 4) bgJoint ∧
    (bgJoint[fun z ↦ bgM z.1 | MeasurableSpace.comap
      (fun z : bgE × ℝ ↦ dropCoord 0 z.1) inferInstance] =ᵐ[bgJoint]
      fun z ↦ bgMMinus (dropCoord 0 z.1)) ∧
    bgM ∈ FactoringL2Class bgJoint id ∧ HasQuadReg bgJoint id bgM ∧
    HasQuadReg bgJoint (dropCoord 0) (fun x ↦ bgMMinus (dropCoord 0 x)) ∧
    bgTSI = 3 ∧ MemLp bgIF 2 bgJoint ∧ 0 < ∫ z, bgIF z ^ 2 ∂bgJoint := by
  let _ := isProb_bivariateGaussianMeasure; let _ := isProb_bgJoint
  have hResM := hasLaw_gaussianReal_zero_moments hasLaw_res_bgJoint
  have hNoiseM := hasLaw_gaussianReal_zero_moments hasLaw_noise_bgJoint
  have hX0M := hasLaw_gaussianReal_zero_moments (hasLaw_coord_bgJoint 0)
  have hX1M := hasLaw_gaussianReal_zero_moments (hasLaw_coord_bgJoint 1)
  have hmL2 : MemLp (fun z : bgE × ℝ ↦ bgM z.1) 2 bgJoint :=
    (funext fun z : bgE × ℝ ↦ bgM_eq z.1) ▸ (hX0M.1.const_mul 2).add hX1M.1
  have hYL2 : MemLp Prod.snd 2 bgJoint := (hmL2.add hNoiseM.1).ae_eq
    (.of_forall fun z ↦ by change bgM z.1 + (z.2 - bgM z.1) = z.2; ring)
  have hmSub_meas : Measurable (fun z : bgE × ℝ ↦ dropCoord 0 z.1) :=
    (measurable_dropCoord 0).comp measurable_fst
  have hInn : HasAdditiveInnovation bgJoint Prod.fst 0 bgNu := by
    have h0 := bivariateGaussian_witness_hasAdditiveInnovation
    have hr : Measurable (fun z : bgE × ℝ ↦ z.1 0 - bgNu (dropCoord 0 z.1)) :=
      (show Measurable fun z : bgE × ℝ ↦ z.1 0 from
        (measurable_eval_euclideanSpace 0).comp measurable_fst).sub (h0.1.comp hmSub_meas)
    refine ⟨h0.1, ?_, hResM.2.2.1⟩
    rw [indepFun_iff_map_prod_eq_prod_map_map hr.aemeasurable hmSub_meas.aemeasurable,
      bgJoint, Measure.map_map (hr.prodMk hmSub_meas) measurable_bgMap,
      Measure.map_map hr measurable_bgMap, Measure.map_map hmSub_meas measurable_bgMap]
    exact (indepFun_iff_map_prod_eq_prod_map_map hr.aemeasurable hmSub_meas.aemeasurable).mp h0.2.1
  have hmCE := HasAdditiveNoise.condExp_eq
    ⟨bgM_lip.continuous.measurable, indep_fst_noise_bgJoint.symm, hNoiseM.2.2.1⟩
    measurable_fst measurable_snd (hYL2.integrable one_le_two) (hmL2.integrable one_le_two)
  have hmMinusMeas : Measurable bgMMinus := measurable_const.mul (measurable_eval_euclideanSpace _)
  have hmMinusL2 : MemLp (fun z : bgE × ℝ ↦ bgMMinus (dropCoord 0 z.1)) 2 bgJoint :=
    hX1M.1.const_mul 2
  have hmMinusEq := HasAdditiveNoise.condExp_eq
    ⟨hmMinusMeas, (show (fun z : bgE × ℝ ↦ 2 * (z.1 0 - bgNu (dropCoord 0 z.1))) =
      fun z ↦ bgM z.1 - bgMMinus (dropCoord 0 z.1) by ext z; linarith [bgM_sub_bgMMinus z.1]) ▸
      hInn.2.1.comp (measurable_const.mul (measurable_id (α := ℝ)) : Measurable fun r : ℝ ↦ 2 * r)
      measurable_id,
      by change ∫ z : bgE × ℝ, bgM z.1 - bgMMinus (dropCoord 0 z.1) ∂bgJoint = 0
         rw [show (fun z : bgE × ℝ ↦ bgM z.1 - bgMMinus (dropCoord 0 z.1)) =
           fun z ↦ 2 * (z.1 0 - bgNu (dropCoord 0 z.1)) from funext fun z ↦ bgM_sub_bgMMinus z.1,
           integral_const_mul, hResM.2.2.1, mul_zero]⟩
    hmSub_meas (bgM_lip.continuous.measurable.comp measurable_fst)
    (hmL2.integrable one_le_two) (hmMinusL2.integrable one_le_two)
  have hmSub_le_full : MeasurableSpace.comap (fun z : bgE × ℝ ↦ dropCoord 0 z.1) inferInstance ≤
      MeasurableSpace.comap (Prod.fst : bgE × ℝ → bgE) inferInstance := by
    change MeasurableSpace.comap (dropCoord 0 ∘ Prod.fst) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_dropCoord 0).comap_le
  have hYRedCE := (condExp_condExp_of_le hmSub_le_full measurable_fst.comap_le).symm.trans
    ((condExp_congr_ae hmCE).trans hmMinusEq)
  have hTSI : bgTSI = 3 := by
    rw [bgTSI, totalSobolIndex_sq_eq_integral_sq measurable_fst bgM_lip.continuous.measurable
      hmMinusMeas hYL2 hmCE.symm hYRedCE.symm,
      show (fun z : bgE × ℝ ↦ (bgM z.1 - bgMMinus (dropCoord 0 z.1)) ^ 2) =
        fun z ↦ 4 * (z.1 0 - bgNu (dropCoord 0 z.1)) ^ 2 by ext z; rw [bgM_sub_bgMMinus]; ring,
      integral_const_mul, hResM.2.2.2]; change 4 * (3 / 4 : ℝ) = 3; norm_num
  have hFull4 : Integrable (fun z : bgE × ℝ ↦ (bgM z.1 - z.2) ^ 4) bgJoint :=
    (integrable_pow_four_of_memLp hNoiseM.2.1).congr (.of_forall fun z ↦ by dsimp; ring)
  have hRed4 : Integrable (fun z : bgE × ℝ ↦ (bgMMinus (dropCoord 0 z.1) - z.2) ^ 4) bgJoint :=
    (integrable_pow_four_of_memLp ((hResM.2.1.const_mul (-2)).sub hNoiseM.2.1)).congr
      (.of_forall fun z ↦ by dsimp only [Pi.sub_apply]; congr 1; linarith [bgM_sub_bgMMinus z.1])
  let R : bgE × ℝ → ℝ := fun z ↦ z.1 0 - bgNu (dropCoord 0 z.1)
  let eN : bgE × ℝ → ℝ := fun z ↦ z.2 - bgM z.1
  have hRM : Measurable R := (show Measurable fun z : bgE × ℝ ↦ z.1 0 from
    (measurable_eval_euclideanSpace 0).comp measurable_fst).sub (hInn.1.comp hmSub_meas)
  have heM : Measurable eN := measurable_snd.sub (bgM_lip.continuous.measurable.comp measurable_fst)
  let A : bgE × ℝ → ℝ := fun z ↦ 4 * R z ^ 2 - 3; let B : bgE × ℝ → ℝ := fun z ↦ 4 * R z * eN z
  have hAMem : MemLp A 2 bgJoint :=
    (show A = (fun z : bgE × ℝ ↦ (2 * R z) ^ 2) - fun _ ↦ (3 : ℝ) by ext z; dsimp [A]; ring) ▸
      ((memLp_two_iff_integrable_sq (measurable_const.mul hRM |>.pow_const 2
        |>.aestronglyMeasurable)).mpr ((integrable_pow_four_of_memLp (hResM.2.1.const_mul 2)).congr
          (.of_forall fun z ↦ by dsimp [Pi.smul_apply, smul_eq_mul]; ring))).sub (memLp_const 3)
  have hPhiEq (z : bgE × ℝ) : bgIF z = A z + B z := by
    rw [bgIF, tsiInfluenceFunction_eq sqLoss bgM (fun x ↦ bgMMinus (dropCoord 0 x)) bgJoint z
      (hmMinusL2.sub hYL2).integrable_sq (hmL2.sub hYL2).integrable_sq,
      show expectedLoss sqLoss (fun x ↦ bgMMinus (dropCoord 0 x)) bgJoint -
        expectedLoss sqLoss bgM bgJoint = 3 by
        rw [← hTSI, bgTSI, totalSobolIndex_def, expectedLoss_def, expectedLoss_def]]
    dsimp [sqLoss, A, B, R, eN]
    have hbg : bgMMinus (dropCoord 0 z.1) = bgM z.1 - 2 * R z := by
      have := bgM_sub_bgMMinus z.1; dsimp [R] at *; linarith
    rw [hbg]; ring
  have hPhiL2 : MemLp bgIF 2 bgJoint := by
    have h1 := (memLp_two_iff_integrable_sq (((hmMinusMeas.comp hmSub_meas).sub
      measurable_snd).pow_const 2 |>.aestronglyMeasurable)).mpr
      (hRed4.congr (.of_forall fun z ↦ by dsimp; ring))
    have h2 := (memLp_two_iff_integrable_sq ((bgM_lip.continuous.measurable.comp measurable_fst
      |>.sub measurable_snd).pow_const 2 |>.aestronglyMeasurable)).mpr
      (hFull4.congr (.of_forall fun z ↦ by dsimp; ring))
    exact ((h1.sub h2).sub (memLp_const _)).ae_eq (.of_forall fun z ↦
      (tsiInfluenceFunction_eq sqLoss bgM _ bgJoint z (hmMinusL2.sub hYL2).integrable_sq
        (hmL2.sub hYL2).integrable_sq).symm)
  have hBMem : MemLp B 2 bgJoint :=
    (hPhiL2.sub hAMem).ae_eq (.of_forall fun z ↦ by dsimp; linarith [hPhiEq z])
  have hIndMul {g : bgE → ℝ} {h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h) :
      ∫ z, g z.1 * h (eN z) ∂bgJoint = (∫ z, g z.1 ∂bgJoint) * ∫ z, h (eN z) ∂bgJoint :=
    (indep_fst_noise_bgJoint.comp hg hh).integral_fun_mul_eq_mul_integral
      (hg.comp measurable_fst).aestronglyMeasurable (hh.comp heM).aestronglyMeasurable
  have hrXM : Measurable (fun x : bgE ↦ x 0 - bgNu (dropCoord 0 x)) :=
    (measurable_eval_euclideanSpace 0).sub (hInn.1.comp (measurable_dropCoord 0))
  have hAB0 : ∫ z, A z * B z ∂bgJoint = 0 := by
    let g1 : bgE → ℝ := fun x ↦ (4 * (x 0 - bgNu (dropCoord 0 x)) ^ 2 - 3) *
      (4 * (x 0 - bgNu (dropCoord 0 x)))
    have hg1 : Measurable g1 :=
      ((measurable_const.mul (hrXM.pow_const 2)).sub measurable_const).mul
        (measurable_const.mul hrXM)
    calc ∫ z, A z * B z ∂bgJoint
        = ∫ z, g1 z.1 * id (eN z) ∂bgJoint :=
          integral_congr_ae (.of_forall fun z ↦ by dsimp [g1, A, B, R]; ring)
      _ = (∫ z, g1 z.1 ∂bgJoint) * ∫ z, id (eN z) ∂bgJoint := hIndMul hg1 measurable_id
      _ = 0 := by rw [show (∫ z, id (eN z) ∂bgJoint) = 0 from hNoiseM.2.2.1, mul_zero]
  have hBSqVal : ∫ z, B z ^ 2 ∂bgJoint = 12 := by
    let g2 : bgE → ℝ := fun x ↦ 16 * (x 0 - bgNu (dropCoord 0 x)) ^ 2
    have hg2 : Measurable g2 := measurable_const.mul (hrXM.pow_const 2)
    calc ∫ z, B z ^ 2 ∂bgJoint
        = ∫ z, g2 z.1 * ((fun y : ℝ ↦ y ^ 2) (eN z)) ∂bgJoint :=
          integral_congr_ae (.of_forall fun z ↦ by dsimp [g2, B, R]; ring)
      _ = (∫ z, g2 z.1 ∂bgJoint) * ∫ z, eN z ^ 2 ∂bgJoint := hIndMul hg2 (measurable_id.pow_const 2)
      _ = 12 := by
          dsimp [g2]; rw [integral_const_mul, hResM.2.2.2, hNoiseM.2.2.2]
          change (16 * (3 / 4 : ℝ)) * (1 : ℝ) = 12; norm_num
  have hPhiPos : 0 < ∫ z, bgIF z ^ 2 ∂bgJoint := by
    have hA2 : Integrable (fun z ↦ A z ^ 2) bgJoint := hAMem.integrable_sq
    have hCross2 : Integrable (fun z ↦ 2 * (A z * B z)) bgJoint :=
      (hAMem.integrable_mul hBMem).const_mul 2
    have hB2 : Integrable (fun z ↦ B z ^ 2) bgJoint := hBMem.integrable_sq
    have h123 := integral_add (hA2.add hCross2) hB2; have h12 := integral_add hA2 hCross2
    simp only [Pi.add_apply] at h123 h12
    rw [show (fun z ↦ bgIF z ^ 2) = fun z ↦ (A z ^ 2 + 2 * (A z * B z)) + B z ^ 2 by
        ext z; rw [hPhiEq]; ring, h123, h12, integral_const_mul, hAB0, hBSqVal]
    linarith [integral_nonneg (μ := bgJoint) fun z ↦ sq_nonneg (A z)]
  have hmFactor : bgM ∈ FactoringL2Class bgJoint id :=
    ⟨bgM_lip.continuous.measurable, hmL2, bgM, bgM_lip.continuous.measurable, rfl⟩
  have hmMinusFactor : (fun x ↦ bgMMinus (dropCoord 0 x)) ∈
      FactoringL2Class bgJoint (dropCoord 0) :=
    ⟨hmMinusMeas.comp (measurable_dropCoord 0), hmMinusL2, bgMMinus, hmMinusMeas, rfl⟩
  exact ⟨hInn, hmL2, hYL2, hFull4, hRed4, hmMinusEq, hmFactor,
    quadraticLoss_regularity_of_condExp measurable_id hmFactor hYL2 hmCE,
    quadraticLoss_regularity_of_condExp (measurable_dropCoord 0) hmMinusFactor hYL2 hYRedCE,
    hTSI, hPhiL2, hPhiPos⟩

/-- Fixed-`nCal` (`nCal = 1`) counterexample on the correlated bivariate Gaussian linear model
(`β = !₂[2, 1]`, `Y = ⟪X, β⟫ + ε`, quadratic loss, oracle nuisance functions `mHat = m`,
`νHat = ν`): all stated regularity and nuisance convergence-rate conditions hold with
`totalSobolIndex = 3 > 0`, yet for every `n ≥ 1` the expected Sobol-CPI estimate equals
`2 * totalSobolIndex = 6` and asymptotic linearity around `totalSobolIndex` fails. -/
theorem fixed_nCal_not_asymptotically_unbiased_counterexample :
    let β : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      bivariateGaussianMeasure.map fun p ↦ (p.1, ⟪p.1, β⟫ + p.2)
    let sqL : ℝ → ℝ → ℝ := fun a b ↦ (a - b) ^ 2
    let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪x, β⟫
    let mMinus : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ := fun u ↦ 2 * u ⟨1, by decide⟩
    let ν : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ :=
      gaussianCoordRegMean 0 0 bivariateGaussianCov
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n))
      (XCal : ∀ n, Fin 1 → Ω n → EuclideanSpace ℝ (Fin 2))
      (ZTest : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin 2) × ℝ),
      IsProbabilityMeasure P₀ ∧ HasAdditiveInnovation P₀ Prod.fst 0 ν ∧ LipschitzWith 3 m ∧
      m ∈ FactoringL2Class P₀ id ∧
      (∀ xCal : Fin 1 → EuclideanSpace ℝ (Fin 2),
        sobolCpiReducedPred 0 m ν xCal ∈ FactoringL2Class P₀ (dropCoord 0)) ∧
      (∀ n k, HasLaw (XCal n k) (P₀.map Prod.fst) (P n)) ∧ (∀ n, iIndepFun (XCal n) (P n)) ∧
      (∀ n i, HasLaw (ZTest n i) P₀ (P n)) ∧ (∀ n, iIndepFun (ZTest n) (P n)) ∧
      (∀ n, IndepFun (fun ω k ↦ XCal n k ω) (fun ω i ↦ ZTest n i ω) (P n)) ∧
      (HasSecondOrderLossOptimality sqL (FactoringL2Class P₀ id) P₀
          (fun d ↦ l2PredDist P₀ d 0) m ∧
        HasUniformLossGateauxDiff sqL (FactoringL2Class P₀ id) (BoundedDensityClass P₀) P₀
          (fun d ↦ l2PredDist P₀ d 0) m ∧
        HasLipschitzRiskMinimizer sqL (FactoringL2Class P₀ id) (BoundedDensityClass P₀) P₀
          (fun d ↦ l2PredDist P₀ d 0) m ∧
        HasContinuousLossGateauxDeriv sqL (FactoringL2Class P₀ id) (BoundedDensityClass P₀) P₀
          (fun d ↦ l2PredDist P₀ d 0) m) ∧
      (HasSecondOrderLossOptimality sqL (FactoringL2Class P₀ (dropCoord 0)) P₀
          (fun d ↦ l2PredDist P₀ d 0) (fun x ↦ mMinus (dropCoord 0 x)) ∧
        HasUniformLossGateauxDiff sqL (FactoringL2Class P₀ (dropCoord 0))
          (BoundedDensityClass P₀) P₀ (fun d ↦ l2PredDist P₀ d 0)
          (fun x ↦ mMinus (dropCoord 0 x)) ∧
        HasLipschitzRiskMinimizer sqL (FactoringL2Class P₀ (dropCoord 0))
          (BoundedDensityClass P₀) P₀ (fun d ↦ l2PredDist P₀ d 0)
          (fun x ↦ mMinus (dropCoord 0 x)) ∧
        HasContinuousLossGateauxDeriv sqL (FactoringL2Class P₀ (dropCoord 0))
          (BoundedDensityClass P₀) P₀ (fun d ↦ l2PredDist P₀ d 0)
          (fun x ↦ mMinus (dropCoord 0 x))) ∧
      HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0) (fun _ _ ↦ m) m ∧
      HasWeakInfluenceConsistency P sqL P₀ (fun _ _ ↦ m) m ∧
      HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0) (fun _ _ x ↦ ν (dropCoord 0 x))
        (fun x ↦ ν (dropCoord 0 x)) ∧
      totalSobolIndex P₀ Prod.fst Prod.snd 0 sqL m mMinus = 3 ∧
      (∀ n, 1 ≤ n → ∫ ω, sobolCpiEstimator 0 sqL m ν (fun i ↦ (ZTest n i ω).1)
          (fun _ k ↦ XCal n k ω) (fun i ↦ (ZTest n i ω).2) ∂(P n) =
        2 * totalSobolIndex P₀ Prod.fst Prod.snd 0 sqL m mMinus) ∧
      ¬ ∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ √(n : ℝ) *
        |sobolCpiEstimator 0 sqL m ν (fun i ↦ (ZTest n i ω).1) (fun _ k ↦ XCal n k ω)
            (fun i ↦ (ZTest n i ω).2) - totalSobolIndex P₀ Prod.fst Prod.snd 0 sqL m mMinus -
          (1 / (n : ℝ)) * ∑ i : Fin n,
            tsiInfluenceFunction sqL m (fun x ↦ mMinus (dropCoord 0 x)) P₀ (ZTest n i ω)|})
        atTop (𝓝 0) := by
  intro β P₀ sqL m mMinus ν; let _ := isProb_bgJoint; let E := EuclideanSpace ℝ (Fin 2)
  have hResM := hasLaw_gaussianReal_zero_moments hasLaw_res_bgJoint
  have hNoiseM := hasLaw_gaussianReal_zero_moments hasLaw_noise_bgJoint
  have hX0M := hasLaw_gaussianReal_zero_moments (hasLaw_coord_bgJoint 0)
  have hX1M := hasLaw_gaussianReal_zero_moments (hasLaw_coord_bgJoint 1)
  obtain ⟨hInn, hmL2, hYL2, hFull4, _, _, hmFactor, hRegFull, hRegRed, hTSI, _, _⟩ :=
    bgJoint_model_props
  obtain ⟨hProb, hCalLaw, hCalIndep, hZLaw, hZIndep, hCross⟩ :=
    calTestSample_laws bgJoint (fun _ ↦ 1)
  have hmMinusMeas : Measurable bgMMinus := measurable_const.mul (measurable_eval_euclideanSpace _)
  have hmMinusL2 : MemLp (fun z : E × ℝ ↦ bgMMinus (dropCoord 0 z.1)) 2 bgJoint :=
    hX1M.1.const_mul 2
  let rX : E → ℝ := fun x ↦ x 0 - bgNu (dropCoord 0 x)
  have hrXM : Measurable rX :=
    (measurable_eval_euclideanSpace 0).sub (hInn.1.comp (measurable_dropCoord 0))
  let cCal : (Fin 1 → E) → ℝ := fun a ↦ 2 * rX (a 0)
  have hRedPredEq (a : Fin 1 → E) (x : E) :
      sobolCpiReducedPred 0 bgM bgNu a x = bgMMinus (dropCoord 0 x) + cCal a := by
    rw [sobolCpiReducedPred_linear_two_eq le_rfl (c := 2) (d := 1 / 2) bgM_eq bgNu_eq a x,
      Fin.sum_univ_one]; dsimp [bgMMinus, cCal, rX]; push_cast; ring
  have hRedFactor (a : Fin 1 → E) :
      sobolCpiReducedPred 0 bgM bgNu a ∈ FactoringL2Class bgJoint (dropCoord 0) :=
    ⟨funext (hRedPredEq a) ▸ (hmMinusMeas.add measurable_const).comp (measurable_dropCoord 0),
      (hmMinusL2.add (memLp_const _)).ae_eq (.of_forall fun z ↦ (hRedPredEq a z.1).symm),
      _, hmMinusMeas.add measurable_const, funext (hRedPredEq a)⟩
  have hZeroRate {f₀ : E → ℝ} : HasQuarterRootRate (calTestSampleP bgJoint (fun _ ↦ 1))
      (fun d ↦ l2PredDist bgJoint d 0) (fun _ _ ↦ f₀) f₀ :=
    hasQuarterRootRate_const _
      (by simp_rw [l2PredDist_def, l2PredSqDist_def, sub_self, zero_pow two_ne_zero,
        integral_zero, Real.sqrt_zero, mul_zero]; exact tendsto_const_nhds)
  have hZeroB2 : HasWeakInfluenceConsistency (calTestSampleP bgJoint (fun _ ↦ 1)) sqLoss bgJoint
      (fun _ _ ↦ bgM) bgM :=
    hasWeakInfluenceConsistency_sq_affine_shift _ (g := fun x ↦ x 0) (αn := fun _ ↦ 0)
      (βn := fun _ _ ↦ 0) (fun _ _ ↦ hmFactor.1) hmFactor.1 hYL2 hmL2 hFull4 hX0M.1
      (integrable_pow_four_of_memLp hX0M.2.1) hX0M.2.2.1 (by simpa using hX0M.2.2.2)
      (fun _ _ _ ↦ by ring) tendsto_const_nhds hZeroRate
  have _ : IsProbabilityMeasure (bgJoint.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst .univ]; exact measure_univ⟩
  let νCal : Measure (Fin 1 → E) := Measure.pi fun _ : Fin 1 ↦ bgJoint.map Prod.fst
  let νTest : ∀ n, Measure (Fin n → E × ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ bgJoint
  have hmp0 := measurePreserving_eval (fun _ : Fin 1 ↦ bgJoint.map Prod.fst) (0 : Fin 1)
  have hcL2 : MemLp cCal 2 νCal := (((memLp_map_measure_iff hrXM.aestronglyMeasurable
    measurable_fst.aemeasurable).mpr hResM.1).comp_measurePreserving hmp0).const_mul 2
  have hcMean : ∫ a, cCal a ∂νCal = 0 := by
    rw [show cCal = fun a ↦ 2 * rX (a 0) from rfl, integral_const_mul,
      integral_comp_measurePreserving_real hmp0 hrXM.aestronglyMeasurable,
      integral_map measurable_fst.aemeasurable hrXM.aestronglyMeasurable]
    exact mul_eq_zero_of_right 2 hResM.2.2.1
  have hcSq : ∫ a, cCal a ^ 2 ∂νCal = 3 := by
    rw [show (fun a ↦ cCal a ^ 2) = fun a ↦ 4 * rX (a 0) ^ 2 by ext a; dsimp [cCal]; ring,
      integral_const_mul, integral_comp_measurePreserving_real (g := fun x ↦ rX x ^ 2) hmp0
        (hrXM.pow_const 2).aestronglyMeasurable,
      integral_map measurable_fst.aemeasurable (hrXM.pow_const 2).aestronglyMeasurable]
    change 4 * (∫ z, (z.1 0 - bgNu (dropCoord 0 z.1)) ^ 2 ∂bgJoint) = 3
    rw [hResM.2.2.2]; change 4 * (3 / 4 : ℝ) = 3; norm_num
  have hBias (n : ℕ) (hn : 1 ≤ n) :
      ∫ ω, sobolCpiEstimator 0 sqLoss bgM bgNu (fun i ↦ (ω.2 i).1) (fun _ k ↦ ω.1 k)
          (fun i ↦ (ω.2 i).2) ∂calTestSampleP bgJoint (fun _ ↦ 1) n = 2 * bgTSI := by
    have hIntEq := integral_sobolCpiEstimator_const_cal_sq_shift_eq (nCal := fun _ ↦ 1)
      (fRed := fun x ↦ bgMMinus (dropCoord 0 x)) hn 0 hYL2 hmL2 hmMinusL2 hcL2 hcMean hRedPredEq
    have hTSI_exp : expectedLoss sqLoss (fun x ↦ bgMMinus (dropCoord 0 x)) bgJoint -
        expectedLoss sqLoss bgM bgJoint = 3 := by
      have := hTSI; rw [bgTSI, totalSobolIndex_def] at this; exact this
    rw [hIntEq, hcSq, hTSI_exp, hTSI]; norm_num
  let η0 : E × ℝ → ℝ := fun z ↦ bgMMinus (dropCoord 0 z.1) - z.2
  let u0 : E × ℝ → ℝ := fun z ↦ η0 z ^ 2 - (bgM z.1 - z.2) ^ 2
  let t3 : ∀ n, (Fin n → E × ℝ) → ℝ := fun n b ↦ (1 / (n : ℝ)) * ∑ i : Fin n, η0 (b i)
  have hNotLin : ¬ ∀ ε > 0, Tendsto (fun n : ℕ ↦ (calTestSampleP bgJoint (fun _ ↦ 1) n).real
      {ω | ε ≤ √(n : ℝ) * |sobolCpiEstimator 0 sqLoss bgM bgNu (fun i ↦ (ω.2 i).1)
          (fun _ k ↦ ω.1 k) (fun i ↦ (ω.2 i).2) - bgTSI -
          (1 / (n : ℝ)) * ∑ i : Fin n, bgIF (ω.2 i)|}) atTop (𝓝 0) := fun hLin ↦ by
    let Scal : Set (Fin 1 → E) := {a | 1 ≤ |cCal a|}
    have hScalNe : νCal Scal ≠ 0 := fun h0 ↦ by
      have hae' : ∀ᵐ a ∂νCal, cCal a ^ 2 ≤ 1 := ae_iff.mpr <| measure_mono_null
        (fun a (ha : ¬ (cCal a ^ 2 ≤ 1)) ↦ show 1 ≤ |cCal a| by
          nlinarith [not_le.mp ha, abs_nonneg (cCal a), sq_abs (cCal a)]) h0
      have hle := integral_mono_ae hcL2.integrable_sq (integrable_const (1 : ℝ)) hae'
      rw [hcSq, integral_const, probReal_univ, one_smul] at hle; linarith
    have hp0 : 0 < νCal.real Scal := ENNReal.toReal_pos hScalNe (measure_ne_top _ _)
    have hη0L2 : MemLp η0 2 bgJoint := hmMinusL2.sub hYL2
    have hη0Mean : ∫ z, η0 z ∂bgJoint = 0 := by
      rw [show (fun z ↦ η0 z) = fun z ↦ (-2 * (z.1 0 - bgNu (dropCoord 0 z.1))) -
          (z.2 - bgM z.1) by ext z; dsimp [η0]; linarith [bgM_sub_bgMMinus z.1],
        integral_sub ((hResM.1.const_mul (-2)).integrable one_le_two)
          (hNoiseM.1.integrable one_le_two), integral_const_mul, hResM.2.2.1, hNoiseM.2.2.1]; ring
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hLin (1 / 2) (by norm_num)).eventually (gt_mem_nhds (half_pos hp0)))
    let V0 : ℝ := ∫ z, η0 z ^ 2 ∂bgJoint; let n : ℕ := max N (Nat.ceil (32 * V0) + 1)
    have hnN : N ≤ n := le_max_left _ _
    have hn1 : 1 ≤ n := (Nat.succ_pos _).trans_le (le_max_right _ _)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hnV : 32 * V0 ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans (le_max_right N _))
    let Stest : Set (Fin n → E × ℝ) := {b | |t3 n b| ≤ 1 / 4}
    have hStestGe : 1 / 2 ≤ (νTest n).real Stest := by
      have hTail := (measure_mono (fun b (hb : b ∈ Stestᶜ) ↦ show (1 / 4 : ℝ) ≤
          |(1 / (n : ℝ)) * ∑ i : Fin n, η0 (b i)| from le_of_lt (not_le.mp hb))).trans
        (meas_ge_avg_pi_le_div hn1 hη0L2 hη0Mean (by norm_num : (0 : ℝ) < 1 / 4))
      have hBnd : V0 / ((n : ℝ) * (1 / 4 : ℝ) ^ 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hC : (νTest n).real Stestᶜ ≤ 1 / 2 :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (hTail.trans (ENNReal.ofReal_le_ofReal hBnd))).trans_eq
          (ENNReal.toReal_ofReal (by norm_num))
      have hu := measureReal_le_add_of_subset (νTest n) (s := Set.univ) (a := Stest) (b := Stestᶜ)
        fun x _ ↦ Classical.em (x ∈ Stest)
      rw [probReal_univ] at hu; linarith
    have hSubEvent : Scal ×ˢ Stest ⊆ {ω : calTestSampleΩ E (fun _ ↦ 1) n | 1 / 2 ≤ √(n : ℝ) *
        |sobolCpiEstimator 0 sqLoss bgM bgNu (fun i ↦ (ω.2 i).1) (fun _ k ↦ ω.1 k)
            (fun i ↦ (ω.2 i).2) - bgTSI - (1 / (n : ℝ)) * ∑ i : Fin n, bgIF (ω.2 i)|} := by
      intro ω ⟨ha, hb⟩; change 1 ≤ |cCal ω.1| at ha; change |t3 n ω.2| ≤ 1 / 4 at hb
      change 1 / 2 ≤ _
      have hif (i : Fin n) : bgIF (ω.2 i) = u0 (ω.2 i) - 3 := by
        rw [bgIF, tsiInfluenceFunction_eq sqLoss bgM (fun x ↦ bgMMinus (dropCoord 0 x)) bgJoint
          (ω.2 i) (hmMinusL2.sub hYL2).integrable_sq (hmL2.sub hYL2).integrable_sq,
          show expectedLoss sqLoss (fun x ↦ bgMMinus (dropCoord 0 x)) bgJoint -
            expectedLoss sqLoss bgM bgJoint = 3 by
            rw [← hTSI, bgTSI, totalSobolIndex_def, expectedLoss_def, expectedLoss_def]]
      have hRem : sobolCpiEstimator 0 sqLoss bgM bgNu (fun i ↦ (ω.2 i).1) (fun _ k ↦ ω.1 k)
          (fun i ↦ (ω.2 i).2) - bgTSI - (1 / (n : ℝ)) * ∑ i : Fin n, bgIF (ω.2 i) =
          cCal ω.1 * (cCal ω.1 + 2 * t3 n ω.2) := by
        rw [sobolCpiEstimator_const_cal_sq_shift_eq hn1 0 (hRedPredEq ω.1), hTSI]
        have hS : ∑ i : Fin n, bgIF (ω.2 i) = (∑ i : Fin n,
            ((bgMMinus (dropCoord 0 (ω.2 i).1) - (ω.2 i).2) ^ 2 -
              (bgM (ω.2 i).1 - (ω.2 i).2) ^ 2)) - (n : ℝ) * 3 := by
          simp_rw [hif, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, u0, η0, Finset.sum_sub_distrib]
        rw [hS]; dsimp [t3, η0]; field_simp [hn_pos.ne']; ring
      rw [hRem, abs_mul]; generalize cCal ω.1 = cv at ha ⊢
      have htri := abs_add_le (cv + 2 * t3 n ω.2) (-(2 * t3 n ω.2))
      rw [add_neg_cancel_right, abs_neg, abs_mul, abs_of_pos (a := (2 : ℝ)) zero_lt_two] at htri
      exact (show (1 / 2 : ℝ) ≤ |cv| * |cv + 2 * t3 n ω.2| by
        nlinarith [abs_nonneg (cv + 2 * t3 n ω.2)]).trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr (by exact_mod_cast hn1)))
    have hp : (calTestSampleP bgJoint (fun _ ↦ 1) n).real (Scal ×ˢ Stest) =
        νCal.real Scal * (νTest n).real Stest := by
      simp only [Measure.real, calTestSampleP_def, Measure.prod_prod, ENNReal.toReal_mul]; rfl
    have hMono : (calTestSampleP bgJoint (fun _ ↦ 1) n).real (Scal ×ˢ Stest) ≤
        (calTestSampleP bgJoint (fun _ ↦ 1) n).real _ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSubEvent)
    have hBad := hN n hnN; rw [hp] at hMono
    linarith [mul_le_mul_of_nonneg_left hStestGe hp0.le]
  exact ⟨calTestSampleΩ E (fun _ ↦ 1), inferInstance, calTestSampleP bgJoint (fun _ ↦ 1), hProb,
    fun _ k ω ↦ ω.1 k, fun _ i ω ↦ ω.2 i, isProb_bgJoint, hInn, bgM_lip, hmFactor, hRedFactor,
    hCalLaw, hCalIndep, hZLaw, hZIndep, hCross, hRegFull, hRegRed, hZeroRate, hZeroB2, hZeroRate,
    hTSI, hBias, hNotLin⟩

/-- Joint non-degenerate bivariate Gaussian witness (`nCal n = (n + 1) ^ 2`, `mHat n ≠ m`,
`νHat n ≠ ν`) simultaneously instantiating positive `totalSobolIndex = 3`, strictly positive
asymptotic influence variance, all four quadratic-loss regularity conditions on full and reduced
predictor classes, nonparametric asymptotic linearity, and Gaussian convergence in distribution. -/
theorem quadraticLoss_gaussian_asymptoticEfficiency_witness :
    let β : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      bivariateGaussianMeasure.map fun p ↦ (p.1, ⟪p.1, β⟫ + p.2)
    let sqL : ℝ → ℝ → ℝ := fun a b ↦ (a - b) ^ 2
    let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪x, β⟫
    let mMinus : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ := fun u ↦ 2 * u ⟨1, by decide⟩
    let ν : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ :=
      gaussianCoordRegMean 0 0 bivariateGaussianCov
    let mHat : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n x ↦ ⟪x, β⟫ + (1 / ((n : ℝ) + 1)) * x 0
    let νHat : ℕ → EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ :=
      fun n u ↦ ν u + (1 / ((n : ℝ) + 1)) * u ⟨1, by decide⟩
    let nCal : ℕ → ℕ := fun n ↦ (n + 1) ^ 2
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n))
      (XCal : ∀ n, Fin (nCal n) → Ω n → EuclideanSpace ℝ (Fin 2))
      (ZTest : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin 2) × ℝ)
      (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (G : Ω' → ℝ),
      IsProbabilityMeasure P₀ ∧ (∀ n, mHat n ≠ m) ∧ (∀ n, νHat n ≠ ν) ∧
      totalSobolIndex P₀ Prod.fst Prod.snd 0 sqL m mMinus = 3 ∧
      0 < ∫ z, tsiInfluenceFunction sqL m (fun x ↦ mMinus (dropCoord 0 x)) P₀ z ^ 2 ∂P₀ ∧
      (HasSecondOrderLossOptimality sqL (FactoringL2Class P₀ id) P₀
          (fun d ↦ l2PredDist P₀ d 0) m ∧
        HasUniformLossGateauxDiff sqL (FactoringL2Class P₀ id) (BoundedDensityClass P₀) P₀
          (fun d ↦ l2PredDist P₀ d 0) m ∧
        HasLipschitzRiskMinimizer sqL (FactoringL2Class P₀ id) (BoundedDensityClass P₀) P₀
          (fun d ↦ l2PredDist P₀ d 0) m ∧
        HasContinuousLossGateauxDeriv sqL (FactoringL2Class P₀ id) (BoundedDensityClass P₀) P₀
          (fun d ↦ l2PredDist P₀ d 0) m) ∧
      (HasSecondOrderLossOptimality sqL (FactoringL2Class P₀ (dropCoord 0)) P₀
          (fun d ↦ l2PredDist P₀ d 0) (fun x ↦ mMinus (dropCoord 0 x)) ∧
        HasUniformLossGateauxDiff sqL (FactoringL2Class P₀ (dropCoord 0))
          (BoundedDensityClass P₀) P₀ (fun d ↦ l2PredDist P₀ d 0)
          (fun x ↦ mMinus (dropCoord 0 x)) ∧
        HasLipschitzRiskMinimizer sqL (FactoringL2Class P₀ (dropCoord 0))
          (BoundedDensityClass P₀) P₀ (fun d ↦ l2PredDist P₀ d 0)
          (fun x ↦ mMinus (dropCoord 0 x)) ∧
        HasContinuousLossGateauxDeriv sqL (FactoringL2Class P₀ (dropCoord 0))
          (BoundedDensityClass P₀) P₀ (fun d ↦ l2PredDist P₀ d 0)
          (fun x ↦ mMinus (dropCoord 0 x))) ∧
      HasLaw G (gaussianReal 0 ⟨∫ z, tsiInfluenceFunction sqL m
        (fun x ↦ mMinus (dropCoord 0 x)) P₀ z ^ 2 ∂P₀, integral_nonneg fun _ ↦ sq_nonneg _⟩) P' ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ √(n : ℝ) *
        |sobolCpiEstimator 0 sqL (mHat n) (νHat n) (fun i ↦ (ZTest n i ω).1)
            (fun _ k ↦ XCal n k ω) (fun i ↦ (ZTest n i ω).2) -
          totalSobolIndex P₀ Prod.fst Prod.snd 0 sqL m mMinus - (1 / (n : ℝ)) * ∑ i : Fin n,
            tsiInfluenceFunction sqL m (fun x ↦ mMinus (dropCoord 0 x)) P₀ (ZTest n i ω)|})
        atTop (𝓝 0)) ∧
      TendstoInDistribution (fun n ω ↦ √((n + 1 : ℕ) : ℝ) *
        (sobolCpiEstimator 0 sqL (mHat (n + 1)) (νHat (n + 1)) (fun i ↦ (ZTest (n + 1) i ω).1)
            (fun _ k ↦ XCal (n + 1) k ω) (fun i ↦ (ZTest (n + 1) i ω).2) -
          totalSobolIndex P₀ Prod.fst Prod.snd 0 sqL m mMinus))
        atTop G (fun n ↦ P (n + 1)) P' := by
  intro β P₀ sqL m mMinus ν mHat νHat nCal; let _ := isProb_bgJoint
  have hResM := hasLaw_gaussianReal_zero_moments hasLaw_res_bgJoint
  have hX0M := hasLaw_gaussianReal_zero_moments (hasLaw_coord_bgJoint 0)
  have hX1M := hasLaw_gaussianReal_zero_moments (hasLaw_coord_bgJoint 1)
  obtain ⟨hInn, hmL2, hYL2, hFull4, hRed4, hmMinusEq, hmFactor, hRegFull, hRegRed, hTSI,
    hPhiL2, hPhiPos⟩ := bgJoint_model_props
  obtain ⟨hProb, hCalLaw, hCalIndep, hZLaw, hZIndep, hCross⟩ := calTestSample_laws bgJoint nCal
  have hmMinusMeas : Measurable bgMMinus := measurable_const.mul (measurable_eval_euclideanSpace _)
  have hmMinusL2 : MemLp (fun z : bgE × ℝ ↦ bgMMinus (dropCoord 0 z.1)) 2 bgJoint :=
    hX1M.1.const_mul 2
  let mH : ℕ → bgE → ℝ := fun n x ↦ bgM x + (1 / ((n : ℝ) + 1)) * x 0
  let νH : ℕ → bgRedE → ℝ := fun n u ↦ bgNu u + (1 / ((n : ℝ) + 1)) * u ⟨1, by decide⟩
  have hmHatNe (n : ℕ) : mH n ≠ bgM := fun h ↦ by
    have hv := congrFun h !₂[1, 0]; dsimp [mH] at hv
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp at hv; linarith
  have hνHatNe (n : ℕ) : νH n ≠ bgNu := fun h ↦ by
    let u1 : bgRedE := EuclideanSpace.single ⟨1, by decide⟩ 1
    have hv := congrFun h u1; simp [νH, u1] at hv
    linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
  have hmHatLip (n : ℕ) : LipschitzWith 4 (mH n) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hm := bgM_lip.dist_le_mul x y; rw [Real.dist_eq] at hm ⊢
    have h0 : |x 0 - y 0| ≤ dist x y := by
      rw [show x 0 - y 0 = (x - y) 0 from rfl, ← Real.norm_eq_abs, dist_eq_norm]
      exact PiLp.norm_apply_le (x - y) 0
    have hc1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hpart : |(1 / ((n : ℝ) + 1)) * (x 0 - y 0)| ≤ dist x y := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)).trans (by simpa using h0)
    rw [show mH n x - mH n y = (bgM x - bgM y) + (1 / ((n : ℝ) + 1)) * (x 0 - y 0) by
      dsimp [mH]; ring]
    have htri := abs_add_le (bgM x - bgM y) ((1 / ((n : ℝ) + 1)) * (x 0 - y 0))
    push_cast at hm ⊢; linarith
  have hmDiffL2 (n : ℕ) : MemLp (fun z : bgE × ℝ ↦ mH n z.1 - bgM z.1) 2 bgJoint :=
    (hX0M.1.const_mul (1 / ((n : ℝ) + 1))).ae_eq (.of_forall fun z ↦ by dsimp [mH]; ring)
  have hνDiffL2 (n : ℕ) :
      MemLp (fun z : bgE × ℝ ↦ νH n (dropCoord 0 z.1) - bgNu (dropCoord 0 z.1)) 2 bgJoint :=
    (hX1M.1.const_mul (1 / ((n : ℝ) + 1))).ae_eq (.of_forall fun z ↦ by dsimp [νH]; simp)
  have hmHatF (n : ℕ) : mH n ∈ FactoringL2Class bgJoint id :=
    ⟨(hmHatLip n).continuous.measurable, ((hmDiffL2 n).add hmL2).ae_eq (.of_forall fun _ ↦ by
      dsimp [mH]; ring), _, (hmHatLip n).continuous.measurable, rfl⟩
  have hnCal1 (n : ℕ) : 1 ≤ nCal n := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
  let αn : ℕ → ℝ := fun n ↦ (2 + 1 / ((n : ℝ) + 1)) * (1 / 2 + 1 / ((n : ℝ) + 1)) - 1
  let βn : ∀ n, (Fin (nCal n) → bgE) → ℝ := fun n xCal ↦ (2 + 1 / ((n : ℝ) + 1)) *
    ((1 / (nCal n : ℝ)) * ∑ k : Fin (nCal n), ((xCal k).ofLp 0 - νH n (dropCoord 0 (xCal k))))
  have hRedAff (n : ℕ) (xCal : Fin (nCal n) → bgE) (x : bgE) :
      sobolCpiReducedPred 0 (mH n) (νH n) xCal x =
        bgMMinus (dropCoord 0 x) + (αn n * x 1 + βn n xCal) := by
    rw [sobolCpiReducedPred_linear_two_eq (hnCal1 n) (c := 2 + 1 / ((n : ℝ) + 1))
      (d := 1 / 2 + 1 / ((n : ℝ) + 1)) (fun y ↦ by dsimp [mH]; rw [bgM_eq]; ring)
      (fun u ↦ by dsimp [νH]; rw [bgNu_eq]; ring) xCal x]; dsimp [bgMMinus, αn, βn]; ring
  have hRedF (n : ℕ) (xCal : Fin (nCal n) → bgE) :
      sobolCpiReducedPred 0 (mH n) (νH n) xCal ∈ FactoringL2Class bgJoint (dropCoord 0) := by
    let g : bgRedE → ℝ := fun u ↦ bgMMinus u + (αn n * u ⟨1, by decide⟩ + βn n xCal)
    have hgM : Measurable g := hmMinusMeas.add
      ((measurable_const.mul (measurable_eval_euclideanSpace _)).add measurable_const)
    have heq : sobolCpiReducedPred 0 (mH n) (νH n) xCal = g ∘ dropCoord 0 := by
      ext x; rw [hRedAff]; simp [g]
    exact ⟨heq ▸ hgM.comp (measurable_dropCoord 0), (hmMinusL2.add ((hX1M.1.const_mul _).add
      (memLp_const _))).ae_eq (.of_forall fun z ↦ (hRedAff n xCal z.1).symm), g, hgM, heq⟩
  have hSqrtDiv : Tendsto (fun n : ℕ ↦ √(n : ℝ) * (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ by positivity) fun n ↦ ?_
    have hle : √(n : ℝ) ≤ (n : ℝ) + 1 := (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ n + 1)).symm ▸
      Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans_eq
      (by field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0)])
  have hQRate : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 4 : ℝ)) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
    by simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hSqrtDiv).congr fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [sqrt_mul_sq_eq_quarter_pow_sq, Real.sqrt_sq (by positivity)]
  have hB1 : HasQuarterRootRate (calTestSampleP bgJoint nCal) (fun d ↦ l2PredDist bgJoint d 0)
      (fun n _ ↦ mH n) bgM :=
    hasQuarterRootRate_const _ (hQRate.congr fun n ↦ by
      rw [l2PredDist_def, l2PredSqDist_def, show (fun z : bgE × ℝ ↦ (mH n z.1 - bgM z.1) ^ 2) =
        fun z ↦ (1 / ((n : ℝ) + 1)) ^ 2 * z.1 0 ^ 2 by ext z; dsimp [mH]; ring,
        integral_const_mul, hX0M.2.2.2, NNReal.coe_one, mul_one, Real.sqrt_sq (by positivity)])
  have hB3 : HasQuarterRootRate (calTestSampleP bgJoint nCal) (fun d ↦ l2PredDist bgJoint d 0)
      (fun n _ x ↦ νH n (dropCoord 0 x)) (fun x ↦ bgNu (dropCoord 0 x)) :=
    hasQuarterRootRate_const _ (hQRate.congr fun n ↦ by
      have hsub (z : bgE × ℝ) : νH n (dropCoord 0 z.1) - bgNu (dropCoord 0 z.1) =
          (1 / ((n : ℝ) + 1)) * z.1 1 := by dsimp [νH]; simp
      rw [l2PredDist_def, l2PredSqDist_def, show (fun z : bgE × ℝ ↦ (νH n (dropCoord 0 z.1) -
        bgNu (dropCoord 0 z.1)) ^ 2) = fun z ↦ (1 / ((n : ℝ) + 1)) ^ 2 * z.1 1 ^ 2 by
        ext z; rw [hsub z]; ring, integral_const_mul, hX1M.2.2.2, NNReal.coe_one, mul_one,
        Real.sqrt_sq (by positivity)])
  have hnCalRate : Tendsto (fun n : ℕ ↦ √(n : ℝ) / (nCal n : ℝ)) atTop (𝓝 0) :=
    hSqrtDiv.congr fun n ↦ by
      dsimp [nCal]; push_cast; field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0)]
  have hB2Full : HasWeakInfluenceConsistency (calTestSampleP bgJoint nCal) sqLoss bgJoint
      (fun n _ ↦ mH n) bgM :=
    hasWeakInfluenceConsistency_sq_affine_shift _ (g := fun x ↦ x 0)
      (αn := fun n ↦ 1 / ((n : ℝ) + 1)) (βn := fun _ _ ↦ 0)
      (fun n _ ↦ (hmHatLip n).continuous.measurable) hmFactor.1 hYL2 hmL2 hFull4 hX0M.1
      (integrable_pow_four_of_memLp hX0M.2.1) hX0M.2.2.1 (by simpa using hX0M.2.2.2)
      (fun _ _ _ ↦ by dsimp [mH]; ring) tendsto_one_div_add_atTop_nhds_zero_nat hB1
  have hνHatMeas (n : ℕ) : Measurable (νH n) :=
    hInn.1.add (measurable_const.mul (measurable_eval_euclideanSpace _))
  have hB1Red := hasQuarterRootRate_sobolCpiReducedPred_of_lipschitzWith
    (calTestSampleP bgJoint nCal) 0 (Θ := fun _ ↦ Unit) (θHat := fun _ _ ↦ ())
    (mHatParam := fun n _ ↦ mH n) (νHatParam := fun n _ ↦ νH n) (XCal := fun n k ω ↦ ω.1 k)
    hnCal1 hInn hResM.1 bgM_lip (fun n _ ↦ hmHatLip n) hmMinusMeas hmL2 hmMinusEq
    (fun _ ↦ measurable_const) (fun n ↦ (hmHatLip n).continuous.measurable.comp measurable_snd)
    (fun n ↦ (hνHatMeas n).comp measurable_snd)
    (fun _ k ↦ (measurable_pi_apply k).comp measurable_fst) hCalLaw hCalIndep
    (fun _ ↦ indepFun_const_left () _) (fun n _ ↦ hνDiffL2 n) (fun n _ ↦ hmDiffL2 n) hB1 hB3
    hnCalRate
  have hαTend : Tendsto αn atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [αn] using ((tendsto_const_nhds (x := (2 : ℝ)).add h1).mul
      (tendsto_const_nhds (x := (1 / 2 : ℝ)).add h1)).sub_const 1
  have hB2Red : HasWeakInfluenceConsistency (calTestSampleP bgJoint nCal) sqLoss bgJoint
      (fun n ω ↦ sobolCpiReducedPred 0 (mH n) (νH n) ω.1)
      (fun x ↦ bgMMinus (dropCoord 0 x)) :=
    hasWeakInfluenceConsistency_sq_affine_shift _ (g := fun x ↦ x 1) (αn := αn)
      (βn := fun n ω ↦ βn n ω.1) (fun n ω ↦ (hRedF n ω.1).1)
      (hmMinusMeas.comp (measurable_dropCoord 0)) hYL2 hmMinusL2 hRed4 hX1M.1
      (integrable_pow_four_of_memLp hX1M.2.1) hX1M.2.2.1 (by simpa using hX1M.2.2.2)
      (fun n ω x ↦ hRedAff n ω.1 x) hαTend hB1Red
  let vIF : ℝ≥0 := ⟨∫ z, bgIF z ^ 2 ∂bgJoint, integral_nonneg fun _ ↦ sq_nonneg _⟩
  have hGLaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 vIF) (gaussianReal 0 vIF) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hEstM (n : ℕ) : AEMeasurable (fun ω : calTestSampleΩ bgE nCal n ↦ sobolCpiEstimator 0
      sqLoss (mH n) (νH n) (fun i ↦ (ω.2 i).1) (fun _ k ↦ ω.1 k) (fun i ↦ (ω.2 i).2))
      (calTestSampleP bgJoint nCal n) := by
    simp_rw [sobolCpiEstimator_const_cal_eq]
    have := (hmHatLip n).continuous.measurable; have := hνHatMeas n
    exact (show Measurable _ by fun_prop).aemeasurable
  have hEff := sobolCpi_nonparametric_efficiency_of_lipschitzWith
    (calTestSampleP bgJoint nCal) (gaussianReal 0 vIF) 0
    (FFull := FactoringL2Class bgJoint id) (FRed := FactoringL2Class bgJoint (dropCoord 0))
    (M := BoundedDensityClass bgJoint)
    hnCal1 (mem_boundedDensityClass_self bgJoint) hInn hResM.1 bgM_lip
    (fun n _ ↦ hmHatLip n) hmMinusMeas hmL2 hmMinusEq hmFactor
    ⟨hmMinusMeas.comp (measurable_dropCoord 0), hmMinusL2, bgMMinus, hmMinusMeas, rfl⟩
    (fun n _ ↦ hmHatF n) (fun n _ xCal ↦ hRedF n xCal) (hmL2.sub hYL2).integrable_sq
    (by fun_prop) (fun n _ ↦ ((hmHatF n).2.1.sub hYL2).integrable_sq)
    (fun n ↦ by have := (hmHatLip n).continuous.measurable; fun_prop)
    (hmMinusL2.sub hYL2).integrable_sq (by fun_prop)
    (fun n _ xCal ↦ ((hRedF n xCal).2.1.sub hYL2).integrable_sq)
    (fun n ↦ by have := (hmHatLip n).continuous.measurable; have := hνHatMeas n; fun_prop)
    hEstM (fun _ ↦ measurable_const)
    (fun n ↦ (hmHatLip n).continuous.measurable.comp measurable_snd)
    (fun n ↦ (hνHatMeas n).comp measurable_snd)
    (fun _ k ↦ (measurable_pi_apply k).comp measurable_fst) hCalLaw hCalIndep
    (fun _ ↦ indepFun_const_left () _) (fun _ i ↦ (measurable_pi_apply i).comp measurable_snd)
    hZLaw hZIndep (fun n ↦ (hCross n).comp (measurable_const.prodMk measurable_id) measurable_id)
    (fun n _ ↦ hνDiffL2 n) (fun n _ ↦ hmDiffL2 n)
    hRegFull.1 hRegFull.2.1 hRegFull.2.2.1 hRegFull.2.2.2
    hRegRed.1 hRegRed.2.1 hRegRed.2.2.1 hRegRed.2.2.2
    hB1 hB2Full hB2Red hB3 hnCalRate hPhiL2 hGLaw
  exact ⟨calTestSampleΩ bgE nCal, inferInstance, calTestSampleP bgJoint nCal, hProb,
    fun _ k ω ↦ ω.1 k, fun _ i ω ↦ ω.2 i, ℝ, inferInstance, gaussianReal 0 vIF, inferInstance, id,
    isProb_bgJoint, hmHatNe, hνHatNe, hTSI, hPhiPos, hRegFull, hRegRed, hGLaw, hEff.2.1,
    hEff.2.2⟩

end BivariateGaussianCounterexampleAndWitness
end Papers.arxiv_2501_17520
end
