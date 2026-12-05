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

public import Papers.arxiv_2501_17520.EfficiencyPlugIn
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Monte Carlo Calibration Decomposition and Quarter-Root Rate (`arXiv:2501.17520`)

Monte Carlo conditional-sampling reduced predictor (`sobolCpiReducedPred`,
`sobolCpiReducedPred_eq_comp_dropCoord`, `measurable_sobolCpiReducedPred`,
`sobolCpiReducedPred_linear_two_eq`), shared-calibration loss decompositions and product spaces
(`sobolCpiEstimator_const_cal_eq`, `sobolCpiEstimator_const_cal_sq_shift_eq`,
`calTestSampleΩ`, `calTestSampleP`, `calTestSample_laws`,
`integral_sobolCpiEstimator_const_cal_sq_shift_eq`), three-term `L²(P₀)` triangle inequality
(`sobolCpiReducedPred_l2PredDist_le`), exact `1 / nCal` calibration variance
(`sobolCpiReducedPred_term3_expectation_eq`), quarter-root convergence rate
(`hasQuarterRootRate_sobolCpiReducedPred`,
`hasQuarterRootRate_sobolCpiReducedPred_of_lipschitzWith`),
and affine-shift weak influence consistency (`hasWeakInfluenceConsistency_sq_affine_shift`) for
Appendix E (`\label{sect:proofTheo}`, lines 1234–1255) and Appendix I (line 1442) of
`arXiv:2501.17520`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17520

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Monte Carlo conditional-sampling calibration rate -/

section MonteCarloCalibration
private abbrev ESp (ι : Type*) : Type _ := EuclideanSpace ℝ ι
private abbrev sqL (a b : ℝ) : ℝ := (a - b) ^ 2
private lemma integral_comp_measurePreserving_real {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  rw [← integral_map hf.measurable.aemeasurable (hf.map_eq ▸ hg), hf.map_eq]
private lemma isProb_fst_map {α : Type*} [MeasurableSpace α] (P₀ : Measure (α × ℝ))
    [IsProbabilityMeasure P₀] : IsProbabilityMeasure (P₀.map Prod.fst) :=
  ⟨by rw [Measure.map_apply measurable_fst .univ]; exact measure_univ⟩

section CalibrationGeneral
variable {ι : Type*}

/-- Monte Carlo conditional-sampling reduced predictor averaging `mHat` over `nCal` draws. -/
noncomputable def sobolCpiReducedPred {nCal : ℕ} (j : ι) (mHat : EuclideanSpace ℝ ι → ℝ)
    (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ) (xCal : Fin nCal → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / (nCal : ℝ)) * ∑ k : Fin nCal, mHat (cpiSample j νHat x (xCal k))
/-- Definitional equality for `sobolCpiReducedPred`. -/
theorem sobolCpiReducedPred_def {nCal : ℕ} (j : ι) (mHat : EuclideanSpace ℝ ι → ℝ)
    (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ) (xCal : Fin nCal → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : sobolCpiReducedPred j mHat νHat xCal x =
      (1 / (nCal : ℝ)) * ∑ k : Fin nCal, mHat (cpiSample j νHat x (xCal k)) := rfl
/-- `sobolCpiReducedPred` depends on `x` solely through `dropCoord j x`. -/
theorem sobolCpiReducedPred_eq_comp_dropCoord {nCal : ℕ} (j : ι) (mHat : EuclideanSpace ℝ ι → ℝ)
    (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ) (xCal : Fin nCal → EuclideanSpace ℝ ι) :
    sobolCpiReducedPred j mHat νHat xCal =
      (fun u ↦ (1 / (nCal : ℝ)) * ∑ k : Fin nCal,
        mHat (reassembleCoord j u (νHat u + (xCal k j - νHat (dropCoord j (xCal k)))))) ∘
        dropCoord j := by
  ext x; simp only [Function.comp_apply, sobolCpiReducedPred_def, cpiSample_eq_reassembleCoord]
/-- Joint measurability of `sobolCpiReducedPred` in `(xCal, x)`. -/
@[fun_prop] theorem measurable_sobolCpiReducedPred {nCal : ℕ} (j : ι)
    {mHat : EuclideanSpace ℝ ι → ℝ} {νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hm : Measurable mHat) (hν : Measurable νHat) :
    Measurable (fun p : (Fin nCal → EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦
      sobolCpiReducedPred j mHat νHat p.1 p.2) := by
  simp only [sobolCpiReducedPred_def]; fun_prop
/-- With a shared calibration pool `xCal`, `sobolCpiEstimator` splits into reduced and full losses.
-/
theorem sobolCpiEstimator_const_cal_eq {n nCal : ℕ} (j : ι) (ℓ : ℝ → ℝ → ℝ)
    (mHat : EuclideanSpace ℝ ι → ℝ) (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x : Fin n → EuclideanSpace ℝ ι) (xCal : Fin nCal → EuclideanSpace ℝ ι) (y : Fin n → ℝ) :
    sobolCpiEstimator j ℓ mHat νHat x (fun _ k ↦ xCal k) y =
      (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (sobolCpiReducedPred j mHat νHat xCal (x i)) (y i) -
        (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (mHat (x i)) (y i) := by
  rw [sobolCpiEstimator_def, Finset.sum_sub_distrib, mul_sub]; rfl
/-- Quadratic-loss expansion of `sobolCpiEstimator` when `sobolCpiReducedPred` shifts `fRed` by `c`.
-/
theorem sobolCpiEstimator_const_cal_sq_shift_eq {n nCal : ℕ} (hn : 1 ≤ n) (j : ι)
    {mHat fRed : EuclideanSpace ℝ ι → ℝ} {νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {x : Fin n → EuclideanSpace ℝ ι} {xCal : Fin nCal → EuclideanSpace ℝ ι} {y : Fin n → ℝ}
    {c : ℝ} (hShift : ∀ u, sobolCpiReducedPred j mHat νHat xCal u = fRed u + c) :
    sobolCpiEstimator j (fun a b ↦ (a - b) ^ 2) mHat νHat x (fun _ k ↦ xCal k) y =
      ((1 / (n : ℝ)) * ∑ i : Fin n, ((fRed (x i) - y i) ^ 2 - (mHat (x i) - y i) ^ 2)) +
        c ^ 2 + (2 * c) * ((1 / (n : ℝ)) * ∑ i : Fin n, (fRed (x i) - y i)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [sobolCpiEstimator_const_cal_eq]
  have hsum : (∑ i : Fin n, (sobolCpiReducedPred j mHat νHat xCal (x i) - y i) ^ 2) -
      ∑ i : Fin n, (mHat (x i) - y i) ^ 2 =
      (∑ i : Fin n, ((fRed (x i) - y i) ^ 2 - (mHat (x i) - y i) ^ 2)) +
        (n : ℝ) * c ^ 2 + (2 * c) * ∑ i : Fin n, (fRed (x i) - y i) := by
    rw [← Finset.sum_sub_distrib, show (∑ i : Fin n,
        ((sobolCpiReducedPred j mHat νHat xCal (x i) - y i) ^ 2 - (mHat (x i) - y i) ^ 2)) =
        ∑ i : Fin n, ((((fRed (x i) - y i) ^ 2 - (mHat (x i) - y i) ^ 2) + c ^ 2) +
          (2 * c) * (fRed (x i) - y i)) from Finset.sum_congr rfl fun i _ ↦ by rw [hShift]; ring]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hn0]; linarith
/-- Independent product sample space `(Fin (nCal n) → α) × (Fin n → α × ℝ)` for calibration and test
draws. -/
abbrev calTestSampleΩ (α : Type*) (nCal : ℕ → ℕ) (n : ℕ) : Type _ :=
  (Fin (nCal n) → α) × (Fin n → α × ℝ)
/-- Product probability measure for independent calibration `XCal` and test `ZTest` samples. -/
noncomputable def calTestSampleP {α : Type*} [MeasurableSpace α] (P₀ : Measure (α × ℝ))
    (nCal : ℕ → ℕ) (n : ℕ) : Measure (calTestSampleΩ α nCal n) :=
  (Measure.pi fun _ : Fin (nCal n) ↦ P₀.map Prod.fst).prod (Measure.pi fun _ : Fin n ↦ P₀)
/-- Definitional equality for `calTestSampleP`. -/
theorem calTestSampleP_def {α : Type*} [MeasurableSpace α] (P₀ : Measure (α × ℝ))
    (nCal : ℕ → ℕ) (n : ℕ) : calTestSampleP P₀ nCal n =
      (Measure.pi fun _ : Fin (nCal n) ↦ P₀.map Prod.fst).prod (Measure.pi fun _ : Fin n ↦ P₀) :=
  rfl
/-- Probability, marginal `HasLaw`, and mutual/cross independence properties of `calTestSampleP`. -/
theorem calTestSample_laws {α : Type*} [MeasurableSpace α] (P₀ : Measure (α × ℝ))
    [IsProbabilityMeasure P₀] (nCal : ℕ → ℕ) :
    (∀ n, IsProbabilityMeasure (calTestSampleP P₀ nCal n)) ∧
    (∀ n k, HasLaw (fun ω : calTestSampleΩ α nCal n ↦ ω.1 k) (P₀.map Prod.fst)
      (calTestSampleP P₀ nCal n)) ∧
    (∀ n, iIndepFun (fun k (ω : calTestSampleΩ α nCal n) ↦ ω.1 k) (calTestSampleP P₀ nCal n)) ∧
    (∀ n i, HasLaw (fun ω : calTestSampleΩ α nCal n ↦ ω.2 i) P₀ (calTestSampleP P₀ nCal n)) ∧
    (∀ n, iIndepFun (fun i (ω : calTestSampleΩ α nCal n) ↦ ω.2 i) (calTestSampleP P₀ nCal n)) ∧
    (∀ n, IndepFun (Prod.fst : calTestSampleΩ α nCal n → _) Prod.snd
      (calTestSampleP P₀ nCal n)) := by
  have _ := isProb_fst_map P₀
  have hProb (n : ℕ) : IsProbabilityMeasure (calTestSampleP P₀ nCal n) := by
    dsimp [calTestSampleP]; infer_instance
  have hCalLaw (n : ℕ) (k : Fin (nCal n)) : HasLaw (fun ω : calTestSampleΩ α nCal n ↦ ω.1 k)
      (P₀.map Prod.fst) (calTestSampleP P₀ nCal n) :=
    ⟨((measurable_pi_apply k).comp measurable_fst).aemeasurable, by
      rw [show (fun ω : calTestSampleΩ α nCal n ↦ ω.1 k) = Function.eval k ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_pi_apply k) measurable_fst, calTestSampleP,
        Measure.map_fst_prod, measure_univ, one_smul, (measurePreserving_eval _ k).map_eq]⟩
  have hZLaw (n : ℕ) (i : Fin n) :
      HasLaw (fun ω : calTestSampleΩ α nCal n ↦ ω.2 i) P₀ (calTestSampleP P₀ nCal n) :=
    ⟨((measurable_pi_apply i).comp measurable_snd).aemeasurable, by
      rw [show (fun ω : calTestSampleΩ α nCal n ↦ ω.2 i) = Function.eval i ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply i) measurable_snd, calTestSampleP,
        Measure.map_snd_prod, measure_univ, one_smul, (measurePreserving_eval _ i).map_eq]⟩
  refine ⟨hProb, hCalLaw, fun n ↦ ?_, hZLaw, fun n ↦ ?_,
    fun _ ↦ indepFun_prod measurable_id measurable_id⟩
  · have _ := hProb n
    refine (iIndepFun_iff_map_fun_eq_pi_map fun k ↦
      ((measurable_pi_apply k).comp measurable_fst).aemeasurable).mpr ?_
    change (calTestSampleP P₀ nCal n).map Prod.fst =
      Measure.pi fun k : Fin (nCal n) ↦ (calTestSampleP P₀ nCal n).map (fun ω ↦ ω.1 k)
    rw [calTestSampleP, Measure.map_fst_prod, measure_univ, one_smul]
    exact congrArg Measure.pi (funext fun k ↦ (hCalLaw n k).map_eq.symm)
  · have _ := hProb n
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i ↦
      ((measurable_pi_apply i).comp measurable_snd).aemeasurable).mpr ?_
    change (calTestSampleP P₀ nCal n).map Prod.snd =
      Measure.pi fun i : Fin n ↦ (calTestSampleP P₀ nCal n).map (fun ω ↦ ω.2 i)
    rw [calTestSampleP, Measure.map_snd_prod, measure_univ, one_smul]
    exact congrArg Measure.pi (funext fun i ↦ (hZLaw n i).map_eq.symm)
/-- Expectation of `sobolCpiEstimator` under a mean-zero `L²` calibration shift `cCal` equals
`totalSobolIndex + ∫ cCal ^ 2`. -/
theorem integral_sobolCpiEstimator_const_cal_sq_shift_eq {n : ℕ} (hn : 1 ≤ n) (j : ι)
    {P₀ : Measure (EuclideanSpace ℝ ι × ℝ)} [IsProbabilityMeasure P₀]
    {mHat fRed : EuclideanSpace ℝ ι → ℝ} {νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {nCal : ℕ → ℕ} {cCal : (Fin (nCal n) → EuclideanSpace ℝ ι) → ℝ}
    (hYL2 : MemLp Prod.snd 2 P₀) (hmL2 : MemLp (fun z ↦ mHat z.1) 2 P₀)
    (hfRedL2 : MemLp (fun z ↦ fRed z.1) 2 P₀)
    (hcL2 : MemLp cCal 2 (Measure.pi fun _ : Fin (nCal n) ↦ P₀.map Prod.fst))
    (hcMean : ∫ a, cCal a ∂(Measure.pi fun _ : Fin (nCal n) ↦ P₀.map Prod.fst) = 0)
    (hShift : ∀ a u, sobolCpiReducedPred j mHat νHat a u = fRed u + cCal a) :
    ∫ ω : calTestSampleΩ (EuclideanSpace ℝ ι) nCal n, sobolCpiEstimator j (fun a b ↦ (a - b) ^ 2)
        mHat νHat (fun i ↦ (ω.2 i).1) (fun _ k ↦ ω.1 k) (fun i ↦ (ω.2 i).2)
        ∂calTestSampleP P₀ nCal n =
      (expectedLoss (fun a b ↦ (a - b) ^ 2) fRed P₀ -
          expectedLoss (fun a b ↦ (a - b) ^ 2) mHat P₀) +
        ∫ a, cCal a ^ 2 ∂(Measure.pi fun _ : Fin (nCal n) ↦ P₀.map Prod.fst) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have _ := isProb_fst_map P₀
  let νC := Measure.pi fun _ : Fin (nCal n) ↦ P₀.map Prod.fst
  let νT := Measure.pi fun _ : Fin n ↦ P₀
  let u0 : ESp ι × ℝ → ℝ := fun z ↦ (fRed z.1 - z.2) ^ 2 - (mHat z.1 - z.2) ^ 2
  let t3 : (Fin n → ESp ι × ℝ) → ℝ := fun b ↦ (1 / (n : ℝ)) * ∑ i : Fin n, (fRed (b i).1 - (b i).2)
  have hu01 : Integrable (fun z : ESp ι × ℝ ↦ (fRed z.1 - z.2) ^ 2) P₀ :=
    (hfRedL2.sub hYL2).integrable_sq
  have hu02 : Integrable (fun z : ESp ι × ℝ ↦ (mHat z.1 - z.2) ^ 2) P₀ :=
    (hmL2.sub hYL2).integrable_sq
  have hu0Int : Integrable u0 P₀ := hu01.sub hu02
  have hu0Mean : ∫ z, u0 z ∂P₀ = expectedLoss sqL fRed P₀ - expectedLoss sqL mHat P₀ := by
    dsimp [u0]; rw [integral_sub hu01 hu02, expectedLoss_def, expectedLoss_def]
  have ht1Int : Integrable (fun b : Fin n → ESp ι × ℝ ↦ (1 / (n : ℝ)) * ∑ i : Fin n, u0 (b i))
      νT := (integrable_finsetSum Finset.univ fun i _ ↦
    (measurePreserving_eval (fun _ : Fin n ↦ P₀) i).integrable_comp_of_integrable hu0Int).const_mul
      (1 / (n : ℝ))
  have hmpFst : MeasurePreserving Prod.fst (νC.prod νT) νC := measurePreserving_fst
  have hmpSnd : MeasurePreserving Prod.snd (νC.prod νT) νT := measurePreserving_snd
  have hp1 : Integrable (fun ω : calTestSampleΩ (ESp ι) nCal n ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, u0 (ω.2 i)) (νC.prod νT) :=
    hmpSnd.integrable_comp_of_integrable ht1Int
  have hp2 : Integrable (fun ω : calTestSampleΩ (ESp ι) nCal n ↦ cCal ω.1 ^ 2) (νC.prod νT) :=
    hmpFst.integrable_comp_of_integrable hcL2.integrable_sq
  have ht3Mem : MemLp t3 2 νT := (memLp_finsetSum Finset.univ fun i _ ↦
    (hfRedL2.sub hYL2).comp_measurePreserving (measurePreserving_eval _ i)).const_mul _
  have hp3 : Integrable (fun ω : calTestSampleΩ (ESp ι) nCal n ↦
      (2 * cCal ω.1) * t3 ω.2) (νC.prod νT) :=
    ((hcL2.comp_measurePreserving hmpFst).const_mul 2).integrable_mul
      (ht3Mem.comp_measurePreserving hmpSnd)
  have hI12 := integral_add (hp1.add hp2) hp3; have hI1 := integral_add hp1 hp2
  simp only [Pi.add_apply] at hI12 hI1
  simp_rw [sobolCpiEstimator_const_cal_sq_shift_eq hn j (hShift _)]
  change ∫ ω : calTestSampleΩ (ESp ι) nCal n, ((1 / (n : ℝ)) * ∑ i : Fin n, u0 (ω.2 i) +
    cCal ω.1 ^ 2) + (2 * cCal ω.1) * t3 ω.2 ∂(νC.prod νT) = _
  rw [hI12, hI1, integral_comp_measurePreserving_real (g := fun b ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
      u0 (b i)) hmpSnd ht1Int.aestronglyMeasurable,
    integral_comp_measurePreserving_real (g := fun a ↦ cCal a ^ 2) hmpFst
      hcL2.integrable_sq.aestronglyMeasurable,
    integral_prod_mul (μ := νC) (ν := νT) (fun a ↦ 2 * cCal a) t3,
    integral_const_mul (2 : ℝ) cCal, show (∫ a, cCal a ∂νC) = 0 from hcMean, mul_zero, zero_mul,
    add_zero, integral_const_mul, integral_finsetSum (f := fun i (b : Fin n → ESp ι × ℝ) ↦
      u0 (b i)) _ fun i _ ↦
        (measurePreserving_eval (fun _ : Fin n ↦ P₀) i).integrable_comp_of_integrable hu0Int]
  have hi (i : Fin n) : (∫ b : Fin n → ESp ι × ℝ, u0 (b i) ∂νT) =
      expectedLoss sqL fRed P₀ - expectedLoss sqL mHat P₀ :=
    (integral_comp_measurePreserving_real (measurePreserving_eval _ i)
      hu0Int.aestronglyMeasurable).trans hu0Mean
  rw [Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hn0]
/-- Affine evaluation of `sobolCpiReducedPred` at coordinate `0` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem sobolCpiReducedPred_linear_two_eq {nCal : ℕ} (hnCal : 1 ≤ nCal) {c d : ℝ}
    {m' : EuclideanSpace ℝ (Fin 2) → ℝ} {ν' : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ}
    (hm' : ∀ x, m' x = c * x 0 + x 1) (hν' : ∀ u, ν' u = d * u ⟨1, by decide⟩)
    (xCal : Fin nCal → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    sobolCpiReducedPred 0 m' ν' xCal x = (c * d + 1) * x 1 +
      c * ((1 / (nCal : ℝ)) * ∑ k : Fin nCal, ((xCal k).ofLp 0 - ν' (dropCoord 0 (xCal k)))) := by
  have hn0 : (nCal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hnCal)
  have hk (k : Fin nCal) : m' (cpiSample 0 ν' x (xCal k)) =
      (c * d + 1) * x 1 + c * ((xCal k).ofLp 0 - ν' (dropCoord 0 (xCal k))) := by
    rw [hm', cpiSample_def, hν' (dropCoord 0 x)]; simp; ring
  rw [sobolCpiReducedPred_def]; simp_rw [hk, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; field_simp [hn0]
/-- Three-term `L²(P₀)` triangle inequality decomposing `sobolCpiReducedPred` error via `(m, νHat)`.
-/
theorem sobolCpiReducedPred_l2PredDist_le {nCal : ℕ} {P₀ : Measure (EuclideanSpace ℝ ι × ℝ)}
    (j : ι) {mHat m : EuclideanSpace ℝ ι → ℝ} {νHat ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {xCal : Fin nCal → EuclideanSpace ℝ ι}
    (h12 : MemLp (fun z ↦ sobolCpiReducedPred j mHat νHat xCal z.1 -
      sobolCpiReducedPred j m νHat xCal z.1) 2 P₀)
    (h23 : MemLp (fun z ↦ sobolCpiReducedPred j m νHat xCal z.1 -
      sobolCpiReducedPred j m ν xCal z.1) 2 P₀)
    (h30 : MemLp (fun z ↦ sobolCpiReducedPred j m ν xCal z.1 - mMinus (dropCoord j z.1)) 2 P₀) :
    l2PredDist P₀ (sobolCpiReducedPred j mHat νHat xCal) (fun x ↦ mMinus (dropCoord j x)) ≤
      l2PredDist P₀ (sobolCpiReducedPred j mHat νHat xCal) (sobolCpiReducedPred j m νHat xCal) +
      l2PredDist P₀ (sobolCpiReducedPred j m νHat xCal) (sobolCpiReducedPred j m ν xCal) +
      l2PredDist P₀ (sobolCpiReducedPred j m ν xCal) (fun x ↦ mMinus (dropCoord j x)) := by
  linarith [l2PredDist_triangle (h := fun x ↦ mMinus (dropCoord j x))
    ((h12.add h23).ae_eq (.of_forall fun z ↦ by dsimp; ring)) h30, l2PredDist_triangle h12 h23]
private lemma avg_sq_le_avg_sq {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℝ) :
    ((1 / (n : ℝ)) * ∑ k : Fin n, d k) ^ 2 ≤ (1 / (n : ℝ)) * ∑ k : Fin n, d k ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d fun _ ↦ (1 : ℝ)
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcs
  rw [one_div, mul_pow, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hn_pos)]
  exact hcs.trans_eq (by field_simp [hn_pos.ne'])
private lemma identDistrib_cpiSample_prod {P₀ : Measure (ESp ι × ℝ)} [IsProbabilityMeasure P₀]
    {j : ι} {ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hInn : HasAdditiveInnovation P₀ Prod.fst j ν) :
    IdentDistrib (fun p : (ESp ι × ℝ) × ESp ι ↦ cpiSample j ν p.1.1 p.2) (fun p ↦ p.1.1)
      (P₀.prod (P₀.map Prod.fst)) (P₀.prod (P₀.map Prod.fst)) := by
  let μX := P₀.map Prod.fst; have hν := hInn.1; have _ := isProb_fst_map P₀
  have hId : IdentDistrib (fun p : (ESp ι × ℝ) × ESp ι ↦ p.1.1) Prod.snd (P₀.prod μX)
      (P₀.prod μX) :=
    ⟨by fun_prop, measurable_snd.aemeasurable, by
      rw [show (fun p : (ESp ι × ℝ) × ESp ι ↦ p.1.1) = Prod.fst ∘ Prod.fst from rfl,
        ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
        one_smul, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hInnQ : HasAdditiveInnovation (P₀.prod μX) (fun p ↦ p.1.1) j ν := by
    let r : ESp ι × ℝ → ℝ := fun z ↦ z.1 j - ν (dropCoord j z.1)
    let u := fun z : ESp ι × ℝ ↦ dropCoord j z.1
    have hr : Measurable r := ((measurable_eval_euclideanSpace j).comp measurable_fst).sub
      (hν.comp ((measurable_dropCoord j).comp measurable_fst))
    have hu : Measurable u := (measurable_dropCoord j).comp measurable_fst
    refine ⟨hν, ?_, (integral_comp_measurePreserving_real
      ⟨measurable_fst, by simp⟩ hr.aestronglyMeasurable).trans hInn.2.2⟩
    change IndepFun (r ∘ Prod.fst) (u ∘ Prod.fst) (P₀.prod μX)
    rw [indepFun_iff_map_prod_eq_prod_map_map (hr.comp measurable_fst).aemeasurable
      (hu.comp measurable_fst).aemeasurable,
      show (fun p : (ESp ι × ℝ) × ESp ι ↦ ((r ∘ Prod.fst) p, (u ∘ Prod.fst) p)) =
        (fun z ↦ (r z, u z)) ∘ Prod.fst from rfl,
      ← Measure.map_map (hr.prodMk hu) measurable_fst, ← Measure.map_map hr measurable_fst,
      ← Measure.map_map hu measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    exact (indepFun_iff_map_prod_eq_prod_map_map hr.aemeasurable hu.aemeasurable).mp hInn.2.1
  exact hasLaw_cpiSample_of_hasAdditiveInnovation hInnQ hId
    ((indepFun_prod measurable_id measurable_id).comp measurable_fst measurable_id)
    (by fun_prop) measurable_snd
private lemma measurePreserving_cal_pair {nCal : ℕ} (P₀ : Measure (ESp ι × ℝ))
    [IsProbabilityMeasure P₀] (k : Fin nCal) :
    MeasurePreserving (fun q : (Fin nCal → ESp ι) × (ESp ι × ℝ) ↦ (q.2, q.1 k))
      ((Measure.pi fun _ : Fin nCal ↦ P₀.map Prod.fst).prod P₀) (P₀.prod (P₀.map Prod.fst)) := by
  let μX := P₀.map Prod.fst; let νCal := Measure.pi fun _ : Fin nCal ↦ μX
  have _ : IsProbabilityMeasure μX :=
    ⟨by rw [Measure.map_apply measurable_fst .univ]; exact measure_univ⟩
  refine ⟨by fun_prop, ?_⟩
  have hind : IndepFun Prod.snd (fun q : (Fin nCal → ESp ι) × (ESp ι × ℝ) ↦ q.1 k) (νCal.prod P₀) :=
    (indepFun_prod measurable_id measurable_id).symm.comp measurable_id (measurable_pi_apply k)
  change (νCal.prod P₀).map
    (fun q ↦ (Prod.snd q, (fun q' : (Fin nCal → ESp ι) × (ESp ι × ℝ) ↦ q'.1 k) q)) = P₀.prod μX
  rw [hind.map_prod_eq_prod_map_map measurable_snd.aemeasurable (by fun_prop),
    Measure.map_snd_prod, measure_univ, one_smul,
    show (fun q : (Fin nCal → ESp ι) × (ESp ι × ℝ) ↦ q.1 k) = Function.eval k ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply k) measurable_fst, Measure.map_fst_prod, measure_univ,
    one_smul, (measurePreserving_eval (fun _ : Fin nCal ↦ μX) k).map_eq]
/-- Exact Monte Carlo calibration variance `= l2PredSqDist P₀ m (mMinus ∘ dropCoord j) / nCal`. -/
theorem sobolCpiReducedPred_term3_expectation_eq {nCal : ℕ} (hnCal : 1 ≤ nCal)
    {P₀ : Measure (EuclideanSpace ℝ ι × ℝ)} [IsProbabilityMeasure P₀] (j : ι)
    {m : EuclideanSpace ℝ ι → ℝ} {mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hInn : HasAdditiveInnovation P₀ Prod.fst j ν) (hmMeas : Measurable m)
    (hmMinusMeas : Measurable mMinus) (hmL2 : MemLp (fun z ↦ m z.1) 2 P₀)
    (hmMinusEq : P₀[fun z ↦ m z.1 |
      MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1) inferInstance] =ᵐ[P₀]
      fun z ↦ mMinus (dropCoord j z.1)) :
    ∫ xCal, l2PredSqDist P₀ (sobolCpiReducedPred j m ν xCal) (fun x ↦ mMinus (dropCoord j x))
        ∂(Measure.pi fun _ : Fin nCal ↦ P₀.map Prod.fst) =
      l2PredSqDist P₀ m (fun x ↦ mMinus (dropCoord j x)) / (nCal : ℝ) := by
  let μX := P₀.map Prod.fst; have hν := hInn.1
  have _ : IsProbabilityMeasure μX :=
    ⟨by rw [Measure.map_apply measurable_fst .univ]; exact measure_univ⟩
  let νCal := Measure.pi fun _ : Fin nCal ↦ μX; let Q₂ := P₀.prod μX
  have hmpFst : MeasurePreserving Prod.fst Q₂ P₀ := ⟨measurable_fst, by simp [Q₂]⟩
  have hn_pos : (0 : ℝ) < nCal := by exact_mod_cast hnCal
  have hIdCpi := identDistrib_cpiSample_prod hInn
  have hmMinusL2 : MemLp (fun z : ESp ι × ℝ ↦ mMinus (dropCoord j z.1)) 2 P₀ :=
    (hmL2.condExp one_le_two).ae_eq hmMinusEq
  let w : ESp ι × ESp ι → ℝ := fun p ↦ m (cpiSample j ν p.1 p.2) - mMinus (dropCoord j p.1)
  have hwMeas : Measurable w := by fun_prop
  have hwQ2L2 : MemLp (fun p : (ESp ι × ℝ) × ESp ι ↦ w (p.1.1, p.2)) 2 Q₂ := by
    have heq : (fun p : (ESp ι × ℝ) × ESp ι ↦ w (p.1.1, p.2)) = fun p ↦ (fun x ↦ m x -
        mMinus (dropCoord j x)) (cpiSample j ν p.1.1 p.2) := by ext p; simp [w, dropCoord_cpiSample]
    exact heq ▸ (hIdCpi.comp (hmMeas.sub (hmMinusMeas.comp (measurable_dropCoord j)))).memLp_iff.mpr
      ((hmL2.sub hmMinusL2).comp_measurePreserving hmpFst)
  let gM : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ := fun v ↦
    ∫ x', (m (reassembleCoord j v (ν v + (x' j - ν (dropCoord j x')))) - mMinus v) ∂μX
  have hgMM : Measurable gM := (show Measurable (fun p : EuclideanSpace ℝ {l : ι // l ≠ j} × ESp ι ↦
    m (reassembleCoord j p.1 (ν p.1 + (p.2 j - ν (dropCoord j p.2)))) - mMinus p.1) from
    (hmMeas.comp ((measurable_reassembleCoord j).comp (measurable_fst.prodMk ((hν.comp
      measurable_fst).add (((measurable_eval_euclideanSpace j).comp measurable_snd).sub
        (hν.comp ((measurable_dropCoord j).comp measurable_snd))))))).sub
      (hmMinusMeas.comp measurable_fst)).stronglyMeasurable.integral_prod_right'.measurable
  let μW : ESp ι × ℝ → ℝ := fun z ↦ gM (dropCoord j z.1)
  have hμW_eq (x : ESp ι) : gM (dropCoord j x) = ∫ x', w (x, x') ∂μX := by
    simp only [gM, w, ← cpiSample_eq_reassembleCoord]
  have hμWL2 : MemLp μW 2 P₀ := by
    have hμWM : Measurable μW := by fun_prop
    refine (memLp_two_iff_integrable_sq hμWM.aestronglyMeasurable).mpr
      ((hwQ2L2.integrable_sq).integral_prod_left.mono' (hμWM.pow_const 2).aestronglyMeasurable ?_)
    filter_upwards [(hwQ2L2.integrable_sq).prod_right_ae] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hzM : MemLp (fun x' ↦ w (z.1, x')) 2 μX := (memLp_two_iff_integrable_sq
      (hwMeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hz
    have hv := variance_nonneg (fun x' ↦ w (z.1, x')) μX
    rw [variance_eq_sub hzM] at hv; simpa [μW, hμW_eq, Pi.pow_apply] using hv
  have hμWSqZero : ∫ z, μW z ^ 2 ∂P₀ = 0 := by
    let φ : ESp ι → ℝ := fun x ↦ gM (dropCoord j x) * (m x - mMinus (dropCoord j x))
    have hφ : Measurable φ := by fun_prop
    have hφInt : Integrable (fun p : (ESp ι × ℝ) × ESp ι ↦ φ (cpiSample j ν p.1.1 p.2)) Q₂ :=
      (hIdCpi.comp hφ).integrable_iff.mpr (((hμWL2.comp_measurePreserving hmpFst).integrable_mul
        ((hmL2.sub hmMinusL2).comp_measurePreserving hmpFst)).congr (.of_forall fun _ ↦ rfl))
    have h1 : ∫ z, μW z * μW z ∂P₀ = ∫ z, μW z * (m z.1 - mMinus (dropCoord j z.1)) ∂P₀ := calc
      ∫ z, μW z * μW z ∂P₀ = ∫ z, ∫ x', φ (cpiSample j ν z.1 x') ∂μX ∂P₀ :=
        integral_congr_ae (.of_forall fun z ↦ by
          dsimp [μW]; conv_lhs => rhs; rw [hμW_eq z.1]
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun x' ↦ by simp [φ, w, dropCoord_cpiSample]))
      _ = ∫ p, φ (cpiSample j ν p.1.1 p.2) ∂Q₂ := (integral_prod _ hφInt).symm
      _ = ∫ p, φ p.1.1 ∂Q₂ := (hIdCpi.comp hφ).integral_eq
      _ = ∫ z, μW z * (m z.1 - mMinus (dropCoord j z.1)) ∂P₀ :=
        integral_comp_measurePreserving_real (f := Prod.fst) (g := fun z : ESp ι × ℝ ↦ φ z.1)
          hmpFst (hφ.comp measurable_fst).aestronglyMeasurable
    have h2 : ∫ z, μW z * (m z.1 - mMinus (dropCoord j z.1)) ∂P₀ = 0 :=
      integral_mul_sub_eq_zero_of_condExp ((measurable_dropCoord j).comp measurable_fst).comap_le
        (hgMM.stronglyMeasurable.comp_measurable (comap_measurable _))
        (hmMinusMeas.stronglyMeasurable.comp_measurable (comap_measurable _))
        hμWL2 hmL2 hmMinusL2 hmMinusEq
    simpa only [sq] using h1.trans h2
  have hPairInt (k l : Fin nCal) : Integrable (fun q : (Fin nCal → ESp ι) × (ESp ι × ℝ) ↦
      w (q.2.1, q.1 k) * w (q.2.1, q.1 l)) (νCal.prod P₀) :=
    (hwQ2L2.comp_measurePreserving (measurePreserving_cal_pair P₀ k)).integrable_mul
      (hwQ2L2.comp_measurePreserving (measurePreserving_cal_pair P₀ l))
  have hG_exp (q : (Fin nCal → ESp ι) × (ESp ι × ℝ)) :
      (sobolCpiReducedPred j m ν q.1 q.2.1 - mMinus (dropCoord j q.2.1)) ^ 2 =
        (1 / (nCal : ℝ)) ^ 2 * ∑ k : Fin nCal, ∑ l : Fin nCal,
          w (q.2.1, q.1 k) * w (q.2.1, q.1 l) := by
    have hsub : sobolCpiReducedPred j m ν q.1 q.2.1 - mMinus (dropCoord j q.2.1) =
        (1 / (nCal : ℝ)) * ∑ k : Fin nCal, w (q.2.1, q.1 k) := by
      dsimp [w, sobolCpiReducedPred]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, one_div, inv_mul_cancel_left₀ hn_pos.ne']
    rw [hsub, mul_pow, sq (∑ _ : Fin nCal, _), Finset.sum_mul_sum]
  have hGInt : Integrable (fun q : (Fin nCal → ESp ι) × (ESp ι × ℝ) ↦
      (sobolCpiReducedPred j m ν q.1 q.2.1 - mMinus (dropCoord j q.2.1)) ^ 2) (νCal.prod P₀) := by
    simp_rw [hG_exp]
    exact (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      hPairInt k l).const_mul _
  change (∫ xCal, (∫ z, (sobolCpiReducedPred j m ν xCal z.1 -
    mMinus (dropCoord j z.1)) ^ 2 ∂P₀) ∂νCal) = _
  rw [← integral_prod _ hGInt]; simp_rw [hG_exp]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦ hPairInt k l]
  have hEntry (k l : Fin nCal) : (∫ q, w (q.2.1, q.1 k) * w (q.2.1, q.1 l) ∂(νCal.prod P₀)) =
      if k = l then l2PredSqDist P₀ m (fun x ↦ mMinus (dropCoord j x)) else 0 := by
    split_ifs with hkl
    · subst hkl; simp_rw [← sq]
      calc (∫ q, w (q.2.1, q.1 k) ^ 2 ∂(νCal.prod P₀)) = ∫ p, w (p.1.1, p.2) ^ 2 ∂Q₂ :=
            integral_comp_measurePreserving_real (g := fun p : (ESp ι × ℝ) × ESp ι ↦
                w (p.1.1, p.2) ^ 2) (measurePreserving_cal_pair P₀ k)
              hwQ2L2.integrable_sq.aestronglyMeasurable
        _ = ∫ p, (m p.1.1 - mMinus (dropCoord j p.1.1)) ^ 2 ∂Q₂ := by
            have heq : (fun p : (ESp ι × ℝ) × ESp ι ↦ w (p.1.1, p.2) ^ 2) = fun p ↦ (fun x ↦
                (m x - mMinus (dropCoord j x)) ^ 2) (cpiSample j ν p.1.1 p.2) := by
              ext p; simp [w, dropCoord_cpiSample]
            exact heq ▸ (hIdCpi.comp (by fun_prop : Measurable fun x : ESp ι ↦
              (m x - mMinus (dropCoord j x)) ^ 2)).integral_eq
        _ = l2PredSqDist P₀ m (fun x ↦ mMinus (dropCoord j x)) :=
            integral_comp_measurePreserving_real (f := Prod.fst) (g := fun z : ESp ι × ℝ ↦
              (m z.1 - mMinus (dropCoord j z.1)) ^ 2) hmpFst (by fun_prop)
    · rw [integral_prod_symm _ (hPairInt k l)]
      have hFact (z : ESp ι × ℝ) :
          (∫ xCal, w (z.1, xCal k) * w (z.1, xCal l) ∂νCal) = μW z ^ 2 := by
        have hwx : Measurable fun x' : ESp ι ↦ w (z.1, x') :=
          hwMeas.comp (measurable_const.prodMk measurable_id)
        have hpi := (iIndepFun_pi (μ := fun _ : Fin nCal ↦ μX)
          (X := fun _ (x' : ESp ι) ↦ w (z.1, x')) fun _ ↦ hwx.aemeasurable).indepFun hkl
        rw [hpi.integral_fun_mul_eq_mul_integral
          (hwx.comp (measurable_pi_apply k)).aestronglyMeasurable
          (hwx.comp (measurable_pi_apply l)).aestronglyMeasurable]
        have hev (r : Fin nCal) : (∫ xCal : Fin nCal → ESp ι, w (z.1, xCal r) ∂νCal) = μW z :=
          (integral_comp_measurePreserving_real (g := fun x' : ESp ι ↦ w (z.1, x'))
            (measurePreserving_eval (fun _ : Fin nCal ↦ μX) r) hwx.aestronglyMeasurable).trans
            (hμW_eq z.1).symm
        rw [hev k, hev l, sq]
      exact (integral_congr_ae (.of_forall hFact)).trans hμWSqZero
  have hRow (k : Fin nCal) : (∫ q, ∑ l : Fin nCal, w (q.2.1, q.1 k) * w (q.2.1, q.1 l)
      ∂(νCal.prod P₀)) = l2PredSqDist P₀ m (fun x ↦ mMinus (dropCoord j x)) := by
    rw [integral_finsetSum _ fun l _ ↦ hPairInt k l]
    exact (Finset.sum_congr rfl fun l _ ↦ hEntry k l).trans (by simp)
  rw [Finset.sum_congr rfl fun k _ ↦ hRow k]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']
/-- Quadratic-loss `HasWeakInfluenceConsistency` for affine-shifted predictors
`fHat n ω x = f₀ x + (αn n * g x + βn n ω)` with `αn → 0`, normalized `g`, and `HasQuarterRootRate`.
-/
theorem hasWeakInfluenceConsistency_sq_affine_shift {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)] {P₀ : Measure (α × ℝ)}
    [IsProbabilityMeasure P₀] {fHat : ∀ n, Ω n → α → ℝ} {f₀ g : α → ℝ} {αn : ℕ → ℝ}
    {βn : ∀ n, Ω n → ℝ} (hfMeas : ∀ n ω, Measurable (fHat n ω)) (hf₀Meas : Measurable f₀)
    (hYL2 : MemLp Prod.snd 2 P₀) (hf₀L2 : MemLp (fun z ↦ f₀ z.1) 2 P₀)
    (hr₀4 : Integrable (fun z ↦ (f₀ z.1 - z.2) ^ 4) P₀)
    (hgL2 : MemLp (fun z ↦ g z.1) 2 P₀) (hg4 : Integrable (fun z ↦ g z.1 ^ 4) P₀)
    (hgMean : ∫ z, g z.1 ∂P₀ = 0) (hgSq : ∫ z, g z.1 ^ 2 ∂P₀ = 1)
    (hAff : ∀ n ω x, fHat n ω x = f₀ x + (αn n * g x + βn n ω))
    (hαTend : Tendsto αn atTop (𝓝 0))
    (hRate : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0) fHat f₀) :
    HasWeakInfluenceConsistency P (fun a b ↦ (a - b) ^ 2) P₀ fHat f₀ := by
  have hΔL2 (n : ℕ) (ω : Ω n) : MemLp (fun z ↦ fHat n ω z.1 - f₀ z.1) 2 P₀ :=
    ((hgL2.const_mul (αn n)).add (memLp_const (βn n ω))).ae_eq
      (.of_forall fun z ↦ by dsimp; rw [hAff]; ring)
  have hDom4 (n : ℕ) (ω : Ω n) :
      Integrable (fun z : α × ℝ ↦ 8 * αn n ^ 4 * g z.1 ^ 4 + 8 * βn n ω ^ 4) P₀ :=
    (hg4.const_mul (8 * αn n ^ 4)).add (integrable_const _)
  have hPt4 (n : ℕ) (ω : Ω n) (z : α × ℝ) :
      (fHat n ω z.1 - f₀ z.1) ^ 4 ≤ 8 * αn n ^ 4 * g z.1 ^ 4 + 8 * βn n ω ^ 4 := by
    rw [hAff, add_sub_cancel_left]; set a := αn n * g z.1; set b := βn n ω
    have h4 : 8 * a ^ 4 + 8 * b ^ 4 - (a + b) ^ 4 = (a - b) ^ 4 + 6 * (a ^ 2 - b ^ 2) ^ 2 := by ring
    exact (sub_nonneg.mp (h4 ▸ (by positivity : 0 ≤ (a - b) ^ 4 +
      6 * (a ^ 2 - b ^ 2) ^ 2))).trans_eq (by dsimp [a]; ring)
  have hΔ4 (n : ℕ) (ω : Ω n) : Integrable (fun z ↦ (fHat n ω z.1 - f₀ z.1) ^ 4) P₀ :=
    (hDom4 n ω).mono' ((((hfMeas n ω).sub hf₀Meas).comp measurable_fst).pow_const 4
      |>.aestronglyMeasurable) (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hPt4 n ω z)
  refine hasWeakInfluenceConsistency_sq_of_tendsto_l4 P hfMeas hf₀Meas hYL2 hf₀L2 hr₀4 hΔL2 hΔ4
    fun η hη ↦ ?_
  have hα0 : Tendsto (fun n : ℕ ↦ 8 * αn n ^ 4 * ∫ z, g z.1 ^ 4 ∂P₀) atTop (𝓝 0) := by
    simpa using ((hαTend.pow 4).const_mul 8).mul_const (∫ z, g z.1 ^ 4 ∂P₀)
  let δ : ℝ := (η / 16) ^ (1 / 4 : ℝ); have hδ : 0 < δ := by positivity
  have hRate' := hRate δ hδ
  simp_rw [l2PredDist_sub_zero] at hRate'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hRate' (.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, hα0.eventually (gt_mem_nhds (half_pos hη))] with n hn hαn
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω ↦ ?_)
  change η ≤ _ at hω; change δ ≤ _
  have hSqId : l2PredSqDist P₀ (fHat n ω) f₀ = αn n ^ 2 + βn n ω ^ 2 := by
    have hd1 := hgL2.integrable_sq.const_mul (αn n ^ 2)
    have hd2 := (hgL2.integrable one_le_two).const_mul (2 * αn n * βn n ω)
    have hI12 := integral_add (hd1.add hd2) (integrable_const (βn n ω ^ 2))
    have hI1 := integral_add hd1 hd2; simp only [Pi.add_apply] at hI12 hI1
    rw [l2PredSqDist_def, show (fun z : α × ℝ ↦ (fHat n ω z.1 - f₀ z.1) ^ 2) =
      fun z ↦ (αn n ^ 2 * g z.1 ^ 2 + (2 * αn n * βn n ω) * g z.1) + βn n ω ^ 2 by
        ext z; rw [hAff]; ring, hI12, hI1, integral_const_mul, integral_const_mul, integral_const,
      hgSq, hgMean, probReal_univ]; simp
  have hβle : βn n ω ^ 4 ≤ l2PredDist P₀ (fHat n ω) f₀ ^ 4 := by
    have h1 : βn n ω ^ 2 ≤ l2PredDist P₀ (fHat n ω) f₀ ^ 2 := by
      rw [sq_l2PredDist, hSqId]; linarith [sq_nonneg (αn n)]
    nlinarith [sq_nonneg (βn n ω), sq_nonneg (l2PredDist P₀ (fHat n ω) f₀)]
  have hInt4 : (∫ z, (fHat n ω z.1 - f₀ z.1) ^ 4 ∂P₀) ≤
      8 * αn n ^ 4 * (∫ z, g z.1 ^ 4 ∂P₀) + 8 * βn n ω ^ 4 :=
    (integral_mono (hΔ4 n ω) (hDom4 n ω) (hPt4 n ω)).trans_eq (by
      rw [integral_add (hg4.const_mul (8 * αn n ^ 4)) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul])
  have hd_ge : δ ≤ l2PredDist P₀ (fHat n ω) f₀ := by
    have hr := Real.rpow_le_rpow (by positivity) (show η / 16 ≤ l2PredDist P₀ (fHat n ω) f₀ ^ 4 by
      linarith) (by positivity : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast _ 4, ← Real.rpow_mul (l2PredDist_nonneg _ _ _),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
  exact hd_ge.trans (le_mul_of_one_le_left (l2PredDist_nonneg _ _ _)
    (Real.one_le_rpow (by exact_mod_cast hn) (by positivity)))
end CalibrationGeneral

section CalibrationFintype
variable {ι : Type*} [Fintype ι]

private lemma cpi_lipschitz_sq_expectation_le {nCal : ℕ} (hnCal : 1 ≤ nCal)
    {P₀ : Measure (ESp ι × ℝ)} [IsProbabilityMeasure P₀] (j : ι)
    {h : ESp ι → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L h)
    {ν₁ ν₂ : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} (hν₁ : Measurable ν₁) (hν₂ : Measurable ν₂)
    (hνDiffL2 : MemLp (fun z : ESp ι × ℝ ↦ ν₁ (dropCoord j z.1) - ν₂ (dropCoord j z.1)) 2 P₀) :
    (∀ xCal : Fin nCal → ESp ι, MemLp (fun z ↦
      sobolCpiReducedPred j h ν₁ xCal z.1 - sobolCpiReducedPred j h ν₂ xCal z.1) 2 P₀) ∧
    Integrable (fun xCal ↦ l2PredSqDist P₀ (sobolCpiReducedPred j h ν₁ xCal)
      (sobolCpiReducedPred j h ν₂ xCal)) (Measure.pi fun _ : Fin nCal ↦ P₀.map Prod.fst) ∧
    ∫ xCal, l2PredSqDist P₀ (sobolCpiReducedPred j h ν₁ xCal) (sobolCpiReducedPred j h ν₂ xCal)
        ∂(Measure.pi fun _ : Fin nCal ↦ P₀.map Prod.fst) ≤
      4 * (L : ℝ) ^ 2 *
        l2PredSqDist P₀ (fun x ↦ ν₁ (dropCoord j x)) (fun x ↦ ν₂ (dropCoord j x)) := by
  let μX := P₀.map Prod.fst; have hhM := hLip.continuous.measurable
  have _ : IsProbabilityMeasure μX :=
    ⟨by rw [Measure.map_apply measurable_fst .univ]; exact measure_univ⟩
  let νCal := Measure.pi fun _ : Fin nCal ↦ μX
  have hn_pos : (0 : ℝ) < nCal := by exact_mod_cast hnCal
  let δ : ESp ι → ℝ := fun x ↦ ν₁ (dropCoord j x) - ν₂ (dropCoord j x)
  have hδMeas : Measurable δ := by fun_prop
  have hpt (x x' : ESp ι) : (h (cpiSample j ν₁ x x') - h (cpiSample j ν₂ x x')) ^ 2 ≤
      2 * (L : ℝ) ^ 2 * (δ x ^ 2 + δ x' ^ 2) := by
    have hd := hLip.dist_le_mul (cpiSample j ν₁ x x') (cpiSample j ν₂ x x')
    rw [Real.dist_eq, dist_cpiSample_cpiSample] at hd
    have hsq := sq_le_sq' (by linarith [abs_nonneg (h (cpiSample j ν₁ x x') -
      h (cpiSample j ν₂ x x'))]) hd
    rw [sq_abs, mul_pow, sq_abs] at hsq; dsimp [δ]; nlinarith [sq_nonneg (δ x + δ x')]
  have hBound (xCal : Fin nCal → ESp ι) :
      Integrable (fun z ↦ (sobolCpiReducedPred j h ν₁ xCal z.1 -
        sobolCpiReducedPred j h ν₂ xCal z.1) ^ 2) P₀ ∧
      l2PredSqDist P₀ (sobolCpiReducedPred j h ν₁ xCal) (sobolCpiReducedPred j h ν₂ xCal) ≤
        2 * (L : ℝ) ^ 2 * (l2PredSqDist P₀ (fun x ↦ ν₁ (dropCoord j x))
          (fun x ↦ ν₂ (dropCoord j x)) + (1 / (nCal : ℝ)) * ∑ k : Fin nCal, δ (xCal k) ^ 2) := by
    have hDomInt : Integrable (fun z : ESp ι × ℝ ↦ (1 / (nCal : ℝ)) * ∑ k : Fin nCal,
        2 * (L : ℝ) ^ 2 * (δ z.1 ^ 2 + δ (xCal k) ^ 2)) P₀ := (integrable_finsetSum _ fun _ _ ↦
      (hνDiffL2.integrable_sq.add (integrable_const _)).const_mul _).const_mul _
    have hptZ (z : ESp ι × ℝ) : (sobolCpiReducedPred j h ν₁ xCal z.1 -
        sobolCpiReducedPred j h ν₂ xCal z.1) ^ 2 ≤ (1 / (nCal : ℝ)) * ∑ k : Fin nCal,
          2 * (L : ℝ) ^ 2 * (δ z.1 ^ 2 + δ (xCal k) ^ 2) := by
      rw [sobolCpiReducedPred_def, sobolCpiReducedPred_def, ← mul_sub, ← Finset.sum_sub_distrib]
      exact (avg_sq_le_avg_sq hnCal _).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ ↦ hpt z.1 (xCal k)) (by positivity))
    have hSqM : Measurable (fun z : ESp ι × ℝ ↦
        (sobolCpiReducedPred j h ν₁ xCal z.1 - sobolCpiReducedPred j h ν₂ xCal z.1) ^ 2) := by
      simp only [sobolCpiReducedPred_def]; fun_prop
    have hSqInt := hDomInt.mono' hSqM.aestronglyMeasurable
      (.of_forall fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hptZ z)
    refine ⟨hSqInt, (integral_mono hSqInt hDomInt hptZ).trans_eq ?_⟩
    rw [integral_const_mul, integral_finsetSum (f := fun k (z : ESp ι × ℝ) ↦
      2 * (L : ℝ) ^ 2 * (δ z.1 ^ 2 + δ (xCal k) ^ 2)) _ fun _ _ ↦
        (hνDiffL2.integrable_sq.add (integrable_const _)).const_mul _]
    have hkEq (k : Fin nCal) : (∫ z : ESp ι × ℝ, 2 * (L : ℝ) ^ 2 * (δ z.1 ^ 2 + δ (xCal k) ^ 2)
        ∂P₀) = 2 * (L : ℝ) ^ 2 * (l2PredSqDist P₀ (fun x ↦ ν₁ (dropCoord j x))
          (fun x ↦ ν₂ (dropCoord j x)) + δ (xCal k) ^ 2) := by
      rw [integral_const_mul, integral_add hνDiffL2.integrable_sq (integrable_const _),
        integral_const, probReal_univ, one_smul]; rfl
    simp_rw [hkEq, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
  have hδXMem : MemLp δ 2 μX :=
    (memLp_map_measure_iff hδMeas.aestronglyMeasurable measurable_fst.aemeasurable).mpr hνDiffL2
  have hEachInt (k : Fin nCal) : Integrable (fun xCal : Fin nCal → ESp ι ↦ δ (xCal k) ^ 2) νCal :=
    (hδXMem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin nCal ↦ μX) k)).integrable_sq
  have hSumInt : Integrable (fun xCal : Fin nCal → ESp ι ↦
      (1 / (nCal : ℝ)) * ∑ k : Fin nCal, δ (xCal k) ^ 2) νCal :=
    (integrable_finsetSum _ fun k _ ↦ hEachInt k).const_mul _
  have hDomCalInt := ((integrable_const (l2PredSqDist P₀ (fun x ↦ ν₁ (dropCoord j x))
    (fun x ↦ ν₂ (dropCoord j x)))).add hSumInt).const_mul (2 * (L : ℝ) ^ 2)
  have hLhsMeas : Measurable (fun xCal : Fin nCal → ESp ι ↦
      l2PredSqDist P₀ (sobolCpiReducedPred j h ν₁ xCal) (sobolCpiReducedPred j h ν₂ xCal)) :=
    (show Measurable (fun q : (Fin nCal → ESp ι) × (ESp ι × ℝ) ↦
      (sobolCpiReducedPred j h ν₁ q.1 q.2.1 - sobolCpiReducedPred j h ν₂ q.1 q.2.1) ^ 2) by
        simp only [sobolCpiReducedPred_def]
        fun_prop).stronglyMeasurable.integral_prod_right'.measurable
  have hLhsInt := hDomCalInt.mono' hLhsMeas.aestronglyMeasurable (.of_forall fun xCal ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (l2PredSqDist_nonneg _ _ _)]; exact (hBound xCal).2)
  refine ⟨fun xCal ↦ (memLp_two_iff_integrable_sq (by
    simp only [sobolCpiReducedPred_def]; fun_prop)).mpr (hBound xCal).1, hLhsInt,
    (integral_mono hLhsInt hDomCalInt fun xCal ↦ (hBound xCal).2).trans_eq ?_⟩
  rw [integral_const_mul]; simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hSumInt, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_finsetSum (f := fun k (xCal : Fin nCal → ESp ι) ↦ δ (xCal k) ^ 2)
      _ fun k _ ↦ hEachInt k]
  have hEach (k : Fin nCal) : (∫ xCal : Fin nCal → ESp ι, δ (xCal k) ^ 2 ∂νCal) =
      l2PredSqDist P₀ (fun x ↦ ν₁ (dropCoord j x)) (fun x ↦ ν₂ (dropCoord j x)) := by
    rw [integral_comp_measurePreserving_real (g := fun x : ESp ι ↦ δ x ^ 2)
      (measurePreserving_eval (fun _ : Fin nCal ↦ μX) k) (hδMeas.pow_const 2).aestronglyMeasurable,
      integral_map measurable_fst.aemeasurable (hδMeas.pow_const 2).aestronglyMeasurable]
    rfl
  simp_rw [hEach]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']; ring
private lemma cpi_lip_shift_memLp {P₀ : Measure (ESp ι × ℝ)} [IsProbabilityMeasure P₀] (j : ι)
    {ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} (hν : Measurable ν)
    (hResL2 : MemLp (fun z : ESp ι × ℝ ↦ z.1 j - ν (dropCoord j z.1)) 2 P₀)
    {g : ESp ι → ℝ} {Lg : ℝ≥0} (hLg : LipschitzWith Lg g) (x' : ESp ι) :
    MemLp (fun z : ESp ι × ℝ ↦ g (cpiSample j ν z.1 x') - g z.1) 2 P₀ := by
  have hgM := hLg.continuous.measurable
  refine (((memLp_const |x' j - ν (dropCoord j x')|).add hResL2.norm).const_mul (Lg : ℝ)).mono'
    (by fun_prop) (.of_forall fun z ↦ ?_)
  have hd := hLg.dist_le_mul (cpiSample j ν z.1 x') z.1
  have hd2 : dist (cpiSample j ν z.1 x') z.1 =
      |ν (dropCoord j z.1) + (x' j - ν (dropCoord j x')) - z.1 j| := by
    conv_lhs => rhs; rw [← updateCoord_self_coord j z.1]
    rw [cpiSample_def, dist_updateCoord_updateCoord]
  rw [Real.dist_eq, hd2] at hd; rw [Real.norm_eq_abs]
  exact hd.trans (mul_le_mul_of_nonneg_left (by
    rw [show ν (dropCoord j z.1) + (x' j - ν (dropCoord j x')) - z.1 j =
      (x' j - ν (dropCoord j x')) - (z.1 j - ν (dropCoord j z.1)) by ring]
    exact abs_sub _ _) (NNReal.coe_nonneg Lg))
omit [Fintype ι] in
private lemma cpi_mHat_diff_sq_le {nCal : ℕ} (hnCal : 1 ≤ nCal) {P₀ : Measure (ESp ι × ℝ)}
    [IsProbabilityMeasure P₀] (j : ι) {m mHat : ESp ι → ℝ}
    {νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hmM : Measurable m) (hmHM : Measurable mHat) (hνHat : Measurable νHat)
    (hmCpiL2 : MemLp (fun p : (ESp ι × ℝ) × ESp ι ↦
      mHat (cpiSample j νHat p.1.1 p.2) - m (cpiSample j νHat p.1.1 p.2))
      2 (P₀.prod (P₀.map Prod.fst))) :
    let νCal := Measure.pi fun _ : Fin nCal ↦ P₀.map Prod.fst
    (∀ᵐ xCal ∂νCal, MemLp (fun z : ESp ι × ℝ ↦ sobolCpiReducedPred j mHat νHat xCal z.1 -
      sobolCpiReducedPred j m νHat xCal z.1) 2 P₀) ∧
    Integrable (fun xCal ↦ l2PredSqDist P₀ (sobolCpiReducedPred j mHat νHat xCal)
      (sobolCpiReducedPred j m νHat xCal)) νCal ∧
    ∫ xCal, l2PredSqDist P₀ (sobolCpiReducedPred j mHat νHat xCal)
        (sobolCpiReducedPred j m νHat xCal) ∂νCal ≤
      ∫ p : (ESp ι × ℝ) × ESp ι,
        (mHat (cpiSample j νHat p.1.1 p.2) - m (cpiSample j νHat p.1.1 p.2)) ^ 2
        ∂(P₀.prod (P₀.map Prod.fst)) := by
  let μX := P₀.map Prod.fst; let νCal := Measure.pi fun _ : Fin nCal ↦ μX
  have _ := isProb_fst_map P₀
  let hdiff : (ESp ι × ℝ) × ESp ι → ℝ := fun p ↦
    mHat (cpiSample j νHat p.1.1 p.2) - m (cpiSample j νHat p.1.1 p.2)
  have hkQ2Int (k : Fin nCal) : Integrable (fun q : (Fin nCal → ESp ι) × (ESp ι × ℝ) ↦
      hdiff (q.2, q.1 k) ^ 2) (νCal.prod P₀) :=
    (hmCpiL2.comp_measurePreserving (measurePreserving_cal_pair P₀ k)).integrable_sq
  have hDomP := (integrable_finsetSum Finset.univ fun k _ ↦ hkQ2Int k).const_mul (1 / (nCal : ℝ))
  have hProdM : Measurable (fun q : (Fin nCal → ESp ι) × (ESp ι × ℝ) ↦
      (sobolCpiReducedPred j mHat νHat q.1 q.2.1 -
        sobolCpiReducedPred j m νHat q.1 q.2.1) ^ 2) := by
    simp only [sobolCpiReducedPred_def]; fun_prop
  have hProdInt := hDomP.mono' hProdM.aestronglyMeasurable (.of_forall fun q ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sobolCpiReducedPred_def,
      sobolCpiReducedPred_def, ← mul_sub, ← Finset.sum_sub_distrib]
    exact avg_sq_le_avg_sq hnCal _)
  have haeMem : ∀ᵐ xCal ∂νCal, MemLp (fun z : ESp ι × ℝ ↦
      sobolCpiReducedPred j mHat νHat xCal z.1 -
        sobolCpiReducedPred j m νHat xCal z.1) 2 P₀ := by
    filter_upwards [hProdInt.prod_right_ae] with xCal hxCal
    refine (memLp_two_iff_integrable_sq ?_).mpr hxCal
    simp only [sobolCpiReducedPred_def]; exact (by fun_prop : Measurable _).aestronglyMeasurable
  refine ⟨haeMem, hProdInt.integral_prod_left, ?_⟩
  change (∫ xCal, (∫ z, _ ∂P₀) ∂νCal) ≤ _; rw [← integral_prod _ hProdInt]
  refine (integral_mono hProdInt hDomP fun q ↦ ?_).trans_eq ?_
  · rw [sobolCpiReducedPred_def, sobolCpiReducedPred_def, ← mul_sub, ← Finset.sum_sub_distrib]
    exact avg_sq_le_avg_sq hnCal _
  · rw [integral_const_mul, integral_finsetSum (f := fun k (q : (Fin nCal → ESp ι) × (ESp ι × ℝ)) ↦
      hdiff (q.2, q.1 k) ^ 2) _ fun k _ ↦ hkQ2Int k]
    have hEach (k : Fin nCal) :
        (∫ q, hdiff (q.2, q.1 k) ^ 2 ∂(νCal.prod P₀)) =
          ∫ p : (ESp ι × ℝ) × ESp ι, hdiff p ^ 2 ∂(P₀.prod μX) :=
      integral_comp_measurePreserving_real (g := fun p : (ESp ι × ℝ) × ESp ι ↦ hdiff p ^ 2)
        (measurePreserving_cal_pair P₀ k) hmCpiL2.integrable_sq.aestronglyMeasurable
    rw [Finset.sum_congr rfl fun k _ ↦ hEach k]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < nCal := by exact_mod_cast hnCal
    field_simp [hn_pos.ne']; rfl

omit [Fintype ι] in
private lemma cpi_avg_pt_sq_le {nCal : ℕ} {P₀ : Measure (ESp ι × ℝ)} (j : ι) {mHat m : ESp ι → ℝ}
    {νHat ν mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {xCal : Fin nCal → ESp ι}
    (h12 : MemLp (fun z ↦ sobolCpiReducedPred j mHat νHat xCal z.1 -
      sobolCpiReducedPred j m νHat xCal z.1) 2 P₀)
    (h23 : MemLp (fun z ↦ sobolCpiReducedPred j m νHat xCal z.1 -
      sobolCpiReducedPred j m ν xCal z.1) 2 P₀)
    (h30 : MemLp (fun z ↦ sobolCpiReducedPred j m ν xCal z.1 - mMinus (dropCoord j z.1)) 2 P₀) :
    l2PredSqDist P₀ (sobolCpiReducedPred j mHat νHat xCal) (fun x ↦ mMinus (dropCoord j x)) ≤
      (3 * l2PredSqDist P₀ (sobolCpiReducedPred j mHat νHat xCal)
          (sobolCpiReducedPred j m νHat xCal) +
        3 * l2PredSqDist P₀ (sobolCpiReducedPred j m νHat xCal)
          (sobolCpiReducedPred j m ν xCal)) +
        3 * l2PredSqDist P₀ (sobolCpiReducedPred j m ν xCal) (fun x ↦ mMinus (dropCoord j x)) := by
  have htri := sobolCpiReducedPred_l2PredDist_le j h12 h23 h30
  set d0 := l2PredDist P₀ (sobolCpiReducedPred j mHat νHat xCal) (fun x ↦ mMinus (dropCoord j x))
  set d1 := l2PredDist P₀ (sobolCpiReducedPred j mHat νHat xCal) (sobolCpiReducedPred j m νHat xCal)
  set d2 := l2PredDist P₀ (sobolCpiReducedPred j m νHat xCal) (sobolCpiReducedPred j m ν xCal)
  set d3 := l2PredDist P₀ (sobolCpiReducedPred j m ν xCal) (fun x ↦ mMinus (dropCoord j x))
  have hd0 : 0 ≤ d0 := l2PredDist_nonneg _ _ _
  rw [← sq_l2PredDist, show l2PredSqDist P₀ (sobolCpiReducedPred j mHat νHat xCal)
      (sobolCpiReducedPred j m νHat xCal) = d1 ^ 2 from (sq_l2PredDist _ _ _).symm,
    show l2PredSqDist P₀ (sobolCpiReducedPred j m νHat xCal) (sobolCpiReducedPred j m ν xCal) =
      d2 ^ 2 from (sq_l2PredDist _ _ _).symm,
    show l2PredSqDist P₀ (sobolCpiReducedPred j m ν xCal) (fun x ↦ mMinus (dropCoord j x)) =
      d3 ^ 2 from (sq_l2PredDist _ _ _).symm]
  nlinarith [sq_nonneg (d1 - d2), sq_nonneg (d1 - d3), sq_nonneg (d2 - d3)]

/-- Quarter-root (`o_P(n^{-1/4})`) `L²(P₀)` convergence rate of `sobolCpiReducedPred` without
assuming `mHatParam` is Lipschitz, decomposing via `(mHat, νHat) → (m, νHat) → (m, ν) → mMinus`.
-/
theorem hasQuarterRootRate_sobolCpiReducedPred {Ω Θ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Θ n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {P₀ : Measure (EuclideanSpace ℝ ι × ℝ)} [IsProbabilityMeasure P₀] (j : ι)
    {nCal : ℕ → ℕ} (hnCal : ∀ n, 1 ≤ nCal n)
    {θHat : ∀ n, Ω n → Θ n} {mHatParam : ∀ n, Θ n → EuclideanSpace ℝ ι → ℝ}
    {νHatParam : ∀ n, Θ n → EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {XCal : ∀ n, Fin (nCal n) → Ω n → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι → ℝ} {mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {K : ℝ≥0}
    (hInn : HasAdditiveInnovation P₀ Prod.fst j ν)
    (hResL2 : MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j - ν (dropCoord j z.1)) 2 P₀)
    (hmLip : LipschitzWith K m)
    (hmMinusMeas : Measurable mMinus) (hmL2 : MemLp (fun z ↦ m z.1) 2 P₀)
    (hmMinusEq : P₀[fun z ↦ m z.1 |
      MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1) inferInstance] =ᵐ[P₀]
      fun z ↦ mMinus (dropCoord j z.1))
    (hθ : ∀ n, Measurable (θHat n))
    (hMeas_mHat : ∀ n, Measurable (fun q : Θ n × EuclideanSpace ℝ ι ↦ mHatParam n q.1 q.2))
    (hMeas_νHat : ∀ n, Measurable (fun q :
      Θ n × EuclideanSpace ℝ {l : ι // l ≠ j} ↦ νHatParam n q.1 q.2))
    (hCalMeas : ∀ n k, Measurable (XCal n k))
    (hCalLaw : ∀ n k, HasLaw (XCal n k) (P₀.map Prod.fst) (P n))
    (hCalIndep : ∀ n, iIndepFun (XCal n) (P n))
    (hθCalIndep : ∀ n, IndepFun (θHat n) (fun ω k ↦ XCal n k ω) (P n))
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
    (hB3 : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0)
      (fun n ω x ↦ νHatParam n (θHat n ω) (dropCoord j x)) (fun x ↦ ν (dropCoord j x)))
    (hnCalRate : Tendsto (fun n : ℕ ↦ √(n : ℝ) / (nCal n : ℝ)) atTop (𝓝 0)) :
    HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0)
      (fun n ω ↦ sobolCpiReducedPred j (mHatParam n (θHat n ω))
        (νHatParam n (θHat n ω)) (fun k ↦ XCal n k ω)) (fun x ↦ mMinus (dropCoord j x)) := by
  let μX := P₀.map Prod.fst; have hν := hInn.1; have hmM := hmLip.continuous.measurable
  have _ := isProb_fst_map P₀
  have hmpFst : MeasurePreserving Prod.fst (P₀.prod μX) P₀ := ⟨measurable_fst, by simp⟩
  let νC : ∀ n, Measure (Fin (nCal n) → ESp ι) := fun n ↦ Measure.pi fun _ : Fin (nCal n) ↦ μX
  have hIdCpi := identDistrib_cpiSample_prod hInn
  have hmMinusL2 : MemLp (fun z : ESp ι × ℝ ↦ mMinus (dropCoord j z.1)) 2 P₀ :=
    (hmL2.condExp one_le_two).ae_eq hmMinusEq
  have hνHatMeas (n : ℕ) (θ : Θ n) : Measurable (νHatParam n θ) := by fun_prop
  have hmHatMeas (n : ℕ) (θ : Θ n) : Measurable (mHatParam n θ) :=
    (hMeas_mHat n).comp (measurable_const.prodMk measurable_id)
  have hmAvgMem (n : ℕ) (xCal : Fin (nCal n) → ESp ι) :
      MemLp (fun z : ESp ι × ℝ ↦
        sobolCpiReducedPred j m ν xCal z.1 - mMinus (dropCoord j z.1)) 2 P₀ := by
    have hk (k : Fin (nCal n)) :
        MemLp (fun z : ESp ι × ℝ ↦ m (cpiSample j ν z.1 (xCal k))) 2 P₀ :=
      ((cpi_lip_shift_memLp j hν hResL2 hmLip (xCal k)).add hmL2).ae_eq (.of_forall fun z ↦ by
        dsimp; ring)
    exact (((memLp_finsetSum Finset.univ fun k _ ↦ hk k).const_mul (1 / (nCal n : ℝ))).sub
      hmMinusL2).ae_eq (.of_forall fun z ↦ by simp [sobolCpiReducedPred_def])
  let cpiSq (n : ℕ) (θ : Θ n) : ℝ := ∫ p : (ESp ι × ℝ) × ESp ι,
    (mHatParam n θ (cpiSample j (νHatParam n θ) p.1.1 p.2) -
      m (cpiSample j (νHatParam n θ) p.1.1 p.2)) ^ 2 ∂(P₀.prod μX)
  let R : ∀ n, Θ n → (Fin (nCal n) → ESp ι) → ℝ := fun n θ xCal ↦ ((n : ℝ) ^ (1 / 4 : ℝ)) *
    l2PredDist P₀ (sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal)
      (fun x ↦ mMinus (dropCoord j x))
  let bound : ∀ n, Θ n → ℝ := fun n θ ↦ 12 * (K : ℝ) ^ 2 *
      (((n : ℝ) ^ (1 / 4 : ℝ)) * l2PredDist P₀ (fun x ↦ νHatParam n θ (dropCoord j x))
        (fun x ↦ ν (dropCoord j x))) ^ 2 +
    3 * (((n : ℝ) ^ (1 / 4 : ℝ)) * √(cpiSq n θ)) ^ 2 +
    3 * l2PredSqDist P₀ m (fun x ↦ mMinus (dropCoord j x)) * (√(n : ℝ) / (nCal n : ℝ))
  have hRMeas (n : ℕ) : Measurable (fun q : Θ n × (Fin (nCal n) → ESp ι) ↦ R n q.1 q.2) := by
    have hcpi : Measurable (fun q : (Θ n × (Fin (nCal n) → ESp ι)) × (ESp ι × ℝ) ↦
        fun k : Fin (nCal n) ↦ mHatParam n q.1.1 (cpiSample j (νHatParam n q.1.1) q.2.1
          (q.1.2 k))) := measurable_pi_iff.mpr fun k ↦ (hMeas_mHat n).comp
      (measurable_fst.fst.prodMk ((measurable_updateCoord j).comp (measurable_snd.fst.prodMk
        (((hMeas_νHat n).comp (measurable_fst.fst.prodMk ((measurable_dropCoord j).comp
          measurable_snd.fst))).add (((measurable_eval_euclideanSpace j).comp
            ((measurable_pi_apply k).comp measurable_fst.snd)).sub ((hMeas_νHat n).comp
              (measurable_fst.fst.prodMk ((measurable_dropCoord j).comp
                ((measurable_pi_apply k).comp measurable_fst.snd)))))))))
    have hJ : Measurable (fun q : (Θ n × (Fin (nCal n) → ESp ι)) × (ESp ι × ℝ) ↦
        (sobolCpiReducedPred j (mHatParam n q.1.1) (νHatParam n q.1.1) q.1.2 q.2.1 -
          mMinus (dropCoord j q.2.1)) ^ 2) := by
      simp only [sobolCpiReducedPred_def]
      exact ((measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        (measurable_pi_apply k).comp hcpi)).sub (hmMinusMeas.comp
        ((measurable_dropCoord j).comp measurable_snd.fst))).pow_const 2
    exact measurable_const.mul (Real.continuous_sqrt.measurable.comp
      hJ.stronglyMeasurable.integral_prod_right'.measurable)
  have hbMeas (n : ℕ) : Measurable (bound n) := by
    have hSampleM : Measurable (fun q : Θ n × ((ESp ι × ℝ) × ESp ι) ↦
        cpiSample j (νHatParam n q.1) q.2.1.1 q.2.2) := by
      simp only [cpiSample_def]
      exact (measurable_updateCoord j).comp (measurable_snd.fst.fst.prodMk
        (((hMeas_νHat n).comp (measurable_fst.prodMk
          ((measurable_dropCoord j).comp measurable_snd.fst.fst))).add
          (((measurable_eval_euclideanSpace j).comp measurable_snd.snd).sub
            ((hMeas_νHat n).comp (measurable_fst.prodMk
              ((measurable_dropCoord j).comp measurable_snd.snd))))))
    have hcpiSqM : Measurable (cpiSq n) :=
      (((hMeas_mHat n).comp (measurable_fst.prodMk hSampleM)).sub (hmM.comp hSampleM)
        |>.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
    have hνSqM : Measurable (fun θ : Θ n ↦ l2PredDist P₀
        (fun x ↦ νHatParam n θ (dropCoord j x)) (fun x ↦ ν (dropCoord j x))) :=
      Real.continuous_sqrt.measurable.comp (show Measurable (fun q : Θ n × (ESp ι × ℝ) ↦
        (νHatParam n q.1 (dropCoord j q.2.1) - ν (dropCoord j q.2.1)) ^ 2) by
          fun_prop).stronglyMeasurable.integral_prod_right'.measurable
    exact ((measurable_const.mul ((measurable_const.mul hνSqM).pow_const 2)).add
      (measurable_const.mul ((measurable_const.mul
        (Real.continuous_sqrt.measurable.comp hcpiSqM)).pow_const 2))).add measurable_const
  have hTail : ∀ᶠ n in atTop, ∀ ω, ∀ ε > 0, (νC n) {xCal | ε ≤ |R n (θHat n ω) xCal|} ≤
      ENNReal.ofReal (bound n (θHat n ω) / ε ^ 2) := by
    filter_upwards with n ω ε hε
    let θ := θHat n ω
    let s1 (xCal : Fin (nCal n) → ESp ι) := l2PredSqDist P₀
      (sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal)
      (sobolCpiReducedPred j m (νHatParam n θ) xCal)
    let s2 (xCal : Fin (nCal n) → ESp ι) := l2PredSqDist P₀
      (sobolCpiReducedPred j m (νHatParam n θ) xCal) (sobolCpiReducedPred j m ν xCal)
    let s3 (xCal : Fin (nCal n) → ESp ι) :=
      l2PredSqDist P₀ (sobolCpiReducedPred j m ν xCal) (fun x ↦ mMinus (dropCoord j x))
    have hL12 := cpi_mHat_diff_sq_le (hnCal n) j hmM (hmHatMeas n θ) (hνHatMeas n θ)
      (hmCpiL2 n θ)
    have hL23 := cpi_lipschitz_sq_expectation_le (hnCal n) j hmLip (hνHatMeas n θ) hν
      (hνDiffL2 n θ)
    have hT3Eq := sobolCpiReducedPred_term3_expectation_eq (hnCal n) j hInn hmM hmMinusMeas hmL2
      hmMinusEq
    have hPtSq_ae : ∀ᵐ xCal ∂(νC n),
        l2PredSqDist P₀ (sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal)
          (fun x ↦ mMinus (dropCoord j x)) ≤ (3 * s1 xCal + 3 * s2 xCal) + 3 * s3 xCal :=
      hL12.1.mono fun xCal hx12 ↦
        cpi_avg_pt_sq_le j hx12 (hL23.1 xCal) (hmAvgMem n xCal)
    have hT3Int : Integrable s3 (νC n) := by
      have hTerm (k : Fin (nCal n)) : MemLp (fun q : (Fin (nCal n) → ESp ι) × (ESp ι × ℝ) ↦
          m (cpiSample j ν q.2.1 (q.1 k))) 2 ((νC n).prod P₀) :=
        ((hIdCpi.comp hmM).memLp_iff.mpr (hmL2.comp_measurePreserving hmpFst)
          ).comp_measurePreserving (measurePreserving_cal_pair P₀ k)
      have hSum := ((memLp_finsetSum Finset.univ fun k _ ↦ hTerm k).const_mul
        (1 / (nCal n : ℝ))).sub (hmMinusL2.comp_measurePreserving ⟨measurable_snd, by simp [νC]⟩)
      have heq : (fun q : (Fin (nCal n) → ESp ι) × (ESp ι × ℝ) ↦
          sobolCpiReducedPred j m ν q.1 q.2.1 - mMinus (dropCoord j q.2.1)) =
          ((1 / (nCal n : ℝ)) • fun q ↦ ∑ k : Fin (nCal n), m (cpiSample j ν q.2.1 (q.1 k))) -
          (fun z : ESp ι × ℝ ↦ mMinus (dropCoord j z.1)) ∘ Prod.snd := by
        ext q; simp [sobolCpiReducedPred_def]
      exact (hSum.ae_eq (.of_forall fun q ↦ congrFun heq.symm q)).integrable_sq.integral_prod_left
    have hg1 := hL12.2.1.const_mul 3; have hg2 := hL23.2.1.const_mul 3
    have hg3 := hT3Int.const_mul 3; have hDomRInt := ((hg1.add hg2).add hg3).const_mul √(n : ℝ)
    have hRSqEq (xCal : Fin (nCal n) → ESp ι) : R n θ xCal ^ 2 = √(n : ℝ) *
        l2PredSqDist P₀ (sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal)
          (fun x ↦ mMinus (dropCoord j x)) := by
      dsimp [R]; rw [← sqrt_mul_sq_eq_quarter_pow_sq, sq_l2PredDist]
    have hRSqLe_ae : ∀ᵐ xCal ∂(νC n),
        R n θ xCal ^ 2 ≤ √(n : ℝ) * ((3 * s1 xCal + 3 * s2 xCal) + 3 * s3 xCal) :=
      hPtSq_ae.mono fun xCal hxCal ↦ by
        rw [hRSqEq]; exact mul_le_mul_of_nonneg_left hxCal (Real.sqrt_nonneg _)
    have hRSqInt : Integrable (fun xCal ↦ R n θ xCal ^ 2) (νC n) :=
      hDomRInt.mono' (((hRMeas n).comp (measurable_const.prodMk
        measurable_id)).pow_const 2).aestronglyMeasurable (hRSqLe_ae.mono fun xCal hxCal ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hxCal)
    have hIntBound : (∫ xCal, R n θ xCal ^ 2 ∂(νC n)) ≤ bound n θ := by
      have hI123 := integral_add (hg1.add hg2) hg3; have hI12 := integral_add hg1 hg2
      simp only [Pi.add_apply] at hI123 hI12
      refine (integral_mono_ae hRSqInt hDomRInt hRSqLe_ae).trans ?_
      rw [integral_const_mul]
      change √(n : ℝ) * ∫ xCal, (3 * s1 xCal + 3 * s2 xCal) + 3 * s3 xCal ∂(νC n) ≤ _
      rw [hI123, hI12, integral_const_mul, integral_const_mul, integral_const_mul, hT3Eq]
      dsimp [bound]
      simp_rw [← sqrt_mul_sq_eq_quarter_pow_sq, sq_l2PredDist]
      rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      have hsr := Real.sqrt_nonneg (n : ℝ)
      set dν := l2PredSqDist P₀ (fun x ↦ νHatParam n θ (dropCoord j x)) (fun x ↦ ν (dropCoord j x))
      set d0 := l2PredSqDist P₀ m (fun x ↦ mMinus (dropCoord j x))
      set I1 := ∫ a, s1 a ∂(νC n); set I2 := ∫ a, s2 a ∂(νC n)
      have hI1B : √(n : ℝ) * I1 ≤ √(n : ℝ) * cpiSq n θ := mul_le_mul_of_nonneg_left hL12.2.2 hsr
      have hI2B : √(n : ℝ) * I2 ≤ √(n : ℝ) * (4 * (K : ℝ) ^ 2 * dν) :=
        mul_le_mul_of_nonneg_left hL23.2.2 hsr
      linarith [show √(n : ℝ) * ((3 * I1 + 3 * I2) + 3 * (d0 / (nCal n : ℝ))) =
          3 * (√(n : ℝ) * I1) + 3 * (√(n : ℝ) * I2) + 3 * d0 * (√(n : ℝ) / (nCal n : ℝ)) by ring,
        show 12 * (K : ℝ) ^ 2 * (√(n : ℝ) * dν) = 3 * (√(n : ℝ) * (4 * (K : ℝ) ^ 2 * dν)) by ring]
    exact (meas_ge_le_ofReal_integral_sq_div ((hRMeas n).comp (measurable_const.prodMk
      measurable_id)) hRSqInt hε).trans (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right hIntBound (sq_nonneg ε)))
  have hbTendsto :
      ∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤ bound n (θHat n ω)}) atTop (𝓝 0) := by
    intro η hη; let cK := 12 * (K : ℝ) ^ 2 + 1; have hcK : 0 < cK := by positivity
    have hMC : ∀ᶠ n : ℕ in atTop, 3 * l2PredSqDist P₀ m (fun x ↦ mMinus (dropCoord j x)) *
        (√(n : ℝ) / (nCal n : ℝ)) < η / 3 := by
      have ht := hnCalRate.const_mul (3 * l2PredSqDist P₀ m (fun x ↦ mMinus (dropCoord j x)))
      rw [mul_zero] at ht; exact ht.eventually (gt_mem_nhds (by positivity))
    have hB3' := hB3 √(η / (3 * cK)) (by positivity)
    simp_rw [l2PredDist_sub_zero] at hB3'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hB3'.add (hmCpiRate √(η / 9) (by positivity)))
      (.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hMC] with n hnMC
    refine measureReal_le_add_of_subset (P n) fun ω hω ↦ ?_; change η ≤ _ at hω; dsimp [bound] at hω
    by_cases h1 : η / 3 ≤ cK * (((n : ℝ) ^ (1 / 4 : ℝ)) * l2PredDist P₀
        (fun x ↦ νHatParam n (θHat n ω) (dropCoord j x)) (fun x ↦ ν (dropCoord j x))) ^ 2
    · have hdiv : η / (3 * cK) ≤ (((n : ℝ) ^ (1 / 4 : ℝ)) * l2PredDist P₀
          (fun x ↦ νHatParam n (θHat n ω) (dropCoord j x)) (fun x ↦ ν (dropCoord j x))) ^ 2 := by
        rw [div_mul_eq_div_div, div_le_iff₀ hcK]; linarith
      exact Or.inl (by simpa [one_div] using (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (l2PredDist_nonneg _ _ _))))
    · have h2 : η / 9 ≤ (((n : ℝ) ^ (1 / 4 : ℝ)) * √(cpiSq n (θHat n ω))) ^ 2 := by
        have := sq_nonneg (((n : ℝ) ^ (1 / 4 : ℝ)) * l2PredDist P₀
          (fun x ↦ νHatParam n (θHat n ω) (dropCoord j x)) (fun x ↦ ν (dropCoord j x)))
        dsimp [cK] at h1; nlinarith [not_le.mp h1]
      exact Or.inr (by simpa [one_div] using (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.sqrt_nonneg _))))
  intro ε hε
  refine (tendsto_prob_zero_of_cond_tail P νC hθ (fun n ↦ measurable_pi_iff.2 (hCalMeas n))
    (fun n ↦ (iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hCalMeas n k).aemeasurable).mp
      (hCalIndep n) |>.trans (by simp_rw [(hCalLaw n _).map_eq]; rfl))
    hθCalIndep hRMeas hbMeas hTail hbTendsto ε hε).congr fun n ↦ ?_
  suffices {ω | ε ≤ |R n (θHat n ω) (fun k ↦ XCal n k ω)|} = {ω | ε ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) *
      l2PredDist P₀ (fun x ↦ sobolCpiReducedPred j (mHatParam n (θHat n ω))
        (νHatParam n (θHat n ω)) (fun k ↦ XCal n k ω) x - mMinus (dropCoord j x)) 0} by
    rw [this]
  ext ω; dsimp only [R, Set.mem_ofPred_eq]
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (l2PredDist_nonneg _ _ _)), l2PredDist_sub_zero]

private lemma cpi_mHat_sq_bound_of_lipschitzWith {P₀ : Measure (ESp ι × ℝ)}
    [IsProbabilityMeasure P₀] (j : ι) {m mHat : ESp ι → ℝ}
    {ν νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {K K' : ℝ≥0}
    (hInn : HasAdditiveInnovation P₀ Prod.fst j ν)
    (hmLip : LipschitzWith K m) (hmHatLip : LipschitzWith K' mHat)
    (hνHat : Measurable νHat)
    (hmDiffL2 : MemLp (fun z : ESp ι × ℝ ↦ mHat z.1 - m z.1) 2 P₀)
    (hνDiffL2 : MemLp (fun z : ESp ι × ℝ ↦ νHat (dropCoord j z.1) - ν (dropCoord j z.1)) 2 P₀) :
    MemLp (fun p : (ESp ι × ℝ) × ESp ι ↦
      mHat (cpiSample j νHat p.1.1 p.2) - m (cpiSample j νHat p.1.1 p.2))
      2 (P₀.prod (P₀.map Prod.fst)) ∧
    ∫ p : (ESp ι × ℝ) × ESp ι,
        (mHat (cpiSample j νHat p.1.1 p.2) - m (cpiSample j νHat p.1.1 p.2)) ^ 2
        ∂(P₀.prod (P₀.map Prod.fst)) ≤
      2 * l2PredSqDist P₀ mHat m +
        8 * ((K' : ℝ) + (K : ℝ)) ^ 2 *
          l2PredSqDist P₀ (fun x ↦ νHat (dropCoord j x)) (fun x ↦ ν (dropCoord j x)) := by
  let μX := P₀.map Prod.fst; let Q₂ := P₀.prod μX; have hν := hInn.1
  have _ := isProb_fst_map P₀
  have hmpFst : MeasurePreserving Prod.fst Q₂ P₀ := ⟨measurable_fst, by simp [Q₂]⟩
  have hmpSnd : MeasurePreserving Prod.snd Q₂ μX := ⟨measurable_snd, by simp [Q₂]⟩
  have hIdCpi := identDistrib_cpiSample_prod hInn
  let g : ESp ι → ℝ := fun x ↦ mHat x - m x
  have hgM : Measurable g := hmHatLip.continuous.measurable.sub hmLip.continuous.measurable
  have hTrueL2 : MemLp (fun p : (ESp ι × ℝ) × ESp ι ↦ g (cpiSample j ν p.1.1 p.2)) 2 Q₂ :=
    (hIdCpi.comp hgM).memLp_iff.mpr (hmDiffL2.comp_measurePreserving hmpFst)
  let δ : ESp ι → ℝ := fun x ↦ νHat (dropCoord j x) - ν (dropCoord j x)
  have hδM : Measurable δ := (hνHat.sub hν).comp (measurable_dropCoord j)
  have hδX : MemLp δ 2 μX :=
    (memLp_map_measure_iff hδM.aestronglyMeasurable measurable_fst.aemeasurable).mpr hνDiffL2
  have hδ1 : MemLp (fun p : (ESp ι × ℝ) × ESp ι ↦ δ p.1.1) 2 Q₂ :=
    hνDiffL2.comp_measurePreserving hmpFst
  have hδ2 : MemLp (fun p : (ESp ι × ℝ) × ESp ι ↦ δ p.2) 2 Q₂ :=
    hδX.comp_measurePreserving hmpSnd
  have hgLip (u v : ESp ι) : |g u - g v| ≤ ((K' : ℝ) + (K : ℝ)) * dist u v := by
    have h1 := hmHatLip.dist_le_mul u v; have h2 := hmLip.dist_le_mul u v
    rw [Real.dist_eq] at h1 h2
    calc |g u - g v| = |(mHat u - mHat v) - (m u - m v)| := by dsimp [g]; ring_nf
      _ ≤ |mHat u - mHat v| + |m u - m v| := abs_sub _ _
      _ ≤ (K' : ℝ) * dist u v + (K : ℝ) * dist u v := add_le_add h1 h2
      _ = ((K' : ℝ) + (K : ℝ)) * dist u v := by ring
  have hShiftLe (p : (ESp ι × ℝ) × ESp ι) :
      |g (cpiSample j νHat p.1.1 p.2) - g (cpiSample j ν p.1.1 p.2)| ≤
        ((K' : ℝ) + (K : ℝ)) * (|δ p.1.1| + |δ p.2|) := by
    refine (hgLip _ _).trans ?_
    rw [dist_cpiSample_cpiSample]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
  have hShiftMeas : Measurable (fun p : (ESp ι × ℝ) × ESp ι ↦
      g (cpiSample j νHat p.1.1 p.2) - g (cpiSample j ν p.1.1 p.2)) := by
    have := hmHatLip.continuous.measurable; have := hmLip.continuous.measurable; fun_prop
  have hShiftL2 : MemLp (fun p : (ESp ι × ℝ) × ESp ι ↦
      g (cpiSample j νHat p.1.1 p.2) - g (cpiSample j ν p.1.1 p.2)) 2 Q₂ :=
    ((hδ1.norm.add hδ2.norm).const_mul ((K' : ℝ) + (K : ℝ))).mono'
      hShiftMeas.aestronglyMeasurable (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; exact (hShiftLe p).trans_eq (by simp [Real.norm_eq_abs]))
  have hFullL2 : MemLp (fun p : (ESp ι × ℝ) × ESp ι ↦ g (cpiSample j νHat p.1.1 p.2)) 2 Q₂ :=
    (hShiftL2.add hTrueL2).ae_eq (.of_forall fun p ↦ by dsimp; ring)
  have hDomInt : Integrable (fun p : (ESp ι × ℝ) × ESp ι ↦
      2 * g (cpiSample j ν p.1.1 p.2) ^ 2 +
        4 * ((K' : ℝ) + (K : ℝ)) ^ 2 * (δ p.1.1 ^ 2 + δ p.2 ^ 2)) Q₂ :=
    (hTrueL2.integrable_sq.const_mul 2).add
      ((hδ1.integrable_sq.add hδ2.integrable_sq).const_mul _)
  have hPtLe (p : (ESp ι × ℝ) × ESp ι) :
      g (cpiSample j νHat p.1.1 p.2) ^ 2 ≤ 2 * g (cpiSample j ν p.1.1 p.2) ^ 2 +
        4 * ((K' : ℝ) + (K : ℝ)) ^ 2 * (δ p.1.1 ^ 2 + δ p.2 ^ 2) := by
    set a := g (cpiSample j ν p.1.1 p.2)
    set b := g (cpiSample j νHat p.1.1 p.2) - g (cpiSample j ν p.1.1 p.2)
    have h1 : g (cpiSample j νHat p.1.1 p.2) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
      rw [show g (cpiSample j νHat p.1.1 p.2) = a + b by dsimp [a, b]; ring]
      nlinarith [sq_nonneg (a - b)]
    have hb2 : b ^ 2 ≤ 2 * ((K' : ℝ) + (K : ℝ)) ^ 2 * (δ p.1.1 ^ 2 + δ p.2 ^ 2) := by
      have hs := pow_le_pow_left₀ (abs_nonneg b) (hShiftLe p) 2
      rw [sq_abs, mul_pow] at hs
      nlinarith [sq_nonneg (|δ p.1.1| - |δ p.2|), sq_abs (δ p.1.1), sq_abs (δ p.2),
        sq_nonneg ((K' : ℝ) + (K : ℝ))]
    nlinarith
  have hTrueEq : ∫ p : (ESp ι × ℝ) × ESp ι, g (cpiSample j ν p.1.1 p.2) ^ 2 ∂Q₂ =
      l2PredSqDist P₀ mHat m :=
    (hIdCpi.comp (hgM.pow_const 2)).integral_eq.trans
      (integral_comp_measurePreserving_real (f := Prod.fst)
        (g := fun z : ESp ι × ℝ ↦ g z.1 ^ 2) hmpFst
        ((hgM.comp measurable_fst).pow_const 2).aestronglyMeasurable)
  have hδ2Eq : ∫ p : (ESp ι × ℝ) × ESp ι, δ p.2 ^ 2 ∂Q₂ =
      l2PredSqDist P₀ (fun x ↦ νHat (dropCoord j x)) (fun x ↦ ν (dropCoord j x)) :=
    (integral_comp_measurePreserving_real (g := fun x ↦ δ x ^ 2) hmpSnd
      (hδM.pow_const 2).aestronglyMeasurable).trans
      (integral_map measurable_fst.aemeasurable (hδM.pow_const 2).aestronglyMeasurable)
  have hδ1Eq : ∫ p : (ESp ι × ℝ) × ESp ι, δ p.1.1 ^ 2 ∂Q₂ =
      l2PredSqDist P₀ (fun x ↦ νHat (dropCoord j x)) (fun x ↦ ν (dropCoord j x)) :=
    integral_comp_measurePreserving_real (f := Prod.fst)
      (g := fun z : ESp ι × ℝ ↦ δ z.1 ^ 2) hmpFst
      ((hδM.comp measurable_fst).pow_const 2).aestronglyMeasurable
  refine ⟨hFullL2, (integral_mono hFullL2.integrable_sq hDomInt hPtLe).trans_eq ?_⟩
  have hI := integral_add (hTrueL2.integrable_sq.const_mul 2)
    ((hδ1.integrable_sq.add hδ2.integrable_sq).const_mul (4 * ((K' : ℝ) + (K : ℝ)) ^ 2))
  have hId := integral_add hδ1.integrable_sq hδ2.integrable_sq
  simp only [Pi.add_apply] at hI hId
  rw [hI, integral_const_mul, hTrueEq, integral_const_mul, hId, hδ1Eq, hδ2Eq]
  ring

/-- Lipschitz `mHatParam` specialization of `hasQuarterRootRate_sobolCpiReducedPred`, deriving
`hmCpiL2` and `hmCpiRate` from `hmHatLip`, `hmLip`, `hB1`, and `hB3`. -/
theorem hasQuarterRootRate_sobolCpiReducedPred_of_lipschitzWith {Ω Θ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] {P₀ : Measure (EuclideanSpace ℝ ι × ℝ)}
    [IsProbabilityMeasure P₀] (j : ι) {nCal : ℕ → ℕ} (hnCal : ∀ n, 1 ≤ nCal n)
    {θHat : ∀ n, Ω n → Θ n} {mHatParam : ∀ n, Θ n → EuclideanSpace ℝ ι → ℝ}
    {νHatParam : ∀ n, Θ n → EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {XCal : ∀ n, Fin (nCal n) → Ω n → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι → ℝ} {mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {K K' : ℝ≥0}
    (hInn : HasAdditiveInnovation P₀ Prod.fst j ν)
    (hResL2 : MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j - ν (dropCoord j z.1)) 2 P₀)
    (hmLip : LipschitzWith K m) (hmHatLip : ∀ n θ, LipschitzWith K' (mHatParam n θ))
    (hmMinusMeas : Measurable mMinus) (hmL2 : MemLp (fun z ↦ m z.1) 2 P₀)
    (hmMinusEq : P₀[fun z ↦ m z.1 |
      MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1) inferInstance] =ᵐ[P₀]
      fun z ↦ mMinus (dropCoord j z.1))
    (hθ : ∀ n, Measurable (θHat n))
    (hMeas_mHat : ∀ n, Measurable (fun q : Θ n × EuclideanSpace ℝ ι ↦ mHatParam n q.1 q.2))
    (hMeas_νHat : ∀ n, Measurable (fun q :
      Θ n × EuclideanSpace ℝ {l : ι // l ≠ j} ↦ νHatParam n q.1 q.2))
    (hCalMeas : ∀ n k, Measurable (XCal n k))
    (hCalLaw : ∀ n k, HasLaw (XCal n k) (P₀.map Prod.fst) (P n))
    (hCalIndep : ∀ n, iIndepFun (XCal n) (P n))
    (hθCalIndep : ∀ n, IndepFun (θHat n) (fun ω k ↦ XCal n k ω) (P n))
    (hνDiffL2 : ∀ n θ, MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦
      νHatParam n θ (dropCoord j z.1) - ν (dropCoord j z.1)) 2 P₀)
    (hmDiffL2 : ∀ n θ, MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦ mHatParam n θ z.1 - m z.1) 2 P₀)
    (hB1 : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0)
      (fun n ω ↦ mHatParam n (θHat n ω)) m)
    (hB3 : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0)
      (fun n ω x ↦ νHatParam n (θHat n ω) (dropCoord j x)) (fun x ↦ ν (dropCoord j x)))
    (hnCalRate : Tendsto (fun n : ℕ ↦ √(n : ℝ) / (nCal n : ℝ)) atTop (𝓝 0)) :
    HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0)
      (fun n ω ↦ sobolCpiReducedPred j (mHatParam n (θHat n ω))
        (νHatParam n (θHat n ω)) (fun k ↦ XCal n k ω)) (fun x ↦ mMinus (dropCoord j x)) := by
  have hνHatMeas (n : ℕ) (θ : Θ n) : Measurable (νHatParam n θ) := by fun_prop
  have hmCpiL2 (n : ℕ) (θ : Θ n) : MemLp (fun p : (ESp ι × ℝ) × ESp ι ↦
      mHatParam n θ (cpiSample j (νHatParam n θ) p.1.1 p.2) -
        m (cpiSample j (νHatParam n θ) p.1.1 p.2)) 2 (P₀.prod (P₀.map Prod.fst)) :=
    (cpi_mHat_sq_bound_of_lipschitzWith j hInn hmLip (hmHatLip n θ) (hνHatMeas n θ)
      (hmDiffL2 n θ) (hνDiffL2 n θ)).1
  have hmCpiRate : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) *
      √(∫ p : (ESp ι × ℝ) × ESp ι,
        (mHatParam n (θHat n ω) (cpiSample j (νHatParam n (θHat n ω)) p.1.1 p.2) -
          m (cpiSample j (νHatParam n (θHat n ω)) p.1.1 p.2)) ^ 2
        ∂(P₀.prod (P₀.map Prod.fst)))})
      atTop (𝓝 0) := by
    intro ε hε
    let cK : ℝ := 8 * ((K' : ℝ) + (K : ℝ)) ^ 2 + 1; have hcK : 0 < cK := by positivity
    have hB1' := hB1 √(ε ^ 2 / 4) (by positivity)
    simp_rw [l2PredDist_sub_zero] at hB1'
    have hB3' := hB3 √(ε ^ 2 / (2 * cK)) (by positivity)
    simp_rw [l2PredDist_sub_zero] at hB3'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hB1'.add hB3') (.of_forall fun _ ↦ measureReal_nonneg)
      (.of_forall fun n ↦ measureReal_le_add_of_subset (P n) fun ω hω ↦ ?_)
    change ε ≤ _ at hω
    have hSq : ε ^ 2 ≤ √(n : ℝ) * ∫ p : (ESp ι × ℝ) × ESp ι,
        (mHatParam n (θHat n ω) (cpiSample j (νHatParam n (θHat n ω)) p.1.1 p.2) -
          m (cpiSample j (νHatParam n (θHat n ω)) p.1.1 p.2)) ^ 2
        ∂(P₀.prod (P₀.map Prod.fst)) := by
      have hs := pow_le_pow_left₀ hε.le hω 2
      rwa [← sqrt_mul_sq_eq_quarter_pow_sq, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
        at hs
    have hBnd := (cpi_mHat_sq_bound_of_lipschitzWith j hInn hmLip (hmHatLip n (θHat n ω))
      (hνHatMeas n (θHat n ω)) (hmDiffL2 n (θHat n ω)) (hνDiffL2 n (θHat n ω))).2
    have hBnd' := mul_le_mul_of_nonneg_left hBnd (Real.sqrt_nonneg n)
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (√(n : ℝ)) 2, mul_assoc 2,
      mul_comm (√(n : ℝ)) (8 * ((K' : ℝ) + (K : ℝ)) ^ 2), mul_assoc (8 * ((K' : ℝ) + (K : ℝ)) ^ 2),
      ← sq_l2PredDist, ← sq_l2PredDist, sqrt_mul_sq_eq_quarter_pow_sq,
      sqrt_mul_sq_eq_quarter_pow_sq] at hBnd'
    by_cases h1 : ε ^ 2 / 4 ≤ (((n : ℝ) ^ (1 / 4 : ℝ)) *
        l2PredDist P₀ (mHatParam n (θHat n ω)) m) ^ 2
    · exact Or.inl (by simpa [one_div] using (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (l2PredDist_nonneg _ _ _))))
    · have h2 : ε ^ 2 / (2 * cK) ≤ (((n : ℝ) ^ (1 / 4 : ℝ)) * l2PredDist P₀
          (fun x ↦ νHatParam n (θHat n ω) (dropCoord j x)) (fun x ↦ ν (dropCoord j x))) ^ 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * cK)]
        have := sq_nonneg (((n : ℝ) ^ (1 / 4 : ℝ)) * l2PredDist P₀
          (fun x ↦ νHatParam n (θHat n ω) (dropCoord j x)) (fun x ↦ ν (dropCoord j x)))
        dsimp [cK] at *; nlinarith [not_le.mp h1, hSq.trans hBnd']
      exact Or.inr (by simpa [one_div] using (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (l2PredDist_nonneg _ _ _))))
  exact hasQuarterRootRate_sobolCpiReducedPred P j hnCal hInn hResL2 hmLip hmMinusMeas hmL2
    hmMinusEq hθ hMeas_mHat hMeas_νHat hCalMeas hCalLaw hCalIndep hθCalIndep hνDiffL2 hmCpiL2
    hmCpiRate hB3 hnCalRate
end CalibrationFintype
end MonteCarloCalibration
end Papers.arxiv_2501_17520
end
