module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giovanni Brigati, Paolo
   Giudici, Giuseppe Toscani, "From Kinetic Theory to AI: a Rediscovery of High-Dimensional
   Divergences and Their Properties", arXiv:2507.11387 (v1), https://arxiv.org/abs/2507.11387v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
public import Papers.arxiv_2507_11387.Desiderata
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Statistics.GoodnessOfFit.ContinuousCrps
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Divergences of Interest: Wasserstein, Fourier, and Energy Distances

Formalization of Section 6 (and the $E_{2k}$ degeneracy remark of Section 7.1) of Auricchio,
Brigati, Giudici, and Toscani, `"From Kinetic Theory to AI: a Rediscovery of High-Dimensional
Divergences and Their Properties"` (`arXiv:2507.11387v1`), under standard Lean axioms.

## Main declarations

- Section 6.1: `wassersteinEDistProb`, `wassersteinDiv`, `isDivMetricOn_wassersteinDiv`,
  `wassersteinEDistProb_one_eq_iSup`, `isScaleSensitiveOn_wassersteinDiv`,
  `isConvSubadditiveOn_wassersteinDiv`, `isZolotarevIdealOn_wassersteinDiv`,
  `isConvexConvSubadditiveOn_wassersteinDiv`.
- Section 6.2: `charFunNeg`, `fourierLInfEDist`, `fourierMeasure`, `fourierSqEDist`,
  `fourierDivEDist`, `fourierDiv`, `isDivMetricOn_fourierDiv`, `isScaleSensitiveOn_fourierDiv`,
  `norm_charFunNeg_sub_le_of_equalMomentsUpTo`, `fourierSqEDist_lt_top_of_equalMomentsUpTo`,
  `isDivMetricOn_fourierDiv_momentFiber`, `isScaleSensitiveOn_fourierDiv_momentFiber`,
  `nat_match_order_iff`.
- Section 6.3 & $E_{2k}$ remark: `energyCrossLIntegral`, `energyCrossIntegral`, `energySign`,
  `rawEnergyQuadForm`, `energySq`, `energyDiv`, `isScaleSensitiveOn_energyDiv`,
  `rawEnergyQuadForm_one_eq_two_mul_cramerSq`, `energyDiv_one_eq_sqrt_two_mul_cramerDiv`,
  `rawEnergyQuadForm_one_eq_gini`, `rawEnergyQuadForm_zero`, `rawEnergyQuadForm_two_eq`,
  `rawEnergyQuadForm_two_nat_eq_zero_of_equalMomentsUpTo`, `not_isDivMetric_energyDiv_two`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators ComplexConjugate

namespace Papers.arxiv_2507_11387

/-! ### Section 6.1: Wasserstein Divergences -/

section WassersteinDivergence

/-- Extended `p`-Wasserstein distance on `𝒫(ℝⁿ)`. -/
def wassersteinEDistProb {n : ℕ} (p : ℝ≥0∞) (μ ν : ProbMeasure n) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist p (μ : Measure (EuclidVec n)) (ν : Measure (EuclidVec n))
/-- Definitional equation for `wassersteinEDistProb`. -/
theorem wassersteinEDistProb_def {n : ℕ} (p : ℝ≥0∞) (μ ν : ProbMeasure n) :
    wassersteinEDistProb p μ ν =
      TauCeti.wassersteinEDist p (μ : Measure (EuclidVec n)) (ν : Measure (EuclidVec n)) := by rfl
/-- Real-valued `p`-Wasserstein divergence on `𝒫(ℝⁿ)`. -/
def wassersteinDiv {n : ℕ} (p : ℝ≥0∞) (μ ν : ProbMeasure n) : ℝ :=
  (wassersteinEDistProb p μ ν).toReal
/-- Definitional equation for `wassersteinDiv`. -/
theorem wassersteinDiv_def {n : ℕ} (p : ℝ≥0∞) (μ ν : ProbMeasure n) :
    wassersteinDiv p μ ν = (wassersteinEDistProb p μ ν).toReal := by rfl
/-- Extended Wasserstein self-distance vanishes. -/
@[simp, grind =] theorem wassersteinEDistProb_self {n : ℕ} (p : ℝ≥0∞) (μ : ProbMeasure n) :
    wassersteinEDistProb p μ μ = 0 := TauCeti.wassersteinEDist_self p _
/-- Symmetry of `wassersteinEDistProb`. -/
theorem wassersteinEDistProb_comm {n : ℕ} (p : ℝ≥0∞) (μ ν : ProbMeasure n) :
    wassersteinEDistProb p μ ν = wassersteinEDistProb p ν μ :=
  TauCeti.wassersteinEDist_comm measurable_edist p _ _
/-- Triangle inequality for `wassersteinEDistProb` when `1 ≤ p`. -/
theorem wassersteinEDistProb_triangle {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (μ ν ρ : ProbMeasure n) :
    wassersteinEDistProb p μ ρ ≤ wassersteinEDistProb p μ ν + wassersteinEDistProb p ν ρ :=
  TauCeti.wassersteinEDist_triangle measurable_edist hp _ _ _
/-- Finiteness of `wassersteinEDistProb` between measures with finite `p`-th moment. -/
theorem wassersteinEDistProb_ne_top {n : ℕ} {p : ℝ≥0∞} {μ ν : ProbMeasure n}
    (hμ : HasFiniteMoment p μ) (hν : HasFiniteMoment p ν) : wassersteinEDistProb p μ ν ≠ ⊤ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
    (hasFiniteMoment_iff.mp hμ)).mp (hasFiniteMoment_iff.mp hν)
/-- Real-valued Wasserstein self-divergence vanishes. -/
@[simp, grind =] theorem wassersteinDiv_self {n : ℕ} (p : ℝ≥0∞) (μ : ProbMeasure n) :
    wassersteinDiv p μ μ = 0 := by simp [wassersteinDiv_def]
/-- Symmetry of `wassersteinDiv`. -/
theorem wassersteinDiv_symm {n : ℕ} (p : ℝ≥0∞) (μ ν : ProbMeasure n) :
    wassersteinDiv p μ ν = wassersteinDiv p ν μ := by
  rw [wassersteinDiv_def, wassersteinDiv_def, wassersteinEDistProb_comm]
/-- Nonnegativity of `wassersteinDiv`. -/
theorem wassersteinDiv_nonneg {n : ℕ} (p : ℝ≥0∞) (μ ν : ProbMeasure n) :
    0 ≤ wassersteinDiv p μ ν := ENNReal.toReal_nonneg

/-- Definiteness of `wassersteinDiv p` for `p ≠ 0` on finite-`p`-moment measures. -/
theorem wassersteinDiv_eq_zero_iff {n : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) {μ ν : ProbMeasure n}
    (hμ : HasFiniteMoment p μ) (hν : HasFiniteMoment p ν) :
    wassersteinDiv p μ ν = 0 ↔ μ = ν := by
  rw [wassersteinDiv_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (wassersteinEDistProb_ne_top hμ hν), wassersteinEDistProb_def]
  exact ⟨fun h ↦ ProbabilityMeasure.toMeasure_injective
      (TauCeti.eq_of_wassersteinEDist_eq_zero hp0 _ _ h),
    fun h ↦ h ▸ TauCeti.wassersteinEDist_self p _⟩

/-- Triangle inequality for `wassersteinDiv p` (`1 ≤ p`) on finite-`p`-moment measures. -/
theorem wassersteinDiv_triangle {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {μ ν ζ : ProbMeasure n}
    (hμ : HasFiniteMoment p μ) (hν : HasFiniteMoment p ν) (hζ : HasFiniteMoment p ζ) :
    wassersteinDiv p μ ν ≤ wassersteinDiv p μ ζ + wassersteinDiv p ζ ν := by
  have h1 := wassersteinEDistProb_ne_top hμ hζ; have h2 := wassersteinEDistProb_ne_top hζ hν
  rw [wassersteinDiv_def, wassersteinDiv_def, wassersteinDiv_def, ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (wassersteinEDistProb_triangle hp μ ζ ν)

/-- `wassersteinDiv p` (`1 ≤ p`) is a divergence metric on finite-`p`-moment laws. -/
theorem isDivMetricOn_wassersteinDiv {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsDivMetricOn (wassersteinDiv p) {μ : ProbMeasure n | HasFiniteMoment p μ} where
  nonneg _ _ _ _ := wassersteinDiv_nonneg p _ _
  eq_zero_iff _ hμ _ hν := wassersteinDiv_eq_zero_iff (zero_lt_one.trans_le hp).ne' hμ hν
  symm _ _ _ _ := wassersteinDiv_symm p _ _
  triangle _ hμ _ hν _ hζ := wassersteinDiv_triangle hp hμ hν hζ

/-- Kantorovich–Rubinstein duality for `1`-Wasserstein extended distance. -/
theorem wassersteinEDistProb_one_eq_iSup {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : HasFiniteMoment 1 μ) (hν : HasFiniteMoment 1 ν) :
    wassersteinEDistProb 1 μ ν =
      ⨆ (f : EuclidVec n → ℝ) (_ : LipschitzWith 1 f),
        ENNReal.ofReal (∫ x, f x ∂(μ : Measure (EuclidVec n)) -
          ∫ x, f x ∂(ν : Measure (EuclidVec n))) :=
  TauCeti.wassersteinEDist_one_eq_iSup (hasFiniteMoment_iff.mp hμ) (hasFiniteMoment_iff.mp hν)

/-- Point-normalized Kantorovich–Rubinstein duality for `1`-Wasserstein distance. -/
theorem wassersteinEDistProb_one_eq_iSup_apply_eq_zero {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : HasFiniteMoment 1 μ) (hν : HasFiniteMoment 1 ν) (x₀ : EuclidVec n) :
    wassersteinEDistProb 1 μ ν =
      ⨆ (f : EuclidVec n → ℝ) (_ : LipschitzWith 1 f) (_ : f x₀ = 0),
        ENNReal.ofReal (∫ x, f x ∂(μ : Measure (EuclidVec n)) -
          ∫ x, f x ∂(ν : Measure (EuclidVec n))) :=
  TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero
    (hasFiniteMoment_iff.mp hμ) (hasFiniteMoment_iff.mp hν) x₀

/-- `ENNReal.ofReal` bound on `1`-Lipschitz expectation differences by `wassersteinDiv 1`. -/
theorem ofReal_integral_sub_integral_le_wassersteinDiv_one {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : HasFiniteMoment 1 μ) (hν : HasFiniteMoment 1 ν) {f : EuclidVec n → ℝ}
    (hf : LipschitzWith 1 f) :
    ENNReal.ofReal (∫ x, f x ∂(μ : Measure (EuclidVec n)) -
        ∫ x, f x ∂(ν : Measure (EuclidVec n))) ≤ ENNReal.ofReal (wassersteinDiv 1 μ ν) := by
  have hle := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf
    ((hasFiniteMoment_iff.mp hμ).integrable_of_lipschitzWith hf)
    ((hasFiniteMoment_iff.mp hν).integrable_of_lipschitzWith hf)
  rwa [← wassersteinEDistProb_def,
    ← ENNReal.ofReal_toReal (wassersteinEDistProb_ne_top hμ hν)] at hle

/-- Absolute bound on `1`-Lipschitz expectation differences by `wassersteinDiv 1`. -/
theorem abs_integral_sub_integral_le_wassersteinDiv_one {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : HasFiniteMoment 1 μ) (hν : HasFiniteMoment 1 ν) {f : EuclidVec n → ℝ}
    (hf : LipschitzWith 1 f) :
    |∫ x, f x ∂(μ : Measure (EuclidVec n)) - ∫ x, f x ∂(ν : Measure (EuclidVec n))| ≤
      wassersteinDiv 1 μ ν := by
  have hpos := ofReal_integral_sub_integral_le_wassersteinDiv_one hμ hν hf
  have hneg := ofReal_integral_sub_integral_le_wassersteinDiv_one hμ hν hf.neg
  simp only [Pi.neg_apply, integral_neg, sub_neg_eq_add] at hneg
  rw [ENNReal.ofReal_le_ofReal_iff (wassersteinDiv_nonneg 1 μ ν)] at hpos hneg
  exact abs_le.mpr ⟨by linarith, hpos⟩

private lemma lipschitzWith_const_smul {n : ℕ} (c : ℝ) :
    LipschitzWith ‖c‖₊ (fun x : EuclidVec n ↦ c • x) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
private lemma wassersteinEDistProb_probScale_le {n : ℕ} (p : ℝ≥0∞) (c : ℝ) (μ ν : ProbMeasure n) :
    wassersteinEDistProb p (probScale c μ) (probScale c ν) ≤
      ‖c‖ₑ * wassersteinEDistProb p μ ν := by
  have h := TauCeti.wassersteinEDist_map_le_mul (p := p) measurable_edist
    (continuous_const_smul c).measurable (lipschitzWith_const_smul c)
    (μ : Measure (EuclidVec n)) (ν : Measure (EuclidVec n))
  rw [← eNorm_eq_nnNorm] at h; simpa [wassersteinEDistProb_def, probScale_toMeasure] using h

/-- Scaling homogeneity of `wassersteinEDistProb` under scalar dilation. -/
theorem wassersteinEDistProb_probScale {n : ℕ} (p : ℝ≥0∞) (c : ℝ) (μ ν : ProbMeasure n) :
    wassersteinEDistProb p (probScale c μ) (probScale c ν) =
      ‖c‖ₑ * wassersteinEDistProb p μ ν := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [wassersteinEDistProb_def]
  refine le_antisymm (wassersteinEDistProb_probScale_le p c μ ν) ?_
  have hinv := wassersteinEDistProb_probScale_le p c⁻¹ (probScale c μ) (probScale c ν)
  rw [probScale_mul, probScale_mul, inv_mul_cancel₀ hc, probScale_one, probScale_one] at hinv
  calc ‖c‖ₑ * wassersteinEDistProb p μ ν
      ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * wassersteinEDistProb p (probScale c μ) (probScale c ν)) := by gcongr
    _ = wassersteinEDistProb p (probScale c μ) (probScale c ν) := by
        rw [← mul_assoc, eNorm_inv hc, ENNReal.mul_inv_cancel (by simp [hc]) eNorm_ne_top, one_mul]
/-- Scaling homogeneity of `wassersteinDiv` under scalar dilation on finite-moment laws. -/
theorem wassersteinDiv_probScale {n : ℕ} (p : ℝ≥0∞) (c : ℝ) {μ ν : ProbMeasure n}
    (hμ : HasFiniteMoment p μ) (hν : HasFiniteMoment p ν) :
    wassersteinDiv p (probScale c μ) (probScale c ν) = |c| * wassersteinDiv p μ ν := by
  have hfin : wassersteinEDistProb p μ ν ≠ ⊤ := wassersteinEDistProb_ne_top hμ hν
  have hfin_c : wassersteinEDistProb p (probScale c μ) (probScale c ν) ≠ ⊤ := by
    rw [wassersteinEDistProb_probScale]
    exact ENNReal.mul_ne_top eNorm_ne_top hfin
  rw [← ENNReal.ofReal_eq_ofReal_iff (wassersteinDiv_nonneg p _ _)
      (mul_nonneg (abs_nonneg c) (wassersteinDiv_nonneg p μ ν)),
    wassersteinDiv_def, ENNReal.ofReal_toReal hfin_c, ENNReal.ofReal_mul (abs_nonneg c),
    ← Real.eNorm_eq_ofReal_abs, wassersteinDiv_def, ENNReal.ofReal_toReal hfin,
    wassersteinEDistProb_probScale]
/-- `wassersteinDiv p` is `1`-scale sensitive on finite-`p`-moment measures. -/
theorem isScaleSensitiveOn_wassersteinDiv {n : ℕ} (p : ℝ≥0∞) :
    IsScaleSensitiveOn (wassersteinDiv p (n := n)) 1
      {μ : ProbMeasure n | HasFiniteMoment p μ} :=
  fun c _ hμ _ hν ↦ by rw [rpow_one, wassersteinDiv_probScale p c hμ hν]

/-- Convolution sub-additivity of `wassersteinEDistProb` for `1 ≤ p`. -/
theorem wassersteinEDistProb_conv_le {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (μ ν ρ η : ProbMeasure n) :
    wassersteinEDistProb p (probConv μ ρ) (probConv ν η) ≤
      wassersteinEDistProb p μ ν + wassersteinEDistProb p ρ η := by
  refine (wassersteinEDistProb_triangle hp _ (probConv ν ρ) _).trans ?_
  simp only [wassersteinEDistProb_def, probConv_toMeasure]
  exact add_le_add (TauCeti.wassersteinEDist_conv_right_le measurable_edist _ _ _)
    (TauCeti.wassersteinEDist_conv_left_le measurable_edist _ _ _)
/-- `wassersteinDiv p` (`1 ≤ p`) is convolution sub-additive on finite-`p`-moment laws. -/
theorem isConvSubadditiveOn_wassersteinDiv {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsConvSubadditiveOn (wassersteinDiv p) {μ : ProbMeasure n | HasFiniteMoment p μ} := by
  intro μ hμ ν hν ρ hρ η hη
  have h1 := wassersteinEDistProb_ne_top hμ hν; have h2 := wassersteinEDistProb_ne_top hρ hη
  rw [wassersteinDiv_def, wassersteinDiv_def, wassersteinDiv_def, ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (wassersteinEDistProb_conv_le hp μ ν ρ η)
/-- `wassersteinDiv p` (`1 ≤ p`) is a Zolotarev ideal divergence on finite-moment laws. -/
theorem isZolotarevIdealOn_wassersteinDiv {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsZolotarevIdealOn (wassersteinDiv p) {μ : ProbMeasure n | HasFiniteMoment p μ} :=
  ⟨isConvSubadditiveOn_wassersteinDiv hp, isScaleSensitiveOn_wassersteinDiv p⟩
/-- `wassersteinDiv p` (`1 ≤ p`) is convex-convolution sub-additive on finite-moment laws. -/
theorem isConvexConvSubadditiveOn_wassersteinDiv {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsConvexConvSubadditiveOn (wassersteinDiv p) {μ : ProbMeasure n | HasFiniteMoment p μ} := by
  refine (isZolotarevIdealOn_wassersteinDiv hp).isConvexConvSubadditiveOn
    (fun _ _ _ _ ↦ wassersteinDiv_nonneg p _ _) (fun c _ μ hμ ↦ ?_)
  rw [Set.mem_ofPred_eq, hasFiniteMoment_iff, probScale_toMeasure]
  exact TauCeti.HasFiniteMoment.map (hasFiniteMoment_iff.mp hμ) (fun _ ↦ measurable_edist_right)
    (continuous_const_smul c).measurable (lipschitzWith_const_smul c)

end WassersteinDivergence

/-! ### Section 6.2: Fourier-Based Metrics -/

section FourierMetrics

/-- Fourier transform `μ̂(ξ) = ∫ e^{-i ⟨x, ξ⟩} dμ(x)` matching the paper's sign convention. -/
def charFunNeg {n : ℕ} (μ : ProbMeasure n) (ξ : EuclidVec n) : ℂ :=
  MeasureTheory.charFun (μ : Measure (EuclidVec n)) (-ξ)
/-- Definitional equation for `charFunNeg`. -/
theorem charFunNeg_def {n : ℕ} (μ : ProbMeasure n) (ξ : EuclidVec n) :
    charFunNeg μ ξ = MeasureTheory.charFun (μ : Measure (EuclidVec n)) (-ξ) := by rfl
/-- Integral representation of `charFunNeg μ ξ`. -/
theorem charFunNeg_apply {n : ℕ} (μ : ProbMeasure n) (ξ : EuclidVec n) :
    charFunNeg μ ξ =
      ∫ x, Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)) ∂(μ : Measure (EuclidVec n)) := by
  rw [charFunNeg_def, charFun_apply]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [inner_neg_right, neg_mul])
/-- Evaluation of `charFunNeg` at frequency `0`. -/
@[simp] theorem charFunNeg_zero {n : ℕ} (μ : ProbMeasure n) :
    charFunNeg μ 0 = 1 := by simp [charFunNeg_def]
/-- Hermitian symmetry `μ̂(-ξ) = conj (μ̂(ξ))` for `charFunNeg`. -/
theorem charFunNeg_neg {n : ℕ} (μ : ProbMeasure n) (ξ : EuclidVec n) :
    charFunNeg μ (-ξ) = conj (charFunNeg μ ξ) := by
  rw [charFunNeg_def, charFunNeg_def, neg_neg, ← charFun_neg (-ξ), neg_neg]
/-- Pointwise unit bound `‖charFunNeg μ ξ‖ ≤ 1`. -/
theorem norm_charFunNeg_le_one {n : ℕ} (μ : ProbMeasure n) (ξ : EuclidVec n) :
    ‖charFunNeg μ ξ‖ ≤ 1 := norm_charFun_le_one (-ξ)
/-- Continuity of `charFunNeg μ`. -/
@[fun_prop] theorem continuous_charFunNeg {n : ℕ} (μ : ProbMeasure n) :
    Continuous (charFunNeg μ) :=
  (MeasureTheory.continuous_charFun (μ := (μ : Measure (EuclidVec n)))).comp continuous_neg
/-- Dilation scaling identity for `charFunNeg`. -/
theorem charFunNeg_probScale {n : ℕ} (c : ℝ) (μ : ProbMeasure n) (ξ : EuclidVec n) :
    charFunNeg (probScale c μ) ξ = charFunNeg μ (c • ξ) := by
  rw [charFunNeg_def, probScale_toMeasure, charFun_map_smul, smul_neg, charFunNeg_def]
/-- Convolution-to-product identity for `charFunNeg`. -/
theorem charFunNeg_probConv {n : ℕ} (μ ν : ProbMeasure n) (ξ : EuclidVec n) :
    charFunNeg (probConv μ ν) ξ = charFunNeg μ ξ * charFunNeg ν ξ := by
  rw [charFunNeg_def, probConv_toMeasure, charFun_conv, charFunNeg_def, charFunNeg_def]
/-- Linear pushforward identity for `charFunNeg` via the transpose matrix. -/
theorem charFunNeg_probLinearMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : ProbMeasure n) (ξ : EuclidVec n) :
    charFunNeg (probLinearMap A μ) ξ =
      charFunNeg μ (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.transpose A) ξ) := by
  rw [charFunNeg_def, probLinearMap_toMeasure, charFun_apply, charFunNeg_def, charFun_apply,
    integral_map (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.aemeasurable (by fun_prop)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  rw [show ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x, -ξ⟫ =
      ⟪x, -(Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.transpose A) ξ)⟫ by
    rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, map_neg, real_inner_comm]]

/-- `L^∞`-type Fourier distance `𝔽_s(μ, ν) = sup_{ξ ≠ 0} ‖μ̂(ξ) - ν̂(ξ)‖ / ‖ξ‖^s`. -/
def fourierLInfEDist {n : ℕ} (s : ℝ) (μ ν : ProbMeasure n) : ℝ≥0∞ :=
  ⨆ (ξ : EuclidVec n) (_ : ξ ≠ 0), ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ / ‖ξ‖ₑ ^ s
/-- Definitional equation for `fourierLInfEDist`. -/
theorem fourierLInfEDist_def {n : ℕ} (s : ℝ) (μ ν : ProbMeasure n) :
    fourierLInfEDist s μ ν =
      ⨆ (ξ : EuclidVec n) (_ : ξ ≠ 0), ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ / ‖ξ‖ₑ ^ s := by rfl

private lemma enorm_smul_rpow_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0) (s : ℝ) (ξ : EuclidVec n) :
    ‖c • ξ‖ₑ ^ s = ENNReal.ofReal (|c| ^ s) * ‖ξ‖ₑ ^ s := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [smul_zero, eNorm_zero]
    rcases lt_trichotomy s 0 with hs | rfl | hs <;>
      [rw [ENNReal.zero_rpow_of_neg hs,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos (abs_pos.mpr hc) s)).ne'];
       simp; rw [ENNReal.zero_rpow_of_pos hs, mul_zero]]
  have h1 := abs_pos.mpr hc; have h2 := norm_pos_iff.mpr hξ
  rw [← ofReal_norm, norm_smul, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_pos (mul_pos h1 h2),
    mul_rpow h1.le h2.le, ENNReal.ofReal_mul (rpow_nonneg h1.le s),
    ← ENNReal.ofReal_rpow_of_pos h1, ← ENNReal.ofReal_rpow_of_pos h2, ofReal_norm]

/-- Scaling homogeneity of `fourierLInfEDist s` for nonzero scalar dilations. -/
theorem fourierLInfEDist_probScale_ne_zero {n : ℕ} (s : ℝ) {c : ℝ} (hc : c ≠ 0)
    (μ ν : ProbMeasure n) :
    fourierLInfEDist s (probScale c μ) (probScale c ν) =
      ENNReal.ofReal (|c| ^ s) * fourierLInfEDist s μ ν := by
  have hpos : ENNReal.ofReal (|c| ^ s) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos (abs_pos.mpr hc) s)).ne'
  have hrew (ξ : EuclidVec n) :
      ‖charFunNeg (probScale c μ) ξ - charFunNeg (probScale c ν) ξ‖ₑ / ‖ξ‖ₑ ^ s =
        ENNReal.ofReal (|c| ^ s) *
          (‖charFunNeg μ (c • ξ) - charFunNeg ν (c • ξ)‖ₑ / ‖c • ξ‖ₑ ^ s) := by
    rw [charFunNeg_probScale, charFunNeg_probScale, enorm_smul_rpow_ne_zero hc s ξ,
      div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top),
      mul_left_comm, ← mul_assoc (ENNReal.ofReal (|c| ^ s)),
      ENNReal.mul_inv_cancel hpos ENNReal.ofReal_ne_top, one_mul]
  refine le_antisymm (iSup₂_le fun ξ hξ ↦ (hrew ξ).le.trans (mul_le_mul_right
    (le_iSup₂ (f := fun η (_ : η ≠ 0) ↦ ‖charFunNeg μ η - charFunNeg ν η‖ₑ / ‖η‖ₑ ^ s)
      (c • ξ) (smul_ne_zero hc hξ)) _)) ?_
  rw [fourierLInfEDist_def, ENNReal.mul_iSup]; refine iSup_le fun η ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_le fun hη ↦ ?_
  calc ENNReal.ofReal (|c| ^ s) * (‖charFunNeg μ η - charFunNeg ν η‖ₑ / ‖η‖ₑ ^ s)
      = ‖charFunNeg (probScale c μ) (c⁻¹ • η) - charFunNeg (probScale c ν) (c⁻¹ • η)‖ₑ /
          ‖c⁻¹ • η‖ₑ ^ s := by rw [hrew (c⁻¹ • η), smul_smul, mul_inv_cancel₀ hc, one_smul]
    _ ≤ fourierLInfEDist s (probScale c μ) (probScale c ν) := le_iSup₂ (f := fun ξ (_ : ξ ≠ 0) ↦
        ‖charFunNeg (probScale c μ) ξ - charFunNeg (probScale c ν) ξ‖ₑ / ‖ξ‖ₑ ^ s)
        (c⁻¹ • η) (smul_ne_zero (inv_ne_zero hc) hη)

/-- Weighted Lebesgue measure `‖ξ‖^{-s} dξ` on `ℝⁿ`. -/
def fourierMeasure {n : ℕ} (s : ℝ) : Measure (EuclidVec n) :=
  volume.withDensity (fun ξ ↦ ‖ξ‖ₑ ^ (-s))
/-- Definitional equation for `fourierMeasure`. -/
theorem fourierMeasure_def {n : ℕ} (s : ℝ) :
    fourierMeasure (n := n) s = volume.withDensity (fun ξ ↦ ‖ξ‖ₑ ^ (-s)) := by rfl
/-- Squared `L^2`-Fourier extended distance `ℱ_s(μ, ν)² = ∫ ‖μ̂(ξ) - ν̂(ξ)‖² ‖ξ‖^{-s} dξ`. -/
def fourierSqEDist {n : ℕ} (s : ℝ) (μ ν : ProbMeasure n) : ℝ≥0∞ :=
  ∫⁻ ξ : EuclidVec n, ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-s)
/-- Definitional equation for `fourierSqEDist`. -/
theorem fourierSqEDist_def {n : ℕ} (s : ℝ) (μ ν : ProbMeasure n) :
    fourierSqEDist s μ ν =
      ∫⁻ ξ : EuclidVec n, ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-s) := by rfl
/-- Extended `L^2`-Fourier distance `ℱ_s(μ, ν) = (∫ ‖μ̂(ξ) - ν̂(ξ)‖² ‖ξ‖^{-s} dξ)^{1/2}`. -/
def fourierDivEDist {n : ℕ} (s : ℝ) (μ ν : ProbMeasure n) : ℝ≥0∞ :=
  (fourierSqEDist s μ ν) ^ (1 / 2 : ℝ)
/-- Definitional equation for `fourierDivEDist`. -/
theorem fourierDivEDist_def {n : ℕ} (s : ℝ) (μ ν : ProbMeasure n) :
    fourierDivEDist s μ ν = (fourierSqEDist s μ ν) ^ (1 / 2 : ℝ) := by rfl
/-- Real-valued `L^2`-Fourier divergence `ℱ_s(μ, ν)`. -/
def fourierDiv {n : ℕ} (s : ℝ) (μ ν : ProbMeasure n) : ℝ := (fourierDivEDist s μ ν).toReal
/-- Definitional equation for `fourierDiv`. -/
theorem fourierDiv_def {n : ℕ} (s : ℝ) (μ ν : ProbMeasure n) :
    fourierDiv s μ ν = (fourierDivEDist s μ ν).toReal := by rfl

private lemma measurable_enorm_rpow {n : ℕ} (r : ℝ) :
    Measurable (fun ξ : EuclidVec n ↦ ‖ξ‖ₑ ^ r) :=
  (ENNReal.continuous_rpow_const.comp continuous_eNorm).measurable

/-- Expresses `fourierDivEDist s` as an `L^2` norm with respect to `fourierMeasure s`. -/
theorem fourierDivEDist_eq_eLpNorm {n : ℕ} (s : ℝ) (μ ν : ProbMeasure n) :
    fourierDivEDist s μ ν =
      eLpNorm (fun ξ ↦ charFunNeg μ ξ - charFunNeg ν ξ) 2 (fourierMeasure s) := by
  have hm : AEStronglyMeasurable (fun ξ ↦ charFunNeg μ ξ - charFunNeg ν ξ) (fourierMeasure s) :=
    ((continuous_charFunNeg μ).sub (continuous_charFunNeg ν)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by simp) hm, ENNReal.toReal_ofNat,
    fourierDivEDist_def, one_div, fourierSqEDist_def, fourierMeasure_def,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_enorm_rpow (-s)) (by fun_prop)]
  congr 1; exact lintegral_congr fun ξ ↦ by simp [Pi.mul_apply, mul_comm]

/-- Expresses `fourierSqEDist s` as a squared `L^2` norm for `fourierMeasure s`. -/
theorem fourierSqEDist_eq_eLpNorm_sq {n : ℕ} (s : ℝ) (μ ν : ProbMeasure n) :
    fourierSqEDist s μ ν =
      eLpNorm (fun ξ ↦ charFunNeg μ ξ - charFunNeg ν ξ) 2 (fourierMeasure s) ^ 2 := by
  rw [← fourierDivEDist_eq_eLpNorm, fourierDivEDist_def, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]; norm_num

/-- Squared extended Fourier self-distance vanishes. -/
@[simp, grind =] theorem fourierSqEDist_self {n : ℕ} (s : ℝ) (μ : ProbMeasure n) :
    fourierSqEDist s μ μ = 0 := by simp [fourierSqEDist_def]
/-- Symmetry of `fourierSqEDist`. -/
theorem fourierSqEDist_comm {n : ℕ} (s : ℝ) (μ ν : ProbMeasure n) :
    fourierSqEDist s μ ν = fourierSqEDist s ν μ := by
  simp only [fourierSqEDist_def, eNorm_sub_rev]
/-- Extended Fourier self-distance vanishes. -/
@[simp, grind =] theorem fourierDivEDist_self {n : ℕ} (s : ℝ) (μ : ProbMeasure n) :
    fourierDivEDist s μ μ = 0 := by simp [fourierDivEDist_def]
/-- Symmetry of `fourierDivEDist`. -/
theorem fourierDivEDist_comm {n : ℕ} (s : ℝ) (μ ν : ProbMeasure n) :
    fourierDivEDist s μ ν = fourierDivEDist s ν μ := by
  rw [fourierDivEDist_def, fourierSqEDist_comm, fourierDivEDist_def]

/-- Triangle inequality for `fourierDivEDist`. -/
theorem fourierDivEDist_triangle {n : ℕ} (s : ℝ) (μ ν ζ : ProbMeasure n) :
    fourierDivEDist s μ ν ≤ fourierDivEDist s μ ζ + fourierDivEDist s ζ ν := by
  rw [fourierDivEDist_eq_eLpNorm, fourierDivEDist_eq_eLpNorm, fourierDivEDist_eq_eLpNorm,
    show (fun ξ ↦ charFunNeg μ ξ - charFunNeg ν ξ) =
      (fun ξ ↦ charFunNeg μ ξ - charFunNeg ζ ξ) + (fun ξ ↦ charFunNeg ζ ξ - charFunNeg ν ξ) by
      ext ξ; simp]
  exact eLpNorm_add_le one_le_two

/-- Definiteness of `fourierSqEDist`: vanishing iff the measures coincide. -/
theorem fourierSqEDist_eq_zero_iff {n : ℕ} {s : ℝ} {μ ν : ProbMeasure n} :
    fourierSqEDist s μ ν = 0 ↔ μ = ν := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ h ▸ fourierSqEDist_self s μ⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact ProbabilityMeasure.toMeasure_injective (Measure.ext fun t _ ↦ by
      rcases Set.eq_empty_or_nonempty t with rfl | hne <;>
        [simp; simp [Subsingleton.eq_univ_of_nonempty hne]])
  have : NeZero n := ⟨hn⟩
  rw [fourierSqEDist_def, lintegral_eq_zero_iff (by fun_prop)] at hzero
  have hae : charFunNeg μ =ᵐ[volume] charFunNeg ν := by
    filter_upwards [hzero, compl_mem_ae_iff.mpr (measure_singleton (0 : EuclidVec n))]
      with ξ hξ hne
    have hpos := norm_pos_iff.mpr hne
    have hw : ‖ξ‖ₑ ^ (-s) ≠ 0 := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]
      exact (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos hpos (-s))).ne'
    exact sub_eq_zero.mp (eNorm_eq_zero.mp (by simpa using (mul_eq_zero.mp hξ).resolve_right hw))
  have hfun := Measure.eq_of_ae_eq hae (continuous_charFunNeg μ) (continuous_charFunNeg ν)
  exact ProbabilityMeasure.toMeasure_injective
    (Measure.ext_of_charFun (funext fun ξ ↦ by simpa [charFunNeg_def] using congrFun hfun (-ξ)))

/-- Definiteness of `fourierDivEDist`: vanishing iff the measures coincide. -/
theorem fourierDivEDist_eq_zero_iff {n : ℕ} {s : ℝ} {μ ν : ProbMeasure n} :
    fourierDivEDist s μ ν = 0 ↔ μ = ν := by
  rw [fourierDivEDist_def, ENNReal.rpow_eq_zero_iff]; norm_num [fourierSqEDist_eq_zero_iff]
/-- Nonnegativity of `fourierDiv`. -/
theorem fourierDiv_nonneg {n : ℕ} (s : ℝ) (μ ν : ProbMeasure n) :
    0 ≤ fourierDiv s μ ν := ENNReal.toReal_nonneg
/-- Real-valued Fourier self-divergence vanishes. -/
@[simp, grind =] theorem fourierDiv_self {n : ℕ} (s : ℝ) (μ : ProbMeasure n) :
    fourierDiv s μ μ = 0 := by simp [fourierDiv_def]
/-- Symmetry of `fourierDiv`. -/
theorem fourierDiv_symm {n : ℕ} (s : ℝ) (μ ν : ProbMeasure n) :
    fourierDiv s μ ν = fourierDiv s ν μ := by
  rw [fourierDiv_def, fourierDiv_def, fourierDivEDist_comm]

private lemma isDivMetricOn_fourierDiv_of_ne_top {n : ℕ} (s : ℝ) (S : Set (ProbMeasure n))
    (hfin : ∀ μ ∈ S, ∀ ν ∈ S, fourierDivEDist s μ ν ≠ ⊤) :
    IsDivMetricOn (fourierDiv s) S where
  nonneg _ _ _ _ := fourierDiv_nonneg s _ _
  eq_zero_iff μ hμ ν hν := by
    rw [fourierDiv_def, ENNReal.toReal_eq_zero_iff, or_iff_left (hfin μ hμ ν hν)]
    exact fourierDivEDist_eq_zero_iff
  symm _ _ _ _ := fourierDiv_symm s _ _
  triangle μ hμ ν hν ζ hζ := by
    rw [fourierDiv_def, fourierDiv_def, fourierDiv_def,
      ← ENNReal.toReal_add (hfin μ hμ ζ hζ) (hfin ζ hζ ν hν)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin μ hμ ζ hζ, hfin ζ hζ ν hν⟩)
      (fourierDivEDist_triangle s μ ν ζ)

/-- `fourierDiv s` is a divergence metric on the finite-`ℱ_s` domain around `μ₀`. -/
theorem isDivMetricOn_fourierDiv {n : ℕ} (s : ℝ) (μ₀ : ProbMeasure n) :
    IsDivMetricOn (fourierDiv s) {μ : ProbMeasure n | fourierSqEDist s μ μ₀ < ⊤} :=
  isDivMetricOn_fourierDiv_of_ne_top s _ fun μ hμ ν hν ↦
    ((fourierDivEDist_triangle s μ ν μ₀).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.rpow_lt_top_of_nonneg (by norm_num) hμ.ne, by
        rw [fourierDivEDist_comm]; exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hν.ne⟩)).ne

/-- Scaling homogeneity of `fourierSqEDist s` for nonzero scalar dilations. -/
theorem fourierSqEDist_probScale_ne_zero {n : ℕ} (s : ℝ) {c : ℝ} (hc : c ≠ 0)
    (μ ν : ProbMeasure n) :
    fourierSqEDist s (probScale c μ) (probScale c ν) =
      ENNReal.ofReal (|c| ^ (s - n)) * fourierSqEDist s μ ν := by
  let g : EuclidVec n → ℝ≥0∞ := fun ξ ↦ ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-s)
  have hrew : (fun ξ : EuclidVec n ↦
      ‖charFunNeg (probScale c μ) ξ - charFunNeg (probScale c ν) ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-s)) =
      fun ξ ↦ ENNReal.ofReal (|c| ^ s) * g (c • ξ) := by
    ext ξ; have h1 := enorm_smul_rpow_ne_zero (inv_ne_zero hc) (-s) (c • ξ)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv, Real.inv_rpow (abs_nonneg c),
      ← Real.rpow_neg (abs_nonneg c), neg_neg] at h1
    simp only [g, charFunNeg_probScale, h1]; ring
  rw [fourierSqEDist_def, hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_smul (volume : Measure (EuclidVec n)) g hc,
    finrank_euclideanSpace_fin, ← mul_assoc, abs_inv, abs_pow, ← Real.rpow_natCast,
    ← Real.rpow_neg (abs_nonneg c), ← ENNReal.ofReal_mul (rpow_nonneg (abs_nonneg c) s),
    ← Real.rpow_add (abs_pos.mpr hc), ← fourierSqEDist_def]; ring_nf

/-- Scaling homogeneity of `fourierDivEDist s` for nonzero scalar dilations. -/
theorem fourierDivEDist_probScale_ne_zero {n : ℕ} (s : ℝ) {c : ℝ} (hc : c ≠ 0)
    (μ ν : ProbMeasure n) :
    fourierDivEDist s (probScale c μ) (probScale c ν) =
      ENNReal.ofReal (|c| ^ ((s - n) / 2)) * fourierDivEDist s μ ν := by
  rw [fourierDivEDist_def, fourierSqEDist_probScale_ne_zero s hc,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_pos (rpow_pos_of_pos (abs_pos.mpr hc) (s - n)),
    ← Real.rpow_mul (abs_nonneg c), ← fourierDivEDist_def]; ring_nf

/-- Scaling homogeneity of `fourierDiv s` for nonzero dilations at finite `ℱ_s`. -/
theorem fourierDiv_probScale_ne_zero {n : ℕ} (s : ℝ) {c : ℝ} (hc : c ≠ 0)
    (μ ν : ProbMeasure n) (hfin : fourierSqEDist s μ ν < ⊤) :
    fourierDiv s (probScale c μ) (probScale c ν) = |c| ^ ((s - n) / 2) * fourierDiv s μ ν := by
  have hdiv : fourierDivEDist s μ ν ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne).ne
  have hdiv_c : fourierDivEDist s (probScale c μ) (probScale c ν) ≠ ⊤ := by
    rw [fourierDivEDist_probScale_ne_zero s hc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiv
  rw [← ENNReal.ofReal_eq_ofReal_iff (fourierDiv_nonneg s _ _)
      (mul_nonneg (rpow_nonneg (abs_nonneg c) _) (fourierDiv_nonneg s μ ν)),
    fourierDiv_def, fourierDiv_def, ENNReal.ofReal_toReal hdiv_c,
    ENNReal.ofReal_mul (rpow_nonneg (abs_nonneg c) _), ENNReal.ofReal_toReal hdiv,
    fourierDivEDist_probScale_ne_zero s hc]

/-- `fourierDiv s` (`s > n`) is `(s - n) / 2`-scale sensitive on the `ℱ_s`-ball around `μ₀`. -/
theorem isScaleSensitiveOn_fourierDiv {n : ℕ} {s : ℝ} (hs : (n : ℝ) < s) (μ₀ : ProbMeasure n) :
    IsScaleSensitiveOn (fourierDiv s (n := n)) ((s - n) / 2)
      {μ : ProbMeasure n | fourierSqEDist s μ μ₀ < ⊤} := by
  intro c μ hμ ν hν
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Real.zero_rpow (div_pos (sub_pos.mpr hs) zero_lt_two).ne']
  have hdiv : fourierDivEDist s μ ν < ⊤ :=
    (fourierDivEDist_triangle s μ ν μ₀).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.rpow_lt_top_of_nonneg (by norm_num) hμ.ne, by
        rw [fourierDivEDist_comm]; exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hν.ne⟩)
  have hsq : fourierSqEDist s μ ν < ⊤ := by
    have hpow : (fourierDivEDist s μ ν) ^ (2 : ℝ) = fourierSqEDist s μ ν := by
      rw [fourierDivEDist_def, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
    rw [← hpow]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hdiv.ne
  exact fourierDiv_probScale_ne_zero s hc μ ν hsq

/-! #### Moment-Matching Finiteness Criterion for `ℱ_s` -/

private def cexpNegITaylorRem (k : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (-Complex.I * u) - ∑ m ∈ Finset.range k, (-Complex.I * u) ^ m / (m.factorial : ℂ)

private lemma hasDerivAt_cexpNegITaylorRem (k : ℕ) (u : ℝ) :
    HasDerivAt (cexpNegITaylorRem (k + 1)) (-Complex.I * cexpNegITaylorRem k u) u := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ -Complex.I * (t : ℂ)) (-Complex.I) u := by
    simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I))
  have hterm (m : ℕ) : HasDerivAt (fun t : ℝ ↦ (-Complex.I * (t : ℂ)) ^ m / (m.factorial : ℂ))
      (if m = 0 then 0 else
        (-Complex.I) * ((-Complex.I * (u : ℂ)) ^ (m - 1) / ((m - 1).factorial : ℂ))) u := by
    cases m with
    | zero => simp [hasDerivAt_const]
    | succ j =>
      convert (hd0.pow (j + 1)).div_const (((j + 1).factorial : ℕ) : ℂ) using 1
      have hfac : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have hj0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0), Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast; field_simp [hfac]
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ m ∈ Finset.range (k + 1),
        (-Complex.I * (t : ℂ)) ^ m / (m.factorial : ℂ))
      (-Complex.I * ∑ j ∈ Finset.range k, (-Complex.I * (u : ℂ)) ^ j / (j.factorial : ℂ)) u := by
    convert HasDerivAt.fun_sum fun m (_ : m ∈ Finset.range (k + 1)) ↦ hterm m using 1
    rw [Finset.sum_range_succ']; simp [Finset.mul_sum]
  exact ((hd0.cexp).sub hsum).congr_deriv (by simp only [cexpNegITaylorRem]; ring)

private lemma norm_cexpNegITaylorRem_le_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖cexpNegITaylorRem k t‖ ≤ t ^ k / (k.factorial : ℝ) := by
  induction k generalizing t with
  | zero =>
    simp only [cexpNegITaylorRem, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  | succ k ih =>
    have hint : IntervalIntegrable (fun u : ℝ ↦ -Complex.I * cexpNegITaylorRem k u) volume 0 t :=
      Continuous.intervalIntegrable (by dsimp only [cexpNegITaylorRem]; fun_prop) 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_cexpNegITaylorRem k u) hint
    rw [show cexpNegITaylorRem (k + 1) 0 = 0 by simp [cexpNegITaylorRem, Finset.sum_range_succ'],
      sub_zero] at hftc
    calc ‖cexpNegITaylorRem (k + 1) t‖
        ≤ ∫ u in (0 : ℝ)..t, ‖-Complex.I * cexpNegITaylorRem k u‖ :=
          hftc ▸ intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ u in (0 : ℝ)..t, u ^ k / (k.factorial : ℝ) := intervalIntegral.integral_mono_on ht
          hint.norm (((continuous_pow k).div_const _).intervalIntegrable 0 t) fun u hu ↦ by
          rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact ih hu.1
      _ = t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
            div_div, Nat.factorial_succ]; push_cast; ring

private lemma norm_cexpNegITaylorRem_le (k : ℕ) (t : ℝ) :
    ‖cexpNegITaylorRem k t‖ ≤ |t| ^ k / (k.factorial : ℝ) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact norm_cexpNegITaylorRem_le_nonneg k ht
  have hconj : cexpNegITaylorRem k t = conj (cexpNegITaylorRem k (-t)) := by
    simp only [cexpNegITaylorRem, map_sub, ← Complex.exp_conj, map_sum, map_div₀, map_mul,
      map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, map_pow, map_natCast,
      Complex.ofReal_neg]
    exact congrArg₂ (· - ·) (by congr 1; ring)
      (Finset.sum_congr rfl fun m _ ↦ by rw [show -Complex.I * (t : ℂ) = Complex.I * -t by ring])
  rw [hconj, Complex.norm_conj, abs_of_neg ht]
  exact norm_cexpNegITaylorRem_le_nonneg k (neg_pos.mpr ht).le

private lemma norm_cexp_neg_I_mul_sub_taylorSum_le {l : ℕ} {r : ℝ} (hlr : (l : ℝ) ≤ r)
    (hrl : r ≤ l + 1) (t : ℝ) :
    ‖Complex.exp (-Complex.I * t) -
        ∑ m ∈ Finset.range (l + 1), (-Complex.I * t) ^ m / (m.factorial : ℂ)‖ ≤
      2 * |t| ^ r := by
  change ‖cexpNegITaylorRem (l + 1) t‖ ≤ 2 * |t| ^ r
  rcases eq_or_ne t 0 with rfl | ht
  · simp [cexpNegITaylorRem, Finset.sum_range_succ', rpow_nonneg]
  have hpos := abs_pos.mpr ht
  rcases le_or_gt |t| 1 with hle | hgt
  · have hfac : (1 : ℝ) ≤ ((l + 1).factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    have h3 : |t| ^ (l + 1) ≤ |t| ^ r := by
      rw [← Real.rpow_natCast]; push_cast; exact Real.rpow_le_rpow_of_exponent_ge hpos hle hrl
    linarith [norm_cexpNegITaylorRem_le (l + 1) t,
      div_le_self (pow_nonneg (abs_nonneg t) (l + 1)) hfac, rpow_nonneg (abs_nonneg t) r]
  have hsplit : cexpNegITaylorRem (l + 1) t =
      cexpNegITaylorRem l t - (-Complex.I * (t : ℂ)) ^ l / (l.factorial : ℂ) := by
    simp only [cexpNegITaylorRem, Finset.sum_range_succ]; ring
  have hterm : ‖(-Complex.I * (t : ℂ)) ^ l / (l.factorial : ℂ)‖ = |t| ^ l / (l.factorial : ℝ) := by
    simp [Complex.norm_real]
  have hfac : (1 : ℝ) ≤ (l.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  have hpow : |t| ^ l ≤ |t| ^ r := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hgt.le hlr
  linarith [hsplit ▸ norm_sub_le (cexpNegITaylorRem l t)
      ((-Complex.I * (t : ℂ)) ^ l / (l.factorial : ℂ)),
    norm_cexpNegITaylorRem_le l t, hterm, div_le_self (pow_nonneg (abs_nonneg t) l) hfac]

private lemma integrable_inner_pow_of_hasRealMoment {n m : ℕ} {μ : ProbMeasure n}
    (hμ : HasRealMoment (m : ℝ) μ) (ξ : EuclidVec n) :
    Integrable (fun x : EuclidVec n ↦ ⟪x, ξ⟫ ^ m) (μ : Measure (EuclidVec n)) := by
  refine ((hasRealMoment_iff.mp hμ).const_mul (‖ξ‖ ^ m)).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, Real.rpow_natCast, ← mul_pow, mul_comm ‖ξ‖ ‖x‖]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) m

private lemma integral_taylorRem_norm_le {n l : ℕ} {r : ℝ} (hlr : (l : ℝ) ≤ r)
    (hrl : r ≤ l + 1) {μ : ProbMeasure n} (hμ : HasRealMoment r μ) (ξ : EuclidVec n) :
    ‖charFunNeg μ ξ - ∑ m ∈ Finset.range (l + 1), ((-Complex.I) ^ m / (m.factorial : ℂ)) *
        ((∫ x, ⟪x, ξ⟫ ^ m ∂(μ : Measure (EuclidVec n)) : ℝ) : ℂ)‖ ≤
      2 * (∫ x, ‖x‖ ^ r ∂(μ : Measure (EuclidVec n))) * ‖ξ‖ ^ r := by
  have hterm (m : ℕ) (x : EuclidVec n) : (-Complex.I * (⟪x, ξ⟫ : ℂ)) ^ m / (m.factorial : ℂ) =
      ((-Complex.I) ^ m / (m.factorial : ℂ)) * ((⟪x, ξ⟫ ^ m : ℝ) : ℂ) := by
    rw [mul_pow, mul_div_assoc]; push_cast; ring
  have hpow (m : ℕ) (hm : m ∈ Finset.range (l + 1)) := integrable_inner_pow_of_hasRealMoment
    (hμ.mono (Nat.cast_nonneg m) ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hm))).trans hlr)) ξ
  have hm_int (m : ℕ) (hm : m ∈ Finset.range (l + 1)) :=
    (((hpow m hm).ofReal (𝕜 := ℂ)).const_mul _).congr (.of_forall fun x ↦ (hterm m x).symm)
  have hexp_int : Integrable (fun x : EuclidVec n ↦ Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)))
      (μ : Measure (EuclidVec n)) := .of_bound (by fun_prop) 1 (.of_forall fun x ↦ by
    rw [show -((⟪x, ξ⟫ : ℂ) * Complex.I) = (-⟪x, ξ⟫ : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I])
  have hsum_eq : ∑ m ∈ Finset.range (l + 1), ((-Complex.I) ^ m / (m.factorial : ℂ)) *
        ((∫ x, ⟪x, ξ⟫ ^ m ∂(μ : Measure (EuclidVec n)) : ℝ) : ℂ) =
      ∫ x, ∑ m ∈ Finset.range (l + 1), (-Complex.I * (⟪x, ξ⟫ : ℂ)) ^ m / (m.factorial : ℂ)
        ∂(μ : Measure (EuclidVec n)) := by
    rw [integral_finsetSum _ hm_int]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp_rw [hterm m, integral_const_mul]
    congr 1; exact (Complex.ofRealCLM.integral_comp_comm (hpow m hm)).symm
  rw [charFunNeg_apply, hsum_eq, ← integral_sub hexp_int (integrable_finsetSum _ hm_int)]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hexp_int.sub (integrable_finsetSum _ hm_int)).norm
      ((hasRealMoment_iff.mp hμ).const_mul (2 * ‖ξ‖ ^ r)) fun x ↦ ?_).trans_eq
        (by rw [integral_const_mul]; ring))
  dsimp only [Pi.sub_apply]
  rw [show -((⟪x, ξ⟫ : ℂ) * Complex.I) = -Complex.I * (⟪x, ξ⟫ : ℂ) by ring]
  calc ‖Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) - ∑ m ∈ Finset.range (l + 1),
          (-Complex.I * (⟪x, ξ⟫ : ℂ)) ^ m / (m.factorial : ℂ)‖
      ≤ 2 * |⟪x, ξ⟫| ^ r := norm_cexp_neg_I_mul_sub_taylorSum_le hlr hrl ⟪x, ξ⟫
    _ ≤ 2 * (‖x‖ * ‖ξ‖) ^ r := mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _)
          (abs_real_inner_le_norm x ξ) ((Nat.cast_nonneg l).trans hlr)) zero_le_two
    _ = 2 * ‖ξ‖ ^ r * ‖x‖ ^ r := by rw [mul_rpow (norm_nonneg x) (norm_nonneg ξ)]; ring

/-- Taylor bound on `‖μ̂(ξ) - ν̂(ξ)‖` when `μ` and `ν` match moments up to order `l`. -/
theorem norm_charFunNeg_sub_le_of_equalMomentsUpTo {n l : ℕ} {r : ℝ} (hlr : (l : ℝ) ≤ r)
    (hrl : r ≤ l + 1) {μ ν : ProbMeasure n} (heq : EqualMomentsUpTo l μ ν)
    (hμ : HasRealMoment r μ) (hν : HasRealMoment r ν) (ξ : EuclidVec n) :
    ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ≤
      2 * ((∫ x, ‖x‖ ^ r ∂(μ : Measure (EuclidVec n))) +
        (∫ x, ‖x‖ ^ r ∂(ν : Measure (EuclidVec n)))) * ‖ξ‖ ^ r := by
  let S (ρ : ProbMeasure n) : ℂ := ∑ m ∈ Finset.range (l + 1),
    ((-Complex.I) ^ m / (m.factorial : ℂ)) *
      ((∫ x, ⟪x, ξ⟫ ^ m ∂(ρ : Measure (EuclidVec n)) : ℝ) : ℂ)
  have hS : S μ = S ν := Finset.sum_congr rfl fun m hm ↦ by
    have hpow : ∀ x : EuclidVec n, ⟪x, ξ⟫ ^ m = ∏ _ : Fin m, ⟪x, ξ⟫ := fun x ↦ by simp
    simp_rw [hpow, heq.2.2 m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) (fun _ ↦ ξ)]
  have htri : ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ≤
      ‖charFunNeg μ ξ - S μ‖ + ‖charFunNeg ν ξ - S ν‖ :=
    (show charFunNeg μ ξ - charFunNeg ν ξ = (charFunNeg μ ξ - S μ) - (charFunNeg ν ξ - S ν)
      by rw [hS]; ring) ▸ norm_sub_le _ _
  linarith [htri, integral_taylorRem_norm_le hlr hrl hμ ξ, integral_taylorRem_norm_le hlr hrl hν ξ]

private lemma setLIntegral_fourier_lt_top {n : ℕ} {s C e : ℝ} (hC : 0 ≤ C)
    {T : Set (EuclidVec n)} (hTm : MeasurableSet T) (μ ν : ProbMeasure n)
    (hint : IntegrableOn (fun ξ : EuclidVec n ↦ C * ‖ξ‖ ^ e) T volume)
    (hpt : ∀ᵐ ξ ∂volume, ξ ∈ T →
      0 < ‖ξ‖ ∧ ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2 * ‖ξ‖ ^ (-s) ≤ C * ‖ξ‖ ^ e) :
    ∫⁻ ξ in T, ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-s) < ⊤ := by
  have hlt := ((lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ mul_nonneg hC (rpow_nonneg (norm_nonneg _) e))).mpr hint).lt_top
  refine lt_of_le_of_lt (setLIntegral_mono_ae' hTm ?_) hlt
  filter_upwards [hpt] with ξ hξ hmem
  obtain ⟨hξpos, hle⟩ := hξ hmem
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_rpow_of_pos hξpos,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

/-- Finiteness of `fourierSqEDist s` under `l`-moment matching and `r`-th moment integrability. -/
theorem fourierSqEDist_lt_top_of_equalMomentsUpTo {n l : ℕ} [NeZero n] {s r : ℝ}
    (hs : (n : ℝ) < s) (hsr : s - n < 2 * r) (hlr : (l : ℝ) ≤ r) (hrl : r ≤ l + 1)
    {μ ν : ProbMeasure n} (heq : EqualMomentsUpTo l μ ν)
    (hμ : HasRealMoment r μ) (hν : HasRealMoment r ν) : fourierSqEDist s μ ν < ⊤ := by
  let C : ℝ := 2 * ((∫ x, ‖x‖ ^ r ∂(μ : Measure (EuclidVec n))) +
    (∫ x, ‖x‖ ^ r ∂(ν : Measure (EuclidVec n))))
  have hfin_ball : ∫⁻ ξ in Metric.closedBall (0 : EuclidVec n) 1,
      ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-s) < ⊤ := by
    rw [Measure.restrict_congr_set (Measure.addHaar_closedBall_ae_eq_ball volume 0 1)]
    refine setLIntegral_fourier_lt_top (sq_nonneg C) measurableSet_ball μ ν
      ((TauCeti.integrableOn_norm_rpow_ball (s := 2 * r - s)
        (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul (C ^ 2)) ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclidVec n))] with ξ hξ _
    have hξpos := norm_pos_iff.mpr hξ
    refine ⟨hξpos, ?_⟩
    calc ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2 * ‖ξ‖ ^ (-s)
        ≤ (C * ‖ξ‖ ^ r) ^ 2 * ‖ξ‖ ^ (-s) := by
          gcongr; exact norm_charFunNeg_sub_le_of_equalMomentsUpTo hlr hrl heq hμ hν ξ
      _ = C ^ 2 * ‖ξ‖ ^ (2 * r - s) := by
          rw [mul_pow, ← Real.rpow_natCast (‖ξ‖ ^ r), ← Real.rpow_mul (norm_nonneg ξ), mul_assoc,
            ← Real.rpow_add hξpos]; ring_nf
  have hfin_compl : ∫⁻ ξ in (Metric.closedBall (0 : EuclidVec n) 1)ᶜ,
      ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-s) < ⊤ := by
    refine setLIntegral_fourier_lt_top (by norm_num) Metric.isClosed_closedBall.measurableSet.compl
      μ ν (((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (s := -s) zero_lt_one).mpr
        (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul 4) (ae_of_all _ fun ξ hξ ↦ ?_)
    have hξpos : 0 < ‖ξ‖ :=
      zero_lt_one.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hξ)
    have hbd2 : ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [norm_charFunNeg_le_one μ ξ, norm_charFunNeg_le_one ν ξ])
    exact ⟨hξpos, mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) hbd2 2).trans_eq (by norm_num))
      (rpow_nonneg hξpos.le (-s))⟩
  rw [fourierSqEDist_def, ← setLIntegral_univ,
    ← Set.union_compl_self (Metric.closedBall (0 : EuclidVec n) 1)]
  exact (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hfin_ball, hfin_compl⟩)

/-- `fourierDiv s` (`n < s < n + 2(l + 1)`) is a divergence metric on `μ₀`'s moment fiber. -/
theorem isDivMetricOn_fourierDiv_momentFiber {n l : ℕ} [NeZero n] {s : ℝ}
    (hs : (n : ℝ) < s) (hsl : s - n < 2 * (l + 1 : ℝ)) (μ₀ : ProbMeasure n) :
    IsDivMetricOn (fourierDiv s)
      {μ : ProbMeasure n | HasRealMoment (l + 1 : ℝ) μ ∧ EqualMomentsUpTo l μ μ₀} :=
  isDivMetricOn_fourierDiv_of_ne_top s _ fun _ hμ _ hν ↦
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (fourierSqEDist_lt_top_of_equalMomentsUpTo hs hsl (by linarith) le_rfl
        (hμ.2.trans hν.2.symm) hμ.1 hν.1).ne).ne

/-- `fourierDiv s` (`n < s < n + 2(l + 1)`) is `(s - n)/2`-scale sensitive on moment fibers. -/
theorem isScaleSensitiveOn_fourierDiv_momentFiber {n l : ℕ} [NeZero n] {s : ℝ}
    (hs : (n : ℝ) < s) (hsl : s - n < 2 * (l + 1 : ℝ)) (μ₀ : ProbMeasure n) :
    IsScaleSensitiveOn (fourierDiv s (n := n)) ((s - n) / 2)
      {μ : ProbMeasure n | HasRealMoment (l + 1 : ℝ) μ ∧ EqualMomentsUpTo l μ μ₀} := by
  intro c μ hμ ν hν
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Real.zero_rpow (div_pos (sub_pos.mpr hs) zero_lt_two).ne']
  exact fourierDiv_probScale_ne_zero s hc μ ν
    (fourierSqEDist_lt_top_of_equalMomentsUpTo hs hsl (by linarith) le_rfl
      (hμ.2.trans hν.2.symm) hμ.1 hν.1)

/-- Equivalence between `s - n < 2(l + 1)` and `⌊(s - n) / 2⌋ ≤ l` for `n ≤ s`. -/
theorem nat_match_order_iff {n l : ℕ} {s : ℝ} (hs : (n : ℝ) ≤ s) :
    s - n < 2 * (l + 1 : ℝ) ↔ Nat.floor ((s - n) / 2) ≤ l := by
  have hlt : (s - n) / 2 < ((l + 1 : ℕ) : ℝ) ↔ Nat.floor ((s - n) / 2) < l + 1 :=
    (Nat.floor_lt (div_nonneg (sub_nonneg.mpr hs) (by norm_num))).symm
  push_cast at hlt; rw [Nat.lt_succ_iff] at hlt
  exact ⟨fun h ↦ hlt.mp (by linarith), fun h ↦ by linarith [hlt.mpr h]⟩

/-- Specialization of the moment-matching threshold when `(s - n) / 2 = m ∈ ℕ`. -/
theorem nat_match_order_of_eq_nat {n m l : ℕ} {s : ℝ} (hm : (s - n) / 2 = m) :
    s - n < 2 * (l + 1 : ℝ) ↔ m ≤ l := by
  rw [show s - n = 2 * (m : ℝ) by linarith]
  exact ⟨fun h ↦ Nat.lt_succ_iff.mp (by exact_mod_cast (show (m : ℝ) < l + 1 by linarith)),
    fun h ↦ by linarith [Nat.cast_le (α := ℝ).mpr h]⟩

end FourierMetrics

/-! ### Section 6.3: Energy Distances, 1D Cramér/Gini Bridges, and `E_{2k}` Degeneracy -/

section EnergyDistances

/-- Extended cross energy integral `∫⁻ |x - y|^α dμ(x) dν(y)`. -/
def energyCrossLIntegral {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) : ℝ≥0∞ :=
  ∫⁻ p : EuclidVec n × EuclidVec n, ‖p.1 - p.2‖ₑ ^ α
    ∂((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n)))
/-- Definitional equation for `energyCrossLIntegral`. -/
theorem energyCrossLIntegral_def {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) :
    energyCrossLIntegral α μ ν = ∫⁻ p : EuclidVec n × EuclidVec n, ‖p.1 - p.2‖ₑ ^ α
      ∂((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n))) := by rfl
/-- Real cross energy integral `∫ |x - y|^α dμ(x) dν(y)`. -/
def energyCrossIntegral {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) : ℝ :=
  ∫ p : EuclidVec n × EuclidVec n, ‖p.1 - p.2‖ ^ α
    ∂((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n)))
/-- Definitional equation for `energyCrossIntegral`. -/
theorem energyCrossIntegral_def {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) :
    energyCrossIntegral α μ ν = ∫ p : EuclidVec n × EuclidVec n, ‖p.1 - p.2‖ ^ α
      ∂((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n))) := by rfl
/-- Sign factor `(-1)^⌊α / 2⌋` for `α ≥ 0` and `-1` for `α < 0`. -/
def energySign (α : ℝ) : ℝ := if 0 ≤ α then (-1 : ℝ) ^ Int.floor (α / 2) else -1
/-- Definitional equation for `energySign`. -/
theorem energySign_def (α : ℝ) :
    energySign α = if 0 ≤ α then (-1 : ℝ) ^ Int.floor (α / 2) else -1 := by rfl
/-- Value of `energySign` at `α = 0`. -/
@[simp] theorem energySign_zero : energySign 0 = 1 := by simp [energySign_def]
/-- Value of `energySign` at `α = 1`. -/
@[simp] theorem energySign_one : energySign 1 = 1 := by
  rw [energySign_def, ite_eq_left_iff.mpr (by norm_num),
    show Int.floor ((1 : ℝ) / 2) = 0 from Int.floor_eq_iff.mpr (by norm_num), zpow_zero]
/-- Value of `energySign` at `α = 2`. -/
@[simp] theorem energySign_two : energySign 2 = -1 := by
  rw [energySign_def, ite_eq_left_iff.mpr (by norm_num),
    show Int.floor ((2 : ℝ) / 2) = 1 from Int.floor_eq_iff.mpr (by norm_num), zpow_one]
/-- Signed energy quadratic form
`energySign α * (2 ∫ |x-y|^α dμ dν - ∫ |x-y|^α dμ dμ - ∫ |x-y|^α dν dν)`. -/
def rawEnergyQuadForm {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) : ℝ :=
  energySign α *
    (2 * energyCrossIntegral α μ ν - energyCrossIntegral α μ μ - energyCrossIntegral α ν ν)
/-- Definitional equation for `rawEnergyQuadForm`. -/
theorem rawEnergyQuadForm_def {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) :
    rawEnergyQuadForm α μ ν = energySign α *
      (2 * energyCrossIntegral α μ ν - energyCrossIntegral α μ μ - energyCrossIntegral α ν ν) := by
  rfl
/-- Clamped squared energy divergence `max (rawEnergyQuadForm α μ ν) 0`. -/
def energySq {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) : ℝ := max (rawEnergyQuadForm α μ ν) 0
/-- Definitional equation for `energySq`. -/
theorem energySq_def {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) :
    energySq α μ ν = max (rawEnergyQuadForm α μ ν) 0 := by rfl
/-- Energy distance `ℰ_α(μ, ν) = √(max (rawEnergyQuadForm α μ ν) 0)`. -/
def energyDiv {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) : ℝ := √(energySq α μ ν)
/-- Definitional equation for `energyDiv`. -/
theorem energyDiv_def {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) :
    energyDiv α μ ν = √(energySq α μ ν) := by rfl

/-- Product integrability of `‖x - y‖^α` for laws with finite `α`-th moment (`α ≥ 0`). -/
theorem integrable_norm_sub_rpow_of_hasRealMoment {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {μ ν : ProbMeasure n} (hμ : HasRealMoment α μ) (hν : HasRealMoment α ν) :
    Integrable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ ^ α)
      ((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n))) := by
  refine (((hasRealMoment_iff.mp hμ).const_mul (2 ^ α)).comp_fst
      (ν := (ν : Measure (EuclidVec n))).add
    (((hasRealMoment_iff.mp hν).const_mul (2 ^ α)).comp_snd
      (μ := (μ : Measure (EuclidVec n))))).mono'
    ((continuous_norm.comp continuous_sub).aemeasurable.pow_const α).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) α)]
  have hmax : (max ‖p.1‖ ‖p.2‖) ^ α ≤ ‖p.1‖ ^ α + ‖p.2‖ ^ α := by
    rcases le_total ‖p.1‖ ‖p.2‖ with h | h <;>
      [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith [rpow_nonneg (norm_nonneg p.1) α,
        rpow_nonneg (norm_nonneg p.2) α]
  calc ‖p.1 - p.2‖ ^ α ≤ (2 * max ‖p.1‖ ‖p.2‖) ^ α := rpow_le_rpow (norm_nonneg _)
        (by linarith [norm_sub_le p.1 p.2, le_max_left ‖p.1‖ ‖p.2‖, le_max_right ‖p.1‖ ‖p.2‖]) hα
    _ = 2 ^ α * (max ‖p.1‖ ‖p.2‖) ^ α := mul_rpow (by positivity) (by positivity)
    _ ≤ 2 ^ α * ‖p.1‖ ^ α + 2 ^ α * ‖p.2‖ ^ α := by
        linarith [mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ 2 ^ α)]

/-- Symmetry of `energyCrossLIntegral`. -/
theorem energyCrossLIntegral_symm {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) :
    energyCrossLIntegral α μ ν = energyCrossLIntegral α ν μ := by
  rw [energyCrossLIntegral_def, energyCrossLIntegral_def, ← Measure.prod_swap,
    lintegral_map (by fun_prop) measurable_swap]
  exact lintegral_congr fun p ↦ by simp [eNorm_sub_rev]
/-- Symmetry of `energyCrossIntegral`. -/
theorem energyCrossIntegral_symm {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) :
    energyCrossIntegral α μ ν = energyCrossIntegral α ν μ := by
  rw [energyCrossIntegral_def, energyCrossIntegral_def, ← integral_prod_swap]
  exact integral_congr_ae (.of_forall fun p ↦ by simp [norm_sub_rev])
/-- Self-evaluation of `rawEnergyQuadForm` vanishes. -/
@[simp] theorem rawEnergyQuadForm_self {n : ℕ} (α : ℝ) (μ : ProbMeasure n) :
    rawEnergyQuadForm α μ μ = 0 := by rw [rawEnergyQuadForm_def]; ring
/-- Symmetry of `rawEnergyQuadForm`. -/
theorem rawEnergyQuadForm_symm {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) :
    rawEnergyQuadForm α μ ν = rawEnergyQuadForm α ν μ := by
  rw [rawEnergyQuadForm_def, rawEnergyQuadForm_def, energyCrossIntegral_symm α ν μ]; ring
/-- Clamped squared energy self-distance vanishes. -/
@[simp] theorem energySq_self {n : ℕ} (α : ℝ) (μ : ProbMeasure n) :
    energySq α μ μ = 0 := by simp [energySq_def]
/-- Symmetry of `energySq`. -/
theorem energySq_symm {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) :
    energySq α μ ν = energySq α ν μ := by rw [energySq_def, energySq_def, rawEnergyQuadForm_symm]
/-- Nonnegativity of `energySq`. -/
theorem energySq_nonneg {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) : 0 ≤ energySq α μ ν :=
  le_max_right _ _
/-- Energy self-distance vanishes. -/
@[simp] theorem energyDiv_self {n : ℕ} (α : ℝ) (μ : ProbMeasure n) :
    energyDiv α μ μ = 0 := by simp [energyDiv_def]
/-- Symmetry of `energyDiv`. -/
theorem energyDiv_symm {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) :
    energyDiv α μ ν = energyDiv α ν μ := by rw [energyDiv_def, energyDiv_def, energySq_symm]
/-- Nonnegativity of `energyDiv`. -/
theorem energyDiv_nonneg {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) : 0 ≤ energyDiv α μ ν :=
  Real.sqrt_nonneg _
/-- Squaring `energyDiv α μ ν` recovers `energySq α μ ν`. -/
theorem energyDiv_sq {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) :
    (energyDiv α μ ν) ^ 2 = energySq α μ ν := Real.sq_sqrt (energySq_nonneg α μ ν)

/-- Scaling homogeneity of `energyCrossIntegral α` (`α > 0`) for nonzero dilations. -/
theorem energyCrossIntegral_probScale_ne_zero {n : ℕ} {α : ℝ} (hα : 0 < α) {c : ℝ}
    (hc : c ≠ 0) {μ ν : ProbMeasure n} (hμ : HasRealMoment α μ) (hν : HasRealMoment α ν) :
    energyCrossIntegral α (probScale c μ) (probScale c ν) =
      |c| ^ α * energyCrossIntegral α μ ν := by
  have hint : Integrable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ ^ α)
      ((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n))) :=
    integrable_norm_sub_rpow_of_hasRealMoment hα.le hμ hν
  have hint_c : Integrable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ ^ α)
      ((probScale c μ : Measure (EuclidVec n)).prod (probScale c ν : Measure (EuclidVec n))) :=
    integrable_norm_sub_rpow_of_hasRealMoment hα.le (hμ.probScale hα.le c) (hν.probScale hα.le c)
  have hnn : ∀ p : EuclidVec n × EuclidVec n, 0 ≤ ‖p.1 - p.2‖ ^ α :=
    fun p ↦ rpow_nonneg (norm_nonneg _) α
  have hcross_nn (ρ η : ProbMeasure n) : 0 ≤ energyCrossIntegral α ρ η :=
    integral_nonneg fun p ↦ hnn p
  have hc_nn : 0 ≤ |c| ^ α := rpow_nonneg (abs_pos.mpr hc).le α
  have hm_ofReal : Measurable (fun p : EuclidVec n × EuclidVec n ↦
      ENNReal.ofReal (‖p.1 - p.2‖ ^ α)) :=
    (ENNReal.continuous_ofReal.comp
      ((continuous_norm.comp continuous_sub).rpow_const fun _ ↦ Or.inr hα.le)).measurable
  rw [← ENNReal.ofReal_eq_ofReal_iff (hcross_nn _ _) (mul_nonneg hc_nn (hcross_nn μ ν)),
    energyCrossIntegral_def, energyCrossIntegral_def,
    ofReal_integral_eq_lintegral_ofReal hint_c (.of_forall hnn),
    ENNReal.ofReal_mul hc_nn,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn),
    probScale_toMeasure, probScale_toMeasure,
    Measure.map_prod_map _ _ (continuous_const_smul c).measurable
      (continuous_const_smul c).measurable,
    lintegral_map hm_ofReal
      ((continuous_const_smul c).prodMap (continuous_const_smul c)).measurable,
    ← lintegral_const_mul' (ENNReal.ofReal (|c| ^ α)) _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p ↦ ?_
  simp only [Prod.map_fst, Prod.map_snd, ← smul_sub, norm_smul, Real.norm_eq_abs,
    mul_rpow (abs_pos.mpr hc).le (norm_nonneg _), ENNReal.ofReal_mul hc_nn]
/-- Scaling homogeneity of `rawEnergyQuadForm α` (`α > 0`) for nonzero dilations. -/
theorem rawEnergyQuadForm_probScale_ne_zero {n : ℕ} {α : ℝ} (hα : 0 < α) {c : ℝ}
    (hc : c ≠ 0) {μ ν : ProbMeasure n} (hμ : HasRealMoment α μ) (hν : HasRealMoment α ν) :
    rawEnergyQuadForm α (probScale c μ) (probScale c ν) =
      |c| ^ α * rawEnergyQuadForm α μ ν := by
  rw [rawEnergyQuadForm_def, rawEnergyQuadForm_def,
    energyCrossIntegral_probScale_ne_zero hα hc hμ hν,
    energyCrossIntegral_probScale_ne_zero hα hc hμ hμ,
    energyCrossIntegral_probScale_ne_zero hα hc hν hν]; ring
/-- Scaling homogeneity of `rawEnergyQuadForm α` (`α > 0`) for all real dilations. -/
theorem rawEnergyQuadForm_probScale {n : ℕ} {α : ℝ} (hα : 0 < α) (c : ℝ) {μ ν : ProbMeasure n}
    (hμ : HasRealMoment α μ) (hν : HasRealMoment α ν) :
    rawEnergyQuadForm α (probScale c μ) (probScale c ν) = |c| ^ α * rawEnergyQuadForm α μ ν := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Real.zero_rpow hα.ne']
  exact rawEnergyQuadForm_probScale_ne_zero hα hc hμ hν
/-- Scaling homogeneity of `energyDiv α` (`α > 0`) for nonzero scalar dilations. -/
theorem energyDiv_probScale_ne_zero {n : ℕ} {α : ℝ} (hα : 0 < α) {c : ℝ} (hc : c ≠ 0)
    {μ ν : ProbMeasure n} (hμ : HasRealMoment α μ) (hν : HasRealMoment α ν) :
    energyDiv α (probScale c μ) (probScale c ν) = |c| ^ (α / 2) * energyDiv α μ ν := by
  rw [energyDiv_def, energySq_def, rawEnergyQuadForm_probScale_ne_zero hα hc hμ hν,
    ← mul_zero (|c| ^ α), ← mul_max_of_nonneg _ _ (rpow_nonneg (abs_nonneg c) α),
    Real.sqrt_mul (rpow_nonneg (abs_nonneg c) α), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (abs_nonneg c), ← energySq_def, ← energyDiv_def]; ring_nf
/-- `energyDiv α` (`α > 0`) is `(α / 2)`-scale sensitive on finite-`α`-moment laws. -/
theorem isScaleSensitiveOn_energyDiv {n : ℕ} {α : ℝ} (hα : 0 < α) :
    IsScaleSensitiveOn (energyDiv α (n := n)) (α / 2)
      {μ : ProbMeasure n | HasRealMoment α μ} := fun c _ hμ _ hν ↦ by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Real.zero_rpow (half_pos hα).ne']
  exact energyDiv_probScale_ne_zero hα hc hμ hν

/-! #### 1D Cramér and Gini Bridges -/

/-- Underlying real probability measure obtained by reading the coordinate of `EuclidVec 1`. -/
def toRealProb (μ : ProbMeasure 1) : Measure ℝ := (μ : Measure (EuclidVec 1)).map (fun x ↦ x 0)
/-- Definitional equation for `toRealProb`. -/
theorem toRealProb_def (μ : ProbMeasure 1) :
    toRealProb μ = (μ : Measure (EuclidVec 1)).map (fun x ↦ x 0) := by rfl
private lemma isProbabilityMeasure_toRealProb (μ : ProbMeasure 1) :
    IsProbabilityMeasure (toRealProb μ) :=
  (Measure.isProbabilityMeasure_map_iff (Continuous.aemeasurable (by fun_prop))).mpr inferInstance
/-- Squared 1D Cramér distance `∫ (F_μ(t) - F_ν(t))² dt`. -/
def cramerSq (μ ν : ProbMeasure 1) : ℝ :=
  ∫ t : ℝ, (ProbabilityTheory.cdf (toRealProb μ) t - ProbabilityTheory.cdf (toRealProb ν) t) ^ 2
/-- Definitional equation for `cramerSq`. -/
theorem cramerSq_def (μ ν : ProbMeasure 1) : cramerSq μ ν =
    ∫ t : ℝ, (ProbabilityTheory.cdf (toRealProb μ) t -
      ProbabilityTheory.cdf (toRealProb ν) t) ^ 2 := by rfl
/-- 1D Cramér distance `Cr(μ, ν) = √(∫ (F_μ(t) - F_ν(t))² dt)`. -/
def cramerDiv (μ ν : ProbMeasure 1) : ℝ := √(cramerSq μ ν)
/-- Definitional equation for `cramerDiv`. -/
theorem cramerDiv_def (μ ν : ProbMeasure 1) : cramerDiv μ ν = √(cramerSq μ ν) := by rfl
/-- Nonnegativity of `cramerSq`. -/
theorem cramerSq_nonneg (μ ν : ProbMeasure 1) : 0 ≤ cramerSq μ ν :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma norm_euclidVec_one (x : EuclidVec 1) : ‖x‖ = |x 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0)), EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]
private lemma integrable_id_toRealProb {μ : ProbMeasure 1} (hμ : HasRealMoment 1 μ) :
    Integrable id (toRealProb μ) := by
  have : IsProbabilityMeasure (toRealProb μ) := isProbabilityMeasure_toRealProb μ
  rw [toRealProb_def, integrable_map_measure aestronglyMeasurable_id (by fun_prop)]
  exact (hasRealMoment_iff.mp hμ).mono' (by fun_prop)
    (.of_forall fun x ↦ by simp [Real.norm_eq_abs, norm_euclidVec_one])
private lemma energyCrossIntegral_one_eq_toRealProb (μ ν : ProbMeasure 1) :
    energyCrossIntegral 1 μ ν =
      ∫ z : ℝ × ℝ, |z.1 - z.2| ∂((toRealProb μ).prod (toRealProb ν)) := by
  rw [energyCrossIntegral_def, toRealProb_def, toRealProb_def,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  exact integral_congr_ae (.of_forall fun p ↦ by
    simpa [rpow_one] using norm_euclidVec_one (p.1 - p.2))
private lemma integrable_abs_sub_prod {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) (μ.prod ν) :=
  ((hμ.comp_fst ν).sub (hν.comp_snd μ)).norm

private lemma integrable_crps_toReal {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable (Statistics.crps μ) ν := by
  rw [show Statistics.crps μ = fun y ↦ (∫ t, |t - y| ∂μ) -
      (1 / 2 : ℝ) * ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(μ.prod μ) from
    funext fun y ↦ Statistics.crps_eq_integral_abs_sub_half_integral_prod hμ y]
  refine .sub (((integrable_const (∫ t, |t| ∂μ)).add hν.norm).mono'
    ((measurable_fst.sub measurable_snd).norm : Measurable (fun p : ℝ × ℝ ↦
      |p.1 - p.2|)).aestronglyMeasurable.prod_swap.integral_prod_right' (.of_forall fun y ↦ ?_))
    (integrable_const _)
  have hμabs : Integrable (fun t : ℝ ↦ |t|) μ := by simpa using hμ.norm
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  calc ∫ t, |t - y| ∂μ ≤ ∫ t, (|t| + |y|) ∂μ := integral_mono
        (hμ.sub (integrable_const y)).norm (hμabs.add (integrable_const _)) fun t ↦ abs_sub t y
    _ = (∫ t, |t| ∂μ) + |y| := by
        rw [integral_add hμabs (integrable_const _), integral_const, probReal_univ, one_smul]

/-- Relates `1`-energy form and 1D Cramér squared distance: `E_1^2 = 2 * Cr^2`. -/
theorem rawEnergyQuadForm_one_eq_two_mul_cramerSq {μ ν : ProbMeasure 1}
    (hμ : HasRealMoment 1 μ) (hν : HasRealMoment 1 ν) :
    rawEnergyQuadForm 1 μ ν = 2 * cramerSq μ ν := by
  have : IsProbabilityMeasure (toRealProb μ) := isProbabilityMeasure_toRealProb μ
  have : IsProbabilityMeasure (toRealProb ν) := isProbabilityMeasure_toRealProb ν
  have hμi := integrable_id_toRealProb hμ; have hνi := integrable_id_toRealProb hν
  rw [cramerSq_def, ← Statistics.integral_crps_sub_self_eq_integral_sq_cdf_sub hμi hνi,
    integral_sub (integrable_crps_toReal hμi hνi) (integrable_crps_toReal hνi hνi)]
  have hcrps (ρ η : ProbMeasure 1) (hρi : Integrable id (toRealProb ρ))
      (hηi : Integrable id (toRealProb η)) :
      ∫ y, Statistics.crps (toRealProb ρ) y ∂(toRealProb η) =
        (∫ z : ℝ × ℝ, |z.1 - z.2| ∂((toRealProb ρ).prod (toRealProb η))) -
          (1 / 2 : ℝ) * ∫ z : ℝ × ℝ, |z.1 - z.2| ∂((toRealProb ρ).prod (toRealProb ρ)) := by
    have : IsProbabilityMeasure (toRealProb ρ) := isProbabilityMeasure_toRealProb ρ
    have : IsProbabilityMeasure (toRealProb η) := isProbabilityMeasure_toRealProb η
    simp_rw [Statistics.crps_eq_integral_abs_sub_half_integral_prod hρi]
    rw [integral_sub (integrable_abs_sub_prod hρi hηi).integral_prod_right (integrable_const _),
      integral_const, probReal_univ, one_smul,
      ← integral_prod_symm _ (integrable_abs_sub_prod hρi hηi)]
  rw [hcrps μ ν hμi hνi, hcrps ν ν hνi hνi, rawEnergyQuadForm_def, energySign_one, one_mul,
    energyCrossIntegral_one_eq_toRealProb μ ν, energyCrossIntegral_one_eq_toRealProb μ μ,
    energyCrossIntegral_one_eq_toRealProb ν ν]; ring

/-- Relates `1`-energy distance and 1D Cramér distance: `ℰ_1 = √2 * Cr`. -/
theorem energyDiv_one_eq_sqrt_two_mul_cramerDiv {μ ν : ProbMeasure 1}
    (hμ : HasRealMoment 1 μ) (hν : HasRealMoment 1 ν) :
    energyDiv 1 μ ν = √2 * cramerDiv μ ν := by
  rw [energyDiv_def, energySq_def, rawEnergyQuadForm_one_eq_two_mul_cramerSq hμ hν,
    max_eq_left (mul_nonneg zero_le_two (cramerSq_nonneg μ ν)),
    Real.sqrt_mul zero_le_two, cramerDiv_def]

/-- Gini Mean Difference `GMD(μ, ν) = ∫ |x - y| dμ(x) dν(y)` on `𝒫(ℝ)`. -/
def giniMeanDiff1D (μ ν : ProbMeasure 1) : ℝ := energyCrossIntegral 1 μ ν
/-- Definitional equation for `giniMeanDiff1D`. -/
theorem giniMeanDiff1D_def (μ ν : ProbMeasure 1) :
    giniMeanDiff1D μ ν = energyCrossIntegral 1 μ ν := by rfl
/-- Mean `m_μ = ∫ x dμ(x)` on `𝒫(ℝ)`. -/
def mean1D (μ : ProbMeasure 1) : ℝ := ∫ x : EuclidVec 1, x 0 ∂(μ : Measure (EuclidVec 1))
/-- Definitional equation for `mean1D`. -/
theorem mean1D_def (μ : ProbMeasure 1) :
    mean1D μ = ∫ x : EuclidVec 1, x 0 ∂(μ : Measure (EuclidVec 1)) := by rfl
/-- Gini index `𝒢(μ) = GMD(μ, μ) / (2 m_μ)` on `𝒫(ℝ)`. -/
def giniIndex1D (μ : ProbMeasure 1) : ℝ := giniMeanDiff1D μ μ / (2 * mean1D μ)
/-- Definitional equation for `giniIndex1D`. -/
theorem giniIndex1D_def (μ : ProbMeasure 1) :
    giniIndex1D μ = giniMeanDiff1D μ μ / (2 * mean1D μ) := by rfl
/-- Expresses `rawEnergyQuadForm 1` on `𝒫(ℝ)` via Gini mean difference and Gini indices. -/
theorem rawEnergyQuadForm_one_eq_gini {μ ν : ProbMeasure 1}
    (hμ : mean1D μ ≠ 0) (hν : mean1D ν ≠ 0) :
    rawEnergyQuadForm 1 μ ν =
      2 * giniMeanDiff1D μ ν - 2 * mean1D μ * giniIndex1D μ - 2 * mean1D ν * giniIndex1D ν := by
  rw [rawEnergyQuadForm_def, energySign_one, one_mul, giniMeanDiff1D_def, giniIndex1D_def,
    giniIndex1D_def, giniMeanDiff1D_def, giniMeanDiff1D_def,
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hμ), mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hν)]

/-! #### `E_0 = 0`, `E_2`, and `E_{2k}` Degeneracy -/

/-- Vanishing of `rawEnergyQuadForm` at `α = 0`. -/
@[simp] theorem rawEnergyQuadForm_zero {n : ℕ} (μ ν : ProbMeasure n) :
    rawEnergyQuadForm 0 μ ν = 0 := by
  have h1 (ρ η : ProbMeasure n) : energyCrossIntegral 0 ρ η = 1 := by
    simp [energyCrossIntegral_def, probReal_univ]
  rw [rawEnergyQuadForm_def, h1 μ ν, h1 μ μ, h1 ν ν]; ring
/-- Vanishing of `energyDiv` at `α = 0`. -/
@[simp] theorem energyDiv_zero {n : ℕ} (μ ν : ProbMeasure n) : energyDiv 0 μ ν = 0 := by
  simp [energyDiv_def, energySq_def]

/-- Identity `2 E[|X - Y|^2] - E[|X - X'|^2] - E[|Y - Y'|^2] = 2 ‖E[X] - E[Y]‖^2`. -/
theorem energyCrossIntegral_two_sub_eq {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : HasRealMoment 2 μ) (hν : HasRealMoment 2 ν) :
    2 * energyCrossIntegral 2 μ ν - energyCrossIntegral 2 μ μ - energyCrossIntegral 2 ν ν =
      2 * ‖(∫ x, x ∂(μ : Measure (EuclidVec n))) -
        (∫ y, y ∂(ν : Measure (EuclidVec n)))‖ ^ 2 := by
  have hid (ρ : ProbMeasure n) (hρ : HasRealMoment 2 ρ) :
      Integrable (fun x : EuclidVec n ↦ x) (ρ : Measure (EuclidVec n)) :=
    (integrable_norm_iff aestronglyMeasurable_id).mp
      (by simpa using hasRealMoment_iff.mp (hρ.mono zero_le_one (by norm_num)))
  have hcross (ρ η : ProbMeasure n) (hρ : HasRealMoment 2 ρ) (hη : HasRealMoment 2 η) :
      energyCrossIntegral 2 ρ η = (∫ x, ‖x‖ ^ 2 ∂(ρ : Measure (EuclidVec n))) +
        (∫ y, ‖y‖ ^ 2 ∂(η : Measure (EuclidVec n))) -
        2 * ⟪∫ x, x ∂(ρ : Measure (EuclidVec n)), ∫ y, y ∂(η : Measure (EuclidVec n))⟫ := by
    let Pρ := (ρ : Measure (EuclidVec n)); let Pη := (η : Measure (EuclidVec n))
    have hf1 : Integrable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1‖ ^ 2) (Pρ.prod Pη) := by
      simpa using (hasRealMoment_iff.mp hρ).comp_fst (ν := Pη)
    have hf2 : Integrable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.2‖ ^ 2) (Pρ.prod Pη) := by
      simpa using (hasRealMoment_iff.mp hη).comp_snd (μ := Pρ)
    have hf12 : Integrable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
        (Pρ.prod Pη) := hf1.add hf2
    have hint : Integrable (fun p : EuclidVec n × EuclidVec n ↦ ⟪p.1, p.2⟫) (Pρ.prod Pη) :=
      ((hid ρ hρ).norm.mul_prod (hid η hη).norm).mono' (by fun_prop)
        (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm p.1 p.2)
    have hval : ∫ p : EuclidVec n × EuclidVec n, ⟪p.1, p.2⟫ ∂(Pρ.prod Pη) =
        ⟪∫ x, x ∂Pρ, ∫ y, y ∂Pη⟫ := by
      rw [integral_prod _ hint, show (fun x : EuclidVec n ↦ ∫ y, ⟪x, y⟫ ∂Pη) =
          fun x ↦ ⟪∫ y, y ∂Pη, x⟫ from funext fun x ↦ by
        simpa [real_inner_comm] using (innerSL ℝ x).integral_comp_comm (hid η hη)]
      simpa [real_inner_comm] using (innerSL ℝ (∫ y, y ∂Pη)).integral_comp_comm (hid ρ hρ)
    rw [energyCrossIntegral_def, show (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ ^ (2 : ℝ)) =
        fun p ↦ (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) - 2 * ⟪p.1, p.2⟫ from funext fun p ↦ by
      rw [Real.rpow_two, norm_sub_sq_real]; ring,
      integral_sub hf12 (hint.const_mul 2), integral_add hf1 hf2, integral_const_mul, hval,
      integral_fun_fst (fun x : EuclidVec n ↦ ‖x‖ ^ 2),
      integral_fun_snd (fun y : EuclidVec n ↦ ‖y‖ ^ 2),
      probReal_univ, probReal_univ, one_smul, one_smul]
  rw [hcross μ ν hμ hν, hcross μ μ hμ hμ, hcross ν ν hν hν,
    norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring

/-- Exact identity `rawEnergyQuadForm 2 μ ν = -2 ‖E[X] - E[Y]‖^2`. -/
theorem rawEnergyQuadForm_two_eq {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : HasRealMoment 2 μ) (hν : HasRealMoment 2 ν) :
    rawEnergyQuadForm 2 μ ν =
      -(2 * ‖(∫ x, x ∂(μ : Measure (EuclidVec n))) -
        (∫ y, y ∂(ν : Measure (EuclidVec n)))‖ ^ 2) := by
  rw [rawEnergyQuadForm_def, energySign_two, energyCrossIntegral_two_sub_eq hμ hν]; ring

private def polyFactorA {n : ℕ} : Fin n × Fin 3 → EuclidVec n → ℝ
  | (i, 0), x => x i ^ 2 | (i, 1), x => (-2) * x i | (_, 2), _ => 1
private def polyFactorB {n : ℕ} : Fin n × Fin 3 → EuclidVec n → ℝ
  | (_, 0), _ => 1 | (i, 1), y => y i | (i, 2), y => y i ^ 2
private abbrev IsMonom {n : ℕ} (k : ℕ) (f : EuclidVec n → ℝ) : Prop :=
  ∃ (d : ℕ) (_ : d ≤ k) (c : ℝ) (v : Fin d → EuclidVec n),
    ∀ x : EuclidVec n, f x = c * ∏ m : Fin d, ⟪x, v m⟫
private lemma isMonom_prod {n : ℕ} (F : Fin n × Fin 3 → EuclidVec n → ℝ)
    (hF : ∀ p, IsMonom 2 (F p)) (k : ℕ) (σ : Fin k → Fin n × Fin 3) :
    IsMonom (2 * k) (fun x ↦ ∏ j : Fin k, F (σ j) x) := by
  induction k with
  | zero => exact ⟨0, le_rfl, 1, Fin.elim0, fun _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨d, hd, c, v, hv⟩ := ih (fun j ↦ σ j.succ)
    obtain ⟨d₀, hd₀, c₀, v₀, hv₀⟩ := hF (σ 0)
    refine ⟨d₀ + d, by omega, c₀ * c, Fin.append v₀ v, fun x ↦ ?_⟩
    have hvx : (∏ i : Fin k, F (σ i.succ) x) = c * ∏ m, ⟪x, v m⟫ := hv x
    dsimp only; rw [Fin.prod_univ_succ, hv₀ x, hvx, Fin.prod_univ_add]
    simp_rw [Fin.append_left, Fin.append_right]; ring
private lemma polyFactorA_base {n : ℕ} (p : Fin n × Fin 3) : IsMonom 2 (polyFactorA p) := by
  rcases p with ⟨i, c3⟩; fin_cases c3 <;>
    [exact ⟨2, le_rfl, 1, fun _ ↦ EuclideanSpace.single i 1,
      fun x ↦ by simp [polyFactorA, EuclideanSpace.inner_single_right, sq]⟩;
     exact ⟨1, by omega, -2, fun _ ↦ EuclideanSpace.single i 1,
      fun x ↦ by simp [polyFactorA, EuclideanSpace.inner_single_right]⟩;
     exact ⟨0, by omega, 1, Fin.elim0, fun _ ↦ by simp [polyFactorA]⟩]
private lemma polyFactorB_base {n : ℕ} (p : Fin n × Fin 3) : IsMonom 2 (polyFactorB p) := by
  rcases p with ⟨i, c3⟩; fin_cases c3 <;>
    [exact ⟨0, by omega, 1, Fin.elim0, fun _ ↦ by simp [polyFactorB]⟩;
     exact ⟨1, by omega, 1, fun _ ↦ EuclideanSpace.single i 1,
      fun y ↦ by simp [polyFactorB, EuclideanSpace.inner_single_right]⟩;
     exact ⟨2, le_rfl, 1, fun _ ↦ EuclideanSpace.single i 1,
      fun y ↦ by simp [polyFactorB, EuclideanSpace.inner_single_right, sq]⟩]
private lemma integrable_of_isMonom {n k : ℕ} {f : EuclidVec n → ℝ} (hf : IsMonom (2 * k) f)
    {μ : ProbMeasure n} (hμ : HasRealMoment (2 * k : ℝ) μ) :
    Integrable f (μ : Measure (EuclidVec n)) := by
  obtain ⟨d, hd, c, v, hv⟩ := hf
  have hμd := hasRealMoment_iff.mp (hμ.mono (Nat.cast_nonneg d) (by exact_mod_cast hd))
  refine (((hμd.const_mul (∏ m : Fin d, ‖v m‖)).mono' (by fun_prop)
      (.of_forall fun x ↦ ?_)).const_mul c).congr (.of_forall fun x ↦ (hv x).symm)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc ∏ m : Fin d, |⟪x, v m⟫| ≤ ∏ m : Fin d, ‖x‖ * ‖v m‖ := Finset.prod_le_prod₀
        (fun _ _ ↦ abs_nonneg _) fun m _ ↦ abs_real_inner_le_norm x (v m)
    _ = (∏ m : Fin d, ‖v m‖) * ‖x‖ ^ (d : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_comm,
          Real.rpow_natCast]

/-- Even-order degeneracy: `rawEnergyQuadForm (2k)` vanishes when moments match up to `2k`. -/
theorem rawEnergyQuadForm_two_nat_eq_zero_of_equalMomentsUpTo {n : ℕ} (k : ℕ)
    {μ ν : ProbMeasure n} (heq : EqualMomentsUpTo (2 * k) μ ν)
    (hμ : HasRealMoment (2 * k : ℝ) μ) (hν : HasRealMoment (2 * k : ℝ) ν) :
    rawEnergyQuadForm (2 * k : ℝ) μ ν = 0 := by
  have hsq (x y : EuclidVec n) :
      ‖x - y‖ ^ 2 = ∑ p : Fin n × Fin 3, polyFactorA p x * polyFactorB p y := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_three]
    simp only [polyFactorA, polyFactorB, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
  have hcross (ρ η : ProbMeasure n) (hρ : HasRealMoment (2 * k : ℝ) ρ)
      (hη : HasRealMoment (2 * k : ℝ) η) : energyCrossIntegral (2 * k : ℝ) ρ η =
        ∑ σ : Fin k → Fin n × Fin 3,
          (∫ x, ∏ j : Fin k, polyFactorA (σ j) x ∂(ρ : Measure (EuclidVec n))) *
          (∫ y, ∏ j : Fin k, polyFactorB (σ j) y ∂(η : Measure (EuclidVec n))) := by
    rw [energyCrossIntegral_def, show (fun p : EuclidVec n × EuclidVec n ↦
          ‖p.1 - p.2‖ ^ (2 * (k : ℝ))) = fun p ↦ ∑ σ : Fin k → Fin n × Fin 3,
          (∏ j : Fin k, polyFactorA (σ j) p.1) * (∏ j : Fin k, polyFactorB (σ j) p.2) from
        funext fun p ↦ by
          rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
            pow_mul, hsq, Fintype.sum_pow]
          exact Finset.sum_congr rfl fun σ _ ↦ Finset.prod_mul_distrib,
      integral_finsetSum _ fun σ _ ↦
        (integrable_of_isMonom (isMonom_prod polyFactorA polyFactorA_base k σ) hρ).mul_prod
          (integrable_of_isMonom (isMonom_prod polyFactorB polyFactorB_base k σ) hη)]
    exact Finset.sum_congr rfl fun σ _ ↦ integral_prod_mul
      (f := fun x ↦ ∏ j : Fin k, polyFactorA (σ j) x)
      (g := fun y ↦ ∏ j : Fin k, polyFactorB (σ j) y)
  have h1 : energyCrossIntegral (2 * k : ℝ) μ ν = energyCrossIntegral (2 * k : ℝ) μ μ := by
    rw [hcross μ ν hμ hν, hcross μ μ hμ hμ]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    obtain ⟨d, hd, c, v, hB⟩ := isMonom_prod polyFactorB polyFactorB_base k σ
    simp_rw [hB, integral_const_mul, heq.2.2 d hd v]
  have h2 : energyCrossIntegral (2 * k : ℝ) μ ν = energyCrossIntegral (2 * k : ℝ) ν ν := by
    rw [hcross μ ν hμ hν, hcross ν ν hν hν]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    obtain ⟨d, hd, c, v, hA⟩ := isMonom_prod polyFactorA polyFactorA_base k σ
    simp_rw [hA, integral_const_mul, heq.2.2 d hd v]
  rw [rawEnergyQuadForm_def, ← h1, ← h2]; ring
/-- Even-order degeneracy: `energyDiv (2k)` vanishes when moments match up to `2k`. -/
theorem energyDiv_two_nat_eq_zero_of_equalMomentsUpTo {n : ℕ} (k : ℕ)
    {μ ν : ProbMeasure n} (heq : EqualMomentsUpTo (2 * k) μ ν)
    (hμ : HasRealMoment (2 * k : ℝ) μ) (hν : HasRealMoment (2 * k : ℝ) ν) :
    energyDiv (2 * k : ℝ) μ ν = 0 := by
  rw [energyDiv_def, energySq_def,
    rawEnergyQuadForm_two_nat_eq_zero_of_equalMomentsUpTo k heq hμ hν]; simp
/-- For `n ≥ 1`, `energyDiv 2` fails to be a divergence metric on `𝒫(ℝⁿ)`. -/
theorem not_isDivMetric_energyDiv_two {n : ℕ} [NeZero n] :
    ¬ IsDivMetric (energyDiv 2 (n := n)) := by
  intro hM; let μ := stdGaussianProb n; let ν := probScale 2 (stdGaussianProb n)
  have hne : μ ≠ ν := fun h ↦ probDiagScale_nontrivial (by rw [probDiagScale_const]; exact h.symm)
  have hraw : rawEnergyQuadForm 2 μ ν ≤ 0 := by
    rw [rawEnergyQuadForm_two_eq (stdGaussianProb_hasRealMoment n zero_lt_two)
      ((stdGaussianProb_hasRealMoment n zero_lt_two).probScale zero_le_two 2)]
    exact neg_nonpos.mpr (mul_nonneg zero_le_two (sq_nonneg _))
  exact hne ((hM.eq_zero_iff μ ν).mp (by
    rw [energyDiv_def, energySq_def, max_eq_right hraw, Real.sqrt_zero]))

end EnergyDistances

end Papers.arxiv_2507_11387
