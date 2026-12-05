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

public import Papers.arxiv_2507_11387.Desiderata
public import Papers.arxiv_2507_11387.Divergences

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2507_11387.EnergyFourier
import TauCeti.Analysis.Distribution.SchwartzSpace.WeightedPlancherel
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Wasserstein–Fourier and Wasserstein–Energy Equivalence

Formalization of Section 7.2 and Section 7.2.1 of Auricchio, Brigati, Giudici, and Toscani,
`"From Kinetic Theory to AI: a Rediscovery of High-Dimensional Divergences and Their Properties"`
(`arXiv:2507.11387v1`), under standard Lean axioms.

## Main declarations

- Lower bounds (Theorem L2332): `energySq_one_le_two_mul_wassersteinDiv`,
  `energyDiv_one_sq_le_two_mul_wassersteinDiv`, `energyDiv_one_le_sqrt_two_mul_wassersteinDiv`,
  `fourierDiv_sq_le_wassersteinDiv`, `mul_fourierDiv_le_sqrt_wassersteinDiv`.
- Second-moment ball & upper bound (Theorem L2396): `secondMomentBall`,
  `wassersteinDiv_one_le_of_mem_secondMomentBall`, `wassersteinDiv_one_le_of_secondMoment`,
  `not_wassersteinDiv_one_le_of_secondMoment_sub`.
- Local equivalence & comparison (Sec. 7.2 & 7.2.1): `fourierDiv_le_of_mem_secondMomentBall`,
  `isDivEquivOn_fourierDiv_wassersteinDiv_one`, `isDivEquivOn_wassersteinDiv_one_fourierDiv`,
  `wassersteinDiv_one_le_of_secondMoment_energyDiv`,
  `isDivEquivOn_energyDiv_one_wassersteinDiv_one`,
  `isDivEquivOn_wassersteinDiv_one_energyDiv_one`,
  `isDivMetricOn_wassersteinDiv_one_secondMomentBall`,
  `isDivMetricOn_energyDiv_one_secondMomentBall`,
  `isZolotarevIdealOn_wassersteinDiv_one_secondMomentBall`,
  `not_isScaleInvariantOn_wassersteinDiv_one_secondMomentBall`.
- Non-vacuity witnesses: `integral_norm_sq_stdGaussian`, `stdGaussianProb_mem_secondMomentBall`,
  `exists_distinct_mem_secondMomentBall`.

## Source correspondence

- Lower bound (`arXiv:2507.11387v1`, Section 7.2, first theorem): proved via Kantorovich
  duality (`abs_integral_sub_integral_le_wassersteinDiv_one`) for all `n : ℕ` and all
  `μ, ν` with `HasRealMoment 1`, generalizing the source's absolute continuity assumption.
- Upper bound (`arXiv:2507.11387v1`, Section 7.2, second theorem): proved under the repaired
  uniform second-moment bounds `∫ ‖x‖^2 dμ ≤ M` and `∫ ‖y‖^2 dν ≤ M` using smooth cutoff,
  mollification, Fourier inversion, and weighted Plancherel estimates (`SchwartzMap`).
  `not_wassersteinDiv_one_le_of_secondMoment_sub` shows that bounding only the signed difference
  `∫ ‖x‖^2 dμ - ∫ ‖y‖^2 dν < M` as written in the source display is insufficient.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators FourierTransform
open scoped SchwartzMap LineDeriv ContDiff Convolution

namespace Papers.arxiv_2507_11387

/-! ### Private Moment and Fourier Algebraic Helpers -/

section SharedHelpers

private lemma hasFiniteMoment_one_of_hasRealMoment {n : ℕ} {μ : ProbMeasure n}
    (hμ : HasRealMoment 1 μ) : HasFiniteMoment 1 μ := by
  simpa only [ENNReal.ofReal_one] using (hasRealMoment_iff_hasFiniteMoment zero_lt_one).mp hμ

private lemma fourierDiv_sq_eq_toReal {n : ℕ} (s : ℝ) (μ ν : ProbMeasure n) :
    (fourierDiv s μ ν) ^ 2 = (fourierSqEDist s μ ν).toReal := by
  rw [fourierDiv_def, fourierDivEDist_def, ← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num

private lemma integrable_of_lipschitzWith_one {n : ℕ} {ρ : ProbMeasure n}
    (hρ1 : HasRealMoment 1 ρ) {f : EuclidVec n → ℝ} (hf : LipschitzWith 1 f) (hf0 : f 0 = 0) :
    Integrable f (ρ : Measure (EuclidVec n)) :=
  ((hasRealMoment_iff.mp hρ1).congr (.of_forall fun x ↦ Real.rpow_one ‖x‖)).mono'
    hf.continuous.aestronglyMeasurable (.of_forall fun x ↦ by
      simpa [hf0, Real.dist_eq, dist_zero_right, Real.norm_eq_abs] using hf.dist_le_mul x 0)

private lemma integrable_sq_of_hasRealMoment_two {n : ℕ} {ρ : ProbMeasure n}
    (hρ2 : HasRealMoment 2 ρ) :
    Integrable (fun x : EuclidVec n ↦ ‖x‖ ^ 2) (ρ : Measure (EuclidVec n)) :=
  (hasRealMoment_iff.mp hρ2).congr (.of_forall fun x ↦ Real.rpow_two ‖x‖)

private lemma fourierDiv_eq_sqrt_energyFourierConst_mul_energyDiv {n : ℕ} {μ ν : ProbMeasure n}
    (hμ1 : HasRealMoment 1 μ) (hν1 : HasRealMoment 1 ν) :
    fourierDiv ((n : ℝ) + 1) μ ν = √(energyFourierConst n 1) * energyDiv 1 μ ν := by
  have hk_pos : 0 < √(energyFourierConst n 1) :=
    Real.sqrt_pos.mpr (energyFourierConst_pos (k := 0) (by norm_num) (by norm_num))
  have h := posEnergyFourier_eq zero_lt_one one_lt_two hμ1 hν1
  rw [Real.sqrt_inv] at h; rw [h, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]

end SharedHelpers

/-! ### Section 7.2: `W₁` Lower Bound (Generalized to `HasRealMoment 1`) -/

section LowerBound

private lemma lipschitzWith_norm_sub {n : ℕ} (y : EuclidVec n) :
    LipschitzWith 1 (fun x : EuclidVec n ↦ ‖x - y‖) :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x₁ - y) (x₂ - y)

private lemma energyCrossIntegral_one_le_self_add_wassersteinDiv {n : ℕ}
    {μ ν : ProbMeasure n} (hμ : HasRealMoment 1 μ) (hν : HasRealMoment 1 ν) :
    energyCrossIntegral 1 μ ν ≤ energyCrossIntegral 1 ν ν + wassersteinDiv 1 μ ν := by
  have hμF : HasFiniteMoment 1 μ := hasFiniteMoment_one_of_hasRealMoment hμ
  have hνF : HasFiniteMoment 1 ν := hasFiniteMoment_one_of_hasRealMoment hν
  have hint_μν : Integrable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖)
      ((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n))) := by
    simpa [rpow_one] using integrable_norm_sub_rpow_of_hasRealMoment zero_le_one hμ hν
  have hint_νν : Integrable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖)
      ((ν : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n))) := by
    simpa [rpow_one] using integrable_norm_sub_rpow_of_hasRealMoment zero_le_one hν hν
  have hpt : ∀ y : EuclidVec n,
      (∫ x, ‖x - y‖ ∂(μ : Measure (EuclidVec n))) ≤
        (∫ x, ‖x - y‖ ∂(ν : Measure (EuclidVec n))) + wassersteinDiv 1 μ ν := fun y ↦ by
    linarith [(abs_le.mp (abs_integral_sub_integral_le_wassersteinDiv_one
      hμF hνF (lipschitzWith_norm_sub y))).2]
  rw [energyCrossIntegral_def, energyCrossIntegral_def]; simp_rw [rpow_one]
  rw [integral_prod_symm _ hint_μν, integral_prod_symm _ hint_νν]
  have hint_add : Integrable (fun y : EuclidVec n ↦
      (∫ x, ‖(x, y).1 - (x, y).2‖ ∂(ν : Measure (EuclidVec n))) + wassersteinDiv 1 μ ν)
      (ν : Measure (EuclidVec n)) := hint_νν.integral_prod_right.add (integrable_const _)
  exact (integral_mono hint_μν.integral_prod_right hint_add hpt).trans_eq
    (by rw [integral_add hint_νν.integral_prod_right (integrable_const _),
      integral_const, probReal_univ, one_smul])

/-- Lower bound `(1 / 2) ℰ₁(μ, ν)² ≤ W₁(μ, ν)` for all probability measures with finite
first moment in arbitrary dimension `n : ℕ`. -/
theorem energySq_one_le_two_mul_wassersteinDiv {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : HasRealMoment 1 μ) (hν : HasRealMoment 1 ν) :
    energySq 1 μ ν ≤ 2 * wassersteinDiv 1 μ ν := by
  have h1 := energyCrossIntegral_one_le_self_add_wassersteinDiv hμ hν
  have h2 := energyCrossIntegral_one_le_self_add_wassersteinDiv hν hμ
  rw [energyCrossIntegral_symm 1 ν μ, wassersteinDiv_symm 1 ν μ] at h2
  rw [energySq_eq_rawEnergyQuadForm_pos zero_lt_one one_lt_two hμ hν,
    rawEnergyQuadForm_def, energySign_one, one_mul]; linarith

/-- Squared energy distance lower bound `ℰ₁(μ, ν)² ≤ 2 W₁(μ, ν)`. -/
theorem energyDiv_one_sq_le_two_mul_wassersteinDiv {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : HasRealMoment 1 μ) (hν : HasRealMoment 1 ν) :
    (energyDiv 1 μ ν) ^ 2 ≤ 2 * wassersteinDiv 1 μ ν := by
  rw [energyDiv_sq 1 μ ν]; exact energySq_one_le_two_mul_wassersteinDiv hμ hν

/-- Square-root energy distance lower bound `ℰ₁(μ, ν) ≤ √(2 W₁(μ, ν))`. -/
theorem energyDiv_one_le_sqrt_two_mul_wassersteinDiv {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : HasRealMoment 1 μ) (hν : HasRealMoment 1 ν) :
    energyDiv 1 μ ν ≤ √(2 * wassersteinDiv 1 μ ν) := by
  rw [energyDiv_def]; exact Real.sqrt_le_sqrt (energySq_one_le_two_mul_wassersteinDiv hμ hν)

/-- Lower bound `(Γ((n+1)/2) / (2 π^{(n+1)/2})) ℱ_{n+1}(μ, ν)² ≤ W₁(μ, ν)` for all
probability measures with finite first moment. -/
theorem fourierDiv_sq_le_wassersteinDiv {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : HasRealMoment 1 μ) (hν : HasRealMoment 1 ν) :
    (Real.Gamma (((n : ℝ) + 1) / 2) / (2 * Real.pi ^ (((n : ℝ) + 1) / 2))) *
        (fourierDiv ((n : ℝ) + 1) μ ν) ^ 2 ≤ wassersteinDiv 1 μ ν := by
  have hE := energySq_one_le_two_mul_wassersteinDiv hμ hν
  rw [energySq_one_eq_fourier hμ hν, ← fourierDiv_sq_eq_toReal, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)] at hE
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith

/-- Square-root Fourier lower bound `√(Γ((n+1)/2) / (2 π^{(n+1)/2})) ℱ_{n+1}(μ, ν) ≤ √W₁`. -/
theorem mul_fourierDiv_le_sqrt_wassersteinDiv {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : HasRealMoment 1 μ) (hν : HasRealMoment 1 ν) :
    √(Real.Gamma (((n : ℝ) + 1) / 2) / (2 * Real.pi ^ (((n : ℝ) + 1) / 2))) *
        fourierDiv ((n : ℝ) + 1) μ ν ≤ √(wassersteinDiv 1 μ ν) := by
  have hpos : 0 ≤ Real.Gamma (((n : ℝ) + 1) / 2) / (2 * Real.pi ^ (((n : ℝ) + 1) / 2)) :=
    div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
  rw [← Real.sqrt_sq (fourierDiv_nonneg _ _ _), ← Real.sqrt_mul hpos]
  exact Real.sqrt_le_sqrt (fourierDiv_sq_le_wassersteinDiv hμ hν)

end LowerBound

/-! ### Second-Moment Ball and Uniform `W₁` / `ℱ_{n+1}` A Priori Bounds -/

section SecondMomentBall

/-- Ball `𝒫₂,M(ℝⁿ) = {μ ∈ 𝒫₂(ℝⁿ) | ∫ ‖x‖^2 dμ ≤ M}` of probability measures with uniformly
bounded second moment. -/
@[expose] def secondMomentBall (n : ℕ) (M : ℝ) : Set (ProbMeasure n) :=
  {μ | HasRealMoment 2 μ ∧ ∫ x, ‖x‖ ^ 2 ∂(μ : Measure (EuclidVec n)) ≤ M}

/-- Definitional characterization of `secondMomentBall`. -/
theorem secondMomentBall_def (n : ℕ) (M : ℝ) :
    secondMomentBall n M =
      {μ | HasRealMoment 2 μ ∧ ∫ x, ‖x‖ ^ 2 ∂(μ : Measure (EuclidVec n)) ≤ M} := rfl

/-- Membership characterization for `secondMomentBall`. -/
@[grind =]
theorem mem_secondMomentBall_iff {n : ℕ} {M : ℝ} {μ : ProbMeasure n} :
    μ ∈ secondMomentBall n M ↔
      HasRealMoment 2 μ ∧ ∫ x, ‖x‖ ^ 2 ∂(μ : Measure (EuclidVec n)) ≤ M := Iff.rfl

private lemma wassersteinDiv_one_le_of_secondMoment_bound {n : ℕ} {M : ℝ}
    {μ ν : ProbMeasure n} (hμ2 : HasRealMoment 2 μ) (hν2 : HasRealMoment 2 ν)
    (hμM : ∫ x, ‖x‖ ^ 2 ∂(μ : Measure (EuclidVec n)) ≤ M)
    (hνM : ∫ y, ‖y‖ ^ 2 ∂(ν : Measure (EuclidVec n)) ≤ M) :
    wassersteinDiv 1 μ ν ≤ 2 * (1 + max M 0) := by
  have hμ1 : HasRealMoment 1 μ := hμ2.mono zero_le_one one_le_two
  have hν1 : HasRealMoment 1 ν := hν2.mono zero_le_one one_le_two
  have hle : wassersteinEDistProb 1 μ ν ≤ ENNReal.ofReal (2 * (1 + max M 0)) := by
    rw [wassersteinEDistProb_one_eq_iSup_apply_eq_zero
      (hasFiniteMoment_one_of_hasRealMoment hμ1) (hasFiniteMoment_one_of_hasRealMoment hν1) 0]
    refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
    have hbd (ρ : ProbMeasure n) (hρ1 : HasRealMoment 1 ρ) (hρ2 : HasRealMoment 2 ρ)
        (hρM : ∫ x, ‖x‖ ^ 2 ∂(ρ : Measure (EuclidVec n)) ≤ M) :
        |∫ x, f x ∂(ρ : Measure (EuclidVec n))| ≤ 1 + max M 0 := by
      have h2int : Integrable (fun x : EuclidVec n ↦ 1 + ‖x‖ ^ 2)
          (ρ : Measure (EuclidVec n)) :=
        (integrable_const (1 : ℝ)).add (integrable_sq_of_hasRealMoment_two hρ2)
      calc |∫ x, f x ∂(ρ : Measure (EuclidVec n))|
          ≤ ∫ x, |f x| ∂(ρ : Measure (EuclidVec n)) :=
            (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ x, (1 + ‖x‖ ^ 2) ∂(ρ : Measure (EuclidVec n)) :=
            integral_mono (integrable_of_lipschitzWith_one hρ1 hf hf0).norm h2int fun x ↦ by
              nlinarith [sq_nonneg (‖x‖ - 1), show |f x| ≤ ‖x‖ by
                simpa [hf0, Real.dist_eq, dist_zero_right] using hf.dist_le_mul x 0]
        _ ≤ 1 + max M 0 := by
            rw [integral_add (integrable_const _) (integrable_sq_of_hasRealMoment_two hρ2),
              integral_const, probReal_univ, one_smul]; linarith [le_max_left M 0]
    have hdiff := (le_abs_self _).trans (abs_sub
      (∫ x, f x ∂(μ : Measure (EuclidVec n))) (∫ y, f y ∂(ν : Measure (EuclidVec n))))
    linarith [hbd μ hμ1 hμ2 hμM, hbd ν hν1 hν2 hνM]
  rw [wassersteinDiv_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

/-- Uniform upper bound `W₁(μ, ν) ≤ 2 (1 + max M 0)` on `secondMomentBall n M`. -/
theorem wassersteinDiv_one_le_of_mem_secondMomentBall {n : ℕ} {M : ℝ} {μ ν : ProbMeasure n}
    (hμ : μ ∈ secondMomentBall n M) (hν : ν ∈ secondMomentBall n M) :
    wassersteinDiv 1 μ ν ≤ 2 * (1 + max M 0) :=
  wassersteinDiv_one_le_of_secondMoment_bound hμ.1 hν.1 hμ.2 hν.2

/-- Uniform upper bound on `ℱ_{n+1}(μ, ν)` for `μ, ν ∈ secondMomentBall n M`. -/
theorem fourierDiv_le_of_mem_secondMomentBall {n : ℕ} {M : ℝ} {μ ν : ProbMeasure n}
    (hμ : μ ∈ secondMomentBall n M) (hν : ν ∈ secondMomentBall n M) :
    fourierDiv ((n : ℝ) + 1) μ ν ≤
      √(2 * (1 + max M 0) /
        (Real.Gamma (((n : ℝ) + 1) / 2) / (2 * Real.pi ^ (((n : ℝ) + 1) / 2)))) := by
  let c_l : ℝ := Real.Gamma (((n : ℝ) + 1) / 2) / (2 * Real.pi ^ (((n : ℝ) + 1) / 2))
  have hc_pos : 0 < c_l := div_pos (Real.Gamma_pos_of_pos (by positivity)) (by positivity)
  rw [← Real.sqrt_sq (fourierDiv_nonneg ((n : ℝ) + 1) μ ν)]
  exact Real.sqrt_le_sqrt ((le_div_iff₀' hc_pos).mpr ((fourierDiv_sq_le_wassersteinDiv
    (hμ.1.mono zero_le_one one_le_two) (hν.1.mono zero_le_one one_le_two)).trans
      (wassersteinDiv_one_le_of_mem_secondMomentBall hμ hν)))

end SecondMomentBall

/-! ### Section 7.2: `W₁` Upper Bound via Smooth Cutoff, Mollification, and Weighted Plancherel -/

section UpperBoundHelpers

private def stdCutoffBump (n : ℕ) : ContDiffBump (0 : EuclidVec n) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private def stdMollifierBump (n : ℕ) : ContDiffBump (0 : EuclidVec n) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def stdMollifier (n : ℕ) : EuclidVec n → ℝ := (stdMollifierBump n).normed volume

private def scaledMollifier {n : ℕ} (ε : ℝ) (z : EuclidVec n) : ℝ :=
  (ε ^ n)⁻¹ * stdMollifier n (ε⁻¹ • z)

private def dirDerivOp {n : ℕ} (w : EuclidVec n) (g : EuclidVec n → ℝ) : EuclidVec n → ℝ :=
  fun z ↦ fderiv ℝ g z w

private lemma exists_lipschitz_stdCutoffBump (n : ℕ) :
    ∃ L : ℝ≥0, LipschitzWith L (stdCutoffBump n : EuclidVec n → ℝ) := by
  let χ : EuclidVec n → ℝ := (stdCutoffBump n : EuclidVec n → ℝ)
  have hcd : ContDiff ℝ (1 : ℕ∞) χ := (stdCutoffBump n).contDiff
  have hcont : Continuous (fun x : EuclidVec n ↦ ‖fderiv ℝ χ x‖) :=
    (hcd.continuous_fderiv one_ne_zero).norm
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : EuclidVec n) 2).exists_isMaxOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ hcont.continuousOn
  let L : ℝ≥0 := ⟨‖fderiv ℝ χ x₀‖, norm_nonneg _⟩
  refine ⟨L, lipschitzWith_of_nnNorm_fderiv_le (hcd.differentiable one_ne_zero) fun x ↦ ?_⟩
  change ‖fderiv ℝ χ x‖ ≤ (L : ℝ)
  by_cases hx : x ∈ closedBall (0 : EuclidVec n) 2
  · exact hx₀ hx
  · have hzero : χ =ᶠ[𝓝 x] 0 := by
      filter_upwards
        [((isClosed_closedBall (x := (0 : EuclidVec n)) (ε := 2)).isOpen_compl).mem_nhds hx]
        with y hy
      refine (stdCutoffBump n).zero_of_le_dist ?_
      rw [dist_zero_right]
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
      exact hy.le
    rw [hzero.fderiv_eq]; simp

private lemma cutoff_tail_bound {n : ℕ} {R : ℝ} (hR : 1 ≤ R) {f : EuclidVec n → ℝ}
    (hf : LipschitzWith 1 f) (hf0 : f 0 = 0) (x : EuclidVec n) :
    |(1 - stdCutoffBump n (R⁻¹ • x)) * f x| ≤ R⁻¹ * ‖x‖ ^ 2 := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hfx : |f x| ≤ ‖x‖ := by
    simpa [hf0, Real.dist_eq, dist_zero_right] using hf.dist_le_mul x 0
  by_cases hx : ‖x‖ ≤ R
  · have hmem : R⁻¹ • x ∈ closedBall (0 : EuclidVec n) (stdCutoffBump n).rIn := by
      rw [mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
      change R⁻¹ * ‖x‖ ≤ 1
      exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hRpos.le)).trans_eq
        (inv_mul_cancel₀ hRpos.ne')
    rw [(stdCutoffBump n).one_of_mem_closedBall hmem, sub_self, zero_mul, abs_zero]; positivity
  · push Not at hx
    calc |(1 - stdCutoffBump n (R⁻¹ • x)) * f x|
        = |1 - stdCutoffBump n (R⁻¹ • x)| * |f x| := abs_mul _ _
      _ ≤ (R⁻¹ * ‖x‖) * ‖x‖ := mul_le_mul ((abs_le.mpr
          ⟨by linarith [(stdCutoffBump n).le_one (x := R⁻¹ • x)],
            by linarith [(stdCutoffBump n).nonneg (x := R⁻¹ • x)]⟩ :
          |1 - stdCutoffBump n (R⁻¹ • x)| ≤ 1).trans
          (by rw [inv_mul_eq_div, one_le_div hRpos]; exact hx.le)) hfx (abs_nonneg _)
          (by positivity)
      _ = R⁻¹ * ‖x‖ ^ 2 := by ring

private lemma cutoff_prod_support_subset {n : ℕ} {R : ℝ} (hR : 0 < R) (f : EuclidVec n → ℝ) :
    Function.support (fun x ↦ f x * stdCutoffBump n (R⁻¹ • x)) ⊆ closedBall 0 (2 * R) := by
  intro x hx; rw [mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
  have hzero : stdCutoffBump n (R⁻¹ • x) = 0 := by
    refine (stdCutoffBump n).zero_of_le_dist ?_
    change (2 : ℝ) ≤ dist (R⁻¹ • x) 0
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact (le_inv_mul_iff₀ hR).mpr (by linarith)
  exact hx (by simp [hzero])

private lemma cutoff_prod_lipschitz {n : ℕ} {Lχ : ℝ≥0}
    (hLχ : LipschitzWith Lχ (stdCutoffBump n : EuclidVec n → ℝ))
    {R : ℝ} (hR : 0 < R) {f : EuclidVec n → ℝ} (hf : LipschitzWith 1 f) (hf0 : f 0 = 0) :
    LipschitzWith (1 + 2 * Lχ) (fun x ↦ f x * stdCutoffBump n (R⁻¹ • x)) := by
  let u : EuclidVec n → ℝ := fun x ↦ f x * stdCutoffBump n (R⁻¹ • x)
  have hfx (z : EuclidVec n) : |f z| ≤ ‖z‖ := by
    simpa [hf0, Real.dist_eq, dist_zero_right] using hf.dist_le_mul z 0
  have hstep (x y : EuclidVec n) (hy : ‖y‖ ≤ 2 * R) :
      |u x - u y| ≤ (1 + 2 * (Lχ : ℝ)) * dist x y := by
    have hχbd : |stdCutoffBump n (R⁻¹ • x)| ≤ 1 := abs_le.mpr
      ⟨by linarith [(stdCutoffBump n).nonneg (x := R⁻¹ • x)],
        (stdCutoffBump n).le_one (x := R⁻¹ • x)⟩
    have hχlip : |stdCutoffBump n (R⁻¹ • x) - stdCutoffBump n (R⁻¹ • y)| ≤
        (Lχ : ℝ) * R⁻¹ * dist x y := by
      have h := hLχ.dist_le_mul (R⁻¹ • x) (R⁻¹ • y)
      rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← dist_eq_norm] at h; linarith
    have hterm1 : |(f x - f y) * stdCutoffBump n (R⁻¹ • x)| ≤ dist x y := by
      rw [abs_mul]; exact (mul_le_mul (by simpa [Real.dist_eq] using hf.dist_le_mul x y)
        hχbd (abs_nonneg _) dist_nonneg).trans_eq (mul_one _)
    have hterm2 : |f y * (stdCutoffBump n (R⁻¹ • x) - stdCutoffBump n (R⁻¹ • y))| ≤
        2 * (Lχ : ℝ) * dist x y := by
      rw [abs_mul]
      exact (mul_le_mul ((hfx y).trans hy) hχlip (abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [hR.ne'])
    calc |u x - u y| = |(f x - f y) * stdCutoffBump n (R⁻¹ • x) +
          f y * (stdCutoffBump n (R⁻¹ • x) - stdCutoffBump n (R⁻¹ • y))| := by dsimp [u]; ring_nf
      _ ≤ |(f x - f y) * stdCutoffBump n (R⁻¹ • x)| +
            |f y * (stdCutoffBump n (R⁻¹ • x) - stdCutoffBump n (R⁻¹ • y))| := abs_add_le _ _
      _ ≤ (1 + 2 * (Lχ : ℝ)) * dist x y := by linarith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; rw [Real.dist_eq]; push_cast
  rcases le_or_gt ‖y‖ (2 * R) with hy | hy
  · exact hstep x y hy
  · rcases le_or_gt ‖x‖ (2 * R) with hx | hx
    · rw [abs_sub_comm, dist_comm]; exact hstep y x hx
    · have hzero (z : EuclidVec n) (hz : 2 * R < ‖z‖) : u z = 0 :=
        Function.notMem_support.mp fun h ↦ by
          have := cutoff_prod_support_subset hR f h
          rw [mem_closedBall, dist_zero_right] at this; linarith
      change |u x - u y| ≤ (1 + 2 * (Lχ : ℝ)) * dist x y
      rw [hzero x hx, hzero y hy, sub_self, abs_zero]; positivity

private lemma contDiff_dirDerivOp {n : ℕ} (w : EuclidVec n) {g : EuclidVec n → ℝ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (dirDerivOp w g) :=
  ((contDiff_succ_iff_fderiv_apply (n := (∞ : ℕ∞ω))).mp (by simpa using hg)).2.2 w

private lemma tsupport_dirDerivOp_subset {n : ℕ} (w : EuclidVec n) (g : EuclidVec n → ℝ) :
    tsupport (dirDerivOp w g) ⊆ tsupport g := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_closure; by_contra hz_not
  have hzero : g =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isClosed_closure.isOpen_compl).mem_nhds hz_not] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hz (by simp [dirDerivOp, hzero.fderiv_eq])

private lemma hasCompactSupport_dirDerivOp {n : ℕ} (w : EuclidVec n) {g : EuclidVec n → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (dirDerivOp w g) :=
  IsCompact.of_isClosed_subset hg.isCompact isClosed_closure (tsupport_dirDerivOp_subset w g)

private lemma contDiff_iterate_dirDerivOp {n : ℕ} (w : EuclidVec n) :
    ∀ (N : ℕ) {g : EuclidVec n → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ ((dirDerivOp w)^[N] g)
  | 0, _, hg => hg
  | N + 1, _, hg => by
    rw [Function.iterate_succ_apply]
    exact contDiff_iterate_dirDerivOp w N (contDiff_dirDerivOp w hg)

private lemma tsupport_iterate_dirDerivOp_subset {n : ℕ} (w : EuclidVec n) :
    ∀ (N : ℕ) (g : EuclidVec n → ℝ), tsupport ((dirDerivOp w)^[N] g) ⊆ tsupport g
  | 0, _ => Subset.rfl
  | N + 1, g => by
    rw [Function.iterate_succ_apply]
    exact (tsupport_iterate_dirDerivOp_subset w N (dirDerivOp w g)).trans
      (tsupport_dirDerivOp_subset w g)

private lemma hasCompactSupport_iterate_dirDerivOp {n : ℕ} (w : EuclidVec n) (N : ℕ)
    {g : EuclidVec n → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport ((dirDerivOp w)^[N] g) :=
  IsCompact.of_isClosed_subset hg.isCompact isClosed_closure
    (tsupport_iterate_dirDerivOp_subset w N g)

private lemma integral_dirDerivOp_eq_zero {n : ℕ} (w : EuclidVec n) {ψ : EuclidVec n → ℝ}
    (hψ_cs : HasCompactSupport ψ) (hψ_cd : ContDiff ℝ ∞ ψ) :
    ∫ z, dirDerivOp w ψ z = 0 := by
  have hdψ : Differentiable ℝ ψ := hψ_cd.differentiable (by simp)
  have hd_int : Integrable (dirDerivOp w ψ) volume :=
    (contDiff_dirDerivOp w hψ_cd).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_dirDerivOp w hψ_cs)
  have hψ_int : Integrable ψ volume := hψ_cd.continuous.integrable_of_hasCompactSupport hψ_cs
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f := fun _ : EuclidVec n ↦ (1 : ℝ)) (g := ψ) (v := w) (μ := volume)
    (by simp) (hd_int.congr (.of_forall fun x ↦ (one_smul ℝ _).symm))
    (hψ_int.congr (.of_forall fun x ↦ (one_smul ℝ _).symm))
    (fun _ _ ↦ differentiableAt_const 1) (fun x _ ↦ hdψ x)
  simp only [one_smul] at hibp
  rw [show ∫ x : EuclidVec n, fderiv ℝ (fun _ : EuclidVec n ↦ (1 : ℝ)) x w • ψ x = 0 by simp,
    neg_zero] at hibp; exact hibp

private lemma dirDerivOp_comp_smul {n : ℕ} (w : EuclidVec n) (a c : ℝ)
    {g : EuclidVec n → ℝ} (hg : ContDiff ℝ ∞ g) :
    dirDerivOp w (fun z ↦ a * g (c • z)) = fun x ↦ (a * c) * dirDerivOp w g (c • x) := by
  ext x
  have hcomp : HasFDerivAt (fun z ↦ a * g (c • z))
      (a • ((fderiv ℝ g (c • x)).comp (c • ContinuousLinearMap.id ℝ (EuclidVec n)))) x :=
    (((hg.differentiable (by simp) (c • x)).hasFDerivAt).comp x
      ((hasFDerivAt_id x).const_smul c)).const_smul a
  rw [dirDerivOp, hcomp.fderiv]; simp [dirDerivOp, smul_eq_mul]; ring

private lemma iterate_dirDerivOp_comp_smul {n : ℕ} (w : EuclidVec n) (c : ℝ) :
    ∀ (N : ℕ) {g : EuclidVec n → ℝ}, ContDiff ℝ ∞ g → ∀ a x,
      ((dirDerivOp w)^[N] (fun z ↦ a * g (c • z))) x =
        a * c ^ N * ((dirDerivOp w)^[N] g) (c • x)
  | 0, _, _, a, x => by simp
  | N + 1, g, hg, a, x => by
    rw [Function.iterate_succ_apply, dirDerivOp_comp_smul w a c hg,
      iterate_dirDerivOp_comp_smul w c N (contDiff_dirDerivOp w hg) (a * c) x,
      Function.iterate_succ_apply]; ring

private lemma scaledMollifier_nonneg {n : ℕ} {ε : ℝ} (hε : 0 < ε) (z : EuclidVec n) :
    0 ≤ scaledMollifier ε z :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le n)) ((stdMollifierBump n).nonneg_normed _)

private lemma scaledMollifier_contDiff {n : ℕ} (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (scaledMollifier (n := n) ε) :=
  contDiff_const.mul ((stdMollifierBump n).contDiff_normed.comp (contDiff_id.const_smul ε⁻¹))

private lemma scaledMollifier_support_subset {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Function.support (scaledMollifier (n := n) ε) ⊆ ball 0 ε := by
  intro z hz; rw [mem_ball, dist_zero_right]; by_contra hle; push Not at hle
  have hz0 : stdMollifier n (ε⁻¹ • z) = 0 := Function.notMem_support.mp fun h ↦ by
    have hball : ε⁻¹ • z ∈ ball (0 : EuclidVec n) (stdMollifierBump n).rOut := by
      simpa [stdMollifier, (stdMollifierBump n).support_normed_eq (μ := volume)] using h
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)] at hball
    linarith [(inv_mul_lt_iff₀ hε).mp (show ε⁻¹ * ‖z‖ < 1 from hball)]
  exact hz (by simp [scaledMollifier, hz0])

private lemma scaledMollifier_tsupport_subset {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    tsupport (scaledMollifier (n := n) ε) ⊆ closedBall 0 ε :=
  closure_minimal ((scaledMollifier_support_subset hε).trans ball_subset_closedBall)
    isClosed_closedBall

private lemma scaledMollifier_hasCompactSupport {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (scaledMollifier (n := n) ε) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclidVec n) ε) isClosed_closure
    (scaledMollifier_tsupport_subset hε)

private lemma scaledMollifier_integral_eq_one {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ z : EuclidVec n, scaledMollifier ε z = 1 := by
  simp only [scaledMollifier, integral_const_mul]; dsimp only [stdMollifier]
  rw [Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (EuclidVec n))
    ((stdMollifierBump n).normed volume) hε.le, finrank_euclideanSpace_fin, smul_eq_mul,
    (stdMollifierBump n).integral_normed (μ := volume), mul_one,
    inv_mul_cancel₀ (pow_ne_zero n hε.ne')]

private lemma schwartz_lineDerivOp_convolution {n : ℕ} (u : EuclidVec n → ℝ)
    (hu : LocallyIntegrable u volume) (w : EuclidVec n) :
    ∀ (N : ℕ) (σ₀ : 𝓢(EuclidVec n, ℂ)) (g : EuclidVec n → ℝ),
      HasCompactSupport g → ContDiff ℝ ∞ g →
      (∀ x, σ₀ x = ((u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x : ℂ)) →
      ∀ x, ((∂_{w})^[N] σ₀) x =
        ((u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ((dirDerivOp w)^[N] g)) x : ℂ)
  | 0, _, _, _, _, hσ, x => hσ x
  | N + 1, σ₀, g, hg_cs, hg_cd, hσ, x => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine schwartz_lineDerivOp_convolution u hu w N (∂_{w} σ₀) (dirDerivOp w g)
      (hasCompactSupport_dirDerivOp w hg_cs) (contDiff_dirDerivOp w hg_cd) (fun y ↦ ?_) x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hconv := HasCompactSupport.hasFDerivAt_convolution_right
      (𝕜 := ℝ) (L := ContinuousLinearMap.lsmul ℝ ℝ) hg_cs hu (hg_cd.of_le (by simp)) y
    have hofReal : HasFDerivAt (fun t ↦ ((u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) t : ℂ))
        (Complex.ofRealCLM.comp ((u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR (EuclidVec n),
          volume] fderiv ℝ g) y)) y := Complex.ofRealCLM.hasFDerivAt.comp y hconv
    have hfun : (⇑σ₀ : EuclidVec n → ℂ) =
        fun t ↦ ((u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) t : ℂ) := funext hσ
    rw [hfun, hofReal.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    exact congrArg Complex.ofReal (MeasureTheory.convolution_precompR_apply
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hu (hg_cs.fderiv ℝ)
      (hg_cd.continuous_fderiv (by simp)) y w)

private lemma abs_convolution_sub_le_of_lipschitz {n : ℕ} {u : EuclidVec n → ℝ}
    {L : ℝ≥0} (hu : LipschitzWith L u) (hu_int : LocallyIntegrable u volume)
    {ε : ℝ} (hε : 0 < ε) (x : EuclidVec n) :
    |(u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] scaledMollifier ε) x - u x| ≤ (L : ℝ) * ε := by
  have hsm_int : Integrable (scaledMollifier (n := n) ε) volume :=
    (scaledMollifier_contDiff (n := n) ε).continuous.integrable_of_hasCompactSupport
      (scaledMollifier_hasCompactSupport hε)
  have hint1 : Integrable (fun z : EuclidVec n ↦ u (x - z) * scaledMollifier ε z) volume := by
    have hconv := (scaledMollifier_hasCompactSupport hε).convolutionExists_right
      (L := ContinuousLinearMap.lsmul ℝ ℝ) hu_int (scaledMollifier_contDiff ε).continuous x
    simpa [smul_eq_mul] using hconv.integrable_swap
  rw [MeasureTheory.convolution_lsmul_swap]; simp_rw [smul_eq_mul]
  rw [show u x = ∫ z : EuclidVec n, u x * scaledMollifier (n := n) ε z by
      rw [integral_const_mul, scaledMollifier_integral_eq_one hε, mul_one],
    ← integral_sub hint1 (hsm_int.const_mul (u x))]
  have hpt : ∀ z, |u (x - z) * scaledMollifier ε z - u x * scaledMollifier ε z| ≤
      ((L : ℝ) * ε) * scaledMollifier ε z := fun z ↦ by
    rw [← sub_mul, abs_mul, abs_of_nonneg (scaledMollifier_nonneg hε z)]
    by_cases hz : scaledMollifier ε z = 0
    · simp [hz]
    · have hmem : z ∈ ball (0 : EuclidVec n) ε :=
        scaledMollifier_support_subset hε (Function.mem_support.mpr hz)
      rw [mem_ball, dist_zero_right] at hmem
      have h := hu.dist_le_mul (x - z) x
      rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at h
      exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left hmem.le L.coe_nonneg))
        (scaledMollifier_nonneg hε z)
  calc |∫ z, (u (x - z) * scaledMollifier ε z - u x * scaledMollifier ε z)|
      ≤ ∫ z, |u (x - z) * scaledMollifier ε z - u x * scaledMollifier ε z| :=
        (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ z, ((L : ℝ) * ε) * scaledMollifier ε z :=
        integral_mono (hint1.sub (hsm_int.const_mul (u x))).norm (hsm_int.const_mul _) hpt
    _ = (L : ℝ) * ε := by rw [integral_const_mul, scaledMollifier_integral_eq_one hε, mul_one]

private lemma norm_convolution_iterate_dirDerivOp_le {n : ℕ} {u : EuclidVec n → ℝ}
    {L : ℝ≥0} (hu : LipschitzWith L u) (hu_int : LocallyIntegrable u volume)
    (w : EuclidVec n) {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) (x : EuclidVec n) :
    |(u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((dirDerivOp w)^[N] (scaledMollifier ε))) x| ≤
      (L : ℝ) * (∫ y, |((dirDerivOp w)^[N] (stdMollifier n)) y|) * ε ^ (1 - (N : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  let ψ := (dirDerivOp w)^[k + 1] (scaledMollifier (n := n) ε)
  have hψ_cs : HasCompactSupport ψ :=
    hasCompactSupport_iterate_dirDerivOp w (k + 1) (scaledMollifier_hasCompactSupport hε)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    contDiff_iterate_dirDerivOp w (k + 1) (scaledMollifier_contDiff ε)
  have hψ_int : Integrable ψ volume := hψ_cd.continuous.integrable_of_hasCompactSupport hψ_cs
  have hψ_int0 : ∫ z, ψ z = 0 := by
    rw [show ψ = dirDerivOp w ((dirDerivOp w)^[k] (scaledMollifier ε)) from
      Function.iterate_succ_apply' _ _ _]
    exact integral_dirDerivOp_eq_zero w
      (hasCompactSupport_iterate_dirDerivOp w k (scaledMollifier_hasCompactSupport hε))
      (contDiff_iterate_dirDerivOp w k (scaledMollifier_contDiff ε))
  have hint1 : Integrable (fun z ↦ u (x - z) * ψ z) volume := by
    have hconv := hψ_cs.convolutionExists_right
      (L := ContinuousLinearMap.lsmul ℝ ℝ) hu_int hψ_cd.continuous x
    simpa [smul_eq_mul] using hconv.integrable_swap
  have hsub : (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x =
      ∫ z, (u (x - z) - u x) * ψ z := by
    rw [MeasureTheory.convolution_lsmul_swap]; simp_rw [smul_eq_mul]
    rw [← sub_zero (∫ z, u (x - z) * ψ z),
      ← (by rw [integral_const_mul, hψ_int0, mul_zero] : ∫ z, u x * ψ z = 0),
      ← integral_sub hint1 (hψ_int.const_mul (u x))]
    exact integral_congr_ae (.of_forall fun z ↦ by ring)
  have hpt : ∀ z, |(u (x - z) - u x) * ψ z| ≤ ((L : ℝ) * ε) * |ψ z| := fun z ↦ by
    rw [abs_mul]; by_cases hz : ψ z = 0
    · simp [hz]
    · have hz_le : ‖z‖ ≤ ε := by
        simpa [mem_closedBall, dist_zero_right] using (scaledMollifier_tsupport_subset hε)
          (tsupport_iterate_dirDerivOp_subset w (k + 1) (scaledMollifier ε)
            (subset_closure (Function.mem_support.mpr hz)))
      have h := hu.dist_le_mul (x - z) x
      rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at h
      exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left hz_le L.coe_nonneg))
        (abs_nonneg _)
  have hψ_scale : ∀ z, ψ z = (ε ^ n)⁻¹ * (ε⁻¹) ^ (k + 1) *
      ((dirDerivOp w)^[k + 1] (stdMollifier n)) (ε⁻¹ • z) :=
    iterate_dirDerivOp_comp_smul w ε⁻¹ (k + 1) (stdMollifierBump n).contDiff_normed (ε ^ n)⁻¹
  have hint_norm :
      ∫ z, |ψ z| = (ε⁻¹) ^ (k + 1) * ∫ y, |((dirDerivOp w)^[k + 1] (stdMollifier n)) y| := by
    simp_rw [hψ_scale, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hε.le n)),
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) (k + 1)), integral_const_mul]
    rw [Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (EuclidVec n))
      (fun y ↦ |((dirDerivOp w)^[k + 1] (stdMollifier n)) y|) hε.le,
      finrank_euclideanSpace_fin, smul_eq_mul, mul_assoc, mul_left_comm (ε⁻¹ ^ (k + 1)),
      ← mul_assoc ((ε ^ n)⁻¹), inv_mul_cancel₀ (pow_ne_zero n hε.ne'), one_mul]
  have hrpow : ε * (ε⁻¹) ^ (k + 1) = ε ^ (1 - ((k + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_sub hε, Real.rpow_one, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
  calc |(u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x|
      ≤ ∫ z, |(u (x - z) - u x) * ψ z| := by
        rw [hsub, ← Real.norm_eq_abs]; simp_rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ z, ((L : ℝ) * ε) * |ψ z| :=
        integral_mono ((hint1.sub (hψ_int.const_mul (u x))).norm.congr (.of_forall fun z ↦ by
          simp [Real.norm_eq_abs, sub_mul])) (hψ_int.norm.const_mul _) hpt
    _ = (L : ℝ) * (∫ y, |((dirDerivOp w)^[k + 1] (stdMollifier n)) y|) *
          ε ^ (1 - ((k + 1 : ℕ) : ℝ)) := by rw [integral_const_mul, hint_norm, ← hrpow]; ring

private lemma schwartz_integral_sub_eq_fourier {n : ℕ} (μ ν : ProbMeasure n)
    (v : EuclidVec n → ℝ) (σ : 𝓢(EuclidVec n, ℂ)) (hσ : ∀ x, σ x = (v x : ℂ)) :
    (((∫ x, v x ∂(μ : Measure (EuclidVec n))) -
        (∫ y, v y ∂(ν : Measure (EuclidVec n))) : ℝ) : ℂ) =
      ∫ ξ : EuclidVec n, (charFunNeg μ ξ - charFunNeg ν ξ) *
        (((2 * Real.pi : ℂ)⁻¹ ^ n) * 𝓕⁻ σ ((2 * Real.pi)⁻¹ • ξ)) := by
  let ψ : EuclidVec n → ℂ := fun ξ ↦ ((2 * Real.pi : ℂ)⁻¹ ^ n) * 𝓕⁻ σ ((2 * Real.pi)⁻¹ • ξ)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hψ_int : Integrable ψ volume :=
    (((𝓕⁻ σ).integrable (μ := volume)).comp_smul (inv_ne_zero h2pi)).const_mul _
  have hσ_repr (x : EuclidVec n) :
      σ x = ∫ ξ : EuclidVec n, Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)) * ψ ξ := by
    calc σ x = (𝓕 (𝓕⁻ σ)) x :=
          congrArg (fun τ : 𝓢(EuclidVec n, ℂ) ↦ τ x)
            (FourierTransform.fourier_fourierInv_eq σ).symm
      _ = ∫ η : EuclidVec n,
            Complex.exp ((↑(-2 * Real.pi * ⟪η, x⟫) * Complex.I)) * 𝓕⁻ σ η := by
          change 𝓕 (⇑(𝓕⁻ σ : 𝓢(EuclidVec n, ℂ))) x = _; rw [Real.fourier_eq']; rfl
      _ = ((2 * Real.pi)⁻¹ ^ n : ℝ) • ∫ ξ : EuclidVec n,
            Complex.exp ((↑(-2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • ξ, x⟫) * Complex.I)) *
              𝓕⁻ σ ((2 * Real.pi)⁻¹ • ξ) := by
          rw [Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (EuclidVec n))
            (fun η ↦ Complex.exp ((↑(-2 * Real.pi * ⟪η, x⟫) * Complex.I)) * 𝓕⁻ σ η)
            (by positivity : (0 : ℝ) ≤ 2 * Real.pi), finrank_euclideanSpace_fin,
            smul_smul, ← mul_pow, inv_mul_cancel₀ h2pi, one_pow, one_smul]
      _ = ∫ ξ : EuclidVec n, Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)) * ψ ξ := by
          rw [← integral_smul]; refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          have harg : -2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • ξ, x⟫ = -⟪x, ξ⟫ := by
            rw [inner_smul_left, real_inner_comm ξ x]
            simp only [starRingEnd_apply, star_trivial]; field_simp [Real.pi_pos.ne']
          dsimp only [ψ]; rw [harg, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv,
            Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg, neg_mul]; ring
  have hsingle (ρ : ProbMeasure n) :
      ((∫ x, v x ∂(ρ : Measure (EuclidVec n)) : ℝ) : ℂ) =
        ∫ ξ : EuclidVec n, charFunNeg ρ ξ * ψ ξ := by
    let F : EuclidVec n × EuclidVec n → ℂ :=
      fun p ↦ Complex.exp (-((⟪p.1, p.2⟫ : ℂ) * Complex.I)) * ψ p.2
    have hF_int : Integrable F
        ((ρ : Measure (EuclidVec n)).prod (volume : Measure (EuclidVec n))) := by
      refine (hψ_int.norm.comp_snd (μ := (ρ : Measure (EuclidVec n)))).mono'
        ((Continuous.mul (by fun_prop) ((continuous_const.mul ((𝓕⁻ σ).continuous.comp
          (continuous_const_smul _))).comp continuous_snd)).aestronglyMeasurable)
        (.of_forall fun p ↦ ?_)
      dsimp only [F]; rw [norm_mul, show -((⟪p.1, p.2⟫ : ℂ) * Complex.I) =
        (-⟪p.1, p.2⟫ : ℝ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    calc ((∫ x, v x ∂(ρ : Measure (EuclidVec n)) : ℝ) : ℂ)
        = ∫ x, σ x ∂(ρ : Measure (EuclidVec n)) := by
          rw [← integral_complex_ofReal]; exact integral_congr_ae (.of_forall fun x ↦ (hσ x).symm)
      _ = ∫ x, (∫ ξ, F (x, ξ) ∂volume) ∂(ρ : Measure (EuclidVec n)) :=
          integral_congr_ae (.of_forall hσ_repr)
      _ = ∫ ξ, charFunNeg ρ ξ * ψ ξ ∂volume := by
          rw [MeasureTheory.integral_integral_swap hF_int]
          exact integral_congr_ae (.of_forall fun ξ ↦ by
            dsimp only [F]; rw [integral_mul_const, charFunNeg_apply])
  have hint_prod (ρ : ProbMeasure n) : Integrable (fun ξ ↦ charFunNeg ρ ξ * ψ ξ) volume :=
    hψ_int.norm.mono' (((continuous_charFunNeg ρ).mul (continuous_const.mul
      ((𝓕⁻ σ).continuous.comp (continuous_const_smul _)))).aestronglyMeasurable)
      (.of_forall fun ξ ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_charFunNeg_le_one ρ ξ))
  push_cast; rw [hsingle μ, hsingle ν, ← integral_sub (hint_prod μ) (hint_prod ν)]
  exact integral_congr_ae (.of_forall fun ξ ↦ by ring)

private lemma integrable_norm_pow_mul_norm_fourierInv_sq {n : ℕ} (σ : 𝓢(EuclidVec n, ℂ))
    (N : ℕ) : Integrable (fun η : EuclidVec n ↦ ‖η‖ ^ (2 * N) * ‖𝓕⁻ σ η‖ ^ 2) volume := by
  obtain ⟨C, _, hC⟩ := (𝓕⁻ σ).decay (2 * N) 0
  refine ((𝓕⁻ σ).integrable.norm.const_mul C).mono' (by fun_prop) (.of_forall fun η ↦ ?_)
  have hdec := hC η; rw [norm_iteratedFDeriv_zero] at hdec
  rw [Real.norm_of_nonneg (by positivity), sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hdec (norm_nonneg _)

private lemma abs_integral_sub_mollified_le {n : ℕ} [NeZero n] {μ ν : ProbMeasure n}
    (hμ1 : HasRealMoment 1 μ) (hν1 : HasRealMoment 1 ν)
    (v : EuclidVec n → ℝ) (σ : 𝓢(EuclidVec n, ℂ)) (hσ : ∀ x, σ x = (v x : ℂ)) :
    let m : ℕ := (n + 2) / 2
    let b : OrthonormalBasis (Fin n) ℝ (EuclidVec n) := EuclideanSpace.basisFun (Fin n) ℝ
    |∫ x, v x ∂(μ : Measure (EuclidVec n)) - ∫ y, v y ∂(ν : Measure (EuclidVec n))| ≤
      √(2 * Real.pi * ((1 / (2 * Real.pi) ^ 2 * ∑ i, ‖((∂_{b i})^[1] σ).toLp 2‖ ^ 2) +
        ((n : ℝ) ^ (m - 1) / (2 * Real.pi) ^ (2 * m) *
          ∑ i, ‖((∂_{b i})^[m] σ).toLp 2‖ ^ 2))) *
        fourierDiv ((n : ℝ) + 1) μ ν := by
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  let m : ℕ := (n + 2) / 2
  have hm_ge : 1 ≤ m := by omega
  have hm_n1 : n + 1 ≤ 2 * m := by omega
  have hm_n2 : 2 ≤ n + 1 := by omega
  let b : OrthonormalBasis (Fin n) ℝ (EuclidVec n) := EuclideanSpace.basisFun (Fin n) ℝ
  let s : ℝ := (n : ℝ) + 1; let F : ℝ := fourierDiv s μ ν
  let ψ : EuclidVec n → ℂ := fun ξ ↦ ((2 * Real.pi : ℂ)⁻¹ ^ n) * 𝓕⁻ σ ((2 * Real.pi)⁻¹ • ξ)
  let A : EuclidVec n → ℝ := fun ξ ↦ ‖charFunNeg μ ξ - charFunNeg ν ξ‖ * ‖ξ‖ ^ (-(s / 2))
  let B : EuclidVec n → ℝ := fun ξ ↦ ‖ξ‖ ^ (s / 2) * ‖ψ ξ‖
  have hF_fin : fourierSqEDist s μ ν < ⊤ := fourierSqEDist_add_lt_top (k := 0)
    (by norm_num) (by norm_num) hμ1 hν1 (equalMomentsUpTo_zero μ ν)
  have hFdiv_fin : fourierDivEDist s μ ν ≠ ⊤ := by
    rw [fourierDivEDist_def]
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hF_fin.ne).ne
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have hψ_meas : AEStronglyMeasurable ψ volume :=
    (continuous_const.mul ((𝓕⁻ σ).continuous.comp (continuous_const_smul _))).aestronglyMeasurable
  have hψ_int : Integrable ψ volume :=
    (((𝓕⁻ σ).integrable (μ := volume)).comp_smul (inv_ne_zero h2pi)).const_mul _
  have hdiff_int : Integrable (fun ξ ↦ ‖charFunNeg μ ξ - charFunNeg ν ξ‖ * ‖ψ ξ‖) volume := by
    refine (hψ_int.norm.const_mul 2).mono'
      (((continuous_charFunNeg μ).sub (continuous_charFunNeg ν)).norm.aestronglyMeasurable.mul
        hψ_meas.norm) (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (by linarith [norm_charFunNeg_le_one μ ξ, norm_charFunNeg_le_one ν ξ])) (norm_nonneg _)
  have hAB_eq (ξ : EuclidVec n) : ‖charFunNeg μ ξ - charFunNeg ν ξ‖ * ‖ψ ξ‖ = A ξ * B ξ := by
    dsimp only [A, B]; rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have h1 : ‖ξ‖ ^ (-(s / 2)) * ‖ξ‖ ^ (s / 2) = 1 := by
        rw [← Real.rpow_add hξpos, neg_add_cancel, Real.rpow_zero]
      conv_lhs => rw [← one_mul ‖ψ ξ‖, ← h1]
      ring
  have hA_int : ∫⁻ ξ, ENNReal.ofReal (A ξ) ^ (2 : ℝ) = fourierSqEDist s μ ν := by
    rw [fourierSqEDist_def]; refine lintegral_congr fun ξ ↦ ?_; dsimp only [A]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two, mul_pow,
        ← Real.rpow_natCast (‖ξ‖ ^ (-(s / 2))) 2, ← Real.rpow_mul hξpos.le,
        show -(s / 2) * (2 : ℕ) = -s by push_cast; ring, ← ofReal_norm, ← ofReal_norm ξ,
        ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_rpow_of_pos hξpos,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hB_sq_rew (ξ : EuclidVec n) : B ξ ^ 2 =
      ((2 * Real.pi)⁻¹ ^ (2 * n)) * (‖ξ‖ ^ (n + 1) * ‖𝓕⁻ σ ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) := by
    dsimp only [B, ψ]
    have hnorm_c : ‖((2 * Real.pi : ℂ)⁻¹ ^ n)‖ ^ 2 = (2 * Real.pi)⁻¹ ^ (2 * n) := by
      rw [norm_pow, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm n 2]
    have hs_sq : (‖ξ‖ ^ (s / 2)) ^ 2 = ‖ξ‖ ^ (n + 1) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
        show s / 2 * ((2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) by dsimp [s]; push_cast; ring,
        Real.rpow_natCast]
    rw [mul_pow, hs_sq, norm_mul, mul_pow, hnorm_c]; ring
  have hη_bound (η : EuclidVec n) : ‖η‖ ^ (n + 1) * ‖𝓕⁻ σ η‖ ^ 2 ≤
      ‖η‖ ^ (2 * 1) * ‖𝓕⁻ σ η‖ ^ 2 + ‖η‖ ^ (2 * m) * ‖𝓕⁻ σ η‖ ^ 2 := by
    rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rcases le_or_gt ‖η‖ 1 with hle | hgt
    · exact (pow_le_pow_of_le_one (norm_nonneg _) hle hm_n2).trans
        (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _))
    · exact (pow_le_pow_right₀ hgt.le hm_n1).trans
        (le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _))
  have hint_η : Integrable (fun η : EuclidVec n ↦ ‖η‖ ^ (n + 1) * ‖𝓕⁻ σ η‖ ^ 2) volume :=
    ((integrable_norm_pow_mul_norm_fourierInv_sq σ 1).add
      (integrable_norm_pow_mul_norm_fourierInv_sq σ m)).mono' (by fun_prop)
      (.of_forall fun η ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hη_bound η)
  have hpow_ξ (ξ : EuclidVec n) :
      (2 * Real.pi) ^ (n + 1) * ‖(2 * Real.pi)⁻¹ • ξ‖ ^ (n + 1) = ‖ξ‖ ^ (n + 1) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), ← mul_pow,
      mul_inv_cancel_left₀ h2pi]
  have hB_sq_int : Integrable (fun ξ : EuclidVec n ↦ B ξ ^ 2) volume := by
    have hrew : (fun ξ : EuclidVec n ↦ ‖ξ‖ ^ (n + 1) * ‖𝓕⁻ σ ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) =
        fun ξ ↦ (2 * Real.pi) ^ (n + 1) *
          (‖(2 * Real.pi)⁻¹ • ξ‖ ^ (n + 1) * ‖𝓕⁻ σ ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) := by
      ext ξ; rw [← hpow_ξ ξ]; ring
    exact (((((hint_η.comp_smul (inv_ne_zero h2pi)).const_mul _).congr
      (.of_forall fun ξ ↦ congrFun hrew.symm ξ))).const_mul ((2 * Real.pi)⁻¹ ^ (2 * n))).congr
      (.of_forall fun ξ ↦ (hB_sq_rew ξ).symm)
  have hI2_eq : ∫ ξ : EuclidVec n, B ξ ^ 2 =
      2 * Real.pi * ∫ η : EuclidVec n, ‖η‖ ^ (n + 1) * ‖𝓕⁻ σ η‖ ^ 2 := by
    rw [show (fun ξ : EuclidVec n ↦ B ξ ^ 2) = fun ξ ↦
        ((2 * Real.pi)⁻¹ ^ (2 * n) * (2 * Real.pi) ^ (n + 1)) *
          (‖(2 * Real.pi)⁻¹ • ξ‖ ^ (n + 1) * ‖𝓕⁻ σ ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) by
        ext ξ; rw [hB_sq_rew, ← hpow_ξ ξ]; ring,
      integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
        (fun η ↦ ‖η‖ ^ (n + 1) * ‖𝓕⁻ σ η‖ ^ 2) (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
    congr 1; rw [mul_assoc, ← pow_add, show n + 1 + n = 2 * n + 1 by ring, pow_succ, ← mul_assoc,
      ← mul_pow, inv_mul_cancel₀ h2pi, one_pow, one_mul]
  have hwp1 := SchwartzMap.integral_norm_pow_mul_norm_fourierInv_sq_le σ b one_ne_zero
  have hwpm := SchwartzMap.integral_norm_pow_mul_norm_fourierInv_sq_le σ b (by omega : m ≠ 0)
  rw [Fintype.card_fin, Nat.sub_self, pow_zero, one_mul] at hwp1; rw [Fintype.card_fin] at hwpm
  have hI1_le : ∫ η : EuclidVec n, ‖η‖ ^ (2 * 1) * ‖𝓕⁻ σ η‖ ^ 2 ≤
      1 / (2 * Real.pi) ^ 2 * ∑ i, ‖((∂_{b i})^[1] σ).toLp 2‖ ^ 2 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' (by positivity)]; simpa only [mul_one] using hwp1
  have hIm_le : ∫ η : EuclidVec n, ‖η‖ ^ (2 * m) * ‖𝓕⁻ σ η‖ ^ 2 ≤
      (n : ℝ) ^ (m - 1) / (2 * Real.pi) ^ (2 * m) * ∑ i, ‖((∂_{b i})^[m] σ).toLp 2‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]; exact hwpm
  have hI2_le : ∫ ξ : EuclidVec n, B ξ ^ 2 ≤
      2 * Real.pi * ((1 / (2 * Real.pi) ^ 2 * ∑ i, ‖((∂_{b i})^[1] σ).toLp 2‖ ^ 2) +
        ((n : ℝ) ^ (m - 1) / (2 * Real.pi) ^ (2 * m) * ∑ i, ‖((∂_{b i})^[m] σ).toLp 2‖ ^ 2)) := by
    rw [hI2_eq]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact ((integral_mono hint_η ((integrable_norm_pow_mul_norm_fourierInv_sq σ 1).add
      (integrable_norm_pow_mul_norm_fourierInv_sq σ m)) hη_bound).trans_eq
      (integral_add (integrable_norm_pow_mul_norm_fourierInv_sq σ 1)
        (integrable_norm_pow_mul_norm_fourierInv_sq σ m))).trans (add_le_add hI1_le hIm_le)
  have hB_int : ∫⁻ ξ, ENNReal.ofReal (B ξ) ^ (2 : ℝ) = ENNReal.ofReal (∫ ξ, B ξ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hB_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun ξ ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two]
  have hCS_enn : ENNReal.ofReal (∫ ξ, A ξ * B ξ) ≤
      fourierDivEDist s μ ν * ENNReal.ofReal √(∫ ξ, B ξ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hdiff_int.congr (.of_forall hAB_eq))
      (.of_forall fun ξ ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (rpow_nonneg (norm_nonneg _) _))
        (mul_nonneg (rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))),
      lintegral_congr fun ξ ↦ ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _)
        (rpow_nonneg (norm_nonneg _) _))]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      (by fun_prop) (by fun_prop)).trans_eq ?_
    rw [hA_int, hB_int, ← fourierDivEDist_def,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
      ← Real.sqrt_eq_rpow]
  have hCS_real : ∫ ξ, A ξ * B ξ ≤ √(∫ ξ, B ξ ^ 2) * F := by
    have hF_eq : fourierDivEDist s μ ν = ENNReal.ofReal F := by
      rw [← ENNReal.ofReal_toReal hFdiv_fin]; dsimp only [F]; rw [fourierDiv_def]
    rw [hF_eq, ← ENNReal.ofReal_mul (fourierDiv_nonneg _ _ _), ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (fourierDiv_nonneg _ _ _) (Real.sqrt_nonneg _))] at hCS_enn
    linarith
  have hmain : |∫ x, v x ∂(μ : Measure (EuclidVec n)) - ∫ y, v y ∂(ν : Measure (EuclidVec n))| ≤
      ∫ ξ, A ξ * B ξ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, schwartz_integral_sub_eq_fourier μ ν v σ hσ]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [norm_mul, hAB_eq]))
  exact hmain.trans (hCS_real.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hI2_le) (fourierDiv_nonneg _ _ _)))

private def mollifierDerivConst (n N : ℕ) : ℝ :=
  let b : OrthonormalBasis (Fin n) ℝ (EuclidVec n) := EuclideanSpace.basisFun (Fin n) ℝ
  ∑ i : Fin n, (∫ y, |((dirDerivOp (b i))^[N] (stdMollifier n)) y|) ^ 2

private def cutoffFourierConst (n : ℕ) (L₀ : ℝ≥0) : ℝ :=
  let m : ℕ := (n + 2) / 2
  let V₁ : ℝ := volume.real (ball (0 : EuclidVec n) 1)
  let A1 : ℝ := 1 / (2 * Real.pi) ^ 2 * (V₁ * 3 ^ n * (L₀ : ℝ) ^ 2 * mollifierDerivConst n 1)
  let Am : ℝ := (n : ℝ) ^ (m - 1) / (2 * Real.pi) ^ (2 * m) *
    (V₁ * 3 ^ n * (L₀ : ℝ) ^ 2 * mollifierDerivConst n m)
  √(2 * Real.pi * (A1 + Am))

private lemma cutoffFourierConst_nonneg (n : ℕ) (L₀ : ℝ≥0) : 0 ≤ cutoffFourierConst n L₀ :=
  Real.sqrt_nonneg _

private lemma schwartz_convolution_l2_sum_le {n : ℕ} {L₀ : ℝ≥0} {u v : EuclidVec n → ℝ}
    {σ : 𝓢(EuclidVec n, ℂ)} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hu_lip : LipschitzWith L₀ u) (hu_int : LocallyIntegrable u volume)
    (hv_eq : v = u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] scaledMollifier ε)
    (hv_supp : tsupport v ⊆ closedBall (0 : EuclidVec n) (3 * R))
    (hσ : ∀ x, σ x = (v x : ℂ)) (N : ℕ) (hN : 1 ≤ N) :
    let b : OrthonormalBasis (Fin n) ℝ (EuclidVec n) := EuclideanSpace.basisFun (Fin n) ℝ
    ∑ i : Fin n, ‖((∂_{b i})^[N] σ).toLp 2‖ ^ 2 ≤
      volume.real (ball (0 : EuclidVec n) 1) * 3 ^ n * R ^ n * (L₀ : ℝ) ^ 2 *
        mollifierDerivConst n N * ε ^ (2 - 2 * (N : ℝ)) := by
  intro b
  have hσ_supp : tsupport ⇑σ ⊆ closedBall (0 : EuclidVec n) (3 * R) := by
    have hsup : Function.support ⇑σ = Function.support v :=
      Set.ext fun x ↦ by simp [Function.mem_support, hσ]
    simpa [tsupport, hsup] using hv_supp
  have htsupp_g : ∀ (w : EuclidVec n) (k : ℕ) (τ : 𝓢(EuclidVec n, ℂ)),
      tsupport ⇑((∂_{w})^[k] τ) ⊆ tsupport ⇑τ := by
    intro w k; induction k with
    | zero => exact fun _ ↦ Subset.rfl
    | succ k ih =>
      intro τ; rw [Function.iterate_succ_apply]
      exact (ih _).trans (SchwartzMap.tsupport_lineDerivOp_subset w τ)
  have hvol : volume.real (closedBall (0 : EuclidVec n) (3 * R)) =
      volume.real (ball (0 : EuclidVec n) 1) * 3 ^ n * R ^ n := by
    rw [Measure.addHaar_real_closedBall _ _ (by positivity : (0 : ℝ) ≤ 3 * R),
      finrank_euclideanSpace_fin, mul_pow]; ring
  have hepow : (ε ^ (1 - (N : ℝ))) ^ 2 = ε ^ (2 - 2 * (N : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
  have hσ_conv : ∀ x, σ x =
      ((u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] scaledMollifier ε) x : ℂ) :=
    fun x ↦ by rw [hσ, hv_eq]
  have hterm (i : Fin n) : ‖((∂_{b i})^[N] σ).toLp 2‖ ^ 2 ≤
      volume.real (ball (0 : EuclidVec n) 1) * 3 ^ n * R ^ n * (L₀ : ℝ) ^ 2 *
        (∫ y, |((dirDerivOp (b i))^[N] (stdMollifier n)) y|) ^ 2 * ε ^ (2 - 2 * (N : ℝ)) := by
    let g : 𝓢(EuclidVec n, ℂ) := (∂_{b i})^[N] σ
    let M_g : ℝ := (L₀ : ℝ) *
      (∫ y, |((dirDerivOp (b i))^[N] (stdMollifier n)) y|) * ε ^ (1 - (N : ℝ))
    have hsupp_g : Function.support (fun x ↦ ‖g x‖ ^ 2) ⊆ closedBall 0 (3 * R) := fun x hx ↦
      hσ_supp (htsupp_g (b i) N σ (subset_closure (fun h0 ↦ hx (by dsimp [g]; simp [h0]))))
    have hpt_g (x : EuclidVec n) : ‖g x‖ ≤ M_g := by
      dsimp [g]
      rw [schwartz_lineDerivOp_convolution u hu_int (b i) N σ (scaledMollifier ε)
        (scaledMollifier_hasCompactSupport hε) (scaledMollifier_contDiff ε) hσ_conv x,
        Complex.norm_real, Real.norm_eq_abs]
      exact norm_convolution_iterate_dirDerivOp_le hu_lip hu_int (b i) hN hε x
    have hpt_sq (x : EuclidVec n) : ‖g x‖ ^ 2 ≤
        (closedBall (0 : EuclidVec n) (3 * R)).indicator (fun _ ↦ M_g ^ 2) x := by
      by_cases hx : x ∈ closedBall (0 : EuclidVec n) (3 * R)
      · rw [indicator_of_mem hx]; exact pow_le_pow_left₀ (norm_nonneg _) (hpt_g x) 2
      · rw [indicator_of_notMem hx, Function.notMem_support.mp fun h ↦ hx (hsupp_g h)]
    have hint_ind : Integrable ((closedBall (0 : EuclidVec n) (3 * R)).indicator
        (fun _ : EuclidVec n ↦ M_g ^ 2)) volume :=
      ((continuousOn_const : ContinuousOn _ (closedBall _ _)).integrableOn_compact
        (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall
    have hlp_eq : ‖g.toLp 2‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (by filter_upwards [g.coeFn_toLp 2] with x hx; rw [hx])
    rw [hlp_eq]
    calc ∫ x, ‖g x‖ ^ 2
        ≤ ∫ x, (closedBall (0 : EuclidVec n) (3 * R)).indicator (fun _ ↦ M_g ^ 2) x :=
          integral_mono ((g.memLp 2).integrable_norm_pow two_ne_zero) hint_ind hpt_sq
      _ = volume.real (closedBall (0 : EuclidVec n) (3 * R)) * M_g ^ 2 := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
      _ = volume.real (ball (0 : EuclidVec n) 1) * 3 ^ n * R ^ n * (L₀ : ℝ) ^ 2 *
            (∫ y, |((dirDerivOp (b i))^[N] (stdMollifier n)) y|) ^ 2 *
              ε ^ (2 - 2 * (N : ℝ)) := by
          dsimp [M_g]; rw [hvol, mul_pow, mul_pow, hepow]; ring
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
  dsimp only [mollifierDerivConst]; simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma abs_integral_sub_mollified_cutoff_le {n : ℕ} [NeZero n] {L₀ : ℝ≥0}
    {μ ν : ProbMeasure n} (hμ1 : HasRealMoment 1 μ) (hν1 : HasRealMoment 1 ν)
    {u v : EuclidVec n → ℝ} {σ : 𝓢(EuclidVec n, ℂ)} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hu_lip : LipschitzWith L₀ u) (hu_int : LocallyIntegrable u volume)
    (hv_eq : v = u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] scaledMollifier ε)
    (hv_supp : tsupport v ⊆ closedBall (0 : EuclidVec n) (3 * R))
    (hσ : ∀ x, σ x = (v x : ℂ)) :
    |∫ x, v x ∂(μ : Measure (EuclidVec n)) - ∫ y, v y ∂(ν : Measure (EuclidVec n))| ≤
      cutoffFourierConst n L₀ *
        (R ^ ((n : ℝ) / 2) * ε ^ (1 - (((n + 2) / 2 : ℕ) : ℝ)) *
          fourierDiv ((n : ℝ) + 1) μ ν) := by
  let m : ℕ := (n + 2) / 2
  have hm_ge : 1 ≤ m := by omega
  let b : OrthonormalBasis (Fin n) ℝ (EuclidVec n) := EuclideanSpace.basisFun (Fin n) ℝ
  let V₁ : ℝ := volume.real (ball (0 : EuclidVec n) 1)
  let A1 : ℝ := 1 / (2 * Real.pi) ^ 2 * (V₁ * 3 ^ n * (L₀ : ℝ) ^ 2 * mollifierDerivConst n 1)
  let Am : ℝ := (n : ℝ) ^ (m - 1) / (2 * Real.pi) ^ (2 * m) *
    (V₁ * 3 ^ n * (L₀ : ℝ) ^ 2 * mollifierDerivConst n m)
  let S1 : ℝ := 1 / (2 * Real.pi) ^ 2 * ∑ i : Fin n, ‖((∂_{b i})^[1] σ).toLp 2‖ ^ 2
  let Sm : ℝ := (n : ℝ) ^ (m - 1) / (2 * Real.pi) ^ (2 * m) *
    ∑ i : Fin n, ‖((∂_{b i})^[m] σ).toLp 2‖ ^ 2
  have hK_nn (N : ℕ) : 0 ≤ mollifierDerivConst n N := by
    dsimp only [mollifierDerivConst]; positivity
  have hε_pow : (1 : ℝ) ≤ ε ^ (2 - 2 * (m : ℝ)) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1
      (by linarith [show (1 : ℝ) ≤ (m : ℝ) from by exact_mod_cast hm_ge])
  have hterm1 : S1 ≤ A1 * (R ^ n * ε ^ (2 - 2 * (m : ℝ))) := by
    have h1 := schwartz_convolution_l2_sum_le hR hε hu_lip hu_int hv_eq hv_supp hσ 1 le_rfl
    have hA1_nn : 0 ≤ A1 := by dsimp only [A1]; have := hK_nn 1; positivity
    calc S1 ≤ 1 / (2 * Real.pi) ^ 2 * (V₁ * 3 ^ n * R ^ n * (L₀ : ℝ) ^ 2 *
          mollifierDerivConst n 1 * ε ^ (2 - 2 * ((1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = A1 * (R ^ n * 1) := by
          rw [show (2 - 2 * ((1 : ℕ) : ℝ)) = 0 by norm_num, Real.rpow_zero]
          dsimp only [A1, V₁]; ring
      _ ≤ A1 * (R ^ n * ε ^ (2 - 2 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε_pow (pow_nonneg hR.le _)) hA1_nn
  have htermm : Sm ≤ Am * (R ^ n * ε ^ (2 - 2 * (m : ℝ))) := by
    have hm := schwartz_convolution_l2_sum_le hR hε hu_lip hu_int hv_eq hv_supp hσ m hm_ge
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by dsimp only [Am, V₁]; ring)
  have hsum_le : 2 * Real.pi * (S1 + Sm) ≤
      (2 * Real.pi * (A1 + Am)) * (R ^ n * ε ^ (2 - 2 * (m : ℝ))) :=
    (mul_le_mul_of_nonneg_left (add_le_add hterm1 htermm) (by positivity)).trans_eq (by ring)
  have hrad : √(2 * Real.pi * (S1 + Sm)) ≤
      cutoffFourierConst n L₀ * (R ^ ((n : ℝ) / 2) * ε ^ (1 - (m : ℝ))) := by
    have hA1 : 0 ≤ A1 := by dsimp only [A1]; have := hK_nn 1; positivity
    have hAm : 0 ≤ Am := by dsimp only [Am]; have := hK_nn m; positivity
    have hsqrt_R : √(R ^ n) = R ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hR.le, mul_one_div]
    have hsqrt_e : √(ε ^ (2 - 2 * (m : ℝ))) = ε ^ (1 - (m : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]; congr 1; ring
    calc √(2 * Real.pi * (S1 + Sm))
        ≤ √((2 * Real.pi * (A1 + Am)) * (R ^ n * ε ^ (2 - 2 * (m : ℝ)))) :=
          Real.sqrt_le_sqrt hsum_le
      _ = √(2 * Real.pi * (A1 + Am)) * (√(R ^ n) * √(ε ^ (2 - 2 * (m : ℝ)))) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (pow_nonneg hR.le _)]
      _ = cutoffFourierConst n L₀ * (R ^ ((n : ℝ) / 2) * ε ^ (1 - (m : ℝ))) := by
          rw [hsqrt_R, hsqrt_e]; rfl
  exact (abs_integral_sub_mollified_le hμ1 hν1 v σ hσ).trans
    ((mul_le_mul_of_nonneg_right hrad (fourierDiv_nonneg _ _ _)).trans_eq (mul_assoc _ _ _))

end UpperBoundHelpers

/-! ### Section 7.2: Main `W₁` Upper Bound and Source Hypothesis Counterexample -/

section UpperBoundMain

/-- Repaired Theorem L2396 (`W₁` upper bound): for every `n : ℕ` and `M : ℝ`, there exists
`C > 0` depending only on `n` and `M` such that for all `μ, ν ∈ 𝒫₂(ℝⁿ)` with
`∫ ‖x‖^2 dμ ≤ M` and `∫ ‖y‖^2 dν ≤ M`,
`W₁(μ, ν) ≤ C * (ℱ_{n+1}(μ, ν)^{2/(n+2)} + ℱ_{n+1}(μ, ν)^{4/(n+2)^2})`. -/
theorem wassersteinDiv_one_le_of_secondMoment (n : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ν : ProbMeasure n, HasRealMoment 2 μ → HasRealMoment 2 ν →
      (∫ x, ‖x‖ ^ 2 ∂(μ : Measure (EuclidVec n)) ≤ M) →
      (∫ y, ‖y‖ ^ 2 ∂(ν : Measure (EuclidVec n)) ≤ M) →
      wassersteinDiv 1 μ ν ≤
        C * (fourierDiv ((n : ℝ) + 1) μ ν ^ (2 / ((n : ℝ) + 2)) +
          fourierDiv ((n : ℝ) + 1) μ ν ^ (4 / ((n : ℝ) + 2) ^ 2)) := by
  by_cases hn : n = 0
  · subst hn; refine ⟨1, zero_lt_one, fun μ ν hμ2 hν2 _ _ ↦ ?_⟩
    have hW0 : wassersteinDiv 1 μ ν = 0 := by
      have h0 : wassersteinEDistProb 1 μ ν = 0 := by
        rw [wassersteinEDistProb_one_eq_iSup_apply_eq_zero
          (hasFiniteMoment_one_of_hasRealMoment (hμ2.mono zero_le_one one_le_two))
          (hasFiniteMoment_one_of_hasRealMoment (hν2.mono zero_le_one one_le_two)) 0]
        exact le_antisymm (iSup_le fun f ↦ iSup_le fun _ ↦ iSup_le fun hf0 ↦ by
          simp [show ∀ x : EuclidVec 0, f x = 0 from fun x ↦ by rw [Subsingleton.elim x 0, hf0]])
          zero_le
      rw [wassersteinDiv_def, h0, ENNReal.toReal_zero]
    rw [hW0]
    exact mul_nonneg zero_le_one (add_nonneg (rpow_nonneg (fourierDiv_nonneg _ _ _) _)
      (rpow_nonneg (fourierDiv_nonneg _ _ _) _))
  have : NeZero n := ⟨hn⟩
  obtain ⟨Lχ, hLχ⟩ := exists_lipschitz_stdCutoffBump n
  let L₀ : ℝ≥0 := 1 + 2 * Lχ; let M₀ : ℝ := max M 0; let m : ℕ := (n + 2) / 2
  have hm_le : 2 * m ≤ n + 2 := by omega
  let Cfour : ℝ := cutoffFourierConst n L₀
  have hCfour : 0 ≤ Cfour := cutoffFourierConst_nonneg n L₀
  let C : ℝ := max (2 * M₀ + 2 * (L₀ : ℝ) + Cfour) (2 * (1 + M₀)) + 1
  refine ⟨C, by positivity, fun μ ν hμ2 hν2 hμM hνM ↦ ?_⟩
  have hμ1 : HasRealMoment 1 μ := hμ2.mono zero_le_one one_le_two
  have hν1 : HasRealMoment 1 ν := hν2.mono zero_le_one one_le_two
  have hμF : HasFiniteMoment 1 μ := hasFiniteMoment_one_of_hasRealMoment hμ1
  have hνF : HasFiniteMoment 1 ν := hasFiniteMoment_one_of_hasRealMoment hν1
  have hF_fin : fourierSqEDist ((n : ℝ) + 1) μ ν < ⊤ :=
    fourierSqEDist_add_lt_top (k := 0) (by norm_num) (by norm_num) hμ1 hν1
      (equalMomentsUpTo_zero μ ν)
  have hFdiv_fin : fourierDivEDist ((n : ℝ) + 1) μ ν ≠ ⊤ := by
    rw [fourierDivEDist_def]
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hF_fin.ne).ne
  set F : ℝ := fourierDiv ((n : ℝ) + 1) μ ν
  have hFnn : 0 ≤ F := fourierDiv_nonneg _ _ _
  rcases eq_or_lt_of_le hFnn with hF0 | hFpos
  · have hμν : μ = ν := (fourierDivEDist_eq_zero_iff (n := n) (s := (n : ℝ) + 1)).mp
      (((ENNReal.toReal_eq_zero_iff _).mp
        (by rw [← fourierDiv_def]; exact hF0.symm)).resolve_right hFdiv_fin)
    subst hμν; simp only [wassersteinDiv_self]; positivity
  have hMle : M ≤ M₀ := le_max_left M 0
  have hW_ball := wassersteinDiv_one_le_of_secondMoment_bound hμ2 hν2 hμM hνM
  rcases le_or_gt 1 F with hF1 | hFlt1
  · have hpow_ge : 1 ≤ F ^ (2 / ((n : ℝ) + 2)) + F ^ (4 / ((n : ℝ) + 2) ^ 2) := by
      linarith [one_le_rpow hF1 (by positivity : 0 ≤ 2 / ((n : ℝ) + 2)),
        rpow_nonneg hFnn (4 / ((n : ℝ) + 2) ^ 2)]
    have hC_ge : 2 * (1 + M₀) ≤ C := by
      linarith [le_max_right (2 * M₀ + 2 * (L₀ : ℝ) + Cfour) (2 * (1 + M₀))]
    exact (hW_ball.trans (mul_le_mul hC_ge hpow_ge zero_le_one (by positivity) |>.trans_eq'
      (mul_one _))).trans_eq rfl
  let q : ℝ := (2 : ℝ) / (2 * (m : ℝ) + (n : ℝ))
  have hq_pos : 0 < q := by positivity
  let R : ℝ := F ^ (-q); let ε : ℝ := F ^ q
  have hR_ge1 : 1 ≤ R :=
    one_le_rpow_of_pos_of_le_one_of_nonpos hFpos hFlt1.le (neg_nonpos.mpr hq_pos.le)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hε_pos : 0 < ε := rpow_pos_of_pos hFpos q
  have hε_le1 : ε ≤ 1 := rpow_le_one hFnn hFlt1.le hq_pos.le
  have hW_edist : wassersteinEDistProb 1 μ ν ≤
      ENNReal.ofReal ((2 * M₀ + 2 * (L₀ : ℝ) + Cfour) * F ^ q) := by
    rw [wassersteinEDistProb_one_eq_iSup_apply_eq_zero hμF hνF 0]
    refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
    let u : EuclidVec n → ℝ := fun x ↦ f x * stdCutoffBump n (R⁻¹ • x)
    have hu_lip : LipschitzWith L₀ u := cutoff_prod_lipschitz hLχ hR_pos hf hf0
    have hu_supp : Function.support u ⊆ closedBall 0 (2 * R) :=
      cutoff_prod_support_subset hR_pos f
    have hu_cs : HasCompactSupport u := IsCompact.of_isClosed_subset
      (isCompact_closedBall (0 : EuclidVec n) (2 * R)) isClosed_closure
      (closure_minimal hu_supp isClosed_closedBall)
    have hu_int : LocallyIntegrable u volume := hu_lip.continuous.locallyIntegrable
    let v : EuclidVec n → ℝ := u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] scaledMollifier ε
    have hv_cs : HasCompactSupport v :=
      hu_cs.convolution (ContinuousLinearMap.lsmul ℝ ℝ) (scaledMollifier_hasCompactSupport hε_pos)
    have hv_cd : ContDiff ℝ ∞ v := (scaledMollifier_hasCompactSupport hε_pos
      ).contDiff_convolution_right (n := ⊤) (ContinuousLinearMap.lsmul ℝ ℝ) hu_int
      (scaledMollifier_contDiff ε)
    have hv_supp : tsupport v ⊆ closedBall (0 : EuclidVec n) (3 * R) := by
      refine closure_minimal ((support_convolution_subset (f := u) (g := scaledMollifier ε)
        (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)).trans ?_) isClosed_closedBall
      rintro z ⟨x, hx, y, hy, rfl⟩
      have hx' : ‖x‖ ≤ 2 * R := by simpa [mem_closedBall, dist_zero_right] using hu_supp hx
      have hy' : ‖y‖ ≤ ε := by
        simpa [mem_closedBall, dist_zero_right] using
          (scaledMollifier_support_subset hε_pos).trans ball_subset_closedBall hy
      rw [mem_closedBall, dist_zero_right]; exact (norm_add_le x y).trans (by linarith)
    let σ : 𝓢(EuclidVec n, ℂ) := (hv_cs.toSchwartzMap hv_cd).postcompCLM Complex.ofRealCLM
    have hσ_eq : ∀ x, σ x = (v x : ℂ) := fun _ ↦ rfl
    have hfour_v : |∫ x, v x ∂(μ : Measure (EuclidVec n)) -
        ∫ y, v y ∂(ν : Measure (EuclidVec n))| ≤
        Cfour * (R ^ ((n : ℝ) / 2) * ε ^ (1 - (m : ℝ)) * F) :=
      abs_integral_sub_mollified_cutoff_le hμ1 hν1 hR_pos hε_pos hε_le1 hu_lip hu_int rfl
        hv_supp hσ_eq
    have hint_f (ρ : ProbMeasure n) (hρ1 : HasRealMoment 1 ρ) :
        Integrable f (ρ : Measure (EuclidVec n)) := integrable_of_lipschitzWith_one hρ1 hf hf0
    have hint_u (ρ : ProbMeasure n) (hρ1 : HasRealMoment 1 ρ) :
        Integrable u (ρ : Measure (EuclidVec n)) := by
      refine (hint_f ρ hρ1).norm.mono' (hf.continuous.mul ((stdCutoffBump n).continuous.comp
        (continuous_const_smul _))).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      simp only [u, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [(stdCutoffBump n).nonneg (x := R⁻¹ • x)],
          (stdCutoffBump n).le_one (x := R⁻¹ • x)⟩)
    have hint_v (ρ : ProbMeasure n) : Integrable v (ρ : Measure (EuclidVec n)) := by
      obtain ⟨C_v, hC_vpos, hC_v⟩ := σ.decay 0 0
      refine (integrable_const C_v).mono' hv_cd.continuous.aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero, hσ_eq, Complex.norm_real,
        Real.norm_of_nonneg hC_vpos.le] using hC_v x
    have htail_bd (ρ : ProbMeasure n) (hρ1 : HasRealMoment 1 ρ) (hρ2 : HasRealMoment 2 ρ)
        (hρM : ∫ x, ‖x‖ ^ 2 ∂(ρ : Measure (EuclidVec n)) ≤ M) :
        |∫ x, (f x - u x) ∂(ρ : Measure (EuclidVec n))| ≤ R⁻¹ * M₀ :=
      calc |∫ x, (f x - u x) ∂(ρ : Measure (EuclidVec n))|
          ≤ ∫ x, |f x - u x| ∂(ρ : Measure (EuclidVec n)) :=
            (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ x, R⁻¹ * ‖x‖ ^ 2 ∂(ρ : Measure (EuclidVec n)) :=
            integral_mono ((hint_f ρ hρ1).sub (hint_u ρ hρ1)).norm
              ((integrable_sq_of_hasRealMoment_two hρ2).const_mul _) fun x ↦ by
                simpa [u, sub_mul, mul_comm (f x)] using cutoff_tail_bound hR_ge1 hf hf0 x
        _ = R⁻¹ * ∫ x, ‖x‖ ^ 2 ∂(ρ : Measure (EuclidVec n)) := integral_const_mul _ _
        _ ≤ R⁻¹ * M₀ := mul_le_mul_of_nonneg_left (hρM.trans hMle) (inv_nonneg.mpr hR_pos.le)
    have hmoll_bd (ρ : ProbMeasure n) (hρ1 : HasRealMoment 1 ρ) :
        |∫ x, (u x - v x) ∂(ρ : Measure (EuclidVec n))| ≤ (L₀ : ℝ) * ε :=
      calc |∫ x, (u x - v x) ∂(ρ : Measure (EuclidVec n))|
          ≤ ∫ x, |u x - v x| ∂(ρ : Measure (EuclidVec n)) :=
            (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ _, ((L₀ : ℝ) * ε) ∂(ρ : Measure (EuclidVec n)) :=
            integral_mono ((hint_u ρ hρ1).sub (hint_v ρ)).norm (integrable_const _) fun x ↦ by
              rw [abs_sub_comm]; exact abs_convolution_sub_le_of_lipschitz hu_lip hu_int hε_pos x
        _ = (L₀ : ℝ) * ε := by rw [integral_const, probReal_univ, one_smul]
    have hRinv : R⁻¹ = F ^ q := by dsimp [R]; rw [← Real.rpow_neg hFnn, neg_neg]
    have hFfour : R ^ ((n : ℝ) / 2) * ε ^ (1 - (m : ℝ)) * F = F ^ q := by
      dsimp only [R, ε]; rw [← Real.rpow_mul hFnn, ← Real.rpow_mul hFnn, ← Real.rpow_add hFpos]
      conv_lhs => rhs; rw [← Real.rpow_one F]
      rw [← Real.rpow_add hFpos]; congr 1; dsimp only [q]
      field_simp [(by positivity : (2 * (m : ℝ) + (n : ℝ)) ≠ 0)]; ring
    have hcomb : ∫ x, f x ∂(μ : Measure (EuclidVec n)) -
          ∫ y, f y ∂(ν : Measure (EuclidVec n)) ≤
        2 * M₀ * R⁻¹ + 2 * (L₀ : ℝ) * ε +
          Cfour * (R ^ ((n : ℝ) / 2) * ε ^ (1 - (m : ℝ)) * F) := by
      have hsplit (ρ : ProbMeasure n) (hρ1 : HasRealMoment 1 ρ) :
          ∫ x, f x ∂(ρ : Measure (EuclidVec n)) =
            ∫ x, (f x - u x) ∂(ρ : Measure (EuclidVec n)) +
              ∫ x, (u x - v x) ∂(ρ : Measure (EuclidVec n)) +
              ∫ x, v x ∂(ρ : Measure (EuclidVec n)) := by
        rw [integral_sub (hint_f ρ hρ1) (hint_u ρ hρ1),
          integral_sub (hint_u ρ hρ1) (hint_v ρ)]; ring
      rw [hsplit μ hμ1, hsplit ν hν1]
      linarith [(abs_le.mp (htail_bd μ hμ1 hμ2 hμM)).2, (abs_le.mp (htail_bd ν hν1 hν2 hνM)).1,
        (abs_le.mp (hmoll_bd μ hμ1)).2, (abs_le.mp (hmoll_bd ν hν1)).1, (abs_le.mp hfour_v).2]
    rw [hRinv, hFfour] at hcomb; exact hcomb.trans_eq (by ring)
  have hq_ge : 4 / ((n : ℝ) + 2) ^ 2 ≤ q := by
    dsimp [q]; have hm_r : 2 * (m : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hm_le
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
  rw [wassersteinDiv_def]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hW_edist).trans
    (mul_le_mul (by linarith [le_max_left (2 * M₀ + 2 * (L₀ : ℝ) + Cfour) (2 * (1 + M₀))])
      (by linarith [Real.rpow_le_rpow_of_exponent_ge hFpos hFlt1.le hq_ge,
        rpow_nonneg hFnn (2 / ((n : ℝ) + 2))]) (rpow_nonneg hFnn _) (by positivity))

/-- Counterexample showing that bounding only the signed difference of second moments
`∫ ‖x‖^2 dμ - ∫ ‖y‖^2 dν < M` (as written in the source statement) does not suffice to bound
`W₁(μ, ν)` by a power of `ℱ_{n+1}(μ, ν)` for any `n ≥ 1` and `M > 0`. -/
theorem not_wassersteinDiv_one_le_of_secondMoment_sub {n : ℕ} [NeZero n] {M : ℝ} (hM : 0 < M) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ μ ν : ProbMeasure n, HasRealMoment 2 μ → HasRealMoment 2 ν →
      (∫ x, ‖x‖ ^ 2 ∂(μ : Measure (EuclidVec n)) -
        ∫ y, ‖y‖ ^ 2 ∂(ν : Measure (EuclidVec n)) < M) →
      wassersteinDiv 1 μ ν ≤
        C * (fourierDiv ((n : ℝ) + 1) μ ν ^ (2 / ((n : ℝ) + 2)) +
          fourierDiv ((n : ℝ) + 1) μ ν ^ (4 / ((n : ℝ) + 2) ^ 2)) := by
  rintro ⟨C, _, hbound⟩
  let e0 : EuclidVec n := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let c₀ : ℝ := invEnergyFourierConst n 1
  have hc₀ : 0 < c₀ := invEnergyFourierConst_pos (k := 0) (by norm_num) (by norm_num)
  let F₀ : ℝ := √(4 / c₀)
  let R₀ : ℝ := C * (F₀ ^ (2 / ((n : ℝ) + 2)) + F₀ ^ (4 / ((n : ℝ) + 2) ^ 2))
  obtain ⟨k, hk⟩ := exists_nat_gt (max R₀ 1)
  have hk1 : 1 ≤ k := by exact_mod_cast (lt_of_le_of_lt (le_max_right R₀ 1) hk).le
  have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk1)
  have : NeZero k := ⟨Nat.ne_of_gt hk1⟩
  let i₀ : Fin k := ⟨0, hk1⟩
  have hi0_mem : i₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
  let x : Fin k → EuclidVec n := fun i ↦ if i = i₀ then ((k : ℝ) ^ 2) • e0 else 0
  let y : Fin k → EuclidVec n := fun i ↦ if i = i₀ then -(((k : ℝ) ^ 2) • e0) else 0
  let μ : ProbMeasure n := empiricalMeasureN x; let ν : ProbMeasure n := empiricalMeasureN y
  have hμ2 : HasRealMoment 2 μ := hasRealMoment_empiricalMeasureN 2 (by norm_num) x
  have hν2 : HasRealMoment 2 ν := hasRealMoment_empiricalMeasureN 2 (by norm_num) y
  have hμ1 : HasRealMoment 1 μ := hμ2.mono zero_le_one one_le_two
  have hν1 : HasRealMoment 1 ν := hν2.mono zero_le_one one_le_two
  have hm2 : ∫ z, ‖z‖ ^ 2 ∂(μ : Measure (EuclidVec n)) -
      ∫ z, ‖z‖ ^ 2 ∂(ν : Measure (EuclidVec n)) < M := by
    rw [integral_empiricalMeasureN x (by fun_prop), integral_empiricalMeasureN y (by fun_prop),
      smul_eq_mul, smul_eq_mul,
      Finset.sum_congr rfl (fun i _ ↦ by dsimp [x, y]; split_ifs <;> simp :
        ∀ i ∈ Finset.univ, ‖x i‖ ^ 2 = ‖y i‖ ^ 2), sub_self]; exact hM
  have hW_lb : 2 * (k : ℝ) ≤ wassersteinDiv 1 μ ν := by
    let φ : EuclidVec n → ℝ := fun z ↦ ⟪z, e0⟫
    have hφ_lip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
      simpa [φ, ← inner_sub_left, he0] using abs_real_inner_le_norm (a - b) e0
    have hW := abs_integral_sub_integral_le_wassersteinDiv_one
      (hasFiniteMoment_one_of_hasRealMoment hμ1) (hasFiniteMoment_one_of_hasRealMoment hν1) hφ_lip
    have hdiff : ∫ z, φ z ∂(μ : Measure (EuclidVec n)) -
        ∫ z, φ z ∂(ν : Measure (EuclidVec n)) = 2 * (k : ℝ) := by
      rw [integral_empiricalMeasureN x (by fun_prop), integral_empiricalMeasureN y (by fun_prop),
        smul_eq_mul, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
      · simp only [φ, x, y, ↓reduceIte, inner_neg_left, inner_smul_left, starRingEnd_apply,
          star_trivial, real_inner_self_eq_norm_sq, he0, one_pow, mul_one, sub_neg_eq_add]
        field_simp [hkpos]; ring
      · intro i _ hi; simp [φ, x, y, hi]
      · exact fun h ↦ absurd hi0_mem h
    rw [hdiff] at hW; exact (le_abs_self _).trans hW
  have hsum_uv (a b : EuclidVec n) :
      ∑ i : Fin k, ∑ j : Fin k, ‖(if i = i₀ then a else 0) - (if j = i₀ then b else 0)‖ =
        ‖a - b‖ + ((k : ℝ) - 1) * (‖a‖ + ‖b‖) := by
    have hrow (i : Fin k) :
        ∑ j : Fin k, ‖(if i = i₀ then a else 0) - (if j = i₀ then b else 0)‖ =
          if i = i₀ then ‖a - b‖ + ((k : ℝ) - 1) * ‖a‖ else ‖b‖ := by
      by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte]; rw [← Finset.add_sum_erase Finset.univ _ hi0_mem]
        have hcongr : ∑ j ∈ Finset.univ.erase i₀, ‖a - (if j = i₀ then b else 0)‖ =
            ∑ _ ∈ Finset.univ.erase i₀, ‖a‖ :=
          Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hi0_mem, Finset.card_fin,
          nsmul_eq_mul, Nat.cast_sub hk1, Nat.cast_one, mul_comm]; simp only [↓reduceIte]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, Finset.sum_eq_single i₀]
        · simp [hi]
        · intro j _ hj; simp [hj]
        · exact fun h ↦ absurd hi0_mem h
    simp_rw [hrow]; rw [← Finset.add_sum_erase Finset.univ _ hi0_mem]; simp only [↓reduceIte]
    have hcongr : ∑ i ∈ Finset.univ.erase i₀,
        (if i = i₀ then ‖a - b‖ + ((k : ℝ) - 1) * ‖a‖ else ‖b‖) =
        ∑ _ ∈ Finset.univ.erase i₀, ‖b‖ :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hi0_mem, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_sub hk1, Nat.cast_one]; ring
  have hE_eq : energySq 1 μ ν = 4 := by
    rw [energySq_eq_rawEnergyQuadForm_pos zero_lt_one one_lt_two hμ1 hν1, rawEnergyQuadForm_def,
      energySign_one, one_mul, energyCrossIntegral_empiricalMeasureN zero_lt_one x y,
      energyCrossIntegral_empiricalMeasureN zero_lt_one x x,
      energyCrossIntegral_empiricalMeasureN zero_lt_one y y]
    simp only [rpow_one, x, y]
    have hax : ‖((k : ℝ) ^ 2) • e0‖ = (k : ℝ) ^ 2 := by simp [norm_smul, he0]
    have haxy : ‖((k : ℝ) ^ 2) • e0 - (-(((k : ℝ) ^ 2) • e0))‖ = 2 * (k : ℝ) ^ 2 := by
      rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, hax]; simp
    simp_rw [hsum_uv]; simp only [sub_self, norm_zero, zero_add, norm_neg, hax, haxy]
    field_simp [hkpos]; ring
  have hF_eq : fourierDiv ((n : ℝ) + 1) μ ν = F₀ := by
    have hE := energySq_one_eq_fourier hμ1 hν1
    rw [hE_eq, ← invEnergyFourierConst_one, ← fourierDiv_sq_eq_toReal] at hE
    have hsqF : (fourierDiv ((n : ℝ) + 1) μ ν) ^ 2 = F₀ ^ 2 := by
      dsimp [F₀, c₀]; rw [Real.sq_sqrt (by positivity), eq_div_iff hc₀.ne', mul_comm]
      exact hE.symm
    nlinarith [fourierDiv_nonneg ((n : ℝ) + 1) μ ν, show 0 ≤ F₀ from Real.sqrt_nonneg _]
  have hupp := hbound μ ν hμ2 hν2 hm2; rw [hF_eq] at hupp
  linarith [hW_lb, hupp, lt_of_le_of_lt (le_max_left R₀ 1) hk,
    (rfl : C * (F₀ ^ (2 / ((n : ℝ) + 2)) + F₀ ^ (4 / ((n : ℝ) + 2) ^ 2)) = R₀),
    show (1 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk1]

end UpperBoundMain

/-! ### Section 7.2 & 7.2.1: Local Equivalence, Metric, Zolotarev, and Scaling Properties -/

section LocalEquivalence

/-- Local power-law equivalence between `ℱ_{n+1}` and `W₁` on `secondMomentBall n M`
(Theorem L2332 + Theorem L2396). -/
theorem isDivEquivOn_fourierDiv_wassersteinDiv_one (n : ℕ) (M : ℝ) :
    IsDivEquivOn (fourierDiv ((n : ℝ) + 1)) (wassersteinDiv 1) (secondMomentBall n M) := by
  let c_l : ℝ := Real.Gamma (((n : ℝ) + 1) / 2) / (2 * Real.pi ^ (((n : ℝ) + 1) / 2))
  have hc_l : 0 < c_l := div_pos (Real.Gamma_pos_of_pos (by positivity)) (by positivity)
  obtain ⟨C, hC, hupp⟩ := wassersteinDiv_one_le_of_secondMoment n M
  let F_max : ℝ := √(2 * (1 + max M 0) / c_l) + 1
  let e1 : ℝ := 2 / ((n : ℝ) + 2); let e2 : ℝ := 4 / ((n : ℝ) + 2) ^ 2
  have he12 : e2 ≤ e1 := by
    dsimp [e1, e2]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  let c_u : ℝ := C * (F_max ^ (e1 - e2) + 1)
  refine ⟨c_l, c_u, 2, e2, hc_l, by positivity, by norm_num, by positivity,
    fun μ hμ ν hν ↦ ⟨?_, ?_⟩⟩
  · simpa only [Real.rpow_two] using fourierDiv_sq_le_wassersteinDiv
      (hμ.1.mono zero_le_one one_le_two) (hν.1.mono zero_le_one one_le_two)
  · set F : ℝ := fourierDiv ((n : ℝ) + 1) μ ν
    have hFnn : 0 ≤ F := fourierDiv_nonneg _ _ _
    have hF_le : F ≤ F_max := by
      have hbd := fourierDiv_le_of_mem_secondMomentBall hμ hν; dsimp only [F_max, c_l]; linarith
    have hFe1 : F ^ e1 ≤ F_max ^ (e1 - e2) * F ^ e2 := by
      rcases eq_or_lt_of_le hFnn with h0 | hpos
      · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
      · rw [show F ^ e1 = F ^ (e1 - e2) * F ^ e2 by rw [← Real.rpow_add hpos, sub_add_cancel]]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hFnn hF_le (sub_nonneg.mpr he12)) (rpow_nonneg hFnn _)
    calc wassersteinDiv 1 μ ν ≤ C * (F ^ e1 + F ^ e2) := hupp μ ν hμ.1 hν.1 hμ.2 hν.2
      _ ≤ C * (F_max ^ (e1 - e2) * F ^ e2 + F ^ e2) :=
          mul_le_mul_of_nonneg_left (add_le_add hFe1 le_rfl) hC.le
      _ = c_u * F ^ e2 := by dsimp only [c_u]; ring

/-- Symmetric form of `isDivEquivOn_fourierDiv_wassersteinDiv_one`. -/
theorem isDivEquivOn_wassersteinDiv_one_fourierDiv (n : ℕ) (M : ℝ) :
    IsDivEquivOn (wassersteinDiv 1) (fourierDiv ((n : ℝ) + 1)) (secondMomentBall n M) :=
  (isDivEquivOn_fourierDiv_wassersteinDiv_one n M).symm
    (fun _ _ _ _ ↦ fourierDiv_nonneg _ _ _) (fun _ _ _ _ ↦ wassersteinDiv_nonneg _ _ _)

/-- Section 7.2.1 `W₁` upper bound in terms of `energyDiv 1` on `secondMomentBall n M`. -/
theorem wassersteinDiv_one_le_of_secondMoment_energyDiv (n : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ν : ProbMeasure n, HasRealMoment 2 μ → HasRealMoment 2 ν →
      (∫ x, ‖x‖ ^ 2 ∂(μ : Measure (EuclidVec n)) ≤ M) →
      (∫ y, ‖y‖ ^ 2 ∂(ν : Measure (EuclidVec n)) ≤ M) →
      wassersteinDiv 1 μ ν ≤
        C * (energyDiv 1 μ ν ^ (2 / ((n : ℝ) + 2)) +
          energyDiv 1 μ ν ^ (4 / ((n : ℝ) + 2) ^ 2)) := by
  obtain ⟨C₀, hC₀, hupp⟩ := wassersteinDiv_one_le_of_secondMoment n M
  let k : ℝ := √(energyFourierConst n 1)
  have hk_pos : 0 < k :=
    Real.sqrt_pos.mpr (energyFourierConst_pos (k := 0) (by norm_num) (by norm_num))
  let e1 : ℝ := 2 / ((n : ℝ) + 2); let e2 : ℝ := 4 / ((n : ℝ) + 2) ^ 2
  refine ⟨C₀ * max (k ^ e1) (k ^ e2), by positivity, fun μ ν hμ2 hν2 hμM hνM ↦ ?_⟩
  have hEF := fourierDiv_eq_sqrt_energyFourierConst_mul_energyDiv
    (hμ2.mono zero_le_one one_le_two) (hν2.mono zero_le_one one_le_two)
  have h1 := hupp μ ν hμ2 hν2 hμM hνM
  rw [hEF, mul_rpow hk_pos.le (energyDiv_nonneg _ _ _),
    mul_rpow hk_pos.le (energyDiv_nonneg _ _ _)] at h1
  have hEnn : 0 ≤ energyDiv 1 μ ν := energyDiv_nonneg _ _ _
  calc wassersteinDiv 1 μ ν
      ≤ C₀ * (k ^ e1 * energyDiv 1 μ ν ^ e1 + k ^ e2 * energyDiv 1 μ ν ^ e2) := h1
    _ ≤ C₀ * (max (k ^ e1) (k ^ e2) * energyDiv 1 μ ν ^ e1 +
          max (k ^ e1) (k ^ e2) * energyDiv 1 μ ν ^ e2) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hEnn _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hEnn _))) hC₀.le
    _ = (C₀ * max (k ^ e1) (k ^ e2)) * (energyDiv 1 μ ν ^ e1 + energyDiv 1 μ ν ^ e2) := by ring

/-- Local power-law equivalence between `ℰ₁` and `W₁` on `secondMomentBall n M`
(Section 7.2.1). -/
theorem isDivEquivOn_energyDiv_one_wassersteinDiv_one (n : ℕ) (M : ℝ) :
    IsDivEquivOn (energyDiv 1) (wassersteinDiv 1) (secondMomentBall n M) := by
  rcases isDivEquivOn_fourierDiv_wassersteinDiv_one n M with
    ⟨c_l, c_u, r, s, hcl, hcu, hr, hs, hbd⟩
  let k : ℝ := √(energyFourierConst n 1)
  have hk_pos : 0 < k :=
    Real.sqrt_pos.mpr (energyFourierConst_pos (k := 0) (by norm_num) (by norm_num))
  refine ⟨c_l * k ^ r, c_u * k ^ s, r, s,
    mul_pos hcl (rpow_pos_of_pos hk_pos _), mul_pos hcu (rpow_pos_of_pos hk_pos _), hr, hs,
    fun μ hμ ν hν ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbd μ hμ ν hν
  rw [fourierDiv_eq_sqrt_energyFourierConst_mul_energyDiv (hμ.1.mono zero_le_one one_le_two)
    (hν.1.mono zero_le_one one_le_two), mul_rpow hk_pos.le (energyDiv_nonneg _ _ _)] at hlo hhi
  exact ⟨by rw [mul_assoc]; exact hlo, by rw [mul_assoc]; exact hhi⟩

/-- Symmetric form of `isDivEquivOn_energyDiv_one_wassersteinDiv_one`. -/
theorem isDivEquivOn_wassersteinDiv_one_energyDiv_one (n : ℕ) (M : ℝ) :
    IsDivEquivOn (wassersteinDiv 1) (energyDiv 1) (secondMomentBall n M) :=
  (isDivEquivOn_energyDiv_one_wassersteinDiv_one n M).symm
    (fun _ _ _ _ ↦ energyDiv_nonneg _ _ _) (fun _ _ _ _ ↦ wassersteinDiv_nonneg _ _ _)

/-- Metric property of `wassersteinDiv 1` restricted to `secondMomentBall n M`. -/
theorem isDivMetricOn_wassersteinDiv_one_secondMomentBall (n : ℕ) (M : ℝ) :
    IsDivMetricOn (wassersteinDiv 1) (secondMomentBall n M) :=
  (isDivMetricOn_wassersteinDiv (n := n) le_rfl).mono fun _ hμ ↦
    hasFiniteMoment_one_of_hasRealMoment (hμ.1.mono zero_le_one one_le_two)

/-- Metric property of `energyDiv 1` restricted to `secondMomentBall n M`. -/
theorem isDivMetricOn_energyDiv_one_secondMomentBall (n : ℕ) (M : ℝ) :
    IsDivMetricOn (energyDiv 1) (secondMomentBall n M) :=
  (isDivMetricOn_energyDiv_pos zero_lt_one one_lt_two).mono fun _ hμ ↦
    hμ.1.mono zero_le_one one_le_two

/-- Zolotarev ideal property (convolution sub-additivity and `1`-scale sensitivity) of
`wassersteinDiv 1` restricted to `secondMomentBall n M` (Section 7.2.1). -/
theorem isZolotarevIdealOn_wassersteinDiv_one_secondMomentBall (n : ℕ) (M : ℝ) :
    IsZolotarevIdealOn (wassersteinDiv 1) (secondMomentBall n M) :=
  let h1 {ρ : ProbMeasure n} (hρ : ρ ∈ secondMomentBall n M) : HasFiniteMoment 1 ρ :=
    hasFiniteMoment_one_of_hasRealMoment (hρ.1.mono zero_le_one one_le_two)
  ⟨fun μ hμ ν hν ρ hρ η hη ↦ (isZolotarevIdealOn_wassersteinDiv (n := n) le_rfl).1
      μ (h1 hμ) ν (h1 hν) ρ (h1 hρ) η (h1 hη),
    fun c μ hμ ν hν ↦ (isZolotarevIdealOn_wassersteinDiv (n := n) le_rfl).2 c
      μ (h1 hμ) ν (h1 hν)⟩

/-- Topological contrast (Section 7.2.1): even on `secondMomentBall n M` (`M ≥ 4`, `n ≥ 1`),
`W₁` is a metric and `1`-scale sensitive, hence not diagonally scale invariant. -/
theorem not_isScaleInvariantOn_wassersteinDiv_one_secondMomentBall {n : ℕ} [NeZero n] {M : ℝ}
    (hM : 4 ≤ M) : ¬ IsScaleInvariantOn (wassersteinDiv 1) (secondMomentBall n M) := by
  intro hI
  let e0 : EuclidVec n := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let μ : ProbMeasure n := probDirac e0
  have hμ_mem : μ ∈ secondMomentBall n M :=
    ⟨by rw [hasRealMoment_iff, probDirac_toMeasure]; exact integrable_dirac eNorm_lt_top,
      by rw [probDirac_toMeasure, integral_dirac, he0, one_pow]; linarith⟩
  have h2μ_mem : probDiagScale (fun _ ↦ 2) μ ∈ secondMomentBall n M := by
    rw [probDiagScale_const, mem_secondMomentBall_iff]
    refine ⟨hμ_mem.1.probScale zero_le_two 2, ?_⟩
    rw [probScale_toMeasure, probDirac_toMeasure,
      Measure.map_dirac' (continuous_const_smul 2).measurable, integral_dirac, norm_smul, he0]
    norm_num; exact hM
  have hne : probDiagScale (fun _ ↦ 2) μ ≠ μ := by
    intro heq
    have hm := congrArg (fun ρ : ProbMeasure n ↦ ∫ x, x ∂(ρ : Measure (EuclidVec n))) heq
    rw [probDiagScale_const, probScale_toMeasure, probDirac_toMeasure,
      Measure.map_dirac' (continuous_const_smul 2).measurable,
      integral_dirac, integral_dirac] at hm
    have h0 := congrArg (fun v : EuclidVec n ↦ v 0) hm; simp [e0] at h0
  exact not_isDivMetricOn_and_isScaleInvariantOn_of_exists
    ⟨μ, hμ_mem, fun _ ↦ 2, isPosDiag_const zero_lt_two, h2μ_mem, hne⟩
    ⟨isDivMetricOn_wassersteinDiv_one_secondMomentBall n M, hI⟩

end LocalEquivalence

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Exact second moment `∫ ‖x‖^2 d(stdGaussian ℝⁿ) = n` for all `n : ℕ`. -/
theorem integral_norm_sq_stdGaussian (n : ℕ) :
    ∫ x, ‖x‖ ^ 2 ∂(stdGaussianProb n : Measure (EuclidVec n)) = n := by
  have h2 : HasRealMoment 2 (stdGaussianProb n) := stdGaussianProb_hasRealMoment n zero_lt_two
  have hint_sq (i : Fin n) : Integrable (fun x : EuclidVec n ↦ x i ^ 2)
      (stdGaussian (EuclidVec n)) := by
    have hsq : Integrable (fun x : EuclidVec n ↦ ‖x‖ ^ 2) (stdGaussian (EuclidVec n)) := by
      rw [← stdGaussianProb_toMeasure]
      exact integrable_sq_of_hasRealMoment_two h2
    refine hsq.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
    have h1 : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x i) 2
    rw [Real.norm_eq_abs, sq_abs] at h1; simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h1
  have hint_coord (i : Fin n) : ∫ x : EuclidVec n, x i ∂(stdGaussian (EuclidVec n)) = 0 := by
    simpa using ProbabilityTheory.integral_strongDual_stdGaussian (EuclideanSpace.proj i)
  have hvar (i : Fin n) : ∫ x : EuclidVec n, x i ^ 2 ∂(stdGaussian (EuclidVec n)) = 1 := by
    have hv := ProbabilityTheory.variance_eval_multivariateGaussian
      (μ := (0 : EuclidVec n)) (S := (1 : Matrix (Fin n) (Fin n) ℝ)) Matrix.PosSemidef.one i
    rw [ProbabilityTheory.multivariateGaussian_zero_one, Matrix.one_apply_eq] at hv
    rw [← hv, ProbabilityTheory.variance_of_integral_eq_zero (by fun_prop) (hint_coord i)]
  rw [stdGaussianProb_toMeasure, show (fun x : EuclidVec n ↦ ‖x‖ ^ 2) =
      fun x ↦ ∑ i : Fin n, x i ^ 2 by
      ext x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs],
    integral_finsetSum Finset.univ fun i _ ↦ hint_sq i]; simp [hvar]

/-- The canonical standard Gaussian on `ℝⁿ` belongs to `secondMomentBall n M` whenever
`(n : ℝ) ≤ M`. -/
theorem stdGaussianProb_mem_secondMomentBall {n : ℕ} {M : ℝ} (hM : (n : ℝ) ≤ M) :
    stdGaussianProb n ∈ secondMomentBall n M :=
  ⟨stdGaussianProb_hasRealMoment n zero_lt_two, (integral_norm_sq_stdGaussian n).symm ▸ hM⟩

/-- Non-vacuity of `secondMomentBall n M` and positivity of `wassersteinDiv 1`, `energyDiv 1`,
and `fourierDiv (n+1)` on distinct elements for `n ≥ 1` and `M ≥ 1`. -/
theorem exists_distinct_mem_secondMomentBall (n : ℕ) [NeZero n] {M : ℝ} (hM : 1 ≤ M) :
    ∃ μ ν : ProbMeasure n, μ ∈ secondMomentBall n M ∧ ν ∈ secondMomentBall n M ∧ μ ≠ ν ∧
      0 < wassersteinDiv 1 μ ν ∧ 0 < energyDiv 1 μ ν ∧ 0 < fourierDiv ((n : ℝ) + 1) μ ν := by
  let e0 : EuclidVec n := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let μ : ProbMeasure n := probDirac 0; let ν : ProbMeasure n := probDirac e0
  have hμ_mem : μ ∈ secondMomentBall n M :=
    ⟨by rw [hasRealMoment_iff, probDirac_toMeasure]; exact integrable_dirac eNorm_lt_top,
      by rw [probDirac_toMeasure, integral_dirac]; simp; linarith⟩
  have hν_mem : ν ∈ secondMomentBall n M :=
    ⟨by rw [hasRealMoment_iff, probDirac_toMeasure]; exact integrable_dirac eNorm_lt_top,
      by rw [probDirac_toMeasure, integral_dirac, he0, one_pow]; exact hM⟩
  have hne : μ ≠ ν := by
    intro heq
    have hm := congrArg (fun ρ : ProbMeasure n ↦ ∫ x, x ∂(ρ : Measure (EuclidVec n))) heq
    simp only [μ, ν, probDirac_toMeasure, integral_dirac] at hm
    have h0 := congrArg (fun v : EuclidVec n ↦ v 0) hm; simp [e0] at h0
  have hE : 0 < energyDiv 1 μ ν := by
    have hμ1 : HasRealMoment 1 μ := hμ_mem.1.mono zero_le_one one_le_two
    have hν1 : HasRealMoment 1 ν := hν_mem.1.mono zero_le_one one_le_two
    have hsq : energySq 1 μ ν = 2 := by
      rw [energySq_eq_rawEnergyQuadForm_pos zero_lt_one one_lt_two hμ1 hν1, rawEnergyQuadForm_def,
        energySign_one, one_mul, energyCrossIntegral_probDirac_left zero_le_one hν1 0,
        energyCrossIntegral_probDirac_left zero_le_one hμ1 0,
        energyCrossIntegral_probDirac_left zero_le_one hν1 e0]
      dsimp only [μ, ν]; simp only [probDirac_toMeasure, integral_dirac, zero_sub, norm_neg,
        sub_self, norm_zero, Real.rpow_one, he0]; norm_num
    rw [energyDiv_def, hsq]; positivity
  have hW : 0 < wassersteinDiv 1 μ ν := by
    nlinarith [energyDiv_one_sq_le_two_mul_wassersteinDiv
      (hμ_mem.1.mono zero_le_one one_le_two) (hν_mem.1.mono zero_le_one one_le_two)]
  have hF : 0 < fourierDiv ((n : ℝ) + 1) μ ν := by
    rw [fourierDiv_eq_sqrt_energyFourierConst_mul_energyDiv
      (hμ_mem.1.mono zero_le_one one_le_two) (hν_mem.1.mono zero_le_one one_le_two)]
    exact mul_pos (Real.sqrt_pos.mpr
      (energyFourierConst_pos (k := 0) (by norm_num) (by norm_num))) hE
  exact ⟨μ, ν, hμ_mem, hν_mem, hne, hW, hE, hF⟩

end Witnesses

end Papers.arxiv_2507_11387
