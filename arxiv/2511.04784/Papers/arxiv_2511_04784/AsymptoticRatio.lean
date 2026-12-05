module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, "Insights into
   Tail-Based and Order Statistics", arXiv:2511.04784, https://arxiv.org/abs/2511.04784.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Papers.arxiv_2511_04784.Defs

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import Papers.arxiv_2511_04784.AsymptoticCovariance
import Papers.arxiv_2511_04784.AsymptoticNumerator
import Papers.arxiv_2511_04784.AsymptoticNumeratorCounterexamples
import Papers.arxiv_2511_04784.StrongConvergence
import TauCeti.Probability.Independence.InfinitePi

/-!
# Katz Ratio and Log-Normal Central Limit Theorems for Quantile Contribution

Bivariate central limit theorem for $(U_n(p), Z_n)$, Katz ratio and log-normal central limit
theorems for the sample quantile contribution $\Lambda_n(p) = U_n(p) / Z_n$, joint
intended-domain non-vacuity verification on $\mathrm{Pareto}(1, 3)$, and an explicit
$\mathrm{Uniform}(0, 1)$ counterexample to Remark 6.5 `(6.12)` for Hamidreza Maleki Almani,
*Insights into Tail-Based and Order Statistics* (`arXiv:2511.04784`), proved in Lean with standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.04784».katzLogVariance`,
  `Papers.«arxiv-2511.04784».populationKatzLogVariance`,
  `Papers.«arxiv-2511.04784».tendstoInDistribution_bivariate_orderStatTailMean_sampleMean`,
  `Papers.«arxiv-2511.04784».tendstoInDistribution_sqrt_mul_quantileContribution_sub`,
  `Papers.«arxiv-2511.04784».tendstoInDistribution_sqrt_mul_log_quantileContribution_sub`,
  `Papers.«arxiv-2511.04784».map_mul_logNormalMeasure_eq_logNormalMeasure`,
  `Papers.«arxiv-2511.04784».tendstoInDistribution_sqrt_mul_log_quantileContribution_sub_logNormal`,
  `Papers.«arxiv-2511.04784».remark_6_5_logNormal_limit`: bivariate CLT, Katz ratio and
  log-normal central limit theorems, scale-equivariance of `logNormalMeasure`, and repaired
  Remark 6.5 log-normal convergence.
* `Papers.«arxiv-2511.04784».paretoMeasure_one_three_joint_asymptotic_witness`: joint verification
  of strong consistency, numerator CLT, and ratio / log-ratio CLTs on $\mathrm{Pareto}(1, 3)$ at
  $p = 1/2$.
* `Papers.«arxiv-2511.04784».exists_uniform_remark_6_5_logVariance_ne_formula`: explicit
  counterexample on $\mathrm{Uniform}(0, 1)$ at $p = 1/2$ refuting the uncentered variance formula
  in Remark 6.5 display `(6.12)`.

## Source correspondence

From `Ptail.tex` (`arXiv:2511.04784`, Section 6
`\label{sect: Asymp.Dist.Lamb}`, lines 1068–1139):
* Proposition 6.4 (`\label{pro: logdist}`, lines 1068–1118):
  `tendstoInDistribution_bivariate_orderStatTailMean_sampleMean`,
  `tendstoInDistribution_sqrt_mul_quantileContribution_sub`,
  `tendstoInDistribution_sqrt_mul_log_quantileContribution_sub`, and
  `map_mul_logNormalMeasure_eq_logNormalMeasure`.
* Remark 6.5 (`\eqref{eq: LNdist}`, display `(6.12)`, lines 1120–1139): repaired in
  `tendstoInDistribution_sqrt_mul_log_quantileContribution_sub_logNormal` and
  `remark_6_5_logNormal_limit`, with counterexample
  `exists_uniform_remark_6_5_logVariance_ne_formula`.

## Formalization notes

In `arXiv:2511.04784`, Section 6, Remark 6.5 (`\eqref{eq: LNdist}`, display `(6.12)`, lines
1120–1139):
1. Display `(6.12)` propagates the uncentered variance $(b^+_{q_p})^2 + (b^-_{q_p})^2 + 2
   a^+_{q_p} a^-_{q_p} = \mathrm{tailVariance}\, \mu\, q_p$ from Theorem 5.1 and uncentered
   covariance $b^2_{q_p} - \tilde{a}_{q_p} a_{q_p} = a^{(2)}_{q_p} - \mu a_{q_p}$ from Lemma 6.1
   into `katzLogVariance`, omitting the Bahadur quantile-fluctuation terms in
   `centeredTailVariance` and `centeredTailCov`. On $\mathrm{Uniform}(0, 1)$ at $p = 1/2$,
   `exists_uniform_remark_6_5_logVariance_ne_formula` proves `populationKatzLogVariance μ (1/2) =
   2/27` while `(6.12)` evaluates to `8/27 ≠ 2/27`, and the limiting law is $\mathcal{N}(0, 2/27)$
   (resp. $\mathrm{LN}(0, 2/27)$) rather than $\mathcal{N}(0, 8/27)$ (resp. $\mathrm{LN}(0, 8/27)$).
2. Remark 6.5 also omits right-uniqueness `∀ ε > 0, p < cdf μ (μ.quantile p + ε)`, square
   integrability, continuity of `cdf μ` at $q_p$, and the positivity hypothesis $0 < a_{q_p} / \mu$
   (Proposition 6.4 similarly assumes only $\mu \ne 0$).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2511_04784

local instance instIsProbabilityMeasureParetoOneThree :
    IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 3) :=
  ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)

private lemma memLp_indicator_sub_of_memLp {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : MemLp id 2 μ) (q : ℝ) :
    MemLp ((Set.Ici q).indicator (fun t ↦ t - q)) 2 μ := by
  have heq : (Set.Ici q).indicator (fun t ↦ t - q) =
      (Set.Ici q).indicator id - (Set.Ici q).indicator (fun _ ↦ q) := by
    ext x; by_cases hx : q ≤ x <;> simp [hx]
  rw [heq]
  exact (MemLp.indicator measurableSet_Ici.nullMeasurableSet h2).sub
    (MemLp.indicator measurableSet_Ici.nullMeasurableSet (memLp_const q))

private lemma memLp_comp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 μ) {Y : Ω → ℝ} (hY : HasLaw Y μ P) :
    MemLp (fun ω ↦ f (Y ω)) 2 P := by
  have hm : MemLp f 2 (P.map Y) := by rw [hY.map_eq]; exact hf
  have hae : AEStronglyMeasurable f (P.map Y) := by rw [hY.map_eq]; exact hf.aestronglyMeasurable
  exact (memLp_map_measure_iff hae hY.aemeasurable).mp hm


/-! ### 4. Katz Ratio and Log-Normal Central Limit Theorems (Proposition 6.4 & Remark 6.5) -/

/-- Parametric Katz logarithmic variance $\tau_n^2 = \sigma^2 / \mu^2 + \sigma_n^2 / \mu_n^2 -
2 c_n / (\mu_n \mu)$ (Proposition 6.4, displays `(6.8)` and `(6.10)`). -/
def katzLogVariance (μ_n σ_n μ σ c_n : ℝ) : ℝ :=
  σ ^ 2 / μ ^ 2 + σ_n ^ 2 / μ_n ^ 2 - 2 * c_n / (μ_n * μ)
/-- Unfolding identity for `katzLogVariance`. -/
theorem katzLogVariance_def (μ_n σ_n μ σ c_n : ℝ) :
    katzLogVariance μ_n σ_n μ σ c_n =
      σ ^ 2 / μ ^ 2 + σ_n ^ 2 / μ_n ^ 2 - 2 * c_n / (μ_n * μ) := (rfl)
/-- Pointwise evaluation of `katzLogVariance`. -/
@[simp, grind =] theorem katzLogVariance_apply (μ_n σ_n μ σ c_n : ℝ) :
    katzLogVariance μ_n σ_n μ σ c_n =
      σ ^ 2 / μ ^ 2 + σ_n ^ 2 / μ_n ^ 2 - 2 * c_n / (μ_n * μ) := (rfl)

/-- Population Katz logarithmic variance at quantile level $p$ for measure $\mu$ on $\mathbb{R}$:
$\mathrm{Var}_\mu(X) / \mu_X^2 + \mathrm{centeredTailVariance}\, \mu\, q_p / a_{q_p}^2 -
2\,\mathrm{centeredTailCov}\, \mu\, q_p / (\mu_X a_{q_p})$. -/
def populationKatzLogVariance (μ : Measure ℝ) (p : ℝ) : ℝ :=
  let q_p := μ.quantile p
  let m := ∫ x, x ∂μ
  let a := tailMoment μ q_p
  ProbabilityTheory.variance id μ / m ^ 2 + centeredTailVariance μ q_p / a ^ 2 -
    2 * centeredTailCov μ q_p / (m * a)
/-- Unfolding identity for `populationKatzLogVariance`. -/
theorem populationKatzLogVariance_def (μ : Measure ℝ) (p : ℝ) :
    populationKatzLogVariance μ p =
      let q_p := μ.quantile p
      let m := ∫ x, x ∂μ
      let a := tailMoment μ q_p
      ProbabilityTheory.variance id μ / m ^ 2 + centeredTailVariance μ q_p / a ^ 2 -
        2 * centeredTailCov μ q_p / (m * a) := (rfl)
/-- Pointwise evaluation of `populationKatzLogVariance`. -/
@[simp, grind =] theorem populationKatzLogVariance_apply (μ : Measure ℝ) (p : ℝ) :
    populationKatzLogVariance μ p =
      let q_p := μ.quantile p
      let m := ∫ x, x ∂μ
      let a := tailMoment μ q_p
      ProbabilityTheory.variance id μ / m ^ 2 + centeredTailVariance μ q_p / a ^ 2 -
        2 * centeredTailCov μ q_p / (m * a) := (rfl)

/-- Identification of `populationKatzLogVariance μ p` with `katzLogVariance` evaluated at the
population parameters. -/
theorem populationKatzLogVariance_eq_katzLogVariance (μ : Measure ℝ) (p : ℝ) :
    populationKatzLogVariance μ p =
      katzLogVariance (tailMoment μ (μ.quantile p)) √(centeredTailVariance μ (μ.quantile p))
        (∫ x, x ∂μ) √(ProbabilityTheory.variance id μ) (centeredTailCov μ (μ.quantile p)) := by
  rw [populationKatzLogVariance_apply, katzLogVariance_apply]; dsimp only
  have hvU : 0 ≤ centeredTailVariance μ (μ.quantile p) := by
    rw [centeredTailVariance_apply]; exact ProbabilityTheory.variance_nonneg _ _
  rw [Real.sq_sqrt hvU, Real.sq_sqrt (ProbabilityTheory.variance_nonneg _ _)]
  ring

/-- Algebraic variance identity linking the ratio-CLT asymptotic variance to
`katzLogVariance`. -/
theorem ratio_clt_variance_eq_mul_katzLogVariance {a m v_U v_Z c : ℝ}
    (ha : a ≠ 0) (hm : m ≠ 0) :
    v_U / m ^ 2 + a ^ 2 * v_Z / m ^ 4 - 2 * a * c / m ^ 3 =
      (a / m) ^ 2 * (v_Z / m ^ 2 + v_U / a ^ 2 - 2 * c / (m * a)) := by
  field_simp [ha, hm]; ring

/-- Nonnegativity of `populationKatzLogVariance μ p` whenever `MemLp id 2 μ`,
`tailMoment μ (μ.quantile p) ≠ 0`, and `∫ x, x ∂μ ≠ 0`. -/
theorem populationKatzLogVariance_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (p : ℝ) (ha : tailMoment μ (μ.quantile p) ≠ 0)
    (hm : ∫ x, x ∂μ ≠ 0) :
    0 ≤ populationKatzLogVariance μ p := by
  let q_p : ℝ := μ.quantile p
  let a : ℝ := tailMoment μ q_p
  let m : ℝ := ∫ x, x ∂μ
  let w : ℝ → ℝ := (Set.Ici q_p).indicator (fun t ↦ t - q_p)
  have hw_lp : MemLp w 2 μ := memLp_indicator_sub_of_memLp h2 q_p
  have hvar : ProbabilityTheory.variance ((a⁻¹ • w) + ((-m⁻¹) • (id : ℝ → ℝ))) μ =
      populationKatzLogVariance μ p := by
    rw [ProbabilityTheory.variance_add (hw_lp.const_smul a⁻¹) (h2.const_smul (-m⁻¹)),
      ProbabilityTheory.variance_smul, ProbabilityTheory.variance_smul,
      ProbabilityTheory.covariance_smul_left, ProbabilityTheory.covariance_smul_right,
      populationKatzLogVariance_apply]
    dsimp only [a, m, q_p]
    rw [← centeredTailVariance_apply, ← centeredTailCov_apply]
    field_simp [ha, hm]; ring
  rw [← hvar]; exact ProbabilityTheory.variance_nonneg _ μ

private lemma posSemidef_tailCovMatrix {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (q : ℝ) :
    (!![centeredTailVariance μ q, centeredTailCov μ q;
        centeredTailCov μ q, ProbabilityTheory.variance id μ] :
      Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  let w : ℝ → ℝ := (Set.Ici q).indicator (fun t ↦ t - q)
  have hw_meas : Measurable w := (measurable_id.sub_const q).indicator measurableSet_Ici
  have hw_lp : MemLp w 2 μ := memLp_indicator_sub_of_memLp h2 q
  let V₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![w x, x]
  have hV₀_lp : MemLp V₀ 2 μ := by
    refine (hw_lp.norm.add h2.norm).mono'
      (((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp
        (measurable_pi_iff.mpr fun i ↦ by
          fin_cases i
          · exact hw_meas
          · exact measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply, Real.norm_eq_abs, id_eq]
    rw [EuclideanSpace.norm_eq]
    simp only [V₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg (w x), abs_nonneg x, sq_abs (w x), sq_abs x]
  have hS_eq : TauCeti.covMatrix (μ.map V₀) =
      !![centeredTailVariance μ q, centeredTailCov μ q;
         centeredTailCov μ q, ProbabilityTheory.variance id μ] := by
    ext i j; rw [ProbabilityTheory.covMatrix_map_apply hV₀_lp i j]
    fin_cases i <;> fin_cases j
    · change cov[w, w; μ] = centeredTailVariance μ q
      rw [ProbabilityTheory.covariance_self hw_meas.aemeasurable, ← centeredTailVariance_apply]
    · change cov[w, id; μ] = centeredTailCov μ q
      rw [← centeredTailCov_apply]
    · change cov[id, w; μ] = centeredTailCov μ q
      rw [ProbabilityTheory.covariance_comm, ← centeredTailCov_apply]
    · change cov[id, id; μ] = ProbabilityTheory.variance id μ
      rw [ProbabilityTheory.covariance_self aemeasurable_id]
  exact hS_eq ▸ ProbabilityTheory.posSemidef_covMatrix_map hV₀_lp

/-- Nonnegativity of the delta-method asymptotic variance of `quantileContribution p` whenever
`MemLp id 2 μ` and `∫ x, x ∂μ ≠ 0`. -/
theorem ratio_clt_variance_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (p : ℝ) (hmean : ∫ x, x ∂μ ≠ 0) :
    let q_p := μ.quantile p
    let a := tailMoment μ q_p
    let m := ∫ x, x ∂μ
    0 ≤ centeredTailVariance μ q_p / m ^ 2 +
      a ^ 2 * ProbabilityTheory.variance id μ / m ^ 4 -
      2 * a * centeredTailCov μ q_p / m ^ 3 := by
  dsimp only
  let q_p := μ.quantile p
  let a := tailMoment μ q_p
  let m := ∫ x, x ∂μ
  have hm : m ≠ 0 := hmean
  let grad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / m, -a / m ^ 2]
  have hquad : grad.ofLp ⬝ᵥ
      (!![centeredTailVariance μ q_p, centeredTailCov μ q_p;
          centeredTailCov μ q_p, ProbabilityTheory.variance id μ]).mulVec grad.ofLp =
      centeredTailVariance μ q_p / m ^ 2 +
        a ^ 2 * ProbabilityTheory.variance id μ / m ^ 4 -
        2 * a * centeredTailCov μ q_p / m ^ 3 := by
    simp only [grad, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hm]; ring
  rw [← hquad]
  exact (posSemidef_tailCovMatrix h2 q_p).dotProduct_mulVec_nonneg grad.ofLp

/-- Joint 2-dimensional central limit theorem for `(orderStatTailMean p X, sampleMean X)` toward
`multivariateGaussian 0 S(p)` with covariance matrix
`S(p) = !![centeredTailVariance μ q_p, centeredTailCov μ q_p; centeredTailCov μ q_p, Var[id; μ]]`.
-/
theorem tendstoInDistribution_bivariate_orderStatTailMean_sampleMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h2 : MemLp id 2 μ)
    (hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p))
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    let q_p := μ.quantile p
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      !![centeredTailVariance μ q_p, centeredTailCov μ q_p;
         centeredTailCov μ q_p, ProbabilityTheory.variance id μ]
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) • (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![orderStatTailMean p (fun i : Fin n ↦ X i ω) - tailMoment μ q_p,
            ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω) - ∫ x, x ∂μ])
      Filter.atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ ↦ P) (ProbabilityTheory.multivariateGaussian 0 S) := by
  dsimp only
  let q_p : ℝ := μ.quantile p
  let a : ℝ := tailMoment μ q_p
  let m : ℝ := ∫ x, x ∂μ
  let w : ℝ → ℝ := (Set.Ici q_p).indicator (fun t ↦ t - q_p)
  have hw_meas : Measurable w := (measurable_id.sub_const q_p).indicator measurableSet_Ici
  have hw_lp : MemLp w 2 μ := memLp_indicator_sub_of_memLp h2 q_p
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    !![centeredTailVariance μ q_p, centeredTailCov μ q_p;
       centeredTailCov μ q_p, ProbabilityTheory.variance id μ]
  let _ : IsProbabilityMeasure (ProbabilityTheory.multivariateGaussian 0 S) := inferInstance
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ WithLp.toLp 2 ![w (X k ω), X k ω]
  have hV_meas : Measurable (fun x : ℝ ↦ (WithLp.toLp 2 ![w x, x] : EuclideanSpace ℝ (Fin 2))) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact hw_meas
        · exact measurable_id)
  have hV_indep : iIndepFun V P := hindep.comp _ fun _ ↦ hV_meas
  have hV_ident (k : ℕ) : IdentDistrib (V k) (V 0) P P :=
    ((hlaw k).identDistrib (hlaw 0)).comp hV_meas
  have hX0_lp : MemLp (X 0) 2 P := memLp_comp_of_hasLaw h2 (hlaw 0)
  have hW0_lp : MemLp (fun ω ↦ w (X 0 ω)) 2 P := memLp_comp_of_hasLaw hw_lp (hlaw 0)
  have hV0_lp : MemLp (V 0) 2 P := by
    refine (hW0_lp.norm.add hX0_lp.norm).mono'
      (hV_meas.comp_aemeasurable (hlaw 0).aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply, Real.norm_eq_abs]
    rw [EuclideanSpace.norm_eq]
    simp only [V, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg (w (X 0 ω)), abs_nonneg (X 0 ω), sq_abs (w (X 0 ω)), sq_abs (X 0 ω)]
  have hcov_mat : TauCeti.covMatrix (P.map (V 0)) = S := by
    ext i j; rw [ProbabilityTheory.covMatrix_map_apply hV0_lp i j]
    fin_cases i <;> fin_cases j
    · change cov[fun ω ↦ w (X 0 ω), fun ω ↦ w (X 0 ω); P] = centeredTailVariance μ q_p
      have hw_var : centeredTailVariance μ q_p = cov[w, w; μ] := by
        rw [centeredTailVariance_apply, ProbabilityTheory.covariance_self hw_meas.aemeasurable]
      rw [hw_var, ← (hlaw 0).map_eq,
        covariance_map_fun hw_meas.aestronglyMeasurable hw_meas.aestronglyMeasurable
          (hlaw 0).aemeasurable]
    · change cov[fun ω ↦ w (X 0 ω), fun ω ↦ X 0 ω; P] = centeredTailCov μ q_p
      have hw_cov : centeredTailCov μ q_p = cov[w, id; μ] := centeredTailCov_apply μ q_p
      rw [hw_cov, ← (hlaw 0).map_eq,
        covariance_map_fun hw_meas.aestronglyMeasurable aestronglyMeasurable_id
          (hlaw 0).aemeasurable]; rfl
    · change cov[fun ω ↦ X 0 ω, fun ω ↦ w (X 0 ω); P] = centeredTailCov μ q_p
      have hw_cov : centeredTailCov μ q_p = cov[w, id; μ] := centeredTailCov_apply μ q_p
      rw [ProbabilityTheory.covariance_comm, hw_cov, ← (hlaw 0).map_eq,
        covariance_map_fun hw_meas.aestronglyMeasurable aestronglyMeasurable_id
          (hlaw 0).aemeasurable]; rfl
    · change cov[fun ω ↦ X 0 ω, fun ω ↦ X 0 ω; P] = ProbabilityTheory.variance id μ
      rw [← ProbabilityTheory.covariance_self aemeasurable_id, ← (hlaw 0).map_eq,
        covariance_map_fun aestronglyMeasurable_id aestronglyMeasurable_id
          (hlaw 0).aemeasurable]; rfl
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hV_indep hV_ident hV0_lp
    (hcov_mat ▸ HasLaw.id (μ := ProbabilityTheory.multivariateGaussian 0 S))
  rw [hcov_mat] at hclt
  have hmean_V0 : ∫ ω', V 0 ω' ∂P = WithLp.toLp 2 ![∫ ω', w (X 0 ω') ∂P, m] := by
    ext i; fin_cases i
    · change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (∫ ω', V 0 ω' ∂P) =
        ∫ ω', w (X 0 ω') ∂P
      rw [← (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_comm
        (hV0_lp.integrable one_le_two)]; rfl
    · change (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (∫ ω', V 0 ω' ∂P) = m
      rw [← (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integral_comp_comm
        (hV0_lp.integrable one_le_two)]
      exact (hlaw 0).integral_comp (h2.integrable one_le_two).aestronglyMeasurable
  let Y_vec : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    √(n : ℝ) • (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![orderStatTailMean p (fun i : Fin n ↦ X i ω) - a,
        ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω) - m]
  have hY_meas (n : ℕ) : AEMeasurable (Y_vec n) P := by
    have h1 : AEMeasurable (fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω) - a) P :=
      ((measurable_orderStatTailMean p).comp_aemeasurable
        (AEMeasurable.of_eval fun i : Fin n ↦ (hlaw i).aemeasurable)).sub_const a
    have h2m : AEMeasurable
        (fun ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω) - m) P := by
      simp_rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
      exact ((Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
        (hlaw (i : ℕ)).aemeasurable).div_const _).sub_const m
    exact (measurable_const_smul (√(n : ℝ))).comp_aemeasurable
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun i ↦ by
          fin_cases i
          · exact h1
          · exact h2m))
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hclt hY_meas fun ε hε ↦ ?_
  have hbah := tendsto_measureReal_abs_sqrt_mul_orderStatTailMean_sub_centeredSum_ge
    hp h2 hcont huniq hindep hlaw hε
  refine hbah.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  congr 1; ext ω; simp only [mem_ofPred_eq]
  have hsum_V : ∀ (s : Finset (Fin n)),
      (∑ i ∈ s, V (i : ℕ) ω) = WithLp.toLp 2 ![∑ i ∈ s, w (X (i : ℕ) ω), ∑ i ∈ s, X (i : ℕ) ω] := by
    intro s; induction s using Finset.induction with
    | empty => ext i; fin_cases i <;> rfl
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, Finset.sum_insert hb, ih]
      ext i; fin_cases i <;> rfl
  have hsum_range : (∑ k ∈ Finset.range n, V k ω) =
      WithLp.toLp 2 ![∑ i : Fin n, w (X (i : ℕ) ω), ∑ i : Fin n, X (i : ℕ) ω] := by
    rw [← Fin.sum_univ_eq_sum_range]; exact hsum_V Finset.univ
  have hcoord1 : (Y_vec n ω).ofLp 1 =
      ((√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P)).ofLp 1 := by
    have hL : (Y_vec n ω).ofLp 1 =
        √(n : ℝ) * (ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω) - m) := rfl
    have hR : ((√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P)).ofLp 1 =
        (√(n : ℝ))⁻¹ * ((∑ i : Fin n, X (i : ℕ) ω) - (n : ℝ) * m) := by
      rw [hsum_range, hmean_V0]; rfl
    rw [hL, hR, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; rw [Real.sq_sqrt hn_pos.le]
  have hcoord0 : (Y_vec n ω).ofLp 0 -
      ((√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P)).ofLp 0 =
      √(n : ℝ) * (orderStatTailMean p (fun i : Fin n ↦ X i ω) - a) -
        (√(n : ℝ))⁻¹ * ∑ i : Fin n, (w (X i ω) - ∫ ω', w (X 0 ω') ∂P) := by
    have hL : (Y_vec n ω).ofLp 0 =
        √(n : ℝ) * (orderStatTailMean p (fun i : Fin n ↦ X i ω) - a) := rfl
    have hR : ((√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P)).ofLp 0 =
        (√(n : ℝ))⁻¹ * ((∑ i : Fin n, w (X (i : ℕ) ω)) - (n : ℝ) * ∫ ω', w (X 0 ω') ∂P) := by
      rw [hsum_range, hmean_V0]; rfl
    rw [hL, hR, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  change ε ≤ |√(n : ℝ) * (orderStatTailMean p (fun i : Fin n ↦ X i ω) - a) -
      (√(n : ℝ))⁻¹ * ∑ i : Fin n, (w (X i ω) - ∫ ω', w (X 0 ω') ∂P)| ↔
    ε ≤ dist (Y_vec n ω)
      ((√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P))
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply,
    hcoord1, sub_self]
  simp only [norm_zero, sq, zero_mul, add_zero, Real.norm_eq_abs, hcoord0,
    Real.sqrt_mul_self (abs_nonneg _)]

/-- General ratio-of-means delta-method central limit theorem for `quantileContribution p`
(without requiring `tailMoment μ (μ.quantile p) ≠ 0`): when `∫ x, x ∂μ ≠ 0`,
$\sqrt{n} (\Lambda_n(p) - a_{q_p} / \mu_X)$ converges in distribution to a centered normal law
with variance $\mathrm{Var}_U / \mu_X^2 + a_{q_p}^2 \mathrm{Var}_Z / \mu_X^4 - 2 a_{q_p}
\mathrm{Cov}_{U,Z} / \mu_X^3$. -/
theorem tendstoInDistribution_sqrt_mul_quantileContribution_sub_general
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h2 : MemLp id 2 μ)
    (hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p))
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    (hmean : ∫ x, x ∂μ ≠ 0)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    let q_p := μ.quantile p
    let a := tailMoment μ q_p
    let m := ∫ x, x ∂μ
    let v_ratio : ℝ≥0 := ⟨centeredTailVariance μ q_p / m ^ 2 +
      a ^ 2 * ProbabilityTheory.variance id μ / m ^ 4 -
      2 * a * centeredTailCov μ q_p / m ^ 3, ratio_clt_variance_nonneg h2 p hmean⟩
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (quantileContribution p (fun i : Fin n ↦ X i ω) - a / m))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (ProbabilityTheory.gaussianReal 0 v_ratio) := by
  dsimp only
  let q_p : ℝ := μ.quantile p
  let a : ℝ := tailMoment μ q_p
  let m : ℝ := ∫ x, x ∂μ
  let v_ratio : ℝ≥0 := ⟨centeredTailVariance μ q_p / m ^ 2 +
    a ^ 2 * ProbabilityTheory.variance id μ / m ^ 4 -
    2 * a * centeredTailCov μ q_p / m ^ 3,
    ratio_clt_variance_nonneg h2 p hmean⟩
  let _ : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 v_ratio) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v_ratio
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    !![centeredTailVariance μ q_p, centeredTailCov μ q_p;
       centeredTailCov μ q_p, ProbabilityTheory.variance id μ]
  have hS_psd : S.PosSemidef := posSemidef_tailCovMatrix h2 q_p
  let Y_est : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![orderStatTailMean p (fun i : Fin n ↦ X i ω),
        ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω)]
  let θ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, m]
  let grad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / m, -a / m ^ 2]
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 0 / v 1
  have hY_scale : (fun (n : ℕ) ω ↦ √(n : ℝ) • (Y_est n ω - θ)) =
      fun (n : ℕ) ω ↦ √(n : ℝ) • (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![orderStatTailMean p (fun i : Fin n ↦ X i ω) - a,
          ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω) - m] := by
    ext n ω i; fin_cases i <;> rfl
  have hYZ := tendstoInDistribution_bivariate_orderStatTailMean_sampleMean
    hp h2 hcont huniq hindep hlaw
  dsimp only at hYZ
  rw [← hY_scale] at hYZ
  have hg_fderiv : HasFDerivAt g (innerSL ℝ grad) θ := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hp0 : HasFDerivAt p0 p0 θ := p0.hasFDerivAt
    have hp1 : HasFDerivAt p1 p1 θ := p1.hasFDerivAt
    have hinv : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (p1 v)⁻¹)
        (-(m ^ 2)⁻¹ • p1) θ :=
      (hasDerivAt_inv hmean).comp_hasFDerivAt θ hp1
    refine (hp0.mul hinv).congr_fderiv ?_
    ext h
    have hp0h : p0 h = h 0 := rfl
    have hp1h : p1 h = h 1 := rfl
    have hp0t : p0 θ = a := rfl
    have hp1t : p1 θ = m := rfl
    simp only [add_apply, smul_apply, hp0h, hp1h, hp0t, hp1t, smul_eq_mul, innerSL_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, grad,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hmean]; ring
  have hg_meas : Measurable g :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.div
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable
  have hgY_meas (n : ℕ) : AEMeasurable (fun ω ↦ g (Y_est n ω)) P := by
    have h1 : AEMeasurable (fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω)) P :=
      (measurable_orderStatTailMean p).comp_aemeasurable
        (AEMeasurable.of_eval fun i : Fin n ↦ (hlaw i).aemeasurable)
    have h2m : AEMeasurable (fun ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω)) P := by
      simp_rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
      exact (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
        (hlaw (i : ℕ)).aemeasurable).div_const _
    exact hg_meas.comp_aemeasurable
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun i ↦ by
          fin_cases i
          · exact h1
          · exact h2m))
  have hr_top : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let v_grad : ℝ≥0 :=
    ⟨grad.ofLp ⬝ᵥ S.mulVec grad.ofLp, hS_psd.dotProduct_mulVec_nonneg grad.ofLp⟩
  let _ : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 v_grad) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v_grad
  have hdelta := ProbabilityTheory.tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    (P := fun _ ↦ P) (P' := ProbabilityTheory.multivariateGaussian 0 S)
    (P'' := ProbabilityTheory.gaussianReal 0 v_grad)
    (Y := Y_est) (W := id)
    hS_psd hr_top hYZ HasLaw.id hgY_meas hg_fderiv HasLaw.id
  have hv_eq : v_grad = v_ratio := by
    ext
    simp only [v_grad, v_ratio, grad, S, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hmean]; ring
  have hdelta' : MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (g (Y_est n ω) - g θ))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (ProbabilityTheory.gaussianReal 0 v_ratio) := by
    convert hdelta using 3
    exact hv_eq.symm
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hdelta'
    (fun n ↦ (((measurable_quantileContribution p).comp_aemeasurable
      (AEMeasurable.of_eval fun i : Fin n ↦ (hlaw i).aemeasurable)).sub_const _).const_mul _)
    fun ε hε ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  let _ : NeZero n := ⟨by omega⟩
  symm; rw [measureReal_eq_zero_iff]
  have hemp : {ω : Ω | ε ≤
      dist (√(n : ℝ) * (quantileContribution p (fun i : Fin n ↦ X i ω) - a / m))
        (√(n : ℝ) * (g (Y_est n ω) - g θ))} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have h1 : quantileContribution p (fun i : Fin n ↦ X i ω) = g (Y_est n ω) :=
      quantileContribution_eq_orderStatTailMean_div_sampleMean p _
    rw [h1, show a / m = g θ from rfl, dist_self]; exact hε
  rw [hemp, measure_empty]

/-- **Katz (1978) ratio central limit theorem for sample quantile contribution** (Proposition 6.4):
when `∫ x, x ∂μ ≠ 0` and `tailMoment μ (μ.quantile p) ≠ 0`,
$\sqrt{n} (\Lambda_n(p) - a_{q_p} / \mu_X)$ converges in distribution to
$\mathcal{N}(0, (a_{q_p} / \mu_X)^2 \, \mathrm{populationKatzLogVariance}\, \mu\, p)$. -/
theorem tendstoInDistribution_sqrt_mul_quantileContribution_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h2 : MemLp id 2 μ)
    (hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p))
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    (ha : tailMoment μ (μ.quantile p) ≠ 0) (hmean : ∫ x, x ∂μ ≠ 0)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    let q_p := μ.quantile p
    let r := tailMoment μ q_p / ∫ x, x ∂μ
    let v_nn : ℝ≥0 := ⟨r ^ 2 * populationKatzLogVariance μ p,
      mul_nonneg (sq_nonneg r) (populationKatzLogVariance_nonneg h2 p ha hmean)⟩
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (quantileContribution p (fun i : Fin n ↦ X i ω) - r))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (ProbabilityTheory.gaussianReal 0 v_nn) := by
  dsimp only
  have hgen := tendstoInDistribution_sqrt_mul_quantileContribution_sub_general
    hp h2 hcont huniq hmean hindep hlaw
  dsimp only at hgen
  have hv_eq : (⟨centeredTailVariance μ (μ.quantile p) / (∫ x, x ∂μ) ^ 2 +
      tailMoment μ (μ.quantile p) ^ 2 * ProbabilityTheory.variance id μ / (∫ x, x ∂μ) ^ 4 -
      2 * tailMoment μ (μ.quantile p) * centeredTailCov μ (μ.quantile p) / (∫ x, x ∂μ) ^ 3,
      ratio_clt_variance_nonneg h2 p hmean⟩ : ℝ≥0) =
      ⟨(tailMoment μ (μ.quantile p) / ∫ x, x ∂μ) ^ 2 * populationKatzLogVariance μ p,
        mul_nonneg (sq_nonneg _) (populationKatzLogVariance_nonneg h2 p ha hmean)⟩ := by
    ext; dsimp only; rw [populationKatzLogVariance_apply]
    exact ratio_clt_variance_eq_mul_katzLogVariance ha hmean
  convert hgen using 3
  congr 1
  exact hv_eq.symm

/-- Nonnegativity of `populationKatzLogVariance μ p` whenever `MemLp id 2 μ` and
`0 < tailMoment μ (μ.quantile p) / ∫ x, x ∂μ`. -/
theorem populationKatzLogVariance_nonneg_of_div_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (p : ℝ) (hr_pos : 0 < tailMoment μ (μ.quantile p) / ∫ x, x ∂μ) :
    0 ≤ populationKatzLogVariance μ p :=
  populationKatzLogVariance_nonneg h2 p
    (fun h ↦ by rw [h, zero_div] at hr_pos; exact lt_irrefl 0 hr_pos)
    (fun h ↦ by rw [h, div_zero] at hr_pos; exact lt_irrefl 0 hr_pos)

/-- **Katz logarithmic central limit theorem for sample quantile contribution** (Proposition 6.4,
displays `(6.8)` and `(6.10)` `\eqref{eq: Tlogapprox}`): when $0 < a_{q_p} / \mu_X$,
$\sqrt{n} (\log |\Lambda_n(p)| - \log(a_{q_p} / \mu_X))$ converges in distribution to
$\mathcal{N}(0, \mathrm{populationKatzLogVariance}\, \mu\, p)$. -/
theorem tendstoInDistribution_sqrt_mul_log_quantileContribution_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h2 : MemLp id 2 μ)
    (hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p))
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    (hr_pos : 0 < tailMoment μ (μ.quantile p) / ∫ x, x ∂μ)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    let q_p := μ.quantile p
    let r := tailMoment μ q_p / ∫ x, x ∂μ
    let v_nn : ℝ≥0 :=
      ⟨populationKatzLogVariance μ p, populationKatzLogVariance_nonneg_of_div_pos h2 p hr_pos⟩
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (Real.log |quantileContribution p (fun i : Fin n ↦ X i ω)| - Real.log r))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (ProbabilityTheory.gaussianReal 0 v_nn) := by
  dsimp only
  let q_p : ℝ := μ.quantile p
  let r : ℝ := tailMoment μ q_p / ∫ x, x ∂μ
  have ha : tailMoment μ q_p ≠ 0 := fun h ↦ by
    dsimp [q_p] at h; rw [h, zero_div] at hr_pos; exact lt_irrefl 0 hr_pos
  have hm : ∫ x, x ∂μ ≠ 0 := fun h ↦ by
    rw [h, div_zero] at hr_pos; exact lt_irrefl 0 hr_pos
  let _ : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0
      ⟨populationKatzLogVariance μ p, populationKatzLogVariance_nonneg h2 p ha hm⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  let _ : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0
      ⟨r ^ 2 * populationKatzLogVariance μ p,
        mul_nonneg (sq_nonneg r) (populationKatzLogVariance_nonneg h2 p ha hm)⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  have hratio := tendstoInDistribution_sqrt_mul_quantileContribution_sub
    hp h2 hcont huniq ha hm hindep hlaw
  dsimp only at hratio
  let g : ℝ → ℝ := fun x ↦ Real.log |x|
  let g' : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ r⁻¹
  have hg_fderiv : HasFDerivAt g g' r := by
    have h1 : HasDerivAt g r⁻¹ r := by
      refine (Real.hasDerivAt_log hr_pos.ne').congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr_pos] with x hx
      simp [g]
    exact h1.hasFDerivAt
  have hg_meas : Measurable g := Real.measurable_log.comp continuous_abs.measurable
  have hY_meas (n : ℕ) :
      AEMeasurable (fun ω ↦ quantileContribution p (fun i : Fin n ↦ X i ω)) P :=
    (measurable_quantileContribution p).comp_aemeasurable
      (AEMeasurable.of_eval fun i : Fin n ↦ (hlaw i).aemeasurable)
  have hr_top : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdelta := MeasureTheory.TendstoInDistribution.smul_sub_of_measurable_of_hasFDerivAt
    (Y := fun (n : ℕ) ω ↦ quantileContribution p (fun i : Fin n ↦ X i ω))
    (θ := r) (g := g) (g' := g') hratio hr_top hY_meas hg_meas hg_fderiv
  have hg_r : g r = Real.log r := by simp [g]
  rw [hg_r] at hdelta
  have hlim_law : ProbabilityTheory.HasLaw (fun z : ℝ ↦ g' z)
      (ProbabilityTheory.gaussianReal 0
        ⟨populationKatzLogVariance μ p, populationKatzLogVariance_nonneg h2 p ha hm⟩)
      (ProbabilityTheory.gaussianReal 0
        ⟨r ^ 2 * populationKatzLogVariance μ p,
          mul_nonneg (sq_nonneg r) (populationKatzLogVariance_nonneg h2 p ha hm)⟩) := by
    have hmul := ProbabilityTheory.gaussianReal_div_const (HasLaw.id (μ :=
      ProbabilityTheory.gaussianReal 0
        ⟨r ^ 2 * populationKatzLogVariance μ p,
          mul_nonneg (sq_nonneg r) (populationKatzLogVariance_nonneg h2 p ha hm)⟩)) r
    have hfn : (fun z : ℝ ↦ g' z) = fun z : ℝ ↦ z / r := by
      ext z; simp [g', div_eq_mul_inv]
    have hmeas_eq :
        ProbabilityTheory.gaussianReal 0
          ⟨populationKatzLogVariance μ p, populationKatzLogVariance_nonneg h2 p ha hm⟩ =
        ProbabilityTheory.gaussianReal (0 / r)
          (⟨r ^ 2 * populationKatzLogVariance μ p,
            mul_nonneg (sq_nonneg r) (populationKatzLogVariance_nonneg h2 p ha hm)⟩ /
            ⟨r ^ 2, sq_nonneg r⟩) := by
      congr 1
      · exact (zero_div r).symm
      · apply NNReal.eq
        change populationKatzLogVariance μ p = r ^ 2 * populationKatzLogVariance μ p / r ^ 2
        exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 hr_pos.ne')).symm
    rw [hfn, hmeas_eq]
    exact hmul
  refine ⟨hdelta.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hmap_eq : (⟨(ProbabilityTheory.gaussianReal 0
      ⟨r ^ 2 * populationKatzLogVariance μ p,
        mul_nonneg (sq_nonneg r) (populationKatzLogVariance_nonneg h2 p ha hm)⟩).map g',
      inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(ProbabilityTheory.gaussianReal 0
        ⟨populationKatzLogVariance μ p, populationKatzLogVariance_nonneg h2 p ha hm⟩).map id,
        inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlim_law.map_eq.trans Measure.map_id.symm)
  exact hmap_eq ▸ hdelta.tendsto

/-- Multiplicative scale-equivariance of `TauCeti.Probability.logNormalMeasure` (connecting
Proposition 6.4 `\eqref{eq: logdist}` and Remark 6.5 `\eqref{eq: LNdist}`): for $r > 0$,
scaling $\mathrm{LN}(0, v)$ by $r$ yields $\mathrm{LN}(\log r, v)$. -/
theorem map_mul_logNormalMeasure_eq_logNormalMeasure {r : ℝ} (hr : 0 < r) (v : ℝ≥0) :
    (TauCeti.Probability.logNormalMeasure 0 v).map (fun y ↦ r * y) =
      TauCeti.Probability.logNormalMeasure (Real.log r) v := by
  rw [TauCeti.Probability.logNormalMeasure_map_exp, TauCeti.Probability.logNormalMeasure_map_exp,
    Measure.map_map (measurable_const_mul r) Real.measurable_exp]
  have hcomp : ((fun y : ℝ ↦ r * y) ∘ Real.exp) = Real.exp ∘ (fun x : ℝ ↦ Real.log r + x) := by
    ext x; simp [Real.exp_add, Real.exp_log hr]
  rw [hcomp, ← Measure.map_map Real.measurable_exp (measurable_const_add (Real.log r)),
    ProbabilityTheory.gaussianReal_map_const_add, zero_add]

/-- **Repaired Remark 6.5 log-normal central limit theorem** (`\eqref{eq: LNdist}`): when
$r = a_{q_p} / \mu_X > 0$, $\exp\bigl(\sqrt{n} \log |\Lambda_n(p) / r|\bigr)$ converges in
distribution to $\mathrm{LN}(0, \mathrm{populationKatzLogVariance}\, \mu\, p)$ and
$r \exp\bigl(\sqrt{n} \log |\Lambda_n(p) / r|\bigr)$ converges in distribution to
$\mathrm{LN}(\log r, \mathrm{populationKatzLogVariance}\, \mu\, p)$. -/
theorem tendstoInDistribution_sqrt_mul_log_quantileContribution_sub_logNormal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h2 : MemLp id 2 μ)
    (hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p))
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    (hr_pos : 0 < tailMoment μ (μ.quantile p) / ∫ x, x ∂μ)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    let q_p := μ.quantile p
    let r := tailMoment μ q_p / ∫ x, x ∂μ
    let v_nn : ℝ≥0 :=
      ⟨populationKatzLogVariance μ p, populationKatzLogVariance_nonneg_of_div_pos h2 p hr_pos⟩
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.exp (√(n : ℝ) *
        Real.log |quantileContribution p (fun i : Fin n ↦ X i ω) / r|))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (TauCeti.Probability.logNormalMeasure 0 v_nn) ∧
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ r * Real.exp (√(n : ℝ) *
        Real.log |quantileContribution p (fun i : Fin n ↦ X i ω) / r|))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (TauCeti.Probability.logNormalMeasure (Real.log r) v_nn) := by
  dsimp only
  let q_p : ℝ := μ.quantile p
  let r : ℝ := tailMoment μ q_p / ∫ x, x ∂μ
  have hm : ∫ x, x ∂μ ≠ 0 := fun h ↦ by
    rw [h, div_zero] at hr_pos; exact lt_irrefl 0 hr_pos
  let v_nn : ℝ≥0 :=
    ⟨populationKatzLogVariance μ p, populationKatzLogVariance_nonneg_of_div_pos h2 p hr_pos⟩
  let _ : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 v_nn) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v_nn
  let _ : IsProbabilityMeasure (TauCeti.Probability.logNormalMeasure 0 v_nn) :=
    TauCeti.Probability.isProbabilityMeasure_logNormalMeasure 0 v_nn
  let _ : IsProbabilityMeasure (TauCeti.Probability.logNormalMeasure (Real.log r) v_nn) :=
    TauCeti.Probability.isProbabilityMeasure_logNormalMeasure (Real.log r) v_nn
  have hlog := tendstoInDistribution_sqrt_mul_log_quantileContribution_sub
    hp h2 hcont huniq hr_pos hindep hlaw
  dsimp only at hlog
  have hexp_sub : MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.exp (√(n : ℝ) *
        (Real.log |quantileContribution p (fun i : Fin n ↦ X i ω)| - Real.log r)))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (TauCeti.Probability.logNormalMeasure 0 v_nn) := by
    have hcomp := hlog.continuous_comp Real.continuous_exp
    refine ⟨hcomp.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hmap_eq : (⟨(ProbabilityTheory.gaussianReal 0 v_nn).map Real.exp, inferInstance⟩ :
        MeasureTheory.ProbabilityMeasure ℝ) =
        ⟨(TauCeti.Probability.logNormalMeasure 0 v_nn).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective
        ((TauCeti.Probability.logNormalMeasure_map_exp 0 v_nn).symm.trans Measure.map_id.symm)
    exact hmap_eq ▸ hcomp.tendsto
  let _ : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0
      ⟨centeredTailVariance μ (μ.quantile p) / (∫ x, x ∂μ) ^ 2 +
        tailMoment μ (μ.quantile p) ^ 2 * ProbabilityTheory.variance id μ / (∫ x, x ∂μ) ^ 4 -
        2 * tailMoment μ (μ.quantile p) * centeredTailCov μ (μ.quantile p) / (∫ x, x ∂μ) ^ 3,
        ratio_clt_variance_nonneg h2 p hm⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  have hratio_gen := tendstoInDistribution_sqrt_mul_quantileContribution_sub_general
    hp h2 hcont huniq hm hindep hlaw
  dsimp only at hratio_gen
  have hconc : Tendsto
      (fun n : ℕ ↦ P.real {ω | r ≤ ‖quantileContribution p (fun i : Fin n ↦ X i ω) - r‖})
      atTop (nhds 0) :=
    MeasureTheory.tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hratio_gen hr_pos
  have hY_meas (n : ℕ) : AEMeasurable
      (fun ω ↦ Real.exp (√(n : ℝ) *
        Real.log |quantileContribution p (fun i : Fin n ↦ X i ω) / r|)) P :=
    (Real.measurable_exp.comp ((measurable_const_mul _).comp
      (Real.measurable_log.comp (continuous_abs.measurable.comp
        ((measurable_quantileContribution p).div_const r))))).comp_aemeasurable
      (AEMeasurable.of_eval fun i : Fin n ↦ (hlaw i).aemeasurable)
  have hexp_div : MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.exp (√(n : ℝ) *
        Real.log |quantileContribution p (fun i : Fin n ↦ X i ω) / r|))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (TauCeti.Probability.logNormalMeasure 0 v_nn) := by
    refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hexp_sub hY_meas
      fun ε hε ↦ squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (Eventually.of_forall fun n ↦ measureReal_mono fun ω hω ↦ ?_) hconc
    simp only [mem_ofPred_eq] at hω ⊢
    by_cases hq0 : quantileContribution p (fun i : Fin n ↦ X i ω) = 0
    · rw [hq0, zero_sub, norm_neg, Real.norm_of_nonneg hr_pos.le]
    · exfalso
      have heq_log : Real.log |quantileContribution p (fun i : Fin n ↦ X i ω) / r| =
          Real.log |quantileContribution p (fun i : Fin n ↦ X i ω)| - Real.log r := by
        rw [abs_div, abs_of_pos hr_pos, Real.log_div (abs_ne_zero.mpr hq0) hr_pos.ne']
      rw [heq_log, dist_self] at hω
      exact not_le_of_gt hε hω
  refine ⟨hexp_div, ?_⟩
  have hscaled := hexp_div.continuous_comp (continuous_const_mul r)
  refine ⟨hscaled.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hmap_eq : (⟨(TauCeti.Probability.logNormalMeasure 0 v_nn).map (fun y ↦ r * y),
      inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(TauCeti.Probability.logNormalMeasure (Real.log r) v_nn).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective
      ((map_mul_logNormalMeasure_eq_logNormalMeasure hr_pos v_nn).trans Measure.map_id.symm)
  exact hmap_eq ▸ hscaled.tendsto

/-- Combined summary theorem for repaired Remark 6.5 (`\eqref{eq: LNdist}`): connects
`populationKatzLogVariance μ p` with `katzLogVariance` at the centered population standard
deviations and covariance, scale-equivariance of `logNormalMeasure`, and log-normal distributional
convergence of `exp (√n * log |Λ_n(p) / r|)` and `r * exp (√n * log |Λ_n(p) / r|)`. -/
theorem remark_6_5_logNormal_limit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h2 : MemLp id 2 μ)
    (hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p))
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    (hr_pos : 0 < tailMoment μ (μ.quantile p) / ∫ x, x ∂μ)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    let q_p := μ.quantile p
    let r := tailMoment μ q_p / ∫ x, x ∂μ
    let v_nn : ℝ≥0 :=
      ⟨populationKatzLogVariance μ p, populationKatzLogVariance_nonneg_of_div_pos h2 p hr_pos⟩
    populationKatzLogVariance μ p =
        katzLogVariance (tailMoment μ q_p) √(centeredTailVariance μ q_p)
          (∫ x, x ∂μ) √(ProbabilityTheory.variance id μ) (centeredTailCov μ q_p) ∧
      (TauCeti.Probability.logNormalMeasure 0 v_nn).map (fun y ↦ r * y) =
        TauCeti.Probability.logNormalMeasure (Real.log r) v_nn ∧
      MeasureTheory.TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.exp (√(n : ℝ) *
          Real.log |quantileContribution p (fun i : Fin n ↦ X i ω) / r|))
        Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (TauCeti.Probability.logNormalMeasure 0 v_nn) ∧
      MeasureTheory.TendstoInDistribution
        (fun (n : ℕ) ω ↦ r * Real.exp (√(n : ℝ) *
          Real.log |quantileContribution p (fun i : Fin n ↦ X i ω) / r|))
        Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (TauCeti.Probability.logNormalMeasure (Real.log r) v_nn) := by
  dsimp only
  obtain ⟨h1, h2'⟩ := tendstoInDistribution_sqrt_mul_log_quantileContribution_sub_logNormal
    hp h2 hcont huniq hr_pos hindep hlaw
  exact ⟨populationKatzLogVariance_eq_katzLogVariance μ p,
    map_mul_logNormalMeasure_eq_logNormalMeasure hr_pos _, h1, h2'⟩

/-! ### 5. Joint Intended-Domain Witness (`paretoMeasure 1 3` at `p = 1/2`) -/

private lemma paretoMeasure_one_three_tailSecondMoment_half :
    tailSecondMoment (ProbabilityTheory.paretoMeasure 1 3)
        ((ProbabilityTheory.paretoMeasure 1 3).quantile (1 / 2)) =
      3 * ((1 / 2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  have ht : (0 : ℝ) < 1 := zero_lt_one
  have hr : (0 : ℝ) < 3 := by norm_num
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  let q : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hq_eq : (ProbabilityTheory.paretoMeasure 1 3).quantile (1 / 2) = q := by
    rw [quantile_paretoMeasure ht hr hp]
    have hinv : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
    rw [one_mul, hinv, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
  have hq_ge : 1 ≤ q := Real.one_le_rpow one_le_two (by norm_num)
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge
  rw [hq_eq, tailSecondMoment_apply, TauCeti.Probability.integral_paretoMeasure_eq ht.le hr.le]
  have hfun : (fun x : ℝ ↦ ProbabilityTheory.paretoPDFReal 1 3 x *
      (Set.Ici q).indicator (fun t : ℝ ↦ t ^ 2) x) =
      (Set.Ici q).indicator (fun y : ℝ ↦ 3 * y ^ (-2 : ℝ)) := by
    ext x
    by_cases hx : q ≤ x
    · have h1x : 1 ≤ x := hq_ge.trans hx
      have hx0 : 0 < x := zero_lt_one.trans_le h1x
      have hpdf : ProbabilityTheory.paretoPDFReal 1 3 x = 3 * x ^ (-4 : ℝ) := by
        have h1 : ProbabilityTheory.paretoPDFReal 1 3 x =
            3 * (1 : ℝ) ^ (3 : ℝ) * x ^ (-(3 + 1 : ℝ)) :=
          (ENNReal.ofReal_eq_ofReal_iff
            (ProbabilityTheory.paretoPDFReal_nonneg ht.le hr.le x) (by positivity)).mp
            (ProbabilityTheory.paretoPDF_of_le h1x)
        rw [h1, Real.one_rpow, mul_one]; norm_num
      rw [indicator_of_mem (mem_Ici.mpr hx), indicator_of_mem (mem_Ici.mpr hx), hpdf]
      calc 3 * x ^ (-4 : ℝ) * x ^ 2
          = 3 * (x ^ (-4 : ℝ) * x ^ (2 : ℝ)) := by norm_cast; ring
        _ = 3 * x ^ (-2 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    · simp [hx]
  simp_rw [smul_eq_mul]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hq_pos]
  have hpow : q ^ (-2 + 1 : ℝ) = (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    dsimp [q]; rw [← Real.inv_rpow zero_le_two]; norm_num
  rw [hpow]; ring

/-- Nonnegativity of `populationKatzLogVariance (paretoMeasure 1 3) (1 / 2)`. -/
theorem paretoMeasure_one_three_klv_nonneg :
    0 ≤ populationKatzLogVariance (ProbabilityTheory.paretoMeasure 1 3) (1 / 2) := by
  have ht : (0 : ℝ) < 1 := zero_lt_one
  have hr : (0 : ℝ) < 3 := by norm_num
  let _ : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 3) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure ht hr
  have h2 : MemLp id 2 (ProbabilityTheory.paretoMeasure 1 3) :=
    memLp_two_iff_integrable_sq aestronglyMeasurable_id |>.mpr
      ((TauCeti.Probability.integrable_sq_paretoMeasure_iff ht hr).mpr (by norm_num))
  have ha : tailMoment (ProbabilityTheory.paretoMeasure 1 3)
      ((ProbabilityTheory.paretoMeasure 1 3).quantile (1 / 2)) ≠ 0 := by
    rw [tailMoment_quantile_paretoMeasure ht (by norm_num) ⟨by norm_num, by norm_num⟩]; positivity
  have hm : ∫ x, x ∂ProbabilityTheory.paretoMeasure 1 3 ≠ 0 := by
    rw [TauCeti.Probability.integral_id_paretoMeasure ht (by norm_num)]; norm_num
  exact populationKatzLogVariance_nonneg h2 (1 / 2) ha hm

/-- **Joint intended-domain non-vacuity witness**: on $\mu = \mathrm{Pareto}(1, 3)$ at $p = 1/2$
and $\Omega = \mathbb{N} \to \mathbb{R}$ with $P = \bigotimes_{i \in \mathbb{N}} \mu$, all
hypotheses of strong consistency (Theorem 4.3), numerator asymptotic normality (Theorem 5.1), and
ratio / log-ratio asymptotic normality (Proposition 6.4) hold simultaneously, with
$\mathrm{populationKatzLogVariance}\, \mu\, (1/2) > 0$. -/
theorem paretoMeasure_one_three_joint_asymptotic_witness :
    let μ : Measure ℝ := ProbabilityTheory.paretoMeasure 1 3
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
    let v1_nn : ℝ≥0 := ⟨centeredTailVariance μ (μ.quantile (1 / 2)), by
      rw [centeredTailVariance_apply]; exact ProbabilityTheory.variance_nonneg _ _⟩
    let v2_nn : ℝ≥0 := ⟨(tailMoment μ (μ.quantile (1 / 2)) / ∫ x, x ∂μ) ^ 2 *
        populationKatzLogVariance μ (1 / 2),
      mul_nonneg (sq_nonneg _) paretoMeasure_one_three_klv_nonneg⟩
    let v3_nn : ℝ≥0 := ⟨populationKatzLogVariance μ (1 / 2), paretoMeasure_one_three_klv_nonneg⟩
    IsProbabilityMeasure μ ∧
      NullSingletonClass μ ∧
      MemLp id 2 μ ∧
      Continuous (ProbabilityTheory.cdf μ) ∧
      (∀ ε > 0, (1 / 2 : ℝ) < ProbabilityTheory.cdf μ (μ.quantile (1 / 2) + ε)) ∧
      μ.quantile (1 / 2) = (2 : ℝ) ^ ((1 : ℝ) / 3) ∧
      (∫ x, x ∂μ) = 3 / 2 ∧
      tailMoment μ (μ.quantile (1 / 2)) = (3 / 2 : ℝ) * ((1 / 2 : ℝ) ^ ((2 : ℝ) / 3)) ∧
      0 < tailMoment μ (μ.quantile (1 / 2)) ∧
      0 < populationKatzLogVariance μ (1 / 2) ∧
      (∀ᵐ ω ∂P, Filter.Tendsto
        (fun n : ℕ ↦ quantileContribution (1 / 2) (fun i : Fin n ↦ ω i))
        Filter.atTop (nhds ((1 / 2 : ℝ) ^ ((2 : ℝ) / 3)))) ∧
      MeasureTheory.TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℝ) ↦ √(n : ℝ) *
          (orderStatTailMean (1 / 2) (fun i : Fin n ↦ ω i) - tailMoment μ (μ.quantile (1 / 2))))
        Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (ProbabilityTheory.gaussianReal 0 v1_nn) ∧
      MeasureTheory.TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℝ) ↦ √(n : ℝ) *
          (quantileContribution (1 / 2) (fun i : Fin n ↦ ω i) -
            tailMoment μ (μ.quantile (1 / 2)) / ∫ x, x ∂μ))
        Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (ProbabilityTheory.gaussianReal 0 v2_nn) ∧
      MeasureTheory.TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℝ) ↦ √(n : ℝ) *
          (Real.log |quantileContribution (1 / 2) (fun i : Fin n ↦ ω i)| -
            Real.log (tailMoment μ (μ.quantile (1 / 2)) / ∫ x, x ∂μ)))
        Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (ProbabilityTheory.gaussianReal 0 v3_nn) := by
  dsimp only
  have ht : (0 : ℝ) < 1 := zero_lt_one
  have hr : (0 : ℝ) < 3 := by norm_num
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  let μ : Measure ℝ := ProbabilityTheory.paretoMeasure 1 3
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hprob : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasure_paretoMeasure ht hr
  let _ : IsProbabilityMeasure μ := hprob
  have hnoAtoms : NullSingletonClass μ := ⟨fun x ↦ by
    dsimp [μ]
    rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩
  let _ : NullSingletonClass μ := hnoAtoms
  let _ : IsProbabilityMeasure P := inferInstance
  have h2 : MemLp id 2 μ := memLp_two_iff_integrable_sq aestronglyMeasurable_id |>.mpr
    ((TauCeti.Probability.integrable_sq_paretoMeasure_iff ht hr).mpr (by norm_num))
  have hcont : Continuous (ProbabilityTheory.cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  have hq : μ.quantile (1 / 2) = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [quantile_paretoMeasure ht hr hp]
    have hinv : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
    rw [one_mul, hinv, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
  have hq_ge1 : 1 ≤ μ.quantile (1 / 2) := by
    rw [hq]; exact Real.one_le_rpow one_le_two (by norm_num)
  have hq_pos : 0 < μ.quantile (1 / 2) := zero_lt_one.trans_le hq_ge1
  have huniq : ∀ ε > 0, (1 / 2 : ℝ) < ProbabilityTheory.cdf μ (μ.quantile (1 / 2) + ε) := by
    intro ε hε
    have hcdf_q : ProbabilityTheory.cdf μ (μ.quantile (1 / 2)) = 1 / 2 :=
      Measure.cdf_quantile_of_noAtoms μ hp.1 hp.2
    have h1 : ProbabilityTheory.cdf μ (μ.quantile (1 / 2)) =
        1 - (1 / μ.quantile (1 / 2)) ^ (3 : ℝ) := by
      change ProbabilityTheory.cdf (ProbabilityTheory.paretoMeasure 1 3) (μ.quantile (1 / 2)) = _
      rw [TauCeti.Probability.cdf_paretoMeasure_eq ht hr, ite_eq_right (not_lt.mpr hq_ge1)]
    have h2' : ProbabilityTheory.cdf μ (μ.quantile (1 / 2) + ε) =
        1 - (1 / (μ.quantile (1 / 2) + ε)) ^ (3 : ℝ) := by
      change ProbabilityTheory.cdf (ProbabilityTheory.paretoMeasure 1 3)
        (μ.quantile (1 / 2) + ε) = _
      rw [TauCeti.Probability.cdf_paretoMeasure_eq ht hr, ite_eq_right (not_lt.mpr (by linarith))]
    have hlt : 1 / (μ.quantile (1 / 2) + ε) < 1 / μ.quantile (1 / 2) :=
      div_lt_div_of_pos_left zero_lt_one hq_pos (by linarith)
    have hrpow_lt :
        (1 / (μ.quantile (1 / 2) + ε)) ^ (3 : ℝ) < (1 / μ.quantile (1 / 2)) ^ (3 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hlt hr
    calc (1 / 2 : ℝ) = 1 - (1 / μ.quantile (1 / 2)) ^ (3 : ℝ) := hcdf_q.symm.trans h1
      _ < 1 - (1 / (μ.quantile (1 / 2) + ε)) ^ (3 : ℝ) := by linarith
      _ = ProbabilityTheory.cdf μ (μ.quantile (1 / 2) + ε) := h2'.symm
  have hmean : ∫ x, x ∂μ = 3 / 2 := by
    rw [TauCeti.Probability.integral_id_paretoMeasure ht (by norm_num)]; norm_num
  have hmean_ne : ∫ x, x ∂μ ≠ 0 := by rw [hmean]; norm_num
  have ha : tailMoment μ (μ.quantile (1 / 2)) = (3 / 2 : ℝ) * ((1 / 2 : ℝ) ^ ((2 : ℝ) / 3)) := by
    rw [tailMoment_quantile_paretoMeasure ht (by norm_num) hp]; norm_num
  have ha_pos : 0 < tailMoment μ (μ.quantile (1 / 2)) := by rw [ha]; positivity
  have hr_pos : 0 < tailMoment μ (μ.quantile (1 / 2)) / ∫ x, x ∂μ := by
    rw [ha, hmean]; positivity
  have hklv_pos : 0 < populationKatzLogVariance μ (1 / 2) := by
    let u : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 3)
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hu3 : u ^ 3 = 1 / 2 := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hu2 : (1 / 2 : ℝ) ^ ((2 : ℝ) / 3) = u ^ 2 := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hq_u : μ.quantile (1 / 2) = 2 * u ^ 2 := by
      rw [hq]
      have h2u : (2 : ℝ) ^ ((1 : ℝ) / 3) * u = 1 := by
        dsimp [u]; rw [← Real.mul_rpow zero_le_two (by norm_num)]; norm_num
      have hu_ne : u ≠ 0 := hu_pos.ne'
      calc (2 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((1 : ℝ) / 3) * u * u⁻¹ := by
            field_simp [hu_ne]
        _ = u⁻¹ := by rw [h2u, one_mul]
        _ = 2 * u ^ 2 := by field_simp [hu_ne]; linarith [hu3]
    have ha_u : tailMoment μ (μ.quantile (1 / 2)) = (3 / 2) * u ^ 2 := by rw [ha, hu2]
    have ha2_u : tailSecondMoment μ (μ.quantile (1 / 2)) = 3 * u :=
      paretoMeasure_one_three_tailSecondMoment_half
    have hvar_Z : ProbabilityTheory.variance id μ = 3 / 4 := by
      rw [TauCeti.Probability.variance_id_paretoMeasure ht (by norm_num)]; norm_num
    have hvar_U : centeredTailVariance μ (μ.quantile (1 / 2)) = (7 / 8) * u := by
      rw [centeredTailVariance_quantile_of_noAtoms h2 hp,
        tailVariance_eq_tailSecondMoment_sub_sq h2 _, ha2_u, ha_u, hq_u]
      have hu4 : u ^ 4 = (1 / 2) * u := by linear_combination u * hu3
      calc 3 * u - ((3 / 2) * u ^ 2) ^ 2 + 1 / 2 * (1 - 1 / 2) * (2 * u ^ 2) ^ 2 -
              2 * (1 / 2) * (2 * u ^ 2) * ((3 / 2) * u ^ 2)
          = 3 * u - (17 / 4) * u ^ 4 := by ring
        _ = (7 / 8) * u := by rw [hu4]; ring
    have hcov_UZ : centeredTailCov μ (μ.quantile (1 / 2)) = (3 / 2) * u - (3 / 4) * u ^ 2 := by
      rw [centeredTailCov_quantile_of_noAtoms h2 hp, ha2_u, ha_u, hq_u, hmean]
      have hu4 : u ^ 4 = (1 / 2) * u := by linear_combination u * hu3
      calc 3 * u - 3 / 2 * ((3 / 2) * u ^ 2) - 2 * u ^ 2 * ((3 / 2) * u ^ 2 - (1 - 1 / 2) * (3 / 2))
          = 3 * u - (3 / 4) * u ^ 2 - 3 * u ^ 4 := by ring
        _ = (3 / 2) * u - (3 / 4) * u ^ 2 := by rw [hu4]; ring
    rw [populationKatzLogVariance_apply]; dsimp only
    rw [hvar_Z, hvar_U, hcov_UZ, hmean, ha_u]
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have hsimp : (3 / 4) / (3 / 2) ^ 2 + (7 / 8 * u) / (3 / 2 * u ^ 2) ^ 2 -
        2 * (3 / 2 * u - 3 / 4 * u ^ 2) / (3 / 2 * (3 / 2 * u ^ 2)) =
        16 / 9 - 4 / 3 * u⁻¹ := by
      have hu4 : u ^ 4 = (1 / 2) * u := by linear_combination u * hu3
      field_simp [hu_ne]
      linarith [hu3, hu4]
    rw [hsimp]
    have hinv_lt : u⁻¹ < 4 / 3 := by
      rw [inv_lt_comm₀ hu_pos (by norm_num)]
      have hlt_pow : ((3 / 4 : ℝ)) ^ 3 < u ^ 3 := by rw [hu3]; norm_num
      by_contra! hle
      norm_num at hle
      have hge_pow : u ^ 3 ≤ ((3 / 4 : ℝ)) ^ 3 := pow_le_pow_left₀ hu_pos.le hle 3
      linarith
    linarith
  have hindep : ProbabilityTheory.iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hlaw : ∀ i : ℕ, ProbabilityTheory.HasLaw (fun ω : ℕ → ℝ ↦ ω i) μ P :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have has : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ quantileContribution (1 / 2) (fun i : Fin n ↦ ω i))
      Filter.atTop (nhds ((1 / 2 : ℝ) ^ ((2 : ℝ) / 3))) := by
    convert tendsto_quantileContribution_paretoMeasure_infinitePi_ae
      ht (by norm_num : (1 : ℝ) < 3) hp using 4
    norm_num
  have hclt_num := tendstoInDistribution_sqrt_mul_orderStatTailMean_sub
    hp h2 hcont.continuousAt huniq hindep hlaw
  have hclt_rat := tendstoInDistribution_sqrt_mul_quantileContribution_sub
    hp h2 hcont.continuousAt huniq ha_pos.ne' hmean_ne hindep hlaw
  have hclt_log := tendstoInDistribution_sqrt_mul_log_quantileContribution_sub
    hp h2 hcont.continuousAt huniq hr_pos hindep hlaw
  exact ⟨hprob, hnoAtoms, h2, hcont, huniq, hq, hmean, ha, ha_pos, hklv_pos,
    has, hclt_num, hclt_rat, hclt_log⟩

/-! ### 6. Explicit Uniform(0, 1) Counterexample to Remark 6.5 `(6.12)` -/

/-- **Source Erratum Counterexample for Remark 6.5** (`\eqref{eq: LNdist}`, display `(6.12)`):
on $\mu = \mathrm{Uniform}(0, 1)$ at $p = 1/2$ and $P = \bigotimes_{i \in \mathbb{N}} \mu$, all
regularity hypotheses hold ($q_{1/2} = 1/2$, $\mu_X = 1/2$, $a_{1/2} = 3/8$,
$a_{1/2} / \mu_X = 3/4 > 0$), and `populationKatzLogVariance μ (1/2) = 2 / 27`, whereas
substituting display `(6.12)`'s uncentered variance `tailVariance μ (1/2) = 29 / 192` and uncentered
covariance `tailSecondMoment μ (1/2) - (∫ x, x ∂μ) * tailMoment μ (1/2) = 5 / 48` into
`katzLogVariance` gives `8 / 27 ≠ 2 / 27`. Consequently,
$\sqrt{n}(\log |\Lambda_n(1/2)| - \log(3/4))$ converges in distribution to $\mathcal{N}(0, 2/27)$
and not to $\mathcal{N}(0, 8/27)$. -/
theorem exists_uniform_remark_6_5_logVariance_ne_formula :
    let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
    let q_p : ℝ := μ.quantile (1 / 2)
    let paperVar : ℝ := tailPosStd μ q_p ^ 2 + tailNegStd μ q_p ^ 2 +
      2 * tailPosMean μ q_p * tailNegMean μ q_p
    let paperCov : ℝ := tailVariance μ q_p - lowerTailMoment μ q_p * tailMoment μ q_p
    let paperLogVar : ℝ := katzLogVariance (tailMoment μ q_p) √paperVar
      (∫ x, x ∂μ) √(ProbabilityTheory.variance id μ) paperCov
    IsProbabilityMeasure μ ∧
      NullSingletonClass μ ∧
      MemLp id 2 μ ∧
      Continuous (ProbabilityTheory.cdf μ) ∧
      μ.quantile (1 / 2) = 1 / 2 ∧
      (∀ ε > 0, (1 / 2 : ℝ) < ProbabilityTheory.cdf μ (μ.quantile (1 / 2) + ε)) ∧
      (∫ x, x ∂μ) = 1 / 2 ∧
      tailMoment μ (1 / 2) = 3 / 8 ∧
      0 < tailMoment μ (μ.quantile (1 / 2)) / ∫ x, x ∂μ ∧
      populationKatzLogVariance μ (1 / 2) = 2 / 27 ∧
      paperVar = 29 / 192 ∧
      paperCov = 5 / 48 ∧
      paperLogVar = 8 / 27 ∧
      populationKatzLogVariance μ (1 / 2) ≠ paperLogVar ∧
      MeasureTheory.TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℝ) ↦ √(n : ℝ) *
          (Real.log |quantileContribution (1 / 2) (fun i : Fin n ↦ ω i)| -
            Real.log (3 / 4)))
        Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (ProbabilityTheory.gaussianReal 0 (2 / 27 : ℝ).toNNReal) ∧
      ¬ MeasureTheory.TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℝ) ↦ √(n : ℝ) *
          (Real.log |quantileContribution (1 / 2) (fun i : Fin n ↦ ω i)| -
            Real.log (3 / 4)))
        Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (ProbabilityTheory.gaussianReal 0 (8 / 27 : ℝ).toNNReal) ∧
      MeasureTheory.TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℝ) ↦ Real.exp (√(n : ℝ) *
          Real.log |quantileContribution (1 / 2) (fun i : Fin n ↦ ω i) / (3 / 4)|))
        Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (TauCeti.Probability.logNormalMeasure 0 (2 / 27 : ℝ).toNNReal) ∧
      ¬ MeasureTheory.TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℝ) ↦ Real.exp (√(n : ℝ) *
          Real.log |quantileContribution (1 / 2) (fun i : Fin n ↦ ω i) / (3 / 4)|))
        Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (TauCeti.Probability.logNormalMeasure 0 (8 / 27 : ℝ).toNNReal) := by
  dsimp only
  let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let _ : NullSingletonClass μ := nullSingletonClass_uniformMeasure_zero_one
  have h2 : MemLp id 2 μ := memLp_id_two_uniformMeasure_zero_one
  have hcont : Continuous (ProbabilityTheory.cdf μ) :=
    MeasureTheory.Measure.continuous_cdf_of_noAtoms μ
  have hq : μ.quantile (1 / 2) = 1 / 2 := quantile_uniformMeasure_zero_one_half
  have huniq : ∀ ε > 0, (1 / 2 : ℝ) < ProbabilityTheory.cdf μ (μ.quantile (1 / 2) + ε) := by
    rw [hq]; exact rightUnique_cdf_uniformMeasure_zero_one_half
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hmean : ∫ x, x ∂μ = 1 / 2 := by
    rw [TauCeti.Probability.integral_id_uniformMeasure zero_lt_one]; norm_num
  have hvarZ : ProbabilityTheory.variance id μ = 1 / 12 := by
    rw [TauCeti.Probability.variance_id_uniformMeasure zero_lt_one]; norm_num
  have ha : tailMoment μ (1 / 2) = 3 / 8 := tailMoment_uniformMeasure_zero_one_half
  have ha2 : tailSecondMoment μ (1 / 2) = 7 / 24 := tailSecondMoment_uniformMeasure_zero_one_half
  have ha_q : tailMoment μ (μ.quantile (1 / 2)) = 3 / 8 := by rw [hq, ha]
  have hr_eq : tailMoment μ (μ.quantile (1 / 2)) / ∫ x, x ∂μ = 3 / 4 := by
    rw [ha_q, hmean]; norm_num
  have hr_pos : 0 < tailMoment μ (μ.quantile (1 / 2)) / ∫ x, x ∂μ := by rw [hr_eq]; norm_num
  have hvarU : centeredTailVariance μ (μ.quantile (1 / 2)) = 5 / 192 := by
    rw [hq]; exact centeredTailVariance_uniformMeasure_zero_one_half
  have hcovUZ : centeredTailCov μ (μ.quantile (1 / 2)) = 1 / 24 := by
    have h := centeredTailCov_quantile_of_noAtoms h2 hp
    rw [hq] at h ⊢; rw [hmean, ha, ha2] at h; linarith
  have hklv : populationKatzLogVariance μ (1 / 2) = 2 / 27 := by
    rw [populationKatzLogVariance_apply]; dsimp only
    rw [hvarZ, hvarU, hcovUZ, hmean, ha_q]; norm_num
  have hpVar : tailPosStd μ (μ.quantile (1 / 2)) ^ 2 + tailNegStd μ (μ.quantile (1 / 2)) ^ 2 +
      2 * tailPosMean μ (μ.quantile (1 / 2)) * tailNegMean μ (μ.quantile (1 / 2)) = 29 / 192 := by
    rw [hq]; exact tailPosStd_sq_add_tailNegStd_sq_add_two_mul_uniformMeasure_zero_one_half
  have hpCov : tailVariance μ (μ.quantile (1 / 2)) -
      lowerTailMoment μ (μ.quantile (1 / 2)) * tailMoment μ (μ.quantile (1 / 2)) = 5 / 48 := by
    rw [hq, tailVariance_sub_lowerTailMoment_mul h2 (1 / 2), ha2, hmean, ha]; norm_num
  have hpLogVar : katzLogVariance (tailMoment μ (μ.quantile (1 / 2)))
      √(tailPosStd μ (μ.quantile (1 / 2)) ^ 2 + tailNegStd μ (μ.quantile (1 / 2)) ^ 2 +
        2 * tailPosMean μ (μ.quantile (1 / 2)) * tailNegMean μ (μ.quantile (1 / 2)))
      (∫ x, x ∂μ) √(ProbabilityTheory.variance id μ)
      (tailVariance μ (μ.quantile (1 / 2)) -
        lowerTailMoment μ (μ.quantile (1 / 2)) * tailMoment μ (μ.quantile (1 / 2))) = 8 / 27 := by
    rw [hpVar, hpCov, katzLogVariance_apply, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 29 / 192),
      hvarZ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 12), hmean, ha_q]
    norm_num
  have hne : populationKatzLogVariance μ (1 / 2) ≠
      katzLogVariance (tailMoment μ (μ.quantile (1 / 2)))
        √(tailPosStd μ (μ.quantile (1 / 2)) ^ 2 + tailNegStd μ (μ.quantile (1 / 2)) ^ 2 +
          2 * tailPosMean μ (μ.quantile (1 / 2)) * tailNegMean μ (μ.quantile (1 / 2)))
        (∫ x, x ∂μ) √(ProbabilityTheory.variance id μ)
        (tailVariance μ (μ.quantile (1 / 2)) -
          lowerTailMoment μ (μ.quantile (1 / 2)) * tailMoment μ (μ.quantile (1 / 2))) := by
    rw [hklv, hpLogVar]; norm_num
  have hindep : ProbabilityTheory.iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hlaw : ∀ i : ℕ, ProbabilityTheory.HasLaw (fun ω : ℕ → ℝ ↦ ω i) μ P :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hlog_raw := tendstoInDistribution_sqrt_mul_log_quantileContribution_sub
    hp h2 hcont.continuousAt huniq hr_pos hindep hlaw
  dsimp only at hlog_raw
  have hv_eq : (⟨populationKatzLogVariance μ (1 / 2), by rw [hklv]; norm_num⟩ : ℝ≥0) =
      (2 / 27 : ℝ).toNNReal := by
    apply NNReal.coe_injective
    change populationKatzLogVariance μ (1 / 2) = ((2 / 27 : ℝ).toNNReal : ℝ)
    rw [hklv, Real.coe_toNNReal _ (by norm_num)]
  have hgood : MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ) ↦ √(n : ℝ) *
        (Real.log |quantileContribution (1 / 2) (fun i : Fin n ↦ ω i)| - Real.log (3 / 4)))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (ProbabilityTheory.gaussianReal 0 (2 / 27 : ℝ).toNNReal) := by
    rw [hr_eq, hv_eq] at hlog_raw
    exact hlog_raw
  have hgood_ln : MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ) ↦ Real.exp (√(n : ℝ) *
        Real.log |quantileContribution (1 / 2) (fun i : Fin n ↦ ω i) / (3 / 4)|))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (TauCeti.Probability.logNormalMeasure 0 (2 / 27 : ℝ).toNNReal) := by
    have hln_raw := (tendstoInDistribution_sqrt_mul_log_quantileContribution_sub_logNormal
      hp h2 hcont.continuousAt huniq hr_pos hindep hlaw).1
    rw [hr_eq, hv_eq] at hln_raw
    exact hln_raw
  refine ⟨inferInstance, nullSingletonClass_uniformMeasure_zero_one, h2, hcont, hq, huniq, hmean,
    ha, hr_pos, hklv, hpVar, hpCov, hpLogVar, hne, hgood, ?_, hgood_ln, ?_⟩
  · intro hbad
    let _ : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 (2 / 27 : ℝ).toNNReal) :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
    let _ : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 (8 / 27 : ℝ).toNNReal) :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
    let pm1 : MeasureTheory.ProbabilityMeasure ℝ :=
      ⟨(ProbabilityTheory.gaussianReal 0 (2 / 27 : ℝ).toNNReal).map id, inferInstance⟩
    let pm2 : MeasureTheory.ProbabilityMeasure ℝ :=
      ⟨(ProbabilityTheory.gaussianReal 0 (8 / 27 : ℝ).toNNReal).map id, inferInstance⟩
    have hpm_eq : pm1 = pm2 := tendsto_nhds_unique (a := pm1) (b := pm2) hgood.tendsto hbad.tendsto
    have hm_eq : ProbabilityTheory.gaussianReal 0 (2 / 27 : ℝ).toNNReal =
        ProbabilityTheory.gaussianReal 0 (8 / 27 : ℝ).toNNReal := by
      simpa [pm1, pm2, Measure.map_id] using
        congrArg MeasureTheory.ProbabilityMeasure.toMeasure hpm_eq
    have hvar_eq := congrArg (fun ν : Measure ℝ ↦ ProbabilityTheory.variance id ν) hm_eq
    simp only [ProbabilityTheory.variance_id_gaussianReal,
      Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 2 / 27),
      Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 8 / 27)] at hvar_eq
    norm_num at hvar_eq
  · intro hbad_ln
    let _ : IsProbabilityMeasure (TauCeti.Probability.logNormalMeasure 0 (2 / 27 : ℝ).toNNReal) :=
      TauCeti.Probability.isProbabilityMeasure_logNormalMeasure 0 _
    let _ : IsProbabilityMeasure (TauCeti.Probability.logNormalMeasure 0 (8 / 27 : ℝ).toNNReal) :=
      TauCeti.Probability.isProbabilityMeasure_logNormalMeasure 0 _
    let pm1 : MeasureTheory.ProbabilityMeasure ℝ :=
      ⟨(TauCeti.Probability.logNormalMeasure 0 (2 / 27 : ℝ).toNNReal).map id, inferInstance⟩
    let pm2 : MeasureTheory.ProbabilityMeasure ℝ :=
      ⟨(TauCeti.Probability.logNormalMeasure 0 (8 / 27 : ℝ).toNNReal).map id, inferInstance⟩
    have hpm_eq : pm1 = pm2 :=
      tendsto_nhds_unique (a := pm1) (b := pm2) hgood_ln.tendsto hbad_ln.tendsto
    have hm_eq : TauCeti.Probability.logNormalMeasure 0 (2 / 27 : ℝ).toNNReal =
        TauCeti.Probability.logNormalMeasure 0 (8 / 27 : ℝ).toNNReal := by
      simpa [pm1, pm2, Measure.map_id] using
        congrArg MeasureTheory.ProbabilityMeasure.toMeasure hpm_eq
    have hint_eq := congrArg (fun ν : Measure ℝ ↦ ∫ x, x ∂ν) hm_eq
    simp only [TauCeti.Probability.integral_id_logNormalMeasure,
      Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 2 / 27),
      Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 8 / 27)] at hint_eq
    have hexp_arg := Real.exp_injective hint_eq
    norm_num at hexp_arg

end Papers.arxiv_2511_04784
