module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Ramponi, Sergio Scarlatti,
   "Credit risk for large portfolios of green and brown loans: extending the ASRF model",
   arXiv:2506.12510 (v1), https://arxiv.org/abs/2506.12510. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.ConditionalCovariance
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2506_12510.Defs
public import TauCeti.Probability.Distributions.FoldedNormal.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Order.Filter.AtTopBot.Prod
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Independence.CondExp

/-!
# Portfolio Loss Convergence and Mixed Asymptotic Single-Risk-Factor Limit

This module proves quadratic-mean and in-probability convergence of the partitioned green–brown
credit portfolio loss to its conditional expectation given $(X_1, X_2)$ under vanishing segment
Herfindahl–Hirschman indices, establishes conditional independence of obligor defaults, and
derives convergence in $L^2$, in probability, and pointwise in cumulative distribution function to
$L^{\mathrm{mix}}_{\omega_b, \omega_g}$.

## Main declarations

* `Papers.arxiv_2506_12510.condVarGiven_indicator_one`,
  `Papers.arxiv_2506_12510.condVarGiven_indicator_one_le_quarter`,
  `Papers.arxiv_2506_12510.integral_condVarGiven_indicator_one_le_quarter`: conditional Bernoulli
  variance identity and $1/4$ upper bound.
* `Papers.arxiv_2506_12510.integral_greenBrownLoss_sub_condExp_sq`,
  `Papers.arxiv_2506_12510.integral_greenBrownLoss_sub_condExp_sq_le`,
  `Papers.arxiv_2506_12510.greenBrownLoss_sub_condExp_tendsto_l2`,
  `Papers.arxiv_2506_12510.greenBrownLoss_sub_condExp_tendstoInMeasure`: exact $L^2$ expansion,
  granularity bound, and convergence $L^N(\mathbf{u}) - \mathbb{E}[L^N(\mathbf{u}) \mid X_1, X_2]
  \to 0$.
* `Papers.arxiv_2506_12510.condLossCurve_mem_Ioo`,
  `Papers.arxiv_2506_12510.condLossCurve_mem_Icc`,
  `Papers.arxiv_2506_12510.mixedLimitLoss_mem_Ioo`,
  `Papers.arxiv_2506_12510.condExpGiven_defaultEvent_borrowerReturn`,
  `Papers.arxiv_2506_12510.condCovGiven_defaultEvent_borrowerReturn`,
  `Papers.arxiv_2506_12510.integral_condCovGiven_defaultEvent_borrowerReturn`,
  `Papers.arxiv_2506_12510.condExpGiven_greenBrownLoss`,
  `Papers.arxiv_2506_12510.condExpGiven_greenBrownLoss_const`: range of $L_a$, conditional
  default probability, zero conditional covariance, and finite-portfolio conditional expectation.
* `Papers.arxiv_2506_12510.greenBrownLoss_const_tendsto_l2`,
  `Papers.arxiv_2506_12510.greenBrownLoss_const_tendstoInMeasure`,
  `Papers.arxiv_2506_12510.greenBrownLoss_const_tendsto_cdf_of_continuousAt`,
  `Papers.arxiv_2506_12510.continuous_cdf_mixedLimitLoss`,
  `Papers.arxiv_2506_12510.greenBrownLoss_const_tendsto_measureReal_Iic`: convergence of
  uniform-segment portfolio losses to $L^{\mathrm{mix}}_{\omega_b, \omega_g}$.

## Source correspondence

* `arXiv:2506.12510v1` (`green_skewVas_LHP_v1_GEN_2025.tex`),
  Section 2, Propositions 2.1 (`Convergence`, lines 295–319) and 2.2(i) (`Limit-distrib`, `asymp1`,
  lines 321–330 and 345–366).

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2506_12510

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Conditional Bernoulli Variance and Exact $L^2$ Portfolio Expansion -/

private lemma memLp_indicator_null {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {D : Set Ω} (hD : NullMeasurableSet D P) (p : ℝ≥0∞) :
    MemLp (D.indicator (1 : Ω → ℝ)) p P :=
  memLp_indicator_const p hD (1 : ℝ) (Or.inr (measure_ne_top P D))

private lemma memLp_indicator_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {D : Set Ω} (hD : MeasurableSet D) (p : ℝ≥0∞) :
    MemLp (D.indicator (1 : Ω → ℝ)) p P :=
  memLp_indicator_null P hD.nullMeasurableSet p

private lemma memLp_condExpGiven {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    (W : Ω → γ) {f : Ω → ℝ} {P : Measure Ω} (hf : MemLp f 2 P) :
    MemLp (condExpGiven W f P) 2 P := by
  rw [condExpGiven_def]; exact hf.condExp one_le_two

/-- Conditional Bernoulli variance identity
$\mathrm{Var}(\mathbf{1}_D \mid X_1, X_2) = \mathbb{E}[\mathbf{1}_D \mid X_1, X_2]
(1 - \mathbb{E}[\mathbf{1}_D \mid X_1, X_2])$ almost everywhere. -/
theorem condVarGiven_indicator_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    {D : Set Ω} (hD : MeasurableSet D) :
    condVarGiven (fun ω ↦ (X₁ ω, X₂ ω)) (D.indicator 1) P =ᵐ[P]
      condExpGiven (fun ω ↦ (X₁ ω, X₂ ω)) (D.indicator 1) P *
        (1 - condExpGiven (fun ω ↦ (X₁ ω, X₂ ω)) (D.indicator 1) P) := by
  have hL2 : MemLp (D.indicator (1 : Ω → ℝ)) 2 P := memLp_indicator_one P hD 2
  have hmul : D.indicator (1 : Ω → ℝ) * D.indicator (1 : Ω → ℝ) = D.indicator (1 : Ω → ℝ) := by
    ext ω; by_cases hω : ω ∈ D <;> simp [hω]
  rw [← condCovGiven_self, condCovGiven_def, condExpGiven_def]
  filter_upwards [condCov_ae_eq_condExp_mul_sub_mul_condExp (hX₁.prodMk hX₂).comap_le hL2 hL2]
    with ω hω
  rw [hmul] at hω; simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply] at hω ⊢; rw [hω]; ring

/-- Almost-everywhere upper bound $\mathrm{Var}(\mathbf{1}_D \mid X_1, X_2) \le 1/4$. -/
theorem condVarGiven_indicator_one_le_quarter {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    {D : Set Ω} (hD : MeasurableSet D) :
    condVarGiven (fun ω ↦ (X₁ ω, X₂ ω)) (D.indicator 1) P ≤ᵐ[P] fun _ ↦ (1 / 4 : ℝ) := by
  filter_upwards [condVarGiven_indicator_one P hX₁ hX₂ hD] with ω hω
  rw [hω]; simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
  nlinarith [sq_nonneg (condExpGiven (fun ω' ↦ (X₁ ω', X₂ ω')) (D.indicator 1) P ω - 1 / 2)]

/-- Expected conditional Bernoulli variance bound
$\mathbb{E}[\mathrm{Var}(\mathbf{1}_D \mid X_1, X_2)] \le 1/4$. -/
theorem integral_condVarGiven_indicator_one_le_quarter {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Measurable X₁)
    (hX₂ : Measurable X₂) {D : Set Ω} (hD : MeasurableSet D) :
    ∫ ω, condVarGiven (fun ω ↦ (X₁ ω, X₂ ω)) (D.indicator 1) P ω ∂P ≤ 1 / 4 := by
  have hint : Integrable (condVarGiven (fun ω ↦ (X₁ ω, X₂ ω)) (D.indicator 1) P) P := by
    rw [← condCovGiven_self, condCovGiven_def]; exact integrable_condCov
  simpa using integral_mono_ae hint (integrable_const (1 / 4 : ℝ))
    (condVarGiven_indicator_one_le_quarter P hX₁ hX₂ hD)

private lemma condExpGiven_finsetSum_mul {Ω γ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    (W : Ω → γ) (P : Measure Ω) (s : Finset ι) (c : ι → ℝ) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    condExpGiven W (fun ω ↦ ∑ i ∈ s, c i * f i ω) P =ᵐ[P]
      fun ω ↦ ∑ i ∈ s, c i * condExpGiven W (f i) P ω := by
  classical
  simp_rw [condExpGiven_def]
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact EventuallyEq.of_eq condExp_zero
  | @insert a t hat ih =>
    let mW : MeasurableSpace Ω := MeasurableSpace.comap W inferInstance
    have ha : Integrable (c a • f a) P := (hf a (Finset.mem_insert_self a t)).smul (c a)
    have ht : ∀ i ∈ t, Integrable (fun ω ↦ c i * f i ω) P :=
      fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).const_mul (c i)
    have hadd : (fun ω ↦ ∑ i ∈ insert a t, c i * f i ω) =
        (c a • f a) + fun ω ↦ ∑ i ∈ t, c i * f i ω := by
      ext ω; simp [Finset.sum_insert hat, smul_eq_mul]
    rw [hadd]
    filter_upwards [condExp_add ha (integrable_finsetSum t ht) mW, condExp_smul (c a) (f a) mW,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with ω h1 h2 h3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [Finset.sum_insert hat, h1, h2, h3]

private lemma condExpGiven_greenBrownLoss_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N_b N_g : ℕ} (u_b : Fin N_b → ℝ) (u_g : Fin N_g → ℝ)
    {D_b : Fin N_b → Set Ω} {D_g : Fin N_g → Set Ω} (X₁ X₂ : Ω → ℝ)
    (hD_b : ∀ i, MeasurableSet (D_b i)) (hD_g : ∀ j, MeasurableSet (D_g j)) :
    condExpGiven (fun ω ↦ (X₁ ω, X₂ ω)) (greenBrownLoss u_b u_g D_b D_g) P =ᵐ[P]
      fun ω ↦ ∑ p : Fin N_b ⊕ Fin N_g, Sum.elim u_b u_g p *
        condExpGiven (fun ω' ↦ (X₁ ω', X₂ ω')) ((Sum.elim D_b D_g p).indicator 1) P ω := by
  have hD : ∀ p, MeasurableSet (Sum.elim D_b D_g p) := Sum.rec hD_b hD_g
  rw [funext (greenBrownLoss_eq_sum_sum u_b u_g D_b D_g)]
  exact condExpGiven_finsetSum_mul (fun ω ↦ (X₁ ω, X₂ ω)) P Finset.univ (Sum.elim u_b u_g)
    fun p _ ↦ (memLp_indicator_one P (hD p) 1).integrable le_rfl

private lemma sq_sum_univ_eq_diag_add_offDiag {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → ℝ) :
    (∑ p : α, a p) ^ 2 =
      (∑ p : α, (a p) ^ 2) + ∑ p : α, ∑ q ∈ Finset.univ.erase p, a p * a q := by
  rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun q ↦ a p * a q) (Finset.mem_univ p), sq]

/-- Exact conditional variance–covariance $L^2$ expansion of
$L^N(\mathbf{u}) - \mathbb{E}[L^N(\mathbf{u}) \mid X_1, X_2]$ across brown and green obligors. -/
theorem integral_greenBrownLoss_sub_condExp_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N_b N_g : ℕ} (u_b : Fin N_b → ℝ) (u_g : Fin N_g → ℝ)
    {D_b : Fin N_b → Set Ω} {D_g : Fin N_g → Set Ω} {X₁ X₂ : Ω → ℝ}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hD_b : ∀ i, MeasurableSet (D_b i)) (hD_g : ∀ j, MeasurableSet (D_g j)) :
    ∫ ω, (greenBrownLoss u_b u_g D_b D_g ω -
        condExpGiven (fun ω' ↦ (X₁ ω', X₂ ω')) (greenBrownLoss u_b u_g D_b D_g) P ω) ^ 2 ∂P =
      (∑ p : Fin N_b ⊕ Fin N_g, (Sum.elim u_b u_g p) ^ 2 *
          ∫ ω, condVarGiven (fun ω' ↦ (X₁ ω', X₂ ω'))
            ((Sum.elim D_b D_g p).indicator 1) P ω ∂P) +
        ∑ p : Fin N_b ⊕ Fin N_g, ∑ q ∈ Finset.univ.erase p,
          Sum.elim u_b u_g p * Sum.elim u_b u_g q *
            ∫ ω, condCovGiven (fun ω' ↦ (X₁ ω', X₂ ω'))
              ((Sum.elim D_b D_g p).indicator 1) ((Sum.elim D_b D_g q).indicator 1) P ω ∂P := by
  classical
  set S : Ω → ℝ × ℝ := fun ω ↦ (X₁ ω, X₂ ω); have hS : Measurable S := hX₁.prodMk hX₂
  set u := Sum.elim u_b u_g; set D := Sum.elim D_b D_g
  have hD : ∀ p, MeasurableSet (D p) := Sum.rec hD_b hD_g
  set Δ : Fin N_b ⊕ Fin N_g → Ω → ℝ := fun p ω ↦
    (D p).indicator (1 : Ω → ℝ) ω - condExpGiven S ((D p).indicator 1) P ω
  have hΔ_L2 : ∀ p, MemLp (Δ p) 2 P := fun p ↦
    (memLp_indicator_one P (hD p) 2).sub (memLp_condExpGiven S (memLp_indicator_one P (hD p) 2))
  have hae : (fun ω ↦ (greenBrownLoss u_b u_g D_b D_g ω -
        condExpGiven S (greenBrownLoss u_b u_g D_b D_g) P ω) ^ 2) =ᵐ[P]
      fun ω ↦ (∑ p : Fin N_b ⊕ Fin N_g, u p * Δ p ω) ^ 2 := by
    filter_upwards [condExpGiven_greenBrownLoss_sum P u_b u_g X₁ X₂ hD_b hD_g] with ω hω
    rw [hω, greenBrownLoss_eq_sum_sum, ← Finset.sum_sub_distrib]
    exact congrArg (· ^ 2) (Finset.sum_congr rfl fun p _ ↦ by dsimp only [Δ, u, D]; ring)
  rw [integral_congr_ae hae]; simp_rw [sq_sum_univ_eq_diag_add_offDiag]
  have hint_diag : ∀ p : Fin N_b ⊕ Fin N_g, Integrable (fun ω ↦ (u p * Δ p ω) ^ 2) P :=
    fun p ↦ by simpa [mul_pow] using (hΔ_L2 p).integrable_sq.const_mul ((u p) ^ 2)
  have hint_pair : ∀ p q : Fin N_b ⊕ Fin N_g,
      Integrable (fun ω ↦ (u p * Δ p ω) * (u q * Δ q ω)) P := fun p q ↦
    (((hΔ_L2 p).integrable_mul (hΔ_L2 q)).const_mul (u p * u q)).congr
      (Eventually.of_forall fun ω ↦ by simp only [Pi.mul_apply]; ring)
  have hint_in : ∀ p, Integrable (fun ω ↦ ∑ q ∈ Finset.univ.erase p,
      (u p * Δ p ω) * (u q * Δ q ω)) P := fun p ↦ integrable_finsetSum _ fun q _ ↦ hint_pair p q
  rw [integral_add (integrable_finsetSum _ fun p _ ↦ hint_diag p)
      (integrable_finsetSum _ fun p _ ↦ hint_in p),
    integral_finsetSum _ (fun p _ ↦ hint_diag p), integral_finsetSum _ (fun p _ ↦ hint_in p)]
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [mul_pow]; rw [integral_const_mul, integral_condVarGiven hS]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum _ (fun q _ ↦ hint_pair p q)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have heq : (fun ω ↦ (u p * Δ p ω) * (u q * Δ q ω)) =
        fun ω ↦ (u p * u q) * (Δ p ω * Δ q ω) := by ext ω; ring
    rw [heq, integral_const_mul, condCovGiven_def, integral_condCov hS.comap_le]
    simp only [Δ, condExpGiven_def]

/-- Quadratic-mean upper bound
$\mathbb{E}[(L^N(\mathbf{u}) - \mathbb{E}[L^N(\mathbf{u}) \mid X_1, X_2])^2] \le
\frac{1}{4}(\mathrm{HHI}_{N_b}(\mathbf{u}^b) + \mathrm{HHI}_{N_g}(\mathbf{u}^g))$ under zero
expected conditional default covariance across distinct obligors. -/
theorem integral_greenBrownLoss_sub_condExp_sq_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N_b N_g : ℕ} (u_b : Fin N_b → ℝ) (u_g : Fin N_g → ℝ)
    {D_b : Fin N_b → Set Ω} {D_g : Fin N_g → Set Ω} {X₁ X₂ : Ω → ℝ}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hD_b : ∀ i, MeasurableSet (D_b i)) (hD_g : ∀ j, MeasurableSet (D_g j))
    (hcov : ∀ p q : Fin N_b ⊕ Fin N_g, p ≠ q →
      ∫ ω, condCovGiven (fun ω' ↦ (X₁ ω', X₂ ω'))
        ((Sum.elim D_b D_g p).indicator 1) ((Sum.elim D_b D_g q).indicator 1) P ω ∂P = 0) :
    ∫ ω, (greenBrownLoss u_b u_g D_b D_g ω -
        condExpGiven (fun ω' ↦ (X₁ ω', X₂ ω')) (greenBrownLoss u_b u_g D_b D_g) P ω) ^ 2 ∂P ≤
      (1 / 4 : ℝ) * (herfindahlIndex u_b + herfindahlIndex u_g) := by
  rw [integral_greenBrownLoss_sub_condExp_sq P u_b u_g hX₁ hX₂ hD_b hD_g]
  have hoff : (∑ p : Fin N_b ⊕ Fin N_g, ∑ q ∈ Finset.univ.erase p,
      Sum.elim u_b u_g p * Sum.elim u_b u_g q *
        ∫ ω, condCovGiven (fun ω' ↦ (X₁ ω', X₂ ω'))
          ((Sum.elim D_b D_g p).indicator 1) ((Sum.elim D_b D_g q).indicator 1) P ω ∂P) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q hq ↦ by
      rw [hcov p q (Finset.ne_of_mem_erase hq).symm, mul_zero]
  have hD : ∀ p, MeasurableSet (Sum.elim D_b D_g p) := Sum.rec hD_b hD_g
  rw [hoff, add_zero, ← sum_sq_sum_elim u_b u_g, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hle := integral_condVarGiven_indicator_one_le_quarter P hX₁ hX₂ (hD p)
  nlinarith [sq_nonneg (Sum.elim u_b u_g p)]

private lemma tendstoInMeasure_zero_of_tendsto_l2 {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter ι} {f : ι → Ω → ℝ} (hL2 : ∀ i, MemLp (f i) 2 P)
    (htend : Tendsto (fun i ↦ ∫ ω, (f i ω) ^ 2 ∂P) l (𝓝 0)) :
    TendstoInMeasure P f l 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by simp) ?_
  have h1 : Tendsto (fun t : ℝ ↦ t ^ (2 : ℝ)⁻¹) (𝓝 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (2 : ℝ)⁻¹ (Or.inr (by positivity))).tendsto
    rwa [Real.zero_rpow (by positivity)] at hc
  have hrpow : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 : ℝ)⁻¹)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
  refine (hrpow.comp htend).congr fun i ↦ ?_
  simp only [Function.comp_apply, sub_zero, (hL2 i).eLpNorm_eq_integral_rpow_norm
    (by norm_num) (by simp), ENNReal.toReal_ofNat]
  congr 2
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])

private lemma memLp_greenBrownLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {N_b N_g : ℕ} (u_b : Fin N_b → ℝ) (u_g : Fin N_g → ℝ)
    {D_b : Fin N_b → Set Ω} {D_g : Fin N_g → Set Ω}
    (hD_b : ∀ i, NullMeasurableSet (D_b i) P) (hD_g : ∀ j, NullMeasurableSet (D_g j) P)
    (p : ℝ≥0∞) : MemLp (greenBrownLoss u_b u_g D_b D_g) p P := by
  have hD : ∀ q, NullMeasurableSet (Sum.elim D_b D_g q) P := Sum.rec hD_b hD_g
  rw [funext (greenBrownLoss_eq_sum_sum u_b u_g D_b D_g)]
  exact memLp_finsetSum Finset.univ fun q _ ↦
    (memLp_indicator_null P (hD q) p).const_mul (Sum.elim u_b u_g q)

section Prop21

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {u_b : (N : ℕ × ℕ) → Fin N.1 → ℝ} {u_g : (N : ℕ × ℕ) → Fin N.2 → ℝ}
  {D_b : (N : ℕ × ℕ) → Fin N.1 → Set Ω} {D_g : (N : ℕ × ℕ) → Fin N.2 → Set Ω} {X₁ X₂ : Ω → ℝ}

/-- Quadratic-mean convergence
$\mathbb{E}[(L^N(\mathbf{u}) - \mathbb{E}[L^N(\mathbf{u}) \mid X_1, X_2])^2] \to 0$ as
$(N_b, N_g) \to \infty$ under vanishing expected conditional default covariances and segment
Herfindahl–Hirschman indices. -/
theorem greenBrownLoss_sub_condExp_tendsto_l2 (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hD_b : ∀ N i, MeasurableSet (D_b N i)) (hD_g : ∀ N j, MeasurableSet (D_g N j))
    (hcov : ∀ (N : ℕ × ℕ) (p q : Fin N.1 ⊕ Fin N.2), p ≠ q →
      ∫ ω, condCovGiven (fun ω' ↦ (X₁ ω', X₂ ω')) ((Sum.elim (D_b N) (D_g N) p).indicator 1)
        ((Sum.elim (D_b N) (D_g N) q).indicator 1) P ω ∂P = 0)
    (hhhi_b : Tendsto (fun N : ℕ × ℕ ↦ herfindahlIndex (u_b N)) atTop (𝓝 0))
    (hhhi_g : Tendsto (fun N : ℕ × ℕ ↦ herfindahlIndex (u_g N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ × ℕ ↦
      ∫ ω, (greenBrownLoss (u_b N) (u_g N) (D_b N) (D_g N) ω -
        condExpGiven (fun ω' ↦ (X₁ ω', X₂ ω'))
          (greenBrownLoss (u_b N) (u_g N) (D_b N) (D_g N)) P ω) ^ 2 ∂P) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun N ↦ integral_greenBrownLoss_sub_condExp_sq_le P (u_b N) (u_g N) hX₁ hX₂
      (hD_b N) (hD_g N) (hcov N))
    (by simpa using (hhhi_b.add hhhi_g).const_mul (1 / 4 : ℝ))

/-- Convergence in probability
$L^N(\mathbf{u}) - \mathbb{E}[L^N(\mathbf{u}) \mid X_1, X_2] \to 0$ as $(N_b, N_g) \to \infty$
under vanishing expected conditional default covariances and segment concentration indices. -/
theorem greenBrownLoss_sub_condExp_tendstoInMeasure (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hD_b : ∀ N i, MeasurableSet (D_b N i)) (hD_g : ∀ N j, MeasurableSet (D_g N j))
    (hcov : ∀ (N : ℕ × ℕ) (p q : Fin N.1 ⊕ Fin N.2), p ≠ q →
      ∫ ω, condCovGiven (fun ω' ↦ (X₁ ω', X₂ ω')) ((Sum.elim (D_b N) (D_g N) p).indicator 1)
        ((Sum.elim (D_b N) (D_g N) q).indicator 1) P ω ∂P = 0)
    (hhhi_b : Tendsto (fun N : ℕ × ℕ ↦ herfindahlIndex (u_b N)) atTop (𝓝 0))
    (hhhi_g : Tendsto (fun N : ℕ × ℕ ↦ herfindahlIndex (u_g N)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun N : ℕ × ℕ ↦ fun ω ↦ greenBrownLoss (u_b N) (u_g N) (D_b N) (D_g N) ω -
        condExpGiven (fun ω' ↦ (X₁ ω', X₂ ω'))
          (greenBrownLoss (u_b N) (u_g N) (D_b N) (D_g N)) P ω) atTop 0 := by
  refine tendstoInMeasure_zero_of_tendsto_l2 (fun N ↦ ?_)
    (greenBrownLoss_sub_condExp_tendsto_l2 P hX₁ hX₂ hD_b hD_g hcov hhhi_b hhhi_g)
  have hL := memLp_greenBrownLoss P (u_b N) (u_g N)
    (fun i ↦ (hD_b N i).nullMeasurableSet) (fun j ↦ (hD_g N j).nullMeasurableSet) 2
  exact hL.sub (memLp_condExpGiven (fun ω ↦ (X₁ ω, X₂ ω)) hL)

end Prop21

/-! ### Composite Systematic Factor Law and Conditional Independence -/

/-- The conditional expected default curve `condLossCurve K ρ x` takes values in $(0, 1)$. -/
theorem condLossCurve_mem_Ioo (K ρ x : ℝ) : condLossCurve K ρ x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [condLossCurve_apply]
  exact ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩

/-- The conditional expected default curve `condLossCurve K ρ x` maps $\mathbb{R}$ into
$[0, 1]$. -/
theorem condLossCurve_mem_Icc (K ρ x : ℝ) : condLossCurve K ρ x ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (condLossCurve_mem_Ioo K ρ x)

/-- When $\omega_b, \omega_g \ge 0$ satisfy $\omega_b + \omega_g = 1$, `mixedLimitLoss` takes
values strictly inside $(0, 1)$ at every sample point. -/
theorem mixedLimitLoss_mem_Ioo {Ω : Type*} {ω_b ω_g : ℝ} (hω_b : 0 ≤ ω_b) (hω_g : 0 ≤ ω_g)
    (hsum : ω_b + ω_g = 1) (K_b K_g ρ_b ρ_g δ_b δ_g : ℝ) (X₁ X₂ : Ω → ℝ) (ω : Ω) :
    mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω ∈ Set.Ioo (0 : ℝ) 1 := by
  have hb := condLossCurve_mem_Ioo K_b ρ_b (systematicFactor δ_b X₁ X₂ ω)
  have hg := condLossCurve_mem_Ioo K_g ρ_g (systematicFactor δ_g X₁ X₂ ω)
  have hval : mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω =
      ω_b * condLossCurve K_b ρ_b (systematicFactor δ_b X₁ X₂ ω) +
        ω_g * condLossCurve K_g ρ_g (systematicFactor δ_g X₁ X₂ ω) := by
    simp [mixedLimitLoss_apply]
  rw [hval]
  rcases eq_or_lt_of_le hω_b with rfl | hwb
  · have hwg : ω_g = 1 := by linarith
    rw [hwg]; exact ⟨by linarith [hg.1], by linarith [hg.2]⟩
  · exact ⟨add_pos_of_pos_of_nonneg (mul_pos hwb hb.1) (mul_nonneg hω_g hg.1.le),
      by linarith [mul_lt_of_lt_one_right hwb hb.2, mul_le_of_le_one_right hω_g hg.2.le]⟩

private noncomputable def returnIndicatorAux (ρ δ K : ℝ) (s : ℝ × ℝ) (z : ℝ) : ℝ :=
  ({u : ℝ | u ≤ K}).indicator (1 : ℝ → ℝ)
    (ρ * √(1 - δ ^ 2) * s.1 + ρ * δ * s.2 + √(1 - ρ ^ 2) * z)

private lemma defaultEvent_indicator_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ρ δ K : ℝ) {X₁ X₁' X₂ X₂' Z Z' : Ω → ℝ} (h₁ : X₁ =ᵐ[P] X₁') (h₂ : X₂ =ᵐ[P] X₂')
    (hz : Z =ᵐ[P] Z') :
    (defaultEvent K (borrowerReturn ρ δ X₁ X₂ Z)).indicator (1 : Ω → ℝ) =ᵐ[P]
      (defaultEvent K (borrowerReturn ρ δ X₁' X₂' Z')).indicator (1 : Ω → ℝ) := by
  filter_upwards [h₁, h₂, hz] with ω hx₁ hx₂ hω
  have hmem : ω ∈ defaultEvent K (borrowerReturn ρ δ X₁ X₂ Z) ↔
      ω ∈ defaultEvent K (borrowerReturn ρ δ X₁' X₂' Z') := by
    simp only [mem_defaultEvent_iff, borrowerReturn_apply, hx₁, hx₂, hω]
  classical
  rw [Set.indicator_apply, Set.indicator_apply]
  exact if_congr hmem rfl rfl

private lemma stronglyMeasurable_returnIndicatorAux (ρ δ K : ℝ) :
    StronglyMeasurable (fun p : (ℝ × ℝ) × ℝ ↦ returnIndicatorAux ρ δ K p.1 p.2) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
      ρ * √(1 - δ ^ 2) * p.1.1 + ρ * δ * p.1.2 + √(1 - ρ ^ 2) * p.2) := by fun_prop
  have heq : (fun p : (ℝ × ℝ) × ℝ ↦ returnIndicatorAux ρ δ K p.1 p.2) =
      ({p : (ℝ × ℝ) × ℝ |
        ρ * √(1 - δ ^ 2) * p.1.1 + ρ * δ * p.1.2 + √(1 - ρ ^ 2) * p.2 ≤ K}).indicator 1 := by
    ext p; simp [returnIndicatorAux, Set.indicator_apply]
  rw [heq]; exact stronglyMeasurable_const.indicator (hm measurableSet_Iic)

private lemma integral_returnIndicatorAux {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (δ K : ℝ) (s : ℝ × ℝ) :
    ∫ z, returnIndicatorAux ρ δ K s z ∂(gaussianReal 0 1) =
      condLossCurve K ρ (√(1 - δ ^ 2) * s.1 + δ * s.2) := by
  have hs1r : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hρ.1, hρ.2])
  set x := √(1 - δ ^ 2) * s.1 + δ * s.2
  have hset : {z : ℝ | ρ * √(1 - δ ^ 2) * s.1 + ρ * δ * s.2 + √(1 - ρ ^ 2) * z ≤ K} =
      Set.Iic ((K - ρ * x) / √(1 - ρ ^ 2)) := by
    ext z; change _ ≤ K ↔ z ≤ _; rw [le_div_iff₀ hs1r]
    constructor <;> intro h <;> linarith [show ρ * x =
      ρ * √(1 - δ ^ 2) * s.1 + ρ * δ * s.2 by dsimp [x]; ring]
  have hind : (fun z : ℝ ↦ returnIndicatorAux ρ δ K s z) =
      (Set.Iic ((K - ρ * x) / √(1 - ρ ^ 2))).indicator (1 : ℝ → ℝ) := by
    rw [← hset]; ext z; simp [returnIndicatorAux, Set.indicator_apply]
  rw [hind, integral_indicator_one measurableSet_Iic, ← cdf_eq_real, condLossCurve_apply]

/-- Conditional expectation of a single obligor's default indicator given $(X_1, X_2)$ equals
$L_a(X^a) = \Phi((K - \rho X^a) / \sqrt{1 - \rho^2})$ almost everywhere. -/
theorem condExpGiven_defaultEvent_borrowerReturn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (δ K : ℝ)
    {X₁ X₂ Z : Ω → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hZ : HasLaw Z (gaussianReal 0 1) P) (hindep : Z ⟂ᵢ[P] (fun ω ↦ (X₁ ω, X₂ ω))) :
    condExpGiven (fun ω ↦ (X₁ ω, X₂ ω))
      ((defaultEvent K (borrowerReturn ρ δ X₁ X₂ Z)).indicator 1) P =ᵐ[P]
        fun ω ↦ condLossCurve K ρ (systematicFactor δ X₁ X₂ ω) := by
  set S : Ω → ℝ × ℝ := fun ω ↦ (X₁ ω, X₂ ω); have hS : Measurable S := hX₁.prodMk hX₂
  set Z' : Ω → ℝ := hZ.aemeasurable.mk Z
  have hZ'_m : Measurable Z' := hZ.aemeasurable.measurable_mk
  have hZZ' : Z =ᵐ[P] Z' := hZ.aemeasurable.ae_eq_mk
  have hD' : MeasurableSet (defaultEvent K (borrowerReturn ρ δ X₁ X₂ Z')) :=
    measurableSet_defaultEvent K (by simp only [borrowerReturn_def]; fun_prop)
  have heq : (defaultEvent K (borrowerReturn ρ δ X₁ X₂ Z')).indicator (1 : Ω → ℝ) =
      fun ω ↦ returnIndicatorAux ρ δ K (S ω) (Z' ω) := by
    ext ω; simp [returnIndicatorAux, defaultEvent_def, S, Set.indicator_apply]
  rw [condExpGiven_def]
  refine (condExp_congr_ae (defaultEvent_indicator_congr ρ δ K
    EventuallyEq.rfl EventuallyEq.rfl hZZ')).trans ?_
  rw [heq]
  filter_upwards [TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hS.comap_le (comap_measurable S) hZ'_m
    ((IndepFun_iff_Indep Z' S P).mp (hindep.congr hZZ' EventuallyEq.rfl))
    (stronglyMeasurable_returnIndicatorAux ρ δ K)
    (heq ▸ (memLp_indicator_one P hD' 1).integrable le_rfl)] with ω hω
  rw [hω, (hZ.congr hZZ'.symm).map_eq, integral_returnIndicatorAux hρ δ K (S ω)]
  simp only [S, systematicFactor_apply]

/-- Conditional covariance given $(X_1, X_2)$ of two obligors' default indicators vanishes almost
everywhere under independent Gaussian idiosyncratic shocks $Z_1, Z_2$ independent of
$(X_1, X_2)$. -/
theorem condCovGiven_defaultEvent_borrowerReturn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Set.Ico (0 : ℝ) 1)
    (hρ₂ : ρ₂ ∈ Set.Ico (0 : ℝ) 1) (δ₁ δ₂ K₁ K₂ : ℝ) {X₁ X₂ Z₁ Z₂ : Ω → ℝ}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hZ₁ : HasLaw Z₁ (gaussianReal 0 1) P)
    (hZ₂ : HasLaw Z₂ (gaussianReal 0 1) P) (hindep_Z : Z₁ ⟂ᵢ[P] Z₂)
    (hindep_sys : (fun ω ↦ (Z₁ ω, Z₂ ω)) ⟂ᵢ[P] (fun ω ↦ (X₁ ω, X₂ ω))) :
    condCovGiven (fun ω ↦ (X₁ ω, X₂ ω))
      ((defaultEvent K₁ (borrowerReturn ρ₁ δ₁ X₁ X₂ Z₁)).indicator 1)
      ((defaultEvent K₂ (borrowerReturn ρ₂ δ₂ X₁ X₂ Z₂)).indicator 1) P =ᵐ[P] 0 := by
  set S : Ω → ℝ × ℝ := fun ω ↦ (X₁ ω, X₂ ω); have hS : Measurable S := hX₁.prodMk hX₂
  set Z₁' := hZ₁.aemeasurable.mk Z₁; set Z₂' := hZ₂.aemeasurable.mk Z₂
  have hZ₁_m : Measurable Z₁' := hZ₁.aemeasurable.measurable_mk
  have hZ₂_m : Measurable Z₂' := hZ₂.aemeasurable.measurable_mk
  have hZ₁_ae : Z₁ =ᵐ[P] Z₁' := hZ₁.aemeasurable.ae_eq_mk
  have hZ₂_ae : Z₂ =ᵐ[P] Z₂' := hZ₂.aemeasurable.ae_eq_mk
  have hZ₁'_law : HasLaw Z₁' (gaussianReal 0 1) P := hZ₁.congr hZ₁_ae.symm
  have hZ₂'_law : HasLaw Z₂' (gaussianReal 0 1) P := hZ₂.congr hZ₂_ae.symm
  have hindep_sys' : (fun ω ↦ (Z₁' ω, Z₂' ω)) ⟂ᵢ[P] S :=
    hindep_sys.congr (by filter_upwards [hZ₁_ae, hZ₂_ae] with ω h₁ h₂; simp [h₁, h₂])
      EventuallyEq.rfl
  have hprod_law : HasLaw (fun ω ↦ (Z₁' ω, Z₂' ω))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hZ₁'_law hZ₂'_law).mp (hindep_Z.congr hZ₁_ae hZ₂_ae)
  set I₁' := (defaultEvent K₁ (borrowerReturn ρ₁ δ₁ X₁ X₂ Z₁')).indicator (1 : Ω → ℝ)
  set I₂' := (defaultEvent K₂ (borrowerReturn ρ₂ δ₂ X₁ X₂ Z₂')).indicator (1 : Ω → ℝ)
  have hL2_1 : MemLp I₁' 2 P := memLp_indicator_one P
    (measurableSet_defaultEvent K₁ (by simp only [borrowerReturn_def]; fun_prop)) 2
  have hL2_2 : MemLp I₂' 2 P := memLp_indicator_one P
    (measurableSet_defaultEvent K₂ (by simp only [borrowerReturn_def]; fun_prop)) 2
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    returnIndicatorAux ρ₁ δ₁ K₁ p.1 p.2.1 * returnIndicatorAux ρ₂ δ₂ K₂ p.1 p.2.2
  have hF_sm : StronglyMeasurable F :=
    ((stronglyMeasurable_returnIndicatorAux ρ₁ δ₁ K₁).comp_measurable
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      ((stronglyMeasurable_returnIndicatorAux ρ₂ δ₂ K₂).comp_measurable
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hI_eq : I₁' * I₂' = fun ω ↦ F (S ω, (Z₁' ω, Z₂' ω)) := by
    ext ω; simp [I₁', I₂', F, returnIndicatorAux, defaultEvent_def, S, Set.indicator_apply]
  rw [condCovGiven_def]
  refine (condCov_congr_ae
    (defaultEvent_indicator_congr ρ₁ δ₁ K₁ EventuallyEq.rfl EventuallyEq.rfl hZ₁_ae)
    (defaultEvent_indicator_congr ρ₂ δ₂ K₂ EventuallyEq.rfl EventuallyEq.rfl hZ₂_ae)).trans ?_
  refine (condCov_ae_eq_condExp_mul_sub_mul_condExp hS.comap_le hL2_1 hL2_2).trans ?_
  rw [hI_eq]
  filter_upwards [TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      hS.comap_le (comap_measurable S) (hZ₁_m.prodMk hZ₂_m)
      ((IndepFun_iff_Indep _ S P).mp hindep_sys') hF_sm (hI_eq ▸ hL2_1.integrable_mul hL2_2),
    condExpGiven_defaultEvent_borrowerReturn hρ₁ δ₁ K₁ hX₁ hX₂ hZ₁'_law
      (hindep_sys'.comp measurable_fst measurable_id),
    condExpGiven_defaultEvent_borrowerReturn hρ₂ δ₂ K₂ hX₁ hX₂ hZ₂'_law
      (hindep_sys'.comp measurable_snd measurable_id)] with ω h₁₂ h₁ h₂
  rw [condExpGiven_def] at h₁ h₂; simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply]
  rw [h₁₂, h₁, h₂, hprod_law.map_eq,
    integral_prod_mul (fun z₁ ↦ returnIndicatorAux ρ₁ δ₁ K₁ (S ω) z₁)
      (fun z₂ ↦ returnIndicatorAux ρ₂ δ₂ K₂ (S ω) z₂),
    integral_returnIndicatorAux hρ₁ δ₁ K₁ (S ω), integral_returnIndicatorAux hρ₂ δ₂ K₂ (S ω)]
  simp only [S, systematicFactor_apply]; ring

/-- Expected conditional covariance of two obligors' default indicators vanishes when their
idiosyncratic Gaussian shocks are independent of each other and of $(X_1, X_2)$. -/
theorem integral_condCovGiven_defaultEvent_borrowerReturn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Set.Ico (0 : ℝ) 1)
    (hρ₂ : ρ₂ ∈ Set.Ico (0 : ℝ) 1) (δ₁ δ₂ K₁ K₂ : ℝ) {X₁ X₂ Z₁ Z₂ : Ω → ℝ}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hZ₁ : HasLaw Z₁ (gaussianReal 0 1) P)
    (hZ₂ : HasLaw Z₂ (gaussianReal 0 1) P) (hindep_Z : Z₁ ⟂ᵢ[P] Z₂)
    (hindep_sys : (fun ω ↦ (Z₁ ω, Z₂ ω)) ⟂ᵢ[P] (fun ω ↦ (X₁ ω, X₂ ω))) :
    ∫ ω, condCovGiven (fun ω' ↦ (X₁ ω', X₂ ω'))
      ((defaultEvent K₁ (borrowerReturn ρ₁ δ₁ X₁ X₂ Z₁)).indicator 1)
      ((defaultEvent K₂ (borrowerReturn ρ₂ δ₂ X₁ X₂ Z₂)).indicator 1) P ω ∂P = 0 := by
  rw [integral_congr_ae (condCovGiven_defaultEvent_borrowerReturn hρ₁ hρ₂ δ₁ δ₂ K₁ K₂
    hX₁ hX₂ hZ₁ hZ₂ hindep_Z hindep_sys)]; simp

private lemma greenBrownLoss_borrower_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_b N_g : ℕ} (u_b : Fin N_b → ℝ) (u_g : Fin N_g → ℝ) (K_b K_g ρ_b ρ_g δ_b δ_g : ℝ)
    {X₁ X₁' X₂ X₂' : Ω → ℝ} {Z_b Z_b' : Fin N_b → Ω → ℝ} {Z_g Z_g' : Fin N_g → Ω → ℝ}
    (h₁ : X₁ =ᵐ[P] X₁') (h₂ : X₂ =ᵐ[P] X₂')
    (hb : ∀ i, Z_b i =ᵐ[P] Z_b' i) (hg : ∀ j, Z_g j =ᵐ[P] Z_g' j) :
    greenBrownLoss u_b u_g (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i)))
      (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j))) =ᵐ[P]
    greenBrownLoss u_b u_g (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁' X₂' (Z_b' i)))
      (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁' X₂' (Z_g' j))) := by
  filter_upwards [eventually_all.mpr fun i ↦ defaultEvent_indicator_congr ρ_b δ_b K_b h₁ h₂ (hb i),
    eventually_all.mpr fun j ↦ defaultEvent_indicator_congr ρ_g δ_g K_g h₁ h₂ (hg j)]
    with ω hωb hωg
  simp only [greenBrownLoss_apply]; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [hωb i]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [hωg j]

/-- Finite-$(N_b, N_g)$ conditional expectation of the partitioned portfolio loss given
$(X_1, X_2)$ equals `mixedLimitLoss (segmentExposure u_b) (segmentExposure u_g)` almost
everywhere. -/
theorem condExpGiven_greenBrownLoss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_b N_g : ℕ} (u_b : Fin N_b → ℝ) (u_g : Fin N_g → ℝ)
    (K_b K_g : ℝ) {ρ_b ρ_g : ℝ} (hρ_b : ρ_b ∈ Set.Ico (0 : ℝ) 1)
    (hρ_g : ρ_g ∈ Set.Ico (0 : ℝ) 1) (δ_b δ_g : ℝ) {X₁ X₂ : Ω → ℝ}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    {Z_b : Fin N_b → Ω → ℝ} {Z_g : Fin N_g → Ω → ℝ}
    (hZ_b : ∀ i, HasLaw (Z_b i) (gaussianReal 0 1) P)
    (hZ_g : ∀ j, HasLaw (Z_g j) (gaussianReal 0 1) P)
    (hindep_b : ∀ i, Z_b i ⟂ᵢ[P] (fun ω ↦ (X₁ ω, X₂ ω)))
    (hindep_g : ∀ j, Z_g j ⟂ᵢ[P] (fun ω ↦ (X₁ ω, X₂ ω))) :
    condExpGiven (fun ω ↦ (X₁ ω, X₂ ω))
      (greenBrownLoss u_b u_g (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i)))
        (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j)))) P =ᵐ[P]
      mixedLimitLoss (segmentExposure u_b) (segmentExposure u_g) K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ := by
  set S : Ω → ℝ × ℝ := fun ω ↦ (X₁ ω, X₂ ω)
  set Z_b' : Fin N_b → Ω → ℝ := fun i ↦ (hZ_b i).aemeasurable.mk (Z_b i)
  set Z_g' : Fin N_g → Ω → ℝ := fun j ↦ (hZ_g j).aemeasurable.mk (Z_g j)
  have hZb_ae : ∀ i, Z_b i =ᵐ[P] Z_b' i := fun i ↦ (hZ_b i).aemeasurable.ae_eq_mk
  have hZg_ae : ∀ j, Z_g j =ᵐ[P] Z_g' j := fun j ↦ (hZ_g j).aemeasurable.ae_eq_mk
  set D_b' := fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b' i))
  set D_g' := fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g' j))
  have hDb_m : ∀ i, MeasurableSet (D_b' i) := fun i ↦ by
    have hZm : Measurable (Z_b' i) := (hZ_b i).aemeasurable.measurable_mk
    exact measurableSet_defaultEvent K_b (by simp only [borrowerReturn_def]; fun_prop)
  have hDg_m : ∀ j, MeasurableSet (D_g' j) := fun j ↦ by
    have hZm : Measurable (Z_g' j) := (hZ_g j).aemeasurable.measurable_mk
    exact measurableSet_defaultEvent K_g (by simp only [borrowerReturn_def]; fun_prop)
  rw [condExpGiven_def]
  refine (condExp_congr_ae (greenBrownLoss_borrower_congr u_b u_g K_b K_g ρ_b ρ_g δ_b δ_g
    EventuallyEq.rfl EventuallyEq.rfl hZb_ae hZg_ae)).trans ?_
  rw [← condExpGiven_def]
  filter_upwards [condExpGiven_greenBrownLoss_sum P u_b u_g X₁ X₂ hDb_m hDg_m,
    eventually_all.mpr fun i ↦ condExpGiven_defaultEvent_borrowerReturn hρ_b δ_b K_b hX₁ hX₂
      ((hZ_b i).congr (hZb_ae i).symm) ((hindep_b i).congr (hZb_ae i) EventuallyEq.rfl),
    eventually_all.mpr fun j ↦ condExpGiven_defaultEvent_borrowerReturn hρ_g δ_g K_g hX₁ hX₂
      ((hZ_g j).congr (hZg_ae j).symm) ((hindep_g j).congr (hZg_ae j) EventuallyEq.rfl)]
    with ω hsum hb hg
  rw [hsum, Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
  have hsum_b : (∑ i : Fin N_b, u_b i * condExpGiven S ((D_b' i).indicator 1) P ω) =
      segmentExposure u_b * condLossCurve K_b ρ_b (systematicFactor δ_b X₁ X₂ ω) := by
    rw [segmentExposure_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hb i]
  have hsum_g : (∑ j : Fin N_g, u_g j * condExpGiven S ((D_g' j).indicator 1) P ω) =
      segmentExposure u_g * condLossCurve K_g ρ_g (systematicFactor δ_g X₁ X₂ ω) := by
    rw [segmentExposure_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hg j]
  rw [hsum_b, hsum_g]; simp [mixedLimitLoss_apply]

/-- Under uniform per-segment exposure weights $\omega_b / N_b$ and $\omega_g / N_g$
($N_b, N_g > 0$), the finite-portfolio conditional expectation given $(X_1, X_2)$ equals
`mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂` almost everywhere. -/
theorem condExpGiven_greenBrownLoss_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_b N_g : ℕ} (hNb : 0 < N_b) (hNg : 0 < N_g)
    (ω_b ω_g K_b K_g : ℝ) {ρ_b ρ_g : ℝ} (hρ_b : ρ_b ∈ Set.Ico (0 : ℝ) 1)
    (hρ_g : ρ_g ∈ Set.Ico (0 : ℝ) 1) (δ_b δ_g : ℝ) {X₁ X₂ : Ω → ℝ}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    {Z_b : Fin N_b → Ω → ℝ} {Z_g : Fin N_g → Ω → ℝ}
    (hZ_b : ∀ i, HasLaw (Z_b i) (gaussianReal 0 1) P)
    (hZ_g : ∀ j, HasLaw (Z_g j) (gaussianReal 0 1) P)
    (hindep_b : ∀ i, Z_b i ⟂ᵢ[P] (fun ω ↦ (X₁ ω, X₂ ω)))
    (hindep_g : ∀ j, Z_g j ⟂ᵢ[P] (fun ω ↦ (X₁ ω, X₂ ω))) :
    condExpGiven (fun ω ↦ (X₁ ω, X₂ ω))
      (greenBrownLoss (fun _ : Fin N_b ↦ ω_b / (N_b : ℝ)) (fun _ : Fin N_g ↦ ω_g / (N_g : ℝ))
        (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i)))
        (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j)))) P =ᵐ[P]
      mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ := by
  simpa [segmentExposure_const hNb ω_b, segmentExposure_const hNg ω_g] using
    condExpGiven_greenBrownLoss (fun _ : Fin N_b ↦ ω_b / (N_b : ℝ))
      (fun _ : Fin N_g ↦ ω_g / (N_g : ℝ)) K_b K_g hρ_b hρ_g δ_b δ_g hX₁ hX₂
      hZ_b hZ_g hindep_b hindep_g

/-! ### Uniform-Segment Convergence to `mixedLimitLoss` and CDF Continuity -/

private lemma integral_greenBrownLoss_const_sub_mixedLimitLoss_sq_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N_b N_g : ℕ}
    (hNb : 0 < N_b) (hNg : 0 < N_g) (ω_b ω_g K_b K_g : ℝ) {ρ_b ρ_g : ℝ}
    (hρ_b : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρ_g : ρ_g ∈ Set.Ico (0 : ℝ) 1) (δ_b δ_g : ℝ)
    {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    {Z_b : Fin N_b → Ω → ℝ} {Z_g : Fin N_g → Ω → ℝ}
    (hZ_b : ∀ i, HasLaw (Z_b i) (gaussianReal 0 1) P)
    (hZ_g : ∀ j, HasLaw (Z_g j) (gaussianReal 0 1) P)
    (hindep_Z : iIndepFun (Sum.elim Z_b Z_g) P)
    (hindep_sys : (fun ω (p : Fin N_b ⊕ Fin N_g) ↦ Sum.elim Z_b Z_g p ω) ⟂ᵢ[P]
      (fun ω ↦ (X₁ ω, X₂ ω))) :
    ∫ ω, (greenBrownLoss (fun _ : Fin N_b ↦ ω_b / (N_b : ℝ)) (fun _ : Fin N_g ↦ ω_g / (N_g : ℝ))
        (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i)))
        (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j))) ω -
      mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω) ^ 2 ∂P ≤
        (1 / 4 : ℝ) * (ω_b ^ 2 / (N_b : ℝ) + ω_g ^ 2 / (N_g : ℝ)) := by
  set X₁' := hX₁.mk X₁; set X₂' := hX₂.mk X₂
  set Z_b' : Fin N_b → Ω → ℝ := fun i ↦ (hZ_b i).aemeasurable.mk (Z_b i)
  set Z_g' : Fin N_g → Ω → ℝ := fun j ↦ (hZ_g j).aemeasurable.mk (Z_g j)
  have hX₁_m : Measurable X₁' := hX₁.measurable_mk
  have hX₂_m : Measurable X₂' := hX₂.measurable_mk
  have hZb_ae : ∀ i, Z_b i =ᵐ[P] Z_b' i := fun i ↦ (hZ_b i).aemeasurable.ae_eq_mk
  have hZg_ae : ∀ j, Z_g j =ᵐ[P] Z_g' j := fun j ↦ (hZ_g j).aemeasurable.ae_eq_mk
  have hZb'_law : ∀ i, HasLaw (Z_b' i) (gaussianReal 0 1) P :=
    fun i ↦ (hZ_b i).congr (hZb_ae i).symm
  have hZg'_law : ∀ j, HasLaw (Z_g' j) (gaussianReal 0 1) P :=
    fun j ↦ (hZ_g j).congr (hZg_ae j).symm
  have hZ_sum_ae : ∀ p : Fin N_b ⊕ Fin N_g, Sum.elim Z_b Z_g p =ᵐ[P] Sum.elim Z_b' Z_g' p :=
    Sum.rec hZb_ae hZg_ae
  have hindep_Z' : iIndepFun (Sum.elim Z_b' Z_g') P := (iIndepFun_congr hZ_sum_ae).mp hindep_Z
  have hindep_sys' : (fun ω (p : Fin N_b ⊕ Fin N_g) ↦ Sum.elim Z_b' Z_g' p ω) ⟂ᵢ[P]
      (fun ω ↦ (X₁' ω, X₂' ω)) :=
    hindep_sys.congr ((eventually_all.mpr hZ_sum_ae).mono fun ω hω ↦ funext fun p ↦ hω p)
      (hX₁.ae_eq_mk.mp (hX₂.ae_eq_mk.mono fun _ h₂ h₁ ↦ by simp [X₁', X₂', h₁, h₂]))
  set u_b := fun _ : Fin N_b ↦ ω_b / (N_b : ℝ); set u_g := fun _ : Fin N_g ↦ ω_g / (N_g : ℝ)
  set D_b' := fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁' X₂' (Z_b' i))
  set D_g' := fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁' X₂' (Z_g' j))
  have hDb_m : ∀ i, MeasurableSet (D_b' i) := fun i ↦ by
    have hZm : Measurable (Z_b' i) := (hZ_b i).aemeasurable.measurable_mk
    exact measurableSet_defaultEvent K_b (by simp only [borrowerReturn_def]; fun_prop)
  have hDg_m : ∀ j, MeasurableSet (D_g' j) := fun j ↦ by
    have hZm : Measurable (Z_g' j) := (hZ_g j).aemeasurable.measurable_mk
    exact measurableSet_defaultEvent K_g (by simp only [borrowerReturn_def]; fun_prop)
  have hce := condExpGiven_greenBrownLoss_const hNb hNg ω_b ω_g K_b K_g hρ_b hρ_g δ_b δ_g
    hX₁_m hX₂_m hZb'_law hZg'_law
    (fun i ↦ hindep_sys'.comp (measurable_pi_apply (Sum.inl i)) measurable_id)
    (fun j ↦ hindep_sys'.comp (measurable_pi_apply (Sum.inr j)) measurable_id)
  have hae_sq : (fun ω ↦ (greenBrownLoss u_b u_g
        (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i)))
        (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j))) ω -
      mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω) ^ 2) =ᵐ[P]
      fun ω ↦ (greenBrownLoss u_b u_g D_b' D_g' ω -
        condExpGiven (fun ω' ↦ (X₁' ω', X₂' ω')) (greenBrownLoss u_b u_g D_b' D_g') P ω) ^ 2 := by
    filter_upwards [greenBrownLoss_borrower_congr u_b u_g K_b K_g ρ_b ρ_g δ_b δ_g
      hX₁.ae_eq_mk hX₂.ae_eq_mk hZb_ae hZg_ae, hX₁.ae_eq_mk, hX₂.ae_eq_mk, hce]
      with ω hL hx₁ hx₂ hceω
    have hM : mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω =
        mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁' X₂' ω := by simp [X₁', X₂', hx₁, hx₂]
    rw [hL, hM, ← hceω]
  rw [integral_congr_ae hae_sq]
  have hcov : ∀ p q : Fin N_b ⊕ Fin N_g, p ≠ q →
      ∫ ω, condCovGiven (fun ω' ↦ (X₁' ω', X₂' ω'))
        ((Sum.elim D_b' D_g' p).indicator 1) ((Sum.elim D_b' D_g' q).indicator 1) P ω ∂P = 0 := by
    intro p q hpq
    have hpair := hindep_sys'.comp ((measurable_pi_apply p).prodMk (measurable_pi_apply q))
      measurable_id
    have hZZ := hindep_Z'.indepFun hpq
    cases p <;> cases q <;> exact integral_condCovGiven_defaultEvent_borrowerReturn ‹_› ‹_›
      _ _ _ _ hX₁_m hX₂_m (by solve_by_elim) (by solve_by_elim) hZZ hpair
  simpa [u_b, u_g, herfindahlIndex_const hNb ω_b, herfindahlIndex_const hNg ω_g] using
    integral_greenBrownLoss_sub_condExp_sq_le P u_b u_g hX₁_m hX₂_m hDb_m hDg_m hcov

private lemma continuous_condLossCurve (K ρ : ℝ) : Continuous (condLossCurve K ρ) := by
  have hcdf : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) x).continuousAt
  rw [condLossCurve_def]; exact hcdf.comp (by rw [condDefaultThreshold_def]; fun_prop)

private lemma memLp_greenBrownLoss_borrower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N_b N_g : ℕ} (u_b : Fin N_b → ℝ) (u_g : Fin N_g → ℝ)
    (K_b K_g ρ_b ρ_g δ_b δ_g : ℝ) {X₁ X₂ : Ω → ℝ}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    {Z_b : Fin N_b → Ω → ℝ} {Z_g : Fin N_g → Ω → ℝ}
    (hZ_b : ∀ i, AEMeasurable (Z_b i) P) (hZ_g : ∀ j, AEMeasurable (Z_g j) P) (p : ℝ≥0∞) :
    MemLp (greenBrownLoss u_b u_g
      (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i)))
      (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j)))) p P :=
  memLp_greenBrownLoss P u_b u_g
    (fun i ↦ by
      have hm : AEMeasurable (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i)) P := by
        have := hZ_b i; rw [borrowerReturn_def]; fun_prop
      rw [defaultEvent_def]; exact hm.nullMeasurable measurableSet_Iic)
    (fun j ↦ by
      have hm : AEMeasurable (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j)) P := by
        have := hZ_g j; rw [borrowerReturn_def]; fun_prop
      rw [defaultEvent_def]; exact hm.nullMeasurable measurableSet_Iic) p

private lemma memLp_mixedLimitLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g : ℝ)
    {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (p : ℝ≥0∞) :
    MemLp (mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂) p P := by
  have hseg : ∀ (K ρ δ : ℝ), MemLp (fun ω ↦ condLossCurve K ρ (systematicFactor δ X₁ X₂ ω)) p P :=
    fun K ρ δ ↦ by
      have hsys : AEMeasurable (systematicFactor δ X₁ X₂) P := by
        rw [systematicFactor_def]; fun_prop
      refine MemLp.of_bound
        (((continuous_condLossCurve K ρ).measurable.comp_aemeasurable hsys).aestronglyMeasurable)
        1 (Eventually.of_forall fun ω ↦ ?_)
      have hIcc := condLossCurve_mem_Icc K ρ (systematicFactor δ X₁ X₂ ω)
      rw [Real.norm_of_nonneg hIcc.1]; exact hIcc.2
  rw [mixedLimitLoss_def]
  exact ((hseg K_b ρ_b δ_b).const_mul ω_b).add ((hseg K_g ρ_g δ_g).const_mul ω_g)

section UniformConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (ω_b ω_g K_b K_g : ℝ) {ρ_b ρ_g : ℝ} {X₁ X₂ : Ω → ℝ}
  {Z_b : (N : ℕ × ℕ) → Fin N.1 → Ω → ℝ} {Z_g : (N : ℕ × ℕ) → Fin N.2 → Ω → ℝ}

/-- Quadratic-mean convergence of uniform-segment green–brown portfolio loss to
`mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂` as $(N_b, N_g) \to \infty$. -/
theorem greenBrownLoss_const_tendsto_l2 (hρ_b : ρ_b ∈ Set.Ico (0 : ℝ) 1)
    (hρ_g : ρ_g ∈ Set.Ico (0 : ℝ) 1) (δ_b δ_g : ℝ)
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hZ_b : ∀ N i, HasLaw (Z_b N i) (gaussianReal 0 1) P)
    (hZ_g : ∀ N j, HasLaw (Z_g N j) (gaussianReal 0 1) P)
    (hindep_Z : ∀ N, iIndepFun (Sum.elim (Z_b N) (Z_g N)) P)
    (hindep_sys : ∀ N, (fun ω (p : Fin N.1 ⊕ Fin N.2) ↦ Sum.elim (Z_b N) (Z_g N) p ω) ⟂ᵢ[P]
      (fun ω ↦ (X₁ ω, X₂ ω))) :
    Tendsto (fun N : ℕ × ℕ ↦
      ∫ ω, (greenBrownLoss (fun _ : Fin N.1 ↦ ω_b / (N.1 : ℝ)) (fun _ : Fin N.2 ↦ ω_g / (N.2 : ℝ))
          (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b N i)))
          (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g N j))) ω -
        mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have hfst : Tendsto Prod.fst (atTop : Filter (ℕ × ℕ)) atTop :=
    (@prod_atTop_atTop_eq ℕ ℕ _ _) ▸ tendsto_fst
  have hsnd : Tendsto Prod.snd (atTop : Filter (ℕ × ℕ)) atTop :=
    (@prod_atTop_atTop_eq ℕ ℕ _ _) ▸ tendsto_snd
  have hb : Tendsto (fun N : ℕ × ℕ ↦ ω_b ^ 2 / (N.1 : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hfst)).const_mul (ω_b ^ 2)
  have hg : Tendsto (fun N : ℕ × ℕ ↦ ω_g ^ 2 / (N.2 : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsnd)).const_mul (ω_g ^ 2)
  have hlim : Tendsto
      (fun N : ℕ × ℕ ↦ (1 / 4 : ℝ) * (ω_b ^ 2 / (N.1 : ℝ) + ω_g ^ 2 / (N.2 : ℝ))) atTop (𝓝 0) := by
    have h0 := (hb.add hg).const_mul (1 / 4 : ℝ)
    rwa [add_zero, mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1, 1)] with N hN
  exact integral_greenBrownLoss_const_sub_mixedLimitLoss_sq_le hN.1 hN.2 ω_b ω_g K_b K_g
    hρ_b hρ_g δ_b δ_g hX₁ hX₂ (hZ_b N) (hZ_g N) (hindep_Z N) (hindep_sys N)

/-- Convergence in probability of uniform-segment green–brown portfolio loss to
`mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂` as $(N_b, N_g) \to \infty$. -/
theorem greenBrownLoss_const_tendstoInMeasure (hρ_b : ρ_b ∈ Set.Ico (0 : ℝ) 1)
    (hρ_g : ρ_g ∈ Set.Ico (0 : ℝ) 1) (δ_b δ_g : ℝ)
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hZ_b : ∀ N i, HasLaw (Z_b N i) (gaussianReal 0 1) P)
    (hZ_g : ∀ N j, HasLaw (Z_g N j) (gaussianReal 0 1) P)
    (hindep_Z : ∀ N, iIndepFun (Sum.elim (Z_b N) (Z_g N)) P)
    (hindep_sys : ∀ N, (fun ω (p : Fin N.1 ⊕ Fin N.2) ↦ Sum.elim (Z_b N) (Z_g N) p ω) ⟂ᵢ[P]
      (fun ω ↦ (X₁ ω, X₂ ω))) :
    TendstoInMeasure P
      (fun N : ℕ × ℕ ↦ greenBrownLoss (fun _ : Fin N.1 ↦ ω_b / (N.1 : ℝ))
        (fun _ : Fin N.2 ↦ ω_g / (N.2 : ℝ))
        (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b N i)))
        (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g N j))))
      atTop (mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂) := by
  have hzero : TendstoInMeasure P
      (fun N : ℕ × ℕ ↦ fun ω ↦ greenBrownLoss (fun _ : Fin N.1 ↦ ω_b / (N.1 : ℝ))
          (fun _ : Fin N.2 ↦ ω_g / (N.2 : ℝ))
          (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b N i)))
          (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g N j))) ω -
        mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω) atTop 0 :=
    tendstoInMeasure_zero_of_tendsto_l2
      (fun N ↦ (memLp_greenBrownLoss_borrower P _ _ K_b K_g ρ_b ρ_g δ_b δ_g hX₁ hX₂
        (fun i ↦ (hZ_b N i).aemeasurable) (fun j ↦ (hZ_g N j).aemeasurable) 2).sub
        (memLp_mixedLimitLoss P ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g hX₁ hX₂ 2))
      (greenBrownLoss_const_tendsto_l2 ω_b ω_g K_b K_g hρ_b hρ_g δ_b δ_g hX₁ hX₂
        hZ_b hZ_g hindep_Z hindep_sys)
  rw [tendstoInMeasure_iff_norm] at hzero ⊢
  exact fun ε hε ↦ by simpa only [Pi.zero_apply, sub_zero] using hzero ε hε

/-- Convergence of finite-portfolio cumulative loss probabilities
$\mathbb{P}(L^N(\mathbf{u}) \le \ell) \to
\mathbb{P}(L^{\mathrm{mix}}_{\omega_b, \omega_g} \le \ell)$ at every continuity point $\ell$ of
the cumulative distribution function of `mixedLimitLoss`. -/
theorem greenBrownLoss_const_tendsto_cdf_of_continuousAt (hρ_b : ρ_b ∈ Set.Ico (0 : ℝ) 1)
    (hρ_g : ρ_g ∈ Set.Ico (0 : ℝ) 1) (δ_b δ_g : ℝ)
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hZ_b : ∀ N i, HasLaw (Z_b N i) (gaussianReal 0 1) P)
    (hZ_g : ∀ N j, HasLaw (Z_g N j) (gaussianReal 0 1) P)
    (hindep_Z : ∀ N, iIndepFun (Sum.elim (Z_b N) (Z_g N)) P)
    (hindep_sys : ∀ N, (fun ω (p : Fin N.1 ⊕ Fin N.2) ↦ Sum.elim (Z_b N) (Z_g N) p ω) ⟂ᵢ[P]
      (fun ω ↦ (X₁ ω, X₂ ω)))
    {ℓ : ℝ} (hcont : ContinuousAt
      (cdf (P.map (mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂))) ℓ) :
    Tendsto (fun N : ℕ × ℕ ↦ P.real {ω |
      greenBrownLoss (fun _ : Fin N.1 ↦ ω_b / (N.1 : ℝ)) (fun _ : Fin N.2 ↦ ω_g / (N.2 : ℝ))
        (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b N i)))
        (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g N j))) ω ≤ ℓ})
      atTop (𝓝 (P.real {ω | mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω ≤ ℓ})) := by
  set L_N : ℕ × ℕ → Ω → ℝ := fun N ↦ greenBrownLoss (fun _ : Fin N.1 ↦ ω_b / (N.1 : ℝ))
    (fun _ : Fin N.2 ↦ ω_g / (N.2 : ℝ))
    (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b N i)))
    (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g N j)))
  set L_mix : Ω → ℝ := mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂
  have hLN_m : ∀ N, AEMeasurable (L_N N) P := fun N ↦
    (memLp_greenBrownLoss_borrower P _ _ K_b K_g ρ_b ρ_g δ_b δ_g hX₁ hX₂
      (fun i ↦ (hZ_b N i).aemeasurable) (fun j ↦ (hZ_g N j).aemeasurable) 1).aestronglyMeasurable
      |>.aemeasurable
  have hLmix_m : AEMeasurable L_mix P :=
    (memLp_mixedLimitLoss P ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g hX₁ hX₂ 1).aestronglyMeasurable
      |>.aemeasurable
  have hcdf := ((greenBrownLoss_const_tendstoInMeasure ω_b ω_g K_b K_g hρ_b hρ_g δ_b δ_g hX₁ hX₂
    hZ_b hZ_g hindep_Z hindep_sys).tendstoInDistribution hLN_m).tendsto_cdf_of_continuousAt hcont
  rw [Measure.cdf_map P L_mix hLmix_m ℓ] at hcdf
  exact hcdf.congr fun N ↦ Measure.cdf_map P (L_N N) (hLN_m N) ℓ

end UniformConvergence

private lemma antitone_condLossCurve_fst (K : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (δ x₂ : ℝ) :
    Antitone (fun x₁ : ℝ ↦ condLossCurve K ρ (√(1 - δ ^ 2) * x₁ + δ * x₂)) := by
  intro a b hab; dsimp only; rw [condLossCurve_apply, condLossCurve_apply]
  refine monotone_cdf (gaussianReal 0 1) (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h1 : √(1 - δ ^ 2) * a ≤ √(1 - δ ^ 2) * b :=
    mul_le_mul_of_nonneg_left hab (Real.sqrt_nonneg _)
  linarith [mul_le_mul_of_nonneg_left (by linarith : √(1 - δ ^ 2) * a + δ * x₂ ≤
    √(1 - δ ^ 2) * b + δ * x₂) hρ.1]

private lemma strictAnti_condLossCurve_fst (K : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) (x₂ : ℝ) :
    StrictAnti (fun x₁ : ℝ ↦ condLossCurve K ρ (√(1 - δ ^ 2) * x₁ + δ * x₂)) := by
  intro a b hab; dsimp only; rw [condLossCurve_apply, condLossCurve_apply]
  have h1r : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have h1d : 0 < √(1 - δ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hδ.1, hδ.2])
  refine TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    (div_lt_div_of_pos_right ?_ h1r)
  have h1 : √(1 - δ ^ 2) * a < √(1 - δ ^ 2) * b := mul_lt_mul_of_pos_left hab h1d
  linarith [mul_lt_mul_of_pos_left (by linarith : √(1 - δ ^ 2) * a + δ * x₂ <
    √(1 - δ ^ 2) * b + δ * x₂) hρ0]

private lemma strictAnti_mixedLimitSurface_fst {ω_b ω_g : ℝ} (hω_b : 0 ≤ ω_b) (hω_g : 0 ≤ ω_g)
    (K_b K_g : ℝ) {ρ_b ρ_g : ℝ} (hρ_b : ρ_b ∈ Set.Ico (0 : ℝ) 1)
    (hρ_g : ρ_g ∈ Set.Ico (0 : ℝ) 1) {δ_b δ_g : ℝ}
    (hδ_b : δ_b ∈ Set.Ioo (-1 : ℝ) 1) (hδ_g : δ_g ∈ Set.Ioo (-1 : ℝ) 1)
    (hpos : 0 < ω_b * ρ_b + ω_g * ρ_g) (x₂ : ℝ) :
    StrictAnti (fun x₁ : ℝ ↦
      ω_b * condLossCurve K_b ρ_b (√(1 - δ_b ^ 2) * x₁ + δ_b * x₂) +
        ω_g * condLossCurve K_g ρ_g (√(1 - δ_g ^ 2) * x₁ + δ_g * x₂)) := by
  have hcase : (0 < ω_b ∧ 0 < ρ_b) ∨ (0 < ω_g ∧ 0 < ρ_g) := by
    by_contra! hnot; rcases hnot with ⟨hb, hg⟩
    have hb0 : ω_b * ρ_b ≤ 0 := by
      rcases eq_or_lt_of_le hω_b with rfl | hwb; · simp
      · exact mul_nonpos_of_nonneg_of_nonpos hwb.le (hb hwb)
    have hg0 : ω_g * ρ_g ≤ 0 := by
      rcases eq_or_lt_of_le hω_g with rfl | hwg; · simp
      · exact mul_nonpos_of_nonneg_of_nonpos hwg.le (hg hwg)
    linarith
  rcases hcase with ⟨hwb, hrb⟩ | ⟨hwg, hrg⟩
  · exact ((strictAnti_condLossCurve_fst K_b hrb hρ_b.2 hδ_b x₂).const_mul hwb).add_antitone
      ((antitone_condLossCurve_fst K_g hρ_g δ_g x₂).const_mul hω_g)
  · exact ((antitone_condLossCurve_fst K_b hρ_b δ_b x₂).const_mul hω_b).add_strictAnti
      ((strictAnti_condLossCurve_fst K_g hrg hρ_g.2 hδ_g x₂).const_mul hwg)

/-- When $\omega_b, \omega_g \ge 0$, $\rho_b, \rho_g \in [0, 1)$, $\delta_b, \delta_g \in (-1, 1)$,
and $\omega_b \rho_b + \omega_g \rho_g > 0$, the law of `mixedLimitLoss` under independent
$X_1 \sim \mathcal{N}(0, 1)$ and $X_2$ is atomless, so its cumulative distribution function is
continuous on $\mathbb{R}$. -/
theorem continuous_cdf_mixedLimitLoss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω_b ω_g : ℝ} (hω_b : 0 ≤ ω_b) (hω_g : 0 ≤ ω_g) (K_b K_g : ℝ)
    {ρ_b ρ_g : ℝ} (hρ_b : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρ_g : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    {δ_b δ_g : ℝ} (hδ_b : δ_b ∈ Set.Ioo (-1 : ℝ) 1) (hδ_g : δ_g ∈ Set.Ioo (-1 : ℝ) 1)
    (hpos : 0 < ω_b * ρ_b + ω_g * ρ_g) {X₁ X₂ : Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.foldedNormalMeasure 0 1) P) (hindep_X : X₁ ⟂ᵢ[P] X₂) :
    Continuous (cdf (P.map (mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂))) := by
  have : IsProbabilityMeasure P := hX₁.isProbabilityMeasure
  have : IsProbabilityMeasure (TauCeti.Probability.foldedNormalMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_foldedNormalMeasure 0 zero_lt_one
  have hprod : HasLaw (fun ω ↦ (X₁ ω, X₂ ω))
      ((gaussianReal 0 1).prod (TauCeti.Probability.foldedNormalMeasure 0 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX₁ hX₂).mp hindep_X
  let G : ℝ × ℝ → ℝ := fun p ↦
    ω_b * condLossCurve K_b ρ_b (√(1 - δ_b ^ 2) * p.1 + δ_b * p.2) +
      ω_g * condLossCurve K_g ρ_g (√(1 - δ_g ^ 2) * p.1 + δ_g * p.2)
  have hG_cont : Continuous G :=
    (continuous_const.mul ((continuous_condLossCurve K_b ρ_b).comp (by fun_prop))).add
      (continuous_const.mul ((continuous_condLossCurve K_g ρ_g).comp (by fun_prop)))
  have hL_eq : mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ =
      G ∘ fun ω ↦ (X₁ ω, X₂ ω) := by ext ω; simp [G]
  have hmap_eq : P.map (mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂) =
      ((gaussianReal 0 1).prod (TauCeti.Probability.foldedNormalMeasure 0 1)).map G := by
    rw [hL_eq, ← AEMeasurable.map_map_of_aemeasurable hG_cont.measurable.aemeasurable
      hprod.aemeasurable, hprod.map_eq]
  have : IsProbabilityMeasure
      (P.map (mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂)) :=
    (Measure.isProbabilityMeasure_map_iff
      (hL_eq ▸ hG_cont.measurable.comp_aemeasurable hprod.aemeasurable)).mpr ‹_›
  have : NullSingletonClass (gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hnoAtoms : NullSingletonClass
      (P.map (mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂)) := by
    refine ⟨fun ℓ ↦ ?_⟩
    rw [hmap_eq, Measure.map_apply hG_cont.measurable (measurableSet_singleton ℓ),
      Measure.prod_apply_symm (hG_cont.measurable (measurableSet_singleton ℓ))]
    have hslice : ∀ x₂ : ℝ,
        (gaussianReal 0 1) ((fun x₁ : ℝ ↦ (x₁, x₂)) ⁻¹' (G ⁻¹' {ℓ})) = 0 := fun x₂ ↦ by
      have hinj := (strictAnti_mixedLimitSurface_fst hω_b hω_g K_b K_g hρ_b hρ_g hδ_b hδ_g
        hpos x₂).injective
      have hsub : ((fun x₁ : ℝ ↦ (x₁, x₂)) ⁻¹' (G ⁻¹' {ℓ})).Subsingleton := fun a ha b hb ↦
        hinj (by simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha hb
                 exact ha.trans hb.symm)
      rcases hsub.eq_empty_or_singleton with h0 | ⟨a, ha⟩ <;> simp [‹_›]
    simp [hslice]
  exact Measure.continuous_cdf_of_noAtoms _

/-- Under non-degenerate factor loadings $\omega_b \rho_b + \omega_g \rho_g > 0$, uniform-segment
green–brown portfolio loss probabilities converge pointwise at every threshold $\ell \in
\mathbb{R}$: $\mathbb{P}(L^N(\mathbf{u}) \le \ell) \to
\mathbb{P}(L^{\mathrm{mix}}_{\omega_b, \omega_g} \le \ell)$ as $(N_b, N_g) \to \infty$. -/
theorem greenBrownLoss_const_tendsto_measureReal_Iic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω_b ω_g : ℝ} (hω_b : 0 ≤ ω_b) (hω_g : 0 ≤ ω_g) (K_b K_g : ℝ)
    {ρ_b ρ_g : ℝ} (hρ_b : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρ_g : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    {δ_b δ_g : ℝ} (hδ_b : δ_b ∈ Set.Ioo (-1 : ℝ) 1) (hδ_g : δ_g ∈ Set.Ioo (-1 : ℝ) 1)
    (hpos : 0 < ω_b * ρ_b + ω_g * ρ_g) {X₁ X₂ : Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.foldedNormalMeasure 0 1) P) (hindep_X : X₁ ⟂ᵢ[P] X₂)
    {Z_b : (N : ℕ × ℕ) → Fin N.1 → Ω → ℝ} {Z_g : (N : ℕ × ℕ) → Fin N.2 → Ω → ℝ}
    (hZ_b : ∀ N i, HasLaw (Z_b N i) (gaussianReal 0 1) P)
    (hZ_g : ∀ N j, HasLaw (Z_g N j) (gaussianReal 0 1) P)
    (hindep_Z : ∀ N, iIndepFun (Sum.elim (Z_b N) (Z_g N)) P)
    (hindep_sys : ∀ N, (fun ω (p : Fin N.1 ⊕ Fin N.2) ↦ Sum.elim (Z_b N) (Z_g N) p ω) ⟂ᵢ[P]
      (fun ω ↦ (X₁ ω, X₂ ω))) (ℓ : ℝ) :
    Tendsto (fun N : ℕ × ℕ ↦ P.real {ω |
      greenBrownLoss (fun _ : Fin N.1 ↦ ω_b / (N.1 : ℝ)) (fun _ : Fin N.2 ↦ ω_g / (N.2 : ℝ))
        (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b N i)))
        (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g N j))) ω ≤ ℓ})
      atTop (𝓝 (P.real {ω | mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω ≤ ℓ})) := by
  have : IsProbabilityMeasure P := hX₁.isProbabilityMeasure
  exact greenBrownLoss_const_tendsto_cdf_of_continuousAt ω_b ω_g K_b K_g hρ_b hρ_g δ_b δ_g
    hX₁.aemeasurable hX₂.aemeasurable hZ_b hZ_g hindep_Z hindep_sys
    ((continuous_cdf_mixedLimitLoss hω_b hω_g K_b K_g hρ_b hρ_g hδ_b hδ_g hpos
      hX₁ hX₂ hindep_X).continuousAt (x := ℓ))

end Papers.arxiv_2506_12510
