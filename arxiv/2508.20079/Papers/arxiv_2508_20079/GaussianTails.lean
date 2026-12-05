module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Nadimpalli, Caleb Pascale, "On the
   Maximal Gaussian Perimeter of Convex Sets, Revisited", arXiv:2508.20079v1,
   https://arxiv.org/abs/2508.20079v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Standard Gaussian Density, Volume, and Tail Bounds

This module formalizes the preliminary Gaussian measure definitions and concentration bounds from
Section 2.1 of Nadimpalli and Pascale (*On the Maximal Gaussian Perimeter of Convex Sets,
Revisited*, `arXiv:2508.20079`), proven completely under standard Lean axioms.

## Main Definitions

* `Papers.arxiv_2508_20079.stdGaussianDensity`: the $n$-dimensional standard Gaussian density
  $\phi_n(x) = (2\pi)^{-n/2} \exp(-\|x\|^2 / 2)$ on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2508_20079.gaussianVol`: the standard Gaussian measure
  $\mathrm{Vol}(K) = \Pr_{x \sim N(0, I_n)}[x \in K]$ of a subset $K \subseteq \mathbb{R}^n$.

## Main Results

* `Papers.arxiv_2508_20079.stdGaussianDensity_eq_multivariateGaussianPDFReal`: identification of
  $\phi_n$ with `TauCeti.Probability.multivariateGaussianPDFReal 0 1`.
* `Papers.arxiv_2508_20079.gaussianTail1D_le` and `Papers.arxiv_2508_20079.gaussianTail1D_ge`:
  two-sided Mills-ratio bounds on the univariate standard Gaussian upper tail
  $\Pr_{g \sim N(0,1)}[g \ge t]$ for $t > 0$.
* `Papers.arxiv_2508_20079.stdGaussian_norm_sub_sqrt_ge_le`: sub-Gaussian concentration of the
  Euclidean norm $\|x\|$ around $\sqrt{n}$ for $x \sim N(0, I_n)$,
  $\Pr[\lvert \|x\| - \sqrt{n} \rvert \ge t] \le 2 \exp(-t^2 / 8)$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
  Topology

namespace Papers.arxiv_2508_20079

/-! ### 1. Standard Gaussian Density and Volume -/

/-- The standard Gaussian probability density function
$\phi_n(x) = (2\pi)^{-n/2} \exp(-\|x\|^2 / 2)$ on `EuclideanSpace ℝ (Fin n)`. -/
def stdGaussianDensity (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

/-- Unapplied defining identity for `stdGaussianDensity`. -/
theorem stdGaussianDensity_def (n : ℕ) :
    stdGaussianDensity n = fun x ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
  delta stdGaussianDensity
  rfl

/-- Evaluation formula for `stdGaussianDensity`. -/
@[simp]
theorem stdGaussianDensity_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    stdGaussianDensity n x = (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
  delta stdGaussianDensity
  rfl

/-- The standard Gaussian density is strictly positive everywhere. -/
theorem stdGaussianDensity_pos (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < stdGaussianDensity n x := by
  rw [stdGaussianDensity_apply]
  positivity

/-- The standard Gaussian density is nonnegative everywhere. -/
theorem stdGaussianDensity_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ stdGaussianDensity n x :=
  (stdGaussianDensity_pos n x).le

/-- Value of the standard Gaussian density at the origin. -/
theorem stdGaussianDensity_zero (n : ℕ) :
    stdGaussianDensity n 0 = (2 * Real.pi) ^ (-(n : ℝ) / 2) := by
  simp [stdGaussianDensity_apply]

/-- Radial symmetry of the standard Gaussian density under negation. -/
theorem stdGaussianDensity_neg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    stdGaussianDensity n (-x) = stdGaussianDensity n x := by
  simp [stdGaussianDensity_apply]

/-- Measurability of the standard Gaussian density. -/
@[fun_prop]
theorem measurable_stdGaussianDensity (n : ℕ) : Measurable (stdGaussianDensity n) := by
  rw [stdGaussianDensity_def]
  fun_prop

/-- Bridge between `stdGaussianDensity` and
`TauCeti.Probability.multivariateGaussianPDFReal 0 1`. -/
theorem stdGaussianDensity_eq_multivariateGaussianPDFReal
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    stdGaussianDensity n x =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin n) (Fin n) ℝ) x := by
  rw [stdGaussianDensity_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp

/-- The standard Gaussian measure on `EuclideanSpace ℝ (Fin n)` has density `stdGaussianDensity n`
with respect to Lebesgue volume. -/
theorem stdGaussian_eq_withDensity (n : ℕ) :
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) =
      MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianDensity n x) := by
  simpa [stdGaussianDensity_def] using
    (TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin n))

/-- The standard Gaussian volume $\mathrm{Vol}(K) = \Pr_{x \sim N(0, I_n)}[x \in K]$ of a set
$K \subseteq \mathbb{R}^n$. -/
def gaussianVol (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real K

/-- Unapplied defining identity for `gaussianVol`. -/
theorem gaussianVol_def (n : ℕ) :
    gaussianVol n = fun K ↦ (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real K := by
  delta gaussianVol
  rfl

/-- Evaluation formula for `gaussianVol`. -/
@[simp]
theorem gaussianVol_apply (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    gaussianVol n K = (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real K := by
  delta gaussianVol
  rfl

/-- Gaussian volume is nonnegative. -/
theorem gaussianVol_nonneg (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ gaussianVol n K :=
  MeasureTheory.measureReal_nonneg

/-- Gaussian volume is at most `1`. -/
theorem gaussianVol_le_one (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    gaussianVol n K ≤ 1 :=
  MeasureTheory.measureReal_le_one

/-- The whole space has Gaussian volume `1`. -/
theorem gaussianVol_univ (n : ℕ) : gaussianVol n Set.univ = 1 :=
  MeasureTheory.probReal_univ

/-- The empty set has Gaussian volume `0`. -/
theorem gaussianVol_empty (n : ℕ) : gaussianVol n ∅ = 0 :=
  MeasureTheory.measureReal_empty

/-- Monotonicity of Gaussian volume under set inclusion. -/
theorem gaussianVol_mono {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))} (hKL : K ⊆ L) :
    gaussianVol n K ≤ gaussianVol n L :=
  MeasureTheory.measureReal_mono hKL

/-- Complement formula for the Gaussian volume of a measurable set. -/
theorem gaussianVol_compl {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : MeasurableSet K) :
    gaussianVol n Kᶜ = 1 - gaussianVol n K :=
  MeasureTheory.probReal_compl_eq_one_sub hK

/-- The standard Gaussian density is integrable with respect to Lebesgue volume. -/
theorem integrable_stdGaussianDensity (n : ℕ) :
    Integrable (stdGaussianDensity n) MeasureTheory.volume := by
  refine ⟨(measurable_stdGaussianDensity n).aestronglyMeasurable, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (stdGaussianDensity_nonneg n))]
  have huniv :
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) Set.univ = 1 :=
    MeasureTheory.measure_univ
  rw [stdGaussian_eq_withDensity, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    MeasureTheory.Measure.restrict_univ] at huniv
  rw [huniv]
  exact ENNReal.one_lt_top

/-- Integral representation of Gaussian volume against `stdGaussianDensity`. -/
theorem gaussianVol_eq_integral (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    gaussianVol n K = ∫ x in K, stdGaussianDensity n x := by
  rw [gaussianVol_apply, MeasureTheory.measureReal_def, stdGaussian_eq_withDensity,
    MeasureTheory.withDensity_apply' _ K,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrable_stdGaussianDensity n).restrict
      (Filter.Eventually.of_forall (stdGaussianDensity_nonneg n)),
    ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun x ↦ stdGaussianDensity_nonneg n x)]

/-! ### 2. Univariate Standard Gaussian Tail Bounds (`prop:gaussian-tails`) -/

/-- Because `gaussianReal 0 1` is atomless, the closed and open upper tails `[t, ∞)` and `(t, ∞)`
have equal probability mass. -/
theorem gaussianTail1D_Ici_eq_Ioi (t : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici t) =
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi t) := by
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hdiff : Set.Ici t \ Set.Ioi t = {t} := by
    ext x
    simp
  have hnull : (ProbabilityTheory.gaussianReal 0 1) (Set.Ici t \ Set.Ioi t) = 0 := by
    rw [hdiff, measure_singleton]
  exact MeasureTheory.measureReal_congr
    ((MeasureTheory.ae_subset.mpr hnull).antisymm
      (Filter.Eventually.of_forall fun _ hx ↦ Set.Ioi_subset_Ici_self hx))

/-- Integral representation of the univariate standard Gaussian upper tail $\Pr[g \ge t]$. -/
theorem gaussianTail1D_eq_integral (t : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici t) =
      (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Ioi t, Real.exp (-x ^ 2 / 2) := by
  rw [gaussianTail1D_Ici_eq_Ioi, MeasureTheory.measureReal_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioi t),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg 0 1 x)]
  have hpdf : ∀ x : ℝ,
      gaussianPDFReal 0 1 x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2) := by
    intro x
    rw [gaussianPDFReal]
    simp [one_div]
  simp_rw [hpdf]
  rw [MeasureTheory.integral_const_mul]

private lemma integrable_exp_neg_half_sq :
    Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) volume := by
  have h : (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) = fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x
    ring_nf
  rw [h]
  exact integrable_exp_neg_mul_sq (by norm_num)

private lemma tendsto_exp_neg_half_sq_atTop :
    Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have hlim : Tendsto (fun x : ℝ ↦ x ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  convert tendsto_neg_atTop_atBot.comp hlim using 2
  dsimp
  ring

private lemma hasDerivAt_exp_neg_half_sq (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-x) x := by
    convert (((hasDerivAt_pow 2 x).neg).div_const 2) using 1
    ring
  convert h1.exp using 1
  ring

/-- Upper Mills-ratio bound on the standard normal tail: for $g \sim N(0, 1)$ and $t > 0$,
$\Pr[g \ge t] \le \frac{1}{t \sqrt{2\pi}} e^{-t^2 / 2}$. -/
theorem gaussianTail1D_le {t : ℝ} (ht : 0 < t) :
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici t) ≤
      (1 / t) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2) := by
  rw [gaussianTail1D_eq_integral]
  let F : ℝ → ℝ := fun x ↦ -(1 / t) * Real.exp (-x ^ 2 / 2)
  let F' : ℝ → ℝ := fun x ↦ (x / t) * Real.exp (-x ^ 2 / 2)
  have hderiv : ∀ x ∈ Set.Ici t, HasDerivAt F (F' x) x := by
    intro x _
    convert (hasDerivAt_exp_neg_half_sq x).const_mul (-(1 / t)) using 1
    dsimp [F']
    ring
  have hnonneg : ∀ x ∈ Set.Ioi t, 0 ≤ F' x := by
    intro x hx
    have hx0 : 0 < x := ht.trans hx
    dsimp [F']
    positivity
  have htendsto : Tendsto F atTop (𝓝 0) := by
    simpa [F] using tendsto_exp_neg_half_sq_atTop.const_mul (-(1 / t))
  have hint_eq : ∫ x in Set.Ioi t, F' x = (1 / t) * Real.exp (-t ^ 2 / 2) := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htendsto]
    dsimp [F]
    ring
  have hint_F' : IntegrableOn F' (Set.Ioi t) volume :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htendsto
  have hmono : ∫ x in Set.Ioi t, Real.exp (-x ^ 2 / 2) ≤ ∫ x in Set.Ioi t, F' x := by
    refine MeasureTheory.setIntegral_mono_on integrable_exp_neg_half_sq.integrableOn hint_F'
      measurableSet_Ioi fun x hx ↦ ?_
    have hxt : 1 ≤ x / t := (one_le_div ht).mpr hx.out.le
    dsimp [F']
    nlinarith [Real.exp_pos (-x ^ 2 / 2)]
  have hconst : 0 ≤ 1 / Real.sqrt (2 * Real.pi) := by positivity
  calc
    (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Ioi t, Real.exp (-x ^ 2 / 2)
      ≤ (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Ioi t, F' x :=
        mul_le_mul_of_nonneg_left hmono hconst
    _ = (1 / t) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2) := by
        rw [hint_eq]
        ring

/-- Lower Mills-ratio bound on the standard normal tail: for $g \sim N(0, 1)$ and $t > 0$,
$\left(\frac{1}{t} - \frac{1}{t^3}\right) \frac{1}{\sqrt{2\pi}} e^{-t^2 / 2} \le \Pr[g \ge t]$. -/
theorem gaussianTail1D_ge {t : ℝ} (ht : 0 < t) :
    (1 / t - 1 / t ^ 3) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2) ≤
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici t) := by
  rw [gaussianTail1D_eq_integral]
  let F : ℝ → ℝ := fun x ↦ -(1 / x - 1 / x ^ 3) * Real.exp (-x ^ 2 / 2)
  let F' : ℝ → ℝ := fun x ↦ (1 - 3 / x ^ 4) * Real.exp (-x ^ 2 / 2)
  have hderiv : ∀ x ∈ Set.Ici t, HasDerivAt F (F' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := (ht.trans_le hx).ne'
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 / u) (-1 / x ^ 2) x := by
      convert (hasDerivAt_id x).inv hx0 using 1
      · ext u
        simp [one_div]
      · simp [div_eq_mul_inv]
    have hd3 : HasDerivAt (fun u : ℝ ↦ 1 / u ^ 3) (-3 / x ^ 4) x := by
      have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      convert hpow.inv (pow_ne_zero 3 hx0) using 1
      · ext u
        simp [one_div]
      · field_simp [hx0]
    have hpoly : HasDerivAt (fun u : ℝ ↦ -(1 / u - 1 / u ^ 3)) (1 / x ^ 2 - 3 / x ^ 4) x := by
      convert (hd1.sub hd3).neg using 1
      ring
    convert hpoly.mul (hasDerivAt_exp_neg_half_sq x) using 1
    dsimp [F']
    field_simp [hx0]
    ring
  have hint_F' : IntegrableOn F' (Set.Ioi t) volume := by
    have hdom : IntegrableOn (fun x : ℝ ↦ (1 + 3 / t ^ 4) * Real.exp (-x ^ 2 / 2))
        (Set.Ioi t) volume :=
      (integrable_exp_neg_half_sq.const_mul (1 + 3 / t ^ 4)).integrableOn
    refine hdom.mono' (by
      have hmeas : Measurable F' := by
        dsimp [F']
        fun_prop
      exact hmeas.aestronglyMeasurable) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_
    have hxt : t ≤ x := hx.out.le
    have hx4 : t ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ ht.le hxt 4
    have hdiv : 3 / x ^ 4 ≤ 3 / t ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos ht 4) hx4
    have hdiv0 : 0 ≤ 3 / x ^ 4 := by positivity
    dsimp [F']
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  have htendsto : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun x : ℝ ↦ 1 / x ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
    have hpre : Tendsto (fun x : ℝ ↦ -(1 / x - 1 / x ^ 3)) atTop (𝓝 0) := by
      simpa using (h1.sub h3).neg
    simpa [F] using hpre.mul tendsto_exp_neg_half_sq_atTop
  have hint_eq : ∫ x in Set.Ioi t, F' x = (1 / t - 1 / t ^ 3) * Real.exp (-t ^ 2 / 2) := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_F' htendsto]
    dsimp [F]
    ring
  have hmono : ∫ x in Set.Ioi t, F' x ≤ ∫ x in Set.Ioi t, Real.exp (-x ^ 2 / 2) := by
    refine MeasureTheory.setIntegral_mono_on hint_F' integrable_exp_neg_half_sq.integrableOn
      measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := ht.trans hx
    have hdiv0 : 0 ≤ 3 / x ^ 4 := by positivity
    dsimp [F']
    nlinarith [Real.exp_pos (-x ^ 2 / 2)]
  have hconst : 0 ≤ 1 / Real.sqrt (2 * Real.pi) := by positivity
  calc
    (1 / t - 1 / t ^ 3) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)
      = (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Ioi t, F' x := by
        rw [hint_eq]
        ring
    _ ≤ (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Ioi t, Real.exp (-x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hmono hconst

/-- Combined two-sided Mills-ratio bounds on the univariate standard normal tail. -/
theorem gaussianTail1D_two_sided_bounds {t : ℝ} (ht : 0 < t) :
    (1 / t - 1 / t ^ 3) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2) ≤
        (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici t) ∧
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici t) ≤
        (1 / t) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2) :=
  ⟨gaussianTail1D_ge ht, gaussianTail1D_le ht⟩

/-! ### 3. Concentration of the Norm of a Standard Gaussian Vector (`prop:gaussian-norm`) -/

private lemma two_mul_sqrt_mul_t_sq_div_eight_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    2 * Real.sqrt ((n : ℝ) * (t ^ 2 / 8)) ≤ Real.sqrt n * t := by
  have hsqrt8 : (2 : ℝ) ≤ Real.sqrt 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsq : Real.sqrt ((n : ℝ) * (t ^ 2 / 8)) = Real.sqrt n * (t / Real.sqrt 8) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht.le]
  rw [hsq]
  have hdiv : 2 * (t / Real.sqrt 8) ≤ t := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith [Real.sqrt_nonneg n]

/-- Gaussian Euclidean norm concentration: for $x \sim N(0, I_n)$ and $t > 0$,
$\Pr[\lvert \|x\| - \sqrt{n} \rvert \ge t] \le 2 e^{-t^2 / 8}$. -/
theorem stdGaussian_norm_sub_sqrt_ge_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {x | t ≤ |‖x‖ - Real.sqrt n|} ≤
      2 * Real.exp (-(1 / 8 : ℝ) * t ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : {x : EuclideanSpace ℝ (Fin 0) | t ≤ |‖x‖ - Real.sqrt (0 : ℕ)|} = ∅ := by
      ext x
      simp [Subsingleton.elim x 0, ht.not_ge]
    rw [hemp, MeasureTheory.measureReal_empty]
    positivity
  let S : Matrix (Fin n) (Fin n) ℝ := 1
  have hS : S.PosSemidef := Matrix.PosSemidef.one
  have hS0 : S ≠ 0 := by
    intro h0
    have h := congr_fun (congr_fun h0 ⟨0, hn⟩) ⟨0, hn⟩
    simp [S] at h
  have htr : S.trace = n := by simp [S, Matrix.trace]
  have htr2 : (S * S).trace = n := by simp [S, Matrix.trace]
  have hop : ‖S‖ ≤ 1 := by
    have hdiag : S = Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) := by
      simp [S, Matrix.diagonal_one]
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  let s : ℝ := t ^ 2 / 8
  have hs : 0 ≤ s := by positivity
  have hinner (x : EuclideanSpace ℝ (Fin n)) : ⟪x, S.toEuclideanLin x⟫ = ‖x‖ ^ 2 := by
    simp [S]
  have hupper_sub :
      {x : EuclideanSpace ℝ (Fin n) | t ≤ ‖x‖ - Real.sqrt n} ⊆
        {x | S.trace + 2 * Real.sqrt ((S * S).trace * s) + 2 * ‖S‖ * s ≤
          ⟪x, S.toEuclideanLin x⟫} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [htr, htr2, hinner]
    have hnorm : Real.sqrt n + t ≤ ‖x‖ := by linarith
    have hsq : (Real.sqrt n + t) ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnorm 2
    have hsq_exp : (Real.sqrt n + t) ^ 2 = (n : ℝ) + 2 * Real.sqrt n * t + t ^ 2 := by
      ring_nf
      rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    have h1 := two_mul_sqrt_mul_t_sq_div_eight_le n ht
    have h2 : 2 * ‖S‖ * s ≤ t ^ 2 / 4 := by
      dsimp [s]
      nlinarith
    nlinarith [Real.sqrt_nonneg n]
  have hlower_sub :
      {x : EuclideanSpace ℝ (Fin n) | t ≤ Real.sqrt n - ‖x‖} ⊆
        {x | ⟪x, S.toEuclideanLin x⟫ ≤ S.trace - 2 * Real.sqrt ((S * S).trace * s)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [htr, htr2, hinner]
    have hrem : 0 ≤ Real.sqrt n - t := by linarith [norm_nonneg x]
    have hnorm : ‖x‖ ≤ Real.sqrt n - t := by linarith
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt n - t) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg x) hnorm 2
    have hsq_exp : (Real.sqrt n - t) ^ 2 = (n : ℝ) - 2 * Real.sqrt n * t + t ^ 2 := by
      ring_nf
      rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    have ht_le : t ≤ Real.sqrt n := by linarith
    have ht2 : t ^ 2 ≤ Real.sqrt n * t := by nlinarith
    have h1 := two_mul_sqrt_mul_t_sq_div_eight_le n ht
    linarith
  have hunion :
      {x : EuclideanSpace ℝ (Fin n) | t ≤ |‖x‖ - Real.sqrt n|} =
        {x | t ≤ ‖x‖ - Real.sqrt n} ∪ {x | t ≤ Real.sqrt n - ‖x‖} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs, neg_sub]
  have hupper :=
    (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))))
      |>.measureReal_inner_toEuclideanLin_ge_stdGaussian_le hS hS0 hs
  have hlower :=
    (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))))
      |>.measureReal_inner_toEuclideanLin_le_sub_stdGaussian_le hS hS0 hs
  have hupper' :
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
          {x | t ≤ ‖x‖ - Real.sqrt n} ≤
        Real.exp (-(1 / 8 : ℝ) * t ^ 2) := by
    have h := (MeasureTheory.measureReal_mono hupper_sub).trans hupper
    convert h using 2
    dsimp [s]
    ring
  have hlower' :
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
          {x | t ≤ Real.sqrt n - ‖x‖} ≤
        Real.exp (-(1 / 8 : ℝ) * t ^ 2) := by
    have h := (MeasureTheory.measureReal_mono hlower_sub).trans hlower
    convert h using 2
    dsimp [s]
    ring
  rw [hunion]
  calc
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
        ({x | t ≤ ‖x‖ - Real.sqrt n} ∪ {x | t ≤ Real.sqrt n - ‖x‖})
      ≤ (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
            {x | t ≤ ‖x‖ - Real.sqrt n} +
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
            {x | t ≤ Real.sqrt n - ‖x‖} :=
        MeasureTheory.measureReal_union_le _ _
    _ ≤ Real.exp (-(1 / 8 : ℝ) * t ^ 2) + Real.exp (-(1 / 8 : ℝ) * t ^ 2) :=
        add_le_add hupper' hlower'
    _ = 2 * Real.exp (-(1 / 8 : ℝ) * t ^ 2) := by ring

/-- Version of `stdGaussian_norm_sub_sqrt_ge_le` phrased using `gaussianVol`. -/
theorem gaussianVol_norm_sub_sqrt_ge_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    gaussianVol n {x | t ≤ |‖x‖ - Real.sqrt n|} ≤ 2 * Real.exp (-(1 / 8 : ℝ) * t ^ 2) :=
  stdGaussian_norm_sub_sqrt_ge_le n ht

end Papers.arxiv_2508_20079
