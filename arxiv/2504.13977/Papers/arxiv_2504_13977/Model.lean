module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Larry Wasserman, Sivaraman
   Balakrishnan, "Testing Random Effects for Binomial Data", arXiv:2504.13977,
   https://arxiv.org/abs/2504.13977. Original paper copyright (c) 2025 Lucas Kania, Larry
   Wasserman, Sivaraman Balakrishnan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Bernstein
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Binomial Random Effects Model and Wasserstein Framework

Foundational definitions and basic properties for Lucas Kania, Larry Wasserman, and
Sivaraman Balakrishnan, *Testing Random Effects for Binomial Data* (`arXiv:2504.13977`,
Section 2 and Section 5).

## Main declarations

* Mixing distributions and moments: `MixingDist`, `diracMixing`, `pointMassSet`, `muVal`,
  `unitMoment`, `centeredMoment`, `mixingVar`, `bernsteinBasis`, `expectedFingerprint`, and
  `expectedFingerprint_eq_sum_moment`.
* Marginal, product, and joint latent-observed laws: `binomialKernel`, `marginalMeasure`,
  `iidMarginalMeasure`, `binomialPairMeasure`, `binomialJointMeasure`, `observedFingerprint`,
  `empiricalBinomialMeasure`, `empiricalMixingMeasure`.
* `1`-Wasserstein metrics on `[0, 1]`: `realMeasure`, `w1Dist`, `w1DistToSet`,
  Kantorovich–Rubinstein duality (`abs_integral_sub_integral_le_mul_w1Dist`), and the 1D CDF
  formula (`w1Dist_eq_integral_cdf_sub`).

## Source correspondence

* Section 2 (`\label{sec:problem}`): Equations `(1)`–`(6)`.
* Section 3.1 (`\label{sec:plugin_test}`): Equations `(14)`–`(15)`.
* Section 5 (`\label{sec:homogeneity_testing_unkown}`): point-mass set $S$ and `w1DistToSet`.

## Formalization notes

* Line 261–262 omits `j = 0` in the display range `1 ≤ j ≤ t` (normalized probabilities run
  `0 ≤ j ≤ t`); `eq. (266)` has `\binom{l}{v}` for `\binom{l}{j}`.
* Line 526 defines `W_1(π, S) = \sup_{s ∈ S} W_1(π, s)` while calling it "the shortest distance"
  and using `\inf`/`\min` in lines 1056 and 1843; `w1DistToSet` uses `sInf`.
-/

@[expose] public section

namespace Papers.arxiv_2504_13977

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

noncomputable section

/-! ### Mixing Distributions, Moments, and Bernstein Basis -/

/-- Canonical carrier for mixing distributions supported on `[0, 1]`. -/
abbrev MixingDist : Type := ProbabilityMeasure unitInterval

/-- Point mass `δ_p` viewed as a mixing distribution on `[0, 1]`. -/
def diracMixing (p : unitInterval) : MixingDist :=
  ⟨Measure.dirac p, inferInstance⟩

/-- Unfolding lemma for `diracMixing`. -/
theorem diracMixing_def (p : unitInterval) :
    diracMixing p = ⟨Measure.dirac p, inferInstance⟩ := rfl

/-- Underlying measure of `diracMixing p` is `Measure.dirac p`. -/
@[simp, grind =]
theorem diracMixing_coe (p : unitInterval) :
    (diracMixing p : Measure unitInterval) = Measure.dirac p := rfl

/-- Set `S = {δ_p : p ∈ [0, 1]}` of homogeneous (point-mass) mixing distributions. -/
def pointMassSet : Set MixingDist := Set.range diracMixing

/-- Every `diracMixing p` lies in `pointMassSet`. -/
@[simp]
theorem mem_pointMassSet_dirac (p : unitInterval) : diracMixing p ∈ pointMassSet :=
  ⟨p, rfl⟩

/-- Variance factor `μ_p = p * (1 - p)` of a Bernoulli random variable with parameter `p`. -/
def muVal (p : ℝ) : ℝ := p * (1 - p)

/-- Unfolding lemma for `muVal`. -/
theorem muVal_def (p : ℝ) : muVal p = p * (1 - p) := rfl

/-- Evaluation of `muVal`. -/
@[simp, grind =]
theorem muVal_apply (p : ℝ) : muVal p = p * (1 - p) := rfl

/-- Nonnegativity of `muVal p` on `[0, 1]`. -/
theorem muVal_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ muVal p :=
  mul_nonneg hp0 (sub_nonneg.mpr hp1)

/-- Uniform upper bound `muVal p ≤ 1 / 4` on `ℝ`. -/
theorem muVal_le_quarter (p : ℝ) : muVal p ≤ 1 / 4 := by
  have h : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
  rw [muVal_apply]; linarith

/-- Symmetry `muVal (1 - p) = muVal p`. -/
theorem muVal_one_sub (p : ℝ) : muVal (1 - p) = muVal p := by
  rw [muVal_apply, muVal_apply]; ring

/-- Nonnegativity of `muVal` on `unitInterval`. -/
theorem muVal_unit_nonneg (p : unitInterval) : 0 ≤ muVal (p : ℝ) :=
  muVal_nonneg p.2.1 p.2.2

/-- Moment `m_l(π) = E_{p ~ π}[p ^ l]` of a mixing distribution on `[0, 1]`. -/
def unitMoment (π : MixingDist) (l : ℕ) : ℝ :=
  ∫ p : unitInterval, (p : ℝ) ^ l ∂(π : Measure unitInterval)

/-- Unfolding lemma for `unitMoment`. -/
theorem unitMoment_def (π : MixingDist) (l : ℕ) :
    unitMoment π l = ∫ p : unitInterval, (p : ℝ) ^ l ∂(π : Measure unitInterval) := rfl

/-- Moment `m_0(π) = 1`. -/
@[simp]
theorem unitMoment_zero (π : MixingDist) : unitMoment π 0 = 1 := by
  simp [unitMoment_def]

/-- Nonnegativity of `unitMoment π l`. -/
theorem unitMoment_nonneg (π : MixingDist) (l : ℕ) : 0 ≤ unitMoment π l :=
  integral_nonneg fun p ↦ pow_nonneg p.2.1 l

/-- Moments of `π` on `[0, 1]` are at most `1`. -/
theorem unitMoment_le_one (π : MixingDist) (l : ℕ) : unitMoment π l ≤ 1 := by
  have hint : Integrable (fun _ : unitInterval ↦ (1 : ℝ)) (π : Measure unitInterval) :=
    integrable_const 1
  have hfun : Integrable (fun p : unitInterval ↦ (p : ℝ) ^ l) (π : Measure unitInterval) :=
    (continuous_subtype_val.pow l).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc unitMoment π l
      ≤ ∫ _ : unitInterval, (1 : ℝ) ∂(π : Measure unitInterval) :=
        integral_mono hfun hint fun p ↦ pow_le_one₀ p.2.1 p.2.2
    _ = 1 := by simp

/-- Monotonicity `unitMoment π b ≤ unitMoment π a` for `a ≤ b`. -/
theorem unitMoment_antitone (π : MixingDist) : Antitone (unitMoment π) := by
  intro a b hab
  have hA : Integrable (fun p : unitInterval ↦ (p : ℝ) ^ b) (π : Measure unitInterval) :=
    (continuous_subtype_val.pow b).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hB : Integrable (fun p : unitInterval ↦ (p : ℝ) ^ a) (π : Measure unitInterval) :=
    (continuous_subtype_val.pow a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact integral_mono hA hB fun p ↦ pow_le_pow_of_le_one p.2.1 p.2.2 hab

/-- Moments of `diracMixing p₀` equal `p₀ ^ l`. -/
@[simp]
theorem unitMoment_dirac (p₀ : unitInterval) (l : ℕ) :
    unitMoment (diracMixing p₀) l = (p₀ : ℝ) ^ l := by
  rw [unitMoment_def, diracMixing_coe, integral_dirac]

/-- Centered moment `d_l(π, p₀) = E_{p ~ π}[(p - p₀) ^ l]`. -/
def centeredMoment (π : MixingDist) (p₀ : ℝ) (l : ℕ) : ℝ :=
  ∫ p : unitInterval, ((p : ℝ) - p₀) ^ l ∂(π : Measure unitInterval)

/-- Unfolding lemma for `centeredMoment`. -/
theorem centeredMoment_def (π : MixingDist) (p₀ : ℝ) (l : ℕ) :
    centeredMoment π p₀ l =
      ∫ p : unitInterval, ((p : ℝ) - p₀) ^ l ∂(π : Measure unitInterval) := rfl

/-- Centered moment of order `0` is `1`. -/
@[simp]
theorem centeredMoment_zero (π : MixingDist) (p₀ : ℝ) : centeredMoment π p₀ 0 = 1 := by
  simp [centeredMoment_def]

/-- Centered moment around `p₀` of `diracMixing p₀` vanishes for `l ≥ 1`. -/
@[simp]
theorem centeredMoment_dirac_self (p₀ : unitInterval) {l : ℕ} (hl : 0 < l) :
    centeredMoment (diracMixing p₀) p₀ l = 0 := by
  rw [centeredMoment_def, diracMixing_coe, integral_dirac]
  simp [hl.ne']

/-- Centered moments around any `p₀ ∈ [0, 1]` satisfy `|centeredMoment π p₀ l| ≤ 1`. -/
theorem abs_centeredMoment_le_one (π : MixingDist) {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    (l : ℕ) : |centeredMoment π p₀ l| ≤ 1 := by
  have hint : Integrable (fun p : unitInterval ↦ ((p : ℝ) - p₀) ^ l) (π : Measure unitInterval) :=
    ((continuous_subtype_val.sub continuous_const).pow l).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc |centeredMoment π p₀ l|
      ≤ ∫ p : unitInterval, |((p : ℝ) - p₀) ^ l| ∂(π : Measure unitInterval) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : unitInterval, (1 : ℝ) ∂(π : Measure unitInterval) := by
        refine integral_mono hint.abs (integrable_const 1) fun p ↦ ?_
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _)
          (abs_sub_le_iff.mpr ⟨by linarith [p.2.2], by linarith [p.2.1]⟩)
    _ = 1 := by simp

/-- Variance `V(π) = Var_{p ~ π}[p]` of a mixing distribution on `[0, 1]`. -/
def mixingVar (π : MixingDist) : ℝ :=
  variance (fun p : unitInterval ↦ (p : ℝ)) (π : Measure unitInterval)

/-- Unfolding lemma for `mixingVar`. -/
theorem mixingVar_def (π : MixingDist) :
    mixingVar π = variance (fun p : unitInterval ↦ (p : ℝ)) (π : Measure unitInterval) := rfl

/-- Integrability of any continuous function on `unitInterval` under a `MixingDist`. -/
theorem integrable_continuous_mixing (π : MixingDist) {f : unitInterval → ℝ}
    (hf : Continuous f) : Integrable f (π : Measure unitInterval) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `L^q` membership of any continuous function on `unitInterval` under a `MixingDist`. -/
theorem memLp_continuous_mixing (π : MixingDist) {f : unitInterval → ℝ}
    (hf : Continuous f) (q : ℝ≥0∞) : MemLp f q (π : Measure unitInterval) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ hC x (Set.mem_univ x))

/-- Identity `mixingVar π = unitMoment π 2 - unitMoment π 1 ^ 2`. -/
theorem mixingVar_eq_moment_sub_sq (π : MixingDist) :
    mixingVar π = unitMoment π 2 - unitMoment π 1 ^ 2 := by
  rw [mixingVar_def, variance_eq_sub (memLp_continuous_mixing π continuous_subtype_val 2)]
  simp only [unitMoment_def, pow_one, Pi.pow_apply]

/-- Identity `mixingVar π = centeredMoment π (unitMoment π 1) 2`. -/
theorem mixingVar_eq_centeredMoment (π : MixingDist) :
    mixingVar π = centeredMoment π (unitMoment π 1) 2 := by
  rw [mixingVar_def, variance_eq_integral continuous_subtype_val.aemeasurable]
  simp [centeredMoment_def, unitMoment_def]

/-- Nonnegativity of `mixingVar π`. -/
theorem mixingVar_nonneg (π : MixingDist) : 0 ≤ mixingVar π :=
  variance_nonneg _ _

/-- Variance of a point mass is zero. -/
@[simp]
theorem mixingVar_dirac (p₀ : unitInterval) : mixingVar (diracMixing p₀) = 0 := by
  rw [mixingVar_eq_moment_sub_sq, unitMoment_dirac, unitMoment_dirac]; ring

/-- Bernstein basis polynomial `B_{j,t}(x) = (t.choose j) * x^j * (1 - x)^(t - j)`. -/
def bernsteinBasis (t j : ℕ) (x : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ t j).eval x

/-- Unfolding lemma for `bernsteinBasis`. -/
theorem bernsteinBasis_def (t j : ℕ) (x : ℝ) :
    bernsteinBasis t j x = (bernsteinPolynomial ℝ t j).eval x := rfl

/-- Explicit closed form of `bernsteinBasis`. -/
@[simp, grind =]
theorem bernsteinBasis_apply (t j : ℕ) (x : ℝ) :
    bernsteinBasis t j x = (t.choose j : ℝ) * x ^ j * (1 - x) ^ (t - j) := by
  rw [bernsteinBasis_def, bernsteinPolynomial]
  simp [mul_assoc]

/-- Nonnegativity of `bernsteinBasis t j x` for `x ∈ [0, 1]`. -/
theorem bernsteinBasis_nonneg (t j : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ bernsteinBasis t j x :=
  Polynomial.bernsteinPolynomial_eval_nonneg hx0 hx1

/-- `bernsteinBasis t j x = 0` for `t < j`. -/
theorem bernsteinBasis_of_gt {t j : ℕ} (h : t < j) (x : ℝ) :
    bernsteinBasis t j x = 0 := by
  simp [Nat.choose_eq_zero_of_lt h]

/-- Partition of unity `∑ j ∈ Iic t, bernsteinBasis t j x = 1`. -/
theorem sum_bernsteinBasis_Iic (t : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.Iic t, bernsteinBasis t j x = 1 := by
  rw [← Nat.range_succ_eq_Iic]
  simp_rw [bernsteinBasis_def]
  rw [← Polynomial.eval_finsetSum, bernsteinPolynomial.sum ℝ t, Polynomial.eval_one]

/-- Lower bound `min (p ^ t) ((1 - p) ^ t) ≤ bernsteinBasis t j p` for `j ≤ t` and `p ∈ [0, 1]`. -/
theorem min_pow_le_bernsteinBasis {t j : ℕ} (hjt : j ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    min (p ^ t) ((1 - p) ^ t) ≤ bernsteinBasis t j p := by
  rw [bernsteinBasis_apply]
  have hch : (1 : ℝ) ≤ t.choose j := by exact_mod_cast Nat.choose_pos hjt
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hprod : p ^ j * (1 - p) ^ (t - j) ≤ (t.choose j : ℝ) * p ^ j * (1 - p) ^ (t - j) := by
    have hpj : 0 ≤ p ^ j * (1 - p) ^ (t - j) := mul_nonneg (pow_nonneg hp0 j) (pow_nonneg h1p0 _)
    nlinarith
  refine le_trans ?_ hprod
  by_cases hpq : p ≤ 1 - p
  · refine le_trans (min_le_left _ _) ?_
    have hpow : p ^ (t - j) ≤ (1 - p) ^ (t - j) := pow_le_pow_left₀ hp0 hpq (t - j)
    calc p ^ t = p ^ (j + (t - j)) := by rw [Nat.add_sub_of_le hjt]
      _ = p ^ j * p ^ (t - j) := pow_add p j (t - j)
      _ ≤ p ^ j * (1 - p) ^ (t - j) := mul_le_mul_of_nonneg_left hpow (pow_nonneg hp0 j)
  · refine le_trans (min_le_right _ _) ?_
    have hpow : (1 - p) ^ j ≤ p ^ j := pow_le_pow_left₀ h1p0 (le_of_not_ge hpq) j
    calc (1 - p) ^ t = (1 - p) ^ (j + (t - j)) := by rw [Nat.add_sub_of_le hjt]
      _ = (1 - p) ^ j * (1 - p) ^ (t - j) := pow_add (1 - p) j (t - j)
      _ ≤ p ^ j * (1 - p) ^ (t - j) := mul_le_mul_of_nonneg_right hpow (pow_nonneg h1p0 _)

/-- Expected fingerprint `b_{j,t}(π) = E_{p ~ π}[B_{j,t}(p)]`. -/
def expectedFingerprint (t : ℕ) (π : MixingDist) (j : ℕ) : ℝ :=
  ∫ p : unitInterval, bernsteinBasis t j (p : ℝ) ∂(π : Measure unitInterval)

/-- Unfolding lemma for `expectedFingerprint`. -/
theorem expectedFingerprint_def (t : ℕ) (π : MixingDist) (j : ℕ) :
    expectedFingerprint t π j =
      ∫ p : unitInterval, bernsteinBasis t j (p : ℝ) ∂(π : Measure unitInterval) := rfl

/-- Nonnegativity of `expectedFingerprint`. -/
theorem expectedFingerprint_nonneg (t : ℕ) (π : MixingDist) (j : ℕ) :
    0 ≤ expectedFingerprint t π j :=
  integral_nonneg fun p ↦ bernsteinBasis_nonneg t j p.2.1 p.2.2

/-- Vanishing `expectedFingerprint t π j = 0` for `t < j`. -/
@[simp]
theorem expectedFingerprint_of_gt {t j : ℕ} (h : t < j) (π : MixingDist) :
    expectedFingerprint t π j = 0 := by
  simp [expectedFingerprint_def, Nat.choose_eq_zero_of_lt h]

/-- Sum of `expectedFingerprint t π j` over `j ∈ Iic t` equals `1`. -/
@[simp]
theorem sum_expectedFingerprint_Iic (t : ℕ) (π : MixingDist) :
    ∑ j ∈ Finset.Iic t, expectedFingerprint t π j = 1 := by
  simp_rw [expectedFingerprint_def]
  rw [← integral_finsetSum]
  · simp only [sum_bernsteinBasis_Iic, integral_const, probReal_univ, smul_eq_mul, mul_one]
  · intro j _
    exact integrable_continuous_mixing π
      ((bernsteinPolynomial ℝ t j).continuous.comp continuous_subtype_val)

/-- Bound `expectedFingerprint t π j ≤ 1`. -/
theorem expectedFingerprint_le_one (t : ℕ) (π : MixingDist) (j : ℕ) :
    expectedFingerprint t π j ≤ 1 := by
  by_cases hj : j ∈ Finset.Iic t
  · calc expectedFingerprint t π j
        ≤ ∑ k ∈ Finset.Iic t, expectedFingerprint t π k :=
          Finset.single_le_sum (fun k _ ↦ expectedFingerprint_nonneg t π k) hj
      _ = 1 := sum_expectedFingerprint_Iic t π
  · simp only [Finset.mem_Iic, not_le] at hj
    simp [hj]

/-- Expected fingerprint of a point mass equals `bernsteinBasis t j p₀`. -/
@[simp]
theorem expectedFingerprint_dirac (t : ℕ) (p₀ : unitInterval) (j : ℕ) :
    expectedFingerprint t (diracMixing p₀) j = bernsteinBasis t j p₀ := by
  rw [expectedFingerprint_def, diracMixing_coe, integral_dirac]

/-- Moment expansion of the expected fingerprint (eq. 4 / eq. 266):
`b_{j,t}(π) = ∑ l ∈ Icc j t, (t.choose l) * (l.choose j) * (-1) ^ (l - j) * m_l(π)`. -/
theorem expectedFingerprint_eq_sum_moment (t : ℕ) (π : MixingDist) {j : ℕ} (hj : j ≤ t) :
    expectedFingerprint t π j =
      ∑ l ∈ Finset.Icc j t,
        (t.choose l : ℝ) * (l.choose j : ℝ) * (-1 : ℝ) ^ (l - j) * unitMoment π l := by
  have hpoint (x : ℝ) : bernsteinBasis t j x =
      ∑ l ∈ Finset.Icc j t, (t.choose l : ℝ) * (l.choose j : ℝ) * (-1 : ℝ) ^ (l - j) * x ^ l := by
    rw [bernsteinBasis_apply, show (1 : ℝ) - x = (-x) + 1 by ring, add_pow (-x) 1 (t - j)]
    rw [Finset.mul_sum, ← Nat.Ico_zero_eq_range]
    refine (Finset.sum_nbij' (· + j) (· - j)
      (fun r hr ↦ by rw [Finset.mem_Ico] at hr; rw [Finset.mem_Icc]; omega)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [Finset.mem_Ico]; omega)
      (fun r _ ↦ Nat.add_sub_cancel r j)
      (fun l hl ↦ Nat.sub_add_cancel (Finset.mem_Icc.mp hl).1)
      (fun r hr ↦ ?_)).symm.symm
    rw [Finset.mem_Ico] at hr
    have h1 : j ≤ r + j := Nat.le_add_left j r
    have hch : t.choose j * (t - j).choose r = t.choose (r + j) * (r + j).choose j := by
      simpa [Nat.add_sub_cancel, mul_comm] using (Nat.choose_mul (n := t) h1).symm
    have hchR : (t.choose j : ℝ) * ((t - j).choose r : ℝ) =
        (t.choose (r + j) : ℝ) * ((r + j).choose j : ℝ) := by exact_mod_cast hch
    rw [Nat.add_sub_cancel, one_pow, mul_one, show (-x) ^ r = (-1 : ℝ) ^ r * x ^ r by
      rw [neg_eq_neg_one_mul, mul_pow]]
    calc (t.choose j : ℝ) * x ^ j * ((-1 : ℝ) ^ r * x ^ r * ((t - j).choose r : ℝ))
        = ((t.choose j : ℝ) * ((t - j).choose r : ℝ)) * (-1 : ℝ) ^ r * (x ^ r * x ^ j) := by
            ring
      _ = (t.choose (r + j) : ℝ) * ((r + j).choose j : ℝ) * (-1 : ℝ) ^ r * x ^ (r + j) := by
          rw [hchR, pow_add]
  simp_rw [expectedFingerprint_def, hpoint]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, unitMoment_def]
  · intro l _
    exact ((continuous_subtype_val.pow l).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _

/-! ### Marginal, Product, and Joint Binomial Mixture Laws -/

/-- Evaluation of a finite sum of measures on an arbitrary set. -/
theorem measure_finsetSum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

/-- Markov kernel assigning `Bin(t, p)` on `ℕ` to each success probability `p : unitInterval`. -/
def binomialKernel (t : ℕ) : Kernel unitInterval ℕ where
  toFun p := ProbabilityTheory.binomial t p
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun p : unitInterval ↦ ProbabilityTheory.binomial t p s) =
        fun p : unitInterval ↦
          ∑ k ∈ (Finset.Iic t).filter (· ∈ s),
            ENNReal.ofReal ((t.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (t - k)) := by
      ext p
      rw [ProbabilityTheory.binomial_eq_sum_dirac, measure_finsetSum_apply]
      simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_apply,
        Pi.one_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_filter]
    rw [hfun]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact Measurable.ennreal_ofReal (by fun_prop)

/-- Unfolding lemma for `binomialKernel`. -/
theorem binomialKernel_apply (t : ℕ) (p : unitInterval) :
    binomialKernel t p = ProbabilityTheory.binomial t p := rfl

instance instIsMarkovKernelBinomialKernel (t : ℕ) : IsMarkovKernel (binomialKernel t) where
  isProbabilityMeasure p := by
    rw [binomialKernel_apply]; infer_instance

/-- Marginal binomial mixture measure `P_π = ∫ Bin(t, p) dπ(p)` on `ℕ`. -/
def marginalMeasure (t : ℕ) (π : MixingDist) : Measure ℕ :=
  binomialKernel t ∘ₘ (π : Measure unitInterval)

/-- Unfolding lemma for `marginalMeasure`. -/
theorem marginalMeasure_def (t : ℕ) (π : MixingDist) :
    marginalMeasure t π = binomialKernel t ∘ₘ (π : Measure unitInterval) := rfl

instance instIsProbabilityMeasureMarginalMeasure (t : ℕ) (π : MixingDist) :
    IsProbabilityMeasure (marginalMeasure t π) := by
  rw [marginalMeasure_def]; infer_instance

/-- Closed-form decomposition `marginalMeasure t π` as a weighted sum of Dirac masses on `0..t`. -/
theorem marginalMeasure_eq_sum_dirac (t : ℕ) (π : MixingDist) :
    marginalMeasure t π =
      ∑ j ∈ Finset.Iic t, ENNReal.ofReal (expectedFingerprint t π j) • Measure.dirac j := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [marginalMeasure_def,
    Measure.bind_apply (MeasurableSet.singleton k) (binomialKernel t).aemeasurable]
  have hker (p : unitInterval) :
      binomialKernel t p {k} =
        ENNReal.ofReal (bernsteinBasis t k (p : ℝ)) := by
    rw [binomialKernel_apply, ProbabilityTheory.binomial_singleton, bernsteinBasis_apply]
  simp_rw [hker]
  have hint : Integrable (fun p : unitInterval ↦ bernsteinBasis t k (p : ℝ))
      (π : Measure unitInterval) :=
    integrable_continuous_mixing π
      ((bernsteinPolynomial ℝ t k).continuous.comp continuous_subtype_val)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun p ↦ bernsteinBasis_nonneg t k p.2.1 p.2.2), ← expectedFingerprint_def]
  rw [measure_finsetSum_apply]
  by_cases hk : k ∈ Finset.Iic t
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk.symm]
    · intro hnk; exact absurd hk hnk
  · have hgt : t < k := by simpa [Finset.mem_Iic] using hk
    rw [expectedFingerprint_of_gt hgt, ENNReal.ofReal_zero, Finset.sum_eq_zero]
    intro b hb
    have hne : b ≠ k := by
      intro heq; rw [← heq] at hk; exact hk hb
    simp [hne]

/-- Singleton probability `(marginalMeasure t π).real {j}` equals `expectedFingerprint t π j`. -/
@[simp]
theorem marginalMeasure_real_singleton (t : ℕ) (π : MixingDist) (j : ℕ) :
    (marginalMeasure t π).real {j} = expectedFingerprint t π j := by
  rw [marginalMeasure_eq_sum_dirac, measureReal_def, measure_finsetSum_apply]
  by_cases hj : j ∈ Finset.Iic t
  · rw [Finset.sum_eq_single j]
    · simp [ENNReal.toReal_ofReal (expectedFingerprint_nonneg t π j)]
    · intro b _ hbj; simp [hbj.symm]
    · intro hnj; exact absurd hj hnj
  · have hgt : t < j := by simpa [Finset.mem_Iic] using hj
    rw [expectedFingerprint_of_gt hgt]
    simp only [Finset.mem_Iic, not_le] at hj
    rw [Finset.sum_eq_zero]
    · simp
    · intro b hb
      have hbj : b ≠ j := by
        have : b ≤ t := Finset.mem_Iic.mp hb
        omega
      simp [hbj]

/-- Marginal measure of a point mass `δ_{p₀}` is `Bin(t, p₀)`. -/
@[simp]
theorem marginalMeasure_dirac (t : ℕ) (p₀ : unitInterval) :
    marginalMeasure t (diracMixing p₀) = ProbabilityTheory.binomial t p₀ := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [← ENNReal.ofReal_toReal (a := marginalMeasure t _ _) (measure_ne_top _ _),
    ← measureReal_def, marginalMeasure_real_singleton, expectedFingerprint_dirac,
    ProbabilityTheory.binomial_singleton, bernsteinBasis_apply]

/-- Every function `f : ℕ → E` into a normed group is integrable under `marginalMeasure t π`. -/
theorem integrable_marginalMeasure {E : Type*} [NormedAddCommGroup E]
    (t : ℕ) (π : MixingDist) (f : ℕ → E) : Integrable f (marginalMeasure t π) := by
  rw [marginalMeasure_eq_sum_dirac, integrable_finsetSum_measure]
  intro j _
  exact (integrable_dirac (a := j) (f := f) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- Expectation under `marginalMeasure t π` as a finite fingerprint sum. -/
theorem integral_marginalMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (t : ℕ) (π : MixingDist) (f : ℕ → E) :
    ∫ x, f x ∂(marginalMeasure t π) =
      ∑ j ∈ Finset.Iic t, expectedFingerprint t π j • f j := by
  rw [marginalMeasure_eq_sum_dirac, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [ENNReal.toReal_ofReal (expectedFingerprint_nonneg t π j)]
  · intro j _
    exact (integrable_dirac (a := j) (f := f) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- Tower law: `∫ x, f x ∂(marginalMeasure t π) = ∫ p, (∫ x, f x ∂Bin(t, p)) ∂π`. -/
theorem integral_marginalMeasure_eq_integral_binomial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (t : ℕ) (π : MixingDist) (f : ℕ → E) :
    ∫ x, f x ∂(marginalMeasure t π) =
      ∫ p : unitInterval, (∫ x, f x ∂ProbabilityTheory.binomial t p)
        ∂(π : Measure unitInterval) := by
  rw [integral_marginalMeasure]
  simp_rw [ProbabilityTheory.integral_binomial]
  have hpt (p : unitInterval) :
      ∑ k ∈ Finset.Iic t, ((t.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (t - k)) • f k =
        ∑ k ∈ Finset.Iic t, bernsteinBasis t k (p : ℝ) • f k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [bernsteinBasis_apply]
  simp_rw [hpt]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_const, expectedFingerprint_def]
  · intro j _
    have hcont : Continuous fun p : unitInterval ↦ bernsteinBasis t j (p : ℝ) • f j :=
      ((bernsteinPolynomial ℝ t j).continuous.comp continuous_subtype_val).smul continuous_const
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Product measure `P_π^n` on `Fin n → ℕ` of `n` i.i.d. observations from `marginalMeasure t π`. -/
def iidMarginalMeasure (n t : ℕ) (π : MixingDist) : Measure (Fin n → ℕ) :=
  Measure.pi fun _ : Fin n ↦ marginalMeasure t π

/-- Unfolding lemma for `iidMarginalMeasure`. -/
theorem iidMarginalMeasure_def (n t : ℕ) (π : MixingDist) :
    iidMarginalMeasure n t π = Measure.pi fun _ : Fin n ↦ marginalMeasure t π := rfl

instance instIsProbabilityMeasureIidMarginalMeasure (n t : ℕ) (π : MixingDist) :
    IsProbabilityMeasure (iidMarginalMeasure n t π) := by
  rw [iidMarginalMeasure_def]; infer_instance

/-- Every draw under `marginalMeasure t π` is almost surely at most `t`. -/
theorem ae_le_marginalMeasure (t : ℕ) (π : MixingDist) :
    ∀ᵐ y ∂(marginalMeasure t π), y ≤ t := by
  rw [ae_iff, marginalMeasure_eq_sum_dirac, measure_finsetSum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkt : k ≤ t := Finset.mem_Iic.mp hk
  simp [hkt]

/-- Every coordinate under `iidMarginalMeasure n t π` is almost surely at most `t`. -/
theorem ae_le_iidMarginalMeasure (n t : ℕ) (π : MixingDist) (i : Fin n) :
    ∀ᵐ x ∂(iidMarginalMeasure n t π), x i ≤ t := by
  have hmap : (iidMarginalMeasure n t π).map (fun x : Fin n → ℕ ↦ x i) = marginalMeasure t π :=
    (measurePreserving_eval (fun _ : Fin n ↦ marginalMeasure t π) i).map_eq
  have hm := ae_le_marginalMeasure t π
  rw [← hmap] at hm
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hm

/-- Joint single-draw law `(p, X)` where `p ~ π` and `X | p ~ Bin(t, p)`. -/
def binomialPairMeasure (t : ℕ) (π : MixingDist) : Measure (unitInterval × ℕ) :=
  (π : Measure unitInterval) ⊗ₘ binomialKernel t

/-- Unfolding lemma for `binomialPairMeasure`. -/
theorem binomialPairMeasure_def (t : ℕ) (π : MixingDist) :
    binomialPairMeasure t π = (π : Measure unitInterval) ⊗ₘ binomialKernel t := rfl

instance instIsProbabilityMeasureBinomialPairMeasure (t : ℕ) (π : MixingDist) :
    IsProbabilityMeasure (binomialPairMeasure t π) := by
  rw [binomialPairMeasure_def]; infer_instance

/-- First marginal of `binomialPairMeasure t π` is `π`. -/
@[simp]
theorem binomialPairMeasure_fst (t : ℕ) (π : MixingDist) :
    (binomialPairMeasure t π).map Prod.fst = (π : Measure unitInterval) := by
  change (binomialPairMeasure t π).fst = (π : Measure unitInterval)
  rw [binomialPairMeasure_def, Measure.fst_compProd]

/-- Second marginal of `binomialPairMeasure t π` is `marginalMeasure t π`. -/
@[simp]
theorem binomialPairMeasure_snd (t : ℕ) (π : MixingDist) :
    (binomialPairMeasure t π).map Prod.snd = marginalMeasure t π := by
  change (binomialPairMeasure t π).snd = marginalMeasure t π
  rw [binomialPairMeasure_def, Measure.snd_compProd, marginalMeasure_def]

/-- Joint `n`-sample law of `(p_i, X_i)_{i : Fin n}` with i.i.d. latent parameters and binomial
observations. -/
def binomialJointMeasure (n t : ℕ) (π : MixingDist) : Measure (Fin n → unitInterval × ℕ) :=
  Measure.pi fun _ : Fin n ↦ binomialPairMeasure t π

/-- Unfolding lemma for `binomialJointMeasure`. -/
theorem binomialJointMeasure_def (n t : ℕ) (π : MixingDist) :
    binomialJointMeasure n t π = Measure.pi fun _ : Fin n ↦ binomialPairMeasure t π := rfl

instance instIsProbabilityMeasureBinomialJointMeasure (n t : ℕ) (π : MixingDist) :
    IsProbabilityMeasure (binomialJointMeasure n t π) := by
  rw [binomialJointMeasure_def]; infer_instance

/-- Projection onto the latent parameters `(p_i)_{i : Fin n}` recovers `π^n`. -/
theorem binomialJointMeasure_map_fst (n t : ℕ) (π : MixingDist) :
    (binomialJointMeasure n t π).map (fun z i ↦ (z i).1) =
      Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval) := by
  rw [binomialJointMeasure_def, Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable]
  simp [binomialPairMeasure_fst]

/-- Projection onto the observations `(X_i)_{i : Fin n}` recovers `iidMarginalMeasure n t π`. -/
theorem binomialJointMeasure_map_snd (n t : ℕ) (π : MixingDist) :
    (binomialJointMeasure n t π).map (fun z i ↦ (z i).2) = iidMarginalMeasure n t π := by
  rw [binomialJointMeasure_def, iidMarginalMeasure_def,
    Measure.pi_map_pi fun _ ↦ measurable_snd.aemeasurable]
  simp [binomialPairMeasure_snd]

/-- Observed fingerprint `n_j(X) = #{i : Fin n | X i = j}` (eq. 314). -/
def observedFingerprint {n : ℕ} (x : Fin n → ℕ) (j : ℕ) : ℕ :=
  ∑ i : Fin n, if x i = j then 1 else 0

/-- Unfolding lemma for `observedFingerprint`. -/
theorem observedFingerprint_def {n : ℕ} (x : Fin n → ℕ) (j : ℕ) :
    observedFingerprint x j = ∑ i : Fin n, if x i = j then 1 else 0 := rfl

/-- Observed empirical distribution `π̂(X) = n⁻¹ ∑ δ_{X_i / t}` on `unitInterval`. -/
def empiricalBinomialMeasure {n : ℕ} [NeZero n] (t : ℕ) (x : Fin n → ℕ) : MixingDist :=
  TauCeti.Probability.empiricalMeasureOfFintype fun i : Fin n ↦
    ⟨min 1 ((x i : ℝ) / t), by positivity, min_le_left _ _⟩

/-- Unfolding lemma for `empiricalBinomialMeasure`. -/
theorem empiricalBinomialMeasure_def {n : ℕ} [NeZero n] (t : ℕ) (x : Fin n → ℕ) :
    empiricalBinomialMeasure t x = TauCeti.Probability.empiricalMeasureOfFintype fun i : Fin n ↦
      ⟨min 1 ((x i : ℝ) / t), by positivity, min_le_left _ _⟩ := rfl

/-- Unobserved empirical mixing distribution `π̃(p) = n⁻¹ ∑ δ_{p_i}` on `unitInterval`. -/
def empiricalMixingMeasure {n : ℕ} [NeZero n] (p : Fin n → unitInterval) : MixingDist :=
  TauCeti.Probability.empiricalMeasureOfFintype p

/-- Unfolding lemma for `empiricalMixingMeasure`. -/
theorem empiricalMixingMeasure_def {n : ℕ} [NeZero n] (p : Fin n → unitInterval) :
    empiricalMixingMeasure p = TauCeti.Probability.empiricalMeasureOfFintype p := rfl

/-! ### `1`-Wasserstein Distance on `[0, 1]` -/

/-- Canonical embedding of `π : MixingDist` as a probability measure on `ℝ` supported on
`[0, 1]`. -/
def realMeasure (π : MixingDist) : Measure ℝ :=
  (π : Measure unitInterval).map Subtype.val

/-- Unfolding lemma for `realMeasure`. -/
theorem realMeasure_def (π : MixingDist) :
    realMeasure π = (π : Measure unitInterval).map Subtype.val := rfl

instance instIsProbabilityMeasureRealMeasure (π : MixingDist) :
    IsProbabilityMeasure (realMeasure π) := by
  rw [realMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance

/-- Real measure of `diracMixing p₀` is `Measure.dirac (p₀ : ℝ)`. -/
@[simp]
theorem realMeasure_dirac (p₀ : unitInterval) :
    realMeasure (diracMixing p₀) = Measure.dirac (p₀ : ℝ) := by
  rw [realMeasure_def, diracMixing_coe, Measure.map_dirac' measurable_subtype_coe p₀]

/-- `cdf (realMeasure π) s = 0` for `s < 0`. -/
theorem cdf_realMeasure_eq_zero_of_lt {π : MixingDist} {s : ℝ} (hs : s < 0) :
    cdf (realMeasure π) s = 0 := by
  rw [cdf_eq_real, Measure.real, realMeasure_def,
    Measure.map_apply measurable_subtype_coe measurableSet_Iic]
  have hempty : (Subtype.val ⁻¹' Set.Iic s : Set unitInterval) = ∅ := by
    ext p; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact hs.trans_le p.2.1
  rw [hempty, measure_empty, ENNReal.toReal_zero]

/-- `cdf (realMeasure π) s = 1` for `1 ≤ s`. -/
theorem cdf_realMeasure_eq_one_of_le {π : MixingDist} {s : ℝ} (hs : 1 ≤ s) :
    cdf (realMeasure π) s = 1 := by
  rw [cdf_eq_real, Measure.real, realMeasure_def,
    Measure.map_apply measurable_subtype_coe measurableSet_Iic]
  have huniv : (Subtype.val ⁻¹' Set.Iic s : Set unitInterval) = Set.univ := by
    ext p; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
    exact p.2.2.trans hs
  rw [huniv, measure_univ, ENNReal.toReal_one]

/-- `1`-Wasserstein distance `W_1(π₁, π₀)` between mixing distributions on `[0, 1]`, backed by
`TauCeti.wassersteinEDist 1`. -/
def w1Dist (π₁ π₀ : MixingDist) : ℝ :=
  (TauCeti.wassersteinEDist 1 (π₁ : Measure unitInterval) (π₀ : Measure unitInterval)).toReal

/-- Unfolding lemma for `w1Dist`. -/
theorem w1Dist_def (π₁ π₀ : MixingDist) :
    w1Dist π₁ π₀ =
      (TauCeti.wassersteinEDist 1 (π₁ : Measure unitInterval) (π₀ : Measure unitInterval)).toReal :=
  rfl

/-- `TauCeti.wassersteinEDist 1` on `MixingDist` is at most `1`, hence finite. -/
theorem wassersteinEDist_one_mixing_le_one (π₁ π₀ : MixingDist) :
    TauCeti.wassersteinEDist 1 (π₁ : Measure unitInterval) (π₀ : Measure unitInterval) ≤ 1 := by
  let γ : Measure (unitInterval × unitInterval) :=
    (π₁ : Measure unitInterval).prod (π₀ : Measure unitInterval)
  have hγ : TauCeti.IsCoupling γ (π₁ : Measure unitInterval) (π₀ : Measure unitInterval) :=
    TauCeti.isCoupling_prod (π₁ : Measure unitInterval) (π₀ : Measure unitInterval)
  refine (TauCeti.wassersteinEDist_le hγ 1).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm]
  · have hpt : ∀ z : unitInterval × unitInterval,
        ‖edist z.1 z.2‖ₑ ≤ 1 := fun z ↦ by
      rw [eNorm_eq_self, edist_dist, Subtype.dist_eq, Real.dist_eq]
      refine ENNReal.ofReal_le_one.mpr ?_
      exact abs_le.mpr ⟨by linarith [z.1.2.1, z.2.2.2], by linarith [z.1.2.2, z.2.2.1]⟩
    have hint : ∫⁻ z : unitInterval × unitInterval, ‖edist z.1 z.2‖ₑ ∂γ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂γ :=
      lintegral_mono hpt
    have : IsProbabilityMeasure γ := inferInstance
    simpa using hint
  · exact continuous_edist.aestronglyMeasurable

/-- `TauCeti.wassersteinEDist 1` on `MixingDist` is finite. -/
theorem wassersteinEDist_one_mixing_ne_top (π₁ π₀ : MixingDist) :
    TauCeti.wassersteinEDist 1 (π₁ : Measure unitInterval) (π₀ : Measure unitInterval) ≠ ∞ :=
  (wassersteinEDist_one_mixing_le_one π₁ π₀).trans_lt ENNReal.one_lt_top |>.ne

/-- Nonnegativity of `w1Dist`. -/
theorem w1Dist_nonneg (π₁ π₀ : MixingDist) : 0 ≤ w1Dist π₁ π₀ :=
  ENNReal.toReal_nonneg

/-- Upper bound `w1Dist π₁ π₀ ≤ 1`. -/
theorem w1Dist_le_one (π₁ π₀ : MixingDist) : w1Dist π₁ π₀ ≤ 1 := by
  rw [w1Dist_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (wassersteinEDist_one_mixing_le_one π₁ π₀)

/-- Self-distance `w1Dist π π = 0`. -/
@[simp]
theorem w1Dist_self (π : MixingDist) : w1Dist π π = 0 := by
  simp [w1Dist_def, TauCeti.wassersteinEDist_self]

/-- Symmetry `w1Dist π₁ π₀ = w1Dist π₀ π₁`. -/
theorem w1Dist_comm (π₁ π₀ : MixingDist) : w1Dist π₁ π₀ = w1Dist π₀ π₁ := by
  rw [w1Dist_def, w1Dist_def, TauCeti.wassersteinEDist_comm continuous_edist.measurable]

/-- Triangle inequality for `w1Dist`. -/
theorem w1Dist_triangle (π₁ π₂ π₃ : MixingDist) :
    w1Dist π₁ π₃ ≤ w1Dist π₁ π₂ + w1Dist π₂ π₃ := by
  rw [w1Dist_def, w1Dist_def, w1Dist_def,
    ← ENNReal.toReal_add (wassersteinEDist_one_mixing_ne_top π₁ π₂)
      (wassersteinEDist_one_mixing_ne_top π₂ π₃)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨wassersteinEDist_one_mixing_ne_top π₁ π₂,
      wassersteinEDist_one_mixing_ne_top π₂ π₃⟩)
    (TauCeti.wassersteinEDist_triangle continuous_edist.measurable le_rfl
      (π₁ : Measure unitInterval) (π₂ : Measure unitInterval) (π₃ : Measure unitInterval))

/-- Invariance of `wassersteinEDist 1` under pushing forward to `ℝ`. -/
theorem wassersteinEDist_one_realMeasure_eq (π₁ π₀ : MixingDist) :
    TauCeti.wassersteinEDist 1 (realMeasure π₁) (realMeasure π₀) =
      TauCeti.wassersteinEDist 1 (π₁ : Measure unitInterval) (π₀ : Measure unitInterval) := by
  rw [realMeasure_def, realMeasure_def]
  exact TauCeti.wassersteinEDist_map_eq (p := 1)
    (MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1)))
    isometry_subtype_coe (π₁ : Measure unitInterval) (π₀ : Measure unitInterval)

/-- `w1Dist` equals the `1`-Wasserstein distance between the real pushforwards. -/
theorem w1Dist_eq_realMeasure (π₁ π₀ : MixingDist) :
    w1Dist π₁ π₀ = (TauCeti.wassersteinEDist 1 (realMeasure π₁) (realMeasure π₀)).toReal := by
  rw [w1Dist_def, wassersteinEDist_one_realMeasure_eq]

/-- Dual weak bound: `|∫ f dπ₁ - ∫ f dπ₀| ≤ L * w1Dist π₁ π₀` for `L`-Lipschitz `f`. -/
theorem abs_integral_sub_integral_le_mul_w1Dist {π₁ π₀ : MixingDist} {L : ℝ≥0}
    {f : unitInterval → ℝ} (hf : LipschitzWith L f) :
    |∫ x, f x ∂(π₁ : Measure unitInterval) - ∫ x, f x ∂(π₀ : Measure unitInterval)| ≤
      (L : ℝ) * w1Dist π₁ π₀ := by
  rcases eq_or_ne L 0 with rfl | hL
  · have hconst : ∀ x y : unitInterval, f x = f y := fun x y ↦ by
      have := hf.dist_le_mul x y
      simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at this
      exact this
    have hc : ∀ x, f x = f 0 := fun x ↦ hconst x 0
    simp_rw [hc, integral_const, probReal_univ, smul_eq_mul, sub_self, abs_zero]
    simp
  · have hLpos : (0 : ℝ) < L := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL)
    let g : unitInterval → ℝ := fun x ↦ (L : ℝ)⁻¹ * f x
    have hg : LipschitzWith 1 g := lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      have hdist : dist (g x) (g y) = |(L : ℝ)⁻¹| * dist (f x) (f y) := by
        simp [g, Real.dist_eq, ← mul_sub, abs_mul]
      rw [hdist, abs_of_pos (inv_pos.mpr hLpos), NNReal.coe_one, one_mul]
      have hfxy := hf.dist_le_mul x y
      calc (L : ℝ)⁻¹ * dist (f x) (f y)
          ≤ (L : ℝ)⁻¹ * ((L : ℝ) * dist x y) := by gcongr
        _ = dist x y := by rw [← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul]
    have hgn : LipschitzWith 1 (-g) := hg.neg
    have hint1 : Integrable g (π₁ : Measure unitInterval) :=
      integrable_continuous_mixing π₁ hg.continuous
    have hint0 : Integrable g (π₀ : Measure unitInterval) :=
      integrable_continuous_mixing π₀ hg.continuous
    have hpos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg hint1 hint0
    have hneg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      hgn hint1.neg hint0.neg
    have hposR : ∫ x, g x ∂(π₁ : Measure unitInterval) - ∫ x, g x ∂(π₀ : Measure unitInterval) ≤
        w1Dist π₁ π₀ := by
      rw [w1Dist_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (wassersteinEDist_one_mixing_ne_top π₁ π₀)).mp hpos
    have hnegR : -(∫ x, g x ∂(π₁ : Measure unitInterval) - ∫ x, g x ∂(π₀ : Measure unitInterval)) ≤
        w1Dist π₁ π₀ := by
      rw [w1Dist_def]
      have heq : -(∫ x, g x ∂(π₁ : Measure unitInterval) -
          ∫ x, g x ∂(π₀ : Measure unitInterval)) =
          ∫ x, (-g) x ∂(π₁ : Measure unitInterval) -
            ∫ x, (-g) x ∂(π₀ : Measure unitInterval) := by
        simp only [Pi.neg_apply, integral_neg]; ring
      rw [heq]
      exact (ENNReal.ofReal_le_iff_le_toReal (wassersteinEDist_one_mixing_ne_top π₁ π₀)).mp hneg
    have habs : |∫ x, g x ∂(π₁ : Measure unitInterval) - ∫ x, g x ∂(π₀ : Measure unitInterval)| ≤
        w1Dist π₁ π₀ := abs_le.mpr ⟨by linarith, hposR⟩
    have hscale :
        ∫ x, g x ∂(π₁ : Measure unitInterval) - ∫ x, g x ∂(π₀ : Measure unitInterval) =
          (L : ℝ)⁻¹ * (∫ x, f x ∂(π₁ : Measure unitInterval) -
            ∫ x, f x ∂(π₀ : Measure unitInterval)) := by
      simp [g, integral_const_mul, mul_sub]
    rw [hscale, abs_mul, abs_of_pos (inv_pos.mpr hLpos)] at habs
    exact (inv_mul_le_iff₀ hLpos).mp habs

/-- `1`-Lipschitz specialization of `abs_integral_sub_integral_le_mul_w1Dist`. -/
theorem abs_integral_sub_integral_le_w1Dist {π₁ π₀ : MixingDist}
    {f : unitInterval → ℝ} (hf : LipschitzWith 1 f) :
    |∫ x, f x ∂(π₁ : Measure unitInterval) - ∫ x, f x ∂(π₀ : Measure unitInterval)| ≤
      w1Dist π₁ π₀ := by
  simpa using abs_integral_sub_integral_le_mul_w1Dist hf

/-- One-dimensional CDF representation `W_1(π₁, π₀) = ∫_{0}^{1} |F_{π₁}(s) - F_{π₀}(s)| ds`. -/
theorem w1Dist_eq_integral_cdf_sub (π₁ π₀ : MixingDist) :
    w1Dist π₁ π₀ = ∫ s in (0 : ℝ)..1, |cdf (realMeasure π₁) s - cdf (realMeasure π₀) s| := by
  rw [w1Dist_eq_realMeasure, TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub]
  have hae : (fun s : ℝ ↦ ‖cdf (realMeasure π₁) s - cdf (realMeasure π₀) s‖ₑ) =ᵐ[volume]
      (Set.Ioc (0 : ℝ) 1).indicator
        (fun s : ℝ ↦ ENNReal.ofReal |cdf (realMeasure π₁) s - cdf (realMeasure π₀) s|) := by
    have hne0 : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := Measure.ae_ne volume 0
    filter_upwards [hne0] with s hs0
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs, Real.eNorm_eq_ofReal_abs]
    · rw [Set.indicator_of_notMem hs]
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
      rcases hs with hle | hgt
      · have hlt : s < 0 := lt_of_le_of_ne hle hs0
        simp [cdf_realMeasure_eq_zero_of_lt hlt]
      · simp [cdf_realMeasure_eq_one_of_le hgt.le]
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioc]
  have hbdd : ∀ s : ℝ, |cdf (realMeasure π₁) s - cdf (realMeasure π₀) s| ≤ 2 := fun s ↦ by
    have h1 := cdf_nonneg (realMeasure π₁) s
    have h2 := cdf_le_one (realMeasure π₁) s
    have h3 := cdf_nonneg (realMeasure π₀) s
    have h4 := cdf_le_one (realMeasure π₀) s
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hint_on : IntervalIntegrable
      (fun s : ℝ ↦ |cdf (realMeasure π₁) s - cdf (realMeasure π₀) s|) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ 2 (ae_of_all _ fun s ↦ ?_)
    · exact (continuous_abs.measurable.comp ((cdf (realMeasure π₁)).mono.measurable.sub
        (cdf (realMeasure π₀)).mono.measurable)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hbdd s
  have hint : IntegrableOn
      (fun s : ℝ ↦ |cdf (realMeasure π₁) s - cdf (realMeasure π₀) s|) (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_on
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _),
    intervalIntegral.integral_of_le zero_le_one]

/-- Distance from a mixing distribution `π` to a nonempty set `D₀` (eq. 1056 / 1843). -/
def w1DistToSet (π : MixingDist) (D₀ : Set MixingDist) : ℝ :=
  sInf {r : ℝ | ∃ π₀ ∈ D₀, r = w1Dist π π₀}

/-- Unfolding lemma for `w1DistToSet`. -/
theorem w1DistToSet_def (π : MixingDist) (D₀ : Set MixingDist) :
    w1DistToSet π D₀ = sInf {r : ℝ | ∃ π₀ ∈ D₀, r = w1Dist π π₀} := rfl

/-- Nonnegativity of `w1DistToSet`. -/
theorem w1DistToSet_nonneg (π : MixingDist) {D₀ : Set MixingDist} (hD₀ : D₀.Nonempty) :
    0 ≤ w1DistToSet π D₀ := by
  obtain ⟨π₀, hπ₀⟩ := hD₀
  exact le_csInf ⟨w1Dist π π₀, π₀, hπ₀, rfl⟩ fun _ ⟨_, _, hr⟩ ↦ hr ▸ w1Dist_nonneg _ _

/-- `w1DistToSet π D₀ ≤ w1Dist π π₀` for any `π₀ ∈ D₀`. -/
theorem w1DistToSet_le (π : MixingDist) {D₀ : Set MixingDist} {π₀ : MixingDist} (hπ₀ : π₀ ∈ D₀) :
    w1DistToSet π D₀ ≤ w1Dist π π₀ :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ w1Dist_nonneg _ _⟩ ⟨π₀, hπ₀, rfl⟩

/-- Distance `W_1(π, S)` to the point-mass set equals `⨅ p₀, W_1(π, δ_{p₀})`. -/
theorem w1DistToSet_pointMassSet_le (π : MixingDist) (p₀ : unitInterval) :
    w1DistToSet π pointMassSet ≤ w1Dist π (diracMixing p₀) :=
  w1DistToSet_le π (mem_pointMassSet_dirac p₀)

end

end Papers.arxiv_2504_13977


