module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2508_16485.LangevinFlow
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Target and Phase-Space Gibbs Measures for Underdamped Langevin Diffusion

This module defines the Gibbs Hamiltonian `gibbsPotential`, the target normalizing constant
`targetGibbsZ`, the target Gibbs probability measure `targetGibbsMeasure`, the centered isotropic
velocity Gaussian `gaussianVec`, and the phase-space stationary measure `gibbsMeasure` for
`arXiv:2508.16485v1`, and proves positivity, finiteness, explicit Lebesgue densities, stationary
`MemLp` moment integrability under `(A.1)` and `(A.2)`, and marginal distributions, all under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».gibbsPotential`, `Papers.«arxiv-2508.16485».targetGibbsZ`,
  `Papers.«arxiv-2508.16485».targetGibbsMeasure`, `Papers.«arxiv-2508.16485».gaussianVec`,
  `Papers.«arxiv-2508.16485».gibbsMeasure`: Gibbs Hamiltonian, partition function, target and
  velocity marginals, and phase-space invariant measure.
* `Papers.«arxiv-2508.16485».HasPotentialA1.quadratic_lower_bound`,
  `HasPotentialA1.integrable_pow_mul_exp_neg`, `HasPotentialA1.targetGibbsZ_pos`,
  `HasPotentialA1.targetGibbsMeasure_eq_withDensity`,
  `HasPotentialA1.isProbabilityMeasure_targetGibbsMeasure`,
  `HasPotentialA1.memLp_id_targetGibbsMeasure`,
  `HasPotentialA1.memLp_gradient_targetGibbsMeasure`: target Gibbs normalization, density, and
  stationary `MemLp` bounds.
* `Papers.«arxiv-2508.16485».gaussianVec_eq_withDensity`, `hasLaw_coord_gaussianVec`,
  `memLp_id_gaussianVec`, `HasPotentialA1.gibbsMeasure_eq_withDensity`,
  `map_phaseFst_gibbsMeasure`, `HasPotentialA1.map_phaseSnd_gibbsMeasure`,
  `HasPotentialA1.memLp_id_gibbsMeasure`: Gaussian velocity and phase-space Gibbs identities.

## Source correspondence

* Section 1 (`eq:target_distribution`, `eq:ULD`) and Section 2.3–Appendix A in
  `arXiv:2508.16485v1`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace MatrixOrder

section Definitions

/-- Gibbs Hamiltonian `H(x, v) = f(x) + (1 / (2 u)) * ‖v‖²` for underdamped Langevin
dynamics (`eq:ULD`). -/
def gibbsPotential {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f x + (1 / (2 * u)) * ‖v‖ ^ 2

theorem gibbsPotential_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ) :
    gibbsPotential f u = fun x v ↦ f x + (1 / (2 * u)) * ‖v‖ ^ 2 := by
  ext x v
  rw [gibbsPotential]

@[simp]
theorem gibbsPotential_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    gibbsPotential f u x v = f x + (1 / (2 * u)) * ‖v‖ ^ 2 := by
  rw [gibbsPotential]

/-- Normalizing constant `Z = ∫ exp(-f(x)) dx` for the target Gibbs distribution
(`eq:target_distribution`). -/
def targetGibbsZ {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-f x)

theorem targetGibbsZ_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    targetGibbsZ f = ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-f x) := by
  rw [targetGibbsZ]

/-- Normalized target Gibbs probability measure `p(dx) ∝ exp(-f(x)) dx`
(`eq:target_distribution`). -/
def targetGibbsMeasure {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-f x))
  (volume.withDensity w Set.univ)⁻¹ • (volume.withDensity w)

theorem targetGibbsMeasure_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    targetGibbsMeasure f =
      let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-f x))
      (volume.withDensity w Set.univ)⁻¹ • (volume.withDensity w) := by
  rw [targetGibbsMeasure]

/-- Centered isotropic `d`-dimensional Gaussian velocity law `N(0, u I_d)`. -/
def gaussianVec {d : ℕ} (u : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian 0 (u • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem gaussianVec_def {d : ℕ} (u : ℝ) :
    gaussianVec u = multivariateGaussian 0 (u • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [gaussianVec]

/-- Stationary phase-space Gibbs measure `π` on `Euc(d + d)` obtained by packing
`(targetGibbsMeasure f).prod (gaussianVec u)` via `phasePack d`. -/
def gibbsMeasure {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ) :
    Measure (EuclideanSpace ℝ (Fin (d + d))) :=
  ((targetGibbsMeasure f).prod (gaussianVec u)).map (phasePack d)

theorem gibbsMeasure_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ) :
    gibbsMeasure f u = ((targetGibbsMeasure f).prod (gaussianVec u)).map (phasePack d) := by
  rw [gibbsMeasure]

end Definitions

/-! ### Positivity, Finiteness, Densities, `MemLp` Moments, and Marginals -/

section MeasureProperties

/-- Quadratic lower bound `f(x) ≥ (m / 4) ‖x‖² - (‖∇ f 0‖² / m - f 0)` under `(A.1)`. -/
theorem HasPotentialA1.quadratic_lower_bound {d : ℕ} {m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f)
    (x : EuclideanSpace ℝ (Fin d)) :
    (m / 4) * ‖x‖ ^ 2 - (‖gradient f 0‖ ^ 2 / m - f 0) ≤ f x := by
  have hm : 0 < m := ha1.pos
  have htan := (hasPotentialA1_iff_tangent.mp ha1).2.2 0 x
  simp only [sub_zero, zero_sub, norm_neg] at htan
  have hcs : -⟪gradient f 0, x⟫ ≤ ‖gradient f 0‖ * ‖x‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm (gradient f 0) x)
  have hsq : 0 ≤ (m / 2 * ‖x‖ - ‖gradient f 0‖) ^ 2 := sq_nonneg _
  have hquad : ‖gradient f 0‖ * ‖x‖ ≤ (m / 4) * ‖x‖ ^ 2 + ‖gradient f 0‖ ^ 2 / m := by
    have hmul : m * (‖gradient f 0‖ * ‖x‖) ≤ m * ((m / 4) * ‖x‖ ^ 2 + ‖gradient f 0‖ ^ 2 / m) := by
      have hid : m * ((m / 4) * ‖x‖ ^ 2 + ‖gradient f 0‖ ^ 2 / m) =
          (m / 2 * ‖x‖) ^ 2 + ‖gradient f 0‖ ^ 2 := by
        field_simp [hm.ne']
        ring
      rw [hid]
      nlinarith
    exact le_of_mul_le_mul_left hmul hm
  linarith

private lemma integrable_pow_mul_exp_neg_of_quadratic_lower {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) {c C₀ : ℝ} (hc : 0 < c)
    (hbd : ∀ x : EuclideanSpace ℝ (Fin d), c * ‖x‖ ^ 2 - C₀ ≤ f x) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k * Real.exp (-f x)) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k * Real.exp (-f x)) volume :=
    ((continuous_norm.pow k).mul
      (Real.continuous_exp.comp hf_cont.neg)).measurable.aestronglyMeasurable
  have hbase : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(1 * ‖x‖))) volume :=
    TauCeti.integrable_exp_neg_mul_norm volume one_pos
  let K : ℝ := (k.factorial : ℝ) * Real.exp (C₀ + 1 / c)
  refine (hbase.const_mul K).mono' hmeas (.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ ‖x‖ ^ k * Real.exp (-f x) :=
    mul_nonneg (pow_nonneg (norm_nonneg x) k) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  have hpow : ‖x‖ ^ k ≤ (k.factorial : ℝ) * Real.exp ‖x‖ := by
    have h1 := Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) k
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rwa [div_le_iff₀ hfac, mul_comm] at h1
  have hquad : -(c * ‖x‖ ^ 2) ≤ -(2 * ‖x‖) + 1 / c := by
    have hsq : 0 ≤ c * (‖x‖ - 1 / c) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    have hid : c * (‖x‖ - 1 / c) ^ 2 = c * ‖x‖ ^ 2 - 2 * ‖x‖ + 1 / c := by
      field_simp [hc.ne']
      ring
    linarith
  have hexp : Real.exp (-f x) ≤ Real.exp (C₀ + 1 / c) * Real.exp (-(2 * ‖x‖)) := by
    have h1 : -f x ≤ (C₀ + 1 / c) + -(2 * ‖x‖) := by linarith [hbd x, hquad]
    calc Real.exp (-f x) ≤ Real.exp ((C₀ + 1 / c) + -(2 * ‖x‖)) := Real.exp_le_exp.mpr h1
      _ = Real.exp (C₀ + 1 / c) * Real.exp (-(2 * ‖x‖)) := Real.exp_add _ _
  calc ‖x‖ ^ k * Real.exp (-f x)
      ≤ ((k.factorial : ℝ) * Real.exp ‖x‖) *
          (Real.exp (C₀ + 1 / c) * Real.exp (-(2 * ‖x‖))) :=
        mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
    _ = K * (Real.exp ‖x‖ * Real.exp (-(2 * ‖x‖))) := by dsimp only [K]; ring
    _ = K * Real.exp (-(1 * ‖x‖)) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- For every `k : ℕ`, `‖x‖^k * exp(-f x)` is Lebesgue-integrable under `(A.1)`. -/
theorem HasPotentialA1.integrable_pow_mul_exp_neg {d : ℕ} {m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k * Real.exp (-f x)) volume :=
  integrable_pow_mul_exp_neg_of_quadratic_lower ha1.differentiable.continuous
    (by linarith [ha1.pos]) (ha1.quadratic_lower_bound) k

/-- `exp(-f x)` is Lebesgue-integrable under `(A.1)`. -/
theorem HasPotentialA1.integrable_exp_neg {d : ℕ} {m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-f x)) volume := by
  simpa using ha1.integrable_pow_mul_exp_neg 0

/-- Under `(A.1)`, the normalizing constant `targetGibbsZ f` is strictly positive. -/
theorem HasPotentialA1.targetGibbsZ_pos {d : ℕ} {m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f) :
    0 < targetGibbsZ f := by
  rw [targetGibbsZ_def,
    integral_pos_iff_support_of_nonneg (fun x ↦ (Real.exp_pos (-f x)).le) ha1.integrable_exp_neg]
  have hsupp : Function.support (fun x ↦ Real.exp (-f x)) = Set.univ := by
    ext x
    simp [Real.exp_ne_zero]
  rw [hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- Explicit normalized Lebesgue density representation of `targetGibbsMeasure f` under `(A.1)`. -/
theorem HasPotentialA1.targetGibbsMeasure_eq_withDensity {d : ℕ} {m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f) :
    targetGibbsMeasure f =
      volume.withDensity (fun x ↦ ENNReal.ofReal ((targetGibbsZ f)⁻¹ * Real.exp (-f x))) := by
  rw [targetGibbsMeasure_def]
  let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-f x))
  change (volume.withDensity w Set.univ)⁻¹ • (volume.withDensity w) = _
  have hw_meas : Measurable w :=
    (Real.continuous_exp.comp ha1.differentiable.continuous.neg).measurable.ennreal_ofReal
  have hmass : volume.withDensity w Set.univ = ENNReal.ofReal (targetGibbsZ f) := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal ha1.integrable_exp_neg
        (.of_forall fun x ↦ (Real.exp_pos _).le),
      targetGibbsZ_def]
  rw [hmass, ← ENNReal.ofReal_inv_of_pos ha1.targetGibbsZ_pos, ← withDensity_smul _ hw_meas]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul, w]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha1.targetGibbsZ_pos.le)]

/-- Under `(A.1)`, `targetGibbsMeasure f` is a probability measure. -/
theorem HasPotentialA1.isProbabilityMeasure_targetGibbsMeasure {d : ℕ} {m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f) :
    IsProbabilityMeasure (targetGibbsMeasure f) := by
  rw [ha1.targetGibbsMeasure_eq_withDensity]
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (ha1.integrable_exp_neg.const_mul _)
      (.of_forall fun x ↦ mul_nonneg (inv_nonneg.mpr ha1.targetGibbsZ_pos.le)
        (Real.exp_pos _).le),
    integral_const_mul, ← targetGibbsZ_def, inv_mul_cancel₀ ha1.targetGibbsZ_pos.ne',
    ENNReal.ofReal_one]

private lemma memLp_of_integrable_norm_pow_nat {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {f : α → E} {n : ℕ} (hn : 1 ≤ n)
    (hf : AEStronglyMeasurable f μ) (hint : Integrable (fun x ↦ ‖f x‖ ^ n) μ) :
    MemLp f (n : ℝ≥0∞) μ := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hn0 hnt hf, ENNReal.toReal_natCast]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hlint := ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun x ↦ pow_nonneg (norm_nonneg _) n)
  have hcongr : ∫⁻ x, ‖f x‖ₑ ^ (n : ℝ) ∂μ = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ n) ∂μ :=
    lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (Nat.cast_nonneg n),
        Real.rpow_natCast]
  rw [hcongr, ← hlint]
  exact ENNReal.ofReal_ne_top

/-- Under `(A.1)`, `id` belongs to `L^p(targetGibbsMeasure f)` for every `p ≠ ∞`. -/
theorem HasPotentialA1.memLp_id_targetGibbsMeasure {d : ℕ} {m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp id p (targetGibbsMeasure f) := by
  have : IsProbabilityMeasure (targetGibbsMeasure f) := ha1.isProbabilityMeasure_targetGibbsMeasure
  let n : ℕ := max 1 ⌈p.toReal⌉₊
  have hn1 : 1 ≤ n := le_max_left _ _
  have hle : p ≤ (n : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hp]
    calc ENNReal.ofReal p.toReal ≤ ENNReal.ofReal (n : ℝ) :=
          ENNReal.ofReal_le_ofReal ((Nat.le_ceil p.toReal).trans
            (by exact_mod_cast le_max_right 1 _))
      _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
  have hmem_n : MemLp id (n : ℝ≥0∞) (targetGibbsMeasure f) := by
    rw [ha1.targetGibbsMeasure_eq_withDensity]
    refine memLp_of_integrable_norm_pow_nat hn1 measurable_id.aestronglyMeasurable ?_
    have hρ_m : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (targetGibbsZ f)⁻¹ * Real.exp (-f x)) volume :=
      (measurable_const.mul
        (Real.continuous_exp.comp ha1.differentiable.continuous.neg).measurable).aemeasurable
    have hρ_nn : 0 ≤ᵐ[volume] fun x : EuclideanSpace ℝ (Fin d) ↦
        (targetGibbsZ f)⁻¹ * Real.exp (-f x) :=
      .of_forall fun x ↦ mul_nonneg (inv_nonneg.mpr ha1.targetGibbsZ_pos.le) (Real.exp_pos _).le
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_m hρ_nn]
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ((targetGibbsZ f)⁻¹ * Real.exp (-f x)) • ‖id x‖ ^ n) =
        fun x ↦ (targetGibbsZ f)⁻¹ * (‖x‖ ^ n * Real.exp (-f x)) := by
      ext x
      simp only [smul_eq_mul, id_eq]
      ring
    rw [heq]
    exact (ha1.integrable_pow_mul_exp_neg n).const_mul _
  exact hmem_n.mono_exponent hle

/-- Under `(A.1)` and `(A.2)`, `gradient f` belongs to `L^p(targetGibbsMeasure f)` for all
`p ≠ ∞`. -/
theorem HasPotentialA1.memLp_gradient_targetGibbsMeasure {d : ℕ} {m M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (gradient f) p (targetGibbsMeasure f) := by
  have : IsProbabilityMeasure (targetGibbsMeasure f) := ha1.isProbabilityMeasure_targetGibbsMeasure
  have hgrad_cont : Continuous (gradient f) :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M₁ ha2.nonneg]
      exact ha2.lipschitz x y).continuous
  have hbd : ∀ x, ‖gradient f x‖ ≤ ‖gradient f 0‖ + M₁ * ‖x‖ := fun x ↦ by
    have h1 := ha2.lipschitz x 0
    have h2 := norm_sub_norm_le (gradient f x) (gradient f 0)
    simp only [sub_zero] at h1
    linarith
  have hdom : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖gradient f 0‖ + M₁ * ‖x‖) p
      (targetGibbsMeasure f) :=
    (memLp_const (μ := targetGibbsMeasure f) ‖gradient f 0‖).add
      ((ha1.memLp_id_targetGibbsMeasure hp).norm.const_mul M₁)
  exact hdom.mono' hgrad_cont.measurable.aestronglyMeasurable (.of_forall hbd)

private lemma posDef_smul_one {d : ℕ} {u : ℝ} (hu : 0 < u) :
    (u • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hu

/-- `gaussianVec u` is a probability measure for every `u : ℝ`. -/
theorem isProbabilityMeasure_gaussianVec {d : ℕ} (u : ℝ) :
    IsProbabilityMeasure (gaussianVec (d := d) u) := by
  rw [gaussianVec_def]
  infer_instance

/-- Explicit Lebesgue density of `gaussianVec u` when `0 < u`. -/
theorem gaussianVec_eq_withDensity {d : ℕ} {u : ℝ} (hu : 0 < u) :
    gaussianVec u = volume.withDensity (fun v : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((2 * π * u) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / (2 * u)) * ‖v‖ ^ 2))) := by
  rw [gaussianVec_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_smul_one hu)]
  refine withDensity_congr_ae (.of_forall fun v ↦ ?_)
  rw [TauCeti.Probability.multivariateGaussianPDF_def]
  refine congrArg ENNReal.ofReal ?_
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have : Invertible u := invertibleOfNonzero hu.ne'
  have hinv : (u • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = u⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.inv_smul (1 : Matrix (Fin d) (Fin d) ℝ) u (by simp), inv_one, invOf_eq_inv]
  have hlin : ⟪v - 0, (u • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin (v - 0)⟫ =
      u⁻¹ * ‖v‖ ^ 2 := by
    rw [hinv, sub_zero]
    have hsm : (u⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v = u⁻¹ • v := by
      ext i
      simp [Matrix.toEuclideanLin]
    rw [hsm, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hpow : (2 * π) ^ (-(d : ℝ) / 2) * (u ^ d) ^ (-(1 : ℝ) / 2) =
      (2 * π * u) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_natCast u d, ← Real.rpow_mul hu.le,
      show (d : ℝ) * (-(1 : ℝ) / 2) = -(d : ℝ) / 2 by ring,
      ← Real.mul_rpow (by positivity) hu.le]
  rw [hlin, hpow]
  congr 2
  ring

/-- Each coordinate of `gaussianVec u` (`0 ≤ u`) has centered Gaussian law
`gaussianReal 0 u.toNNReal`. -/
theorem hasLaw_coord_gaussianVec {d : ℕ} {u : ℝ} (hu : 0 ≤ u) (i : Fin d) :
    HasLaw (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (gaussianReal 0 u.toNNReal)
      (gaussianVec u) := by
  have : IsProbabilityMeasure (gaussianVec (d := d) u) := isProbabilityMeasure_gaussianVec u
  have hmeas : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable
  refine ⟨hmeas.aemeasurable, ?_⟩
  have hsqrt : CFC.sqrt (u • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      √u • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine CFC.sqrt_unique (a := u • (1 : Matrix (Fin d) (Fin d) ℝ))
      (b := √u • (1 : Matrix (Fin d) (Fin d) ℝ)) ?_ ?_
    · rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, Real.mul_self_sqrt hu]
    · exact (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg u)).nonneg
  have hlaw_eq : gaussianVec u =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ √u • x) := by
    rw [gaussianVec_def, TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
      hsqrt]
    congr 1
    ext x j
    simp
  rw [hlaw_eq, Measure.map_map hmeas (by fun_prop), ← map_pi_eq_stdGaussian,
    Measure.map_map (hmeas.comp (by fun_prop)) (by fun_prop)]
  have hcomp : ((fun v : EuclideanSpace ℝ (Fin d) ↦ v i) ∘ fun x ↦ √u • x) ∘ WithLp.toLp 2 =
      (fun r : ℝ ↦ √u * r) ∘ fun x : Fin d → ℝ ↦ x i := by
    ext x
    rfl
  have heval : Measure.map (fun x : Fin d → ℝ ↦ x i)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) = gaussianReal 0 1 :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).map_eq
  have hmul : Measurable (fun r : ℝ ↦ √u * r) := by fun_prop
  rw [hcomp, ← Measure.map_map hmul (measurable_pi_apply i), heval, gaussianReal_map_const_mul]
  congr 1
  · ring
  · ext
    simp [Real.sq_sqrt hu, Real.coe_toNNReal u hu]

/-- For `0 ≤ u` and `p ≠ ∞`, `id` belongs to `L^p(gaussianVec u)`. -/
theorem memLp_id_gaussianVec {d : ℕ} {u : ℝ} (hu : 0 ≤ u) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp id p (gaussianVec (d := d) u) := by
  have : IsProbabilityMeasure (gaussianVec (d := d) u) := isProbabilityMeasure_gaussianVec u
  let n : ℕ := max 1 ⌈p.toReal⌉₊
  have hle : p ≤ (n : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hp]
    calc ENNReal.ofReal p.toReal ≤ ENNReal.ofReal (n : ℝ) :=
          ENNReal.ofReal_le_ofReal ((Nat.le_ceil p.toReal).trans
            (by exact_mod_cast le_max_right 1 _))
      _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
  have hlaw : ∀ i : Fin d, HasLaw (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i)
      (gaussianReal 0 ⟨(√u) ^ 2, sq_nonneg _⟩) (gaussianVec u) := fun i ↦ by
    have hs : (⟨(√u) ^ 2, sq_nonneg (√u)⟩ : ℝ≥0) = u.toNNReal := by
      ext
      simp [Real.sq_sqrt hu, Real.coe_toNNReal u hu]
    simpa [hs] using hasLaw_coord_gaussianVec (d := d) hu i
  exact (memLp_of_coord_hasLaw_gaussianReal (measurable_id) hlaw n).mono_exponent hle

/-- Under `(A.1)`, `gibbsMeasure f u` is a probability measure. -/
theorem HasPotentialA1.isProbabilityMeasure_gibbsMeasure {d : ℕ} {m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f) (u : ℝ) :
    IsProbabilityMeasure (gibbsMeasure f u) := by
  have : IsProbabilityMeasure (targetGibbsMeasure f) := ha1.isProbabilityMeasure_targetGibbsMeasure
  have : IsProbabilityMeasure (gaussianVec (d := d) u) := isProbabilityMeasure_gaussianVec u
  rw [gibbsMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (phasePack d).continuous.measurable.aemeasurable).mpr inferInstance

/-- Explicit Lebesgue density representation of `gibbsMeasure f u` under `(A.1)` and `0 < u`. -/
theorem HasPotentialA1.gibbsMeasure_eq_withDensity {d : ℕ} {m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f) {u : ℝ} (hu : 0 < u) :
    gibbsMeasure f u = volume.withDensity (fun z : EuclideanSpace ℝ (Fin (d + d)) ↦
      ENNReal.ofReal ((targetGibbsZ f)⁻¹ * (2 * π * u) ^ (-(d : ℝ) / 2) *
        Real.exp (-gibbsPotential f u (phaseFst d z) (phaseSnd d z)))) := by
  have : IsProbabilityMeasure (gaussianVec (d := d) u) := isProbabilityMeasure_gaussianVec u
  let w₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal ((targetGibbsZ f)⁻¹ * Real.exp (-f x))
  let w₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun v ↦ ENNReal.ofReal ((2 * π * u) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / (2 * u)) * ‖v‖ ^ 2))
  have hw₁ : Measurable w₁ :=
    (measurable_const.mul
      (Real.continuous_exp.comp ha1.differentiable.continuous.neg).measurable).ennreal_ofReal
  have hw₂ : Measurable w₂ :=
    (measurable_const.mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_norm.pow 2))).measurable).ennreal_ofReal
  rw [gibbsMeasure_def, ha1.targetGibbsMeasure_eq_withDensity, gaussianVec_eq_withDensity hu,
    prod_withDensity hw₁ hw₂]
  let e := (phasePack d).toHomeomorph.toMeasurableEquiv
  have he_map : (volume.prod volume).map (e : _ → _) = volume :=
    (measurePreserving_phasePack d).map_eq
  change ((volume.prod volume).withDensity (fun q ↦ w₁ q.1 * w₂ q.2)).map (e : _ → _) = _
  rw [MeasurableEquiv.map_withDensity e (volume.prod volume) (fun q ↦ w₁ q.1 * w₂ q.2), he_map]
  refine withDensity_congr_ae (.of_forall fun z ↦ ?_)
  have hsymm_eq : e.symm z = (phaseFst d z, phaseSnd d z) :=
    e.symm_apply_eq.mpr (phasePack_phaseFst_phaseSnd z).symm
  dsimp only
  rw [hsymm_eq]
  dsimp only [w₁, w₂]
  rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr ha1.targetGibbsZ_pos.le)
    (Real.exp_pos _).le)]
  congr 1
  rw [gibbsPotential_apply, neg_add, Real.exp_add]
  ring

/-- Position marginal `(gibbsMeasure f u).map (phaseFst d) = targetGibbsMeasure f`. -/
theorem map_phaseFst_gibbsMeasure {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ) :
    (gibbsMeasure f u).map (phaseFst d) = targetGibbsMeasure f := by
  have : IsProbabilityMeasure (gaussianVec (d := d) u) := isProbabilityMeasure_gaussianVec u
  rw [gibbsMeasure_def,
    Measure.map_map (phaseFst d).continuous.measurable (phasePack d).continuous.measurable]
  have hcomp : phaseFst d ∘ phasePack d = Prod.fst := funext fun q ↦ phaseFst_phasePack q.1 q.2
  rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul]

/-- Velocity marginal `(gibbsMeasure f u).map (phaseSnd d) = gaussianVec u` under `(A.1)`. -/
theorem HasPotentialA1.map_phaseSnd_gibbsMeasure {d : ℕ} {m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f) (u : ℝ) :
    (gibbsMeasure f u).map (phaseSnd d) = gaussianVec u := by
  have : IsProbabilityMeasure (targetGibbsMeasure f) := ha1.isProbabilityMeasure_targetGibbsMeasure
  have : IsProbabilityMeasure (gaussianVec (d := d) u) := isProbabilityMeasure_gaussianVec u
  rw [gibbsMeasure_def,
    Measure.map_map (phaseSnd d).continuous.measurable (phasePack d).continuous.measurable]
  have hcomp : phaseSnd d ∘ phasePack d = Prod.snd := funext fun q ↦ phaseSnd_phasePack q.1 q.2
  rw [hcomp, Measure.map_snd_prod, measure_univ, one_smul]

/-- Under `(A.1)` and `0 ≤ u`, `id` belongs to `L^p(gibbsMeasure f u)` for every `p ≠ ∞`. -/
theorem HasPotentialA1.memLp_id_gibbsMeasure {d : ℕ} {m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f) {u : ℝ} (hu : 0 ≤ u)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp id p (gibbsMeasure f u) := by
  have hfst : MemLp (phaseFst d) p (gibbsMeasure f u) := by
    have hmem := ha1.memLp_id_targetGibbsMeasure hp
    rw [← map_phaseFst_gibbsMeasure f u, memLp_map_measure_iff
      measurable_id.aestronglyMeasurable (phaseFst d).continuous.measurable.aemeasurable] at hmem
    exact hmem
  have hsnd : MemLp (phaseSnd d) p (gibbsMeasure f u) := by
    have hmem := memLp_id_gaussianVec (d := d) hu hp
    rw [← ha1.map_phaseSnd_gibbsMeasure u, memLp_map_measure_iff
      measurable_id.aestronglyMeasurable (phaseSnd d).continuous.measurable.aemeasurable] at hmem
    exact hmem
  refine (hfst.norm.add hsnd.norm).mono' measurable_id.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  simpa [phasePack_phaseFst_phaseSnd] using norm_phasePack_le (phaseFst d z) (phaseSnd d z)

end MeasureProperties

end Papers.arxiv_2508_16485

end
