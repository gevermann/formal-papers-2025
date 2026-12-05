module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhrom G. Oripov, Andrew Dienstfrey, Adam
   N. McCaughan, Sonia M. Buckley, "Scaling of hardware-compatible perturbative training
   algorithms", arXiv:2501.15403 (v1), https://arxiv.org/abs/2501.15403v1, DOI:
   https://doi.org/10.1063/5.0258271. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15403.OptimizersAndAlgorithm
public import Papers.arxiv_2501_15403.PerturbationMoments
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Norm Bias, Symmetric Bernoulli Perturbations, and Stochastic SGD Updates

This module formalizes the squared-norm bias analysis, symmetric Bernoulli $\pm\varepsilon$
perturbation specialization, expected single-step vanilla SGD update formulas, and canonical
intended-domain probability space witnesses for multiplexed gradient descent (MGD) from Oripov,
Dienstfrey, McCaughan, and Buckley (*Scaling of hardware-compatible perturbative training
algorithms*, `arXiv:2501.15403v1`) under standard Lean axioms.

## Main declarations

- **Norm bias inequalities**: `sq_integral_sq_le_integral_pow_four`,
  `norm_sq_le_integral_norm_sq_mgdEstimator`, `norm_sq_lt_integral_norm_sq_mgdEstimator`.
- **Symmetric Bernoulli $\pm\varepsilon$ perturbation law**: `scaledRademacherMeasure`,
  `scaledRademacherMeasure_def`, `scaledRademacherMeasure_eq`,
  `instIsProbabilityMeasureScaledRademacherMeasure`, `integrable_scaledRademacherMeasure`,
  `integral_scaledRademacherMeasure`, `integral_pow_scaledRademacherMeasure`,
  `aemeasurable_of_map_eq_scaledRademacherMeasure`, `memLp_four_of_map_scaledRademacherMeasure`,
  `covariance_mgdEstimatorComponent_bernoulli`, `integral_norm_sq_mgdEstimator_bernoulli`,
  `integral_norm_sq_mgdEstimator_eq_mgdNormFactor_sq`.
- **Stochastic SGD update expectations**: `integral_vanillaSgdStep_mgdEstimator`,
  `integral_norm_sq_vanillaSgdStep_sub`, `integral_norm_sq_vanillaSgdStep_sub_bernoulli`.
- **Canonical intended-domain witnesses**: `bernoulliPerturbationMeasure`,
  `bernoulliPerturbationMeasure_def`, `bernoulliPerturbationCoord`,
  `bernoulliPerturbationCoord_apply`, `instIsProbabilityMeasureBernoulliPerturbationMeasure`,
  `iIndepFun_bernoulliPerturbationCoord`, `map_bernoulliPerturbationCoord`,
  `isSymmetricMoments_bernoulliPerturbationCoord`, `exists_mgdEstimator_witness`,
  `exists_concrete_mgd_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2501.15403v1`):
- `\label{thm:normG}` and `\label{eqn:Gnorm}`: `sq_integral_sq_le_integral_pow_four`,
  `norm_sq_le_integral_norm_sq_mgdEstimator`, `norm_sq_lt_integral_norm_sq_mgdEstimator`.
- `\label{eqn:GnormBias}` and `\label{symbols}`: `scaledRademacherMeasure`,
  `covariance_mgdEstimatorComponent_bernoulli`, `integral_norm_sq_mgdEstimator_bernoulli`,
  `integral_norm_sq_mgdEstimator_eq_mgdNormFactor_sq`.
- `\label{eq:vanillaupdate}` and `\label{thm:MGD}`: `integral_vanillaSgdStep_mgdEstimator`,
  `integral_norm_sq_vanillaSgdStep_sub`, `integral_norm_sq_vanillaSgdStep_sub_bernoulli`.
- Canonical Bernoulli product space and numerical benchmark: `bernoulliPerturbationMeasure`,
  `bernoulliPerturbationCoord`, `iIndepFun_bernoulliPerturbationCoord`,
  `isSymmetricMoments_bernoulliPerturbationCoord`, `exists_mgdEstimator_witness`,
  `exists_concrete_mgd_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace Papers.arxiv_2501_15403

section PrivateHelpers

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    have h42 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [add_mul, h42, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one,
      ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

end PrivateHelpers

section NormBias

/-- Second-moment-squared bound `(E[X ^ 2]) ^ 2 ≤ E[X ^ 4]` for any `L^4` random variable `X` on a
probability space. -/
theorem sq_integral_sq_le_integral_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ) :
    (∫ ω, X ω ^ 2 ∂μ) ^ 2 ≤ ∫ ω, X ω ^ 4 ∂μ := by
  have htriple := holderTriple_four_four_two
  have hmul2 : MemLp (fun ω ↦ X ω * X ω) 2 μ := hX.fun_mul hX
  have hsq_eq : (fun ω ↦ X ω ^ 2) = fun ω ↦ X ω * X ω := by
    ext ω
    ring
  have hX2 : MemLp (fun ω ↦ X ω ^ 2) 2 μ := hsq_eq ▸ hmul2
  have hint2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX2.integrable one_le_two
  have hpow4_eq : (fun ω ↦ X ω ^ 4) = fun ω ↦ X ω ^ 2 * X ω ^ 2 := by
    ext ω
    ring
  have hint4 : Integrable (fun ω ↦ X ω ^ 4) μ := hpow4_eq ▸ hX2.integrable_mul hX2
  set m : ℝ := ∫ ω, X ω ^ 2 ∂μ
  have hnonneg : 0 ≤ ∫ ω, (X ω ^ 2 - m) ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ sq_nonneg (X ω ^ 2 - m)
  have hexpand : (fun ω ↦ (X ω ^ 2 - m) ^ 2) =
      fun ω ↦ X ω ^ 4 + (-(2 * m) * X ω ^ 2 + m ^ 2) := by
    ext ω
    ring
  have hint_mid : Integrable (fun ω ↦ -(2 * m) * X ω ^ 2) μ := hint2.const_mul (-(2 * m))
  have hint_const : Integrable (fun _ : Ω ↦ m ^ 2) μ := integrable_const (m ^ 2)
  rw [hexpand,
    integral_add (f := fun ω ↦ X ω ^ 4) (g := fun ω ↦ -(2 * m) * X ω ^ 2 + m ^ 2)
      hint4 (hint_mid.add hint_const),
    integral_add (f := fun ω ↦ -(2 * m) * X ω ^ 2) (g := fun _ : Ω ↦ m ^ 2)
      hint_mid hint_const,
    integral_const_mul, integral_const] at hnonneg
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hnonneg
  change 0 ≤ (∫ ω, X ω ^ 4 ∂μ) + (-(2 * m) * m + m ^ 2) at hnonneg
  linarith

private lemma mgd_bias_term_nonneg {Ω : Type*} [MeasurableSpace Ω] {K τ : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (g σ α : Fin K → ℝ)
    {θ : Fin K → Fin τ → Ω → ℝ} (hτ : τ ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (hfourth : ∀ i t, ∫ ω, (θ i t ω) ^ 4 ∂μ = (α i) ^ 4) (m : Fin K) :
    0 ≤ (g m) ^ 2 * ((α m) ^ 4 / (σ m) ^ 4 - 1) +
      ∑ ν ∈ Finset.univ.erase m, (g ν) ^ 2 * ((σ ν) ^ 2 / (σ m) ^ 2) := by
  let t₀ : Fin τ := ⟨0, Nat.pos_of_ne_zero hτ⟩
  have hcs := sq_integral_sq_le_integral_pow_four (hmem m t₀)
  rw [hvar m t₀, hfourth m t₀] at hcs
  have hσ4_pos : 0 < (σ m) ^ 4 := Even.pow_pos (by decide) (hσ m)
  have hratio_ge : 1 ≤ (α m) ^ 4 / (σ m) ^ 4 := by
    rw [le_div_iff₀ hσ4_pos, one_mul]
    calc
      (σ m) ^ 4 = ((σ m) ^ 2) ^ 2 := by ring
      _ ≤ (α m) ^ 4 := hcs
  have hfirst : 0 ≤ (g m) ^ 2 * ((α m) ^ 4 / (σ m) ^ 4 - 1) :=
    mul_nonneg (sq_nonneg (g m)) (sub_nonneg.mpr hratio_ge)
  have hsecond : 0 ≤ ∑ ν ∈ Finset.univ.erase m, (g ν) ^ 2 * ((σ ν) ^ 2 / (σ m) ^ 2) :=
    Finset.sum_nonneg fun ν _ ↦
      mul_nonneg (sq_nonneg (g ν)) (div_nonneg (sq_nonneg (σ ν)) (sq_nonneg (σ m)))
  exact add_nonneg hfirst hsecond

/-- Nonnegativity of the MGD norm bias: `‖g‖ ^ 2 ≤ E[‖G‖ ^ 2]`. -/
theorem norm_sq_le_integral_norm_sq_mgdEstimator {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] (g σ α : Fin K → ℝ)
    {θ : Fin K → Fin τ → Ω → ℝ} (hτ : τ ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (hfourth : ∀ i t, ∫ ω, (θ i t ω) ^ 4 ∂μ = (α i) ^ 4) :
    ‖WithLp.toLp 2 g‖ ^ 2 ≤ ∫ ω, ‖mgdEstimator g σ θ ω‖ ^ 2 ∂μ := by
  rw [integral_norm_sq_mgdEstimator g σ α hτ hσ hindep hmem hmean hvar hfourth]
  have hsum_nonneg : 0 ≤ ∑ m : Fin K, ((g m) ^ 2 * ((α m) ^ 4 / (σ m) ^ 4 - 1) +
      ∑ ν ∈ Finset.univ.erase m, (g ν) ^ 2 * ((σ ν) ^ 2 / (σ m) ^ 2)) :=
    Finset.sum_nonneg fun m _ ↦
      mgd_bias_term_nonneg g σ α hτ hσ hmem hvar hfourth m
  exact le_add_of_nonneg_right (div_nonneg hsum_nonneg (Nat.cast_nonneg τ))

/-- Strict positivity of the MGD norm bias: `‖g‖ ^ 2 < E[‖G‖ ^ 2]` whenever `2 ≤ K` and at
least one gradient component `g μ₀` is nonzero. -/
theorem norm_sq_lt_integral_norm_sq_mgdEstimator {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] (g σ α : Fin K → ℝ)
    {θ : Fin K → Fin τ → Ω → ℝ} (hτ : τ ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (hfourth : ∀ i t, ∫ ω, (θ i t ω) ^ 4 ∂μ = (α i) ^ 4)
    (hK : 2 ≤ K) (hg : ∃ μ₀, g μ₀ ≠ 0) :
    ‖WithLp.toLp 2 g‖ ^ 2 < ∫ ω, ‖mgdEstimator g σ θ ω‖ ^ 2 ∂μ := by
  rw [integral_norm_sq_mgdEstimator g σ α hτ hσ hindep hmem hmean hvar hfourth]
  obtain ⟨μ₀, hμ₀⟩ := hg
  have hm₀_ex : ∃ m₀ : Fin K, m₀ ≠ μ₀ := by
    by_cases hzero : μ₀.val = 0
    · refine ⟨⟨1, by omega⟩, fun heq ↦ ?_⟩
      have hval : (1 : ℕ) = 0 := by simpa [hzero] using congrArg Fin.val heq
      omega
    · refine ⟨⟨0, by omega⟩, fun heq ↦ ?_⟩
      exact hzero (congrArg Fin.val heq).symm
  obtain ⟨m₀, hm₀⟩ := hm₀_ex
  have hmem_erase : μ₀ ∈ Finset.univ.erase m₀ :=
    Finset.mem_erase.mpr ⟨Ne.symm hm₀, Finset.mem_univ μ₀⟩
  have hterm_pos : 0 < (g μ₀) ^ 2 * ((σ μ₀) ^ 2 / (σ m₀) ^ 2) :=
    mul_pos (sq_pos_iff.mpr hμ₀)
      (div_pos (sq_pos_iff.mpr (hσ μ₀)) (sq_pos_iff.mpr (hσ m₀)))
  have hinner_pos : 0 < ∑ ν ∈ Finset.univ.erase m₀, (g ν) ^ 2 * ((σ ν) ^ 2 / (σ m₀) ^ 2) :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun ν _ ↦
        mul_nonneg (sq_nonneg (g ν)) (div_nonneg (sq_nonneg (σ ν)) (sq_nonneg (σ m₀))))
        hmem_erase)
  let t₀ : Fin τ := ⟨0, Nat.pos_of_ne_zero hτ⟩
  have hcs := sq_integral_sq_le_integral_pow_four (hmem m₀ t₀)
  rw [hvar m₀ t₀, hfourth m₀ t₀] at hcs
  have hσ4_pos : 0 < (σ m₀) ^ 4 := Even.pow_pos (by decide) (hσ m₀)
  have hratio_ge : 1 ≤ (α m₀) ^ 4 / (σ m₀) ^ 4 := by
    rw [le_div_iff₀ hσ4_pos, one_mul]
    calc
      (σ m₀) ^ 4 = ((σ m₀) ^ 2) ^ 2 := by ring
      _ ≤ (α m₀) ^ 4 := hcs
  have hfirst_nonneg : 0 ≤ (g m₀) ^ 2 * ((α m₀) ^ 4 / (σ m₀) ^ 4 - 1) :=
    mul_nonneg (sq_nonneg (g m₀)) (sub_nonneg.mpr hratio_ge)
  have hm₀_pos : 0 < (g m₀) ^ 2 * ((α m₀) ^ 4 / (σ m₀) ^ 4 - 1) +
      ∑ ν ∈ Finset.univ.erase m₀, (g ν) ^ 2 * ((σ ν) ^ 2 / (σ m₀) ^ 2) :=
    add_pos_of_nonneg_of_pos hfirst_nonneg hinner_pos
  have hsum_pos : 0 < ∑ m : Fin K, ((g m) ^ 2 * ((α m) ^ 4 / (σ m) ^ 4 - 1) +
      ∑ ν ∈ Finset.univ.erase m, (g ν) ^ 2 * ((σ ν) ^ 2 / (σ m) ^ 2)) :=
    lt_of_lt_of_le hm₀_pos
      (Finset.single_le_sum
        (fun m _ ↦ mgd_bias_term_nonneg g σ α hτ hσ hmem hvar hfourth m)
        (Finset.mem_univ m₀))
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hτ)
  exact lt_add_of_pos_right _ (div_pos hsum_pos hτ_pos)

end NormBias

section BernoulliPerturbations

/-- The symmetric Bernoulli `±ε` distribution on `ℝ`, defined as the pushforward of
`TauCeti.Probability.rademacherMeasure` under scaling by `ε`. -/
def scaledRademacherMeasure (ε : ℝ) : Measure ℝ :=
  TauCeti.Probability.rademacherMeasure.map (fun x ↦ ε * x)

/-- Definitional unfolding of `scaledRademacherMeasure`. -/
theorem scaledRademacherMeasure_def (ε : ℝ) :
    scaledRademacherMeasure ε =
      TauCeti.Probability.rademacherMeasure.map (fun x ↦ ε * x) :=
  rfl

/-- Explicit atomic decomposition of `scaledRademacherMeasure ε` into equal Dirac masses at `-ε`
and `ε`. -/
theorem scaledRademacherMeasure_eq (ε : ℝ) :
    scaledRademacherMeasure ε =
      (1 / 2 : ℝ≥0) • Measure.dirac (-ε) + (1 / 2 : ℝ≥0) • Measure.dirac ε := by
  rw [scaledRademacherMeasure_def, TauCeti.Probability.rademacherMeasure_eq,
    Measure.map_add _ _ (measurable_const_mul ε),
    Measure.map_smul _ (measurable_const_mul ε).aemeasurable,
    Measure.map_smul _ (measurable_const_mul ε).aemeasurable,
    Measure.map_dirac' (measurable_const_mul ε) (-1),
    Measure.map_dirac' (measurable_const_mul ε) 1,
    mul_neg_one, mul_one]

/-- The scaled Rademacher distribution is a probability measure for every `ε : ℝ`. -/
instance instIsProbabilityMeasureScaledRademacherMeasure (ε : ℝ) :
    IsProbabilityMeasure (scaledRademacherMeasure ε) := by
  rw [scaledRademacherMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_const_mul ε).aemeasurable).mpr inferInstance

@[simp]
theorem integrable_scaledRademacherMeasure {E : Type*} [NormedAddCommGroup E] (ε : ℝ)
    (f : ℝ → E) :
    Integrable f (scaledRademacherMeasure ε) := by
  rw [scaledRademacherMeasure_eq]
  refine Integrable.add_measure ?_ ?_ <;>
    exact (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top

/-- Integration against `scaledRademacherMeasure ε` averages evaluation at `-ε` and `ε`. -/
theorem integral_scaledRademacherMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ε : ℝ) (f : ℝ → E) :
    ∫ x, f x ∂(scaledRademacherMeasure ε) = (1 / 2 : ℝ) • f (-ε) + (1 / 2 : ℝ) • f ε := by
  rw [scaledRademacherMeasure_eq]
  change ∫ x, f x ∂(((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (-ε) +
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac ε) = _
  rw [integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

@[simp]
theorem integral_pow_scaledRademacherMeasure (ε : ℝ) (n : ℕ) :
    ∫ x : ℝ, x ^ n ∂(scaledRademacherMeasure ε) = if Even n then ε ^ n else 0 := by
  rw [integral_scaledRademacherMeasure]
  simp only [smul_eq_mul, one_div]
  split_ifs with hn
  · rw [hn.neg_pow]
    ring
  · rw [(Nat.not_even_iff_odd.mp hn).neg_pow]
    ring

/-- A real random variable whose pushforward law equals `scaledRademacherMeasure ε` with `ε ≠ 0`
is almost everywhere measurable. -/
theorem aemeasurable_of_map_eq_scaledRademacherMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : ℝ} (hε : ε ≠ 0) {X : Ω → ℝ}
    (h : μ.map X = scaledRademacherMeasure ε) : AEMeasurable X μ := by
  by_contra hnot
  have hpos : ∀ x : ℝ, x = -ε ∨ x = ε → scaledRademacherMeasure ε {x} ≠ 0 := by
    intro x hx hzero
    rw [scaledRademacherMeasure_eq] at hzero
    simp only [_root_.add_apply, _root_.smul_apply, MeasurableSet.singleton,
      Measure.dirac_apply', add_eq_zero] at hzero
    rcases hx with rfl | rfl
    · have h1 := hzero.1
      norm_num at h1
    · have h2 := hzero.2
      norm_num at h2
  by_cases hμ : μ = 0
  · rw [hμ, Measure.map_zero] at h
    exact hpos ε (Or.inr rfl) (by simp [← h])
  · rw [Measure.map_of_not_aemeasurable_of_ne_zero hnot hμ] at h
    obtain ⟨a, ha, hax⟩ : ∃ a : ℝ, (a = -ε ∨ a = ε) ∧ a ≠ Classical.ofNonempty := by
      by_cases hx : Classical.ofNonempty = ε
      · exact ⟨-ε, Or.inl rfl, by rw [hx]; intro heq; apply hε; linarith⟩
      · exact ⟨ε, Or.inr rfl, Ne.symm hx⟩
    refine hpos a ha ?_
    rw [← h, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [hax.symm]

/-- Any real random variable distributed according to `scaledRademacherMeasure ε` with `ε ≠ 0`
belongs to `L^4(μ)`. -/
theorem memLp_four_of_map_scaledRademacherMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : ℝ} (hε : ε ≠ 0) {X : Ω → ℝ}
    (h : μ.map X = scaledRademacherMeasure ε) : MemLp X 4 μ := by
  have hX : AEMeasurable X μ := aemeasurable_of_map_eq_scaledRademacherMeasure hε h
  have hae : ∀ᵐ x ∂(scaledRademacherMeasure ε), ‖(id x : ℝ)‖ ≤ |ε| := by
    rw [ae_iff, scaledRademacherMeasure_eq]
    simp
  have hid : MemLp (id : ℝ → ℝ) 4 (scaledRademacherMeasure ε) :=
    MemLp.of_bound aestronglyMeasurable_id |ε| hae
  rw [← h] at hid
  exact (memLp_map_measure_iff aestronglyMeasurable_id hX).1 hid

private lemma moment_hypotheses_of_map_scaledRademacherMeasure {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} {ε : ℝ} (hε : ε ≠ 0) {θ : Fin K → Fin τ → Ω → ℝ}
    (hmap : ∀ m t, μ.map (θ m t) = scaledRademacherMeasure ε) :
    (∀ m t, MemLp (θ m t) 4 μ) ∧
      (∀ m t, ∫ ω, θ m t ω ∂μ = 0) ∧
      (∀ m t, ∫ ω, (θ m t ω) ^ 2 ∂μ = ε ^ 2) ∧
      (∀ m t, ∫ ω, (θ m t ω) ^ 4 ∂μ = ε ^ 4) := by
  have hmeas : ∀ m t, AEMeasurable (θ m t) μ :=
    fun m t ↦ aemeasurable_of_map_eq_scaledRademacherMeasure hε (hmap m t)
  refine ⟨fun m t ↦ memLp_four_of_map_scaledRademacherMeasure hε (hmap m t),
    fun m t ↦ ?_, fun m t ↦ ?_, fun m t ↦ ?_⟩
  · have hint : ∫ ω, θ m t ω ∂μ = ∫ x : ℝ, x ∂(μ.map (θ m t)) :=
      (integral_map (hmeas m t) aestronglyMeasurable_id).symm
    rw [hint, hmap m t]
    simpa using integral_pow_scaledRademacherMeasure ε 1
  · have hint : ∫ ω, (θ m t ω) ^ 2 ∂μ = ∫ x : ℝ, x ^ 2 ∂(μ.map (θ m t)) :=
      (integral_map (hmeas m t) (continuous_pow 2).aestronglyMeasurable).symm
    rw [hint, hmap m t, integral_pow_scaledRademacherMeasure]
    simp [show Even 2 by decide]
  · have hint : ∫ ω, (θ m t ω) ^ 4 ∂μ = ∫ x : ℝ, x ^ 4 ∂(μ.map (θ m t)) :=
      (integral_map (hmeas m t) (continuous_pow 4).aestronglyMeasurable).symm
    rw [hint, hmap m t, integral_pow_scaledRademacherMeasure]
    simp [show Even 4 by decide]

/-- Entrywise covariance of the MGD estimator under independent symmetric Bernoulli `±ε`
perturbations:
`cov[G_m, G_n; μ] = if m = n then (‖g‖ ^ 2 - g_m ^ 2) / τ else (g_m * g_n) / τ`. -/
theorem covariance_mgdEstimatorComponent_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] (g : Fin K → ℝ) (ε : ℝ)
    (hε : ε ≠ 0) {θ : Fin K → Fin τ → Ω → ℝ} (hτ : τ ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmap : ∀ m t, μ.map (θ m t) = scaledRademacherMeasure ε) (m n : Fin K) :
    cov[mgdEstimatorComponent g (fun _ ↦ ε) θ m,
        mgdEstimatorComponent g (fun _ ↦ ε) θ n; μ] =
      if m = n then (‖WithLp.toLp 2 g‖ ^ 2 - (g m) ^ 2) / (τ : ℝ)
      else (g m * g n) / (τ : ℝ) := by
  obtain ⟨hmem, hmean, hvar, hfourth⟩ :=
    moment_hypotheses_of_map_scaledRademacherMeasure hε hmap
  rw [covariance_mgdEstimatorComponent g (fun _ ↦ ε) (fun _ ↦ ε) hτ (fun _ ↦ hε)
    hindep hmem hmean hvar hfourth m n]
  rcases eq_or_ne m n with rfl | hmn
  · rw [mgdCovMatrixFormula_self]
    simp only [↓reduceIte]
    have h4 : ε ^ 4 / ε ^ 4 = 1 := div_self (pow_ne_zero 4 hε)
    have h2 : ε ^ 2 / ε ^ 2 = 1 := div_self (pow_ne_zero 2 hε)
    have hnorm_g : ‖WithLp.toLp 2 g‖ ^ 2 = ∑ ν : Fin K, (g ν) ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    have herase : ∑ ν ∈ Finset.univ.erase m, (g ν) ^ 2 =
        ‖WithLp.toLp 2 g‖ ^ 2 - (g m) ^ 2 := by
      rw [hnorm_g, ← Finset.add_sum_erase Finset.univ (fun ν ↦ (g ν) ^ 2) (Finset.mem_univ m)]
      ring
    simp only [h4, sub_self, mul_zero, zero_add, h2, mul_one, herase]
  · rw [mgdCovMatrixFormula_of_ne τ g (fun _ ↦ ε) (fun _ ↦ ε) hmn]
    simp [hmn]

/-- Expected squared Euclidean norm of the MGD estimator under independent symmetric Bernoulli
`±ε` perturbations:
`E[‖G‖ ^ 2] = (1 + (K - 1) / τ) * ‖g‖ ^ 2`. -/
theorem integral_norm_sq_mgdEstimator_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} (g : Fin K → ℝ) (ε : ℝ) (hε : ε ≠ 0)
    {θ : Fin K → Fin τ → Ω → ℝ} (hτ : τ ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmap : ∀ m t, μ.map (θ m t) = scaledRademacherMeasure ε) :
    ∫ ω, ‖mgdEstimator g (fun _ ↦ ε) θ ω‖ ^ 2 ∂μ =
      (1 + ((K : ℝ) - 1) / (τ : ℝ)) * ‖WithLp.toLp 2 g‖ ^ 2 := by
  obtain ⟨hmem, hmean, hvar, hfourth⟩ :=
    moment_hypotheses_of_map_scaledRademacherMeasure hε hmap
  exact integral_norm_sq_mgdEstimator_equal_scale g ε hε hτ hindep hmem hmean hvar hfourth

/-- Bridge between the expected squared norm of the Bernoulli MGD estimator and the MGD
normalization factor `Γ = mgdNormFactor ε K τ`: when `‖g‖ ^ 2 = K`,
`E[‖G‖ ^ 2] = (mgdNormFactor ε K τ / ε ^ 2) ^ 2`. -/
theorem integral_norm_sq_mgdEstimator_eq_mgdNormFactor_sq {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} (g : Fin K → ℝ) (ε : ℝ) (hε : ε ≠ 0)
    {θ : Fin K → Fin τ → Ω → ℝ} (hτ : τ ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmap : ∀ m t, μ.map (θ m t) = scaledRademacherMeasure ε)
    (hg : ‖WithLp.toLp 2 g‖ ^ 2 = K) :
    ∫ ω, ‖mgdEstimator g (fun _ ↦ ε) θ ω‖ ^ 2 ∂μ =
      (mgdNormFactor ε K τ / ε ^ 2) ^ 2 := by
  rw [integral_norm_sq_mgdEstimator_bernoulli g ε hε hτ hindep hmap, hg, div_pow,
    mgdNormFactor_sq]
  have hε4 : ε ^ 4 ≠ 0 := pow_ne_zero 4 hε
  have hsq : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
  rw [hsq, mul_assoc, mul_comm (ε ^ 4), mul_div_cancel_right₀ _ hε4, mul_comm]

end BernoulliPerturbations

section StochasticSGDExpectation

/-- Expectation of a single vanilla SGD update driven by the MGD gradient estimator:
`E[W - η • G] = W - η • g`. -/
theorem integral_vanillaSgdStep_mgdEstimator {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] (η : ℝ)
    (W : EuclideanSpace ℝ (Fin K)) (g σ : Fin K → ℝ)
    {θ : Fin K → Fin τ → Ω → ℝ} (hτ : τ ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2) :
    ∫ ω, vanillaSgdStep η W (mgdEstimator g σ θ ω) ∂μ = W - η • WithLp.toLp 2 g := by
  simp_rw [vanillaSgdStep_def]
  have hint_G : Integrable (mgdEstimator g σ θ) μ := integrable_mgdEstimator g σ hmem
  rw [integral_sub (f := fun _ : Ω ↦ W) (g := fun ω ↦ η • mgdEstimator g σ θ ω)
      (integrable_const W) (hint_G.smul η),
    integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [integral_smul, integral_mgdEstimator g σ hτ hσ hindep hmem hmean hvar]

/-- Expected squared error relative to a reference vector `W_star` after one vanilla SGD step
driven by the MGD gradient estimator. -/
theorem integral_norm_sq_vanillaSgdStep_sub {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] (η : ℝ)
    (W W_star : EuclideanSpace ℝ (Fin K)) (g σ α : Fin K → ℝ)
    {θ : Fin K → Fin τ → Ω → ℝ} (hτ : τ ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (hfourth : ∀ i t, ∫ ω, (θ i t ω) ^ 4 ∂μ = (α i) ^ 4) :
    ∫ ω, ‖vanillaSgdStep η W (mgdEstimator g σ θ ω) - W_star‖ ^ 2 ∂μ =
      ‖W - W_star‖ ^ 2 - 2 * η * inner ℝ (W - W_star) (WithLp.toLp 2 g) +
        η ^ 2 * (‖WithLp.toLp 2 g‖ ^ 2 +
          (∑ m : Fin K, ((g m) ^ 2 * ((α m) ^ 4 / (σ m) ^ 4 - 1) +
            ∑ ν ∈ Finset.univ.erase m,
              (g ν) ^ 2 * ((σ ν) ^ 2 / (σ m) ^ 2))) / (τ : ℝ)) := by
  simp_rw [norm_sq_vanillaSgdStep_sub]
  have hint_G : Integrable (mgdEstimator g σ θ) μ := integrable_mgdEstimator g σ hmem
  have hint_inner : Integrable (fun ω ↦ inner ℝ (W - W_star) (mgdEstimator g σ θ ω)) μ :=
    (innerSL ℝ (W - W_star)).integrable_comp hint_G
  have hint_lin : Integrable (fun ω ↦ 2 * η * inner ℝ (W - W_star) (mgdEstimator g σ θ ω)) μ :=
    hint_inner.const_mul (2 * η)
  have hsq_coord : ∀ m : Fin K, Integrable (fun ω ↦ (mgdEstimatorComponent g σ θ m ω) ^ 2) μ :=
    fun m ↦ by
      have hm2 := memLp_two_mgdEstimatorComponent g σ hmem m
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable).1 hm2
  have hnorm_eq : (fun ω ↦ ‖mgdEstimator g σ θ ω‖ ^ 2) =
      fun ω ↦ ∑ m : Fin K, (mgdEstimatorComponent g σ θ m ω) ^ 2 := by
    ext ω
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, mgdEstimator_apply]
  have hint_norm : Integrable (fun ω ↦ ‖mgdEstimator g σ θ ω‖ ^ 2) μ := by
    rw [hnorm_eq]
    exact integrable_finsetSum Finset.univ fun m _ ↦ hsq_coord m
  have hint_quad : Integrable (fun ω ↦ η ^ 2 * ‖mgdEstimator g σ θ ω‖ ^ 2) μ :=
    hint_norm.const_mul (η ^ 2)
  rw [integral_add
      (f := fun ω ↦ ‖W - W_star‖ ^ 2 - 2 * η * inner ℝ (W - W_star) (mgdEstimator g σ θ ω))
      (g := fun ω ↦ η ^ 2 * ‖mgdEstimator g σ θ ω‖ ^ 2)
      ((integrable_const _).sub hint_lin) hint_quad,
    integral_sub
      (f := fun _ : Ω ↦ ‖W - W_star‖ ^ 2)
      (g := fun ω ↦ 2 * η * inner ℝ (W - W_star) (mgdEstimator g σ θ ω))
      (integrable_const _) hint_lin,
    integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  rw [integral_const_mul, integral_const_mul]
  have hcomm : ∫ ω, inner ℝ (W - W_star) (mgdEstimator g σ θ ω) ∂μ =
      inner ℝ (W - W_star) (WithLp.toLp 2 g) := by
    have hclm := (innerSL ℝ (W - W_star)).integral_comp_comm hint_G
    rw [integral_mgdEstimator g σ hτ hσ hindep hmem hmean hvar] at hclm
    exact hclm
  rw [hcomm, integral_norm_sq_mgdEstimator g σ α hτ hσ hindep hmem hmean hvar hfourth]

/-- Expected squared error relative to `W_star` after one vanilla SGD step driven by the
symmetric Bernoulli `±ε` MGD estimator. -/
theorem integral_norm_sq_vanillaSgdStep_sub_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] (η : ℝ)
    (W W_star : EuclideanSpace ℝ (Fin K)) (g : Fin K → ℝ) (ε : ℝ) (hε : ε ≠ 0)
    {θ : Fin K → Fin τ → Ω → ℝ} (hτ : τ ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmap : ∀ m t, μ.map (θ m t) = scaledRademacherMeasure ε) :
    ∫ ω, ‖vanillaSgdStep η W (mgdEstimator g (fun _ ↦ ε) θ ω) - W_star‖ ^ 2 ∂μ =
      ‖W - W_star‖ ^ 2 - 2 * η * inner ℝ (W - W_star) (WithLp.toLp 2 g) +
        η ^ 2 * ((1 + ((K : ℝ) - 1) / (τ : ℝ)) * ‖WithLp.toLp 2 g‖ ^ 2) := by
  obtain ⟨hmem, hmean, hvar, hfourth⟩ :=
    moment_hypotheses_of_map_scaledRademacherMeasure hε hmap
  rw [integral_norm_sq_vanillaSgdStep_sub η W W_star g (fun _ ↦ ε) (fun _ ↦ ε) hτ
    (fun _ ↦ hε) hindep hmem hmean hvar hfourth]
  congr 1
  congr 1
  have hnorm_g : ‖WithLp.toLp 2 g‖ ^ 2 = ∑ m : Fin K, (g m) ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hterm : ∀ m : Fin K,
      (g m) ^ 2 * (ε ^ 4 / ε ^ 4 - 1) +
        ∑ ν ∈ Finset.univ.erase m, (g ν) ^ 2 * (ε ^ 2 / ε ^ 2) =
        ‖WithLp.toLp 2 g‖ ^ 2 - (g m) ^ 2 := by
    intro m
    have h4 : ε ^ 4 / ε ^ 4 = 1 := div_self (pow_ne_zero 4 hε)
    have h2 : ε ^ 2 / ε ^ 2 = 1 := div_self (pow_ne_zero 2 hε)
    simp only [h4, sub_self, mul_zero, zero_add, h2, mul_one]
    rw [hnorm_g, ← Finset.add_sum_erase Finset.univ (fun ν ↦ (g ν) ^ 2) (Finset.mem_univ m)]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← hnorm_g, div_eq_mul_inv]
  ring

end StochasticSGDExpectation

section CanonicalWitnesses

/-- Canonical product probability measure on `(Fin K × Fin τ) → ℝ` with independent symmetric
Bernoulli `±ε` coordinates. -/
def bernoulliPerturbationMeasure (K τ : ℕ) (ε : ℝ) : Measure ((Fin K × Fin τ) → ℝ) :=
  Measure.pi (fun _ ↦ scaledRademacherMeasure ε)

/-- Definitional unfolding of `bernoulliPerturbationMeasure`. -/
theorem bernoulliPerturbationMeasure_def (K τ : ℕ) (ε : ℝ) :
    bernoulliPerturbationMeasure K τ ε =
      Measure.pi (fun _ : Fin K × Fin τ ↦ scaledRademacherMeasure ε) :=
  rfl

/-- Coordinate projection `(m, t)` on the canonical perturbation sample space
`(Fin K × Fin τ) → ℝ`. -/
def bernoulliPerturbationCoord {K τ : ℕ} (m : Fin K) (t : Fin τ)
    (ω : (Fin K × Fin τ) → ℝ) : ℝ :=
  ω (m, t)

@[simp, grind =]
theorem bernoulliPerturbationCoord_apply {K τ : ℕ} (m : Fin K) (t : Fin τ)
    (ω : (Fin K × Fin τ) → ℝ) :
    bernoulliPerturbationCoord m t ω = ω (m, t) :=
  rfl

/-- The canonical Bernoulli perturbation measure is a probability measure. -/
instance instIsProbabilityMeasureBernoulliPerturbationMeasure (K τ : ℕ) (ε : ℝ) :
    IsProbabilityMeasure (bernoulliPerturbationMeasure K τ ε) := by
  rw [bernoulliPerturbationMeasure_def]
  infer_instance

/-- The coordinate projections `bernoulliPerturbationCoord` are mutually independent under
`bernoulliPerturbationMeasure K τ ε`. -/
theorem iIndepFun_bernoulliPerturbationCoord (K τ : ℕ) (ε : ℝ) :
    iIndepFun (fun p : Fin K × Fin τ ↦ bernoulliPerturbationCoord p.1 p.2)
      (bernoulliPerturbationMeasure K τ ε) := by
  rw [bernoulliPerturbationMeasure_def]
  exact iIndepFun_pi (X := fun _ : Fin K × Fin τ ↦ id) (fun _ ↦ aemeasurable_id)

/-- Each coordinate projection under `bernoulliPerturbationMeasure K τ ε` has law
`scaledRademacherMeasure ε`. -/
theorem map_bernoulliPerturbationCoord (K τ : ℕ) (ε : ℝ) (m : Fin K) (t : Fin τ) :
    (bernoulliPerturbationMeasure K τ ε).map (bernoulliPerturbationCoord m t) =
      scaledRademacherMeasure ε := by
  rw [bernoulliPerturbationMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin K × Fin τ ↦ scaledRademacherMeasure ε)
    (m, t)).map_eq

/-- The canonical Bernoulli perturbation coordinates have vanishing odd moments of all orders. -/
theorem isSymmetricMoments_bernoulliPerturbationCoord (K τ : ℕ) (ε : ℝ) :
    IsSymmetricMoments (bernoulliPerturbationMeasure K τ ε)
      (@bernoulliPerturbationCoord K τ) := by
  intro k i t
  have hmeas : AEMeasurable (bernoulliPerturbationCoord i t)
      (bernoulliPerturbationMeasure K τ ε) :=
    (measurable_pi_apply (i, t)).aemeasurable
  have hint :
      ∫ ω, (bernoulliPerturbationCoord i t ω) ^ (2 * k + 1) ∂
        (bernoulliPerturbationMeasure K τ ε) =
      ∫ x : ℝ, x ^ (2 * k + 1) ∂
        ((bernoulliPerturbationMeasure K τ ε).map (bernoulliPerturbationCoord i t)) :=
    (integral_map hmeas (continuous_pow (2 * k + 1)).aestronglyMeasurable).symm
  rw [hint, map_bernoulliPerturbationCoord, integral_pow_scaledRademacherMeasure]
  simp [Nat.not_even_two_mul_add_one k]

/-- Canonical intended-domain witness establishing joint consistency and non-vacuity of the
stochastic MGD perturbation hypotheses for any `K : ℕ`, `τ ≥ 1`, perturbation amplitude `ε ≠ 0`,
and gradient vector `g : Fin K → ℝ`. -/
theorem exists_mgdEstimator_witness (K τ : ℕ) [NeZero τ] (ε : ℝ) (hε : ε ≠ 0)
    (g : Fin K → ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (θ : Fin K → Fin τ → Ω → ℝ),
      iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ ∧
      IsSymmetricMoments μ θ ∧
      (∀ m t, MemLp (θ m t) 4 μ) ∧
      (∀ m t, ∫ ω, θ m t ω ∂μ = 0) ∧
      (∀ m t, ∫ ω, (θ m t ω) ^ 2 ∂μ = ε ^ 2) ∧
      (∀ m t, ∫ ω, (θ m t ω) ^ 4 ∂μ = ε ^ 4) ∧
      ∫ ω, mgdEstimator g (fun _ ↦ ε) θ ω ∂μ = WithLp.toLp 2 g ∧
      (∀ m n,
        cov[mgdEstimatorComponent g (fun _ ↦ ε) θ m,
            mgdEstimatorComponent g (fun _ ↦ ε) θ n; μ] =
          if m = n then (‖WithLp.toLp 2 g‖ ^ 2 - (g m) ^ 2) / (τ : ℝ)
          else (g m * g n) / (τ : ℝ)) ∧
      ∫ ω, ‖mgdEstimator g (fun _ ↦ ε) θ ω‖ ^ 2 ∂μ =
        (1 + ((K : ℝ) - 1) / (τ : ℝ)) * ‖WithLp.toLp 2 g‖ ^ 2 ∧
      ‖WithLp.toLp 2 g‖ ^ 2 ≤ ∫ ω, ‖mgdEstimator g (fun _ ↦ ε) θ ω‖ ^ 2 ∂μ := by
  let Ω : Type := (Fin K × Fin τ) → ℝ
  let μ : Measure Ω := bernoulliPerturbationMeasure K τ ε
  let θ : Fin K → Fin τ → Ω → ℝ := bernoulliPerturbationCoord
  have hτ : τ ≠ 0 := NeZero.ne τ
  have hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ :=
    iIndepFun_bernoulliPerturbationCoord K τ ε
  have hsym : IsSymmetricMoments μ θ :=
    isSymmetricMoments_bernoulliPerturbationCoord K τ ε
  have hmap : ∀ m t, μ.map (θ m t) = scaledRademacherMeasure ε :=
    map_bernoulliPerturbationCoord K τ ε
  obtain ⟨hmem, hmean, hvar, hfourth⟩ :=
    moment_hypotheses_of_map_scaledRademacherMeasure hε hmap
  refine ⟨Ω, inferInstance, μ, inferInstance, θ, hindep, hsym, hmem, hmean, hvar, hfourth,
    integral_mgdEstimator g (fun _ ↦ ε) hτ (fun _ ↦ hε) hindep hmem hmean hvar,
    covariance_mgdEstimatorComponent_bernoulli g ε hε hτ hindep hmap,
    integral_norm_sq_mgdEstimator_bernoulli g ε hε hτ hindep hmap,
    norm_sq_le_integral_norm_sq_mgdEstimator g (fun _ ↦ ε) (fun _ ↦ ε) hτ (fun _ ↦ hε)
      hindep hmem hmean hvar hfourth⟩

/-- Concrete numerical witness at `K = 4`, `τ = 10`, `ε = 1 / 100`, and unit-coordinate gradient
`g = ![1, -1, 1, -1]`, verifying unbiasedness, exact Bernoulli squared-norm value `26 / 5`,
strict norm bias `4 < E[‖G‖ ^ 2]`, and the `mgdNormFactor` normalization bridge. -/
theorem exists_concrete_mgd_witness :
    let g : Fin 4 → ℝ := ![1, -1, 1, -1]
    let ε : ℝ := 1 / 100
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (θ : Fin 4 → Fin 10 → Ω → ℝ),
      iIndepFun (fun p : Fin 4 × Fin 10 ↦ θ p.1 p.2) μ ∧
      IsSymmetricMoments μ θ ∧
      ∫ ω, mgdEstimator g (fun _ ↦ ε) θ ω ∂μ = WithLp.toLp 2 g ∧
      ∫ ω, ‖mgdEstimator g (fun _ ↦ ε) θ ω‖ ^ 2 ∂μ = 26 / 5 ∧
      ‖WithLp.toLp 2 g‖ ^ 2 < ∫ ω, ‖mgdEstimator g (fun _ ↦ ε) θ ω‖ ^ 2 ∂μ ∧
      ∫ ω, ‖mgdEstimator g (fun _ ↦ ε) θ ω‖ ^ 2 ∂μ =
        (mgdNormFactor ε 4 10 / ε ^ 2) ^ 2 := by
  intro g ε
  let Ω : Type := (Fin 4 × Fin 10) → ℝ
  let μ : Measure Ω := bernoulliPerturbationMeasure 4 10 ε
  let θ : Fin 4 → Fin 10 → Ω → ℝ := bernoulliPerturbationCoord
  have hε : ε ≠ 0 := by norm_num [ε]
  have hindep : iIndepFun (fun p : Fin 4 × Fin 10 ↦ θ p.1 p.2) μ :=
    iIndepFun_bernoulliPerturbationCoord 4 10 ε
  have hsym : IsSymmetricMoments μ θ :=
    isSymmetricMoments_bernoulliPerturbationCoord 4 10 ε
  have hmap : ∀ m t, μ.map (θ m t) = scaledRademacherMeasure ε :=
    map_bernoulliPerturbationCoord 4 10 ε
  obtain ⟨hmem, hmean, hvar, hfourth⟩ :=
    moment_hypotheses_of_map_scaledRademacherMeasure hε hmap
  have hunbiased : ∫ ω, mgdEstimator g (fun _ ↦ ε) θ ω ∂μ = WithLp.toLp 2 g :=
    integral_mgdEstimator g (fun _ ↦ ε) (by decide) (fun _ ↦ hε) hindep hmem hmean hvar
  have hnorm_g : ‖WithLp.toLp 2 g‖ ^ 2 = (4 : ℕ) := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, g]
    norm_num
  have hval : ∫ ω, ‖mgdEstimator g (fun _ ↦ ε) θ ω‖ ^ 2 ∂μ = 26 / 5 := by
    rw [integral_norm_sq_mgdEstimator_bernoulli g ε hε (by decide) hindep hmap, hnorm_g]
    norm_num
  have hlt : ‖WithLp.toLp 2 g‖ ^ 2 < ∫ ω, ‖mgdEstimator g (fun _ ↦ ε) θ ω‖ ^ 2 ∂μ :=
    norm_sq_lt_integral_norm_sq_mgdEstimator g (fun _ ↦ ε) (fun _ ↦ ε) (by decide)
      (fun _ ↦ hε) hindep hmem hmean hvar hfourth (by decide) ⟨0, by norm_num [g]⟩
  have hbridge : ∫ ω, ‖mgdEstimator g (fun _ ↦ ε) θ ω‖ ^ 2 ∂μ =
      (mgdNormFactor ε 4 10 / ε ^ 2) ^ 2 :=
    integral_norm_sq_mgdEstimator_eq_mgdNormFactor_sq g ε hε (by decide) hindep hmap hnorm_g
  exact ⟨Ω, inferInstance, μ, inferInstance, θ, hindep, hsym, hunbiased, hval, hlt, hbridge⟩

end CanonicalWitnesses

end Papers.arxiv_2501_15403

end
