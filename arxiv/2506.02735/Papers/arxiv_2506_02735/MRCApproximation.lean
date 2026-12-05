module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Fu, Lipeng Zhu, and Rui Zhang, "Extremely Large-Scale Movable Antenna-Enabled Multiuser
Communications: Modeling and Optimization", arXiv:2506.02735 (v1, 2025-06-03),
https://arxiv.org/abs/2506.02735v1. Original paper copyright (c) 2025 Min Fu, Lipeng Zhu, and
Rui Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2506_02735.ChannelAndUplink
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Joint Channel Probability Space and Marginal Phase/Gaussian Moments

This module formalizes the probability space and marginal moment calculations underlying
Section II-C, Section III-A, and Appendix A of Min Fu, Lipeng Zhu, and Rui Zhang, *Extremely
Large-Scale Movable Antenna-Enabled Multiuser Communications: Modeling and Optimization*
(`arXiv:2506.02735v1`), constructing the uniform LoS phase distribution $\mathcal{U}[0, 2\pi)$ via
`TauCeti.Probability.uniformMeasure`, the circularly symmetric complex Gaussian NLoS distribution
$\mathcal{CN}(0, \beta)$ via `TauCeti.Probability.properComplexGaussianMeasure` and real
quadrature coordinates, the joint product probability measure via `MeasureTheory.Measure.pi`, and
exact first- through fourth-order marginal moments.

## Main declarations

* `Papers.arxiv_2506_02735.uniformPhaseMeasure`,
  `Papers.arxiv_2506_02735.complexGaussianEntryMeasure`,
  `Papers.arxiv_2506_02735.subarrayMarginalMeasure`,
  `Papers.arxiv_2506_02735.jointChannelMeasure`: marginal uniform phase distribution
  $\mathcal{U}[0, 2\pi)$, circularly symmetric complex Gaussian NLoS component distribution
  $\mathcal{CN}(0, \beta)$, subarray marginal measure, and joint product probability measure via
  `MeasureTheory.Measure.pi`.
* `Papers.arxiv_2506_02735.phaseShiftRV`, `Papers.arxiv_2506_02735.nlosChannelRV`,
  `Papers.arxiv_2506_02735.losChannelRV`, `Papers.arxiv_2506_02735.virtualChannelRV`:
  measurable random variables for the LoS phase shift, NLoS fading entries, LoS subarray channel,
  and combined virtual channel across all grids and candidate positions.
* `Papers.arxiv_2506_02735.integral_exp_neg_I_mul_uniformPhase`,
  `Papers.arxiv_2506_02735.integral_toComplex_complexGaussian`,
  `Papers.arxiv_2506_02735.integral_toComplex_sq_complexGaussian`,
  `Papers.arxiv_2506_02735.integral_normSq_toComplex_complexGaussian`,
  `Papers.arxiv_2506_02735.integral_normSq_sq_toComplex_complexGaussian`,
  `Papers.arxiv_2506_02735.integral_re_star_mul_toComplex_sq_complexGaussian`,
  `Papers.arxiv_2506_02735.integral_re_star_mul_toComplex_mul_normSq_complexGaussian`: exact
  first, second, third, and fourth marginal moments of uniform phase factors and circularly
  symmetric complex Gaussians.

## Source correspondence

* Section II-C: `uniformPhaseMeasure`,
  `complexGaussianEntryMeasure`, `subarrayMarginalMeasure`, `jointChannelMeasure`,
  `phaseShiftRV`, `nlosChannelRV`, `losChannelRV`, `virtualChannelRV`.
* Appendix A: marginal phase and Gaussian moment identities
  used to evaluate `\label{Eq:proofA4}`, and `\label{Eq:proofA23}`.
-/

@[expose] public section

namespace Papers.arxiv_2506_02735

open scoped BigOperators Matrix NNReal Real ComplexOrder
open MeasureTheory ProbabilityTheory

/-! ### Joint channel probability space -/

section ProbabilitySpace

/-- Uniform probability measure $\mathcal{U}[0, 2\pi)$ on the random LoS phase shift
$\psi_{k,\tilde{n}} \in [0, 2\pi)$, instantiated on `TauCeti.Probability.uniformMeasure`. -/
noncomputable abbrev uniformPhaseMeasure : Measure ℝ :=
  TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)

theorem uniformPhaseMeasure_def :
    uniformPhaseMeasure = TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) :=
  rfl

/-- The uniform phase measure $\mathcal{U}[0, 2\pi)$ is a probability measure. -/
theorem isProbabilityMeasure_uniformPhaseMeasure : IsProbabilityMeasure uniformPhaseMeasure := by
  rw [uniformPhaseMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.two_pi_pos

scoped instance instIsProbabilityMeasureUniformPhaseMeasure :
    IsProbabilityMeasure uniformPhaseMeasure :=
  isProbabilityMeasure_uniformPhaseMeasure

/-- Canonical embedding of a real pair $(x, y) \in \mathbb{R} \times \mathbb{R}$ as the complex
number $x + \jmath y \in \mathbb{C}$. -/
def toComplex (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

theorem toComplex_def (p : ℝ × ℝ) : toComplex p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := rfl

@[simp, grind =]
theorem toComplex_re (p : ℝ × ℝ) : (toComplex p).re = p.1 := by
  simp [toComplex_def]

@[simp, grind =]
theorem toComplex_im (p : ℝ × ℝ) : (toComplex p).im = p.2 := by
  simp [toComplex_def]

/-- Circularly symmetric complex Gaussian distribution $\mathcal{CN}(0, \beta)$ represented on
$\mathbb{R} \times \mathbb{R}$ as the product of two independent centered real Gaussians
$\mathcal{N}(0, \beta / 2) \otimes \mathcal{N}(0, \beta / 2)$, matching the quadrature marginal of
`TauCeti.Probability.properComplexGaussianMeasure`. -/
noncomputable def complexGaussianEntryMeasure (β : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (β / 2).toNNReal).prod (gaussianReal 0 (β / 2).toNNReal)

theorem complexGaussianEntryMeasure_def (β : ℝ) :
    complexGaussianEntryMeasure β =
      (gaussianReal 0 (β / 2).toNNReal).prod (gaussianReal 0 (β / 2).toNNReal) := rfl

/-- The circularly symmetric complex Gaussian measure $\mathcal{CN}(0, \beta)$ is a probability
measure for every $\beta \in \mathbb{R}$. -/
theorem isProbabilityMeasure_complexGaussianEntryMeasure (β : ℝ) :
    IsProbabilityMeasure (complexGaussianEntryMeasure β) := by
  rw [complexGaussianEntryMeasure_def]; infer_instance

scoped instance instIsProbabilityMeasureComplexGaussianEntryMeasure (β : ℝ) :
    IsProbabilityMeasure (complexGaussianEntryMeasure β) :=
  isProbabilityMeasure_complexGaussianEntryMeasure β

/-- Sample space $\mathbb{R} \times (\mathrm{idx} \to \mathbb{R} \times \mathbb{R})$ of a single
link between user grid $k$ and candidate position $\tilde{n}$, pairing the LoS phase shift
$\psi_{k,\tilde{n}}$ with the $M$ independent NLoS components. -/
abbrev SubarraySample (idx : Type*) : Type _ := ℝ × (idx → ℝ × ℝ)

/-- Marginal probability measure $\mathcal{U}[0, 2\pi) \otimes \bigotimes_{m}
\mathcal{CN}(0, \beta)$ on `SubarraySample idx` for a single `(grid, candidate)` link. -/
noncomputable def subarrayMarginalMeasure (idx : Type*) [Fintype idx] (β : ℝ) :
    Measure (SubarraySample idx) :=
  uniformPhaseMeasure.prod (Measure.pi fun _ : idx ↦ complexGaussianEntryMeasure β)

theorem subarrayMarginalMeasure_def (idx : Type*) [Fintype idx] (β : ℝ) :
    subarrayMarginalMeasure idx β =
      uniformPhaseMeasure.prod (Measure.pi fun _ : idx ↦ complexGaussianEntryMeasure β) := rfl

scoped instance instIsProbabilityMeasureSubarrayMarginalMeasure (idx : Type*) [Fintype idx]
    (β : ℝ) : IsProbabilityMeasure (subarrayMarginalMeasure idx β) := by
  rw [subarrayMarginalMeasure_def]; infer_instance

/-- Joint sample space $\Omega = (\mathrm{Fin}\, K \times \mathrm{Fin}\, N_0) \to
\mathrm{SubarraySample}\, \mathrm{idx}$ across all $K$ user grids and $N_0$ candidate subarray
positions. -/
abbrev ChannelSampleOmega (K N₀ : ℕ) (idx : Type*) : Type _ :=
  (Fin K × Fin N₀) → SubarraySample idx

/-- Joint product probability measure $\mathbb{P} = \bigotimes_{(k, \tilde{n})}
\mathbb{P}_{k, \tilde{n}}$ on `ChannelSampleOmega K N₀ idx` built via `MeasureTheory.Measure.pi`. -/
noncomputable def jointChannelMeasure {K N₀ : ℕ} (idx : Type*) [Fintype idx]
    (βNLoS : Fin K → Fin N₀ → ℝ) : Measure (ChannelSampleOmega K N₀ idx) :=
  Measure.pi fun p : Fin K × Fin N₀ ↦ subarrayMarginalMeasure idx (βNLoS p.1 p.2)

theorem jointChannelMeasure_def {K N₀ : ℕ} (idx : Type*) [Fintype idx]
    (βNLoS : Fin K → Fin N₀ → ℝ) :
    jointChannelMeasure idx βNLoS =
      Measure.pi fun p : Fin K × Fin N₀ ↦ subarrayMarginalMeasure idx (βNLoS p.1 p.2) := rfl

/-- The joint channel measure is a probability measure. -/
theorem isProbabilityMeasure_jointChannelMeasure {K N₀ : ℕ} (idx : Type*) [Fintype idx]
    (βNLoS : Fin K → Fin N₀ → ℝ) :
    IsProbabilityMeasure (jointChannelMeasure idx βNLoS) := by
  rw [jointChannelMeasure_def]; infer_instance

scoped instance instIsProbabilityMeasureJointChannelMeasure {K N₀ : ℕ} (idx : Type*) [Fintype idx]
    (βNLoS : Fin K → Fin N₀ → ℝ) :
    IsProbabilityMeasure (jointChannelMeasure idx βNLoS) :=
  isProbabilityMeasure_jointChannelMeasure idx βNLoS

/-- Random LoS phase shift $\psi_{k,n_0}(\omega) \in \mathbb{R}$. -/
def phaseShiftRV {K N₀ : ℕ} {idx : Type*} (k : Fin K) (n₀ : Fin N₀)
    (ω : ChannelSampleOmega K N₀ idx) : ℝ :=
  (ω (k, n₀)).1

/-- Random NLoS channel entry $\tilde{h}_{\mathrm{NLoS},k}(\mathbf{r}_{n_0}, m)(\omega) \in
\mathbb{C}$. -/
def nlosChannelRV {K N₀ : ℕ} {idx : Type*} (k : Fin K) (n₀ : Fin N₀)
    (ω : ChannelSampleOmega K N₀ idx) (m : idx) : ℂ :=
  toComplex ((ω (k, n₀)).2 m)

/-- Random LoS subarray channel vector $\tilde{\bm{h}}_{\mathrm{LoS},k}(\mathbf{r}_{n_0})(\omega)$
on `Fin MV × Fin MH`. -/
noncomputable def losChannelRV {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (βLoS : Fin K → Fin N₀ → ℝ) (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (k : Fin K) (n₀ : Fin N₀) (ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH)) :
    Fin MV × Fin MH → ℂ :=
  losSubarrayChannel MV MH lam dV dH (βLoS k n₀) (phaseShiftRV k n₀ ω) (u k n₀)

/-- Random combined virtual channel $\bm{\bar{h}}_k(\omega) : \mathrm{Fin}\, N_0 \to
\mathrm{Fin}\, M_{\mathrm{V}} \times \mathrm{Fin}\, M_{\mathrm{H}} \to \mathbb{C}$ for user grid
$k$. -/
noncomputable def virtualChannelRV {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (ξLoS βLoS : Fin K → Fin N₀ → ℝ) (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (k : Fin K) (ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH)) :
    Fin N₀ → Fin MV × Fin MH → ℂ :=
  fun n₀ ↦ subarrayChannel (ξLoS k n₀) (losChannelRV MV MH lam dV dH βLoS u k n₀ ω)
    (nlosChannelRV k n₀ ω)

end ProbabilitySpace

/-! ### Marginal moments of uniform phase shifts and circularly symmetric complex Gaussians -/

section MarginalMoments

private lemma integrable_sum_aux {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_sum_aux {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s))
        (integrable_sum_aux s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma integral_uniformPhase_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ ψ, f ψ ∂uniformPhaseMeasure = (1 / (2 * Real.pi)) • ∫ ψ in (0 : ℝ)..(2 * Real.pi), f ψ := by
  rw [uniformPhaseMeasure_def, TauCeti.Probability.integral_uniformMeasure Real.two_pi_pos.le,
    sub_zero, one_div]

/-- For any $\beta \ge 0$, `complexGaussianEntryMeasure β` coincides with the real/imaginary
quadrature law of the 1D centered circularly symmetric complex Gaussian measure
`TauCeti.Probability.properComplexGaussianMeasure 0 (Matrix.of fun _ _ : Fin 1 ↦ (β : ℂ))`. -/
theorem complexGaussianEntryMeasure_eq_map_properComplexGaussianMeasure {β : ℝ} (hβ : 0 ≤ β) :
    complexGaussianEntryMeasure β =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (Matrix.of fun _ _ : Fin 1 ↦ (β : ℂ))).map (fun z ↦ ((z 0).re, (z 0).im)) := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (β : ℂ)
  have hPSD : C.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [C]
    · simp only [Finset.univ_unique, Fin.default_eq_zero, dotProduct, Finset.sum_singleton,
        Matrix.mulVec, C, Matrix.of_apply, Pi.star_apply, Complex.star_def]
      rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.le_def]
      exact ⟨mul_nonneg hβ (sq_nonneg _), rfl⟩
  have hmap := TauCeti.Probability.map_re_im_sub_eval_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) hPSD 0
  have hfn : (fun z : Fin 1 → ℂ ↦ ((z 0).re - ((0 : Fin 1 → ℂ) 0).re,
      (z 0).im - ((0 : Fin 1 → ℂ) 0).im)) = fun z : Fin 1 → ℂ ↦ ((z 0).re, (z 0).im) := by
    ext z <;> simp
  rw [hfn] at hmap
  simpa [C, complexGaussianEntryMeasure_def] using hmap.symm

/-- First moment of the uniform LoS phase factor: $\mathbb{E}[e^{-\jmath \psi}] = 0$ for
$\psi \sim \mathcal{U}[0, 2\pi)$. -/
theorem integral_exp_neg_I_mul_uniformPhase :
    ∫ ψ, Complex.exp (-Complex.I * (ψ : ℂ)) ∂uniformPhaseMeasure = 0 := by
  have hexp : ∀ ψ : ℝ,
      Complex.exp (-Complex.I * (ψ : ℂ)) = (Real.cos ψ : ℂ) - (Real.sin ψ : ℂ) * Complex.I := by
    intro ψ
    have hform : -Complex.I * (ψ : ℂ) = ((-ψ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hform, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
  simp_rw [hexp]
  rw [integral_uniformPhase_eq]
  have hcos_int : IntervalIntegrable (fun ψ : ℝ ↦ (Real.cos ψ : ℂ)) volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp Real.continuous_cos).intervalIntegrable _ _
  have hsin_int : IntervalIntegrable (fun ψ : ℝ ↦ (Real.sin ψ : ℂ) * Complex.I) volume 0
      (2 * Real.pi) :=
    ((Complex.continuous_ofReal.comp Real.continuous_sin).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hcos_int hsin_int, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, integral_cos,
    integral_sin]
  simp

/-- Conjugate first moment of the uniform LoS phase factor: $\mathbb{E}[e^{\jmath \psi}] = 0$ for
$\psi \sim \mathcal{U}[0, 2\pi)$. -/
theorem integral_exp_I_mul_uniformPhase :
    ∫ ψ, Complex.exp (Complex.I * (ψ : ℂ)) ∂uniformPhaseMeasure = 0 := by
  have hconj : ∀ ψ : ℝ,
      Complex.exp (Complex.I * (ψ : ℂ)) =
        (starRingEnd ℂ) (Complex.exp (-Complex.I * (ψ : ℂ))) := by
    intro ψ
    rw [← Complex.exp_conj]; congr 1; simp
  simp_rw [hconj]
  rw [integral_conj, integral_exp_neg_I_mul_uniformPhase, map_zero]

private lemma integrable_exp_neg_I_uniformPhase :
    Integrable (fun ψ : ℝ ↦ Complex.exp (-Complex.I * (ψ : ℂ))) uniformPhaseMeasure := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ψ ↦ ?_)
  have hform : -Complex.I * (ψ : ℂ) = ((-ψ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hform, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_exp_I_uniformPhase :
    Integrable (fun ψ : ℝ ↦ Complex.exp (Complex.I * (ψ : ℂ))) uniformPhaseMeasure := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ψ ↦ ?_)
  have hform : Complex.I * (ψ : ℂ) = ((ψ : ℝ) : ℂ) * Complex.I := by ring
  rw [hform, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_pow_gaussianReal (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 v) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hmem : Integrable (fun x : ℝ ↦ ‖x‖ ^ k) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal' (μ := 0) (v := v) (k : ℝ≥0) ENNReal.coe_ne_top).integrable_norm_pow
        (Nat.ne_of_gt hk)
    refine hmem.mono' (continuous_pow k).aestronglyMeasurable ?_
    filter_upwards with x
    simp [Real.norm_eq_abs]

private lemma integrable_id_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) :=
  (integrable_pow_gaussianReal v 1).congr (Filter.Eventually.of_forall fun x ↦ pow_one x)

private lemma integral_pow_three_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v 1
  simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
    sub_zero] at h
  exact h

private lemma integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v

private lemma integrable_prod_mul_real {μ ν : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (μ.prod ν) :=
  hf.smul_prod hg

private lemma integrable_toComplex_complexGaussian (β : ℝ) :
    Integrable toComplex (complexGaussianEntryMeasure β) := by
  let v : ℝ≥0 := (β / 2).toNNReal
  let ν : Measure ℝ := gaussianReal 0 v
  exact (((integrable_id_gaussianReal v).comp_fst ν).ofReal).add
    ((((integrable_id_gaussianReal v).comp_snd ν).ofReal).mul_const Complex.I)

private lemma integrable_star_toComplex_complexGaussian (β : ℝ) :
    Integrable (fun p ↦ star (toComplex p)) (complexGaussianEntryMeasure β) :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_toComplex_complexGaussian β)

private lemma integrable_normSq_toComplex_complexGaussian (β : ℝ) :
    Integrable (fun p ↦ Complex.normSq (toComplex p)) (complexGaussianEntryMeasure β) := by
  let v : ℝ≥0 := (β / 2).toNNReal
  let ν : Measure ℝ := gaussianReal 0 v
  have hnorm : (fun p : ℝ × ℝ ↦ Complex.normSq (toComplex p)) = fun p ↦ p.1 ^ 2 + p.2 ^ 2 := by
    ext p; simp [Complex.normSq_apply, toComplex_def, sq]
  rw [hnorm, complexGaussianEntryMeasure_def]
  exact ((integrable_pow_gaussianReal v 2).comp_fst ν).add
    ((integrable_pow_gaussianReal v 2).comp_snd ν)

private lemma integrable_normSq_sq_toComplex_complexGaussian (β : ℝ) :
    Integrable (fun p ↦ Complex.normSq (toComplex p) ^ 2) (complexGaussianEntryMeasure β) := by
  let v : ℝ≥0 := (β / 2).toNNReal
  let ν : Measure ℝ := gaussianReal 0 v
  have hexpand : (fun p : ℝ × ℝ ↦ Complex.normSq (toComplex p) ^ 2) =
      fun p ↦ (p.1 ^ 4 + 2 * (p.1 ^ 2 * p.2 ^ 2)) + p.2 ^ 4 := by
    ext p; simp only [Complex.normSq_apply, toComplex_re, toComplex_im, sq]; ring
  rw [hexpand, complexGaussianEntryMeasure_def]
  exact (((integrable_pow_gaussianReal v 4).comp_fst ν).add
    ((integrable_prod_mul_real (integrable_pow_gaussianReal v 2)
      (integrable_pow_gaussianReal v 2)).const_mul 2)).add
    ((integrable_pow_gaussianReal v 4).comp_snd ν)

/-- First moment of a circularly symmetric complex Gaussian variable: $\mathbb{E}[Z] = 0$ for
$Z \sim \mathcal{CN}(0, \beta)$. -/
theorem integral_toComplex_complexGaussian (β : ℝ) :
    ∫ p, toComplex p ∂complexGaussianEntryMeasure β = 0 := by
  let v : ℝ≥0 := (β / 2).toNNReal
  let ν : Measure ℝ := gaussianReal 0 v
  have hre_r : Integrable (fun p : ℝ × ℝ ↦ p.1) (ν.prod ν) :=
    (integrable_id_gaussianReal v).comp_fst ν
  have him_r : Integrable (fun p : ℝ × ℝ ↦ p.2) (ν.prod ν) :=
    (integrable_id_gaussianReal v).comp_snd ν
  change ∫ p, toComplex p ∂ν.prod ν = 0
  simp_rw [toComplex_def]
  rw [integral_add (f := fun p : ℝ × ℝ ↦ (p.1 : ℂ))
    (g := fun p : ℝ × ℝ ↦ (p.2 : ℂ) * Complex.I) hre_r.ofReal (him_r.ofReal.mul_const Complex.I),
    integral_mul_const]
  have hx : ∫ p : ℝ × ℝ, (p.1 : ℂ) ∂ν.prod ν = 0 := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm hre_r
    change ∫ p : ℝ × ℝ, Complex.ofRealCLM p.1 ∂ν.prod ν = 0
    rw [hcomm, integral_prod _ hre_r]
    simp [ν, integral_id_gaussianReal]
  have hy : ∫ p : ℝ × ℝ, (p.2 : ℂ) ∂ν.prod ν = 0 := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm him_r
    change ∫ p : ℝ × ℝ, Complex.ofRealCLM p.2 ∂ν.prod ν = 0
    rw [hcomm, integral_prod _ him_r]
    simp [ν, integral_id_gaussianReal]
  rw [hx, hy]
  simp

/-- Conjugate first moment of a circularly symmetric complex Gaussian variable:
$\mathbb{E}[\overline{Z}] = 0$ for $Z \sim \mathcal{CN}(0, \beta)$. -/
theorem integral_star_toComplex_complexGaussian (β : ℝ) :
    ∫ p, star (toComplex p) ∂complexGaussianEntryMeasure β = 0 := by
  change ∫ p, (starRingEnd ℂ) (toComplex p) ∂complexGaussianEntryMeasure β = 0
  rw [integral_conj, integral_toComplex_complexGaussian, map_zero]

/-- Holomorphic second moment of a circularly symmetric complex Gaussian variable:
$\mathbb{E}[Z^2] = 0$ for $Z \sim \mathcal{CN}(0, \beta)$. -/
theorem integral_toComplex_sq_complexGaussian (β : ℝ) :
    ∫ p, toComplex p ^ 2 ∂complexGaussianEntryMeasure β = 0 := by
  let v : ℝ≥0 := (β / 2).toNNReal
  let ν : Measure ℝ := gaussianReal 0 v
  have hexpand : ∀ p : ℝ × ℝ,
      toComplex p ^ 2 =
        ((p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ) + ((2 * (p.1 * p.2) : ℝ) : ℂ) * Complex.I := by
    intro p
    apply Complex.ext
    · simp [toComplex_def, sq]
    · simp [toComplex_def, sq]; ring
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2) (ν.prod ν) :=
    ((integrable_pow_gaussianReal v 2).comp_fst ν).sub
      ((integrable_pow_gaussianReal v 2).comp_snd ν)
  have h2 : Integrable (fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) (ν.prod ν) :=
    (integrable_prod_mul_real (integrable_id_gaussianReal v)
      (integrable_id_gaussianReal v)).const_mul 2
  change ∫ p, toComplex p ^ 2 ∂ν.prod ν = 0
  simp_rw [hexpand]
  rw [integral_add (f := fun p : ℝ × ℝ ↦ ((p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ))
    (g := fun p : ℝ × ℝ ↦ ((2 * (p.1 * p.2) : ℝ) : ℂ) * Complex.I)
    h1.ofReal (h2.ofReal.mul_const Complex.I), integral_mul_const]
  have hre_zero : ∫ p : ℝ × ℝ, ((p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ) ∂ν.prod ν = 0 := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm h1
    change ∫ p : ℝ × ℝ, Complex.ofRealCLM (p.1 ^ 2 - p.2 ^ 2) ∂ν.prod ν = 0
    rw [hcomm,
      integral_sub ((integrable_pow_gaussianReal v 2).comp_fst ν)
        ((integrable_pow_gaussianReal v 2).comp_snd ν),
      integral_prod _ ((integrable_pow_gaussianReal v 2).comp_fst ν),
      integral_prod _ ((integrable_pow_gaussianReal v 2).comp_snd ν)]
    simp [ν, TauCeti.Probability.integral_sq_gaussianReal]
  have him_zero : ∫ p : ℝ × ℝ, ((2 * (p.1 * p.2) : ℝ) : ℂ) ∂ν.prod ν = 0 := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm h2
    change ∫ p : ℝ × ℝ, Complex.ofRealCLM (2 * (p.1 * p.2)) ∂ν.prod ν = 0
    rw [hcomm, integral_const_mul,
      integral_prod_mul (μ := ν) (ν := ν) (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)]
    simp [ν, integral_id_gaussianReal]
  rw [hre_zero, him_zero]
  simp

/-- Second modulus moment of a circularly symmetric complex Gaussian variable:
$\mathbb{E}[|Z|^2] = \beta$ for $Z \sim \mathcal{CN}(0, \beta)$ with $\beta \ge 0$. -/
theorem integral_normSq_toComplex_complexGaussian {β : ℝ} (hβ : 0 ≤ β) :
    ∫ p, Complex.normSq (toComplex p) ∂complexGaussianEntryMeasure β = β := by
  let v : ℝ≥0 := (β / 2).toNNReal
  let ν : Measure ℝ := gaussianReal 0 v
  have hnorm : ∀ p : ℝ × ℝ, Complex.normSq (toComplex p) = p.1 ^ 2 + p.2 ^ 2 := fun p ↦ by
    simp [Complex.normSq_apply, toComplex_def, sq]
  change ∫ p, Complex.normSq (toComplex p) ∂ν.prod ν = β
  simp_rw [hnorm]
  rw [integral_add ((integrable_pow_gaussianReal v 2).comp_fst ν)
    ((integrable_pow_gaussianReal v 2).comp_snd ν),
    integral_prod _ ((integrable_pow_gaussianReal v 2).comp_fst ν),
    integral_prod _ ((integrable_pow_gaussianReal v 2).comp_snd ν)]
  simp only [ν, integral_const, probReal_univ, one_smul,
    TauCeti.Probability.integral_sq_gaussianReal, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  have hv : (v : ℝ) = β / 2 := Real.coe_toNNReal (β / 2) (by positivity)
  rw [hv]
  ring

/-- Fourth modulus moment of a circularly symmetric complex Gaussian variable:
$\mathbb{E}[|Z|^4] = 2 \beta^2$ for $Z \sim \mathcal{CN}(0, \beta)$ with $\beta \ge 0$. -/
theorem integral_normSq_sq_toComplex_complexGaussian {β : ℝ} (hβ : 0 ≤ β) :
    ∫ p, Complex.normSq (toComplex p) ^ 2 ∂complexGaussianEntryMeasure β = 2 * β ^ 2 := by
  let v : ℝ≥0 := (β / 2).toNNReal
  let ν : Measure ℝ := gaussianReal 0 v
  have hexpand : ∀ p : ℝ × ℝ,
      Complex.normSq (toComplex p) ^ 2 = (p.1 ^ 4 + 2 * (p.1 ^ 2 * p.2 ^ 2)) + p.2 ^ 4 := fun p ↦ by
    simp only [Complex.normSq_apply, toComplex_re, toComplex_im, sq]; ring
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 4) (ν.prod ν) :=
    (integrable_pow_gaussianReal v 4).comp_fst ν
  have h3 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 4) (ν.prod ν) :=
    (integrable_pow_gaussianReal v 4).comp_snd ν
  have h2 : Integrable (fun p : ℝ × ℝ ↦ 2 * (p.1 ^ 2 * p.2 ^ 2)) (ν.prod ν) :=
    (integrable_prod_mul_real (integrable_pow_gaussianReal v 2)
      (integrable_pow_gaussianReal v 2)).const_mul 2
  have h12 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 4 + 2 * (p.1 ^ 2 * p.2 ^ 2)) (ν.prod ν) :=
    h1.add h2
  change ∫ p, Complex.normSq (toComplex p) ^ 2 ∂ν.prod ν = 2 * β ^ 2
  simp_rw [hexpand]
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    integral_prod _ h1, integral_prod _ h3,
    integral_prod_mul (μ := ν) (ν := ν) (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ y ^ 2)]
  simp only [ν, integral_const, probReal_univ, one_smul, integral_pow_four_gaussianReal,
    TauCeti.Probability.integral_sq_gaussianReal, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  have hv : (v : ℝ) = β / 2 := Real.coe_toNNReal (β / 2) (by positivity)
  rw [hv]
  ring

/-- Mean of the real inner product $\mathrm{Re}(\bar{c} Z)$ for a deterministic complex scalar
$c \in \mathbb{C}$ and $Z \sim \mathcal{CN}(0, \beta)$ vanishes. -/
theorem integral_re_star_mul_toComplex_complexGaussian (c : ℂ) (β : ℝ) :
    ∫ p, (star c * toComplex p).re ∂complexGaussianEntryMeasure β = 0 := by
  have hmul : Integrable (fun p : ℝ × ℝ ↦ star c * toComplex p) (complexGaussianEntryMeasure β) :=
    (integrable_toComplex_complexGaussian β).const_mul (star c)
  have hcomm := Complex.reCLM.integral_comp_comm hmul
  change ∫ p, Complex.reCLM (star c * toComplex p) ∂complexGaussianEntryMeasure β = 0
  rw [hcomm, integral_const_mul, integral_toComplex_complexGaussian, mul_zero, map_zero]

/-- Variance of $\mathrm{Re}(\bar{c} Z)$ for a deterministic complex scalar $c \in \mathbb{C}$ and
$Z \sim \mathcal{CN}(0, \beta)$ with $\beta \ge 0$ equals $\frac{1}{2}|c|^2\beta$. -/
theorem integral_re_star_mul_toComplex_sq_complexGaussian (c : ℂ) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ p, (star c * toComplex p).re ^ 2 ∂complexGaussianEntryMeasure β =
      (1 / 2) * Complex.normSq c * β := by
  let v : ℝ≥0 := (β / 2).toNNReal
  let ν : Measure ℝ := gaussianReal 0 v
  have hexpand : ∀ p : ℝ × ℝ,
      (star c * toComplex p).re ^ 2 =
        (c.re ^ 2 * p.1 ^ 2 + 2 * c.re * c.im * (p.1 * p.2)) + c.im ^ 2 * p.2 ^ 2 := fun p ↦ by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, toComplex_re,
      toComplex_im, sq]
    ring
  have h1 : Integrable (fun p : ℝ × ℝ ↦ c.re ^ 2 * p.1 ^ 2) (ν.prod ν) :=
    ((integrable_pow_gaussianReal v 2).comp_fst ν).const_mul _
  have h3 : Integrable (fun p : ℝ × ℝ ↦ c.im ^ 2 * p.2 ^ 2) (ν.prod ν) :=
    ((integrable_pow_gaussianReal v 2).comp_snd ν).const_mul _
  have h2 : Integrable (fun p : ℝ × ℝ ↦ 2 * c.re * c.im * (p.1 * p.2)) (ν.prod ν) :=
    (integrable_prod_mul_real (integrable_id_gaussianReal v)
      (integrable_id_gaussianReal v)).const_mul _
  have h12 :
      Integrable (fun p : ℝ × ℝ ↦ c.re ^ 2 * p.1 ^ 2 + 2 * c.re * c.im * (p.1 * p.2))
        (ν.prod ν) :=
    h1.add h2
  change ∫ p, (star c * toComplex p).re ^ 2 ∂ν.prod ν = (1 / 2) * Complex.normSq c * β
  simp_rw [hexpand]
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_prod _ ((integrable_pow_gaussianReal v 2).comp_fst ν),
    integral_prod _ ((integrable_pow_gaussianReal v 2).comp_snd ν),
    integral_prod_mul (μ := ν) (ν := ν) (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)]
  simp only [ν, integral_const, probReal_univ, one_smul,
    TauCeti.Probability.integral_sq_gaussianReal, integral_id_gaussianReal, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
  have hv : (v : ℝ) = β / 2 := Real.coe_toNNReal (β / 2) (by positivity)
  rw [hv, Complex.normSq_apply]
  ring

/-- Third-order cross moment $\mathbb{E}[\mathrm{Re}(\bar{c} Z) |Z|^2] = 0$ by circular/sign
symmetry of $Z \sim \mathcal{CN}(0, \beta)$. -/
theorem integral_re_star_mul_toComplex_mul_normSq_complexGaussian (c : ℂ) (β : ℝ) :
    ∫ p, (star c * toComplex p).re * Complex.normSq (toComplex p) ∂complexGaussianEntryMeasure β =
      0 := by
  let v : ℝ≥0 := (β / 2).toNNReal
  let ν : Measure ℝ := gaussianReal 0 v
  have hexpand : ∀ p : ℝ × ℝ,
      (star c * toComplex p).re * Complex.normSq (toComplex p) =
        ((c.re * p.1 ^ 3 + c.re * (p.1 * p.2 ^ 2)) + c.im * (p.1 ^ 2 * p.2)) + c.im * p.2 ^ 3 :=
    fun p ↦ by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, toComplex_re,
        toComplex_im, Complex.normSq_apply, sq]
      ring
  have h1 : Integrable (fun p : ℝ × ℝ ↦ c.re * p.1 ^ 3) (ν.prod ν) :=
    ((integrable_pow_gaussianReal v 3).comp_fst ν).const_mul _
  have h4 : Integrable (fun p : ℝ × ℝ ↦ c.im * p.2 ^ 3) (ν.prod ν) :=
    ((integrable_pow_gaussianReal v 3).comp_snd ν).const_mul _
  have h2 : Integrable (fun p : ℝ × ℝ ↦ c.re * (p.1 * p.2 ^ 2)) (ν.prod ν) :=
    (integrable_prod_mul_real (integrable_id_gaussianReal v)
      (integrable_pow_gaussianReal v 2)).const_mul _
  have h3 : Integrable (fun p : ℝ × ℝ ↦ c.im * (p.1 ^ 2 * p.2)) (ν.prod ν) :=
    (integrable_prod_mul_real (integrable_pow_gaussianReal v 2)
      (integrable_id_gaussianReal v)).const_mul _
  have h12 : Integrable (fun p : ℝ × ℝ ↦ c.re * p.1 ^ 3 + c.re * (p.1 * p.2 ^ 2)) (ν.prod ν) :=
    h1.add h2
  have h123 :
      Integrable (fun p : ℝ × ℝ ↦
        (c.re * p.1 ^ 3 + c.re * (p.1 * p.2 ^ 2)) + c.im * (p.1 ^ 2 * p.2)) (ν.prod ν) :=
    h12.add h3
  change ∫ p, (star c * toComplex p).re * Complex.normSq (toComplex p) ∂ν.prod ν = 0
  simp_rw [hexpand]
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod _ ((integrable_pow_gaussianReal v 3).comp_fst ν),
    integral_prod _ ((integrable_pow_gaussianReal v 3).comp_snd ν),
    integral_prod_mul (μ := ν) (ν := ν) (fun x : ℝ ↦ x) (fun y : ℝ ↦ y ^ 2),
    integral_prod_mul (μ := ν) (ν := ν) (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ y)]
  simp [ν, integral_pow_three_gaussianReal, integral_id_gaussianReal]

end MarginalMoments

end Papers.arxiv_2506_02735
