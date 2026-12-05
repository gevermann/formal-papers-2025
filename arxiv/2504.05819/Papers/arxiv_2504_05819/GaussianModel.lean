module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05819.Estimator
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi

/-!
# Karhunen–Loève Gaussian Functional Covariate Model (Example 3.1)

This module defines the Karhunen–Loève Gaussian functional covariate model (Example 3.1,
eq. (3.5)), constructs concrete non-vacuous realizations on $L^2([0, 1])$ (`L2UnitInterval`),
defines the covariance-weighted Euclidean norm $\|v\|_\lambda = |\Lambda^{-1/2} v|$, and provides
shared Gaussian coordinate-square moment and tail-sum utilities.

## Main declarations

* `Papers.arxiv_2504_05819.GaussianCovariateData`: Karhunen–Loève Gaussian functional covariate.
* `Papers.arxiv_2504_05819.mkL2GaussianCovariate`: constructs a `GaussianCovariateData` on
  `L2UnitInterval` for any mean $y \in L^2([0, 1])$ and positive summable eigenvalues $(\lambda_j)$.
* `Papers.arxiv_2504_05819.exists_gaussianFunctionalCovariate_l2UnitInterval`: existence of a
  Gaussian functional covariate on `L2UnitInterval`.
* `Papers.arxiv_2504_05819.gaussianWeightedNorm`: covariance-weighted Euclidean norm
  $\|v\|_\lambda = |\Lambda^{-1/2} v|$.

## Source correspondence

* Section 3 (`main.tex`, lines 191–220): `GaussianCovariateData`, `gaussianWeightedNorm`.
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators Finset ENNReal NNReal lp

namespace Papers.arxiv_2504_05819

/-! ### Shared Standard Gaussian Moment Helpers -/

section GaussianMoments

theorem integral_sq_gaussianReal_std :
    ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
  have hvar : Var[id; ProbabilityTheory.gaussianReal 0 1] = 1 := variance_id_gaussianReal
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
  simp only [id_eq, Pi.pow_apply, integral_id_gaussianReal, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero] at hvar
  norm_cast at hvar

theorem integral_affine_sq_gaussianReal_std (a b : ℝ) :
    ∫ x : ℝ, (a + b * x) ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = a ^ 2 + b ^ 2 := by
  have h1 : Integrable (fun _ : ℝ ↦ a ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    integrable_const _
  have h2 : Integrable (fun x : ℝ ↦ (2 * a * b) * x) (ProbabilityTheory.gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 2).integrable (by norm_num)).const_mul _
  have h3 : Integrable (fun x : ℝ ↦ b ^ 2 * x ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq.const_mul _
  have h12 : Integrable (fun x : ℝ ↦ a ^ 2 + (2 * a * b) * x)
      (ProbabilityTheory.gaussianReal 0 1) :=
    h1.add h2
  have hexp : (fun x : ℝ ↦ (a + b * x) ^ 2) =
      (fun x : ℝ ↦ (a ^ 2 + (2 * a * b) * x) + b ^ 2 * x ^ 2) := by
    ext x; ring
  rw [hexp, integral_add h12 h3, integral_add h1 h2, integral_const,
    integral_const_mul, integral_const_mul, integral_id_gaussianReal, integral_sq_gaussianReal_std]
  simp

theorem integrable_affine_sq_gaussianReal_std (a b : ℝ) :
    Integrable (fun x : ℝ ↦ (a + b * x) ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
  have h1 : Integrable (fun _ : ℝ ↦ a ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    integrable_const _
  have h2 : Integrable (fun x : ℝ ↦ (2 * a * b) * x) (ProbabilityTheory.gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 2).integrable (by norm_num)).const_mul _
  have h3 : Integrable (fun x : ℝ ↦ b ^ 2 * x ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq.const_mul _
  refine ((h1.add h2).add h3).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply]; ring

end GaussianMoments

/-! ### Example 3.1: Karhunen–Loève Gaussian Functional Covariates -/

section GaussianModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]

/-- Karhunen–Loève Gaussian functional covariate model (Example 3.1, eq. (3.5)):
$X_1 = y + \sum_{j=0}^\infty \lambda_j^{1/2} \eta_j \varphi_j$ with strictly positive summable
eigenvalues $(\lambda_j)_{j \in \mathbb{N}}$ and i.i.d. standard normal scores
$\eta_j \sim \mathcal{N}(0, 1)$. -/
structure GaussianCovariateData {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (φ : HilbertBasis ℕ ℝ H) where
  /-- Deterministic mean element $y \in H$. -/
  y : H
  /-- Principal component variances $(\lambda_j)_{j \in \mathbb{N}}$. -/
  lam : ℕ → ℝ
  /-- Each principal component variance is strictly positive. -/
  lam_pos : ∀ j, 0 < lam j
  /-- Trace-class condition $\sum_{j=0}^\infty \lambda_j < \infty$. -/
  lam_summable : Summable lam
  /-- Independent standard normal score sequence $(\eta_j)_{j \in \mathbb{N}}$. -/
  eta : ℕ → Ω → ℝ
  /-- Measurability of each coordinate score $\eta_j$. -/
  eta_measurable : ∀ j, Measurable (eta j)
  /-- Each score $\eta_j$ has standard normal law $\mathcal{N}(0, 1)$. -/
  eta_law : ∀ j, HasLaw (eta j) (ProbabilityTheory.gaussianReal 0 1) P
  /-- The score sequence $(\eta_j)_{j \in \mathbb{N}}$ is mutually independent. -/
  eta_indep : iIndepFun eta P
  /-- The functional covariate random element $X_1 : \Omega \to H$. -/
  X₁ : Ω → H
  /-- Measurability of the functional covariate $X_1 : \Omega \to H$. -/
  measurable_X₁ : Measurable X₁
  /-- Karhunen–Loève coordinate identity
  $\langle X_1(\omega) - y, \varphi_j \rangle = \lambda_j^{1/2} \eta_j(\omega)$. -/
  coord_eq : ∀ ω j, ⟪X₁ ω - y, φ j⟫_ℝ = Real.sqrt (lam j) * eta j ω

/-- Centered basis coordinate expansion
$\langle X_1(\omega) - x, \varphi_j \rangle = \langle y - x, \varphi_j \rangle +
\lambda_j^{1/2} \eta_j(\omega)$. -/
theorem GaussianCovariateData.coord_sub_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (ω : Ω) (j : ℕ) :
    ⟪G.X₁ ω - x, φ j⟫_ℝ = ⟪G.y - x, φ j⟫_ℝ + Real.sqrt (G.lam j) * G.eta j ω := by
  have hsplit : G.X₁ ω - x = (G.y - x) + (G.X₁ ω - G.y) := by abel
  rw [hsplit, inner_add_left, G.coord_eq]

/-- Parseval expansion for the squared distance $\|X_1(\omega) - x\|^2$. -/
theorem GaussianCovariateData.norm_sq_sub_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (ω : Ω) :
    ‖G.X₁ ω - x‖ ^ 2 =
      ∑' j : ℕ, (⟪G.y - x, φ j⟫_ℝ + Real.sqrt (G.lam j) * G.eta j ω) ^ 2 := by
  have hparseval := φ.tsum_inner_mul_inner (G.X₁ ω - x) (G.X₁ ω - x)
  rw [← real_inner_self_eq_norm_sq, ← hparseval]
  refine tsum_congr fun j ↦ ?_
  rw [real_inner_comm (G.X₁ ω - x) (φ j), ← sq, G.coord_sub_eq]

/-- Summability of the squared basis coordinates of $X_1(\omega) - x$. -/
theorem GaussianCovariateData.summable_coord_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (ω : Ω) :
    Summable fun j : ℕ ↦ (⟪G.y - x, φ j⟫_ℝ + Real.sqrt (G.lam j) * G.eta j ω) ^ 2 := by
  have hs := (lp.memℓp (φ.repr (G.X₁ ω - x))).summable
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine hs.congr fun j ↦ ?_
  rw [φ.repr_apply_apply, real_inner_comm, G.coord_sub_eq]
  norm_num

/-- Squared centered coordinate $(\langle y - x, \varphi_j \rangle +
\lambda_j^{1/2} \eta_j)^2$. -/
def coordSqTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (j : ℕ) (ω : Ω) : ℝ :=
  (⟪G.y - x, φ j⟫_ℝ + Real.sqrt (G.lam j) * G.eta j ω) ^ 2

/-- Definitional unfolding of `coordSqTerm`. -/
theorem coordSqTerm_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (j : ℕ) (ω : Ω) :
    coordSqTerm G x j ω = (⟪G.y - x, φ j⟫_ℝ + Real.sqrt (G.lam j) * G.eta j ω) ^ 2 := by
  rfl

/-- Non-negativity of `coordSqTerm`. -/
theorem coordSqTerm_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (j : ℕ) (ω : Ω) :
    0 ≤ coordSqTerm G x j ω :=
  sq_nonneg _

theorem measurable_coordSqTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (j : ℕ) :
    Measurable (coordSqTerm G x j) :=
  (measurable_const.add (measurable_const.mul (G.eta_measurable j))).pow_const 2

theorem integrable_coordSqTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ)
    (x : H) (j : ℕ) :
    Integrable (coordSqTerm G x j) P := by
  have hmeas_f : Measurable fun u : ℝ ↦ (⟪G.y - x, φ j⟫_ℝ + Real.sqrt (G.lam j) * u) ^ 2 :=
    ((measurable_const.add (measurable_const.mul measurable_id)).pow_const 2)
  change Integrable ((fun u : ℝ ↦ (⟪G.y - x, φ j⟫_ℝ + Real.sqrt (G.lam j) * u) ^ 2) ∘ G.eta j) P
  rw [← integrable_map_measure hmeas_f.aestronglyMeasurable (G.eta_measurable j).aemeasurable,
    (G.eta_law j).map_eq]
  exact integrable_affine_sq_gaussianReal_std _ _

theorem integral_coordSqTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ)
    (x : H) (j : ℕ) :
    ∫ ω, coordSqTerm G x j ω ∂P = ⟪G.y - x, φ j⟫_ℝ ^ 2 + G.lam j := by
  have hmeas_f : Measurable fun u : ℝ ↦ (⟪G.y - x, φ j⟫_ℝ + Real.sqrt (G.lam j) * u) ^ 2 :=
    ((measurable_const.add (measurable_const.mul measurable_id)).pow_const 2)
  have hmap_int :
      ∫ ω, coordSqTerm G x j ω ∂P =
        ∫ u : ℝ, (⟪G.y - x, φ j⟫_ℝ + Real.sqrt (G.lam j) * u) ^ 2
          ∂(ProbabilityTheory.gaussianReal 0 1) := by
    rw [← (G.eta_law j).map_eq]
    exact (integral_map (G.eta_measurable j).aemeasurable hmeas_f.aestronglyMeasurable).symm
  rw [hmap_int, integral_affine_sq_gaussianReal_std, Real.sq_sqrt (G.lam_pos j).le]

/-- Tail sum $\sum_{m=0}^\infty \langle X_1 - x, \varphi_{J + m} \rangle^2$ after truncation
level $J$. -/
def tailAfterJ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (J : ℕ) (ω : Ω) : ℝ :=
  ∑' m : ℕ, (⟪G.y - x, φ (J + m)⟫_ℝ + Real.sqrt (G.lam (J + m)) * G.eta (J + m) ω) ^ 2

/-- Definitional unfolding of `tailAfterJ`. -/
theorem tailAfterJ_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (J : ℕ) (ω : Ω) :
    tailAfterJ G x J ω =
      ∑' m : ℕ, (⟪G.y - x, φ (J + m)⟫_ℝ + Real.sqrt (G.lam (J + m)) * G.eta (J + m) ω) ^ 2 := by
  rfl

/-- Non-negativity of `tailAfterJ`. -/
theorem tailAfterJ_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (J : ℕ) (ω : Ω) :
    0 ≤ tailAfterJ G x J ω :=
  tsum_nonneg fun _ ↦ sq_nonneg _

theorem measurable_tailAfterJ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (J : ℕ) :
    Measurable (tailAfterJ G x J) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N : ℕ ↦ fun ω : Ω ↦
      ∑ m ∈ Finset.range N,
        (⟪G.y - x, φ (J + m)⟫_ℝ + Real.sqrt (G.lam (J + m)) * G.eta (J + m) ω) ^ 2)
    (fun N ↦ Finset.measurable_sum _ fun m _ ↦
      ((measurable_const.add (measurable_const.mul (G.eta_measurable (J + m)))).pow_const 2))
    ?_
  rw [tendsto_pi_nhds]
  intro ω
  exact ((G.summable_coord_sq x ω).comp_injective (add_right_injective J)).hasSum.tendsto_sum_nat

end GaussianModel

/-! ### Non-Vacuous Realization on $L^2([0, 1])$ -/

section ConcreteL2Instance

private def gaussianSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1

private def l2CoeffSet (lam : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {ω : ℕ → ℝ | (∑' j : ℕ, ENNReal.ofReal ((Real.sqrt (lam j) * ω j) ^ 2)) < ∞}

private theorem measurableSet_l2CoeffSet (lam : ℕ → ℝ) : MeasurableSet (l2CoeffSet lam) :=
  measurableSet_lt (Measurable.tsum fun j ↦
    ((measurable_const.mul (measurable_pi_apply j)).pow_const 2).ennreal_ofReal) measurable_const

private theorem gaussianSeqMeasure_l2CoeffSet_compl {lam : ℕ → ℝ}
    (hpos : ∀ j, 0 < lam j) (hsumm : Summable lam) :
    gaussianSeqMeasure (l2CoeffSet lam)ᶜ = 0 := by
  have hterm_meas : ∀ j : ℕ,
      Measurable fun ω : ℕ → ℝ ↦ ENNReal.ofReal ((Real.sqrt (lam j) * ω j) ^ 2) :=
    fun j ↦ ((measurable_const.mul (measurable_pi_apply j)).pow_const 2).ennreal_ofReal
  have hint_term : ∀ j : ℕ,
      ∫⁻ ω : ℕ → ℝ, ENNReal.ofReal ((Real.sqrt (lam j) * ω j) ^ 2) ∂gaussianSeqMeasure =
        ENNReal.ofReal (lam j) := by
    intro j
    have hmap_eval : gaussianSeqMeasure.map (fun ω : ℕ → ℝ ↦ ω j) =
        ProbabilityTheory.gaussianReal 0 1 :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1) j
    have hmeas : Measurable fun x : ℝ ↦ (0 + Real.sqrt (lam j) * x) ^ 2 :=
      ((measurable_const.add (measurable_const.mul measurable_id)).pow_const 2)
    have hlint := lintegral_map (μ := gaussianSeqMeasure)
      hmeas.ennreal_ofReal (measurable_pi_apply j)
    rw [hmap_eval] at hlint
    rw [show (∫⁻ ω : ℕ → ℝ, ENNReal.ofReal ((Real.sqrt (lam j) * ω j) ^ 2) ∂gaussianSeqMeasure) =
      ∫⁻ ω : ℕ → ℝ, ENNReal.ofReal ((0 + Real.sqrt (lam j) * ω j) ^ 2) ∂gaussianSeqMeasure
      from by simp, ← hlint,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_affine_sq_gaussianReal_std 0 _)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      integral_affine_sq_gaussianReal_std, zero_pow two_ne_zero, zero_add,
      Real.sq_sqrt (hpos j).le]
  have htsum_lt :
      (∫⁻ ω : ℕ → ℝ, ∑' j : ℕ, ENNReal.ofReal ((Real.sqrt (lam j) * ω j) ^ 2)
        ∂gaussianSeqMeasure) < ∞ := by
    rw [lintegral_tsum fun j ↦ (hterm_meas j).aemeasurable]
    simp_rw [hint_term]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (hpos j).le) hsumm]
    exact ENNReal.ofReal_lt_top
  have hae := ae_lt_top' (AEMeasurable.tsum fun j ↦ (hterm_meas j).aemeasurable) htsum_lt.ne
  rw [ae_iff] at hae
  exact measure_mono_null (fun ω hω ↦ hω) hae

private def l2CoeffElem {lam : ℕ → ℝ} (ω : l2CoeffSet lam) : ℓ²(ℕ, ℝ) :=
  ⟨fun j ↦ Real.sqrt (lam j) * ω.1 j, by
    refine memℓp_gen ?_
    have hsum : Summable fun j : ℕ ↦ (Real.sqrt (lam j) * ω.1 j) ^ 2 := by
      refine summable_of_sum_le
        (c := (∑' j : ℕ, ENNReal.ofReal ((Real.sqrt (lam j) * ω.1 j) ^ 2)).toReal)
        (fun j ↦ sq_nonneg _) fun s ↦ ?_
      have hle : ∑ j ∈ s, ENNReal.ofReal ((Real.sqrt (lam j) * ω.1 j) ^ 2) ≤
          ∑' j : ℕ, ENNReal.ofReal ((Real.sqrt (lam j) * ω.1 j) ^ 2) := sum_le_tsum s
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sq_nonneg _)] at hle
      exact (ENNReal.ofReal_le_iff_le_toReal ω.2.ne).mp hle
    simpa [Real.norm_eq_abs, abs_mul, mul_pow, sq_abs] using hsum⟩

/-- Construct a concrete `GaussianCovariateData` on `L2UnitInterval` ($L^2([0, 1])$) with basis
`l2UnitIntervalBasis`, mean `y`, and strictly positive summable eigenvalues `lam`. -/
def mkL2GaussianCovariate (y : L2UnitInterval) {lam : ℕ → ℝ}
    (hpos : ∀ j, 0 < lam j) (hsumm : Summable lam) :
    Σ' (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P),
      GaussianCovariateData P l2UnitIntervalBasis := by
  let emb : MeasurableEmbedding ((↑) : l2CoeffSet lam → ℕ → ℝ) :=
    MeasurableEmbedding.subtype_coe (measurableSet_l2CoeffSet lam)
  let P : Measure (l2CoeffSet lam) := gaussianSeqMeasure.comap Subtype.val
  have hcompl := gaussianSeqMeasure_l2CoeffSet_compl hpos hsumm
  have hmap : P.map Subtype.val = gaussianSeqMeasure := by
    rw [emb.map_comap, Subtype.range_val]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl)
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have h1 : (P.map Subtype.val) (range (Subtype.val : l2CoeffSet lam → ℕ → ℝ)) = P univ := by
      rw [emb.map_apply, preimage_range]
    rw [← h1, hmap, Subtype.range_val, ← Measure.restrict_apply_univ,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl)]
    dsimp only [gaussianSeqMeasure]; exact measure_univ
  let X₁ : l2CoeffSet lam → L2UnitInterval := fun ω ↦
    y + l2UnitIntervalBasis.repr.symm (l2CoeffElem ω)
  have hmeas_X₁ : Measurable X₁ := by
    refine measurable_of_tendsto_metrizable
      (f := fun N : ℕ ↦ fun ω : l2CoeffSet lam ↦
        y + ∑ j ∈ Finset.range N, (Real.sqrt (lam j) * ω.1 j) • l2UnitIntervalBasis j)
      (fun N ↦ measurable_const.add (Finset.measurable_sum _ fun j _ ↦
        (measurable_const.mul ((measurable_pi_apply j).comp measurable_subtype_coe)).smul_const _))
      ?_
    rw [tendsto_pi_nhds]
    intro ω
    exact Tendsto.const_add y (l2UnitIntervalBasis.hasSum_repr_symm (l2CoeffElem ω)).tendsto_sum_nat
  have hmarg : ∀ j : ℕ, P.map (fun ω : l2CoeffSet lam ↦ ω.1 j) =
      ProbabilityTheory.gaussianReal 0 1 := by
    intro j
    have hcomp : (fun ω : l2CoeffSet lam ↦ ω.1 j) = (fun f : ℕ → ℝ ↦ f j) ∘ Subtype.val := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply j) measurable_subtype_coe, hmap]
    exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1) j
  refine ⟨l2CoeffSet lam, inferInstance, P, hprob, {
    y := y
    lam := lam
    lam_pos := hpos
    lam_summable := hsumm
    eta := fun j ω ↦ ω.1 j
    eta_measurable := fun j ↦ (measurable_pi_apply j).comp measurable_subtype_coe
    eta_law := fun j ↦ ⟨((measurable_pi_apply j).comp measurable_subtype_coe).aemeasurable, hmarg j⟩
    eta_indep := by
      have hmap_pi : P.map (fun ω : l2CoeffSet lam ↦ fun j : ℕ ↦ ω.1 j) =
          Measure.infinitePi fun j : ℕ ↦ P.map (fun ω : l2CoeffSet lam ↦ ω.1 j) := by
        have hfun : (fun ω : l2CoeffSet lam ↦ fun j : ℕ ↦ ω.1 j) = Subtype.val := rfl
        rw [hfun, hmap]; simp_rw [hmarg]; rfl
      exact (iIndepFun_iff_map_fun_eq_infinitePi_map (P := P) fun j ↦
        (measurable_pi_apply j).comp measurable_subtype_coe).mpr hmap_pi
    X₁ := X₁
    measurable_X₁ := hmeas_X₁
    coord_eq := fun ω j ↦ by
      simp only [X₁, add_sub_cancel_left, real_inner_comm (l2UnitIntervalBasis j)]
      rw [← l2UnitIntervalBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      rfl
  }⟩

/-- Mean vector of `mkL2GaussianCovariate` equals `y`. -/
@[simp]
theorem mkL2GaussianCovariate_y (y : L2UnitInterval) {lam : ℕ → ℝ}
    (hpos : ∀ j, 0 < lam j) (hsumm : Summable lam) :
    let d := mkL2GaussianCovariate y hpos hsumm
    @GaussianCovariateData.y L2UnitInterval _ _ _ d.fst d.snd.fst d.snd.snd.fst l2UnitIntervalBasis
      d.snd.snd.snd.snd = y := by
  rfl

/-- Eigenvalue sequence of `mkL2GaussianCovariate` equals `lam`. -/
@[simp]
theorem mkL2GaussianCovariate_lam (y : L2UnitInterval) {lam : ℕ → ℝ}
    (hpos : ∀ j, 0 < lam j) (hsumm : Summable lam) :
    let d := mkL2GaussianCovariate y hpos hsumm
    @GaussianCovariateData.lam L2UnitInterval _ _ _ d.fst d.snd.fst d.snd.snd.fst
      l2UnitIntervalBasis d.snd.snd.snd.snd = lam := by
  rfl

private def geomLam (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (j + 1)

private theorem geomLam_pos (j : ℕ) : 0 < geomLam j := by
  unfold geomLam; positivity

private theorem geomLam_summable : Summable geomLam := by
  have hs : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact (hs.mul_left (1 / 2 : ℝ)).congr fun j ↦ by simp [geomLam, pow_succ, mul_comm]

/-- Concrete non-vacuous realization of Example 3.1 on the infinite-dimensional Hilbert space
`L2UnitInterval` ($L^2([0, 1])$) with basis `l2UnitIntervalBasis` and geometric eigenvalue decay
$\lambda_j = 2^{-(j+1)}$. -/
theorem exists_gaussianFunctionalCovariate_l2UnitInterval (y : L2UnitInterval) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P),
      Nonempty (GaussianCovariateData P l2UnitIntervalBasis) := by
  rcases mkL2GaussianCovariate y geomLam_pos geomLam_summable with ⟨Ω, mΩ, P, hprob, G⟩
  exact ⟨Ω, mΩ, P, hprob, ⟨G⟩⟩

end ConcreteL2Instance

/-! ### Covariance-Weighted Euclidean Norm -/

section WeightedNorm

/-- Covariance-weighted Euclidean norm $\|v\|_\lambda = |\Lambda^{-1/2} v|$ on $\mathbb{R}^J$
(Proposition 3.1). -/
def gaussianWeightedNorm {J : ℕ} (lam : ℕ → ℝ) : EuclideanSpace ℝ (Fin J) → ℝ :=
  weightedCoordNorm fun l ↦ (Real.sqrt (lam l.val))⁻¹

/-- Definitional unfolding of `gaussianWeightedNorm`. -/
theorem gaussianWeightedNorm_def (J : ℕ) (lam : ℕ → ℝ) :
    gaussianWeightedNorm (J := J) lam =
      weightedCoordNorm fun l : Fin J ↦ (Real.sqrt (lam l.val))⁻¹ := by
  rfl

/-- Evaluation of `gaussianWeightedNorm` at `v`. -/
@[simp]
theorem gaussianWeightedNorm_apply {J : ℕ} (lam : ℕ → ℝ) (v : EuclideanSpace ℝ (Fin J)) :
    gaussianWeightedNorm lam v = weightedCoordNorm (fun l ↦ (Real.sqrt (lam l.val))⁻¹) v := by
  rfl

end WeightedNorm

end Papers.arxiv_2504_05819
