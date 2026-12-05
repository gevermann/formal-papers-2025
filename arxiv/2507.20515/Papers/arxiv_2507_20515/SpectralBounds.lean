module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxin Liu, Yisheng Song, "An Image Noise
   Level Estimation Based on Tensor T-Product", arXiv:2507.20515,
   https://arxiv.org/abs/2507.20515. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2507_20515.TProductTensor
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf

import PaperLib.Analysis.Matrix.AscendingWeyl
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Assumption 1, Theorem 2 Refutation, Sample-Moment Proof, and Gamma Chebyshev Bounds

Formalization of Assumption 1 (`\ref{M3}`), Theorem 2 (`\ref{M9}`), Eqs. `\ref{M10}`–`\ref{M22}`,
and Eq. `\ref{M23}` of Hanxin Liu and Yisheng Song, *An Image Noise Level Estimation Based on Tensor
T-Product* (`arXiv:2507.20515`, `20250728-T-Product.tex`):

1. **Gamma Assumption 1 model and parameter audit**: `assumption1GammaMeasure s σ` using rate
   `(s - 1) / (2 * σ^2)` and shape `(s - 1) / 2`, proving exact expectation `σ^2`, exact variance
   `2 * σ^4 / (s - 1)`, a counterexample `assumption1_scale_vs_rate_counterexample` showing that
   treating `(s - 1) / (2 * σ^2)` literally as a scale parameter breaks both moments, and joint
   non-vacuity `gammaAssumption1Model_nonvacuous` of the symmetric PSD block-diagonal Gamma
   eigenvalue model `gammaCovTensor`.
2. **Disproof of literal deterministic Theorem 2**: `theorem2_literal_disproof` proves under all
   standing assumptions (`2 ≤ s`, `0 < σ`, `1 ≤ n ≤ 3 * m`, and any `r : ℕ`, inferring `1 ≤ m`) on
   the genuine Gamma covariance model that with positive `assumption1GammaMeasure`-probability no
   vector `θ` with `∑ i, θ i = 1` satisfies `[σ^2 - √(2r)σ^2/√(s-1), σ^2 + √(2r)σ^2/√(s-1)]`,
   and exhibits a concrete positive-density realization where it fails.
3. **Deterministic sample-moment Cauchy–Schwarz theorem (Eqs. `\ref{M10}`–`\ref{M22}`)**:
   exact algebraic identities and Cauchy–Schwarz bounds (`abs_sum_weight_mean_sub_le`,
   `sum_sq_mean_sub_eq`, `abs_eigenvalue_sub_mean_le`), full block-diagonal convex-combination
   theorem `theorem2_deterministic_sample_moment` under empirical sample-mean/variance conditions,
   and a non-diagonal `2 × 2` three-slice tensor witness `sampleMoment_nonvacuous`.
4. **Probabilistic Gamma L¹, L², and Chebyshev repairs**: `theorem2_gamma_expectation_eq`,
   `theorem2_gamma_variance_le`, `theorem2_gamma_l1_error_le`, `theorem2_gamma_chebyshev`,
   `expected_sum_sq_dev_le` (repaired Eq. `\ref{M13}`), and `theta0_offset_of_abs_sub_le` /
   `theta0_offset_on_chebyshev_event` (repaired Eq. `\ref{M23}`).

## Source correspondence

- `20250728-T-Product.tex:126-130`, Assumption 1:
  `assumption1GammaMeasure`, `assumption1GammaMeasure_isProbabilityMeasure`,
  `assumption1GammaMeasure_mean`, `assumption1GammaMeasure_variance`,
  `assumption1_scale_vs_rate_counterexample`, `gammaCovTensor`,
  `gammaAssumption1Model_nonvacuous`.
- `20250728-T-Product.tex:211-214`, Theorem 2:
  `theorem2_literal_disproof` (refutation of literal pointwise claim under Assumption 1);
  `theorem2_gamma_expectation_eq`, `theorem2_gamma_variance_le`, `theorem2_gamma_l1_error_le`,
  `theorem2_gamma_chebyshev`, `gammaMeasure_convex_chebyshev` (probabilistic repair).
- `20250728-T-Product.tex:215-321`, Eqs. `\ref{M10}`–`\ref{M22}`:
  `sum_centered_weight_mean_sub_eq_zero`, `abs_sum_weight_mean_sub_le`, `sum_sq_mean_sub_eq`,
  `abs_eigenvalue_sub_mean_le`, `theorem2_deterministic_sample_moment`, `sampleMoment_nonvacuous`,
  `expected_sum_sq_dev_le`.
- `20250728-T-Product.tex:323-328`, Eq. `\ref{M23}`:
  `theta0_offset_of_abs_sub_le`, `theta0_offset_on_chebyshev_event` (unconditional Eq. `\ref{M23}`
  omitted as strictly dependent on literal Theorem 2).

## Formalization Notes

- Assumption 1 (`20250728-T-Product.tex:126-130`) refers to `(s - 1) / (2 * σ^2)` as a scale
  parameter while stating expectation `σ^2` and variance `2 * σ^4 / (s - 1)`, which require
  `(s - 1) / (2 * σ^2)` to be the **rate** parameter (`assumption1_scale_vs_rate_counterexample`),
  and applies a univariate gamma distribution to matrix eigenvalues.
- Theorem 2 (`20250728-T-Product.tex:211-214`) is literally false as a pointwise/almost-sure
  statement under Gamma Assumption 1 (`theorem2_literal_disproof`): Eq. `\ref{M11}` conflates the
  random sample eigenvalue mean `λ̄^k` with `E[Σ] = σ^2`, Eq. `\ref{M12}` writes
  `D(Σ) = 2 * r * σ^4 / (s - 1)` while Eq. `\ref{M13}` sums `2 * σ^4 / (s - 1)` per eigenvalue
  and replaces the random sample sum of squares `∑ (λ_j^3)^2` by its expectation `∑ E[X^2]`
  without taking `E[·]` on the left-hand side (and omits squares on `σ^2` in line 251).
-/

public section

namespace Papers.arxiv_2507_20515

open scoped Matrix ComplexOrder
open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability

/-! ### 1. Gamma Assumption 1 Model, Moments, and Non-Vacuity -/

section Assumption1

/-- The univariate Gamma distribution `γ((s - 1) / 2, (s - 1) / (2 * σ^2))` with shape
`(s - 1) / 2` and **rate** `(s - 1) / (2 * σ^2)`. -/
@[expose] noncomputable def assumption1GammaMeasure (s : ℕ) (σ : ℝ) : Measure ℝ :=
  gammaMeasure (((s : ℝ) - 1) / 2) (((s : ℝ) - 1) / (2 * σ ^ 2))

/-- Definitional expansion of `assumption1GammaMeasure`. -/
theorem assumption1GammaMeasure_def (s : ℕ) (σ : ℝ) :
    assumption1GammaMeasure s σ =
      gammaMeasure (((s : ℝ) - 1) / 2) (((s : ℝ) - 1) / (2 * σ ^ 2)) := rfl

private lemma assumption1_shape_pos {s : ℕ} (hs : 2 ≤ s) :
    0 < ((s : ℝ) - 1) / 2 := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  linarith

private lemma assumption1_rate_pos {s : ℕ} (hs : 2 ≤ s) {σ : ℝ} (hσ : 0 < σ) :
    0 < ((s : ℝ) - 1) / (2 * σ ^ 2) := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  positivity

/-- For `2 ≤ s` and `0 < σ`, `assumption1GammaMeasure s σ` is a probability measure. -/
theorem assumption1GammaMeasure_isProbabilityMeasure {s : ℕ} (hs : 2 ≤ s) {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (assumption1GammaMeasure s σ) :=
  isProbabilityMeasure_gammaMeasure (assumption1_shape_pos hs) (assumption1_rate_pos hs hσ)

/-- Under `assumption1GammaMeasure s σ`, the expectation is `σ ^ 2`. -/
theorem assumption1GammaMeasure_mean {s : ℕ} (hs : 2 ≤ s) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, x ∂(assumption1GammaMeasure s σ) = σ ^ 2 := by
  rw [assumption1GammaMeasure_def,
    integral_id_gammaMeasure (assumption1_shape_pos hs) (assumption1_rate_pos hs hσ)]
  have hs1 : ((s : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  field_simp [hs1, hσ.ne']

/-- Under `assumption1GammaMeasure s σ`, the variance is `2 * σ ^ 4 / (s - 1)`. -/
theorem assumption1GammaMeasure_variance {s : ℕ} (hs : 2 ≤ s) {σ : ℝ} (hσ : 0 < σ) :
    variance id (assumption1GammaMeasure s σ) = 2 * σ ^ 4 / ((s : ℝ) - 1) := by
  rw [assumption1GammaMeasure_def,
    variance_id_gammaMeasure (assumption1_shape_pos hs) (assumption1_rate_pos hs hσ)]
  have hs1 : ((s : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  field_simp [hs1, hσ.ne']

/-- `id` belongs to `L^2` of `assumption1GammaMeasure s σ`. -/
theorem assumption1GammaMeasure_memLp {s : ℕ} (hs : 2 ≤ s) {σ : ℝ} (hσ : 0 < σ) :
    MemLp id 2 (assumption1GammaMeasure s σ) :=
  memLp_id_gammaMeasure (assumption1_shape_pos hs) (assumption1_rate_pos hs hσ)

/-- Scale-vs-rate discrepancy counterexample: if `(s - 1) / (2 * σ^2)` is literally treated as
the **scale** parameter (i.e., rate `(2 * σ^2) / (s - 1)`) at `s = 5, σ = 1`, neither the mean
equals `σ^2` nor the variance equals `2 * σ^4 / (s - 1)`. -/
theorem assumption1_scale_vs_rate_counterexample :
    let s : ℕ := 5
    let σ : ℝ := 1
    let shape : ℝ := ((s : ℝ) - 1) / 2
    let rateFromScale : ℝ := 1 / (((s : ℝ) - 1) / (2 * σ ^ 2))
    ∫ x, x ∂(gammaMeasure shape rateFromScale) ≠ σ ^ 2 ∧
      variance id (gammaMeasure shape rateFromScale) ≠ 2 * σ ^ 4 / ((s : ℝ) - 1) := by
  dsimp only
  push_cast
  have ha : (0 : ℝ) < ((5 : ℝ) - 1) / 2 := by norm_num
  have hr : (0 : ℝ) < 1 / (((5 : ℝ) - 1) / (2 * (1 : ℝ) ^ 2)) := by norm_num
  rw [integral_id_gammaMeasure ha hr, variance_id_gammaMeasure ha hr]
  norm_num

/-- Random three-slice covariance tensor `ℬ(ω)` with diagonal isotropic slices `max ω 0 • 1`. -/
@[expose] def gammaCovTensor (m : ℕ) (ω : ℝ) : Fin 3 → Matrix (Fin m) (Fin m) ℝ :=
  fun _ ↦ max ω 0 • (1 : Matrix (Fin m) (Fin m) ℝ)

/-- Definitional expansion of `gammaCovTensor`. -/
theorem gammaCovTensor_def (m : ℕ) (ω : ℝ) :
    gammaCovTensor m ω = fun _ ↦ max ω 0 • (1 : Matrix (Fin m) (Fin m) ℝ) := rfl

/-- Each slice of `gammaCovTensor m ω` is Hermitian. -/
theorem gammaCovTensor_isHermitian (m : ℕ) (ω : ℝ) (j : Fin 3) :
    (gammaCovTensor m ω j).IsHermitian :=
  (isHermitian_one (n := Fin m) (α := ℝ)).smul_real (max ω 0)

/-- Each slice of `gammaCovTensor m ω` is positive semidefinite. -/
theorem gammaCovTensor_posSemidef (m : ℕ) (ω : ℝ) (j : Fin 3) :
    (gammaCovTensor m ω j).PosSemidef :=
  Matrix.PosSemidef.one.smul (le_max_right ω 0)

private lemma bdiagCov_gammaCovTensor_eq (m : ℕ) (ω : ℝ) :
    bdiagCov (gammaCovTensor m ω) =
      max ω 0 • (1 : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℝ) := by
  rw [bdiagCov_def]
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Matrix.blockDiagonal_apply_eq, shiftedCovUnfold_def, Matrix.tFold_tUnfold,
      tMul_shiftIdentity2, gammaCovTensor_def]
    by_cases hi : i₁ = i₂ <;> simp [hi]
  · rw [Matrix.blockDiagonal_apply_ne _ _ _ hk]
    have hne : (i₁, k₁) ≠ (i₂, k₂) := fun h ↦ hk (Prod.mk.inj h).2
    simp [hne]

/-- Every eigenvalue of `bdiagCov (gammaCovTensor m ω)` equals `max ω 0`. -/
theorem bdiagCov_gammaCovTensor_eigenvaluesInc (m : ℕ) (ω : ℝ)
    (hBD : (bdiagCov (gammaCovTensor m ω)).IsHermitian)
    (k : Fin (Fintype.card (Fin m × Fin 3))) :
    hBD.eigenvaluesInc k = max ω 0 := by
  have heq := bdiagCov_gammaCovTensor_eq m ω
  have hS : (max ω 0 • (1 : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℝ)).IsHermitian :=
    (isHermitian_one (n := Fin m × Fin 3) (α := ℝ)).smul_real (max ω 0)
  rw [IsHermitian.eigenvaluesInc_congr heq hBD hS]
  exact IsHermitian.eigenvaluesInc_smul_one_real (max ω 0) hS k

/-- Joint non-vacuity of the Gamma block-diagonal covariance model: for every `s ≥ 2`, `σ > 0`,
and `m ≥ 1`, `Fin m × Fin 3` is nonempty, `μ := assumption1GammaMeasure s σ` is a probability
measure with mean `σ^2` and variance `2 * σ^4 / (s - 1)`, `bdiagCov (gammaCovTensor m ω)` is
everywhere Hermitian and PSD, and every ascending eigenvalue map `ω ↦ (hBD ω).eigenvaluesInc k`
has exact pushforward law `μ`. -/
theorem gammaAssumption1Model_nonvacuous {s : ℕ} (hs : 2 ≤ s) {σ : ℝ} (hσ : 0 < σ)
    {m : ℕ} (hm : 1 ≤ m) :
    let μ := assumption1GammaMeasure s σ
    0 < Fintype.card (Fin m × Fin 3) ∧
      IsProbabilityMeasure μ ∧
      ∫ x, x ∂μ = σ ^ 2 ∧
      variance id μ = 2 * σ ^ 4 / ((s : ℝ) - 1) ∧
      (∀ ω, (bdiagCov (gammaCovTensor m ω)).IsHermitian ∧
        (bdiagCov (gammaCovTensor m ω)).PosSemidef) ∧
      ∀ k : Fin (Fintype.card (Fin m × Fin 3)),
        Measure.map (fun ω ↦ (bdiagCov_isHermitian (gammaCovTensor_isHermitian m ω)).eigenvaluesInc
          k) μ = μ := by
  let μ := assumption1GammaMeasure s σ
  have hCard : 0 < Fintype.card (Fin m × Fin 3) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have hProb : IsProbabilityMeasure μ := assumption1GammaMeasure_isProbabilityMeasure hs hσ
  have hMean : ∫ x, x ∂μ = σ ^ 2 := assumption1GammaMeasure_mean hs hσ
  have hVar : variance id μ = 2 * σ ^ 4 / ((s : ℝ) - 1) := assumption1GammaMeasure_variance hs hσ
  have hMat : ∀ ω, (bdiagCov (gammaCovTensor m ω)).IsHermitian ∧
      (bdiagCov (gammaCovTensor m ω)).PosSemidef := fun ω ↦
    ⟨bdiagCov_isHermitian (gammaCovTensor_isHermitian m ω),
      bdiagCov_posSemidef_iff.mpr (gammaCovTensor_posSemidef m ω)⟩
  refine ⟨hCard, hProb, hMean, hVar, hMat, fun k ↦ ?_⟩
  have hfun : (fun ω ↦
      (bdiagCov_isHermitian (gammaCovTensor_isHermitian m ω)).eigenvaluesInc k) =
      fun ω ↦ max ω 0 := by
    funext ω
    exact bdiagCov_gammaCovTensor_eigenvaluesInc m ω _ k
  rw [hfun]
  have hae : (fun ω : ℝ ↦ max ω 0) =ᵐ[μ] id := by
    filter_upwards [ae_pos_gammaMeasure (((s : ℝ) - 1) / 2) (((s : ℝ) - 1) / (2 * σ ^ 2))] with ω hω
    exact max_eq_left hω.le
  rw [Measure.map_congr hae, Measure.map_id]

end Assumption1

/-! ### 2. Refutation of Literal Deterministic Theorem 2 -/

section LiteralDisproof

/-- **Disproof of literal deterministic spectral interval under the Gamma model**:
for ANY `2 ≤ s`, `0 < σ`, `1 ≤ n ≤ card (Fin m × Fin 3)` (implying `1 ≤ m` and inhabitation of
affine/convex weights `θ : Fin n → ℝ`), and ANY `r : ℕ`, on the genuine Gamma covariance model
`gammaCovTensor m ω` (where `bdiagCov` is everywhere Hermitian and PSD and every eigenvalue has
exact law `assumption1GammaMeasure s σ` with expectation `σ^2` and variance `2 * σ^4 / (s - 1)`),
the event where NO affine vector `θ : Fin n → ℝ` (`∑ i, θ i = 1`) satisfies the bound
`|∑ i, θ i * λ_i(ω) - σ^2| ≤ √(2 * r) * σ^2 / √(s - 1)` has strictly positive
`assumption1GammaMeasure`-probability, and a concrete positive realization fails. -/
theorem theorem2_literal_disproof {s : ℕ} (hs : 2 ≤ s) {σ : ℝ} (hσ : 0 < σ)
    {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ Fintype.card (Fin m × Fin 3)) (r : ℕ) :
    let μ := assumption1GammaMeasure s σ
    let bound := Real.sqrt (2 * (r : ℝ)) * σ ^ 2 / Real.sqrt ((s : ℝ) - 1)
    let bad : Set ℝ := {ω : ℝ | ∀ θ : Fin n → ℝ, ∑ i, θ i = 1 →
      ¬ (σ ^ 2 - bound ≤
          ∑ i : Fin n, θ i *
            (bdiagCov_isHermitian (gammaCovTensor_isHermitian m ω)).eigenvaluesInc
              (Fin.castLE hnm i) ∧
        ∑ i : Fin n, θ i *
            (bdiagCov_isHermitian (gammaCovTensor_isHermitian m ω)).eigenvaluesInc
              (Fin.castLE hnm i) ≤
          σ ^ 2 + bound)}
    (1 ≤ m ∧ ∃ θ : Fin n → ℝ, (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1) ∧
      0 < μ.real bad ∧ ∃ ω ∈ bad, 0 < ω := by
  let μ := assumption1GammaMeasure s σ
  let bound := Real.sqrt (2 * (r : ℝ)) * σ ^ 2 / Real.sqrt ((s : ℝ) - 1)
  have _ : IsProbabilityMeasure μ := assumption1GammaMeasure_isProbabilityMeasure hs hσ
  have ha : 0 < ((s : ℝ) - 1) / 2 := assumption1_shape_pos hs
  have hr : 0 < ((s : ℝ) - 1) / (2 * σ ^ 2) := assumption1_rate_pos hs hσ
  have hm_pos : 1 ≤ m := by
    have hcard : 1 ≤ Fintype.card (Fin m × Fin 3) := hn.trans hnm
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard
    omega
  have hex_theta : ∃ θ : Fin n → ℝ, (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 := by
    let θ₀ : Fin n → ℝ := fun i ↦ if i.val = 0 then 1 else 0
    refine ⟨θ₀, fun i ↦ by dsimp only [θ₀]; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [θ₀]
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [θ₀, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hsub : Set.Ioi (σ ^ 2 + bound) ⊆ {ω : ℝ | ∀ θ : Fin n → ℝ, ∑ i, θ i = 1 →
      ¬ (σ ^ 2 - bound ≤
          ∑ i : Fin n, θ i *
            (bdiagCov_isHermitian (gammaCovTensor_isHermitian m ω)).eigenvaluesInc
              (Fin.castLE hnm i) ∧
        ∑ i : Fin n, θ i *
            (bdiagCov_isHermitian (gammaCovTensor_isHermitian m ω)).eigenvaluesInc
              (Fin.castLE hnm i) ≤
          σ ^ 2 + bound)} := by
    intro ω hω θ hθ ⟨_, hupper⟩
    have hω_gt : σ ^ 2 + bound < ω := hω
    have hbound_nn : 0 ≤ bound := by positivity
    have hω_pos : 0 < ω := by linarith [sq_nonneg σ]
    have hsum : ∑ i : Fin n, θ i *
        (bdiagCov_isHermitian (gammaCovTensor_isHermitian m ω)).eigenvaluesInc
          (Fin.castLE hnm i) = ω := by
      calc ∑ i : Fin n, θ i *
          (bdiagCov_isHermitian (gammaCovTensor_isHermitian m ω)).eigenvaluesInc
            (Fin.castLE hnm i)
          = ∑ i : Fin n, θ i * max ω 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [bdiagCov_gammaCovTensor_eigenvaluesInc]
        _ = (∑ i : Fin n, θ i) * max ω 0 := by rw [← Finset.sum_mul]
        _ = 1 * ω := by rw [hθ, max_eq_left hω_pos.le]
        _ = ω := one_mul ω
    linarith
  have hIoi_pos : 0 < μ.real (Set.Ioi (σ ^ 2 + bound)) := by
    dsimp only [μ]
    rw [assumption1GammaMeasure_def, measureReal_Ioi_gammaMeasure ha hr (σ ^ 2 + bound), sub_pos]
    rw [← cdf_gammaMeasure_eq ha hr (σ ^ 2 + bound)]
    exact cdf_gammaMeasure_lt_one ha hr (σ ^ 2 + bound)
  have hbad_pos : 0 < μ.real {ω : ℝ | ∀ θ : Fin n → ℝ, ∑ i, θ i = 1 →
      ¬ (σ ^ 2 - bound ≤
          ∑ i : Fin n, θ i *
            (bdiagCov_isHermitian (gammaCovTensor_isHermitian m ω)).eigenvaluesInc
              (Fin.castLE hnm i) ∧
        ∑ i : Fin n, θ i *
            (bdiagCov_isHermitian (gammaCovTensor_isHermitian m ω)).eigenvaluesInc
              (Fin.castLE hnm i) ≤
          σ ^ 2 + bound)} :=
    hIoi_pos.trans_le (measureReal_mono hsub)
  have hω_wit : σ ^ 2 + bound + 1 ∈ Set.Ioi (σ ^ 2 + bound) := by
    simp only [Set.mem_Ioi]; linarith
  have hω_pos : 0 < σ ^ 2 + bound + 1 := by
    have hbound_nn : 0 ≤ bound := by positivity
    linarith [sq_nonneg σ]
  exact ⟨⟨hm_pos, hex_theta⟩, hbad_pos, σ ^ 2 + bound + 1, hsub hω_wit, hω_pos⟩

end LiteralDisproof

/-! ### 3. Deterministic Sample-Moment Cauchy–Schwarz Proof (Eqs. M10–M22) -/

section DeterministicSampleMoment

/-- Centered identity `∑ j, β̄ * (λ̄ - λ j) = 0` for any finite weight and eigenvalue vectors,
via `TauCeti.sum_sub_finiteMean`. -/
theorem sum_centered_weight_mean_sub_eq_zero {ι : Type*} [Fintype ι] (β lam : ι → ℝ) :
    ∑ j : ι, TauCeti.finiteMean ℝ β * (TauCeti.finiteMean ℝ lam - lam j) = 0 := by
  rw [← Finset.mul_sum]
  have hzero : ∑ j : ι, (TauCeti.finiteMean ℝ lam - lam j) = 0 := by
    have h := TauCeti.sum_sub_finiteMean (R := ℝ) lam
    calc ∑ j : ι, (TauCeti.finiteMean ℝ lam - lam j)
        = -∑ j : ι, (lam j - TauCeti.finiteMean ℝ lam) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [h, neg_zero]
  rw [hzero, mul_zero]

/-- Cauchy–Schwarz centered deviation bound:
`|∑ j, β j * (λ̄ - λ j)| ≤ √((∑ j, (β j - β̄)^2) * (∑ j, (λ̄ - λ j)^2))`. -/
theorem abs_sum_weight_mean_sub_le {ι : Type*} [Fintype ι] (β lam : ι → ℝ) :
    |∑ j : ι, β j * (TauCeti.finiteMean ℝ lam - lam j)| ≤
      Real.sqrt ((∑ j : ι, (β j - TauCeti.finiteMean ℝ β) ^ 2) *
        (∑ j : ι, (TauCeti.finiteMean ℝ lam - lam j) ^ 2)) := by
  have hzero := sum_centered_weight_mean_sub_eq_zero β lam
  have hshift : ∑ j : ι, β j * (TauCeti.finiteMean ℝ lam - lam j) =
      ∑ j : ι, (β j - TauCeti.finiteMean ℝ β) * (TauCeti.finiteMean ℝ lam - lam j) := by
    calc ∑ j : ι, β j * (TauCeti.finiteMean ℝ lam - lam j)
        = (∑ j : ι, β j * (TauCeti.finiteMean ℝ lam - lam j)) -
            ∑ j : ι, TauCeti.finiteMean ℝ β * (TauCeti.finiteMean ℝ lam - lam j) := by
              rw [hzero, sub_zero]
      _ = ∑ j : ι, (β j - TauCeti.finiteMean ℝ β) * (TauCeti.finiteMean ℝ lam - lam j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hshift]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun j ↦ β j - TauCeti.finiteMean ℝ β) (fun j ↦ TauCeti.finiteMean ℝ lam - lam j)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

/-- Algebraic variance expansion `∑ j, (λ̄ - λ j)^2 = ∑ j, (λ j)^2 - card ι * λ̄^2`. -/
theorem sum_sq_mean_sub_eq {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    ∑ j : ι, (TauCeti.finiteMean ℝ lam - lam j) ^ 2 =
      (∑ j : ι, (lam j) ^ 2) - (Fintype.card ι : ℝ) * (TauCeti.finiteMean ℝ lam) ^ 2 := by
  have hsum : ∑ j : ι, lam j = (Fintype.card ι : ℝ) * TauCeti.finiteMean ℝ lam := by
    simpa [nsmul_eq_mul] using TauCeti.sum_eq_card_smul_finiteMean (R := ℝ) lam
  calc ∑ j : ι, (TauCeti.finiteMean ℝ lam - lam j) ^ 2
      = ∑ j : ι, ((TauCeti.finiteMean ℝ lam) ^ 2 -
          2 * TauCeti.finiteMean ℝ lam * lam j + (lam j) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ _j : ι, (TauCeti.finiteMean ℝ lam) ^ 2) -
          (∑ j : ι, 2 * TauCeti.finiteMean ℝ lam * lam j) + ∑ j : ι, (lam j) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (Fintype.card ι : ℝ) * (TauCeti.finiteMean ℝ lam) ^ 2 -
          2 * TauCeti.finiteMean ℝ lam * (∑ j : ι, lam j) + ∑ j : ι, (lam j) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    _ = (∑ j : ι, (lam j) ^ 2) - (Fintype.card ι : ℝ) * (TauCeti.finiteMean ℝ lam) ^ 2 := by
          rw [hsum]; ring

/-- Indicator-weight identity: for `β = (Pi.single j₀ 1 : ι → ℝ)`,
`∑ j, (β j - β̄)^2 = (card ι - 1) / card ι ≤ 1`. -/
private lemma sum_sq_single_sub_mean {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (j₀ : ι) :
    ∑ j : ι, ((Pi.single j₀ (1 : ℝ) : ι → ℝ) j -
        TauCeti.finiteMean ℝ (Pi.single j₀ (1 : ℝ) : ι → ℝ)) ^ 2 =
      ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum1 : ∑ j : ι, (Pi.single j₀ (1 : ℝ) : ι → ℝ) j = 1 := by simp
  have hmean : TauCeti.finiteMean ℝ (Pi.single j₀ (1 : ℝ) : ι → ℝ) = 1 / (Fintype.card ι : ℝ) := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, hsum1, smul_eq_mul, mul_one, one_div]
  rw [hmean]
  have hexp : ∑ j : ι, ((Pi.single j₀ (1 : ℝ) : ι → ℝ) j - 1 / (Fintype.card ι : ℝ)) ^ 2 =
      (∑ j : ι, ((Pi.single j₀ (1 : ℝ) : ι → ℝ) j) ^ 2) -
        2 * (1 / (Fintype.card ι : ℝ)) * (∑ j : ι, (Pi.single j₀ (1 : ℝ) : ι → ℝ) j) +
        ∑ _j : ι, (1 / (Fintype.card ι : ℝ)) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) rfl
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  have hsq : ∑ j : ι, ((Pi.single j₀ (1 : ℝ) : ι → ℝ) j) ^ 2 = 1 := by
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  rw [hsq, hsum1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]
  ring

/-- Single-eigenvalue deviation bound:
if `TauCeti.finiteMean ℝ lam = σ^2` and `∑ j, (σ^2 - lam j)^2 ≤ 2 * card ι * σ^4 / (s - 1)`
(`s ≥ 2`, `σ > 0`), then every `lam j₀` lies within `√(2 * card ι) * σ^2 / √(s - 1)` of `σ^2`. -/
theorem abs_eigenvalue_sub_mean_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (lam : ι → ℝ) {s : ℕ} (hs : 2 ≤ s) {σ : ℝ} (hσ : 0 < σ)
    (hmean : TauCeti.finiteMean ℝ lam = σ ^ 2)
    (hvar : ∑ j : ι, (TauCeti.finiteMean ℝ lam - lam j) ^ 2 ≤
      2 * (Fintype.card ι : ℝ) * σ ^ 4 / ((s : ℝ) - 1))
    (j₀ : ι) :
    |σ ^ 2 - lam j₀| ≤
      Real.sqrt (2 * (Fintype.card ι : ℝ)) * σ ^ 2 / Real.sqrt ((s : ℝ) - 1) := by
  classical
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hcs := abs_sum_weight_mean_sub_le (Pi.single j₀ (1 : ℝ) : ι → ℝ) lam
  have hlhs : ∑ j : ι, (Pi.single j₀ (1 : ℝ) : ι → ℝ) j * (TauCeti.finiteMean ℝ lam - lam j) =
      σ ^ 2 - lam j₀ := by
    rw [Finset.sum_eq_single j₀]
    · simp [hmean]
    · intro j _ hj; simp [hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  rw [hlhs, sum_sq_single_sub_mean] at hcs
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hfrac_le : ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) ≤ 1 := by
    rw [div_le_one hcard_pos]
    linarith
  have hsum_nn : 0 ≤ ∑ j : ι, (TauCeti.finiteMean ℝ lam - lam j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod_le :
      ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) *
          (∑ j : ι, (TauCeti.finiteMean ℝ lam - lam j) ^ 2) ≤
        2 * (Fintype.card ι : ℝ) * σ ^ 4 / ((s : ℝ) - 1) :=
    calc ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) *
            (∑ j : ι, (TauCeti.finiteMean ℝ lam - lam j) ^ 2)
        ≤ 1 * (∑ j : ι, (TauCeti.finiteMean ℝ lam - lam j) ^ 2) :=
            mul_le_mul_of_nonneg_right hfrac_le hsum_nn
      _ = ∑ j : ι, (TauCeti.finiteMean ℝ lam - lam j) ^ 2 := one_mul _
      _ ≤ 2 * (Fintype.card ι : ℝ) * σ ^ 4 / ((s : ℝ) - 1) := hvar
  have hsqrt : Real.sqrt (2 * (Fintype.card ι : ℝ) * σ ^ 4 / ((s : ℝ) - 1)) =
      Real.sqrt (2 * (Fintype.card ι : ℝ)) * σ ^ 2 / Real.sqrt ((s : ℝ) - 1) := by
    have h4 : σ ^ 4 = (σ ^ 2) ^ 2 := by ring
    rw [h4, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (sq_nonneg σ)]
  exact hcs.trans ((Real.sqrt_le_sqrt hprod_le).trans_eq hsqrt)

/-- Any convex combination of values in `[a, b]` lies in `[a, b]`. -/
theorem convex_combo_mem_Icc {ι : Type*} [Fintype ι] {θ μ : ι → ℝ}
    (hθ_nn : ∀ i, 0 ≤ θ i) (hθ_sum : ∑ i : ι, θ i = 1) {a b : ℝ}
    (hμ : ∀ i, a ≤ μ i ∧ μ i ≤ b) :
    a ≤ ∑ i : ι, θ i * μ i ∧ ∑ i : ι, θ i * μ i ≤ b := by
  constructor
  · calc a = ∑ i : ι, θ i * a := by rw [← Finset.sum_mul, hθ_sum, one_mul]
      _ ≤ ∑ i : ι, θ i * μ i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hμ i).1 (hθ_nn i)
  · calc ∑ i : ι, θ i * μ i
        ≤ ∑ i : ι, θ i * b :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hμ i).2 (hθ_nn i)
      _ = b := by rw [← Finset.sum_mul, hθ_sum, one_mul]

/-- **Deterministic sample-moment spectral interval**:
given a symmetric three-slice tensor `ℬ : Fin 3 → Matrix (Fin m) (Fin m) ℝ` (`1 ≤ m`) whose
slices satisfy empirical sample-mean/variance conditions
(`TauCeti.finiteMean ℝ (hℬ j).eigenvalues = σ^2` and
`∑ k, (σ^2 - (hℬ j).eigenvalues k)^2 ≤ 2 * m * σ^4 / (s - 1)` for `s ≥ 2`, `σ > 0`), every
eigenvalue of `bdiagCov ℬ` and every convex combination of any `n ≤ 3 * m` ascending eigenvalues
lies in `[σ^2 - √(2m)σ^2/√(s-1), σ^2 + √(2m)σ^2/√(s-1)]`. -/
theorem theorem2_deterministic_sample_moment {m s n : ℕ} (hm : 1 ≤ m) (hs : 2 ≤ s)
    {σ : ℝ} (hσ : 0 < σ) {ℬ : Fin 3 → Matrix (Fin m) (Fin m) ℝ}
    (hℬ : ∀ j, (ℬ j).IsHermitian)
    (hmean : ∀ j, TauCeti.finiteMean ℝ (hℬ j).eigenvalues = σ ^ 2)
    (hvar : ∀ j, ∑ k : Fin m,
        (TauCeti.finiteMean ℝ (hℬ j).eigenvalues - (hℬ j).eigenvalues k) ^ 2 ≤
      2 * (m : ℝ) * σ ^ 4 / ((s : ℝ) - 1))
    (hBD : (bdiagCov ℬ).IsHermitian) :
    let bound := Real.sqrt (2 * (m : ℝ)) * σ ^ 2 / Real.sqrt ((s : ℝ) - 1)
    (∀ idx : Fin m × Fin 3,
      σ ^ 2 - bound ≤ hBD.eigenvalues idx ∧ hBD.eigenvalues idx ≤ σ ^ 2 + bound) ∧
    (∀ (hn : n ≤ Fintype.card (Fin m × Fin 3)) (θ : Fin n → ℝ),
      (∀ i, 0 ≤ θ i) → ∑ i, θ i = 1 →
      σ ^ 2 - bound ≤ ∑ i : Fin n, θ i * hBD.eigenvaluesInc (Fin.castLE hn i) ∧
      ∑ i : Fin n, θ i * hBD.eigenvaluesInc (Fin.castLE hn i) ≤ σ ^ 2 + bound) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let bound := Real.sqrt (2 * (m : ℝ)) * σ ^ 2 / Real.sqrt ((s : ℝ) - 1)
  have hslice : ∀ j : Fin 3, ∀ k : Fin m, |σ ^ 2 - (hℬ j).eigenvalues k| ≤ bound := by
    intro j k
    have hvar' : ∑ k : Fin m,
        (TauCeti.finiteMean ℝ (hℬ j).eigenvalues - (hℬ j).eigenvalues k) ^ 2 ≤
        2 * (Fintype.card (Fin m) : ℝ) * σ ^ 4 / ((s : ℝ) - 1) := by
      simpa only [Fintype.card_fin] using hvar j
    simpa only [Fintype.card_fin] using
      abs_eigenvalue_sub_mean_le (hℬ j).eigenvalues hs hσ (hmean j) hvar' k
  have hrange : ∀ idx : Fin m × Fin 3, |σ ^ 2 - hBD.eigenvalues idx| ≤ bound := by
    intro idx
    have hmem : hBD.eigenvalues idx ∈ Set.range hBD.eigenvalues := ⟨idx, rfl⟩
    rw [bdiagCov_eigenvalues_range hℬ hBD] at hmem
    rcases hmem with (⟨k, hk⟩ | ⟨k, hk⟩) | ⟨k, hk⟩
    · rw [← hk]; exact hslice 2 k
    · rw [← hk]; exact hslice 0 k
    · rw [← hk]; exact hslice 1 k
  have hIcc : ∀ idx : Fin m × Fin 3,
      σ ^ 2 - bound ≤ hBD.eigenvalues idx ∧ hBD.eigenvalues idx ≤ σ ^ 2 + bound := by
    intro idx
    obtain ⟨h1, h2⟩ := abs_le.mp (hrange idx)
    exact ⟨by linarith, by linarith⟩
  refine ⟨hIcc, fun hn θ hθ_nn hθ_sum ↦ ?_⟩
  refine convex_combo_mem_Icc hθ_nn hθ_sum fun i ↦ ?_
  have h1 : hBD.eigenvaluesInc (Fin.castLE hn i) =
      hBD.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin _))
        (Fin.castLE hn i).rev) := by
    simp only [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  rw [h1]
  exact hIcc _

/-- Joint non-vacuity of `theorem2_deterministic_sample_moment` on a non-diagonal `2 × 2`
three-slice symmetric tensor (`m = 2`, `s = 5`, `σ = 1`, with actual slice eigenvalues `3 / 2`
and `1 / 2`). -/
theorem sampleMoment_nonvacuous :
    ∃ (ℬ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (hℬ : ∀ j, (ℬ j).IsHermitian),
      (∀ j, (ℬ j).PosSemidef) ∧
      (∀ j, (ℬ j).charpoly =
        (Polynomial.X - Polynomial.C (3 / 2)) * (Polynomial.X - Polynomial.C (1 / 2))) ∧
      (∀ j, TauCeti.finiteMean ℝ (hℬ j).eigenvalues = 1 ^ 2) ∧
      (∀ j, ∑ k : Fin 2,
          (TauCeti.finiteMean ℝ (hℬ j).eigenvalues - (hℬ j).eigenvalues k) ^ 2 ≤
        2 * (2 : ℝ) * 1 ^ 4 / ((5 : ℝ) - 1)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]
  have hAH : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAPSD : A.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hAH, fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, A, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1)]
  let ℬ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ A
  have hcp : A.charpoly =
      (Polynomial.X - Polynomial.C (3 / 2)) * (Polynomial.X - Polynomial.C (1 / 2)) := by
    rw [Matrix.charpoly_fin_two]
    have htr : A.trace = 3 / 2 + 1 / 2 := by simp [A, Matrix.trace]; norm_num
    have hdet : A.det = (3 / 2) * (1 / 2) := by simp [A, Matrix.det_fin_two]; norm_num
    rw [htr, hdet, Polynomial.C_add, Polynomial.C_mul]
    ring
  have hms : Multiset.map hAH.eigenvalues Finset.univ.val = {3 / 2, 1 / 2} := by
    have hroots := hAH.roots_charpoly_eq_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hroots
    rw [← hroots, hcp, Polynomial.roots_mul]
    · simp only [Polynomial.roots_X_sub_C]
      rfl
    · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have heig : TauCeti.finiteMean ℝ hAH.eigenvalues = 1 ^ 2 := by
    have hsum : ∑ k : Fin 2, hAH.eigenvalues k = A.trace := by
      simpa using hAH.trace_eq_sum_eigenvalues.symm
    have htr : A.trace = 2 := by simp [A, Matrix.trace]; norm_num
    simp [TauCeti.finiteMean_eq_inv_smul_sum, hsum, htr]
  have hsqsum : ∑ k : Fin 2, (hAH.eigenvalues k) ^ 2 = 5 / 2 := by
    have h1 : ∑ k : Fin 2, (hAH.eigenvalues k) ^ 2 =
        ((Multiset.map hAH.eigenvalues Finset.univ.val).map (fun x ↦ x ^ 2)).sum := by
      rw [Multiset.map_map]
      simp [Finset.sum_eq_multiset_sum]
    rw [h1, hms]
    norm_num
  have hvar : ∑ k : Fin 2, (TauCeti.finiteMean ℝ hAH.eigenvalues - hAH.eigenvalues k) ^ 2 ≤
      2 * (2 : ℝ) * 1 ^ 4 / ((5 : ℝ) - 1) := by
    rw [sum_sq_mean_sub_eq, hsqsum, heig, Fintype.card_fin]
    norm_num
  exact ⟨ℬ, fun _ ↦ hAH, fun _ ↦ hAPSD, fun _ ↦ hcp, fun _ ↦ heig, fun _ ↦ hvar⟩

end DeterministicSampleMoment

/-! ### 4. Probabilistic Gamma L¹, L², Chebyshev Bounds and Eq. M23 Offset -/

section ProbabilisticGammaRepair

/-- **Expectation preservation**: any linear combination with weights summing to `1` of integrable
random variables with expectation `σ^2` has expectation `σ^2`. -/
theorem theorem2_gamma_expectation_eq {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] {Λ : ι → Ω → ℝ}
    (hInt : ∀ i, Integrable (Λ i) μ) {σ : ℝ} (hMean : ∀ i, ∫ ω, Λ i ω ∂μ = σ ^ 2)
    {θ : ι → ℝ} (hθ_sum : ∑ i : ι, θ i = 1) :
    ∫ ω, (∑ i : ι, θ i * Λ i ω) ∂μ = σ ^ 2 := by
  have hIntMul : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun ω ↦ θ i * Λ i ω) μ :=
    fun i _ ↦ (hInt i).const_mul (θ i)
  rw [integral_finsetSum _ hIntMul]
  calc ∑ i : ι, ∫ ω, θ i * Λ i ω ∂μ
      = ∑ i : ι, θ i * ∫ ω, Λ i ω ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ integral_const_mul (θ i) (Λ i)
    _ = ∑ i : ι, θ i * σ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [hMean i]
    _ = (∑ i : ι, θ i) * σ ^ 2 := by rw [← Finset.sum_mul]
    _ = σ ^ 2 := by rw [hθ_sum, one_mul]

/-- **L² / Variance bound**: for any convex combination of `L^2` random variables (`2 ≤ s`,
`0 < σ`) with mean `σ^2` and variance `≤ 2 * σ^4 / (s - 1)`, the variance of the convex combination
is bounded by `2 * σ^4 / (s - 1)`. -/
theorem theorem2_gamma_variance_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] {Λ : ι → Ω → ℝ}
    (hMem : ∀ i, MemLp (Λ i) 2 μ) {σ : ℝ} (hσ : 0 < σ)
    (hMean : ∀ i, ∫ ω, Λ i ω ∂μ = σ ^ 2)
    {s : ℕ} (hs : 2 ≤ s) (hVar : ∀ i, variance (Λ i) μ ≤ 2 * σ ^ 4 / ((s : ℝ) - 1))
    {θ : ι → ℝ} (hθ_nn : ∀ i, 0 ≤ θ i) (hθ_sum : ∑ i : ι, θ i = 1) :
    0 < 2 * σ ^ 4 / ((s : ℝ) - 1) ∧
      variance (fun ω ↦ ∑ i : ι, θ i * Λ i ω) μ ≤ 2 * σ ^ 4 / ((s : ℝ) - 1) := by
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  refine ⟨by positivity, ?_⟩
  have hInt : ∀ i, Integrable (Λ i) μ := fun i ↦ (hMem i).integrable one_le_two
  have hSumMem : MemLp (fun ω ↦ ∑ i : ι, θ i * Λ i ω) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hMem i).const_mul (θ i)
  have hSumMean : ∫ ω, (∑ i : ι, θ i * Λ i ω) ∂μ = σ ^ 2 :=
    theorem2_gamma_expectation_eq hInt hMean hθ_sum
  rw [variance_eq_integral hSumMem.aestronglyMeasurable.aemeasurable, hSumMean]
  have hpt : ∀ ω, ((∑ i : ι, θ i * Λ i ω) - σ ^ 2) ^ 2 ≤
      ∑ i : ι, θ i * (Λ i ω - σ ^ 2) ^ 2 := by
    intro ω
    have hdiff : (∑ i : ι, θ i * Λ i ω) - σ ^ 2 = ∑ i : ι, θ i * (Λ i ω - σ ^ 2) := by
      calc (∑ i : ι, θ i * Λ i ω) - σ ^ 2
          = (∑ i : ι, θ i * Λ i ω) - (∑ i : ι, θ i) * σ ^ 2 := by rw [hθ_sum, one_mul]
        _ = ∑ i : ι, θ i * (Λ i ω - σ ^ 2) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff]
    simpa only [smul_eq_mul] using
      ((by decide : Even 2).convexOn_pow).map_sum_le (fun i _ ↦ hθ_nn i) hθ_sum
        fun i _ ↦ Set.mem_univ _
  have hIntSq : ∀ i, Integrable (fun ω ↦ (Λ i ω - σ ^ 2) ^ 2) μ := fun i ↦ by
    have hsub : MemLp (fun ω ↦ Λ i ω - σ ^ 2) 2 μ :=
      (hMem i).sub (memLp_const (σ ^ 2))
    exact hsub.integrable_sq
  have hIntRhs : Integrable (fun ω ↦ ∑ i : ι, θ i * (Λ i ω - σ ^ 2) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hIntSq i).const_mul (θ i)
  have hIntLhs : Integrable (fun ω ↦ ((∑ i : ι, θ i * Λ i ω) - σ ^ 2) ^ 2) μ :=
    (hSumMem.sub (memLp_const (σ ^ 2))).integrable_sq
  calc ∫ ω, ((∑ i : ι, θ i * Λ i ω) - σ ^ 2) ^ 2 ∂μ
      ≤ ∫ ω, (∑ i : ι, θ i * (Λ i ω - σ ^ 2) ^ 2) ∂μ :=
          integral_mono hIntLhs hIntRhs hpt
    _ = ∑ i : ι, θ i * ∫ ω, (Λ i ω - σ ^ 2) ^ 2 ∂μ := by
          rw [integral_finsetSum _ fun i _ ↦ (hIntSq i).const_mul (θ i)]
          refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul (θ i) _
    _ = ∑ i : ι, θ i * variance (Λ i) μ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [variance_eq_integral (hMem i).aestronglyMeasurable.aemeasurable, hMean i]
    _ ≤ ∑ i : ι, θ i * (2 * σ ^ 4 / ((s : ℝ) - 1)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hVar i) (hθ_nn i)
    _ = 2 * σ ^ 4 / ((s : ℝ) - 1) := by rw [← Finset.sum_mul, hθ_sum, one_mul]

/-- **L¹ error bound**: under the moment hypotheses (`2 ≤ s`, `0 < σ`),
`𝔼[|∑ i, θ i * Λ i - σ^2|] ≤ √2 * σ^2 / √(s - 1)`. -/
theorem theorem2_gamma_l1_error_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] {Λ : ι → Ω → ℝ}
    (hMem : ∀ i, MemLp (Λ i) 2 μ) {σ : ℝ} (hσ : 0 < σ)
    (hMean : ∀ i, ∫ ω, Λ i ω ∂μ = σ ^ 2)
    {s : ℕ} (hs : 2 ≤ s) (hVar : ∀ i, variance (Λ i) μ ≤ 2 * σ ^ 4 / ((s : ℝ) - 1))
    {θ : ι → ℝ} (hθ_nn : ∀ i, 0 ≤ θ i) (hθ_sum : ∑ i : ι, θ i = 1) :
    ∫ ω, |(∑ i : ι, θ i * Λ i ω) - σ ^ 2| ∂μ ≤
      Real.sqrt 2 * σ ^ 2 / Real.sqrt ((s : ℝ) - 1) := by
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hSumMem : MemLp (fun ω ↦ ∑ i : ι, θ i * Λ i ω) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hMem i).const_mul (θ i)
  have hDiffMem : MemLp (fun ω ↦ (∑ i : ι, θ i * Λ i ω) - σ ^ 2) 2 μ :=
    hSumMem.sub (memLp_const (σ ^ 2))
  have hIntAbs : Integrable (fun ω ↦ |(∑ i : ι, θ i * Λ i ω) - σ ^ 2|) μ :=
    (hDiffMem.integrable one_le_two).abs
  have hIntSq : Integrable (fun ω ↦ ((∑ i : ι, θ i * Λ i ω) - σ ^ 2) ^ 2) μ :=
    hDiffMem.integrable_sq
  have hjensen : (∫ ω, |(∑ i : ι, θ i * Λ i ω) - σ ^ 2| ∂μ) ^ 2 ≤
      ∫ ω, ((∑ i : ι, θ i * Λ i ω) - σ ^ 2) ^ 2 ∂μ := by
    have hIntComp : Integrable ((fun x : ℝ ↦ x ^ 2) ∘
        fun ω ↦ |(∑ i : ι, θ i * Λ i ω) - σ ^ 2|) μ := by
      simpa only [Function.comp_def, sq_abs] using hIntSq
    have hpow := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn
      isClosed_Ici (ae_of_all _ fun _ ↦ Set.mem_Ici.mpr (abs_nonneg _)) hIntAbs hIntComp
    simpa only [sq_abs] using hpow
  have hvar := (theorem2_gamma_variance_le hMem hσ hMean hs hVar hθ_nn hθ_sum).2
  have hMeanSum := theorem2_gamma_expectation_eq
    (fun i ↦ (hMem i).integrable one_le_two) hMean hθ_sum
  rw [variance_eq_integral hSumMem.aestronglyMeasurable.aemeasurable, hMeanSum] at hvar
  have hle : (∫ ω, |(∑ i : ι, θ i * Λ i ω) - σ ^ 2| ∂μ) ^ 2 ≤
      2 * σ ^ 4 / ((s : ℝ) - 1) := hjensen.trans hvar
  have hsqrt : Real.sqrt (2 * σ ^ 4 / ((s : ℝ) - 1)) =
      Real.sqrt 2 * σ ^ 2 / Real.sqrt ((s : ℝ) - 1) := by
    have h4 : σ ^ 4 = (σ ^ 2) ^ 2 := by ring
    rw [h4, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (sq_nonneg σ)]
  calc ∫ ω, |(∑ i : ι, θ i * Λ i ω) - σ ^ 2| ∂μ
      ≤ Real.sqrt ((∫ ω, |(∑ i : ι, θ i * Λ i ω) - σ ^ 2| ∂μ) ^ 2) :=
          (Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)).symm.le
    _ ≤ Real.sqrt (2 * σ ^ 4 / ((s : ℝ) - 1)) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt 2 * σ ^ 2 / Real.sqrt ((s : ℝ) - 1) := hsqrt

/-- **Chebyshev tail bound for convex combinations**:
under the moment hypotheses (`2 ≤ s`, `0 < σ`, `1 ≤ r`), for any convex combination `θ`,
`P(|∑ i, θ i * Λ i - σ^2| ≥ √(2 * r) * σ^2 / √(s - 1)) ≤ 1 / r`. -/
theorem theorem2_gamma_chebyshev {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] {Λ : ι → Ω → ℝ}
    (hMem : ∀ i, MemLp (Λ i) 2 μ) {σ : ℝ} (hσ : 0 < σ)
    (hMean : ∀ i, ∫ ω, Λ i ω ∂μ = σ ^ 2)
    {s r : ℕ} (hs : 2 ≤ s) (hr : 1 ≤ r)
    (hVar : ∀ i, variance (Λ i) μ ≤ 2 * σ ^ 4 / ((s : ℝ) - 1))
    {θ : ι → ℝ} (hθ_nn : ∀ i, 0 ≤ θ i) (hθ_sum : ∑ i : ι, θ i = 1) :
    let bound := Real.sqrt (2 * (r : ℝ)) * σ ^ 2 / Real.sqrt ((s : ℝ) - 1)
    μ {ω | bound ≤ |(∑ i : ι, θ i * Λ i ω) - σ ^ 2|} ≤ ENNReal.ofReal (1 / (r : ℝ)) := by
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let bound := Real.sqrt (2 * (r : ℝ)) * σ ^ 2 / Real.sqrt ((s : ℝ) - 1)
  have hbound_pos : 0 < bound := by positivity
  have hSumMem : MemLp (fun ω ↦ ∑ i : ι, θ i * Λ i ω) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hMem i).const_mul (θ i)
  have hMeanSum := theorem2_gamma_expectation_eq
    (fun i ↦ (hMem i).integrable one_le_two) hMean hθ_sum
  have hcheb := meas_ge_le_variance_div_sq hSumMem hbound_pos
  rw [hMeanSum] at hcheb
  have hvar := (theorem2_gamma_variance_le hMem hσ hMean hs hVar hθ_nn hθ_sum).2
  have hbound_sq : bound ^ 2 = 2 * (r : ℝ) * σ ^ 4 / ((s : ℝ) - 1) := by
    dsimp only [bound]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hs1.le]
    ring
  have hdiv : variance (fun ω ↦ ∑ i : ι, θ i * Λ i ω) μ / bound ^ 2 ≤ 1 / (r : ℝ) := by
    rw [hbound_sq]
    have hnum : variance (fun ω ↦ ∑ i : ι, θ i * Λ i ω) μ /
        (2 * (r : ℝ) * σ ^ 4 / ((s : ℝ) - 1)) ≤
        (2 * σ ^ 4 / ((s : ℝ) - 1)) / (2 * (r : ℝ) * σ ^ 4 / ((s : ℝ) - 1)) :=
      div_le_div_of_nonneg_right hvar (by positivity)
    refine hnum.trans_eq ?_
    field_simp [hs1.ne', hrpos.ne', hσ.ne']
  exact hcheb.trans (ENNReal.ofReal_le_ofReal hdiv)

/-- Specialization of `theorem2_gamma_chebyshev` directly to random variables with law
`assumption1GammaMeasure s σ`. -/
theorem gammaMeasure_convex_chebyshev {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] {Λ : ι → Ω → ℝ} {s r : ℕ} (hs : 2 ≤ s) (hr : 1 ≤ r)
    {σ : ℝ} (hσ : 0 < σ)
    (hLaw : ∀ i, HasLaw (Λ i) (assumption1GammaMeasure s σ) μ)
    {θ : ι → ℝ} (hθ_nn : ∀ i, 0 ≤ θ i) (hθ_sum : ∑ i : ι, θ i = 1) :
    let bound := Real.sqrt (2 * (r : ℝ)) * σ ^ 2 / Real.sqrt ((s : ℝ) - 1)
    μ {ω | bound ≤ |(∑ i : ι, θ i * Λ i ω) - σ ^ 2|} ≤ ENNReal.ofReal (1 / (r : ℝ)) := by
  have hMem : ∀ i, MemLp (Λ i) 2 μ :=
    fun i ↦ (hLaw i).memLp (assumption1GammaMeasure_memLp hs hσ)
  have hMean : ∀ i, ∫ ω, Λ i ω ∂μ = σ ^ 2 :=
    fun i ↦ (hLaw i).integral_eq.trans (assumption1GammaMeasure_mean hs hσ)
  have hVar : ∀ i, variance (Λ i) μ ≤ 2 * σ ^ 4 / ((s : ℝ) - 1) :=
    fun i ↦ ((hLaw i).variance_eq.trans (assumption1GammaMeasure_variance hs hσ)).le
  exact theorem2_gamma_chebyshev hMem hσ hMean hs hr hVar hθ_nn hθ_sum

/-- **Expected empirical squared deviation bound**: for `m` `L^2` random variables (`m ≥ 1`,
`2 ≤ s`, `0 < σ`) with mean `σ^2` and variance `≤ 2 * σ^4 / (s - 1)`, the expected empirical sum
of squared deviations from `TauCeti.finiteMean ℝ` satisfies
`𝔼[∑ j, (meanL - Λ j)^2] ≤ 2 * m * σ^4 / (s - 1)`. -/
theorem expected_sum_sq_dev_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m s : ℕ} (hm : 1 ≤ m) (hs : 2 ≤ s) {Λ : Fin m → Ω → ℝ}
    (hMem : ∀ j, MemLp (Λ j) 2 μ) {σ : ℝ} (hσ : 0 < σ) (hMean : ∀ j, ∫ ω, Λ j ω ∂μ = σ ^ 2)
    (hVar : ∀ j, variance (Λ j) μ ≤ 2 * σ ^ 4 / ((s : ℝ) - 1)) :
    0 < 2 * (m : ℝ) * σ ^ 4 / ((s : ℝ) - 1) ∧
      ∫ ω, (∑ j : Fin m, (TauCeti.finiteMean ℝ (fun k ↦ Λ k ω) - Λ j ω) ^ 2) ∂μ ≤
        2 * (m : ℝ) * σ ^ 4 / ((s : ℝ) - 1) := by
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨by positivity, ?_⟩
  have hpt : ∀ ω, ∑ j : Fin m, (TauCeti.finiteMean ℝ (fun k ↦ Λ k ω) - Λ j ω) ^ 2 ≤
      ∑ j : Fin m, (σ ^ 2 - Λ j ω) ^ 2 := by
    intro ω
    let meanL := TauCeti.finiteMean ℝ (fun k ↦ Λ k ω)
    have hzero : ∑ j : Fin m, (meanL - σ ^ 2) * (meanL - Λ j ω) = 0 := by
      rw [← Finset.mul_sum]
      have hsub : ∑ j : Fin m, (meanL - Λ j ω) = 0 := by
        have h := TauCeti.sum_sub_finiteMean (R := ℝ) (fun k ↦ Λ k ω)
        calc ∑ j : Fin m, (meanL - Λ j ω)
            = -∑ j : Fin m, (Λ j ω - meanL) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by rw [h, neg_zero]
      rw [hsub, mul_zero]
    have hexp : ∑ j : Fin m, (σ ^ 2 - Λ j ω) ^ 2 =
        (∑ j : Fin m, (meanL - Λ j ω) ^ 2) + (m : ℝ) * (meanL - σ ^ 2) ^ 2 := by
      calc ∑ j : Fin m, (σ ^ 2 - Λ j ω) ^ 2
          = ∑ j : Fin m, ((meanL - Λ j ω) - (meanL - σ ^ 2)) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ j : Fin m, (meanL - Λ j ω) ^ 2) -
              2 * ∑ j : Fin m, (meanL - σ ^ 2) * (meanL - Λ j ω) +
              ∑ _j : Fin m, (meanL - σ ^ 2) ^ 2 := by
              simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
              refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) rfl
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ j : Fin m, (meanL - Λ j ω) ^ 2) + (m : ℝ) * (meanL - σ ^ 2) ^ 2 := by
              rw [hzero, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                Fintype.card_fin]
    have hnn : 0 ≤ (m : ℝ) * (meanL - σ ^ 2) ^ 2 := mul_nonneg hm_pos.le (sq_nonneg _)
    linarith
  have hIntTerm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun ω ↦ (σ ^ 2 - Λ j ω) ^ 2) μ := fun j _ ↦
    ((memLp_const (σ ^ 2)).sub (hMem j)).integrable_sq
  have hIntRhs : Integrable (fun ω ↦ ∑ j : Fin m, (σ ^ 2 - Λ j ω) ^ 2) μ :=
    integrable_finsetSum Finset.univ hIntTerm
  have hMeanMem : MemLp (fun ω ↦ TauCeti.finiteMean ℝ (fun k ↦ Λ k ω)) 2 μ := by
    have heq : (fun ω ↦ TauCeti.finiteMean ℝ (fun k ↦ Λ k ω)) =
        fun ω ↦ (m : ℝ)⁻¹ * ∑ k : Fin m, Λ k ω := by
      funext ω
      rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
    rw [heq]
    exact (memLp_finsetSum Finset.univ fun k _ ↦ hMem k).const_mul _
  have hIntLhs :
      Integrable (fun ω ↦ ∑ j : Fin m, (TauCeti.finiteMean ℝ (fun k ↦ Λ k ω) - Λ j ω) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hMeanMem.sub (hMem j)).integrable_sq
  calc ∫ ω, (∑ j : Fin m, (TauCeti.finiteMean ℝ (fun k ↦ Λ k ω) - Λ j ω) ^ 2) ∂μ
      ≤ ∫ ω, (∑ j : Fin m, (σ ^ 2 - Λ j ω) ^ 2) ∂μ := integral_mono hIntLhs hIntRhs hpt
    _ = ∑ j : Fin m, ∫ ω, (Λ j ω - σ ^ 2) ^ 2 ∂μ := by
          rw [integral_finsetSum _ hIntTerm]
          refine Finset.sum_congr rfl fun j _ ↦
            integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    _ = ∑ j : Fin m, variance (Λ j) μ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [variance_eq_integral (hMem j).aestronglyMeasurable.aemeasurable, hMean j]
    _ ≤ ∑ _j : Fin m, 2 * σ ^ 4 / ((s : ℝ) - 1) := Finset.sum_le_sum fun j _ ↦ hVar j
    _ = 2 * (m : ℝ) * σ ^ 4 / ((s : ℝ) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
          ring

/-- Whenever a linear eigenvalue combination lies within `√(2r) * σ^2 / √(s - 1)` of `σ^2`
(`2 ≤ s`, `1 ≤ r`, `0 < σ`), there exists an offset `θ₀` in
`[-√(2r) * σ^2 / √(s - 1), √(2r) * σ^2 / √(s - 1)]` with `σ^2 = θ₀ + ∑ i, θ i * lam i`. -/
theorem theta0_offset_of_abs_sub_le {n s r : ℕ} (hs : 2 ≤ s) (hr : 1 ≤ r)
    {σ : ℝ} (hσ : 0 < σ) {θ lam : Fin n → ℝ}
    (h : |σ ^ 2 - ∑ i : Fin n, θ i * lam i| ≤
      Real.sqrt (2 * (r : ℝ)) * σ ^ 2 / Real.sqrt ((s : ℝ) - 1)) :
    let bound := Real.sqrt (2 * (r : ℝ)) * σ ^ 2 / Real.sqrt ((s : ℝ) - 1)
    0 < bound ∧ ∃ θ₀ ∈ Set.Icc (-bound) bound, σ ^ 2 = θ₀ + ∑ i : Fin n, θ i * lam i := by
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  refine ⟨by positivity, σ ^ 2 - ∑ i : Fin n, θ i * lam i, ?_, by ring⟩
  obtain ⟨h1, h2⟩ := abs_le.mp h
  exact ⟨h1, h2⟩

/-- **Chebyshev high-probability offset existence**: under the moment hypotheses (`2 ≤ s`, `0 < σ`,
`1 ≤ r`), with probability at least `1 - 1 / r` there exists `θ₀ ∈ [-bound, bound]` with
`σ^2 = θ₀ + ∑ i, θ i * Λ i ω`. -/
theorem theta0_offset_on_chebyshev_event {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] {Λ : ι → Ω → ℝ}
    (hMem : ∀ i, MemLp (Λ i) 2 μ) {σ : ℝ} (hσ : 0 < σ)
    (hMean : ∀ i, ∫ ω, Λ i ω ∂μ = σ ^ 2)
    {s r : ℕ} (hs : 2 ≤ s) (hr : 1 ≤ r)
    (hVar : ∀ i, variance (Λ i) μ ≤ 2 * σ ^ 4 / ((s : ℝ) - 1))
    {θ : ι → ℝ} (hθ_nn : ∀ i, 0 ≤ θ i) (hθ_sum : ∑ i : ι, θ i = 1) :
    let bound := Real.sqrt (2 * (r : ℝ)) * σ ^ 2 / Real.sqrt ((s : ℝ) - 1)
    μ {ω | ¬ ∃ θ₀ ∈ Set.Icc (-bound) bound, σ ^ 2 = θ₀ + ∑ i : ι, θ i * Λ i ω} ≤
      ENNReal.ofReal (1 / (r : ℝ)) := by
  let bound := Real.sqrt (2 * (r : ℝ)) * σ ^ 2 / Real.sqrt ((s : ℝ) - 1)
  have hsub : {ω | ¬ ∃ θ₀ ∈ Set.Icc (-bound) bound, σ ^ 2 = θ₀ + ∑ i : ι, θ i * Λ i ω} ⊆
      {ω | bound ≤ |(∑ i : ι, θ i * Λ i ω) - σ ^ 2|} := by
    intro ω hnot
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    apply hnot
    refine ⟨σ ^ 2 - ∑ i : ι, θ i * Λ i ω, ?_, by ring⟩
    obtain ⟨h1, h2⟩ := abs_le.mp hlt.le
    exact ⟨by linarith, by linarith⟩
  exact (measure_mono hsub).trans
    (theorem2_gamma_chebyshev hMem hσ hMean hs hr hVar hθ_nn hθ_sum)

end ProbabilisticGammaRepair

end Papers.arxiv_2507_20515
