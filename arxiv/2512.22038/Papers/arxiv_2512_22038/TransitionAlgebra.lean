module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wataru Nozawa, "Mean-Field Analysis and Optimal
   Control of a Dynamic Rating and Matchmaking System", arXiv:2512.22038,
   https://arxiv.org/abs/2512.22038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Positivity

/-!
# Transition Dynamics, Optimal Filtering, and Invariance Principle (`arxiv-2512.22038`)

Formalization of the deterministic accuracy transition map, pre-scaling variance identities,
quadratic ratio bounds, and the optimal filtering and invariance theorem for the mean-field
rating and matchmaking model of Wataru Nozawa, *Mean-Field Analysis and Optimal Control of a
Dynamic Rating and Matchmaking System* (`arXiv:2512.22038`).

## Main declarations

* **Transition and control definitions**:
  `Papers.arxiv_2512_22038.MeanFieldRating.preScalingVar`,
  `Papers.arxiv_2512_22038.MeanFieldRating.transitionNum`,
  `Papers.arxiv_2512_22038.MeanFieldRating.transitionPsi`,
  `Papers.arxiv_2512_22038.MeanFieldRating.quadU`,
  `Papers.arxiv_2512_22038.MeanFieldRating.quadV`,
  `Papers.arxiv_2512_22038.MeanFieldRating.quadW`,
  `Papers.arxiv_2512_22038.MeanFieldRating.numP`,
  `Papers.arxiv_2512_22038.MeanFieldRating.numQ`,
  `Papers.arxiv_2512_22038.MeanFieldRating.kalmanGainStar`,
  `Papers.arxiv_2512_22038.MeanFieldRating.optimalScaleStar`,
  `Papers.arxiv_2512_22038.MeanFieldRating.invariantPhi`,
  `Papers.arxiv_2512_22038.MeanFieldRating.envA`,
  `Papers.arxiv_2512_22038.MeanFieldRating.envB`,
  `Papers.arxiv_2512_22038.MeanFieldRating.envC`,
  `Papers.arxiv_2512_22038.MeanFieldRating.envD`,
  `Papers.arxiv_2512_22038.MeanFieldRating.optKForSigma`,
  `Papers.arxiv_2512_22038.MeanFieldRating.maxKVarRatio`.
* **Algebraic identities and strict positivity**:
  `preScalingVar_eq_expanded`, `preScalingVar_eq_quadratic`, `transitionNum_eq_affine`,
  `quad_discriminant_eq`, `preScalingVar_pos`, `preScalingVar_zero_sigma_pos`,
  `transitionPsi_zero_r_zero_sigma`, `two_mul_numP_mul_quadW_sub_numQ_mul_quadV_pos`,
  `env_bc_sub_da_eq`, `env_bc_sub_da_neg`, `sq_transitionNum_div_preScalingVar_le`,
  `sq_transitionNum_div_preScalingVar_eq_iff`.
* **Invariant map bounds and optimal filtering**:
  `invariantPhi_nonneg`, `invariantPhi_pos`, `invariantPhi_neg`, `invariantPhi_le_lam`,
  `invariantPhi_lt_lam`, `invariantPhi_lt_one`, `abs_transitionPsi_le_invariantPhi`,
  `abs_transitionPsi_lt_invariantPhi_of_ne`, `abs_transitionPsi_zero_sigma_le`,
  `invariantPhi_zero_lt`, `abs_transitionPsi_zero_sigma_lt_invariantPhi`,
  `transitionPsi_zero_r_zero_sigma_eq`, `transitionPsi_zero_r_pos_sigma_lt`,
  `kalmanGainStar_pos`, `optimalScaleStar_pos`, `transitionPsi_at_optimalScaleStar`,
  `transitionPsi_kalmanGainStar_optimalScaleStar`, `transitionPsi_isMaxOn`,
  `transitionPsi_eq_invariantPhi_iff_of_pos`, `transitionPsi_existsUnique_maximizer`,
  `not_existsUnique_maximizer_transitionPsi_zero_lam`.

## Source correspondence

* `main_1225.tex`:
  * Theorem `\ref{thm:transition_function}` (`\eqref{eq:main_dynamics}`, `\eqref{eq:variance_term}`)
    and Appendix `\ref{app:variance_derivation}`: `preScalingVar`, `transitionNum`,
    `transitionPsi`, `preScalingVar_eq_expanded`.
  * Appendix `\ref{app:invariance_proof}` (`\eqref{eq:app_Psi_formula}`--`\eqref{eq:app_K_star}`):
    `quadU`, `quadV`, `quadW`, `numP`, `numQ`, `envA`, `envB`, `envC`, `envD`, `optKForSigma`,
    `maxKVarRatio`, `preScalingVar_eq_quadratic`, `transitionNum_eq_affine`,
    `quad_discriminant_eq`, `preScalingVar_pos`, `env_bc_sub_da_neg`,
    `sq_transitionNum_div_preScalingVar_le`, `sq_transitionNum_div_preScalingVar_eq_iff`.
  * Theorem `\ref{thm:invariance}` (`\eqref{eq:one_step_problem}`--`\eqref{eq:invariant_map_32}`):
    `kalmanGainStar`, `optimalScaleStar`, `invariantPhi`, `kalmanGainStar_pos`,
    `optimalScaleStar_pos`, `transitionPsi_kalmanGainStar_optimalScaleStar`,
    `transitionPsi_isMaxOn`, `transitionPsi_existsUnique_maximizer`.

## Formalization Notes

None. Uniqueness of the maximizer in Theorem `\ref{thm:invariance}` implicitly uses `0 < λ`
(at `λ = 0`, the transition map vanishes identically, proved in
`not_existsUnique_maximizer_transitionPsi_zero_lam`), and positivity of `2 p w - q v` in
Appendix `\ref{app:invariance_proof}` holds on `r ∈ [0, 1)` (the paper fixes `r ∈ (0, 1)`), with
failure examples for `r < 0` explicitly recorded.
-/

@[expose] public section

namespace Papers.arxiv_2512_22038.MeanFieldRating

/-! ### Transition, Variance, and Control Definitions -/

/-- Pre-scaling variance `Λ²` of the unscaled rating update as a function of noise scale `β`,
current accuracy `r`, gain `K`, matching intensity `η`, and rating dispersion `σ`. -/
noncomputable def preScalingVar (β r K η σ : ℝ) : ℝ :=
  σ ^ 2 * ((1 - K) ^ 2 + K ^ 2 + 2 * K * (1 - K) * η) +
    K ^ 2 * (β ^ 2 + 2 * (1 - η * r ^ 2)) +
    2 * K * (1 - K) * (1 - η) * r * σ - 2 * K ^ 2 * (1 - η) * r * σ

theorem preScalingVar_def (β r K η σ : ℝ) :
    preScalingVar β r K η σ =
      σ ^ 2 * ((1 - K) ^ 2 + K ^ 2 + 2 * K * (1 - K) * η) +
        K ^ 2 * (β ^ 2 + 2 * (1 - η * r ^ 2)) +
        2 * K * (1 - K) * (1 - η) * r * σ - 2 * K ^ 2 * (1 - η) * r * σ := rfl

/-- Covariance numerator `N(K, σ)` in the one-step accuracy transition map. -/
noncomputable def transitionNum (r K η σ : ℝ) : ℝ :=
  r * σ * (1 - K * (1 - η)) + K * (1 - η * r ^ 2)

theorem transitionNum_def (r K η σ : ℝ) :
    transitionNum r K η σ = r * σ * (1 - K * (1 - η)) + K * (1 - η * r ^ 2) := rfl

/-- Deterministic one-step accuracy transition map `Ψ(r, K, η, σ)` with skill persistence `lam`
and observation noise scale `β`. -/
noncomputable def transitionPsi (lam β r K η σ : ℝ) : ℝ :=
  lam * transitionNum r K η σ / Real.sqrt (preScalingVar β r K η σ)

theorem transitionPsi_def (lam β r K η σ : ℝ) :
    transitionPsi lam β r K η σ =
      lam * transitionNum r K η σ / Real.sqrt (preScalingVar β r K η σ) := rfl

/-- Constant-in-`K` coefficient `u(σ) = σ²` in the quadratic expansion of `preScalingVar`. -/
noncomputable def quadU (σ : ℝ) : ℝ := σ ^ 2

theorem quadU_def (σ : ℝ) : quadU σ = σ ^ 2 := rfl

/-- Linear-in-`K` coefficient `v(σ) = 2 (1 - η) σ (r - σ)` in the quadratic expansion of
`preScalingVar`. -/
noncomputable def quadV (r η σ : ℝ) : ℝ := 2 * (1 - η) * σ * (r - σ)

theorem quadV_def (r η σ : ℝ) : quadV r η σ = 2 * (1 - η) * σ * (r - σ) := rfl

/-- Quadratic-in-`K` coefficient `w(σ) = β² + 2 (1 - r²) + 2 (1 - η) (σ - r)²` in the quadratic
expansion of `preScalingVar`. -/
noncomputable def quadW (β r η σ : ℝ) : ℝ :=
  β ^ 2 + 2 * (1 - r ^ 2) + 2 * (1 - η) * (σ - r) ^ 2

theorem quadW_def (β r η σ : ℝ) :
    quadW β r η σ = β ^ 2 + 2 * (1 - r ^ 2) + 2 * (1 - η) * (σ - r) ^ 2 := rfl

/-- Constant-in-`K` coefficient `p(σ) = r σ` in the affine expansion of `transitionNum`. -/
noncomputable def numP (r σ : ℝ) : ℝ := r * σ

theorem numP_def (r σ : ℝ) : numP r σ = r * σ := rfl

/-- Linear-in-`K` coefficient `q(σ) = 1 - η r² - (1 - η) r σ` in the affine expansion of
`transitionNum`. -/
noncomputable def numQ (r η σ : ℝ) : ℝ := 1 - η * r ^ 2 - (1 - η) * r * σ

theorem numQ_def (r η σ : ℝ) : numQ r η σ = 1 - η * r ^ 2 - (1 - η) * r * σ := rfl

/-- Optimal Kalman-type update gain `K*(r) = (1 - r²) / (2 (1 - r²) + β²)`. -/
noncomputable def kalmanGainStar (β r : ℝ) : ℝ :=
  (1 - r ^ 2) / (2 * (1 - r ^ 2) + β ^ 2)

theorem kalmanGainStar_def (β r : ℝ) :
    kalmanGainStar β r = (1 - r ^ 2) / (2 * (1 - r ^ 2) + β ^ 2) := rfl

/-- Optimal signal-matched rating dispersion `σ*(r) = r`. -/
noncomputable def optimalScaleStar (r : ℝ) : ℝ := r

theorem optimalScaleStar_def (r : ℝ) : optimalScaleStar r = r := rfl

/-- Reduced one-dimensional invariant accuracy map `Φ(r)` under optimal filtering. -/
noncomputable def invariantPhi (lam β r : ℝ) : ℝ :=
  lam * Real.sqrt (r ^ 2 + (1 - r ^ 2) ^ 2 / (β ^ 2 + 2 * (1 - r ^ 2)))

theorem invariantPhi_def (lam β r : ℝ) :
    invariantPhi lam β r =
      lam * Real.sqrt (r ^ 2 + (1 - r ^ 2) ^ 2 / (β ^ 2 + 2 * (1 - r ^ 2))) := rfl

/-- Envelope numerator constant term `A = r⁴ - r² β² - 1`. -/
noncomputable def envA (β r : ℝ) : ℝ := r ^ 4 - r ^ 2 * β ^ 2 - 1

theorem envA_def (β r : ℝ) : envA β r = r ^ 4 - r ^ 2 * β ^ 2 - 1 := rfl

/-- Envelope numerator `(σ - r)²` coefficient `B = -(1 - η²) r²`. -/
noncomputable def envB (r η : ℝ) : ℝ := -(1 - η ^ 2) * r ^ 2

theorem envB_def (r η : ℝ) : envB r η = -(1 - η ^ 2) * r ^ 2 := rfl

/-- Envelope denominator constant term `C = 2 r² - β² - 2`. -/
noncomputable def envC (β r : ℝ) : ℝ := 2 * r ^ 2 - β ^ 2 - 2

theorem envC_def (β r : ℝ) : envC β r = 2 * r ^ 2 - β ^ 2 - 2 := rfl

/-- Envelope denominator `(σ - r)²` coefficient `D = -(1 - η²)`. -/
noncomputable def envD (η : ℝ) : ℝ := -(1 - η ^ 2)

theorem envD_def (η : ℝ) : envD η = -(1 - η ^ 2) := rfl

/-- Candidate `σ`-dependent optimal gain `K♯(σ) = (-p v + 2 q u) / (2 p w - q v)` maximizing
`transitionNum² / preScalingVar` over `K`. -/
noncomputable def optKForSigma (β r η σ : ℝ) : ℝ :=
  (-numP r σ * quadV r η σ + 2 * numQ r η σ * quadU σ) /
    (2 * numP r σ * quadW β r η σ - numQ r η σ * quadV r η σ)

theorem optKForSigma_def (β r η σ : ℝ) :
    optKForSigma β r η σ =
      (-numP r σ * quadV r η σ + 2 * numQ r η σ * quadU σ) /
        (2 * numP r σ * quadW β r η σ - numQ r η σ * quadV r η σ) := rfl

/-- Fractional-linear upper envelope `(A + B (σ - r)²) / (C + D (σ - r)²)` for
`transitionNum² / preScalingVar` maximized over `K`. -/
noncomputable def maxKVarRatio (β r η σ : ℝ) : ℝ :=
  (envA β r + envB r η * (σ - r) ^ 2) / (envC β r + envD η * (σ - r) ^ 2)

theorem maxKVarRatio_def (β r η σ : ℝ) :
    maxKVarRatio β r η σ =
      (envA β r + envB r η * (σ - r) ^ 2) / (envC β r + envD η * (σ - r) ^ 2) := rfl

/-! ### Basic Evaluation and Symmetry Lemmas -/

@[simp, grind =]
theorem optimalScaleStar_apply (r : ℝ) : optimalScaleStar r = r := rfl

@[simp, grind =]
theorem quadU_neg (σ : ℝ) : quadU (-σ) = quadU σ := by rw [quadU_def, quadU_def]; ring

@[simp, grind =]
theorem quadV_self (r η : ℝ) : quadV r η r = 0 := by rw [quadV_def]; ring

@[simp, grind =]
theorem quadW_self (β r η : ℝ) : quadW β r η r = β ^ 2 + 2 * (1 - r ^ 2) := by
  rw [quadW_def]; ring

@[simp, grind =]
theorem numP_self (r : ℝ) : numP r r = r ^ 2 := by rw [numP_def]; ring

@[simp, grind =]
theorem numQ_self (r η : ℝ) : numQ r η r = 1 - r ^ 2 := by rw [numQ_def]; ring

@[simp, grind =]
theorem transitionNum_self (r K η : ℝ) :
    transitionNum r K η r = r ^ 2 + K * (1 - r ^ 2) := by rw [transitionNum_def]; ring

@[simp, grind =]
theorem preScalingVar_self (β r K η : ℝ) :
    preScalingVar β r K η r = r ^ 2 + K ^ 2 * (β ^ 2 + 2 * (1 - r ^ 2)) := by
  rw [preScalingVar_def]; ring

@[simp, grind =]
theorem transitionNum_zero_sigma (r K η : ℝ) :
    transitionNum r K η 0 = K * (1 - η * r ^ 2) := by rw [transitionNum_def]; ring

@[simp, grind =]
theorem preScalingVar_zero_sigma (β r K η : ℝ) :
    preScalingVar β r K η 0 = K ^ 2 * (β ^ 2 + 2 * (1 - η * r ^ 2)) := by
  rw [preScalingVar_def]; ring

@[simp, grind =]
theorem transitionPsi_zero_lam (β r K η σ : ℝ) : transitionPsi 0 β r K η σ = 0 := by
  rw [transitionPsi_def, zero_mul, zero_div]

@[simp, grind =]
theorem kalmanGainStar_neg (β r : ℝ) : kalmanGainStar β (-r) = kalmanGainStar β r := by
  rw [kalmanGainStar_def, kalmanGainStar_def, neg_sq]

@[simp, grind =]
theorem kalmanGainStar_one (β : ℝ) : kalmanGainStar β 1 = 0 := by
  rw [kalmanGainStar_def]; norm_num

@[simp, grind =]
theorem invariantPhi_neg (lam β r : ℝ) : invariantPhi lam β (-r) = invariantPhi lam β r := by
  rw [invariantPhi_def, invariantPhi_def, neg_sq]

@[simp, grind =]
theorem invariantPhi_zero_lam (β r : ℝ) : invariantPhi 0 β r = 0 := by
  rw [invariantPhi_def, zero_mul]

@[simp, grind =]
theorem invariantPhi_zero_r (lam β : ℝ) :
    invariantPhi lam β 0 = lam / Real.sqrt (β ^ 2 + 2) := by
  rw [invariantPhi_def]; simp [Real.sqrt_inv, ← div_eq_mul_inv]

@[simp, grind =]
theorem invariantPhi_one (lam β : ℝ) : invariantPhi lam β 1 = lam := by
  rw [invariantPhi_def]; norm_num

@[simp, grind =]
theorem envA_neg (β r : ℝ) : envA β (-r) = envA β r := by rw [envA_def, envA_def]; ring

@[simp, grind =]
theorem envB_neg (r η : ℝ) : envB (-r) η = envB r η := by rw [envB_def, envB_def, neg_sq]

@[simp, grind =]
theorem envC_neg (β r : ℝ) : envC β (-r) = envC β r := by rw [envC_def, envC_def, neg_sq]

/-! ### Algebraic Identities and Strict Positivity -/

/-- Equivalence of `preScalingVar` with the expanded polynomial form in `K`. -/
theorem preScalingVar_eq_expanded (β r K η σ : ℝ) :
    preScalingVar β r K η σ =
      σ ^ 2 * (1 - 2 * K + 2 * K ^ 2 + 2 * K * η - 2 * K ^ 2 * η) +
        K ^ 2 * (β ^ 2 + 2 - 2 * η * r ^ 2) +
        2 * K * (1 - η) * r * σ * (1 - 2 * K) := by
  rw [preScalingVar_def]
  ring

/-- Quadratic representation `preScalingVar = u + v K + w K²`. -/
theorem preScalingVar_eq_quadratic (β r K η σ : ℝ) :
    preScalingVar β r K η σ = quadU σ + quadV r η σ * K + quadW β r η σ * K ^ 2 := by
  rw [preScalingVar_def, quadU_def, quadV_def, quadW_def]
  ring

/-- Affine representation `transitionNum = p + q K`. -/
theorem transitionNum_eq_affine (r K η σ : ℝ) :
    transitionNum r K η σ = numP r σ + numQ r η σ * K := by
  rw [transitionNum_def, numP_def, numQ_def]
  ring

/-- Discriminant identity `4 u w - v² = 4 σ² (β² + 2 (1 - r²) + (1 - η²) (σ - r)²)`. -/
theorem quad_discriminant_eq (β r η σ : ℝ) :
    4 * quadU σ * quadW β r η σ - quadV r η σ ^ 2 =
      4 * σ ^ 2 * (β ^ 2 + 2 * (1 - r ^ 2) + (1 - η ^ 2) * (σ - r) ^ 2) := by
  rw [quadU_def, quadV_def, quadW_def]; ring

/-- Strict positivity of `quadU` when `σ > 0`. -/
theorem quadU_pos {σ : ℝ} (hσ : 0 < σ) : 0 < quadU σ := by rw [quadU_def]; positivity

/-- Strict positivity of `quadW` when `r ∈ (-1, 1)` and `η ∈ [0, 1)`. -/
theorem quadW_pos (β : ℝ) {r η : ℝ} (σ : ℝ) (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (hη : η ∈ Set.Ico (0 : ℝ) 1) : 0 < quadW β r η σ := by
  rw [quadW_def]
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h1r : 0 < 1 - r ^ 2 := sub_pos.mpr hr2
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  positivity

/-- Strict positivity of the quadratic discriminant `4 u w - v²` for `σ > 0`, `r ∈ (-1, 1)`,
and `η ∈ [0, 1)`. -/
theorem quad_discriminant_pos (β : ℝ) {r η σ : ℝ} (hσ : 0 < σ) (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (hη : η ∈ Set.Ico (0 : ℝ) 1) : 0 < 4 * quadU σ * quadW β r η σ - quadV r η σ ^ 2 := by
  rw [quad_discriminant_eq]
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hη2 : η ^ 2 < 1 := by nlinarith [hη.1, hη.2]
  have h1r : 0 < 1 - r ^ 2 := sub_pos.mpr hr2
  have h1η : 0 < 1 - η ^ 2 := sub_pos.mpr hη2
  positivity

/-- Strict positivity of `preScalingVar` for all `K, β : ℝ` whenever `σ > 0`, `|r| ≤ 1`, and
`η ∈ [0, 1)`. -/
theorem preScalingVar_pos (β : ℝ) {r : ℝ} (K : ℝ) {η σ : ℝ} (hσ : 0 < σ) (hr : |r| ≤ 1)
    (hη : η ∈ Set.Ico (0 : ℝ) 1) : 0 < preScalingVar β r K η σ := by
  have hquad : 4 * quadU σ * preScalingVar β r K η σ =
      (2 * quadU σ + quadV r η σ * K) ^ 2 +
        (4 * quadU σ * quadW β r η σ - quadV r η σ ^ 2) * K ^ 2 := by
    rw [preScalingVar_eq_quadratic]; ring
  have h4u : 0 < 4 * quadU σ := by rw [quadU_def]; positivity
  have hrb : -1 ≤ r ∧ r ≤ 1 := abs_le.mp hr
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hrb.1, hrb.2]
  have hη2 : 0 < 1 - η ^ 2 := by nlinarith [hη.1, hη.2]
  have hdisc_nonneg : 0 ≤ 4 * quadU σ * quadW β r η σ - quadV r η σ ^ 2 := by
    rw [quad_discriminant_eq]; positivity
  have hsum_pos : 0 < (2 * quadU σ + quadV r η σ * K) ^ 2 +
      (4 * quadU σ * quadW β r η σ - quadV r η σ ^ 2) * K ^ 2 := by
    by_cases hK : K = 0
    · subst hK; rw [mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero, quadU_def]
      positivity
    · by_cases hσr : σ = r
      · subst hσr; rw [quadV_self, zero_mul, add_zero, quadU_def]
        have hK2 : 0 ≤ (4 * σ ^ 2 * quadW β σ η σ - 0 ^ 2) * K ^ 2 := by
          rw [quadV_self, quadU_def] at hdisc_nonneg; positivity
        positivity
      · have hσr2 : 0 < (σ - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hσr)
        have hdisc_pos : 0 < 4 * quadU σ * quadW β r η σ - quadV r η σ ^ 2 := by
          rw [quad_discriminant_eq]; positivity
        have hK2 : 0 < K ^ 2 := sq_pos_of_ne_zero hK
        positivity
  nlinarith

/-- Strict positivity of `preScalingVar` at degenerate dispersion `σ = 0` when `K ≠ 0`, `|r| ≤ 1`,
and `η ∈ [0, 1)`. -/
theorem preScalingVar_zero_sigma_pos (β : ℝ) {r K η : ℝ} (hK : K ≠ 0) (hr : |r| ≤ 1)
    (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    0 < preScalingVar β r K η 0 := by
  rw [preScalingVar_zero_sigma]
  have hrb : -1 ≤ r ∧ r ≤ 1 := abs_le.mp hr
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hrb.1, hrb.2]
  have hηr : η * r ^ 2 < 1 := by nlinarith [hη.1, hη.2]
  have hK2 : 0 < K ^ 2 := sq_pos_of_ne_zero hK
  have hfac : 0 < β ^ 2 + 2 * (1 - η * r ^ 2) := by nlinarith [sq_nonneg β]
  exact mul_pos hK2 hfac

/-- Closed form for `transitionPsi` at `r = 0`, `σ = 0`, and `K > 0`. -/
theorem transitionPsi_zero_r_zero_sigma {lam β K η : ℝ} (hK : 0 < K) :
    transitionPsi lam β 0 K η 0 = lam / Real.sqrt (β ^ 2 + 2) := by
  rw [transitionPsi_def, transitionNum_zero_sigma, preScalingVar_zero_sigma]
  have hden : 0 ≤ β ^ 2 + 2 := by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, mul_one]
  rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK.le]
  field_simp [hK.ne']

/-- Exact factored form for `2 p w - q v`. -/
theorem two_mul_numP_mul_quadW_sub_numQ_mul_quadV_eq (β r η σ : ℝ) :
    2 * numP r σ * quadW β r η σ - numQ r η σ * quadV r η σ =
      2 * σ * (r * β ^ 2 + (1 - r ^ 2) * ((1 + η) * r + (1 - η) * σ) +
        (1 - η ^ 2) * r * (σ - r) ^ 2) := by
  rw [numP_def, numQ_def, quadV_def, quadW_def]
  ring

/-- Positivity of the denominator `2 p w - q v` of `optKForSigma` for `σ > 0`, `r ∈ [0, 1)`, and
`η ∈ [0, 1)`. -/
theorem two_mul_numP_mul_quadW_sub_numQ_mul_quadV_pos (β : ℝ) {r η σ : ℝ} (hσ : 0 < σ)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    0 < 2 * numP r σ * quadW β r η σ - numQ r η σ * quadV r η σ := by
  rw [two_mul_numP_mul_quadW_sub_numQ_mul_quadV_eq]
  have hr0 : 0 ≤ r := hr.1
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  have h1η2 : 0 < 1 - η ^ 2 := by nlinarith [hη.1, hη.2]
  have hlin : 0 < (1 + η) * r + (1 - η) * σ := by nlinarith [hr.1, hη.1]
  have hinner : 0 < r * β ^ 2 + (1 - r ^ 2) * ((1 + η) * r + (1 - η) * σ) +
      (1 - η ^ 2) * r * (σ - r) ^ 2 := by
    have hrβ : 0 ≤ r * β ^ 2 := mul_nonneg hr0 (sq_nonneg β)
    have htail : 0 ≤ (1 - η ^ 2) * r * (σ - r) ^ 2 := by positivity
    nlinarith
  exact mul_pos (by positivity) hinner

/-- Witness showing `2 p w - q v` can be strictly negative when `r ∈ (-1, 0)`. -/
theorem two_mul_numP_mul_quadW_sub_numQ_mul_quadV_neg_witness :
    (-1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧ (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
      2 * numP (-1 / 2) (1 / 2) * quadW 0 (-1 / 2) 0 (1 / 2) -
        numQ (-1 / 2) 0 (1 / 2) * quadV (-1 / 2) 0 (1 / 2) < 0 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ?_⟩
  rw [numP_def, numQ_def, quadV_def, quadW_def]
  norm_num

/-- Witness showing `2 p w - q v` can vanish when `r ∈ (-1, 0)`. -/
theorem two_mul_numP_mul_quadW_sub_numQ_mul_quadV_zero_witness :
    (-1 / 3 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧ (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
      2 * numP (-1 / 3) 1 * quadW 0 (-1 / 3) 0 1 -
        numQ (-1 / 3) 0 1 * quadV (-1 / 3) 0 1 = 0 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ?_⟩
  rw [numP_def, numQ_def, quadV_def, quadW_def]
  norm_num

/-! ### Envelope Coefficients and Quadratic Ratio Maximization -/

/-- Exact determinant identity `B C - D A = -(1 - η²) (1 - r²)²`. -/
theorem env_bc_sub_da_eq (β r η : ℝ) :
    envB r η * envC β r - envD η * envA β r = -(1 - η ^ 2) * (1 - r ^ 2) ^ 2 := by
  rw [envA_def, envB_def, envC_def, envD_def]
  ring

/-- Strict negativity `B C - D A < 0` for `|r| < 1` and `η ∈ [0, 1)`. -/
theorem env_bc_sub_da_neg (β : ℝ) {r η : ℝ} (hr : |r| < 1) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    envB r η * envC β r - envD η * envA β r < 0 := by
  rw [env_bc_sub_da_eq]
  have hrb : -1 < r ∧ r < 1 := abs_lt.mp hr
  have hr2 : r ^ 2 < 1 := by nlinarith [hrb.1, hrb.2]
  have h1r : 0 < (1 - r ^ 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr2.ne')
  have h1η : 0 < 1 - η ^ 2 := by nlinarith [hη.1, hη.2]
  nlinarith

/-- Strict negativity of the envelope denominator `C + D (σ - r)²` for `r ∈ (-1, 1)` and
`η ∈ [0, 1)`. -/
theorem env_den_neg (β : ℝ) {r η : ℝ} (σ : ℝ) (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    envC β r + envD η * (σ - r) ^ 2 < 0 := by
  rw [envC_def, envD_def]
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h1η : 0 < 1 - η ^ 2 := by nlinarith [hη.1, hη.2]
  have hsq : 0 ≤ (1 - η ^ 2) * (σ - r) ^ 2 := by positivity
  nlinarith [sq_nonneg β]

private theorem maxKVarRatio_num_eq (β r η σ : ℝ) :
    4 * (numP r σ ^ 2 * quadW β r η σ - numP r σ * numQ r η σ * quadV r η σ +
        numQ r η σ ^ 2 * quadU σ) =
      -4 * σ ^ 2 * (envA β r + envB r η * (σ - r) ^ 2) := by
  rw [numP_def, numQ_def, quadU_def, quadV_def, quadW_def, envA_def, envB_def]
  ring

private theorem maxKVarRatio_den_eq (β r η σ : ℝ) :
    4 * quadU σ * quadW β r η σ - quadV r η σ ^ 2 =
      -4 * σ ^ 2 * (envC β r + envD η * (σ - r) ^ 2) := by
  rw [quadU_def, quadV_def, quadW_def, envC_def, envD_def]
  ring

/-- Equivalence between `maxKVarRatio` and the quadratic-form upper bound
`4 (p² w - p q v + q² u) / (4 u w - v²)` for `σ ≠ 0`, `r ∈ (-1, 1)`, and `η ∈ [0, 1)`. -/
theorem maxKVarRatio_eq_quad_ratio (β : ℝ) {r η σ : ℝ} (hσ : σ ≠ 0) (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    maxKVarRatio β r η σ =
      4 * (numP r σ ^ 2 * quadW β r η σ - numP r σ * numQ r η σ * quadV r η σ +
          numQ r η σ ^ 2 * quadU σ) /
        (4 * quadU σ * quadW β r η σ - quadV r η σ ^ 2) := by
  rw [maxKVarRatio_def, maxKVarRatio_num_eq, maxKVarRatio_den_eq]
  have hden : envC β r + envD η * (σ - r) ^ 2 ≠ 0 := (env_den_neg β σ hr hη).ne
  have hc : (-4 : ℝ) * σ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hσ)
  field_simp [hden, hc]

private theorem quad_ratio_sos_identity (u v w p q K : ℝ) :
    4 * (p ^ 2 * w - p * q * v + q ^ 2 * u) * (u + v * K + w * K ^ 2) -
        (4 * u * w - v ^ 2) * (p + q * K) ^ 2 =
      (p * v - 2 * q * u + (2 * p * w - q * v) * K) ^ 2 := by
  ring

/-- Global upper bound `transitionNum² / preScalingVar ≤ maxKVarRatio` for all `K : ℝ`, `σ > 0`,
`r ∈ (-1, 1)`, and `η ∈ [0, 1)`. -/
theorem sq_transitionNum_div_preScalingVar_le (β : ℝ) {r η σ : ℝ} (K : ℝ) (hσ : 0 < σ)
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    transitionNum r K η σ ^ 2 / preScalingVar β r K η σ ≤ maxKVarRatio β r η σ := by
  have hvar := preScalingVar_pos β K hσ (abs_lt.mpr hr).le hη
  have hdisc := quad_discriminant_pos β hσ hr hη
  rw [maxKVarRatio_eq_quad_ratio β hσ.ne' hr hη, div_le_div_iff₀ hvar hdisc,
    transitionNum_eq_affine, preScalingVar_eq_quadratic]
  have hsos := quad_ratio_sos_identity (quadU σ) (quadV r η σ) (quadW β r η σ)
    (numP r σ) (numQ r η σ) K
  nlinarith [sq_nonneg (numP r σ * quadV r η σ - 2 * numQ r η σ * quadU σ +
    (2 * numP r σ * quadW β r η σ - numQ r η σ * quadV r η σ) * K)]

/-- Exact linear characterization of equality in `transitionNum² / preScalingVar ≤ maxKVarRatio`
for all `K : ℝ`, `σ > 0`, `r ∈ (-1, 1)`, and `η ∈ [0, 1)`. -/
theorem sq_transitionNum_div_preScalingVar_eq_iff (β : ℝ) {r η σ : ℝ} (K : ℝ) (hσ : 0 < σ)
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    transitionNum r K η σ ^ 2 / preScalingVar β r K η σ = maxKVarRatio β r η σ ↔
      (2 * numP r σ * quadW β r η σ - numQ r η σ * quadV r η σ) * K =
        2 * numQ r η σ * quadU σ - numP r σ * quadV r η σ := by
  have hvar := preScalingVar_pos β K hσ (abs_lt.mpr hr).le hη
  have hdisc := quad_discriminant_pos β hσ hr hη
  rw [maxKVarRatio_eq_quad_ratio β hσ.ne' hr hη, div_eq_div_iff hvar.ne' hdisc.ne',
    transitionNum_eq_affine, preScalingVar_eq_quadratic]
  have hsos := quad_ratio_sos_identity (quadU σ) (quadV r η σ) (quadW β r η σ)
    (numP r σ) (numQ r η σ) K
  constructor
  · intro heq
    have hsq : (numP r σ * quadV r η σ - 2 * numQ r η σ * quadU σ +
        (2 * numP r σ * quadW β r η σ - numQ r η σ * quadV r η σ) * K) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hsq]
  · intro hlin
    have hzero : numP r σ * quadV r η σ - 2 * numQ r η σ * quadU σ +
        (2 * numP r σ * quadW β r η σ - numQ r η σ * quadV r η σ) * K = 0 := by linarith
    rw [hzero, zero_pow two_ne_zero] at hsos
    linarith

/-- Attainment iff `K = optKForSigma β r η σ` whenever `2 p w - q v ≠ 0`. -/
theorem sq_transitionNum_div_preScalingVar_eq_iff_optKForSigma_of_ne_zero (β : ℝ) {r η σ : ℝ}
    (K : ℝ) (hσ : 0 < σ) (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hη : η ∈ Set.Ico (0 : ℝ) 1)
    (hden : 2 * numP r σ * quadW β r η σ - numQ r η σ * quadV r η σ ≠ 0) :
    transitionNum r K η σ ^ 2 / preScalingVar β r K η σ = maxKVarRatio β r η σ ↔
      K = optKForSigma β r η σ := by
  rw [sq_transitionNum_div_preScalingVar_eq_iff β K hσ hr hη, optKForSigma_def, eq_div_iff hden,
    mul_comm K]
  constructor <;> intro h <;> linarith

/-- Attainment iff `K = optKForSigma β r η σ` for all `K : ℝ`, `σ > 0`, `r ∈ [0, 1)`, and
`η ∈ [0, 1)`. -/
theorem sq_transitionNum_div_preScalingVar_eq_iff_optKForSigma (β : ℝ) {r η σ : ℝ} (K : ℝ)
    (hσ : 0 < σ) (hr : r ∈ Set.Ico (0 : ℝ) 1) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    transitionNum r K η σ ^ 2 / preScalingVar β r K η σ = maxKVarRatio β r η σ ↔
      K = optKForSigma β r η σ :=
  sq_transitionNum_div_preScalingVar_eq_iff_optKForSigma_of_ne_zero β K hσ
    ⟨by linarith [hr.1], hr.2⟩ hη
    (two_mul_numP_mul_quadW_sub_numQ_mul_quadV_pos β hσ hr hη).ne'

/-- Simplified numerator `-p v + 2 q u = 2 σ² (1 - r²)` of `optKForSigma`. -/
theorem neg_numP_mul_quadV_add_two_mul_numQ_mul_quadU (r η σ : ℝ) :
    -numP r σ * quadV r η σ + 2 * numQ r η σ * quadU σ = 2 * σ ^ 2 * (1 - r ^ 2) := by
  rw [numP_def, numQ_def, quadV_def, quadU_def]
  ring

/-- Positivity of `optKForSigma` for `σ > 0`, `r ∈ [0, 1)`, and `η ∈ [0, 1)`. -/
theorem optKForSigma_pos (β : ℝ) {r η σ : ℝ} (hσ : 0 < σ) (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    0 < optKForSigma β r η σ := by
  rw [optKForSigma_def, neg_numP_mul_quadV_add_two_mul_numQ_mul_quadU]
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hnum : 0 < 2 * σ ^ 2 * (1 - r ^ 2) := by positivity
  exact div_pos hnum (two_mul_numP_mul_quadW_sub_numQ_mul_quadV_pos β hσ hr hη)

/-- At `σ = r ≠ 0`, `optKForSigma` agrees with `kalmanGainStar`. -/
theorem optKForSigma_self {β r η : ℝ} (hr0 : r ≠ 0) :
    optKForSigma β r η r = kalmanGainStar β r := by
  rw [optKForSigma_def, neg_numP_mul_quadV_add_two_mul_numQ_mul_quadU, quadV_self, mul_zero,
    sub_zero, numP_self, quadW_self, kalmanGainStar_def]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  field_simp [hr2]
  ring

/-- Witness showing that when `r ∈ (-1, 0)` and `2 p w - q v = 0`, evaluating at
`optKForSigma` (which defaults to `0` under division by zero) gives a strict inequality rather than
attaining `maxKVarRatio`. -/
theorem optKForSigma_strict_lt_witness :
    (-1 / 3 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧ (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
      transitionNum (-1 / 3) (optKForSigma 0 (-1 / 3) 0 1) 0 1 ^ 2 /
          preScalingVar 0 (-1 / 3) (optKForSigma 0 (-1 / 3) 0 1) 0 1 <
        maxKVarRatio 0 (-1 / 3) 0 1 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ?_⟩
  rw [optKForSigma_def, neg_numP_mul_quadV_add_two_mul_numQ_mul_quadU,
    two_mul_numP_mul_quadW_sub_numQ_mul_quadV_zero_witness.2.2, div_zero,
    transitionNum_def, preScalingVar_def, maxKVarRatio_def, envA_def, envB_def, envC_def, envD_def]
  norm_num

/-- Evaluation of `maxKVarRatio` at `σ = r` for `r ∈ (-1, 1)`. -/
theorem maxKVarRatio_self (β : ℝ) {r : ℝ} (η : ℝ) (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    maxKVarRatio β r η r = r ^ 2 + (1 - r ^ 2) ^ 2 / (β ^ 2 + 2 * (1 - r ^ 2)) := by
  rw [maxKVarRatio_def, envA_def, envC_def]
  have hrrB : envB r η * (r - r) ^ 2 = 0 := by ring
  have hrrD : envD η * (r - r) ^ 2 = 0 := by ring
  rw [hrrB, hrrD, add_zero, add_zero]
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hden : β ^ 2 + 2 * (1 - r ^ 2) ≠ 0 := by nlinarith [sq_nonneg β]
  have hC : 2 * r ^ 2 - β ^ 2 - 2 ≠ 0 := by nlinarith [sq_nonneg β]
  rw [eq_comm, add_div' _ _ _ hden, div_eq_div_iff hden hC]
  ring

private theorem envC_neg_of_mem (β : ℝ) {r η : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (hη : η ∈ Set.Ico (0 : ℝ) 1) : envC β r < 0 := by
  have h := env_den_neg β r hr hη
  rwa [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at h

private theorem maxKVarRatio_sub_self_eq (β : ℝ) {r η : ℝ} (σ : ℝ) (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    maxKVarRatio β r η r - maxKVarRatio β r η σ =
      -(envB r η * envC β r - envD η * envA β r) * (σ - r) ^ 2 /
        (envC β r * (envC β r + envD η * (σ - r) ^ 2)) := by
  rw [maxKVarRatio_def, maxKVarRatio_def]
  have hrr : envA β r + envB r η * (r - r) ^ 2 = envA β r := by ring
  have hrrC : envC β r + envD η * (r - r) ^ 2 = envC β r := by ring
  rw [hrr, hrrC]
  have hC : envC β r ≠ 0 := (envC_neg_of_mem β hr hη).ne
  have hCD : envC β r + envD η * (σ - r) ^ 2 ≠ 0 := (env_den_neg β σ hr hη).ne
  rw [div_sub_div _ _ hC hCD, div_eq_div_iff (mul_ne_zero hC hCD) (mul_ne_zero hC hCD)]
  ring

/-- Envelope upper bound `maxKVarRatio β r η σ ≤ maxKVarRatio β r η r` for `r ∈ (-1, 1)` and
`η ∈ [0, 1)`. -/
theorem maxKVarRatio_le_self (β : ℝ) {r η : ℝ} (σ : ℝ) (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    maxKVarRatio β r η σ ≤ maxKVarRatio β r η r := by
  have hdiff := maxKVarRatio_sub_self_eq β σ hr hη
  have hC : envC β r < 0 := envC_neg_of_mem β hr hη
  have hCD : envC β r + envD η * (σ - r) ^ 2 < 0 := env_den_neg β σ hr hη
  have hbcda : envB r η * envC β r - envD η * envA β r < 0 :=
    env_bc_sub_da_neg β (abs_lt.mpr hr) hη
  have hnonneg :
      0 ≤ -(envB r η * envC β r - envD η * envA β r) * (σ - r) ^ 2 /
        (envC β r * (envC β r + envD η * (σ - r) ^ 2)) :=
    div_nonneg (mul_nonneg (neg_nonneg.mpr hbcda.le) (sq_nonneg (σ - r)))
      (mul_nonneg_of_nonpos_of_nonpos hC.le hCD.le)
  linarith

/-- Strict decrease of `maxKVarRatio` away from `σ = r` for `r ∈ (-1, 1)` and `η ∈ [0, 1)`. -/
theorem maxKVarRatio_lt_self_of_ne (β : ℝ) {r η σ : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (hη : η ∈ Set.Ico (0 : ℝ) 1) (hσr : σ ≠ r) :
    maxKVarRatio β r η σ < maxKVarRatio β r η r := by
  have hdiff := maxKVarRatio_sub_self_eq β σ hr hη
  have hC : envC β r < 0 := envC_neg_of_mem β hr hη
  have hCD : envC β r + envD η * (σ - r) ^ 2 < 0 := env_den_neg β σ hr hη
  have hbcda : envB r η * envC β r - envD η * envA β r < 0 :=
    env_bc_sub_da_neg β (abs_lt.mpr hr) hη
  have hpos :
      0 < -(envB r η * envC β r - envD η * envA β r) * (σ - r) ^ 2 /
        (envC β r * (envC β r + envD η * (σ - r) ^ 2)) :=
    div_pos (mul_pos (neg_pos.mpr hbcda) (sq_pos_of_ne_zero (sub_ne_zero.mpr hσr)))
      (mul_pos_of_neg_of_neg hC hCD)
  linarith

/-- Characterization of equality `maxKVarRatio β r η σ = maxKVarRatio β r η r` as `σ = r`. -/
theorem maxKVarRatio_eq_self_iff (β : ℝ) {r η σ : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    maxKVarRatio β r η σ = maxKVarRatio β r η r ↔ σ = r := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  exact (maxKVarRatio_lt_self_of_ne β hr hη hne).ne heq

/-! ### Properties of the Invariant Map `Φ` and Global Bounds -/

private theorem one_sub_radicand_eq (β r : ℝ) (hden : β ^ 2 + 2 * (1 - r ^ 2) ≠ 0) :
    1 - (r ^ 2 + (1 - r ^ 2) ^ 2 / (β ^ 2 + 2 * (1 - r ^ 2))) =
      (1 - r ^ 2) * (β ^ 2 + (1 - r ^ 2)) / (β ^ 2 + 2 * (1 - r ^ 2)) := by
  rw [eq_div_iff hden, sub_mul, add_mul, div_mul_cancel₀ _ hden]; ring

/-- Nonnegativity of `invariantPhi` when `0 ≤ lam`. -/
theorem invariantPhi_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (β r : ℝ) :
    0 ≤ invariantPhi lam β r := by
  rw [invariantPhi_def]; exact mul_nonneg hlam (Real.sqrt_nonneg _)

/-- Positivity of `invariantPhi` when `0 < lam` and `|r| ≤ 1`. -/
theorem invariantPhi_pos {lam : ℝ} (hlam : 0 < lam) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) :
    0 < invariantPhi lam β r := by
  rw [invariantPhi_def]
  have hrb : -1 ≤ r ∧ r ≤ 1 := abs_le.mp hr
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hrb.1, hrb.2]
  have hrad : 0 < r ^ 2 + (1 - r ^ 2) ^ 2 / (β ^ 2 + 2 * (1 - r ^ 2)) := by
    by_cases h1 : r ^ 2 = 1
    · rw [h1, sub_self, zero_pow two_ne_zero, zero_div, add_zero]; exact zero_lt_one
    · have hr2_lt : r ^ 2 < 1 := lt_of_le_of_ne hr2 h1
      have hden : 0 < β ^ 2 + 2 * (1 - r ^ 2) := by nlinarith [sq_nonneg β]
      have hfrac : 0 < (1 - r ^ 2) ^ 2 / (β ^ 2 + 2 * (1 - r ^ 2)) :=
        div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h1))) hden
      linarith [sq_nonneg r]
  exact mul_pos hlam (Real.sqrt_pos.mpr hrad)

/-- Upper bound `invariantPhi lam β r ≤ lam` for `0 ≤ lam` and `|r| ≤ 1`. -/
theorem invariantPhi_le_lam {lam : ℝ} (hlam : 0 ≤ lam) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) :
    invariantPhi lam β r ≤ lam := by
  rw [invariantPhi_def]
  have hrb : -1 ≤ r ∧ r ≤ 1 := abs_le.mp hr
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hrb.1, hrb.2]
  have hrad : r ^ 2 + (1 - r ^ 2) ^ 2 / (β ^ 2 + 2 * (1 - r ^ 2)) ≤ 1 := by
    by_cases h1 : r ^ 2 = 1
    · rw [h1, sub_self, zero_pow two_ne_zero, zero_div, add_zero]
    · have hr2_lt : r ^ 2 < 1 := lt_of_le_of_ne hr2 h1
      have hden : 0 < β ^ 2 + 2 * (1 - r ^ 2) := by nlinarith [sq_nonneg β]
      rw [← sub_nonneg, one_sub_radicand_eq β r hden.ne']; positivity
  simpa using mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) hlam

/-- Strict Red Queen bound `invariantPhi lam β r < lam` for `0 < lam` and `r ∈ (-1, 1)`. -/
theorem invariantPhi_lt_lam {lam : ℝ} (hlam : 0 < lam) (β : ℝ) {r : ℝ}
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) : invariantPhi lam β r < lam := by
  rw [invariantPhi_def]
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hden : 0 < β ^ 2 + 2 * (1 - r ^ 2) := by nlinarith [sq_nonneg β]
  have hrad : r ^ 2 + (1 - r ^ 2) ^ 2 / (β ^ 2 + 2 * (1 - r ^ 2)) < 1 := by
    rw [← sub_pos, one_sub_radicand_eq β r hden.ne']
    have h1r : 0 < 1 - r ^ 2 := sub_pos.mpr hr2
    positivity
  simpa using mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) hrad) hlam

/-- Strict bound `invariantPhi lam β r < 1` for `r ∈ (-1, 1)` and `lam ∈ [0, 1]`. -/
theorem invariantPhi_lt_one {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (β : ℝ) {r : ℝ}
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    invariantPhi lam β r < 1 := by
  by_cases hlam : lam = 0
  · subst hlam
    simp
  · exact (invariantPhi_lt_lam (lt_of_le_of_ne hlam0 (Ne.symm hlam)) β hr).trans_le hlam1

/-- Strict bound `invariantPhi lam β r < 1` for `|r| ≤ 1`, `lam ∈ [0, 1]`, when `lam < 1` or
`|r| < 1`. -/
theorem invariantPhi_lt_one_of_le_one {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (β : ℝ)
    {r : ℝ} (hr : |r| ≤ 1) (hstrict : lam < 1 ∨ |r| < 1) :
    invariantPhi lam β r < 1 := by
  rcases hstrict with hlt | hrlt
  · exact (invariantPhi_le_lam hlam0 β hr).trans_lt hlt
  · exact invariantPhi_lt_one hlam0 hlam1 β (abs_lt.mp hrlt)

private theorem abs_transitionPsi_eq_mul_sqrt {lam : ℝ} (hlam : 0 ≤ lam) (β r K η σ : ℝ) :
    |transitionPsi lam β r K η σ| =
      lam * Real.sqrt (transitionNum r K η σ ^ 2 / preScalingVar β r K η σ) := by
  rw [transitionPsi_def, abs_div, abs_mul, abs_of_nonneg hlam, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_div_assoc]

/-- Global bound `|transitionPsi lam β r K η σ| ≤ invariantPhi lam β r` across all signs
`r ∈ (-1, 1)` whenever `0 ≤ lam`, `η ∈ [0, 1)`, `σ > 0`, and `K : ℝ`. -/
theorem abs_transitionPsi_le_invariantPhi {lam : ℝ} (hlam : 0 ≤ lam) (β : ℝ) {r η σ : ℝ}
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hη : η ∈ Set.Ico (0 : ℝ) 1) (hσ : 0 < σ) (K : ℝ) :
    |transitionPsi lam β r K η σ| ≤ invariantPhi lam β r := by
  rw [abs_transitionPsi_eq_mul_sqrt hlam β r K η σ, invariantPhi_def, ← maxKVarRatio_self β η hr]
  apply mul_le_mul_of_nonneg_left _ hlam
  exact Real.sqrt_le_sqrt ((sq_transitionNum_div_preScalingVar_le β K hσ hr hη).trans
    (maxKVarRatio_le_self β σ hr hη))

/-- Strict global bound `|transitionPsi lam β r K η σ| < invariantPhi lam β r` whenever
`0 < lam`, `r ∈ (-1, 1)`, `η ∈ [0, 1)`, `σ > 0`, and `σ ≠ r`. -/
theorem abs_transitionPsi_lt_invariantPhi_of_ne {lam : ℝ} (hlam : 0 < lam) (β : ℝ) {r η σ : ℝ}
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hη : η ∈ Set.Ico (0 : ℝ) 1) (hσ : 0 < σ) (hσr : σ ≠ r)
    (K : ℝ) :
    |transitionPsi lam β r K η σ| < invariantPhi lam β r := by
  rw [abs_transitionPsi_eq_mul_sqrt hlam.le β r K η σ, invariantPhi_def,
    ← maxKVarRatio_self β η hr]
  apply mul_lt_mul_of_pos_left _ hlam
  have hvar := preScalingVar_pos β K hσ (abs_lt.mpr hr).le hη
  apply Real.sqrt_lt_sqrt (div_nonneg (sq_nonneg _) hvar.le)
  exact (sq_transitionNum_div_preScalingVar_le β K hσ hr hη).trans_lt
    (maxKVarRatio_lt_self_of_ne β hr hη hσr)

/-- Bound at degenerate dispersion `σ = 0`: `|transitionPsi lam β r K η 0| ≤ invariantPhi lam β 0`
for `0 ≤ lam`, `r ∈ (-1, 1)`, `η ∈ [0, 1)`, and `K > 0`. -/
theorem abs_transitionPsi_zero_sigma_le {lam : ℝ} (hlam : 0 ≤ lam) (β : ℝ) {r η K : ℝ}
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hη : η ∈ Set.Ico (0 : ℝ) 1) (hK : 0 < K) :
    |transitionPsi lam β r K η 0| ≤ invariantPhi lam β 0 := by
  rw [abs_transitionPsi_eq_mul_sqrt hlam β r K η 0, invariantPhi_zero_r]
  have hden0 : 0 < β ^ 2 + 2 := by positivity
  have hphi0 : lam / Real.sqrt (β ^ 2 + 2) = lam * Real.sqrt (1 / (β ^ 2 + 2)) := by
    rw [one_div, Real.sqrt_inv, ← div_eq_mul_inv]
  rw [hphi0]
  apply mul_le_mul_of_nonneg_left _ hlam
  apply Real.sqrt_le_sqrt
  rw [transitionNum_zero_sigma, preScalingVar_zero_sigma]
  have hK2 : K ^ 2 ≠ 0 := pow_ne_zero 2 hK.ne'
  have ht_eq : (K * (1 - η * r ^ 2)) ^ 2 / (K ^ 2 * (β ^ 2 + 2 * (1 - η * r ^ 2))) =
      (1 - η * r ^ 2) ^ 2 / (β ^ 2 + 2 * (1 - η * r ^ 2)) := by field_simp [hK2]
  rw [ht_eq]
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have ht_le : 1 - η * r ^ 2 ≤ 1 := by nlinarith [hη.1, sq_nonneg r]
  have ht_pos : 0 < 1 - η * r ^ 2 := by nlinarith [hη.1, hη.2, sq_nonneg r]
  have hden_t : 0 < β ^ 2 + 2 * (1 - η * r ^ 2) := by positivity
  rw [div_le_div_iff₀ hden_t hden0, one_mul]
  have hsq : (1 - η * r ^ 2) ^ 2 ≤ 1 := by nlinarith
  have hβ : (1 - η * r ^ 2) ^ 2 * β ^ 2 ≤ β ^ 2 := mul_le_of_le_one_left (sq_nonneg β) hsq
  nlinarith

/-- Strict increase of `invariantPhi` away from `0`: `invariantPhi lam β 0 < invariantPhi lam β r`
when `0 < lam`, `r ∈ (-1, 1)`, and `r ≠ 0`. -/
theorem invariantPhi_zero_lt {lam : ℝ} (hlam : 0 < lam) (β : ℝ) {r : ℝ}
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hr0 : r ≠ 0) :
    invariantPhi lam β 0 < invariantPhi lam β r := by
  rw [invariantPhi_zero_r, invariantPhi_def]
  have hden0 : 0 < β ^ 2 + 2 := by positivity
  rw [div_eq_mul_inv, ← Real.sqrt_inv]
  apply mul_lt_mul_of_pos_left _ hlam
  apply Real.sqrt_lt_sqrt (inv_nonneg.mpr hden0.le)
  rw [← one_div]
  have hr2_lt : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
  have hden_r : 0 < β ^ 2 + 2 * (1 - r ^ 2) := by nlinarith [sq_nonneg β]
  rw [div_lt_iff₀ hden0]
  have hmul : (r ^ 2 + (1 - r ^ 2) ^ 2 / (β ^ 2 + 2 * (1 - r ^ 2))) * (β ^ 2 + 2) - 1 =
      r ^ 2 * (β ^ 4 + (2 - r ^ 2) * β ^ 2 + 2 * (1 - r ^ 2)) /
        (β ^ 2 + 2 * (1 - r ^ 2)) := by field_simp [hden_r.ne']; ring
  have h2r : 0 < 2 - r ^ 2 := by linarith
  have h1r : 0 < 1 - r ^ 2 := by linarith
  have hpos : 0 < r ^ 2 * (β ^ 4 + (2 - r ^ 2) * β ^ 2 + 2 * (1 - r ^ 2)) /
      (β ^ 2 + 2 * (1 - r ^ 2)) := by positivity
  linarith

/-- Strict bound `|transitionPsi lam β r K η 0| < invariantPhi lam β r` at `σ = 0` when
`0 < lam`, `r ∈ (-1, 1)`, `r ≠ 0`, `η ∈ [0, 1)`, and `K > 0`. -/
theorem abs_transitionPsi_zero_sigma_lt_invariantPhi {lam : ℝ} (hlam : 0 < lam) (β : ℝ)
    {r η K : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hr0 : r ≠ 0) (hη : η ∈ Set.Ico (0 : ℝ) 1)
    (hK : 0 < K) :
    |transitionPsi lam β r K η 0| < invariantPhi lam β r :=
  (abs_transitionPsi_zero_sigma_le hlam.le β hr hη hK).trans_lt (invariantPhi_zero_lt hlam β hr hr0)

/-- Equality `transitionPsi lam β 0 K η 0 = invariantPhi lam β 0` for `K > 0`. -/
theorem transitionPsi_zero_r_zero_sigma_eq {lam β K η : ℝ} (hK : 0 < K) :
    transitionPsi lam β 0 K η 0 = invariantPhi lam β 0 := by
  rw [transitionPsi_zero_r_zero_sigma hK, invariantPhi_zero_r]

/-- Strict inequality `transitionPsi lam β 0 K η σ < invariantPhi lam β 0` when `0 < lam`,
`η ∈ [0, 1)`, and `σ > 0`. -/
theorem transitionPsi_zero_r_pos_sigma_lt {lam : ℝ} (hlam : 0 < lam) (β : ℝ) {η σ : ℝ}
    (hη : η ∈ Set.Ico (0 : ℝ) 1) (hσ : 0 < σ) (K : ℝ) :
    transitionPsi lam β 0 K η σ < invariantPhi lam β 0 := by
  have hr0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact (le_abs_self _).trans_lt (abs_transitionPsi_lt_invariantPhi_of_ne hlam β hr0 hη hσ hσ.ne' K)

/-! ### Optimal Filtering and Invariance Principle -/

/-- Positivity of the optimal Kalman gain `kalmanGainStar β r` for `r ∈ (-1, 1)`. -/
theorem kalmanGainStar_pos (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < kalmanGainStar β r := by
  rw [kalmanGainStar_def]
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h1r : 0 < 1 - r ^ 2 := sub_pos.mpr hr2
  positivity

/-- Positivity of the optimal scale `optimalScaleStar r` for `r > 0`. -/
theorem optimalScaleStar_pos {r : ℝ} (hr : 0 < r) : 0 < optimalScaleStar r := by simpa using hr

/-- At the signal-matched scale `σ = optimalScaleStar r`, `transitionPsi` eliminates `η`. -/
theorem transitionPsi_at_optimalScaleStar (lam β r K η : ℝ) :
    transitionPsi lam β r K η (optimalScaleStar r) =
      lam * (r ^ 2 + K * (1 - r ^ 2)) / Real.sqrt (r ^ 2 + K ^ 2 * (β ^ 2 + 2 * (1 - r ^ 2))) := by
  rw [optimalScaleStar_apply, transitionPsi_def, transitionNum_self, preScalingVar_self]

/-- Evaluating `transitionPsi` at `(kalmanGainStar β r, optimalScaleStar r)` yields `invariantPhi`
independently of `η`, for all `r ∈ (-1, 1)` and any `lam, β, η : ℝ`. -/
theorem transitionPsi_kalmanGainStar_optimalScaleStar (lam β : ℝ) {r : ℝ}
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (η : ℝ) :
    transitionPsi lam β r (kalmanGainStar β r) η (optimalScaleStar r) = invariantPhi lam β r := by
  rw [transitionPsi_at_optimalScaleStar, kalmanGainStar_def, invariantPhi_def]
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h1r : 0 < 1 - r ^ 2 := sub_pos.mpr hr2
  have hD : 0 < β ^ 2 + 2 * (1 - r ^ 2) := by nlinarith [sq_nonneg β]
  have hD2 : 2 * (1 - r ^ 2) + β ^ 2 = β ^ 2 + 2 * (1 - r ^ 2) := by ring
  rw [hD2]
  set D := β ^ 2 + 2 * (1 - r ^ 2)
  set S := r ^ 2 + (1 - r ^ 2) ^ 2 / D
  have hS : 0 < S := by
    have hfrac : 0 < (1 - r ^ 2) ^ 2 / D := div_pos (sq_pos_of_ne_zero h1r.ne') hD
    linarith [sq_nonneg r]
  have hnum : r ^ 2 + (1 - r ^ 2) / D * (1 - r ^ 2) = S := by dsimp [S]; ring
  have hden : r ^ 2 + ((1 - r ^ 2) / D) ^ 2 * D = S := by dsimp [S]; field_simp [hD.ne']
  rw [hnum, hden]
  have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  rw [div_eq_iff hsqrt_pos.ne', mul_assoc, Real.mul_self_sqrt hS.le]

/-- Global optimality (`IsMaxOn`) of `(kalmanGainStar β r, optimalScaleStar r)` on `(0, ∞)²`
for `0 ≤ lam`, `r ∈ (0, 1)`, and `η ∈ [0, 1)`. -/
theorem transitionPsi_isMaxOn {lam : ℝ} (hlam : 0 ≤ lam) (β : ℝ) {r η : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    IsMaxOn (fun p : ℝ × ℝ ↦ transitionPsi lam β r p.1 η p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} (kalmanGainStar β r, optimalScaleStar r) := by
  intro p hp
  have hr' : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  dsimp only
  rw [transitionPsi_kalmanGainStar_optimalScaleStar lam β hr' η]
  exact (le_abs_self _).trans (abs_transitionPsi_le_invariantPhi hlam β hr' hη hp.2 p.1)

/-- Equality `transitionPsi lam β r K η σ = invariantPhi lam β r` on `σ > 0` holds if and only
if `(K, σ) = (kalmanGainStar β r, optimalScaleStar r)` when `0 < lam`, `r ∈ (0, 1)`, and
`η ∈ [0, 1)`. -/
theorem transitionPsi_eq_invariantPhi_iff_of_pos {lam : ℝ} (hlam : 0 < lam) (β : ℝ)
    {r η K σ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ico (0 : ℝ) 1) (hσ : 0 < σ) :
    transitionPsi lam β r K η σ = invariantPhi lam β r ↔
      K = kalmanGainStar β r ∧ σ = optimalScaleStar r := by
  have hr' : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hσr : σ = r := by
      by_contra hne
      have hlt := abs_transitionPsi_lt_invariantPhi_of_ne hlam β hr' hη hσ hne K
      linarith [le_abs_self (transitionPsi lam β r K η σ)]
    rw [hσr] at heq hσ
    have hvar := preScalingVar_pos β K hσ (abs_lt.mpr hr').le hη
    have hsq_eq : transitionPsi lam β r K η r ^ 2 = invariantPhi lam β r ^ 2 := by rw [heq]
    have hratio : transitionNum r K η r ^ 2 / preScalingVar β r K η r = maxKVarRatio β r η r := by
      rw [maxKVarRatio_self β η hr']
      rw [transitionPsi_def, invariantPhi_def, div_pow, mul_pow, Real.sq_sqrt hvar.le] at hsq_eq
      have hD : 0 < β ^ 2 + 2 * (1 - r ^ 2) := by nlinarith [sq_nonneg r, hr.2, sq_nonneg β]
      have hrad : 0 ≤ r ^ 2 + (1 - r ^ 2) ^ 2 / (β ^ 2 + 2 * (1 - r ^ 2)) := by positivity
      rw [mul_pow, Real.sq_sqrt hrad] at hsq_eq
      have hmul : lam ^ 2 * (transitionNum r K η r ^ 2 / preScalingVar β r K η r) =
          lam ^ 2 * (r ^ 2 + (1 - r ^ 2) ^ 2 / (β ^ 2 + 2 * (1 - r ^ 2))) := by
        linarith [show lam ^ 2 * (transitionNum r K η r ^ 2 / preScalingVar β r K η r) =
            lam ^ 2 * transitionNum r K η r ^ 2 / preScalingVar β r K η r by ring]
      exact mul_left_cancel₀ (pow_ne_zero 2 hlam.ne') hmul
    have hKeq := (sq_transitionNum_div_preScalingVar_eq_iff_optKForSigma β K hσ
      ⟨hr.1.le, hr.2⟩ hη).mp hratio
    rw [optKForSigma_self hr.1.ne'] at hKeq
    exact ⟨hKeq, hσr⟩
  · rintro ⟨rfl, rfl⟩
    exact transitionPsi_kalmanGainStar_optimalScaleStar lam β hr' η

/-- Existence and uniqueness of the global maximizer `(kalmanGainStar β r, optimalScaleStar r)`
on `(0, ∞)²` for `0 < lam`, `r ∈ (0, 1)`, and `η ∈ [0, 1)`. -/
theorem transitionPsi_existsUnique_maximizer {lam : ℝ} (hlam : 0 < lam) (β : ℝ) {r η : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    ∃! p : ℝ × ℝ, p ∈ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} ∧
      IsMaxOn (fun q : ℝ × ℝ ↦ transitionPsi lam β r q.1 η q.2)
        {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} p := by
  have hr' : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  refine ⟨(kalmanGainStar β r, optimalScaleStar r), ?_, ?_⟩
  · exact ⟨⟨kalmanGainStar_pos β hr', optimalScaleStar_pos hr.1⟩,
      transitionPsi_isMaxOn hlam.le β hr hη⟩
  · rintro ⟨K, σ⟩ ⟨⟨hK, hσ⟩, hmax⟩
    have hopt : (kalmanGainStar β r, optimalScaleStar r) ∈ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} :=
      ⟨kalmanGainStar_pos β hr', optimalScaleStar_pos hr.1⟩
    have h1 := hmax hopt
    have h2 := (transitionPsi_isMaxOn hlam.le β hr hη) ⟨hK, hσ⟩
    have heq : transitionPsi lam β r K η σ = invariantPhi lam β r := by
      rw [← transitionPsi_kalmanGainStar_optimalScaleStar lam β hr' η]
      exact le_antisymm h2 h1
    rcases (transitionPsi_eq_invariantPhi_iff_of_pos hlam β hr hη hσ).mp heq with ⟨hK_eq, hσ_eq⟩
    exact Prod.ext hK_eq hσ_eq

/-- Non-uniqueness of maximizers at the degenerate persistence `lam = 0`. -/
theorem not_existsUnique_maximizer_transitionPsi_zero_lam (β r η : ℝ) :
    ¬ ∃! p : ℝ × ℝ, p ∈ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} ∧
      IsMaxOn (fun q : ℝ × ℝ ↦ transitionPsi 0 β r q.1 η q.2)
        {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} p := by
  rintro ⟨p, _, hp_uniq⟩
  have h1 : (1, 1) ∈ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} ∧
      IsMaxOn (fun q : ℝ × ℝ ↦ transitionPsi 0 β r q.1 η q.2)
        {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} (1, 1) :=
    ⟨⟨zero_lt_one, zero_lt_one⟩, fun q _ ↦ by simp⟩
  have h2 : (2, 1) ∈ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} ∧
      IsMaxOn (fun q : ℝ × ℝ ↦ transitionPsi 0 β r q.1 η q.2)
        {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} (2, 1) :=
    ⟨⟨by norm_num, zero_lt_one⟩, fun q _ ↦ by simp⟩
  have heq : ((1 : ℝ), (1 : ℝ)) = (2, 1) :=
    (hp_uniq (1, 1) h1).trans (hp_uniq (2, 1) h2).symm
  exact absurd (congrArg Prod.fst heq) (by norm_num)

end Papers.arxiv_2512_22038.MeanFieldRating
