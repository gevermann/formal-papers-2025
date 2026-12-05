module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjoerd Dirksen, Felix Krahmer, Patricia
   Römer, Palina Salanevich, "Spectral method for low-dose Poisson and Bernoulli phase
   retrieval", arXiv:2502.13263 (v1), https://arxiv.org/abs/2502.13263. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13263.DeviationBound
public import Papers.arxiv_2502_13263.Models

/-!
# Spectral Recovery Guarantees and Sampling Complexity

This module formalizes Theorem `thm: recovery_guarantee` and the subsequent sampling-complexity
remarks (Section 3, lines 746–853 of `arXiv:2502.13263v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_13263.phaselessDist_sq_div_norm_sq_le_poisson`,
  `Papers.arxiv_2502_13263.phaselessDist_sq_div_norm_sq_le_bernoulli`:
  deterministic perturbation bounds relating the relative squared phaseless error
  `phaselessDist x₀ x ^ 2 / ‖x‖ ^ 2` of any normalized leading eigenvector `x₀` of `Y`
  to the operator-norm deviation `‖Y - 𝔼[Y]‖`.
- `Papers.arxiv_2502_13263.recovery_guarantee_poisson`,
  `Papers.arxiv_2502_13263.recovery_guarantee_bernoulli`:
  Theorem `\label{thm: recovery_guarantee}` for the Poisson and Bernoulli phase retrieval models.
- `Papers.arxiv_2502_13263.sampling_complexity_poisson`,
  `Papers.arxiv_2502_13263.sampling_complexity_bernoulli`:
  sufficiency of the sample complexity regimes `\eqref{eq: sampling complexity poisson}` and
  `\eqref{eq: sampling complexity bernoulli}` for achieving relative error `≤ ε`.
- `Papers.arxiv_2502_13263.bernoulli_complexity_factor_ge_twenty_seven`,
  `Papers.arxiv_2502_13263.bernoulli_complexity_factor_at_one`:
  optimality of the unit radiation dose `α = 1` minimizing `(2 α + 1) ^ 3 / α ^ 2` at `27`.

## Source correspondence

- `spectral_method_for_poisson_and_bernoulli_PR.tex`:
  - Section 3, Theorem `\label{thm: recovery_guarantee}` (lines 746–831):
    `phaselessDist_sq_div_norm_sq_le_poisson`, `phaselessDist_sq_div_norm_sq_le_bernoulli`,
    `recovery_guarantee_poisson`, `recovery_guarantee_bernoulli`.
  - Section 3, Remark and equations `\eqref{eq: sampling complexity poisson}`–
    `\eqref{eq: sampling complexity bernoulli}` (lines 834–853):
    `sampling_complexity_poisson`, `sampling_complexity_bernoulli`,
    `bernoulli_complexity_factor_ge_twenty_seven`, `bernoulli_complexity_factor_at_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_13263

open MeasureTheory ProbabilityTheory Real
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Deterministic spectral perturbation bounds -/

section DeterministicPerturbation

/-- Rayleigh-quotient lower bound on the leading eigenvalue of a Hermitian matrix `Y`:
`⟪x, Y x⟫ / ‖x‖ ^ 2 ≤ λ₀(Y)` for any `x ≠ 0`. -/
theorem leadingEigenvalue_ge_rayleigh {n : ℕ} (hn : 0 < n)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsHermitian)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ⟪x, Y.toEuclideanLin x⟫ / ‖x‖ ^ 2 ≤ leadingEigenvalue hn Y := by
  have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  rw [div_le_iff₀ hx2]
  exact inner_le_leadingEigenvalue_mul_norm_sq hn hY x

/-- Quadratic-form comparison between a normalized leading eigenvector `x₀` of `Y` and `x`
with respect to a reference matrix `E`:
`⟪x₀, E x₀⟫ ≥ ⟪x, E x⟫ - 2 ‖x‖ ^ 2 ‖Y - E‖`. -/
theorem isLeadingSpectralEstimate_quadratic_lower_bound {n : ℕ} (hn : 0 < n)
    {Y E : Matrix (Fin n) (Fin n) ℝ} {x x₀ : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hx₀ : IsLeadingSpectralEstimate hn Y x x₀) :
    ⟪x, E.toEuclideanLin x⟫ - 2 * ‖x‖ ^ 2 * ‖Y - E‖ ≤ ⟪x₀, E.toEuclideanLin x₀⟫ := by
  have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hY_sub_E : ∀ z : EuclideanSpace ℝ (Fin n),
      (Y - E).toEuclideanLin z = Y.toEuclideanLin z - E.toEuclideanLin z := fun z ↦ by
    rw [map_sub, LinearMap.sub_apply]
  have hbound_x₀ : |⟪x₀, Y.toEuclideanLin x₀⟫ - ⟪x₀, E.toEuclideanLin x₀⟫| ≤
      ‖Y - E‖ * ‖x‖ ^ 2 := by
    have hdiff : ⟪x₀, Y.toEuclideanLin x₀⟫ - ⟪x₀, E.toEuclideanLin x₀⟫ =
        ⟪x₀, (Y - E).toEuclideanLin x₀⟫ := by
      rw [hY_sub_E, inner_sub_right]
    rw [hdiff, ← hx₀.norm_sq_eq]
    exact abs_inner_toEuclideanLin_self_le (Y - E) x₀
  have hbound_x : |⟪x, Y.toEuclideanLin x⟫ - ⟪x, E.toEuclideanLin x⟫| ≤
      ‖Y - E‖ * ‖x‖ ^ 2 := by
    have hdiff : ⟪x, Y.toEuclideanLin x⟫ - ⟪x, E.toEuclideanLin x⟫ =
        ⟪x, (Y - E).toEuclideanLin x⟫ := by
      rw [hY_sub_E, inner_sub_right]
    rw [hdiff]
    exact abs_inner_toEuclideanLin_self_le (Y - E) x
  have hray : ⟪x, Y.toEuclideanLin x⟫ ≤ leadingEigenvalue hn Y * ‖x‖ ^ 2 :=
    inner_le_leadingEigenvalue_mul_norm_sq hn hx₀.isHermitian x
  have h1 : leadingEigenvalue hn Y * ‖x‖ ^ 2 - ‖Y - E‖ * ‖x‖ ^ 2 ≤
      ⟪x₀, E.toEuclideanLin x₀⟫ := by
    have habs := (abs_le.mp hbound_x₀).2
    rw [hx₀.inner_self_eq] at habs
    linarith
  have h2 : ⟪x, E.toEuclideanLin x⟫ - ‖Y - E‖ * ‖x‖ ^ 2 ≤ ⟪x, Y.toEuclideanLin x⟫ := by
    have habs := (abs_le.mp hbound_x).1
    linarith
  linarith

/-- Alignment lower bound for the Poisson model:
`⟪x₀, x⟫ ^ 2 ≥ ‖x‖ ^ 4 - ‖x‖ ^ 2 * ‖Y - expectedPoissonMatrix x‖`. -/
theorem abs_inner_sq_ge_poisson {n : ℕ} (hn : 0 < n)
    {Y : Matrix (Fin n) (Fin n) ℝ} {x x₀ : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hx₀ : IsLeadingSpectralEstimate hn Y x x₀) :
    ‖x‖ ^ 4 - ‖x‖ ^ 2 * ‖Y - expectedPoissonMatrix x‖ ≤ ⟪x₀, x⟫ ^ 2 := by
  have hq := isLeadingSpectralEstimate_quadratic_lower_bound hn hx hx₀
    (E := expectedPoissonMatrix x)
  rw [inner_toEuclideanLin_expectedPoissonMatrix x x,
    inner_toEuclideanLin_expectedPoissonMatrix x x₀, hx₀.norm_sq_eq,
    real_inner_comm x₀ x] at hq
  have h4 : ⟪x, x⟫ ^ 2 = ‖x‖ ^ 4 := by
    rw [real_inner_self_eq_norm_sq]; ring
  rw [h4] at hq
  linarith

/-- Deterministic relative error bound for the Poisson model: for any normalized leading
eigenvector `x₀` of `Y` and `x ≠ 0`,
`phaselessDist x₀ x ^ 2 / ‖x‖ ^ 2 ≤ 2 * ‖Y - expectedPoissonMatrix x‖ / ‖x‖ ^ 2`. -/
theorem phaselessDist_sq_div_norm_sq_le_poisson {n : ℕ} (hn : 0 < n)
    {Y : Matrix (Fin n) (Fin n) ℝ} {x x₀ : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hx₀ : IsLeadingSpectralEstimate hn Y x x₀) :
    phaselessDist x₀ x ^ 2 / ‖x‖ ^ 2 ≤
      2 * ‖Y - expectedPoissonMatrix x‖ / ‖x‖ ^ 2 := by
  set α : ℝ := ‖x‖ ^ 2
  set δ : ℝ := ‖Y - expectedPoissonMatrix x‖
  have hα : 0 < α := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hdist : phaselessDist x₀ x ^ 2 = 2 * α - 2 * |⟪x₀, x⟫| :=
    phaselessDist_sq_eq_of_norm_eq hx₀.norm_eq
  suffices hnum : phaselessDist x₀ x ^ 2 ≤ 2 * δ from
    div_le_div_of_nonneg_right hnum hα.le
  by_cases hδα : α < δ
  · linarith [abs_nonneg ⟪x₀, x⟫]
  · push Not at hδα
    have hinner_sq : (α - δ) ^ 2 ≤ |⟪x₀, x⟫| ^ 2 := by
      rw [sq_abs]
      have halign := abs_inner_sq_ge_poisson hn hx hx₀
      have hα2 : α ^ 2 = ‖x‖ ^ 4 := by dsimp only [α]; ring
      have halign' : α ^ 2 - α * δ ≤ ⟪x₀, x⟫ ^ 2 := by
        simpa only [α, δ, hα2] using halign
      have hnonneg : 0 ≤ δ * (α - δ) :=
        mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hδα)
      linarith [show (α - δ) ^ 2 = (α ^ 2 - α * δ) - δ * (α - δ) by ring]
    have habs_ge : α - δ ≤ |⟪x₀, x⟫| := by
      have hsq : Real.sqrt ((α - δ) ^ 2) ≤ Real.sqrt (|⟪x₀, x⟫| ^ 2) :=
        Real.sqrt_le_sqrt hinner_sq
      rwa [Real.sqrt_sq (sub_nonneg.mpr hδα), Real.sqrt_sq (abs_nonneg _)] at hsq
    linarith

/-- Alignment lower bound for the Bernoulli model:
`⟪x₀, x⟫ ^ 2 ≥ ‖x‖ ^ 4 - ‖x‖ ^ 2 * (2 ‖x‖ ^ 2 + 1) ^ (3 / 2) * ‖Y - expectedBernoulliMatrix x‖`. -/
theorem abs_inner_sq_ge_bernoulli {n : ℕ} (hn : 0 < n)
    {Y : Matrix (Fin n) (Fin n) ℝ} {x x₀ : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hx₀ : IsLeadingSpectralEstimate hn Y x x₀) :
    ‖x‖ ^ 4 - ‖x‖ ^ 2 * (2 * ‖x‖ ^ 2 + 1) ^ ((3 : ℝ) / 2) *
      ‖Y - expectedBernoulliMatrix x‖ ≤ ⟪x₀, x⟫ ^ 2 := by
  have hq := isLeadingSpectralEstimate_quadratic_lower_bound hn hx hx₀
    (E := expectedBernoulliMatrix x)
  rw [inner_toEuclideanLin_expectedBernoulliMatrix x x,
    inner_toEuclideanLin_expectedBernoulliMatrix x x₀, hx₀.norm_sq_eq,
    real_inner_comm x₀ x] at hq
  set s : ℝ := (2 * ‖x‖ ^ 2 + 1) ^ ((3 : ℝ) / 2)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  have hcancel : (2 / s) * ⟪x₀, x⟫ ^ 2 ≥ (2 / s) * ‖x‖ ^ 4 - 2 * ‖x‖ ^ 2 *
      ‖Y - expectedBernoulliMatrix x‖ := by
    have h4 : ⟪x, x⟫ ^ 2 = ‖x‖ ^ 4 := by
      rw [real_inner_self_eq_norm_sq]; ring
    rw [h4] at hq
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcancel (by positivity : 0 ≤ s / 2)
  have hleft : (s / 2) * ((2 / s) * ‖x‖ ^ 4 - 2 * ‖x‖ ^ 2 *
      ‖Y - expectedBernoulliMatrix x‖) =
      ‖x‖ ^ 4 - ‖x‖ ^ 2 * s * ‖Y - expectedBernoulliMatrix x‖ := by
    field_simp
  have hright : (s / 2) * ((2 / s) * ⟪x₀, x⟫ ^ 2) = ⟪x₀, x⟫ ^ 2 := by
    field_simp
  linarith

/-- Deterministic relative error bound for the Bernoulli model: for any normalized leading
eigenvector `x₀` of `Y` and `x ≠ 0`,
`phaselessDist x₀ x ^ 2 / ‖x‖ ^ 2 ≤
  2 ((2 ‖x‖ ^ 2 + 1) ^ (3 / 2) / ‖x‖ ^ 2) ‖Y - expectedBernoulliMatrix x‖`. -/
theorem phaselessDist_sq_div_norm_sq_le_bernoulli {n : ℕ} (hn : 0 < n)
    {Y : Matrix (Fin n) (Fin n) ℝ} {x x₀ : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hx₀ : IsLeadingSpectralEstimate hn Y x x₀) :
    phaselessDist x₀ x ^ 2 / ‖x‖ ^ 2 ≤
      2 * ((2 * ‖x‖ ^ 2 + 1) ^ ((3 : ℝ) / 2) / ‖x‖ ^ 2) *
        ‖Y - expectedBernoulliMatrix x‖ := by
  set α : ℝ := ‖x‖ ^ 2
  set s : ℝ := (2 * α + 1) ^ ((3 : ℝ) / 2)
  set δ : ℝ := ‖Y - expectedBernoulliMatrix x‖
  have hα : 0 < α := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hs : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  have hdist : phaselessDist x₀ x ^ 2 = 2 * α - 2 * |⟪x₀, x⟫| :=
    phaselessDist_sq_eq_of_norm_eq hx₀.norm_eq
  suffices hnum : phaselessDist x₀ x ^ 2 ≤ 2 * s * δ by
    calc
      phaselessDist x₀ x ^ 2 / α ≤ (2 * s * δ) / α := div_le_div_of_nonneg_right hnum hα.le
      _ = 2 * (s / α) * δ := by ring
  by_cases hδα : α < s * δ
  · linarith [abs_nonneg ⟪x₀, x⟫]
  · push Not at hδα
    have hinner_sq : (α - s * δ) ^ 2 ≤ |⟪x₀, x⟫| ^ 2 := by
      rw [sq_abs]
      have halign := abs_inner_sq_ge_bernoulli hn hx hx₀
      have hα2 : α ^ 2 = ‖x‖ ^ 4 := by dsimp only [α]; ring
      have halign' : α ^ 2 - α * s * δ ≤ ⟪x₀, x⟫ ^ 2 := by
        simpa only [α, s, δ, hα2] using halign
      have hnonneg : 0 ≤ (s * δ) * (α - s * δ) :=
        mul_nonneg (mul_nonneg hs.le (norm_nonneg _)) (sub_nonneg.mpr hδα)
      linarith [show (α - s * δ) ^ 2 = (α ^ 2 - α * s * δ) - (s * δ) * (α - s * δ) by ring]
    have habs_ge : α - s * δ ≤ |⟪x₀, x⟫| := by
      have hsq : Real.sqrt ((α - s * δ) ^ 2) ≤ Real.sqrt (|⟪x₀, x⟫| ^ 2) :=
        Real.sqrt_le_sqrt hinner_sq
      rwa [Real.sqrt_sq (sub_nonneg.mpr hδα), Real.sqrt_sq (abs_nonneg _)] at hsq
    linarith

end DeterministicPerturbation

/-! ### High-probability recovery guarantees (Theorem `\label{thm: recovery_guarantee}`) -/

section RecoveryTheorem

/-- Theorem `\label{thm: recovery_guarantee}` (Poisson model, Section 3, lines 746–754 of
`arXiv:2502.13263v1`): let `m ≥ n log n` and `α = ‖x‖ ^ 2 > 0`. For any `β > 1`, there exist
constants `C_β, C'_β, c_β > 0` depending only on `β` such that with probability at least
`1 - n ^ (-β) - m * exp (-c_β * n) - m ^ (-β)`, any normalized leading eigenvector `x₀` of `Y`
satisfies
`phaselessDist x₀ x ^ 2 / ‖x‖ ^ 2 ≤ 2 C_β (1 + C'_β / α) log m √(log n) √(n / m)`. -/
theorem recovery_guarantee_poisson {β : ℝ} (hβ : 1 < β) :
    ∃ C_β C'_β c_β : ℝ, 0 < C_β ∧ 0 < C'_β ∧ 0 < c_β ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
        (hn : 0 < n) (_hm : (n : ℝ) * Real.log n ≤ m)
        {x : EuclideanSpace ℝ (Fin n)} (_hx : x ≠ 0)
        {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
        {x₀ : Ω → EuclideanSpace ℝ (Fin n)},
        IsPoissonPhaseRetrieval P x a y →
        (∀ ω, IsLeadingSpectralEstimate hn
          (spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω)) x (x₀ ω)) →
        1 - (n : ℝ) ^ (-β) - (m : ℝ) * Real.exp (-c_β * n) - (m : ℝ) ^ (-β) ≤
          P.real {ω | phaselessDist (x₀ ω) x ^ 2 / ‖x‖ ^ 2 ≤
            2 * C_β * (1 + C'_β / ‖x‖ ^ 2) * Real.log m * Real.sqrt (Real.log n) *
              Real.sqrt ((n : ℝ) / m)} := by
  obtain ⟨C_β, C'_β, c_β, hC, hC', hc, hdev⟩ := deviation_bound_poisson hβ
  refine ⟨C_β, C'_β, c_β, hC, hC', hc, ?_⟩
  intro Ω _ P m n hn hm x hx a y x₀ h hx₀
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hα : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hsub : {ω | ‖spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) -
      expectedPoissonMatrix x‖ ≤
      C_β * (‖x‖ ^ 2 + C'_β) * Real.log m * Real.sqrt (Real.log n) *
        Real.sqrt ((n : ℝ) / m)} ⊆
      {ω | phaselessDist (x₀ ω) x ^ 2 / ‖x‖ ^ 2 ≤
        2 * C_β * (1 + C'_β / ‖x‖ ^ 2) * Real.log m * Real.sqrt (Real.log n) *
          Real.sqrt ((n : ℝ) / m)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    calc
      phaselessDist (x₀ ω) x ^ 2 / ‖x‖ ^ 2
          ≤ 2 * ‖spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) -
              expectedPoissonMatrix x‖ / ‖x‖ ^ 2 :=
            phaselessDist_sq_div_norm_sq_le_poisson hn hx (hx₀ ω)
      _ ≤ 2 * (C_β * (‖x‖ ^ 2 + C'_β) * Real.log m * Real.sqrt (Real.log n) *
            Real.sqrt ((n : ℝ) / m)) / ‖x‖ ^ 2 := by gcongr
      _ = 2 * C_β * (1 + C'_β / ‖x‖ ^ 2) * Real.log m * Real.sqrt (Real.log n) *
            Real.sqrt ((n : ℝ) / m) := by
          field_simp
  exact (hdev hm h).trans (measureReal_mono hsub)

/-- Specialization of `recovery_guarantee_poisson` to the constructive leading-eigenvector
estimator `spectralEstimate`. -/
theorem recovery_guarantee_poisson_spectralEstimate {β : ℝ} (hβ : 1 < β) :
    ∃ C_β C'_β c_β : ℝ, 0 < C_β ∧ 0 < C'_β ∧ 0 < c_β ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
        (hn : 0 < n) (_hm : (n : ℝ) * Real.log n ≤ m)
        {x : EuclideanSpace ℝ (Fin n)} (_hx : x ≠ 0)
        {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ},
        IsPoissonPhaseRetrieval P x a y →
        1 - (n : ℝ) ^ (-β) - (m : ℝ) * Real.exp (-c_β * n) - (m : ℝ) ^ (-β) ≤
          P.real {ω | phaselessDist
            (spectralEstimate hn (spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω)) x) x ^ 2 /
              ‖x‖ ^ 2 ≤
            2 * C_β * (1 + C'_β / ‖x‖ ^ 2) * Real.log m * Real.sqrt (Real.log n) *
              Real.sqrt ((n : ℝ) / m)} := by
  obtain ⟨C_β, C'_β, c_β, hC, hC', hc, hrec⟩ := recovery_guarantee_poisson hβ
  exact ⟨C_β, C'_β, c_β, hC, hC', hc, fun {Ω} _ {P} {m n} hn hm {x} hx {a y} h ↦
    hrec hn hm (x := x) hx h fun ω ↦
      isLeadingSpectralEstimate_spectralEstimate hn (spectralMatrix_isHermitian _ _) x⟩

/-- Theorem `\label{thm: recovery_guarantee}` (Bernoulli model, Section 3, lines 755–761 of
`arXiv:2502.13263v1`): let `m ≥ n log n` and `α = ‖x‖ ^ 2 > 0`. For any `β > 1`, there exist
constants `C_β, c_β > 0` depending only on `β` such that with probability at least
`1 - n ^ (-β) - m * exp (-c_β * n)`, any normalized leading eigenvector `x₀` of `Y` satisfies
`phaselessDist x₀ x ^ 2 / ‖x‖ ^ 2 ≤ 2 C_β ((2 α + 1) ^ (3 / 2) / α) √(log n) √(n / m)`. -/
theorem recovery_guarantee_bernoulli {β : ℝ} (hβ : 1 < β) :
    ∃ C_β c_β : ℝ, 0 < C_β ∧ 0 < c_β ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
        (hn : 0 < n) (_hm : (n : ℝ) * Real.log n ≤ m)
        {x : EuclideanSpace ℝ (Fin n)} (_hx : x ≠ 0)
        {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
        {x₀ : Ω → EuclideanSpace ℝ (Fin n)},
        IsBernoulliPhaseRetrieval P x a y →
        (∀ ω, IsLeadingSpectralEstimate hn
          (spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω)) x (x₀ ω)) →
        1 - (n : ℝ) ^ (-β) - (m : ℝ) * Real.exp (-c_β * n) ≤
          P.real {ω | phaselessDist (x₀ ω) x ^ 2 / ‖x‖ ^ 2 ≤
            2 * C_β * ((2 * ‖x‖ ^ 2 + 1) ^ ((3 : ℝ) / 2) / ‖x‖ ^ 2) *
              Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)} := by
  obtain ⟨C_β, c_β, hC, hc, hdev⟩ := deviation_bound_bernoulli hβ
  refine ⟨C_β, c_β, hC, hc, ?_⟩
  intro Ω _ P m n hn hm x hx a y x₀ h hx₀
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hα : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hsub : {ω | ‖spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) -
      expectedBernoulliMatrix x‖ ≤
      C_β * Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)} ⊆
      {ω | phaselessDist (x₀ ω) x ^ 2 / ‖x‖ ^ 2 ≤
        2 * C_β * ((2 * ‖x‖ ^ 2 + 1) ^ ((3 : ℝ) / 2) / ‖x‖ ^ 2) *
          Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    calc
      phaselessDist (x₀ ω) x ^ 2 / ‖x‖ ^ 2
          ≤ 2 * ((2 * ‖x‖ ^ 2 + 1) ^ ((3 : ℝ) / 2) / ‖x‖ ^ 2) *
              ‖spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) -
                expectedBernoulliMatrix x‖ :=
            phaselessDist_sq_div_norm_sq_le_bernoulli hn hx (hx₀ ω)
      _ ≤ 2 * ((2 * ‖x‖ ^ 2 + 1) ^ ((3 : ℝ) / 2) / ‖x‖ ^ 2) *
            (C_β * Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)) := by gcongr
      _ = 2 * C_β * ((2 * ‖x‖ ^ 2 + 1) ^ ((3 : ℝ) / 2) / ‖x‖ ^ 2) *
            Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m) := by ring
  exact (hdev hm h).trans (measureReal_mono hsub)

/-- Specialization of `recovery_guarantee_bernoulli` to the constructive leading-eigenvector
estimator `spectralEstimate`. -/
theorem recovery_guarantee_bernoulli_spectralEstimate {β : ℝ} (hβ : 1 < β) :
    ∃ C_β c_β : ℝ, 0 < C_β ∧ 0 < c_β ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
        (hn : 0 < n) (_hm : (n : ℝ) * Real.log n ≤ m)
        {x : EuclideanSpace ℝ (Fin n)} (_hx : x ≠ 0)
        {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ},
        IsBernoulliPhaseRetrieval P x a y →
        1 - (n : ℝ) ^ (-β) - (m : ℝ) * Real.exp (-c_β * n) ≤
          P.real {ω | phaselessDist
            (spectralEstimate hn (spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω)) x) x ^ 2 /
              ‖x‖ ^ 2 ≤
            2 * C_β * ((2 * ‖x‖ ^ 2 + 1) ^ ((3 : ℝ) / 2) / ‖x‖ ^ 2) *
              Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)} := by
  obtain ⟨C_β, c_β, hC, hc, hrec⟩ := recovery_guarantee_bernoulli hβ
  exact ⟨C_β, c_β, hC, hc, fun {Ω} _ {P} {m n} hn hm {x} hx {a y} h ↦
    hrec hn hm (x := x) hx h fun ω ↦
      isLeadingSpectralEstimate_spectralEstimate hn (spectralMatrix_isHermitian _ _) x⟩

end RecoveryTheorem

/-! ### Sampling complexity remarks and unit-dose optimality (`α = 1`) -/

section SamplingComplexity

/-- Sampling complexity sufficiency `\eqref{eq: sampling complexity poisson}` (Section 3,
lines 836–841 of `arXiv:2502.13263v1`): if
`m / (log m) ^ 2 ≥ (2 C_β max(1, C'_β) / ε) ^ 2 * n log n * (1 + 1 / α) ^ 2`,
then the error upper bound in `recovery_guarantee_poisson` is at most `ε`. -/
theorem sampling_complexity_poisson {C_β C'_β α ε : ℝ}
    (hC : 0 < C_β) (hC' : 0 < C'_β) (hα : 0 < α) (hε : 0 < ε)
    {m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n)
    (hsample : (2 * C_β * max 1 C'_β / ε) ^ 2 * ((n : ℝ) * Real.log n) * (1 + 1 / α) ^ 2 ≤
      (m : ℝ) / Real.log m ^ 2) :
    2 * C_β * (1 + C'_β / α) * Real.log m * Real.sqrt (Real.log n) *
      Real.sqrt ((n : ℝ) / m) ≤ ε := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h1c : 1 + C'_β / α ≤ max 1 C'_β * (1 + 1 / α) := by
    have h1 : (1 : ℝ) ≤ max 1 C'_β := le_max_left _ _
    have h2 : C'_β ≤ max 1 C'_β := le_max_right _ _
    have hdiv : C'_β / α ≤ max 1 C'_β * (1 / α) := by
      rw [div_eq_mul_inv, one_div]
      exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hα.le)
    linarith [show max 1 C'_β * (1 + 1 / α) = max 1 C'_β * 1 + max 1 C'_β * (1 / α) by ring]
  have hsq : (2 * C_β * max 1 C'_β * (1 + 1 / α) * Real.log m *
      Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)) ^ 2 ≤ ε ^ 2 := by
    have hlogm2 : 0 ≤ Real.log m ^ 2 := sq_nonneg _
    by_cases hlogm0 : Real.log m = 0
    · simp [hlogm0, sq_nonneg ε]
    · have hlogm2_pos : 0 < Real.log m ^ 2 := sq_pos_of_ne_zero hlogm0
      have hmul := mul_le_mul_of_nonneg_right hsample hlogm2_pos.le
      rw [div_mul_cancel₀ _ hlogm2_pos.ne'] at hmul
      have hLHS : (2 * C_β * max 1 C'_β * (1 + 1 / α) * Real.log m *
          Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)) ^ 2 =
          ε ^ 2 * ((2 * C_β * max 1 C'_β / ε) ^ 2 * ((n : ℝ) * Real.log n) *
            (1 + 1 / α) ^ 2 * Real.log m ^ 2) / m := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt hlogn, Real.sq_sqrt (by positivity)]
        field_simp
      rw [hLHS, div_le_iff₀ hm_pos]
      nlinarith [sq_pos_of_pos hε]
  have hnonneg : 0 ≤ 2 * C_β * (1 + C'_β / α) * Real.log m *
      Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m) := by
    by_cases hm1 : m = 1
    · subst hm1; simp
    · have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
      have hlogm_pos : 0 < Real.log m := Real.log_pos hm_gt1
      positivity
  have hle_max : 2 * C_β * (1 + C'_β / α) * Real.log m *
      Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m) ≤
      2 * C_β * max 1 C'_β * (1 + 1 / α) * Real.log m *
        Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m) := by
    by_cases hm1 : m = 1
    · subst hm1; simp
    · have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
      have hlogm_pos : 0 < Real.log m := Real.log_pos hm_gt1
      have hprefix : 2 * C_β * (1 + C'_β / α) ≤ 2 * C_β * max 1 C'_β * (1 + 1 / α) := by
        rw [mul_assoc (2 * C_β)]
        exact mul_le_mul_of_nonneg_left h1c (by positivity)
      gcongr
  have habs := sq_le_sq.mp (hsq.trans (by ring_nf; rfl))
  rw [abs_of_nonneg (by
    by_cases hm1 : m = 1
    · subst hm1; simp
    · have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
      have hlogm_pos : 0 < Real.log m := Real.log_pos hm_gt1
      positivity), abs_of_pos hε] at habs
  exact hle_max.trans habs

/-- Sampling complexity sufficiency `\eqref{eq: sampling complexity bernoulli}` (Section 3,
lines 843–848 of `arXiv:2502.13263v1`): if
`m ≥ (2 C_β / ε) ^ 2 * n log n * ((2 α + 1) ^ 3 / α ^ 2)`, then the error upper bound in
`recovery_guarantee_bernoulli` is at most `ε`. -/
theorem sampling_complexity_bernoulli {C_β α ε : ℝ}
    (hC : 0 < C_β) (hα : 0 < α) (hε : 0 < ε)
    {m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n)
    (hsample : (2 * C_β / ε) ^ 2 * ((n : ℝ) * Real.log n) *
      ((2 * α + 1) ^ 3 / α ^ 2) ≤ m) :
    2 * C_β * ((2 * α + 1) ^ ((3 : ℝ) / 2) / α) *
      Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m) ≤ ε := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hpow3 : ((2 * α + 1) ^ ((3 : ℝ) / 2)) ^ 2 = (2 * α + 1) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsq : (2 * C_β * ((2 * α + 1) ^ ((3 : ℝ) / 2) / α) *
      Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)) ^ 2 ≤ ε ^ 2 := by
    have hLHS : (2 * C_β * ((2 * α + 1) ^ ((3 : ℝ) / 2) / α) *
        Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)) ^ 2 =
        ε ^ 2 * ((2 * C_β / ε) ^ 2 * ((n : ℝ) * Real.log n) *
          ((2 * α + 1) ^ 3 / α ^ 2)) / m := by
      rw [mul_pow, mul_pow, mul_pow, div_pow, hpow3,
        Real.sq_sqrt hlogn, Real.sq_sqrt (by positivity)]
      field_simp
    rw [hLHS, div_le_iff₀ hm_pos]
    nlinarith [sq_pos_of_pos hε]
  have habs := sq_le_sq.mp hsq
  rw [abs_of_nonneg (by positivity), abs_of_pos hε] at habs
  exact habs

/-- Dose-optimality inequality (Section 3, line 852 of `arXiv:2502.13263v1`): for every
positive dose `α > 0`, `(2 α + 1) ^ 3 / α ^ 2 ≥ 27`. -/
theorem bernoulli_complexity_factor_ge_twenty_seven {α : ℝ} (hα : 0 < α) :
    27 ≤ (2 * α + 1) ^ 3 / α ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hα)]
  have hdiff : (2 * α + 1) ^ 3 - 27 * α ^ 2 = (α - 1) ^ 2 * (8 * α + 1) := by ring
  nlinarith [sq_nonneg (α - 1)]

/-- At unit dose `α = 1`, the Bernoulli sampling complexity factor `(2 α + 1) ^ 3 / α ^ 2`
attains its global minimum `27` (Section 3, line 852 of `arXiv:2502.13263v1`). -/
theorem bernoulli_complexity_factor_at_one :
    (2 * (1 : ℝ) + 1) ^ 3 / (1 : ℝ) ^ 2 = 27 := by
  norm_num

end SamplingComplexity

end Papers.arxiv_2502_13263
