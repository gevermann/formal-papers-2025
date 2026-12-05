module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dakang Cen, Wenlong Zhang, Junbin Zhong, "A randomized progressive iterative regularization method
for data fitting problems", arXiv:2506.03526 (2025), https://arxiv.org/abs/2506.03526. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2506_03526.Parametrization
public import Papers.arxiv_2506_03526.StochasticEstimate

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Probability.Independence.Integration

/-!
# Counterexamples for Compiled-Source Discrepancies (Section 5)

This module supplies machine-checked Lean 4 counterexamples on genuine carriers for the
compiled-source statement and proof discrepancies documented in
`README.md#formalization-notes` (`2025_data_fitting_01.tex`, Section 5):

1. `erratum_sec5_un_squared_misfit_not_stationary`: eq. `(Q-mini-1)` (line 454) omits the square on
   `‖Q pHat - q^e‖`, so the ridge solution `tikhonovTransformedSol Q qNoisy lam` fails to minimize
   the printed objective even when `SpectralDecayAssumption Q 4 2` holds.
2. `erratum_sec5_alpha_neg_counterexample`: `Assumption \ref{ass-1}` (line 448) omits `α > 0`;
   when `α = -1`, `Q = 1` satisfies `SpectralDecayAssumption Q 1 (-1)`, yet the MSE bound of
   `Theorem \ref{Th-sto-1}` fails for arbitrarily small `0 < lam ≤ lam₀` under Rademacher noise.
3. `erratum_sec5_alpha_le_one_divergent_integral`: when `α ≤ 1` (for example `0 < α ≤ 1`,
   including `α = 1`), the improper tail integral `∫_1^∞ (1 + lam * t ^ α)⁻¹ dt` in eq. `(527)`
   diverges (`¬ IntegrableOn`).
4. `erratum_sec5_integral_drops_first_term`: eqs. `(525)`–`(527)` drop the `k = 1` term when
   bounding `∑_{k=1}^n (1 + lam * k^α)⁻¹` by `∫_1^∞ (1 + lam * t^α)⁻¹ dt`, failing at `C = 1`,
   `α = 2`, `lam = 1`, `n = 3` (`π / 4 < 4 / 5`).
5. `erratum_sec5_remark_missing_tail_bias`: Section 5 writes `∑_{i=1}^n ε_i^2` instead of
   `∑_{i=1}^m ε_i^2`; for `m = 2 > n = 1`, `σ² = 1` Rademacher noise, and `pBar = ![1]`, the
   truncated Remark 5.1 bound fails even when `∑_{i=1}^n ε_i^2 = 0 < σ²`.
6. `erratum_sec5_dirichlet_negative_definite`: Section 5 (lines 440, 548) writes `Γ` positive
   definite whereas Section 7 (lines 642–651, 797–819) uses `dirichletDiff2 (n + 1) C` (`C > 0`),
   which is negative definite rather than positive definite (while still nonsingular with
   `(Γᵀ * Γ).PosDef`).

## Main declarations

- `Papers.arxiv_2506_03526.erratum_sec5_un_squared_misfit_not_stationary`
- `Papers.arxiv_2506_03526.erratum_sec5_alpha_neg_counterexample`
- `Papers.arxiv_2506_03526.erratum_sec5_alpha_le_one_divergent_integral`
- `Papers.arxiv_2506_03526.erratum_sec5_integral_drops_first_term`
- `Papers.arxiv_2506_03526.erratum_sec5_remark_missing_tail_bias`
- `Papers.arxiv_2506_03526.erratum_sec5_dirichlet_negative_definite`

## Source correspondence

- `2025_data_fitting_01.tex`, Section 5 (lines 440–553) and Section 7 (lines 640–653, 795–820).

## Formalization Notes

- Supplies compiling counterexamples on genuine carriers for the six Section 5 / Section 7
  statement and proof discrepancies documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_03526

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Matrix

private lemma spectralEigenvalue_one {n : ℕ} (k : Fin (Fintype.card (Fin n))) :
    spectralEigenvalue (1 : Matrix (Fin n) (Fin n) ℝ) k = 1 := by
  let Q : Matrix (Fin n) (Fin n) ℝ := 1
  have hG : (Qᴴ * Q).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Q
  let eidx : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let v := hG.eigenvectorBasis (eidx k)
  have hnorm : ‖v‖ = 1 := hG.eigenvectorBasis.orthonormal.1 (eidx k)
  have hv_ne : v ≠ 0 := by
    intro h0
    simp [h0] at hnorm
  have hv_lp : v.ofLp ≠ 0 := fun h0 ↦
    hv_ne (WithLp.equiv 2 (Fin n → ℝ) |>.injective (by simpa using h0))
  obtain ⟨r, hr⟩ : ∃ r : Fin n, v.ofLp r ≠ 0 := by
    by_contra h
    push Not at h
    exact hv_lp (funext h)
  have hmul := hG.mulVec_eigenvectorBasis (eidx k)
  have heig_eq : hG.eigenvalues (eidx k) = hG.eigenvalues₀ k := by
    simp [Matrix.IsHermitian.eigenvalues, eidx]
  have h1 : Qᴴ * Q = 1 := by simp [Q]
  have hlhs : ((Qᴴ * Q) *ᵥ v.ofLp) r = v.ofLp r := by
    rw [h1, Matrix.one_mulVec]
  have hrhs : (hG.eigenvalues (eidx k) • v.ofLp) r = hG.eigenvalues₀ k * v.ofLp r := by
    rw [Pi.smul_apply, smul_eq_mul, heig_eq]
  have hval : hG.eigenvalues₀ k = 1 := by
    have hmul' : hG.eigenvalues₀ k * v.ofLp r = 1 * v.ofLp r := by
      linarith [hlhs, hrhs, congr_fun hmul r]
    exact mul_right_cancel₀ hr hmul'
  rw [spectralEigenvalue_def]
  exact hval

/-- Counterexample for the unsquared misfit objective `‖Q *ᵥ p - q^e‖₂ + lam * ‖p‖₂²`:
for `Q = 1` (satisfying `SpectralDecayAssumption Q 4 2`), `q^e = ![2, 0]`, and `lam = 1`, the ridge
solution `pHat = tikhonovTransformedSol Q qNoisy lam = ![1, 0]` gives objective `1 + 1 = 2`,
whereas `pBetter = ![1 / 2, 0]` achieves `3 / 2 + 1 / 4 = 7 / 4 < 2`. -/
theorem erratum_sec5_un_squared_misfit_not_stationary :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let qNoisy : Fin 2 → ℝ := ![2, 0]
    let lam : ℝ := 1
    let pHat := tikhonovTransformedSol Q qNoisy lam
    let pBetter : Fin 2 → ℝ := ![1 / 2, 0]
    SpectralDecayAssumption Q 4 2 ∧
      Real.sqrt (euclidNormSq (Q *ᵥ pBetter - qNoisy)) + lam * euclidNormSq pBetter <
        Real.sqrt (euclidNormSq (Q *ᵥ pHat - qNoisy)) + lam * euclidNormSq pHat := by
  intro Q qNoisy lam pHat pBetter
  have hAssump : SpectralDecayAssumption Q 4 2 := by
    refine (spectralDecayAssumption_def Q 4 2).mpr ⟨by norm_num, fun k ↦ ?_⟩
    rw [show Q = (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl, spectralEigenvalue_one k]
    fin_cases k
    · norm_num
    · norm_num
  have hpHat : pHat = ![1, 0] := by
    have hinv : ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 + (1 : ℝ) • 1)⁻¹ =
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
    have hmul : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ qNoisy = qNoisy := by simp
    dsimp only [pHat, Q, lam]
    rw [tikhonovTransformedSol_def, hinv, hmul]
    ext i
    fin_cases i <;> simp [qNoisy]
  have h1 : Real.sqrt (euclidNormSq (Q *ᵥ pBetter - qNoisy)) + lam * euclidNormSq pBetter =
      7 / 4 := by
    have hsq1 : euclidNormSq (Q *ᵥ pBetter - qNoisy) = 9 / 4 := by
      rw [euclidNormSq_def]
      simp [Q, pBetter, qNoisy]
      norm_num
    have hsq2 : euclidNormSq pBetter = 1 / 4 := by
      rw [euclidNormSq_def]
      simp [pBetter]
      norm_num
    rw [hsq1, hsq2]
    have hrt : Real.sqrt (9 / 4) = 3 / 2 := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrt]
    norm_num [lam]
  have h2 : Real.sqrt (euclidNormSq (Q *ᵥ pHat - qNoisy)) + lam * euclidNormSq pHat = 2 := by
    rw [hpHat]
    have hsq1 : euclidNormSq (Q *ᵥ ![1, 0] - qNoisy) = 1 := by
      rw [euclidNormSq_def]
      simp [Q, qNoisy]
      norm_num
    have hsq2 : euclidNormSq (![1, 0] : Fin 2 → ℝ) = 1 := by
      rw [euclidNormSq_def]
      simp
    rw [hsq1, hsq2, Real.sqrt_one]
    norm_num [lam]
  exact ⟨hAssump, by linarith⟩

/-- Counterexample showing necessity of `0 < α` in `SpectralDecayAssumption`: with
`Q = 1 : Matrix (Fin 1) (Fin 1) ℝ`, `C = 1`, and `α = -1`, `SpectralDecayAssumption Q 1 (-1)`
holds, yet for every `lam₀ > 0` and `C' > 0` there is `0 < lam ≤ lam₀` violating the stochastic
MSE bound under unit-variance Rademacher noise (`σ² = 1`) and `pBar = ![1]`. -/
theorem erratum_sec5_alpha_neg_counterexample :
    let _ : MeasurableSpace Bool := ⊤
    let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.count
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let pBar : Fin 1 → ℝ := ![1]
    let eps : Fin 1 → ℝ := 0
    let noise : Bool → Fin 1 → ℝ := fun ω _ ↦ if ω = true then 1 else -1
    IsProbabilityMeasure μ ∧
      SpectralDecayAssumption Q 1 (-1) ∧
      (∀ i : Fin 1, ∫ ω, noise ω i ∂μ = 0) ∧
      (∀ i : Fin 1, MemLp (fun ω ↦ noise ω i) 2 μ) ∧
      (∀ i : Fin 1, ∫ ω, (noise ω i) ^ 2 ∂μ ≤ 1) ∧
      ∀ lam₀ > 0, ∀ C' > 0, ∃ lam : ℝ, 0 < lam ∧ lam ≤ lam₀ ∧
        C' * lam * euclidNormSq pBar + C' * ((1 + euclidNormSq eps) / lam ^ (1 / (-1 : ℝ))) <
          ∫ ω, euclidNormSq
            (Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar)) ∂μ := by
  let _ : MeasurableSpace Bool := ⊤
  let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.count
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  let pBar : Fin 1 → ℝ := ![1]
  let eps : Fin 1 → ℝ := 0
  let noise : Bool → Fin 1 → ℝ := fun ω _ ↦ if ω = true then 1 else -1
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool]
    simp [ENNReal.inv_mul_cancel]⟩
  have hAssump : SpectralDecayAssumption Q 1 (-1) := by
    refine (spectralDecayAssumption_def Q 1 (-1)).mpr ⟨zero_lt_one, fun k ↦ ?_⟩
    rw [show Q = (1 : Matrix (Fin 1) (Fin 1) ℝ) from rfl, spectralEigenvalue_one k]
    fin_cases k
    norm_num
  have hμ_real : ∀ b : Bool, μ.real {b} = 1 / 2 := by
    intro b
    simp [Measure.real, μ, smul_apply]
  have hmean : ∀ i : Fin 1, ∫ ω, noise ω i ∂μ = 0 := by
    intro _
    rw [integral_fintype Integrable.of_finite]
    simp [noise, hμ_real]
  have hmem : ∀ i : Fin 1, MemLp (fun ω ↦ noise ω i) 2 μ := fun _ ↦
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by cases ω <;> simp [noise])
  have hvar : ∀ i : Fin 1, ∫ ω, (noise ω i) ^ 2 ∂μ ≤ 1 := by
    intro i
    have h1 : ∀ ω : Bool, (noise ω i) ^ 2 = 1 := by
      intro ω
      by_cases hb : ω = true <;> simp [noise, hb]
    simp_rw [h1]
    rw [integral_const, probReal_univ, one_smul]
  refine ⟨hμ, hAssump, hmean, hmem, hvar, fun lam₀ hlam₀ C' hC' ↦ ?_⟩
  let lam : ℝ := min (lam₀ / 2) (min (1 / 2) (1 / (9 * C')))
  have hlam_pos : 0 < lam := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hlam_le0 : lam ≤ lam₀ := (min_le_left _ _).trans (by linarith)
  have hlam_half : lam ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hlam_C' : lam ≤ 1 / (9 * C') := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨lam, hlam_pos, hlam_le0, ?_⟩
  have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 + lam • 1)⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (1 + lam)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    have h1 : (1 + lam) * (1 + lam)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    simpa [Matrix.mul_apply] using h1
  have hdiag : ∀ u : Fin 1 → ℝ,
      Matrix.diagonal (fun _ : Fin 1 ↦ (1 + lam)⁻¹) *ᵥ u = fun _ ↦ (1 + lam)⁻¹ * u 0 := by
    intro u; ext j; fin_cases j; simp
  have hsol : ∀ ω : Bool,
      Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar) =
        fun _ ↦ ((1 + lam)⁻¹ * (1 + noise ω 0) - 1) := by
    intro ω
    ext i
    fin_cases i
    dsimp only [Q]
    rw [tikhonovTransformedSol_def, hinv]
    simp only [Matrix.one_mulVec, Matrix.transpose_one, hdiag]
    simp [pBar, eps]
  have hval : ∫ ω, euclidNormSq
        (Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar)) ∂μ =
      (lam ^ 2 + 1) / (1 + lam) ^ 2 := by
    have hpt : ∀ ω : Bool,
        euclidNormSq (Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar)) =
          ((1 + lam)⁻¹ * (1 + noise ω 0) - 1) ^ 2 := by
      intro ω
      rw [hsol ω, euclidNormSq_def]
      simp
    simp_rw [hpt]
    rw [integral_fintype Integrable.of_finite]
    simp [hμ_real, noise]
    have hne : 1 + lam ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hlow : (4 / 9 : ℝ) ≤ (lam ^ 2 + 1) / (1 + lam) ^ 2 := by
    have h1 : (1 + lam) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith
    have hpos1 : 0 < (1 + lam) ^ 2 := by positivity
    have hinv_le : (4 / 9 : ℝ) ≤ ((1 + lam) ^ 2)⁻¹ := by
      calc (4 / 9 : ℝ) = ((3 / 2 : ℝ) ^ 2)⁻¹ := by norm_num
        _ ≤ ((1 + lam) ^ 2)⁻¹ := inv_anti₀ hpos1 h1
    have hnum_ge : 1 ≤ lam ^ 2 + 1 := le_add_of_nonneg_left (sq_nonneg _)
    calc (4 / 9 : ℝ) = 1 * (4 / 9) := (one_mul _).symm
      _ ≤ (lam ^ 2 + 1) * ((1 + lam) ^ 2)⁻¹ :=
            mul_le_mul hnum_ge hinv_le (by norm_num) (by positivity)
      _ = (lam ^ 2 + 1) / (1 + lam) ^ 2 := (div_eq_mul_inv _ _).symm
  have hrhs : C' * lam * euclidNormSq pBar + C' * ((1 + euclidNormSq eps) / lam ^ (1 / (-1 : ℝ))) =
      2 * C' * lam := by
    have hp : euclidNormSq pBar = 1 := by
      rw [euclidNormSq_def]
      simp [pBar]
    have he : euclidNormSq eps = 0 := by
      rw [euclidNormSq_def]
      simp [eps]
    have hrpow : lam ^ (1 / (-1 : ℝ)) = lam⁻¹ := by
      rw [show (1 / (-1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    rw [hp, he, hrpow, add_zero, div_inv_eq_mul, one_mul]
    ring
  have hup : 2 * C' * lam ≤ 2 / 9 := by
    have h9 : C' * lam ≤ 1 / 9 := by
      calc C' * lam ≤ C' * (1 / (9 * C')) := mul_le_mul_of_nonneg_left hlam_C' hC'.le
        _ = 1 / 9 := by field_simp [hC'.ne']
    linarith
  rw [hval, hrhs]
  linarith

/-- Divergence of the spectral-filter tail integral: for any `lam > 0` and `α ≤ 1` (in particular
`0 < α ≤ 1`, e.g. `α = 1`), the improper integral `∫_1^∞ (1 + lam * t ^ α)⁻¹ dt` diverges. -/
theorem erratum_sec5_alpha_le_one_divergent_integral {lam α : ℝ}
    (hlam : 0 < lam) (hα1 : α ≤ 1) :
    ¬ IntegrableOn (fun t : ℝ ↦ (1 + lam * t ^ α)⁻¹) (Ioi 1) := by
  intro hint
  have hlow : ∀ t ∈ Ioi (1 : ℝ), (1 + lam)⁻¹ * t ^ (-1 : ℝ) ≤ (1 + lam * t ^ α)⁻¹ := by
    intro t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have htα : t ^ α ≤ t := by
      calc t ^ α ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le hα1
        _ = t := Real.rpow_one t
    have hden : 1 + lam * t ^ α ≤ (1 + lam) * t := by nlinarith
    have hpos1 : 0 < 1 + lam * t ^ α := by
      have : 0 ≤ t ^ α := Real.rpow_nonneg ht0.le α
      positivity
    have hpos2 : 0 < (1 + lam) * t := mul_pos (by linarith) ht0
    have hinv : ((1 + lam) * t)⁻¹ ≤ (1 + lam * t ^ α)⁻¹ := (inv_le_inv₀ hpos2 hpos1).mpr hden
    refine le_of_eq_of_le ?_ hinv
    rw [Real.rpow_neg_one, mul_inv]
  have hint_tail : IntegrableOn (fun t : ℝ ↦ (1 + lam)⁻¹ * t ^ (-1 : ℝ)) (Ioi 1) := by
    refine hint.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
      exact (continuousAt_const.mul
        (Real.continuousAt_rpow_const t (-1) (Or.inl ht0))).continuousWithinAt
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_)
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hpos : 0 ≤ (1 + lam)⁻¹ * t ^ (-1 : ℝ) :=
        mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg ht0.le _)
      rw [Real.norm_of_nonneg hpos]
      exact hlow t ht
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi 1) := by
    have h := hint_tail.const_mul (1 + lam)
    refine IntegrableOn.congr_fun h (fun t _ ↦ ?_) measurableSet_Ioi
    field_simp [show (1 + lam) ≠ 0 by linarith]
  have hbad := not_integrableOn_Ioi_rpow_of_neg_one_le (a := (1 : ℝ)) (s := (-1 : ℝ)) le_rfl
  exact hbad hint_rpow

/-- Counterexample showing that the `k = 1` summand cannot be absorbed into the tail integral on
`(1, ∞)`: at `C = 1`, `α = 2`, `lam = 1`, `n = 3`, the sum `∑_{k=1}^3 (1 + k^2)⁻¹ = 4 / 5`
strictly exceeds `∫_1^∞ (1 + t^2)⁻¹ dt = π / 4`. -/
theorem erratum_sec5_integral_drops_first_term :
    ∫ t in Ioi (1 : ℝ), (1 + (1 : ℝ) * t ^ (2 : ℝ))⁻¹ <
      ∑ k ∈ Finset.range 3, (1 + (1 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by
  have hint_eq :
      ∫ t in Ioi (1 : ℝ), (1 + (1 : ℝ) * t ^ (2 : ℝ))⁻¹ =
        ∫ t in Ioi (1 : ℝ), (1 + t ^ 2)⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp
  have hint_val : ∫ t in Ioi (1 : ℝ), (1 + t ^ 2)⁻¹ = π / 4 := by
    rw [integral_Ioi_inv_one_add_sq, Real.arctan_one]
    ring
  have hsum_val :
      ∑ k ∈ Finset.range 3, (1 + (1 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ = 4 / 5 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Real.rpow_two]
  rw [hint_eq, hint_val, hsum_val]
  linarith [Real.pi_lt_d2]

/-- Counterexample showing necessity of the full data-space bias sum `∑_{i : Fin m} (eps i) ^ 2`
over a truncated sum `∑_{i : Fin n} (eps i) ^ 2`: for `m = 2 > n = 1`, `A = !![1; 1]`, `Γ = 1`,
`B = 1`, `pBar = ![1]`, `σ² = 1` Rademacher noise on `Fin 2 → Bool`, and
`SpectralDecayAssumption (A * B) 2 2`, for every `C' > 0` and `lam > 0` there is `eps : Fin 2 → ℝ`
with `∑ i : Fin 1, eps i ^ 2 = 0 < 1` violating the truncated-bias normalized MSE bound. -/
theorem erratum_sec5_remark_missing_tail_bias :
    let _ : MeasurableSpace Bool := ⊤
    let p : Measure Bool := (1 / 2 : ENNReal) • Measure.count
    let μ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ p)
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let pBar : Fin 1 → ℝ := ![1]
    let noise : (Fin 2 → Bool) → Fin 2 → ℝ := fun ω i ↦ if ω i = true then 1 else -1
    IsProbabilityMeasure μ ∧
      Γ * B = 1 ∧
      IsUnit B ∧
      SpectralDecayAssumption (A * B) 2 2 ∧
      iIndepFun (fun i ω ↦ noise ω i) μ ∧
      (∀ i : Fin 2, ∫ ω, noise ω i ∂μ = 0) ∧
      (∀ i : Fin 2, MemLp (fun ω ↦ noise ω i) 2 μ) ∧
      (∀ i : Fin 2, ∫ ω, (noise ω i) ^ 2 ∂μ ≤ 1) ∧
      ∀ C' > 0, ∀ lam > 0, ∃ eps : Fin 2 → ℝ,
        (∑ i : Fin 1, (eps ⟨i.1, by omega⟩) ^ 2 < 1) ∧
          C' * ((1 : ℝ) * lam / 2) * scaledVecNormSq (Γ *ᵥ pBar) +
              C' * ((1 + ∑ i : Fin 1, (eps ⟨i.1, by omega⟩) ^ 2) / (2 * lam ^ (1 / 2 : ℝ))) <
            ∫ ω, scaledVecNormSq
              (A *ᵥ curveTikhonovSol A Γ (A *ᵥ pBar + eps + noise ω) lam - A *ᵥ pBar) ∂μ := by
  let _ : MeasurableSpace Bool := ⊤
  let p : Measure Bool := (1 / 2 : ENNReal) • Measure.count
  have hp : IsProbabilityMeasure p := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool]
    simp [ENNReal.inv_mul_cancel]⟩
  let μ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ p)
  have hμ : IsProbabilityMeasure μ := inferInstance
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
  let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let pBar : Fin 1 → ℝ := ![1]
  let noise : (Fin 2 → Bool) → Fin 2 → ℝ := fun ω i ↦ if ω i = true then 1 else -1
  have hAssump : SpectralDecayAssumption (A * B) 2 2 := by
    refine (spectralDecayAssumption_def (A * B) 2 2).mpr ⟨by norm_num, fun k ↦ ?_⟩
    have hk0 : k = 0 := Fin.ext (by
      have hlt := k.isLt
      simp at hlt
      omega)
    subst hk0
    have hH : ((A * B)ᴴ * (A * B)).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self _
    have htr : ((A * B)ᴴ * (A * B)).trace = 2 := by
      simp [A, B, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hsum := hH.trace_eq_sum_eigenvalues
    rw [htr, RCLike.ofReal_real_eq_id] at hsum
    have hsum' : (∑ i : Fin 1, hH.eigenvalues i) = spectralEigenvalue (A * B) 0 := by
      rw [spectralEigenvalue_def]
      simp only [Matrix.IsHermitian.eigenvalues]
      have heq := Equiv.sum_comp
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1)))).symm hH.eigenvalues₀
      rw [heq]
      let e : Fin 1 ≃ Fin (Fintype.card (Fin 1)) :=
        (Fin.castOrderIso (Fintype.card_fin 1).symm).toEquiv
      rw [(Equiv.sum_comp e hH.eigenvalues₀).symm, Fin.sum_univ_one]
      congr 1
    have h2 : spectralEigenvalue (A * B) 0 = 2 := by
      simp only [id_eq] at hsum
      linarith [hsum, hsum']
    rw [h2]
    norm_num
  have hind : iIndepFun (fun i (ω : Fin 2 → Bool) ↦ noise ω i) μ :=
    (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp
      (fun _ b ↦ if b = true then (1 : ℝ) else -1) (fun _ ↦ measurable_of_finite _)
  have hmean : ∀ i : Fin 2, ∫ ω, noise ω i ∂μ = 0 := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) μ p := measurePreserving_eval (fun _ ↦ p) i
    have hint_map := integral_map (μ := μ) (measurable_pi_apply i).aemeasurable
      (measurable_of_finite (fun b : Bool ↦ if b = true then (1 : ℝ) else -1)).aestronglyMeasurable
    rw [hmp.map_eq] at hint_map
    change ∫ ω : Fin 2 → Bool,
      (fun b : Bool ↦ if b = true then (1 : ℝ) else -1) (Function.eval i ω) ∂μ = 0
    have hp_real : ∀ b : Bool, p.real {b} = 1 / 2 := by
      intro b
      simp [Measure.real, p, smul_apply]
    rw [← hint_map, integral_fintype Integrable.of_finite]
    simp [hp_real]
  have hmem : ∀ i : Fin 2, MemLp (fun ω ↦ noise ω i) 2 μ := fun i ↦
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by by_cases hb : ω i = true <;> simp [noise, hb])
  have hvar : ∀ i : Fin 2, ∫ ω, (noise ω i) ^ 2 ∂μ ≤ 1 := by
    intro i
    have h1 : ∀ ω : Fin 2 → Bool, (noise ω i) ^ 2 = 1 := by
      intro ω
      dsimp only [noise]
      by_cases hb : ω i = true <;> simp [hb]
    simp_rw [h1]
    rw [integral_const, probReal_univ, one_smul]
  refine ⟨hμ, mul_one 1, isUnit_one, hAssump, hind, hmean, hmem, hvar,
      fun C' hC' lam hlam ↦ ?_⟩
  let rhs : ℝ := C' * ((1 : ℝ) * lam / 2) * scaledVecNormSq (Γ *ᵥ pBar) +
    C' * (1 / (2 * lam ^ (1 / 2 : ℝ)))
  let E : ℝ := lam + (2 + lam) * (Real.sqrt (max rhs 0) + 1)
  let eps : Fin 2 → ℝ := ![0, E]
  refine ⟨eps, by simp [eps], ?_⟩
  have htrunc : ∑ i : Fin 1, (eps ⟨i.1, by omega⟩) ^ 2 = 0 := by simp [eps]
  have hrhs_eq :
      C' * ((1 : ℝ) * lam / 2) * scaledVecNormSq (Γ *ᵥ pBar) +
          C' * ((1 + ∑ i : Fin 1, (eps ⟨i.1, by omega⟩) ^ 2) / (2 * lam ^ (1 / 2 : ℝ))) =
        rhs := by
    rw [htrunc, add_zero]
  rw [hrhs_eq]
  have hinv : (Aᵀ * A + lam • (Γᵀ * Γ))⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (2 + lam)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    have hne : (2 + lam : ℝ) ≠ 0 := by linarith
    have h1 : (2 + lam) * (2 + lam)⁻¹ = 1 := mul_inv_cancel₀ hne
    have h2 : (1 + 1 + lam) * (2 + lam)⁻¹ = 1 := by linarith [h1]
    simpa [A, Γ, Matrix.mul_apply, Fin.sum_univ_two] using h2
  have hAT : ∀ v : Fin 2 → ℝ, Aᵀ *ᵥ v = fun _ ↦ v 0 + v 1 := by
    intro v; ext j; fin_cases j
    rw [Matrix.mulVec, dotProduct]
    simp [A]
  have hdiag : ∀ u : Fin 1 → ℝ,
      Matrix.diagonal (fun _ : Fin 1 ↦ (2 + lam)⁻¹) *ᵥ u = fun _ ↦ (2 + lam)⁻¹ * u 0 := by
    intro u; ext j; fin_cases j; simp
  have hA : ∀ u : Fin 1 → ℝ, A *ᵥ u = fun _ ↦ u 0 := by
    intro u; ext j; fin_cases j <;> (rw [Matrix.mulVec, dotProduct]; simp [A])
  have hsol : ∀ ω : Fin 2 → Bool,
      A *ᵥ curveTikhonovSol A Γ (A *ᵥ pBar + eps + noise ω) lam - A *ᵥ pBar =
        fun _ ↦ (E - lam + noise ω 0 + noise ω 1) / (2 + lam) := by
    intro ω
    ext i
    have h2lam : (2 + lam : ℝ) ≠ 0 := by linarith
    rw [curveTikhonovSol_def, hinv, hAT, hdiag, hA, hA]
    simp [pBar, eps, Matrix.vecHead, Matrix.vecTail]
    field_simp [h2lam]
    ring
  have hscaled : ∀ ω : Fin 2 → Bool,
      scaledVecNormSq (A *ᵥ curveTikhonovSol A Γ (A *ᵥ pBar + eps + noise ω) lam - A *ᵥ pBar) =
        ((E - lam + noise ω 0 + noise ω 1) / (2 + lam)) ^ 2 := by
    intro ω
    rw [scaledVecNormSq_def, hsol ω]
    simp only [Fin.sum_univ_two]
    ring
  have h2lam_pos : 0 < 2 + lam := by linarith
  have hint_eq :
      ∫ ω, scaledVecNormSq
          (A *ᵥ curveTikhonovSol A Γ (A *ᵥ pBar + eps + noise ω) lam - A *ᵥ pBar) ∂μ =
        ((E - lam) ^ 2 + 2) / (2 + lam) ^ 2 := by
    simp_rw [hscaled]
    have hexp : ∀ ω : Fin 2 → Bool,
        ((E - lam + noise ω 0 + noise ω 1) / (2 + lam)) ^ 2 =
          ((E - lam) ^ 2 + 2) / (2 + lam) ^ 2 +
            (2 * (E - lam) / (2 + lam) ^ 2) * noise ω 0 +
            (2 * (E - lam) / (2 + lam) ^ 2) * noise ω 1 +
            (2 / (2 + lam) ^ 2) * (noise ω 0 * noise ω 1) := by
      intro ω
      have hn0 : (noise ω 0) ^ 2 = 1 := by
        dsimp only [noise]
        by_cases h : ω 0 = true <;> simp [h]
      have hn1 : (noise ω 1) ^ 2 = 1 := by
        dsimp only [noise]
        by_cases h : ω 1 = true <;> simp [h]
      field_simp [h2lam_pos.ne']
      have hsq : (E - lam + noise ω 0 + noise ω 1) ^ 2 =
          (E - lam) ^ 2 + (noise ω 0) ^ 2 + (noise ω 1) ^ 2 +
            2 * (E - lam) * noise ω 0 + 2 * (E - lam) * noise ω 1 +
            2 * (noise ω 0 * noise ω 1) := by ring
      rw [hsq, hn0, hn1]
      ring
    simp_rw [hexp]
    have h01 : ∫ ω, noise ω 0 * noise ω 1 ∂μ = 0 := by
      have hind01 := hind.indepFun (by decide : (0 : Fin 2) ≠ 1)
      rw [hind01.integral_fun_mul_eq_mul_integral
        (measurable_of_finite _).aestronglyMeasurable
        (measurable_of_finite _).aestronglyMeasurable, hmean 0, hmean 1, mul_zero]
    rw [integral_add _ (Integrable.of_finite), integral_add _ (Integrable.of_finite),
      integral_add (integrable_const _) (Integrable.of_finite)]
    · rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        integral_const_mul, hmean 0, hmean 1, h01]
      ring
    · exact ((integrable_const _).add (Integrable.of_finite))
    · exact (((integrable_const _).add (Integrable.of_finite)).add (Integrable.of_finite))
  rw [hint_eq]
  have hE_eq : (E - lam) / (2 + lam) = Real.sqrt (max rhs 0) + 1 := by
    dsimp only [E]
    field_simp [h2lam_pos.ne']
    ring
  have hsq_gt : max rhs 0 < (E - lam) ^ 2 / (2 + lam) ^ 2 := by
    have hsqrt_nn : 0 ≤ Real.sqrt (max rhs 0) := Real.sqrt_nonneg _
    calc max rhs 0 = (Real.sqrt (max rhs 0)) ^ 2 := (Real.sq_sqrt (le_max_right _ _)).symm
      _ < (Real.sqrt (max rhs 0) + 1) ^ 2 := by nlinarith
      _ = ((E - lam) / (2 + lam)) ^ 2 := by rw [hE_eq]
      _ = (E - lam) ^ 2 / (2 + lam) ^ 2 := div_pow _ _ 2
  have hmore : (E - lam) ^ 2 / (2 + lam) ^ 2 < ((E - lam) ^ 2 + 2) / (2 + lam) ^ 2 := by
    have hpos : 0 < (2 + lam) ^ 2 := by positivity
    exact div_lt_div_of_pos_right (by linarith) hpos
  exact (le_max_left rhs 0).trans_lt (hsq_gt.trans hmore)

/-- Negative definiteness of the Dirichlet second-order finite-difference matrix
`dirichletDiff2 (n + 1) C` (`C > 0`): `dirichletDiff2 (n + 1) C` is not positive definite,
whereas `-dirichletDiff2 (n + 1) C` and `Γᵀ * Γ` are positive definite. -/
theorem erratum_sec5_dirichlet_negative_definite (n : ℕ) {C : ℝ} (hC : 0 < C) :
    ¬ (dirichletDiff2 (n + 1) C).PosDef ∧
      (-dirichletDiff2 (n + 1) C).PosDef ∧
      ((dirichletDiff2 (n + 1) C)ᵀ * dirichletDiff2 (n + 1) C).PosDef := by
  refine ⟨fun hpd ↦ ?_, posDef_neg_dirichletDiff2 n hC, ?_⟩
  · let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
    have he0 : e0 ≠ 0 := by
      intro h0
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e0] using congr_fun h0 (0 : Fin (n + 1)))
    have hpos := hpd.dotProduct_mulVec_pos he0
    have hval : star e0 ⬝ᵥ (dirichletDiff2 (n + 1) C *ᵥ e0) = -2 * C := by
      have hneg := neg_dotProduct_dirichletDiff2_mulVec n C e0
      have hsq : e0 (0 : Fin (n + 1)) ^ 2 +
          (∑ i : Fin n, (e0 i.castSucc - e0 i.succ) ^ 2) + e0 (Fin.last n) ^ 2 = 2 := by
        cases n with
        | zero =>
          simp [e0]
          norm_num
        | succ m =>
          have hsum : ∑ i : Fin (m + 1), (e0 i.castSucc - e0 i.succ) ^ 2 = 1 := by
            rw [Finset.sum_eq_single (0 : Fin (m + 1))]
            · simp [e0]
            · intro j _ hj
              have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
              have h1 : j.castSucc ≠ (0 : Fin (m + 2)) := fun h ↦
                hj0 (by have hv := congr_arg Fin.val h; simpa [Fin.val_castSucc] using hv)
              have h2 : j.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero j
              rw [show e0 j.castSucc = 0 from Pi.single_eq_of_ne h1 _,
                show e0 j.succ = 0 from Pi.single_eq_of_ne h2 _]
              norm_num
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          have hlast : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := by
            simp [Fin.ext_iff]
          rw [hsum, show e0 (0 : Fin (m + 2)) = 1 from Pi.single_eq_same _ _,
            show e0 (Fin.last (m + 1)) = 0 from Pi.single_eq_of_ne hlast _]
          norm_num
      rw [hsq] at hneg
      rw [star_trivial]
      linarith
    rw [hval] at hpos
    linarith
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    · have hinj := injective_mulVec_dirichletDiff2 n hC
      have hGx : dirichletDiff2 (n + 1) C *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (by simpa using h0))
      have hsum : star x ⬝ᵥ (((dirichletDiff2 (n + 1) C)ᵀ * dirichletDiff2 (n + 1) C) *ᵥ x) =
          ∑ i : Fin (n + 1), (dirichletDiff2 (n + 1) C *ᵥ x) i ^ 2 := by
        rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
        simp only [dotProduct, sq]
      rw [hsum]
      obtain ⟨i, hi⟩ : ∃ i, (dirichletDiff2 (n + 1) C *ᵥ x) i ≠ 0 := by
        by_contra h
        push Not at h
        exact hGx (funext h)
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

end Papers.arxiv_2506_03526
