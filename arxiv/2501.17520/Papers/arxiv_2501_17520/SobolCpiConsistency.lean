module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520, https://arxiv.org/abs/2501.17520v5. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.SobolCpiCalibration
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Fixed-Calibration Sobol-CPI Consistency and Regularity Counterexamples (`arXiv:2501.17520`)

Asymptotic consistency and strong-law convergence of fixed-`nCal` quadratic-loss `sobolCpiEstimator`
and `sobolCpiCorrected`, together with non-degenerate
independent-covariate counterexamples (`Cov = I₂`, neither coordinate a function of the other)
showing that neither continuity/Lipschitz regularity of the true regression function `m` nor uniform
regularity of `mHat_r` can be omitted under mere `L²` consistency of `mHat_r` and `νHat_r`, from
Angel Reyero-Lobo, Pierre Neuvial, and Bertrand Thirion, *Conditional Feature Importance revisited:
Double Robustness, Efficiency and Inference* (`aistat_sobol-CPI.tex`,
`arXiv:2501.17520`).

## Main declarations

- **Consistency and strong-law asymptotic limits (`nTest → ∞`, `nTrain → ∞`)**:
  `tendsto_integral_sobolCpiEstimator_sq`, `tendsto_integral_sobolCpiCorrected`,
  `ae_tendsto_sobolCpiEstimator_and_corrected`,
  `ae_tendsto_sobolCpiEstimator_and_corrected_of_lipschitzWith`.
- **Non-degenerate regularity counterexamples**:
  `discontinuous_m_sobolCpi_counterexample`, `mHat_nonLipschitz_sobolCpi_counterexample`.

## Source correspondence

- `aistat_sobol-CPI.tex`:
  - Section 4.2 (`\label{prop:fix_n_cal}`, lines 532–546) & Appendix F (lines 1256–1299):
    `tendsto_integral_sobolCpiEstimator_sq`, `tendsto_integral_sobolCpiCorrected`,
    `ae_tendsto_sobolCpiEstimator_and_corrected`,
    `ae_tendsto_sobolCpiEstimator_and_corrected_of_lipschitzWith`,
    `discontinuous_m_sobolCpi_counterexample`, `mHat_nonLipschitz_sobolCpi_counterexample`.

## Formalization Notes

Proposition `\label{prop:fix_n_cal}` (line 532) states convergence under consistency of `mHat` and
`νHat` without assuming continuity or Lipschitz regularity of `m` (or uniform regularity of
`mHat_r`). Both `discontinuous_m_sobolCpi_counterexample` and
`mHat_nonLipschitz_sobolCpi_counterexample` construct a non-degenerate independent-covariate law
(`Cov = I₂`, neither coordinate a function of the other) satisfying additive innovation, additive
noise, and `L²` consistency of `(mHat_r, νHat_r)` for which the expected `nCal = 1` Sobol-CPI
loss difference equals (or converges to) `1` while `(1 + 1 / 1) * totalSobolIndex = 0`. See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17520

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Function NNReal RealInnerProductSpace Topology

/-! ### 1. Consistency and strong-law asymptotic limits -/

section ConsistencyAndStrongLaw

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

omit [Fintype ι] in
private lemma tendsto_integral_sub_sq_of_tendsto_L2 {U : ℕ → Ω → ℝ} {U₀ V : Ω → ℝ}
    (hU₀V : MemLp (fun ω ↦ U₀ ω - V ω) 2 P)
    (hDiff : ∀ r, MemLp (fun ω ↦ U r ω - U₀ ω) 2 P)
    (hTendsto : Tendsto (fun r ↦ ∫ ω, (U r ω - U₀ ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun r ↦ ∫ ω, (U r ω - V ω) ^ 2 ∂P) atTop (𝓝 (∫ ω, (U₀ ω - V ω) ^ 2 ∂P)) := by
  have hCrossZero : Tendsto (fun r ↦ ∫ ω, 2 * ((U r ω - U₀ ω) * (U₀ ω - V ω)) ∂P)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let B : ℝ := ∫ ω, (U₀ ω - V ω) ^ 2 ∂P
    have hB_nonneg : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
    let t : ℝ := (2 * (B + 1)) / ε
    have ht_pos : 0 < t := by positivity
    obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp hTendsto) (ε / (2 * t)) (by positivity)
    refine ⟨R, fun r hr ↦ ?_⟩
    have hr_lt : ∫ ω, (U r ω - U₀ ω) ^ 2 ∂P < ε / (2 * t) := by
      have hdist := hR r hr
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hdist
    have hPointwise : ∀ ω, |2 * ((U r ω - U₀ ω) * (U₀ ω - V ω))| ≤
        t * (U r ω - U₀ ω) ^ 2 + t⁻¹ * (U₀ ω - V ω) ^ 2 := fun ω ↦ by
      have hsq : 0 ≤ (t * |U r ω - U₀ ω| - |U₀ ω - V ω|) ^ 2 := sq_nonneg _
      have hid : t * (t * (U r ω - U₀ ω) ^ 2 + t⁻¹ * (U₀ ω - V ω) ^ 2 -
          |2 * ((U r ω - U₀ ω) * (U₀ ω - V ω))|) =
          (t * |U r ω - U₀ ω| - |U₀ ω - V ω|) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          ← sq_abs (U r ω - U₀ ω), ← sq_abs (U₀ ω - V ω)]
        field_simp [ht_pos.ne']; ring
      nlinarith [nonneg_of_mul_nonneg_right (hid ▸ hsq) ht_pos]
    have hIntCross : Integrable (fun ω ↦ 2 * ((U r ω - U₀ ω) * (U₀ ω - V ω))) P :=
      ((hDiff r).integrable_mul hU₀V).const_mul 2
    have hIntMaj : Integrable (fun ω ↦ t * (U r ω - U₀ ω) ^ 2 + t⁻¹ * (U₀ ω - V ω) ^ 2) P :=
      ((hDiff r).integrable_sq.const_mul t).add (hU₀V.integrable_sq.const_mul t⁻¹)
    have hBound : |∫ ω, 2 * ((U r ω - U₀ ω) * (U₀ ω - V ω)) ∂P| ≤
        t * (∫ ω, (U r ω - U₀ ω) ^ 2 ∂P) + t⁻¹ * B := by
      calc |∫ ω, 2 * ((U r ω - U₀ ω) * (U₀ ω - V ω)) ∂P|
          ≤ ∫ ω, |2 * ((U r ω - U₀ ω) * (U₀ ω - V ω))| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, (t * (U r ω - U₀ ω) ^ 2 + t⁻¹ * (U₀ ω - V ω) ^ 2) ∂P :=
          integral_mono hIntCross.abs hIntMaj hPointwise
        _ = t * (∫ ω, (U r ω - U₀ ω) ^ 2 ∂P) + t⁻¹ * B := by
          rw [integral_add ((hDiff r).integrable_sq.const_mul t)
            (hU₀V.integrable_sq.const_mul t⁻¹), integral_const_mul, integral_const_mul]
    have h1 : t * (∫ ω, (U r ω - U₀ ω) ^ 2 ∂P) < ε / 2 :=
      (mul_lt_mul_of_pos_left hr_lt ht_pos).trans_eq (by field_simp [ht_pos.ne'])
    have h2 : t⁻¹ * B < ε / 2 := by
      have ht_eq : t⁻¹ = ε / (2 * (B + 1)) := by dsimp [t]; rw [inv_div]
      rw [ht_eq]; have hB1 : B + 1 ≠ 0 := by linarith
      calc (ε / (2 * (B + 1))) * B = (ε / 2) * (B / (B + 1)) := by field_simp [hB1]
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity)
        _ = ε / 2 := mul_one _
    rw [Real.dist_eq, sub_zero]; linarith
  have hLim := (hTendsto.add hCrossZero).add_const (∫ ω, (U₀ ω - V ω) ^ 2 ∂P)
  simp only [zero_add] at hLim; refine hLim.congr fun r ↦ ?_
  have hpt : (fun ω ↦ (U r ω - V ω) ^ 2) = fun ω ↦
      ((U r ω - U₀ ω) ^ 2 + 2 * ((U r ω - U₀ ω) * (U₀ ω - V ω))) + (U₀ ω - V ω) ^ 2 := by
    ext ω; ring
  have hDiffSq : Integrable (fun ω ↦ (U r ω - U₀ ω) ^ 2) P := (hDiff r).integrable_sq
  have hU₀VSq : Integrable (fun ω ↦ (U₀ ω - V ω) ^ 2) P := hU₀V.integrable_sq
  have hCrossInt : Integrable (fun ω ↦ 2 * ((U r ω - U₀ ω) * (U₀ ω - V ω))) P :=
    ((hDiff r).integrable_mul hU₀V).const_mul 2
  rw [hpt, integral_add (f := fun ω ↦ (U r ω - U₀ ω) ^ 2 + 2 * ((U r ω - U₀ ω) * (U₀ ω - V ω)))
    (g := fun ω ↦ (U₀ ω - V ω) ^ 2) (hDiffSq.add hCrossInt) hU₀VSq, integral_add hDiffSq hCrossInt]

omit [Fintype ι] in
private lemma tendsto_integral_add_sq_zero {A B : ℕ → Ω → ℝ}
    (hA : ∀ r, MemLp (A r) 2 P) (hB : ∀ r, MemLp (B r) 2 P)
    (hAT : Tendsto (fun r ↦ ∫ ω, (A r ω) ^ 2 ∂P) atTop (𝓝 0))
    (hBT : Tendsto (fun r ↦ ∫ ω, (B r ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun r ↦ ∫ ω, (A r ω + B r ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have hUp : Tendsto (fun r ↦ 2 * (∫ ω, (A r ω) ^ 2 ∂P) + 2 * ∫ ω, (B r ω) ^ 2 ∂P) atTop (𝓝 0) := by
    simpa using (hAT.const_mul 2).add (hBT.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun r ↦ ?_
  have hIAB : Integrable (fun ω ↦ (A r ω + B r ω) ^ 2) P := ((hA r).add (hB r)).integrable_sq
  have hI1 : Integrable (fun ω ↦ 2 * (A r ω) ^ 2) P := (hA r).integrable_sq.const_mul 2
  have hI2 : Integrable (fun ω ↦ 2 * (B r ω) ^ 2) P := (hB r).integrable_sq.const_mul 2
  refine (integral_mono (f := fun ω ↦ (A r ω + B r ω) ^ 2)
      (g := fun ω ↦ 2 * (A r ω) ^ 2 + 2 * (B r ω) ^ 2) hIAB (hI1.add hI2) fun ω ↦ ?_).trans_eq ?_
  · nlinarith [sq_nonneg (A r ω - B r ω)]
  · rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul]

omit [Fintype ι] [MeasurableSpace Ω] in
private lemma mean_sq_le_mean_of_sq {nCal : ℕ} (hnCal : 1 ≤ nCal) (a : Fin nCal → ℝ) :
    ((1 / (nCal : ℝ)) * ∑ k : Fin nCal, a k) ^ 2 ≤
      (1 / (nCal : ℝ)) * ∑ k : Fin nCal, (a k) ^ 2 := by
  have hn0 : (nCal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcs : (∑ k : Fin nCal, a k) ^ 2 ≤ (nCal : ℝ) * ∑ k : Fin nCal, (a k) ^ 2 := by
    have hnonneg : 0 ≤ ∑ k₁ : Fin nCal, ∑ k₂ : Fin nCal, (a k₁ - a k₂) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : ∀ k₁ : Fin nCal, (∑ k₂ : Fin nCal, (a k₁ - a k₂) ^ 2) =
        (nCal : ℝ) * (a k₁) ^ 2 - (2 * ∑ k₂ : Fin nCal, a k₂) * a k₁ +
          ∑ k₂ : Fin nCal, (a k₂) ^ 2 := fun k₁ ↦ by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hexpand : (∑ k₁ : Fin nCal, ∑ k₂ : Fin nCal, (a k₁ - a k₂) ^ 2) =
        2 * ((nCal : ℝ) * ∑ k : Fin nCal, (a k) ^ 2 - (∑ k : Fin nCal, a k) ^ 2) := by
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith
  calc
    ((1 / (nCal : ℝ)) * ∑ k : Fin nCal, a k) ^ 2
        = (1 / (nCal : ℝ)) ^ 2 * (∑ k : Fin nCal, a k) ^ 2 := mul_pow _ _ _
    _ ≤ (1 / (nCal : ℝ)) ^ 2 * ((nCal : ℝ) * ∑ k : Fin nCal, (a k) ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (1 / (nCal : ℝ)) * ∑ k : Fin nCal, (a k) ^ 2 := by field_simp [hn0]

private lemma lipschitz_cpiSample_diff_memLp_and_tendsto
    {X X' : Ω → EuclideanSpace ℝ ι} {j : ι}
    {ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {νHat : ℕ → EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {f : ℕ → EuclideanSpace ℝ ι → ℝ} {Kf : ℝ≥0}
    (hν : Measurable ν) (hνHat : ∀ r, Measurable (νHat r))
    (hX : Measurable X) (hX' : Measurable X') (hId : IdentDistrib X X' P P)
    (hLip : ∀ r, LipschitzWith Kf (f r))
    (hνMem : ∀ r, MemLp (fun ω ↦ νHat r (dropCoord j (X ω)) - ν (dropCoord j (X ω))) 2 P)
    (hνTendsto : Tendsto
      (fun r ↦ ∫ ω, (νHat r (dropCoord j (X ω)) - ν (dropCoord j (X ω))) ^ 2 ∂P)
      atTop (𝓝 0)) :
    (∀ r, MemLp (fun ω ↦ f r (cpiSample j (νHat r) (X ω) (X' ω)) -
        f r (cpiSample j ν (X ω) (X' ω))) 2 P) ∧
      Tendsto (fun r ↦ ∫ ω, (f r (cpiSample j (νHat r) (X ω) (X' ω)) -
        f r (cpiSample j ν (X ω) (X' ω))) ^ 2 ∂P) atTop (𝓝 0) := by
  let d : ℕ → Ω → ℝ := fun r ω ↦ νHat r (dropCoord j (X ω)) - ν (dropCoord j (X ω))
  let d' : ℕ → Ω → ℝ := fun r ω ↦ νHat r (dropCoord j (X' ω)) - ν (dropCoord j (X' ω))
  have hd_id : ∀ r, IdentDistrib (d r) (d' r) P P := fun r ↦
    hId.comp (((hνHat r).comp (measurable_dropCoord j)).sub (hν.comp (measurable_dropCoord j)))
  have hd'Mem : ∀ r, MemLp (d' r) 2 P := fun r ↦ (hd_id r).memLp_snd (hνMem r)
  have hBoundPt : ∀ r ω,
      |f r (cpiSample j (νHat r) (X ω) (X' ω)) - f r (cpiSample j ν (X ω) (X' ω))| ≤
        (Kf : ℝ) * |d r ω - d' r ω| := fun r ω ↦ by
    simpa only [Real.dist_eq, dist_cpiSample_cpiSample] using
      (hLip r).dist_le_mul (cpiSample j (νHat r) (X ω) (X' ω)) (cpiSample j ν (X ω) (X' ω))
  have hMem : ∀ r, MemLp (fun ω ↦ f r (cpiSample j (νHat r) (X ω) (X' ω)) -
      f r (cpiSample j ν (X ω) (X' ω))) 2 P := fun r ↦ by
    have hMaj : MemLp (fun ω ↦ (Kf : ℝ) * (d r ω - d' r ω)) 2 P :=
      ((hνMem r).sub (hd'Mem r)).const_mul _
    have hMeas : AEStronglyMeasurable (fun ω ↦ f r (cpiSample j (νHat r) (X ω) (X' ω)) -
        f r (cpiSample j ν (X ω) (X' ω))) P :=
      (((hLip r).continuous.measurable.comp
        ((measurable_cpiSample j (hνHat r)).comp (hX.prodMk hX'))).sub
        ((hLip r).continuous.measurable.comp
          ((measurable_cpiSample j hν).comp (hX.prodMk hX')))).aestronglyMeasurable
    refine MemLp.mono' hMaj.norm hMeas (.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg Kf)]
    exact hBoundPt r ω
  refine ⟨hMem, ?_⟩
  have hUpper : Tendsto (fun r ↦ 4 * (Kf : ℝ) ^ 2 * ∫ ω, (d r ω) ^ 2 ∂P) atTop (𝓝 0) := by
    simpa using hνTendsto.const_mul (4 * (Kf : ℝ) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun r ↦ ?_
  have hInt1 := (hνMem r).integrable_sq.const_mul (2 * (Kf : ℝ) ^ 2)
  have hInt2 := (hd'Mem r).integrable_sq.const_mul (2 * (Kf : ℝ) ^ 2)
  have hd'Sq : ∫ ω, (d' r ω) ^ 2 ∂P = ∫ ω, (d r ω) ^ 2 ∂P :=
    ((hd_id r).comp (measurable_id.pow_const 2)).integral_eq.symm
  calc
    ∫ ω, (f r (cpiSample j (νHat r) (X ω) (X' ω)) - f r (cpiSample j ν (X ω) (X' ω))) ^ 2 ∂P
        ≤ ∫ ω, (2 * (Kf : ℝ) ^ 2 * (d r ω) ^ 2 + 2 * (Kf : ℝ) ^ 2 * (d' r ω) ^ 2) ∂P := by
      refine integral_mono (hMem r).integrable_sq (hInt1.add hInt2) fun ω ↦ ?_
      have hsq1 : (f r (cpiSample j (νHat r) (X ω) (X' ω)) -
          f r (cpiSample j ν (X ω) (X' ω))) ^ 2 ≤ (Kf : ℝ) ^ 2 * (d r ω - d' r ω) ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hBoundPt r ω) 2
        rwa [sq_abs, mul_pow, sq_abs] at h
      nlinarith [sq_nonneg (d r ω + d' r ω), sq_nonneg (Kf : ℝ)]
    _ = 4 * (Kf : ℝ) ^ 2 * ∫ ω, (d r ω) ^ 2 ∂P := by
      rw [integral_add hInt1 hInt2, integral_const_mul, integral_const_mul, hd'Sq]; ring

private lemma sobolCpi_single_integrable_and_tendsto [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → ℝ} {j : ι}
    {ν mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {m : EuclideanSpace ℝ ι → ℝ} {Km : ℝ≥0}
    {nCal : ℕ} (hnCal : 1 ≤ nCal) {XCal : Fin nCal → Ω → EuclideanSpace ℝ ι}
    {mHat : ℕ → EuclideanSpace ℝ ι → ℝ} {νHat : ℕ → EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hInn : HasAdditiveInnovation P X j ν)
    (hX : Measurable X) (hY : Measurable Y) (hXCal : ∀ k, Measurable (XCal k))
    (hmMinus : Measurable mMinus) (hLip : LipschitzWith Km m) (hνHat : ∀ r, Measurable (νHat r))
    (hYL2 : MemLp Y 2 P)
    (hmEq : (fun ω ↦ m (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance])
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X ω))) =ᵐ[P]
      P[Y | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance])
    (hId : ∀ k, IdentDistrib X (XCal k) P P) (hiIndep : iIndepFun XCal P)
    (hIndepXY : IndepFun (fun ω ↦ (X ω, Y ω)) (fun ω k ↦ XCal k ω) P)
    (hνMem : ∀ r, MemLp (fun ω ↦ νHat r (dropCoord j (X ω)) - ν (dropCoord j (X ω))) 2 P)
    (hmMem : ∀ r, MemLp (fun ω ↦ mHat r (X ω) - m (X ω)) 2 P)
    (hmCpiMem : ∀ r k, MemLp (fun ω ↦ mHat r (cpiSample j (νHat r) (X ω) (XCal k ω)) -
      m (cpiSample j (νHat r) (X ω) (XCal k ω))) 2 P)
    (hνTendsto : Tendsto
      (fun r ↦ ∫ ω, (νHat r (dropCoord j (X ω)) - ν (dropCoord j (X ω))) ^ 2 ∂P) atTop (𝓝 0))
    (hmTendsto : Tendsto (fun r ↦ ∫ ω, (mHat r (X ω) - m (X ω)) ^ 2 ∂P) atTop (𝓝 0))
    (hmCpiTendsto : ∀ k, Tendsto
      (fun r ↦ ∫ ω, (mHat r (cpiSample j (νHat r) (X ω) (XCal k ω)) -
        m (cpiSample j (νHat r) (X ω) (XCal k ω))) ^ 2 ∂P) atTop (𝓝 0)) :
    (∀ r, Integrable (fun ω ↦
      (((1 / (nCal : ℝ)) * ∑ k : Fin nCal, mHat r (cpiSample j (νHat r) (X ω) (XCal k ω)) -
        Y ω) ^ 2 - (mHat r (X ω) - Y ω) ^ 2)) P) ∧
    Tendsto (fun r ↦ ∫ ω,
      (((1 / (nCal : ℝ)) * ∑ k : Fin nCal, mHat r (cpiSample j (νHat r) (X ω) (XCal k ω)) -
        Y ω) ^ 2 - (mHat r (X ω) - Y ω) ^ 2) ∂P)
      atTop (𝓝 ((1 + 1 / (nCal : ℝ)) *
        totalSobolIndex P X Y j (fun a b ↦ (a - b) ^ 2) m mMinus)) := by
  have hm : Measurable m := hLip.continuous.measurable
  have hmL2 : MemLp (fun ω ↦ m (X ω)) 2 P := (hYL2.condExp one_le_two).ae_eq hmEq.symm
  have hIndepX : IndepFun X (fun ω k ↦ XCal k ω) P := hIndepXY.comp measurable_fst measurable_id
  have hLipPart : ∀ k,
      (∀ r, MemLp (fun ω ↦ m (cpiSample j (νHat r) (X ω) (XCal k ω)) -
          m (cpiSample j ν (X ω) (XCal k ω))) 2 P) ∧
        Tendsto (fun r ↦ ∫ ω, (m (cpiSample j (νHat r) (X ω) (XCal k ω)) -
          m (cpiSample j ν (X ω) (XCal k ω))) ^ 2 ∂P) atTop (𝓝 0) := fun k ↦
    lipschitz_cpiSample_diff_memLp_and_tendsto hInn.1 hνHat hX (hXCal k) (hId k)
      (fun _ ↦ hLip) hνMem hνTendsto
  let Δ : ℕ → Fin nCal → Ω → ℝ := fun r k ω ↦
    mHat r (cpiSample j (νHat r) (X ω) (XCal k ω)) - m (cpiSample j ν (X ω) (XCal k ω))
  have hΔMem : ∀ r k, MemLp (Δ r k) 2 P := fun r k ↦ by
    have heq : Δ r k = fun ω ↦
        (mHat r (cpiSample j (νHat r) (X ω) (XCal k ω)) -
          m (cpiSample j (νHat r) (X ω) (XCal k ω))) +
        (m (cpiSample j (νHat r) (X ω) (XCal k ω)) -
          m (cpiSample j ν (X ω) (XCal k ω))) := by ext ω; dsimp [Δ]; ring
    exact heq ▸ (hmCpiMem r k).add ((hLipPart k).1 r)
  have hΔTendsto : ∀ k, Tendsto (fun r ↦ ∫ ω, (Δ r k ω) ^ 2 ∂P) atTop (𝓝 0) := fun k ↦ by
    refine (tendsto_integral_add_sq_zero (fun r ↦ hmCpiMem r k) ((hLipPart k).1)
      (hmCpiTendsto k) ((hLipPart k).2)).congr fun r ↦ ?_
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp [Δ]; ring)
  let MBarHat : ℕ → Ω → ℝ := fun r ω ↦
    (1 / (nCal : ℝ)) * ∑ k : Fin nCal, mHat r (cpiSample j (νHat r) (X ω) (XCal k ω))
  let MBar : Ω → ℝ := fun ω ↦
    (1 / (nCal : ℝ)) * ∑ k : Fin nCal, m (cpiSample j ν (X ω) (XCal k ω))
  have hMBarDiffPt : ∀ r ω, MBarHat r ω - MBar ω =
      (1 / (nCal : ℝ)) * ∑ k : Fin nCal, Δ r k ω := fun r ω ↦ by
    simp only [MBarHat, MBar, Δ, ← mul_sub, ← Finset.sum_sub_distrib]
  have hMBarDiffMem : ∀ r, MemLp (fun ω ↦ MBarHat r ω - MBar ω) 2 P := fun r ↦
    (funext (hMBarDiffPt r)) ▸ (memLp_finsetSum Finset.univ fun k _ ↦ hΔMem r k).const_mul _
  have hMBarTendsto : Tendsto (fun r ↦ ∫ ω, (MBarHat r ω - MBar ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have hSum : Tendsto
        (fun r ↦ (1 / (nCal : ℝ)) * ∑ k : Fin nCal, ∫ ω, (Δ r k ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have hs : Tendsto (fun r ↦ ∑ k : Fin nCal, ∫ ω, (Δ r k ω) ^ 2 ∂P) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun k _ ↦ hΔTendsto k
      simpa using hs.const_mul (1 / (nCal : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun r ↦ ?_
    calc
      ∫ ω, (MBarHat r ω - MBar ω) ^ 2 ∂P
          ≤ ∫ ω, ((1 / (nCal : ℝ)) * ∑ k : Fin nCal, (Δ r k ω) ^ 2) ∂P := by
        refine integral_mono (hMBarDiffMem r).integrable_sq
          ((integrable_finsetSum _ fun k _ ↦ (hΔMem r k).integrable_sq).const_mul _) fun ω ↦ ?_
        rw [hMBarDiffPt r]; exact mean_sq_le_mean_of_sq hnCal fun k ↦ Δ r k ω
      _ = (1 / (nCal : ℝ)) * ∑ k : Fin nCal, ∫ ω, (Δ r k ω) ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hΔMem r k).integrable_sq]
  have hCpiL2 : ∀ k, MemLp (fun ω ↦ m (cpiSample j ν (X ω) (XCal k ω))) 2 P := fun k ↦
    ((hasLaw_cpiSample_of_hasAdditiveInnovation hInn (hId k)
      (hIndepX.comp measurable_id (measurable_pi_apply k)) hX (hXCal k)).comp hm).symm.memLp_snd
      hmL2
  have hMBarL2 : MemLp MBar 2 P := (memLp_finsetSum Finset.univ fun k _ ↦ hCpiL2 k).const_mul _
  have h1L2 : ∀ r, MemLp (fun ω ↦ MBarHat r ω - Y ω) 2 P := fun r ↦ by
    have heq : (fun ω ↦ MBarHat r ω - Y ω) =
        fun ω ↦ (MBarHat r ω - MBar ω) + (MBar ω - Y ω) := by ext ω; ring
    exact heq ▸ (hMBarDiffMem r).add (hMBarL2.sub hYL2)
  have h2L2 : ∀ r, MemLp (fun ω ↦ mHat r (X ω) - Y ω) 2 P := fun r ↦ by
    have heq : (fun ω ↦ mHat r (X ω) - Y ω) =
        fun ω ↦ (mHat r (X ω) - m (X ω)) + (m (X ω) - Y ω) := by ext ω; ring
    exact heq ▸ (hmMem r).add (hmL2.sub hYL2)
  have h1Sq : ∀ r, Integrable (fun ω ↦ (MBarHat r ω - Y ω) ^ 2) P := fun r ↦ (h1L2 r).integrable_sq
  have h2Sq : ∀ r, Integrable (fun ω ↦ (mHat r (X ω) - Y ω) ^ 2) P := fun r ↦ (h2L2 r).integrable_sq
  refine ⟨fun r ↦ (h1Sq r).sub (h2Sq r), ?_⟩
  have hSub := (tendsto_integral_sub_sq_of_tendsto_L2 (hMBarL2.sub hYL2) hMBarDiffMem
    hMBarTendsto).sub (tendsto_integral_sub_sq_of_tendsto_L2 (hmL2.sub hYL2) hmMem hmTendsto)
  have hPop : (∫ ω, (MBar ω - Y ω) ^ 2 ∂P) - ∫ ω, (m (X ω) - Y ω) ^ 2 ∂P =
      (1 + 1 / (nCal : ℝ)) * totalSobolIndex P X Y j (fun a b ↦ (a - b) ^ 2) m mMinus := by
    rw [← integral_sub (f := fun ω ↦ (MBar ω - Y ω) ^ 2) (g := fun ω ↦ (m (X ω) - Y ω) ^ 2)
      (hMBarL2.sub hYL2).integrable_sq (hmL2.sub hYL2).integrable_sq]
    exact integral_sobolCpi_population_sq_eq hnCal hInn hX hY hXCal hm hmMinus hYL2 hmEq
      hmMinusEq hId hiIndep hIndepXY
  rw [← hPop]
  exact hSub.congr fun r ↦ (integral_sub (h1Sq r) (h2Sq r)).symm

omit [Fintype ι] [MeasurableSpace Ω] in
private lemma measurable_sobolCpi_singleTerm {nCal : ℕ} (j : ι)
    {mHat : EuclideanSpace ℝ ι → ℝ} {νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hmHat : Measurable mHat) (hνHat : Measurable νHat) :
    Measurable (fun q : EuclideanSpace ℝ ι × (Fin nCal → EuclideanSpace ℝ ι) × ℝ ↦
      (((1 / (nCal : ℝ)) * ∑ k : Fin nCal, mHat (cpiSample j νHat q.1 (q.2.1 k)) - q.2.2) ^ 2 -
        (mHat q.1 - q.2.2) ^ 2)) := by
  have hsum : Measurable (fun q : EuclideanSpace ℝ ι × (Fin nCal → EuclideanSpace ℝ ι) × ℝ ↦
      ∑ k : Fin nCal, mHat (cpiSample j νHat q.1 (q.2.1 k))) :=
    Finset.measurable_sum _ fun k _ ↦ hmHat.comp ((measurable_cpiSample j hνHat).comp
      (measurable_fst.prodMk ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))))
  exact (((measurable_const.mul hsum).sub (measurable_snd.comp measurable_snd)).pow_const 2).sub
    (((hmHat.comp measurable_fst).sub (measurable_snd.comp measurable_snd)).pow_const 2)

section TestSampleExpectation

variable [IsProbabilityMeasure P] {n nCal : ℕ}
  {X : Fin n → Ω → EuclideanSpace ℝ ι} {XCal : Fin n → Fin nCal → Ω → EuclideanSpace ℝ ι}
  {Y : Fin n → Ω → ℝ} {j : ι}
  {ν mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {m : EuclideanSpace ℝ ι → ℝ} {Km : ℝ≥0}
  {mHat : ℕ → EuclideanSpace ℝ ι → ℝ} {νHat : ℕ → EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}

/-- Expected quadratic-loss `sobolCpiEstimator` on `n ≥ 1` identically distributed test tuples
converges to `(1 + 1 / nCal) * totalSobolIndex` as `(mHat_r, νHat_r)` converge in `L²` and `m` is
Lipschitz. -/
theorem tendsto_integral_sobolCpiEstimator_sq (hn : 1 ≤ n) (hnCal : 1 ≤ nCal) (i₀ : Fin n)
    (hInn : HasAdditiveInnovation P (X i₀) j ν)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXCal : ∀ i k, Measurable (XCal i k)) (hmMinus : Measurable mMinus) (hLip : LipschitzWith Km m)
    (hmHat : ∀ r, Measurable (mHat r)) (hνHat : ∀ r, Measurable (νHat r)) (hYL2 : MemLp (Y i₀) 2 P)
    (hmEq : (fun ω ↦ m (X i₀ ω)) =ᵐ[P] P[Y i₀ | MeasurableSpace.comap (X i₀) inferInstance])
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X i₀ ω))) =ᵐ[P]
      P[Y i₀ | MeasurableSpace.comap (fun ω ↦ dropCoord j (X i₀ ω)) inferInstance])
    (hIdCal : ∀ k, IdentDistrib (X i₀) (XCal i₀ k) P P) (hiIndepCal : iIndepFun (XCal i₀) P)
    (hIndepXYCal : IndepFun (fun ω ↦ (X i₀ ω, Y i₀ ω)) (fun ω k ↦ XCal i₀ k ω) P)
    (hIdTest : ∀ i, IdentDistrib (fun ω ↦ (X i ω, (fun k ↦ XCal i k ω), Y i ω))
      (fun ω ↦ (X i₀ ω, (fun k ↦ XCal i₀ k ω), Y i₀ ω)) P P)
    (hνMem : ∀ r, MemLp (fun ω ↦ νHat r (dropCoord j (X i₀ ω)) - ν (dropCoord j (X i₀ ω))) 2 P)
    (hmMem : ∀ r, MemLp (fun ω ↦ mHat r (X i₀ ω) - m (X i₀ ω)) 2 P)
    (hmCpiMem : ∀ r k, MemLp (fun ω ↦ mHat r (cpiSample j (νHat r) (X i₀ ω) (XCal i₀ k ω)) -
      m (cpiSample j (νHat r) (X i₀ ω) (XCal i₀ k ω))) 2 P)
    (hνTendsto : Tendsto
      (fun r ↦ ∫ ω, (νHat r (dropCoord j (X i₀ ω)) - ν (dropCoord j (X i₀ ω))) ^ 2 ∂P) atTop (𝓝 0))
    (hmTendsto : Tendsto (fun r ↦ ∫ ω, (mHat r (X i₀ ω) - m (X i₀ ω)) ^ 2 ∂P) atTop (𝓝 0))
    (hmCpiTendsto : ∀ k, Tendsto
      (fun r ↦ ∫ ω, (mHat r (cpiSample j (νHat r) (X i₀ ω) (XCal i₀ k ω)) -
        m (cpiSample j (νHat r) (X i₀ ω) (XCal i₀ k ω))) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun r ↦ ∫ ω, sobolCpiEstimator j (fun a b ↦ (a - b) ^ 2) (mHat r) (νHat r)
        (fun i ↦ X i ω) (fun i k ↦ XCal i k ω) (fun i ↦ Y i ω) ∂P)
      atTop (𝓝 ((1 + 1 / (nCal : ℝ)) *
        totalSobolIndex P (X i₀) (Y i₀) j (fun a b ↦ (a - b) ^ 2) m mMinus)) := by
  have hSingle := sobolCpi_single_integrable_and_tendsto hnCal hInn (hX i₀) (hY i₀) (hXCal i₀)
    hmMinus hLip hνHat hYL2 hmEq hmMinusEq hIdCal hiIndepCal hIndepXYCal hνMem hmMem
    hmCpiMem hνTendsto hmTendsto hmCpiTendsto
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine hSingle.2.congr fun r ↦ ?_
  let φ : EuclideanSpace ℝ ι × (Fin nCal → EuclideanSpace ℝ ι) × ℝ → ℝ := fun q ↦
    (((1 / (nCal : ℝ)) * ∑ k : Fin nCal, mHat r (cpiSample j (νHat r) q.1 (q.2.1 k)) - q.2.2) ^ 2 -
      (mHat r q.1 - q.2.2) ^ 2)
  have hφ : Measurable φ := measurable_sobolCpi_singleTerm j (hmHat r) (hνHat r)
  have hId_i : ∀ i, IdentDistrib
      (fun ω ↦ φ (X i ω, (fun k ↦ XCal i k ω), Y i ω))
      (fun ω ↦ φ (X i₀ ω, (fun k ↦ XCal i₀ k ω), Y i₀ ω)) P P := fun i ↦ (hIdTest i).comp hφ
  have hInt_i : ∀ i, Integrable (fun ω ↦ φ (X i ω, (fun k ↦ XCal i k ω), Y i ω)) P := fun i ↦
    (hId_i i).integrable_iff.mpr (hSingle.1 r)
  simp only [sobolCpiEstimator_def]
  change _ = ∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n, φ (X i ω, (fun k ↦ XCal i k ω), Y i ω) ∂P
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hInt_i i]
  have hEqEach : ∀ i : Fin n,
      (∫ ω, φ (X i ω, (fun k ↦ XCal i k ω), Y i ω) ∂P) =
        ∫ ω, φ (X i₀ ω, (fun k ↦ XCal i₀ k ω), Y i₀ ω) ∂P := fun i ↦ (hId_i i).integral_eq
  simp_rw [hEqEach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, one_div_mul_cancel hn0, one_mul]

/-- Expected bias-corrected `sobolCpiCorrected` estimator on `n ≥ 1` identically distributed test
tuples converges to `totalSobolIndex` as `(mHat_r, νHat_r)` converge in `L²` and `m` is
Lipschitz. -/
theorem tendsto_integral_sobolCpiCorrected (hn : 1 ≤ n) (hnCal : 1 ≤ nCal) (i₀ : Fin n)
    (hInn : HasAdditiveInnovation P (X i₀) j ν)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXCal : ∀ i k, Measurable (XCal i k)) (hmMinus : Measurable mMinus) (hLip : LipschitzWith Km m)
    (hmHat : ∀ r, Measurable (mHat r)) (hνHat : ∀ r, Measurable (νHat r)) (hYL2 : MemLp (Y i₀) 2 P)
    (hmEq : (fun ω ↦ m (X i₀ ω)) =ᵐ[P] P[Y i₀ | MeasurableSpace.comap (X i₀) inferInstance])
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X i₀ ω))) =ᵐ[P]
      P[Y i₀ | MeasurableSpace.comap (fun ω ↦ dropCoord j (X i₀ ω)) inferInstance])
    (hIdCal : ∀ k, IdentDistrib (X i₀) (XCal i₀ k) P P) (hiIndepCal : iIndepFun (XCal i₀) P)
    (hIndepXYCal : IndepFun (fun ω ↦ (X i₀ ω, Y i₀ ω)) (fun ω k ↦ XCal i₀ k ω) P)
    (hIdTest : ∀ i, IdentDistrib (fun ω ↦ (X i ω, (fun k ↦ XCal i k ω), Y i ω))
      (fun ω ↦ (X i₀ ω, (fun k ↦ XCal i₀ k ω), Y i₀ ω)) P P)
    (hνMem : ∀ r, MemLp (fun ω ↦ νHat r (dropCoord j (X i₀ ω)) - ν (dropCoord j (X i₀ ω))) 2 P)
    (hmMem : ∀ r, MemLp (fun ω ↦ mHat r (X i₀ ω) - m (X i₀ ω)) 2 P)
    (hmCpiMem : ∀ r k, MemLp (fun ω ↦ mHat r (cpiSample j (νHat r) (X i₀ ω) (XCal i₀ k ω)) -
      m (cpiSample j (νHat r) (X i₀ ω) (XCal i₀ k ω))) 2 P)
    (hνTendsto : Tendsto
      (fun r ↦ ∫ ω, (νHat r (dropCoord j (X i₀ ω)) - ν (dropCoord j (X i₀ ω))) ^ 2 ∂P) atTop (𝓝 0))
    (hmTendsto : Tendsto (fun r ↦ ∫ ω, (mHat r (X i₀ ω) - m (X i₀ ω)) ^ 2 ∂P) atTop (𝓝 0))
    (hmCpiTendsto : ∀ k, Tendsto
      (fun r ↦ ∫ ω, (mHat r (cpiSample j (νHat r) (X i₀ ω) (XCal i₀ k ω)) -
        m (cpiSample j (νHat r) (X i₀ ω) (XCal i₀ k ω))) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun r ↦ ∫ ω, sobolCpiCorrected j (mHat r) (νHat r)
        (fun i ↦ X i ω) (fun i k ↦ XCal i k ω) (fun i ↦ Y i ω) ∂P)
      atTop (𝓝 (totalSobolIndex P (X i₀) (Y i₀) j (fun a b ↦ (a - b) ^ 2) m mMinus)) := by
  have hScale := (tendsto_integral_sobolCpiEstimator_sq hn hnCal i₀ hInn hX hY hXCal hmMinus hLip
    hmHat hνHat hYL2 hmEq hmMinusEq hIdCal hiIndepCal hIndepXYCal hIdTest hνMem hmMem hmCpiMem
    hνTendsto hmTendsto hmCpiTendsto).const_mul ((nCal : ℝ) / ((nCal : ℝ) + 1))
  have hnCal0 : (nCal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnCal1 : (nCal : ℝ) + 1 ≠ 0 := by positivity
  have hs : ((nCal : ℝ) / ((nCal : ℝ) + 1)) * (1 + 1 / (nCal : ℝ)) = 1 := by
    field_simp [hnCal0, hnCal1]
  rw [← mul_assoc, hs, one_mul] at hScale
  exact hScale.congr fun _ ↦ by simp only [sobolCpiCorrected_def, integral_const_mul]

end TestSampleExpectation

section StrongLawStream

variable [IsProbabilityMeasure P] {nCal : ℕ}
  {X : ℕ → Ω → EuclideanSpace ℝ ι} {XCal : ℕ → Fin nCal → Ω → EuclideanSpace ℝ ι}
  {Y : ℕ → Ω → ℝ} {j : ι}
  {ν mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {m : EuclideanSpace ℝ ι → ℝ} {Km : ℝ≥0}
  {mHat : ℕ → EuclideanSpace ℝ ι → ℝ} {νHat : ℕ → EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}

/-- Strong-law and consistency asymptotic convergence for `sobolCpiEstimator` and
`sobolCpiCorrected` along a pairwise-independent identically distributed test stream
`(X_i, XCal_i, Y_i)_{i ∈ ℕ}`: almost surely, for every training index `r`, as `nTest → ∞` the
empirical estimators converge to their population expectations `μ_r` and
`(nCal / (nCal + 1)) * μ_r`, which satisfy `μ_r → (1 + 1 / nCal) * totalSobolIndex` and
`(nCal / (nCal + 1)) * μ_r → totalSobolIndex` as `r → ∞`. -/
theorem ae_tendsto_sobolCpiEstimator_and_corrected (hnCal : 1 ≤ nCal)
    (hInn : HasAdditiveInnovation P (X 0) j ν)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXCal : ∀ i k, Measurable (XCal i k)) (hmMinus : Measurable mMinus) (hLip : LipschitzWith Km m)
    (hmHat : ∀ r, Measurable (mHat r)) (hνHat : ∀ r, Measurable (νHat r)) (hYL2 : MemLp (Y 0) 2 P)
    (hmEq : (fun ω ↦ m (X 0 ω)) =ᵐ[P] P[Y 0 | MeasurableSpace.comap (X 0) inferInstance])
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X 0 ω))) =ᵐ[P]
      P[Y 0 | MeasurableSpace.comap (fun ω ↦ dropCoord j (X 0 ω)) inferInstance])
    (hIdCal : ∀ k, IdentDistrib (X 0) (XCal 0 k) P P) (hiIndepCal : iIndepFun (XCal 0) P)
    (hIndepXYCal : IndepFun (fun ω ↦ (X 0 ω, Y 0 ω)) (fun ω k ↦ XCal 0 k ω) P)
    (hIndepTest : Pairwise ((· ⟂ᵢ[P] ·) on fun i ω ↦ (X i ω, (fun k ↦ XCal i k ω), Y i ω)))
    (hIdTest : ∀ i, IdentDistrib (fun ω ↦ (X i ω, (fun k ↦ XCal i k ω), Y i ω))
      (fun ω ↦ (X 0 ω, (fun k ↦ XCal 0 k ω), Y 0 ω)) P P)
    (hνMem : ∀ r, MemLp (fun ω ↦ νHat r (dropCoord j (X 0 ω)) - ν (dropCoord j (X 0 ω))) 2 P)
    (hmMem : ∀ r, MemLp (fun ω ↦ mHat r (X 0 ω) - m (X 0 ω)) 2 P)
    (hmCpiMem : ∀ r k, MemLp (fun ω ↦ mHat r (cpiSample j (νHat r) (X 0 ω) (XCal 0 k ω)) -
      m (cpiSample j (νHat r) (X 0 ω) (XCal 0 k ω))) 2 P)
    (hνTendsto : Tendsto
      (fun r ↦ ∫ ω, (νHat r (dropCoord j (X 0 ω)) - ν (dropCoord j (X 0 ω))) ^ 2 ∂P) atTop (𝓝 0))
    (hmTendsto : Tendsto (fun r ↦ ∫ ω, (mHat r (X 0 ω) - m (X 0 ω)) ^ 2 ∂P) atTop (𝓝 0))
    (hmCpiTendsto : ∀ k, Tendsto
      (fun r ↦ ∫ ω, (mHat r (cpiSample j (νHat r) (X 0 ω) (XCal 0 k ω)) -
        m (cpiSample j (νHat r) (X 0 ω) (XCal 0 k ω))) ^ 2 ∂P) atTop (𝓝 0)) :
    let μ : ℕ → ℝ := fun r ↦ ∫ ω,
      (((1 / (nCal : ℝ)) * ∑ k : Fin nCal, mHat r (cpiSample j (νHat r) (X 0 ω) (XCal 0 k ω)) -
        Y 0 ω) ^ 2 - (mHat r (X 0 ω) - Y 0 ω) ^ 2) ∂P
    (∀ᵐ ω ∂P, ∀ r : ℕ,
      Tendsto (fun nTest : ℕ ↦ sobolCpiEstimator j (fun a b ↦ (a - b) ^ 2) (mHat r) (νHat r)
        (fun i : Fin nTest ↦ X i ω) (fun i k ↦ XCal i k ω) (fun i : Fin nTest ↦ Y i ω))
        atTop (𝓝 (μ r)) ∧
      Tendsto (fun nTest : ℕ ↦ sobolCpiCorrected j (mHat r) (νHat r)
        (fun i : Fin nTest ↦ X i ω) (fun i k ↦ XCal i k ω) (fun i : Fin nTest ↦ Y i ω))
        atTop (𝓝 (((nCal : ℝ) / ((nCal : ℝ) + 1)) * μ r))) ∧
    Tendsto μ atTop (𝓝 ((1 + 1 / (nCal : ℝ)) *
      totalSobolIndex P (X 0) (Y 0) j (fun a b ↦ (a - b) ^ 2) m mMinus)) ∧
    Tendsto (fun r ↦ ((nCal : ℝ) / ((nCal : ℝ) + 1)) * μ r) atTop
      (𝓝 (totalSobolIndex P (X 0) (Y 0) j (fun a b ↦ (a - b) ^ 2) m mMinus)) := by
  intro μ
  have hSingle := sobolCpi_single_integrable_and_tendsto hnCal hInn (hX 0) (hY 0) (hXCal 0)
    hmMinus hLip hνHat hYL2 hmEq hmMinusEq hIdCal hiIndepCal hIndepXYCal hνMem hmMem
    hmCpiMem hνTendsto hmTendsto hmCpiTendsto
  have hSLLN : ∀ r : ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun nTest : ℕ ↦ sobolCpiEstimator j (fun a b ↦ (a - b) ^ 2) (mHat r) (νHat r)
        (fun i : Fin nTest ↦ X i ω) (fun i k ↦ XCal i k ω) (fun i : Fin nTest ↦ Y i ω))
        atTop (𝓝 (μ r)) ∧
      Tendsto (fun nTest : ℕ ↦ sobolCpiCorrected j (mHat r) (νHat r)
        (fun i : Fin nTest ↦ X i ω) (fun i k ↦ XCal i k ω) (fun i : Fin nTest ↦ Y i ω))
        atTop (𝓝 (((nCal : ℝ) / ((nCal : ℝ) + 1)) * μ r)) := fun r ↦ by
    let φ : EuclideanSpace ℝ ι × (Fin nCal → EuclideanSpace ℝ ι) × ℝ → ℝ := fun q ↦
      (((1 / (nCal : ℝ)) * ∑ k : Fin nCal, mHat r (cpiSample j (νHat r) q.1 (q.2.1 k)) -
        q.2.2) ^ 2 - (mHat r q.1 - q.2.2) ^ 2)
    have hφ : Measurable φ := measurable_sobolCpi_singleTerm j (hmHat r) (hνHat r)
    let Z : ℕ → Ω → ℝ := fun i ω ↦ φ (X i ω, (fun k ↦ XCal i k ω), Y i ω)
    have hPairwise : Pairwise ((· ⟂ᵢ[P] ·) on Z) := fun i₁ i₂ hne ↦ (hIndepTest hne).comp hφ hφ
    have hIdent : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i ↦ (hIdTest i).comp hφ
    filter_upwards [ProbabilityTheory.strong_law_ae Z (hSingle.1 r) hPairwise hIdent] with ω hω
    have hEst : Tendsto (fun nTest : ℕ ↦ sobolCpiEstimator j (fun a b ↦ (a - b) ^ 2) (mHat r)
        (νHat r) (fun i : Fin nTest ↦ X i ω) (fun i k ↦ XCal i k ω) (fun i : Fin nTest ↦ Y i ω))
        atTop (𝓝 (μ r)) := hω.congr fun nTest ↦ by
      rw [sobolCpiEstimator_def, smul_eq_mul, one_div (nTest : ℝ),
        ← Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω) nTest]
    exact ⟨hEst, (hEst.const_mul ((nCal : ℝ) / ((nCal : ℝ) + 1))).congr fun _ ↦
      (sobolCpiCorrected_def _ _ _ _ _ _).symm⟩
  have hnCal0 : (nCal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnCal1 : (nCal : ℝ) + 1 ≠ 0 := by positivity
  have hs : ((nCal : ℝ) / ((nCal : ℝ) + 1)) * (1 + 1 / (nCal : ℝ)) = 1 := by
    field_simp [hnCal0, hnCal1]
  have hCorrLim := hSingle.2.const_mul ((nCal : ℝ) / ((nCal : ℝ) + 1))
  rw [← mul_assoc, hs, one_mul] at hCorrLim
  exact ⟨ae_all_iff.mpr hSLLN, hSingle.2, hCorrLim⟩

/-- Sufficient condition for strong-law and consistency convergence when `mHat_r` is uniformly
`KmHat`-Lipschitz: only `L²(P_X)` consistency of `mHat_r` and `νHat_r` is required. -/
theorem ae_tendsto_sobolCpiEstimator_and_corrected_of_lipschitzWith {KmHat : ℝ≥0} (hnCal : 1 ≤ nCal)
    (hInn : HasAdditiveInnovation P (X 0) j ν)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXCal : ∀ i k, Measurable (XCal i k)) (hmMinus : Measurable mMinus) (hLip : LipschitzWith Km m)
    (hLipHat : ∀ r, LipschitzWith KmHat (mHat r)) (hνHat : ∀ r, Measurable (νHat r))
    (hYL2 : MemLp (Y 0) 2 P)
    (hmEq : (fun ω ↦ m (X 0 ω)) =ᵐ[P] P[Y 0 | MeasurableSpace.comap (X 0) inferInstance])
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X 0 ω))) =ᵐ[P]
      P[Y 0 | MeasurableSpace.comap (fun ω ↦ dropCoord j (X 0 ω)) inferInstance])
    (hIdCal : ∀ k, IdentDistrib (X 0) (XCal 0 k) P P) (hiIndepCal : iIndepFun (XCal 0) P)
    (hIndepXYCal : IndepFun (fun ω ↦ (X 0 ω, Y 0 ω)) (fun ω k ↦ XCal 0 k ω) P)
    (hIndepTest : Pairwise ((· ⟂ᵢ[P] ·) on fun i ω ↦ (X i ω, (fun k ↦ XCal i k ω), Y i ω)))
    (hIdTest : ∀ i, IdentDistrib (fun ω ↦ (X i ω, (fun k ↦ XCal i k ω), Y i ω))
      (fun ω ↦ (X 0 ω, (fun k ↦ XCal 0 k ω), Y 0 ω)) P P)
    (hνMem : ∀ r, MemLp (fun ω ↦ νHat r (dropCoord j (X 0 ω)) - ν (dropCoord j (X 0 ω))) 2 P)
    (hmMem : ∀ r, MemLp (fun ω ↦ mHat r (X 0 ω) - m (X 0 ω)) 2 P)
    (hνTendsto : Tendsto
      (fun r ↦ ∫ ω, (νHat r (dropCoord j (X 0 ω)) - ν (dropCoord j (X 0 ω))) ^ 2 ∂P) atTop (𝓝 0))
    (hmTendsto : Tendsto (fun r ↦ ∫ ω, (mHat r (X 0 ω) - m (X 0 ω)) ^ 2 ∂P) atTop (𝓝 0)) :
    let μ : ℕ → ℝ := fun r ↦ ∫ ω,
      (((1 / (nCal : ℝ)) * ∑ k : Fin nCal, mHat r (cpiSample j (νHat r) (X 0 ω) (XCal 0 k ω)) -
        Y 0 ω) ^ 2 - (mHat r (X 0 ω) - Y 0 ω) ^ 2) ∂P
    (∀ᵐ ω ∂P, ∀ r : ℕ,
      Tendsto (fun nTest : ℕ ↦ sobolCpiEstimator j (fun a b ↦ (a - b) ^ 2) (mHat r) (νHat r)
        (fun i : Fin nTest ↦ X i ω) (fun i k ↦ XCal i k ω) (fun i : Fin nTest ↦ Y i ω))
        atTop (𝓝 (μ r)) ∧
      Tendsto (fun nTest : ℕ ↦ sobolCpiCorrected j (mHat r) (νHat r)
        (fun i : Fin nTest ↦ X i ω) (fun i k ↦ XCal i k ω) (fun i : Fin nTest ↦ Y i ω))
        atTop (𝓝 (((nCal : ℝ) / ((nCal : ℝ) + 1)) * μ r))) ∧
    Tendsto μ atTop (𝓝 ((1 + 1 / (nCal : ℝ)) *
      totalSobolIndex P (X 0) (Y 0) j (fun a b ↦ (a - b) ^ 2) m mMinus)) ∧
    Tendsto (fun r ↦ ((nCal : ℝ) / ((nCal : ℝ) + 1)) * μ r) atTop
      (𝓝 (totalSobolIndex P (X 0) (Y 0) j (fun a b ↦ (a - b) ^ 2) m mMinus)) := by
  have hmHat : ∀ r, Measurable (mHat r) := fun r ↦ (hLipHat r).continuous.measurable
  have hm : Measurable m := hLip.continuous.measurable
  have hIndepX : IndepFun (X 0) (fun ω k ↦ XCal 0 k ω) P :=
    hIndepXYCal.comp measurable_fst measurable_id
  have hPartHat := fun k ↦ lipschitz_cpiSample_diff_memLp_and_tendsto hInn.1 hνHat (hX 0)
    (hXCal 0 k) (hIdCal k) hLipHat hνMem hνTendsto
  have hPartM := fun k ↦ lipschitz_cpiSample_diff_memLp_and_tendsto hInn.1 hνHat (hX 0)
    (hXCal 0 k) (hIdCal k) (fun _ ↦ hLip) hνMem hνTendsto
  have hCpiLaw : ∀ k, IdentDistrib
      (fun ω ↦ cpiSample j ν (X 0 ω) (XCal 0 k ω)) (X 0) P P := fun k ↦
    hasLaw_cpiSample_of_hasAdditiveInnovation hInn (hIdCal k)
      (hIndepX.comp measurable_id (measurable_pi_apply k)) (hX 0) (hXCal 0 k)
  have hMidMem : ∀ r k, MemLp (fun ω ↦ mHat r (cpiSample j ν (X 0 ω) (XCal 0 k ω)) -
      m (cpiSample j ν (X 0 ω) (XCal 0 k ω))) 2 P := fun r k ↦
    ((hCpiLaw k).comp ((hmHat r).sub hm)).symm.memLp_snd (hmMem r)
  have hmCpiMem : ∀ r k, MemLp (fun ω ↦ mHat r (cpiSample j (νHat r) (X 0 ω) (XCal 0 k ω)) -
      m (cpiSample j (νHat r) (X 0 ω) (XCal 0 k ω))) 2 P := fun r k ↦ by
    have heq : (fun ω ↦ mHat r (cpiSample j (νHat r) (X 0 ω) (XCal 0 k ω)) -
        m (cpiSample j (νHat r) (X 0 ω) (XCal 0 k ω))) = fun ω ↦
      ((mHat r (cpiSample j (νHat r) (X 0 ω) (XCal 0 k ω)) -
          mHat r (cpiSample j ν (X 0 ω) (XCal 0 k ω))) +
        (mHat r (cpiSample j ν (X 0 ω) (XCal 0 k ω)) -
          m (cpiSample j ν (X 0 ω) (XCal 0 k ω)))) -
      (m (cpiSample j (νHat r) (X 0 ω) (XCal 0 k ω)) -
        m (cpiSample j ν (X 0 ω) (XCal 0 k ω))) := by ext ω; ring
    exact heq ▸ (((hPartHat k).1 r).add (hMidMem r k)).sub ((hPartM k).1 r)
  have hmCpiTendsto : ∀ k, Tendsto
      (fun r ↦ ∫ ω, (mHat r (cpiSample j (νHat r) (X 0 ω) (XCal 0 k ω)) -
        m (cpiSample j (νHat r) (X 0 ω) (XCal 0 k ω))) ^ 2 ∂P) atTop (𝓝 0) := fun k ↦ by
    have hMidTendsto : Tendsto (fun r ↦ ∫ ω, (mHat r (cpiSample j ν (X 0 ω) (XCal 0 k ω)) -
        m (cpiSample j ν (X 0 ω) (XCal 0 k ω))) ^ 2 ∂P) atTop (𝓝 0) :=
      hmTendsto.congr fun r ↦ (((hCpiLaw k).comp (((hmHat r).sub hm).pow_const 2)).integral_eq).symm
    have h12 := tendsto_integral_add_sq_zero ((hPartHat k).1) (fun r ↦ hMidMem r k)
      ((hPartHat k).2) hMidTendsto
    have hNegM : Tendsto (fun r ↦ ∫ ω, (-(m (cpiSample j (νHat r) (X 0 ω) (XCal 0 k ω)) -
        m (cpiSample j ν (X 0 ω) (XCal 0 k ω)))) ^ 2 ∂P) atTop (𝓝 0) :=
      ((hPartM k).2).congr fun r ↦ integral_congr_ae (.of_forall fun _ ↦ (neg_sq _).symm)
    refine (tendsto_integral_add_sq_zero (fun r ↦ ((hPartHat k).1 r).add (hMidMem r k))
      (fun r ↦ ((hPartM k).1 r).neg) h12 hNegM).congr fun r ↦ ?_
    exact integral_congr_ae (.of_forall fun _ ↦ by simp only [Pi.add_apply, Pi.neg_apply]; ring)
  exact ae_tendsto_sobolCpiEstimator_and_corrected hnCal hInn hX hY hXCal hmMinus hLip hmHat
    hνHat hYL2 hmEq hmMinusEq hIdCal hiIndepCal hIndepXYCal hIndepTest hIdTest hνMem hmMem
    hmCpiMem hνTendsto hmTendsto hmCpiTendsto

end StrongLawStream

end ConsistencyAndStrongLaw

/-! ### 2. Non-degenerate regularity counterexamples -/

section DiscontinuousCounterexample

private noncomputable def radBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProb_radBoolMeasure : IsProbabilityMeasure radBoolMeasure := by
  refine ⟨?_⟩
  rw [radBoolMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp [ENNReal.inv_two_add_inv_two]

private noncomputable def radGaussX₀ : Measure (Bool × ℝ) :=
  radBoolMeasure.prod (gaussianReal 0 1)

private noncomputable def radGaussP : Measure ((Bool × ℝ) × (Bool × ℝ)) :=
  radGaussX₀.prod radGaussX₀

private noncomputable def radGaussX : (Bool × ℝ) × (Bool × ℝ) → EuclideanSpace ℝ (Fin 2) :=
  fun ω ↦ WithLp.toLp 2 ![if ω.1.1 then (1 : ℝ) else -1, ω.1.2]

private noncomputable def radGaussXCal :
    Fin 1 → (Bool × ℝ) × (Bool × ℝ) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ω ↦ WithLp.toLp 2 ![if ω.2.1 then (1 : ℝ) else -1, ω.2.2]

private lemma isProb_radGaussX₀ : IsProbabilityMeasure radGaussX₀ := by
  have _ := isProb_radBoolMeasure; dsimp [radGaussX₀]; infer_instance

private lemma isProb_radGaussP : IsProbabilityMeasure radGaussP := by
  have _ := isProb_radGaussX₀; dsimp [radGaussP]; infer_instance

private lemma measurable_ite_bool {α : Type*} [MeasurableSpace α] {f : α → Bool}
    (hf : Measurable f) : Measurable (fun a ↦ if f a then (1 : ℝ) else -1) :=
  (measurable_of_countable fun b : Bool ↦ if b then (1 : ℝ) else -1).comp hf

private lemma measurable_vec2 {α : Type*} [MeasurableSpace α] {f₀ f₁ : α → ℝ}
    (h₀ : Measurable f₀) (h₁ : Measurable f₁) :
    Measurable (fun a ↦ WithLp.toLp 2 ![f₀ a, f₁ a]) := by
  have heq : (fun a ↦ WithLp.toLp 2 ![f₀ a, f₁ a]) =
      fun a ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then f₀ a else f₁ a := by
    ext a i; fin_cases i <;> rfl
  rw [heq]
  refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · simpa using h₀
  · simpa using h₁

private lemma measurable_radGaussX : Measurable radGaussX :=
  measurable_vec2 (measurable_ite_bool measurable_fst.fst) measurable_fst.snd

private lemma radGauss_fst_fst_law :
    HasLaw (fun ω : (Bool × ℝ) × (Bool × ℝ) ↦ if ω.1.1 then (1 : ℝ) else -1)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1))
      radGaussP := by
  have _ := isProb_radBoolMeasure; have _ := isProb_radGaussX₀; have _ := isProb_radGaussP
  let g : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hg : Measurable g := measurable_of_countable _
  have h1 : (radGaussP.map Prod.fst).map Prod.fst = radBoolMeasure := by
    rw [radGaussP, Measure.map_fst_prod, measure_univ, one_smul, radGaussX₀,
      Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨(measurable_ite_bool measurable_fst.fst).aemeasurable, ?_⟩
  have hfun : (fun ω : (Bool × ℝ) × (Bool × ℝ) ↦ if ω.1.1 then (1 : ℝ) else -1) =
      g ∘ (Prod.fst ∘ Prod.fst) := rfl
  rw [hfun, ← Measure.map_map hg (measurable_fst.comp measurable_fst),
    ← Measure.map_map measurable_fst measurable_fst, h1]
  ext s hs
  rw [Measure.map_apply hg hs]
  simp only [radBoolMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (hg hs), g]
  by_cases h1s : (1 : ℝ) ∈ s <;> by_cases h2s : (-1 : ℝ) ∈ s <;>
    simp [Set.indicator, h1s, h2s]

private lemma radGauss_fst_snd_law :
    HasLaw (fun ω : (Bool × ℝ) × (Bool × ℝ) ↦ ω.1.2) (gaussianReal 0 1) radGaussP := by
  have _ := isProb_radBoolMeasure; have _ := isProb_radGaussX₀
  exact ⟨measurable_fst.snd.aemeasurable, by
    rw [show (fun ω : (Bool × ℝ) × (Bool × ℝ) ↦ ω.1.2) = Prod.snd ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_snd measurable_fst, radGaussP, Measure.map_fst_prod,
      measure_univ, one_smul, radGaussX₀, Measure.map_snd_prod, measure_univ, one_smul]⟩

private lemma indepFun_comp_measurePreserving {Ω Ω' α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : Ω → Ω'} (hmp : MeasurePreserving φ μ ν) {f : Ω' → α} {g : Ω' → β}
    (hf : Measurable f) (hg : Measurable g) (h : IndepFun f g ν) :
    IndepFun (f ∘ φ) (g ∘ φ) μ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp hmp.measurable).aemeasurable
      (hg.comp hmp.measurable).aemeasurable,
    show (fun ω ↦ ((f ∘ φ) ω, (g ∘ φ) ω)) = (fun p ↦ (f p, g p)) ∘ φ from rfl,
    ← Measure.map_map (hf.prodMk hg) hmp.measurable, hmp.map_eq,
    ← Measure.map_map hf hmp.measurable, hmp.map_eq,
    ← Measure.map_map hg hmp.measurable, hmp.map_eq]
  exact (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp h

private lemma radGauss_cov_eq (i j : Fin 2) :
    cov[fun ω ↦ radGaussX ω i, fun ω ↦ radGaussX ω j; radGaussP] =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  have _ := isProb_radBoolMeasure; have _ := isProb_radGaussX₀; have _ := isProb_radGaussP
  let x0 : (Bool × ℝ) × (Bool × ℝ) → ℝ := fun ω ↦ if ω.1.1 then 1 else -1
  let x1 : (Bool × ℝ) × (Bool × ℝ) → ℝ := fun ω ↦ ω.1.2
  have hx0Mem : MemLp x0 2 radGaussP :=
    MemLp.of_bound (measurable_ite_bool measurable_fst.fst).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by dsimp [x0]; split_ifs <;> norm_num)
  have hx1Mem : MemLp x1 2 radGaussP := radGauss_fst_snd_law.memLp (memLp_id_gaussianReal 2)
  have hx0Mean : ∫ ω, x0 ω ∂radGaussP = 0 := by
    rw [radGauss_fst_fst_law.integral_eq,
      integral_add_measure (integrable_dirac (by simp) |>.smul_measure (by norm_num))
        (integrable_dirac (by simp) |>.smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
  have hx0Sq : ∫ ω, x0 ω ^ 2 ∂radGaussP = 1 := by
    have heq : (fun ω ↦ x0 ω ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω; dsimp [x0]; split_ifs <;> norm_num
    rw [heq, integral_const, probReal_univ, one_smul]
  have hx1Var : Var[x1; radGaussP] = 1 := by
    simpa using radGauss_fst_snd_law.variance_eq.trans variance_id_gaussianReal
  have hind01 : IndepFun x0 x1 radGaussP := by
    have hmp : MeasurePreserving (Prod.fst : (Bool × ℝ) × (Bool × ℝ) → Bool × ℝ) radGaussP
        radGaussX₀ := ⟨measurable_fst, Measure.fst_prod⟩
    have hm0 : Measurable fun b : Bool ↦ if b then (1 : ℝ) else -1 := measurable_of_countable _
    exact indepFun_comp_measurePreserving hmp (hm0.comp measurable_fst) measurable_snd
      (indepFun_prod hm0 measurable_id)
  fin_cases i <;> fin_cases j
  · change cov[x0, x0; radGaussP] = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    rw [Matrix.one_apply_eq, covariance_self hx0Mem.aemeasurable, variance_eq_sub hx0Mem, hx0Mean]
    simpa [Pi.pow_apply] using hx0Sq
  · change cov[x0, x1; radGaussP] = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    rw [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    exact hind01.covariance_eq_zero hx0Mem hx1Mem
  · change cov[x1, x0; radGaussP] = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    rw [Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    exact hind01.symm.covariance_eq_zero hx1Mem hx0Mem
  · change cov[x1, x1; radGaussP] = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    rw [Matrix.one_apply_eq, covariance_self hx1Mem.aemeasurable]; exact hx1Var

private lemma ae_radBoolMeasure {Q : Bool → Prop} (h : ∀ᵐ b ∂radBoolMeasure, Q b) :
    Q true ∧ Q false := by
  have hT : radBoolMeasure {true} ≠ 0 := by simp [radBoolMeasure, add_apply, smul_apply]
  have hF : radBoolMeasure {false} ≠ 0 := by simp [radBoolMeasure, add_apply, smul_apply]
  refine ⟨?_, ?_⟩
  · by_contra hnt; exact hT (measure_mono_null (Set.singleton_subset_iff.mpr hnt) (ae_iff.mp h))
  · by_contra hnt; exact hF (measure_mono_null (Set.singleton_subset_iff.mpr hnt) (ae_iff.mp h))

private lemma radGauss_not_fun_zero_of_one :
    ¬ ∃ f : ℝ → ℝ, (fun ω ↦ radGaussX ω 0) =ᵐ[radGaussP] fun ω ↦ f (radGaussX ω 1) := by
  have _ := isProb_radBoolMeasure; have _ := isProb_radGaussX₀; have _ := isProb_radGaussP
  rintro ⟨f, hf⟩
  have h0 (ω : (Bool × ℝ) × (Bool × ℝ)) : radGaussX ω 0 = if ω.1.1 then (1 : ℝ) else -1 := by
    simp [radGaussX]
  have h1x (ω : (Bool × ℝ) × (Bool × ℝ)) : radGaussX ω 1 = ω.1.2 := by simp [radGaussX]
  have hf' : ∀ᵐ ω ∂radGaussP, (if ω.1.1 then (1 : ℝ) else -1) = f ω.1.2 :=
    hf.mono fun ω hω ↦ by simpa only [h0 ω, h1x ω] using hω
  rw [radGaussP] at hf'
  have h1 := Measure.ae_ae_of_ae_prod hf'
  rw [radGaussX₀] at h1
  have h2 := Measure.ae_ae_of_ae_prod h1
  obtain ⟨hbTrue, hbFalse⟩ := ae_radBoolMeasure h2
  obtain ⟨x₁, hx₁⟩ := (hbTrue.and hbFalse).exists
  obtain ⟨q, hqt, hqf⟩ := (hx₁.1.and hx₁.2).exists
  simp at hqt hqf
  linarith

private lemma radGauss_not_fun_one_of_zero :
    ¬ ∃ f : ℝ → ℝ, (fun ω ↦ radGaussX ω 1) =ᵐ[radGaussP] fun ω ↦ f (radGaussX ω 0) := by
  have _ := isProb_radBoolMeasure; have _ := isProb_radGaussX₀; have _ := isProb_radGaussP
  rintro ⟨f, hf⟩
  have hsub : ∀ᵐ ω ∂radGaussP, ω.1.2 ∈ ({f 1, f (-1)} : Set ℝ) := by
    filter_upwards [hf] with ω hω
    change radGaussX ω 1 = f (radGaussX ω 0) at hω
    dsimp [radGaussX] at hω; split_ifs at hω <;> simp [hω]
  have hNull : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hm : MeasurableSet {ω : (Bool × ℝ) × (Bool × ℝ) | ω.1.2 ∈ ({f 1, f (-1)} : Set ℝ)} :=
    ((measurableSet_singleton (f 1)).union (measurableSet_singleton (f (-1)))).preimage
      measurable_fst.snd
  have hzero : radGaussP {ω | ω.1.2 ∈ ({f 1, f (-1)} : Set ℝ)} = 0 := by
    rw [show {ω : (Bool × ℝ) × (Bool × ℝ) | ω.1.2 ∈ ({f 1, f (-1)} : Set ℝ)} =
        (fun ω ↦ ω.1.2) ⁻¹' {f 1, f (-1)} from rfl,
      ← Measure.map_apply measurable_fst.snd (by measurability), radGauss_fst_snd_law.map_eq,
      show ({f 1, f (-1)} : Set ℝ) = {f 1} ∪ {f (-1)} from rfl]
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  have hU := measure_univ (μ := radGaussP)
  have hcompl : radGaussP ({ω : (Bool × ℝ) × (Bool × ℝ) | ω.1.2 ∈ ({f 1, f (-1)} : Set ℝ)}ᶜ) = 0 :=
    ae_iff.mp hsub
  rw [← measure_add_measure_compl hm, hzero, zero_add, hcompl] at hU
  exact zero_ne_one hU

private lemma radGauss_hasAdditiveInnovation_zero :
    HasAdditiveInnovation radGaussP radGaussX 0 (fun _ ↦ 0) := by
  have _ := isProb_radBoolMeasure; have _ := isProb_radGaussX₀; have _ := isProb_radGaussP
  rw [hasAdditiveInnovation_iff]
  have hx0Mean : ∫ ω, (radGaussX ω 0 - 0) ∂radGaussP = 0 := by
    rw [show (fun ω ↦ radGaussX ω 0 - (0 : ℝ)) = fun ω ↦ if ω.1.1 then (1 : ℝ) else -1 by
        ext ω; simp [radGaussX],
      radGauss_fst_fst_law.integral_eq,
      integral_add_measure (integrable_dirac (by simp) |>.smul_measure (by norm_num))
        (integrable_dirac (by simp) |>.smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
  have hind : IndepFun (fun ω ↦ radGaussX ω 0 - 0) (fun ω ↦ dropCoord 0 (radGaussX ω))
      radGaussP := by
    have hmp : MeasurePreserving (Prod.fst : (Bool × ℝ) × (Bool × ℝ) → Bool × ℝ) radGaussP
        radGaussX₀ := ⟨measurable_fst, Measure.fst_prod⟩
    let g1 : Bool → ℝ := fun b ↦ if b then 1 else -1
    let g2 : ℝ → EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} :=
      fun t ↦ WithLp.toLp 2 fun _ ↦ t
    have hg1 : Measurable g1 := measurable_of_countable _
    have hg2 : Measurable g2 := (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun _ ↦
      measurable_id)
    have hind0 : IndepFun (fun p : Bool × ℝ ↦ g1 p.1) (fun p : Bool × ℝ ↦ g2 p.2) radGaussX₀ :=
      indepFun_prod hg1 hg2
    refine (indepFun_comp_measurePreserving hmp (hg1.comp measurable_fst)
      (hg2.comp measurable_snd) hind0).congr (.of_forall fun ω ↦ by simp [g1, radGaussX])
      (.of_forall fun ω ↦ by ext ⟨l, hl⟩; fin_cases l <;> [exact absurd rfl hl;
        simp [g2, radGaussX]])
  exact ⟨measurable_const, hind, hx0Mean⟩

private lemma radGauss_xCal_laws :
    (∀ k, IdentDistrib radGaussX (radGaussXCal k) radGaussP radGaussP) ∧
    iIndepFun radGaussXCal radGaussP ∧
    IndepFun (fun ω ↦ (radGaussX ω, (1 : ℝ))) (fun ω k ↦ radGaussXCal k ω) radGaussP := by
  have _ := isProb_radBoolMeasure; have _ := isProb_radGaussX₀; have _ := isProb_radGaussP
  let gX : Bool × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 ![if p.1 then (1 : ℝ) else -1, p.2]
  have hgX : Measurable gX :=
    measurable_vec2 (measurable_ite_bool measurable_fst) measurable_snd
  have hIdFstSnd : IdentDistrib (Prod.fst : (Bool × ℝ) × (Bool × ℝ) → Bool × ℝ) Prod.snd
      radGaussP radGaussP :=
    ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by
      change radGaussP.fst = radGaussP.snd
      rw [radGaussP, Measure.fst_prod, Measure.snd_prod]⟩
  have hId : ∀ k : Fin 1, IdentDistrib radGaussX (radGaussXCal k) radGaussP radGaussP := fun k ↦ by
    fin_cases k; exact hIdFstSnd.comp hgX
  have hiIndep : iIndepFun radGaussXCal radGaussP := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s _
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨k₀, hk₀⟩
    · simp
    · rcases Fin.eq_zero k₀ with rfl
      have hS : S = Finset.univ := Finset.eq_univ_of_forall fun k ↦ by
        rcases Fin.eq_zero k with rfl; exact hk₀
      subst hS; simp
  have hInd : IndepFun (fun ω ↦ (radGaussX ω, (1 : ℝ))) (fun ω k ↦ radGaussXCal k ω) radGaussP :=
    indepFun_prod (hgX.prodMk (measurable_const (a := (1 : ℝ))))
      (Measurable.of_eval fun _ : Fin 1 ↦ hgX)
  exact ⟨hId, hiIndep, hInd⟩

private lemma radGauss_nuHat_tendsto :
    let ν : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ := fun _ ↦ 0
    let νHat : ℕ → EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ :=
      fun r z ↦ z ⟨1, by decide⟩ / ((r : ℝ) + 2)
    Tendsto (fun r ↦ ∫ ω, (νHat r (dropCoord 0 (radGaussX ω)) -
        ν (dropCoord 0 (radGaussX ω))) ^ 2 ∂radGaussP) atTop (𝓝 0) := by
  have _ := isProb_radBoolMeasure; have _ := isProb_radGaussX₀; have _ := isProb_radGaussP
  intro ν νHat
  have hsq1 : ∫ ω : (Bool × ℝ) × (Bool × ℝ), ω.1.2 ^ 2 ∂radGaussP = 1 := by
    have hv := variance_eq_sub (radGauss_fst_snd_law.memLp (memLp_id_gaussianReal 2))
    have hvar : Var[fun ω : (Bool × ℝ) × (Bool × ℝ) ↦ ω.1.2; radGaussP] = 1 :=
      radGauss_fst_snd_law.variance_eq.trans (by simp)
    have hmean : ∫ ω : (Bool × ℝ) × (Bool × ℝ), ω.1.2 ∂radGaussP = 0 :=
      radGauss_fst_snd_law.integral_eq.trans integral_id_gaussianReal
    rw [hvar, hmean] at hv; simp only [Pi.pow_apply] at hv; linarith
  have hIntEq : ∀ r : ℕ, ∫ ω, (νHat r (dropCoord 0 (radGaussX ω)) -
      ν (dropCoord 0 (radGaussX ω))) ^ 2 ∂radGaussP = (1 / ((r : ℝ) + 2)) ^ 2 := fun r ↦ by
    have hpt : (fun ω ↦ (νHat r (dropCoord 0 (radGaussX ω)) -
        ν (dropCoord 0 (radGaussX ω))) ^ 2) = fun ω ↦ (1 / ((r : ℝ) + 2)) ^ 2 * ω.1.2 ^ 2 := by
      ext ω; simp only [νHat, ν, dropCoord_apply, radGaussX, Matrix.cons_val_one,
        Matrix.cons_val_zero]; ring
    rw [hpt, integral_const_mul, hsq1, mul_one]
  have h1 : Tendsto (fun r : ℕ ↦ 1 / ((r : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun r ↦ by
      dsimp only [Function.comp_apply]; push_cast; ring
  exact (by simpa using h1.pow 2 : Tendsto (fun r : ℕ ↦ (1 / ((r : ℝ) + 2)) ^ 2)
    atTop (𝓝 0)).congr fun r ↦ (hIntEq r).symm

private lemma radGauss_snd_eq_fun_null {f : Bool × ℝ → ℝ} (hf : Measurable f) :
    radGaussP {ω : (Bool × ℝ) × (Bool × ℝ) | ω.1.2 = f ω.2} = 0 := by
  have _ := isProb_radBoolMeasure; have _ := isProb_radGaussX₀; have _ := isProb_radGaussP
  have hNull : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hMeas : MeasurableSet {ω : (Bool × ℝ) × (Bool × ℝ) | ω.1.2 = f ω.2} :=
    measurableSet_eq_fun measurable_fst.snd (hf.comp measurable_snd)
  rw [radGaussP, Measure.prod_apply_symm hMeas]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hMeas)).mpr
    (.of_forall fun q ↦ ?_)
  have hMeasQ : MeasurableSet {p : Bool × ℝ | p.2 = f q} :=
    measurableSet_eq_fun measurable_snd measurable_const
  dsimp only
  rw [show (fun x : Bool × ℝ ↦ (x, q)) ⁻¹' {ω | ω.1.2 = f ω.2} = {p : Bool × ℝ | p.2 = f q}
      from rfl, radGaussX₀, Measure.prod_apply hMeasQ]
  have hSlice : ∀ b : Bool, (gaussianReal 0 1) (Prod.mk b ⁻¹' {p : Bool × ℝ | p.2 = f q}) = 0 :=
    fun b ↦ by
      rw [show Prod.mk b ⁻¹' {p : Bool × ℝ | p.2 = f q} = {f q} from rfl, measure_singleton]
  simp_rw [hSlice]; simp

/-- Non-degenerate independent-covariate counterexample (`X₀ ~ Rademacher({-1, 1})` independent
of `X₁ ~ gaussianReal 0 1`, covariance `1 : Matrix (Fin 2) (Fin 2) ℝ`, neither coordinate a
function of the other) showing that discontinuous bounded measurable `m` breaks fixed-`nCal`
Sobol-CPI consistency under `L²` consistency of `νHat_r` even when `mHat_r = m` is exact,
additive innovation holds, and additive noise holds: for `nCal = 1`, the expected squared-loss
difference equals `1` for every `r` whereas `(1 + 1 / 1) * totalSobolIndex = 0`. -/
theorem discontinuous_m_sobolCpi_counterexample :
    let μB : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let μX₀ : Measure (Bool × ℝ) := μB.prod (gaussianReal 0 1)
    let P : Measure ((Bool × ℝ) × (Bool × ℝ)) := μX₀.prod μX₀
    let X : (Bool × ℝ) × (Bool × ℝ) → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ WithLp.toLp 2 ![if ω.1.1 then (1 : ℝ) else -1, ω.1.2]
    let XCal : Fin 1 → (Bool × ℝ) × (Bool × ℝ) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ω ↦ WithLp.toLp 2 ![if ω.2.1 then (1 : ℝ) else -1, ω.2.2]
    let Y : (Bool × ℝ) × (Bool × ℝ) → ℝ := fun _ ↦ 1
    let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if |x 0| = 1 then 1 else 0
    let mMinus : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ := fun _ ↦ 1
    let mHat : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ m
    let ν : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ := fun _ ↦ 0
    let νHat : ℕ → EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ :=
      fun r z ↦ z ⟨1, by decide⟩ / ((r : ℝ) + 2)
    IsProbabilityMeasure P ∧
      Matrix.PosDef (Matrix.of fun i j : Fin 2 ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]) ∧
      (∀ i j : Fin 2, cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
      (¬ ∃ f : ℝ → ℝ, (fun ω ↦ X ω 0) =ᵐ[P] fun ω ↦ f (X ω 1)) ∧
      (¬ ∃ f : ℝ → ℝ, (fun ω ↦ X ω 1) =ᵐ[P] fun ω ↦ f (X ω 0)) ∧
      HasAdditiveInnovation P X 0 ν ∧
      HasAdditiveNoise P X Y m ∧
      (∀ k, IdentDistrib X (XCal k) P P) ∧
      iIndepFun XCal P ∧
      IndepFun (fun ω ↦ (X ω, Y ω)) (fun ω k ↦ XCal k ω) P ∧
      (∀ r, mHat r = m) ∧
      Tendsto (fun r ↦ ∫ ω, (νHat r (dropCoord 0 (X ω)) - ν (dropCoord 0 (X ω))) ^ 2 ∂P)
        atTop (𝓝 0) ∧
      (1 + 1 / (1 : ℝ)) * totalSobolIndex P X Y 0 (fun a b ↦ (a - b) ^ 2) m mMinus = 0 ∧
      ∀ r : ℕ, ∫ ω, (((1 / (1 : ℝ)) *
          ∑ k : Fin 1, mHat r (cpiSample 0 (νHat r) (X ω) (XCal k ω)) - Y ω) ^ 2 -
          (mHat r (X ω) - Y ω) ^ 2) ∂P = 1 := by
  intro μB μX₀ P X XCal Y m mMinus mHat ν νHat
  have _ : IsProbabilityMeasure P := isProb_radGaussP
  have hCov : Matrix.PosDef
      (Matrix.of fun i j : Fin 2 ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]) := by
    have hMat : (Matrix.of fun i j : Fin 2 ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]) = 1 := by
      ext i j; exact radGauss_cov_eq i j
    rw [hMat]; exact Matrix.PosDef.one
  have hm : Measurable m := Measurable.ite (measurableSet_eq_fun
    (continuous_abs.measurable.comp (measurable_eval_euclideanSpace 0)) measurable_const)
    measurable_const measurable_const
  have hNoise : HasAdditiveNoise P X Y m := by
    rw [hasAdditiveNoise_iff]
    have hzero : (fun ω : (Bool × ℝ) × (Bool × ℝ) ↦ Y ω - m (X ω)) = fun _ ↦ 0 := by
      ext ω; simp only [Y, m, X, Matrix.cons_val_zero]; split_ifs <;> simp_all
    rw [hzero]; exact ⟨hm, indepFun_const_left 0 _, integral_zero _ _⟩
  obtain ⟨hIdCal, hiIndepCal, hIndepXY⟩ := radGauss_xCal_laws
  have hTSI : (1 + 1 / (1 : ℝ)) *
      totalSobolIndex P X Y 0 (fun a b ↦ (a - b) ^ 2) m mMinus = 0 := by
    rw [totalSobolIndex_def]
    have hEq : (fun ω : (Bool × ℝ) × (Bool × ℝ) ↦ (m (X ω) - Y ω) ^ 2) = fun _ ↦ 0 := by
      ext ω; simp only [Y, m, X, Matrix.cons_val_zero]; split_ifs <;> simp_all
    simp [mMinus, Y, hEq]
  refine ⟨isProb_radGaussP, hCov, radGauss_cov_eq, radGauss_not_fun_zero_of_one,
    radGauss_not_fun_one_of_zero, radGauss_hasAdditiveInnovation_zero, hNoise, hIdCal, hiIndepCal,
    hIndepXY, fun _ ↦ rfl, radGauss_nuHat_tendsto, hTSI, fun r ↦ ?_⟩
  have hNull₁ : P {ω : (Bool × ℝ) × (Bool × ℝ) | ω.1.2 = ω.2.2} = 0 :=
    radGauss_snd_eq_fun_null measurable_snd
  have hNull₂ : P {ω : (Bool × ℝ) × (Bool × ℝ) |
      ω.1.2 = ω.2.2 - 2 * ((if ω.2.1 then (1 : ℝ) else -1) * ((r : ℝ) + 2))} = 0 :=
    radGauss_snd_eq_fun_null (measurable_snd.sub (measurable_const.mul
      (((measurable_of_countable _ : Measurable fun b : Bool ↦ if b then (1 : ℝ) else -1).comp
        measurable_fst).mul measurable_const)))
  have hae : (fun ω : (Bool × ℝ) × (Bool × ℝ) ↦ (((1 / (1 : ℝ)) *
        ∑ k : Fin 1, mHat r (cpiSample 0 (νHat r) (X ω) (XCal k ω)) - Y ω) ^ 2 -
        (mHat r (X ω) - Y ω) ^ 2)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null hNull₁ hNull₂)
    by_contra hne
    rw [Set.mem_union, not_or] at hne
    have h0ne : |cpiSample 0 (νHat r) (X ω) (XCal 0 ω) 0| ≠ 1 := by
      rw [cpiSample_apply_eq]
      simp only [νHat, dropCoord_apply, X, XCal, Matrix.cons_val_zero, Matrix.cons_val_one]
      intro hAbs
      set a : ℝ := if ω.2.1 then 1 else -1
      set d : ℝ := (ω.1.2 - ω.2.2) / ((r : ℝ) + 2)
      have ha2 : a ^ 2 = 1 := by dsimp [a]; split_ifs <;> norm_num
      have hsq : (a + d) ^ 2 = 1 := by
        rw [← sq_abs (a + d),
          show ω.1.2 / ((r : ℝ) + 2) + (a - ω.2.2 / ((r : ℝ) + 2)) = a + d by dsimp [d]; ring] at *
        rw [hAbs, one_pow]
      have hfac : d * (d + 2 * a) = 0 := by linarith
      have hrPos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
      rcases mul_eq_zero.mp hfac with hd0 | hd2
      · exact hne.1 (sub_eq_zero.mp ((div_eq_zero_iff.mp hd0).resolve_right hrPos.ne'))
      · have hval : ω.1.2 - ω.2.2 = -2 * (a * ((r : ℝ) + 2)) := by
          have : d = -2 * a := by linarith
          dsimp [d] at this; rw [div_eq_iff hrPos.ne'] at this; linarith
        dsimp [a] at hval
        exact hne.2 (show ω.1.2 = ω.2.2 - 2 * ((if ω.2.1 then (1 : ℝ) else -1) * ((r : ℝ) + 2)) by
          rw [← sub_eq_zero, show ω.1.2 - (ω.2.2 - 2 * ((if ω.2.1 then (1 : ℝ) else -1) *
              ((r : ℝ) + 2))) = (ω.1.2 - ω.2.2) - (-2 * ((if ω.2.1 then (1 : ℝ) else -1) *
              ((r : ℝ) + 2))) by ring, hval, sub_self])
    have hmCpi : mHat r (cpiSample 0 (νHat r) (X ω) (XCal 0 ω)) = 0 := by
      dsimp only [mHat, m]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (h0ne h)
    have hX0 : |X ω 0| = 1 := by
      change |![if ω.1.1 then (1 : ℝ) else -1, ω.1.2] 0| = 1
      simp only [Matrix.cons_val_zero]; split_ifs <;> norm_num
    have hmX : mHat r (X ω) = 1 := by
      dsimp only [mHat, m]; exact ite_eq_left_iff.mpr fun h ↦ absurd hX0 h
    apply hω
    rw [Fin.sum_univ_one, hmCpi, hmX]; norm_num [Y]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Non-degenerate independent-covariate counterexample (`Cov = I₂`, neither coordinate a function
of the other) showing that even when the true regression function `m` is `0`-Lipschitz (`m = 1`),
uniform Lipschitz regularity of `mHat_r` cannot be omitted in fixed-`nCal` Sobol-CPI consistency:
each `mHat_r` is continuous and `((r + 2)^2)`-Lipschitz with `mHat_r(X) = m(X)` everywhere and
`νHat_r` `L²`-consistent, yet the expected `nCal = 1` Sobol-CPI estimate converges to `1` while
`(1 + 1 / 1) * totalSobolIndex = 0`. -/
theorem mHat_nonLipschitz_sobolCpi_counterexample :
    let μB : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let μX₀ : Measure (Bool × ℝ) := μB.prod (gaussianReal 0 1)
    let P : Measure ((Bool × ℝ) × (Bool × ℝ)) := μX₀.prod μX₀
    let X : (Bool × ℝ) × (Bool × ℝ) → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ WithLp.toLp 2 ![if ω.1.1 then (1 : ℝ) else -1, ω.1.2]
    let XCal : Fin 1 → (Bool × ℝ) × (Bool × ℝ) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ω ↦ WithLp.toLp 2 ![if ω.2.1 then (1 : ℝ) else -1, ω.2.2]
    let Y : (Bool × ℝ) × (Bool × ℝ) → ℝ := fun _ ↦ 1
    let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let mMinus : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ := fun _ ↦ 1
    let mHat : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun r x ↦ max (1 - ((r : ℝ) + 2) ^ 2 * abs (abs (x 0) - 1)) 0
    let ν : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ := fun _ ↦ 0
    let νHat : ℕ → EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ :=
      fun r z ↦ z ⟨1, by decide⟩ / ((r : ℝ) + 2)
    IsProbabilityMeasure P ∧
      Matrix.PosDef (Matrix.of fun i j : Fin 2 ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]) ∧
      (¬ ∃ f : ℝ → ℝ, (fun ω ↦ X ω 0) =ᵐ[P] fun ω ↦ f (X ω 1)) ∧
      (¬ ∃ f : ℝ → ℝ, (fun ω ↦ X ω 1) =ᵐ[P] fun ω ↦ f (X ω 0)) ∧
      HasAdditiveInnovation P X 0 ν ∧
      HasAdditiveNoise P X Y m ∧
      (∀ k, IdentDistrib X (XCal k) P P) ∧
      iIndepFun XCal P ∧
      IndepFun (fun ω ↦ (X ω, Y ω)) (fun ω k ↦ XCal k ω) P ∧
      LipschitzWith 0 m ∧
      (∀ r : ℕ, LipschitzWith ⟨((r : ℝ) + 2) ^ 2, by positivity⟩ (mHat r)) ∧
      (∀ r ω, mHat r (X ω) = m (X ω)) ∧
      Tendsto (fun r ↦ ∫ ω, (mHat r (X ω) - m (X ω)) ^ 2 ∂P) atTop (𝓝 0) ∧
      Tendsto (fun r ↦ ∫ ω, (νHat r (dropCoord 0 (X ω)) - ν (dropCoord 0 (X ω))) ^ 2 ∂P)
        atTop (𝓝 0) ∧
      (1 + 1 / (1 : ℝ)) * totalSobolIndex P X Y 0 (fun a b ↦ (a - b) ^ 2) m mMinus = 0 ∧
      Tendsto (fun r ↦ ∫ ω, (((1 / (1 : ℝ)) *
          ∑ k : Fin 1, mHat r (cpiSample 0 (νHat r) (X ω) (XCal k ω)) - Y ω) ^ 2 -
          (mHat r (X ω) - Y ω) ^ 2) ∂P) atTop (𝓝 1) := by
  intro μB μX₀ P X XCal Y m mMinus mHat ν νHat
  have _ : IsProbabilityMeasure P := isProb_radGaussP
  have hCov : Matrix.PosDef
      (Matrix.of fun i j : Fin 2 ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]) := by
    have hMat : (Matrix.of fun i j : Fin 2 ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]) = 1 := by
      ext i j; exact radGauss_cov_eq i j
    rw [hMat]; exact Matrix.PosDef.one
  have hNoise : HasAdditiveNoise P X Y m := by
    rw [hasAdditiveNoise_iff, show (fun ω : (Bool × ℝ) × (Bool × ℝ) ↦ Y ω - m (X ω)) =
      fun _ ↦ 0 by ext; simp [Y, m]]
    exact ⟨measurable_const, indepFun_const_left 0 _, integral_zero _ _⟩
  obtain ⟨hIdCal, hiIndepCal, hIndepXY⟩ := radGauss_xCal_laws
  have hmHatLip : ∀ r : ℕ, LipschitzWith ⟨((r : ℝ) + 2) ^ 2, by positivity⟩ (mHat r) := fun r ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq]
      have h0 : |x 0 - y 0| ≤ dist x y := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
      have h1 : abs (abs (x 0) - 1 - (abs (y 0) - 1)) ≤ |x 0 - y 0| := by
        rw [show abs (x 0) - 1 - (abs (y 0) - 1) = abs (x 0) - abs (y 0) by ring]
        exact abs_abs_sub_abs_le_abs_sub (x 0) (y 0)
      have h2 : abs (abs (abs (x 0) - 1) - abs (abs (y 0) - 1)) ≤ |x 0 - y 0| :=
        (abs_abs_sub_abs_le_abs_sub _ _).trans h1
      have hmax : |mHat r x - mHat r y| ≤
          abs ((1 - ((r : ℝ) + 2) ^ 2 * abs (abs (x 0) - 1)) -
            (1 - ((r : ℝ) + 2) ^ 2 * abs (abs (y 0) - 1))) := by
        dsimp [mHat]
        rw [← Real.dist_eq, ← Real.dist_eq]
        exact (abs_max_sub_max_le_max _ 0 _ 0).trans (by simp)
      rw [show (1 - ((r : ℝ) + 2) ^ 2 * abs (abs (x 0) - 1)) -
            (1 - ((r : ℝ) + 2) ^ 2 * abs (abs (y 0) - 1)) =
          -((r : ℝ) + 2) ^ 2 * (abs (abs (x 0) - 1) - abs (abs (y 0) - 1)) by ring,
        abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ((r : ℝ) + 2))] at hmax
      exact hmax.trans (mul_le_mul_of_nonneg_left (h2.trans h0) (sq_nonneg _))
  have hmHatX : ∀ r ω, mHat r (X ω) = m (X ω) := fun r ω ↦ by
    dsimp [mHat, m, X]; split_ifs <;> norm_num
  have hmTendsto : Tendsto (fun r ↦ ∫ ω, (mHat r (X ω) - m (X ω)) ^ 2 ∂P) atTop (𝓝 0) := by
    simp [hmHatX]
  have hTSI : (1 + 1 / (1 : ℝ)) *
      totalSobolIndex P X Y 0 (fun a b ↦ (a - b) ^ 2) m mMinus = 0 := by
    rw [totalSobolIndex_def]; simp [m, mMinus, Y]
  have hNull : P {ω : (Bool × ℝ) × (Bool × ℝ) | ω.1.2 = ω.2.2} = 0 :=
    radGauss_snd_eq_fun_null measurable_snd
  let F : ℕ → (Bool × ℝ) × (Bool × ℝ) → ℝ := fun r ω ↦
    (mHat r (cpiSample 0 (νHat r) (X ω) (XCal 0 ω)) - Y ω) ^ 2 - (mHat r (X ω) - Y ω) ^ 2
  have hFMeas : ∀ r, AEStronglyMeasurable (F r) P := fun r ↦ by
    have hmH := (hmHatLip r).continuous.measurable
    have hcpi : Measurable fun ω ↦ cpiSample 0 (νHat r) (X ω) (XCal 0 ω) :=
      (measurable_cpiSample 0 (by fun_prop : Measurable (νHat r))).comp
        (measurable_radGaussX.prodMk
          (measurable_vec2 (measurable_ite_bool measurable_snd.fst) measurable_snd.snd))
    exact ((((hmH.comp hcpi).sub measurable_const).pow_const 2).sub
      ((hmH.comp measurable_radGaussX).sub measurable_const |>.pow_const 2)
      ).aestronglyMeasurable
  have hmHatBnd : ∀ r x, 0 ≤ mHat r x ∧ mHat r x ≤ 1 := fun r x ↦
    ⟨le_max_right _ _, max_le (sub_le_self _ (mul_nonneg (sq_nonneg _) (abs_nonneg _))) zero_le_one⟩
  have hFBnd : ∀ r, ∀ᵐ ω ∂P, ‖F r ω‖ ≤ 1 := fun r ↦ .of_forall fun ω ↦ by
    have hb := hmHatBnd r (cpiSample 0 (νHat r) (X ω) (XCal 0 ω))
    have hF_eq : F r ω = (mHat r (cpiSample 0 (νHat r) (X ω) (XCal 0 ω)) - 1) ^ 2 := by
      simp [F, hmHatX, m, Y]
    rw [hF_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hb.1, hb.2]
  have hFLim : ∀ᵐ ω ∂P, Tendsto (fun r ↦ F r ω) atTop (𝓝 1) := by
    have haeNe : ∀ᵐ ω ∂P, ω.1.2 ≠ ω.2.2 := ae_iff.mpr (by simpa using hNull)
    filter_upwards [haeNe] with ω hω
    let Δ := ω.1.2 - ω.2.2
    have hΔPos : 0 < |Δ| := abs_pos.mpr (sub_ne_zero.mpr hω)
    have hev : ∀ᶠ r : ℕ in atTop, mHat r (cpiSample 0 (νHat r) (X ω) (XCal 0 ω)) = 0 := by
      refine eventually_atTop.mpr ⟨Nat.ceil (max (2 * |Δ|) (1 / |Δ|)), fun r hr ↦ ?_⟩
      have hrc : max (2 * |Δ|) (1 / |Δ|) ≤ (r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hr)
      have hr2Δ : 2 * |Δ| < (r : ℝ) + 2 := (le_max_left _ _ |>.trans hrc).trans_lt (by linarith)
      have hr1Δ : 1 / |Δ| < (r : ℝ) + 2 := (le_max_right _ _ |>.trans hrc).trans_lt (by linarith)
      have hc0 : cpiSample 0 (νHat r) (X ω) (XCal 0 ω) 0 =
          (if ω.2.1 then (1 : ℝ) else -1) + Δ / ((r : ℝ) + 2) := by
        rw [cpiSample_apply_eq]; simp only [νHat, dropCoord_apply, X, XCal, Matrix.cons_val_zero,
          Matrix.cons_val_one, Δ]; ring
      set a : ℝ := if ω.2.1 then 1 else -1
      set d : ℝ := Δ / ((r : ℝ) + 2)
      have hrPos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
      have hdHalf : |d| < 1 / 2 := by
        rw [abs_div, abs_of_pos hrPos, div_lt_iff₀ hrPos]; linarith
      have hadEq : abs (abs (a + d) - 1) = |d| := by
        have hpos : 0 ≤ 1 + a * d := by
          have := (abs_lt.mp hdHalf).1; have := (abs_lt.mp hdHalf).2
          dsimp [a] at *; split_ifs <;> linarith
        have haAbs : |a + d| = 1 + a * d := by
          have hsign : |a| = 1 := by dsimp [a]; split_ifs <;> norm_num
          calc |a + d| = |a * (1 + a * d)| := by
                congr 1; dsimp [a]; split_ifs <;> ring
            _ = |a| * |1 + a * d| := abs_mul _ _
            _ = 1 + a * d := by rw [hsign, one_mul, abs_of_nonneg hpos]
        rw [haAbs, add_sub_cancel_left, abs_mul,
          show |a| = 1 by dsimp [a]; split_ifs <;> norm_num, one_mul]
      have hge1 : 1 ≤ ((r : ℝ) + 2) ^ 2 * abs (abs (a + d) - 1) := by
        rw [hadEq, abs_div, abs_of_pos hrPos, show ((r : ℝ) + 2) ^ 2 * (|Δ| / ((r : ℝ) + 2)) =
            ((r : ℝ) + 2) * |Δ| by field_simp [hrPos.ne']]
        rw [div_lt_iff₀ hΔPos] at hr1Δ; linarith
      dsimp only [mHat]; rw [hc0]; exact max_eq_right (by linarith)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with r hr
    simp [F, hr, hmHatX, m, Y]
  refine ⟨isProb_radGaussP, hCov, radGauss_not_fun_zero_of_one, radGauss_not_fun_one_of_zero,
    radGauss_hasAdditiveInnovation_zero, hNoise, hIdCal, hiIndepCal, hIndepXY,
    LipschitzWith.const 1, hmHatLip, hmHatX, hmTendsto, radGauss_nuHat_tendsto, hTSI, ?_⟩
  have hFEq : (fun r : ℕ ↦ ∫ ω, (((1 / (1 : ℝ)) *
      ∑ k : Fin 1, mHat r (cpiSample 0 (νHat r) (X ω) (XCal k ω)) - Y ω) ^ 2 -
      (mHat r (X ω) - Y ω) ^ 2) ∂P) = fun r ↦ ∫ ω, F r ω ∂P := by
    ext r; refine integral_congr_ae (.of_forall fun ω ↦ by simp [F])
  rw [hFEq]
  exact (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hFMeas
    (integrable_const 1) hFBnd hFLim).trans_eq (by simp)

end DiscontinuousCounterexample

end Papers.arxiv_2501_17520

end
