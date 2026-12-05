module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Calvert, Dana Randall, "Local-global
   correlations of dynamics on disordered energy landscapes", arXiv:2508.04501,
   https://arxiv.org/abs/2508.04501. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04501.CorrelationRatio
public import Papers.arxiv_2508_04501.GaussianConcentration
public import Papers.arxiv_2508_04501.InverseGammaVar

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Main Theorems for Local--Global Correlations on Disordered Energy Landscapes

Combines the deterministic correlation-ratio lower bound, inverse-gamma reciprocal sample-variance
moments, and Gaussian concentration bounds to establish Proposition 4.7 (`\label{prop:r2}`),
Theorem 1 (`\label{thm:rho}`), and Theorem 2 (`\label{thm:rem}`) of Calvert--Randall
(`arXiv:2508.04501v1`).

## Main declarations

* `Papers.arxiv_2508_04501.finiteSizeFactor`: explicit finite-`n` factor
  `n / (n - 3) + √430 * n / ((n - 3) * √(n - 5)) = 1 + O(n^{-1/2})`.
* `Papers.arxiv_2508_04501.expected_variance_ratio_le`,
  `Papers.arxiv_2508_04501.expected_variance_ratio_le_asymptotic`: Proposition 4.7
  (`\label{prop:r2}`) bounding `E[Var(A_I) / Var(W_I)] ≤ 4 (1 + O(n^{-1/2})) (σ_B / σ_W)^2`.
* `Papers.arxiv_2508_04501.expected_localGlobalCorr_ge`,
  `Papers.arxiv_2508_04501.expected_localGlobalCorr_ge_asymptotic`: Theorem 1
  (`\label{thm:rho}`) bounding `E[ρ] ≥ 1 - 8 (1 + O(n^{-1/2})) (σ_B / σ_W)^2`.
* `Papers.arxiv_2508_04501.expected_localGlobalCorr_remRateMatrix_ge`,
  `Papers.arxiv_2508_04501.expected_localGlobalCorr_remRateMatrix_ge_asymptotic`: Theorem 2
  (`\label{thm:rem}`) bounding `E[ρ(REM_G(λ, W))] ≥ 1 - 16 (1 + O(n^{-1/2})) (1 - λ)^2`.

## Source correspondence

`main.tex` (`arXiv:2508.04501v1`):
* Proposition 4.7 (`\label{prop:r2}`, Eq. (21)): `expected_variance_ratio_le`,
  `expected_variance_ratio_le_asymptotic`.
* Theorem 1 (`\label{thm:rho}`, Eq. (5)): `expected_localGlobalCorr_ge`,
  `expected_localGlobalCorr_ge_asymptotic`.
* Theorem 2 (`\label{thm:rem}`): `expected_localGlobalCorr_remRateMatrix_ge`,
  `expected_localGlobalCorr_remRateMatrix_ge_asymptotic`.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2508_04501

/-! ### 1. Explicit finite-size factor and `1 + O(n^{-1/2})` upper bound -/

/-- Explicit finite-size correction factor `n / (n - 3) + √430 * n / ((n - 3) * √(n - 5))`
(`= 1 + O(n^{-1/2})`) appearing in Proposition 4.7 (`\label{prop:r2}`), Theorem 1
(`\label{thm:rho}`), and Theorem 2 (`\label{thm:rem}`). -/
@[expose] noncomputable def finiteSizeFactor (n : ℝ) : ℝ :=
  n / (n - 3) + Real.sqrt 430 * n / ((n - 3) * Real.sqrt (n - 5))

lemma finiteSizeFactor_def (n : ℝ) :
    finiteSizeFactor n =
      n / (n - 3) + Real.sqrt 430 * n / ((n - 3) * Real.sqrt (n - 5)) := rfl

/-- Positivity of `finiteSizeFactor n` for `n ≥ 6`. -/
theorem finiteSizeFactor_pos {n : ℝ} (hn : 6 ≤ n) : 0 < finiteSizeFactor n := by
  rw [finiteSizeFactor_def]
  have hn_pos : 0 < n := by linarith
  have hsub3 : 0 < n - 3 := by linarith
  have hsub5 : 0 < Real.sqrt (n - 5) := Real.sqrt_pos.mpr (by linarith)
  positivity

/-- Uniform asymptotic bound `finiteSizeFactor n ≤ 1 + (√6 + 2 √2580) n^{-1/2}` for all `n ≥ 6`. -/
theorem finiteSizeFactor_le_one_add_rpow {n : ℝ} (hn : 6 ≤ n) :
    finiteSizeFactor n ≤ 1 + (Real.sqrt 6 + 2 * Real.sqrt 2580) * n ^ (-(1 / 2 : ℝ)) := by
  have hn_pos : 0 < n := by linarith
  have hsub3_pos : 0 < n - 3 := by linarith
  have hsub5_pos : 0 < n - 5 := by linarith
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_n_sq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
  have hrpow_eq : n ^ (-(1 / 2 : ℝ)) = (Real.sqrt n)⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
  have hsqrt6_le : Real.sqrt 6 ≤ Real.sqrt n := Real.sqrt_le_sqrt hn
  have hsqrt6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hterm1 : n / (n - 3) ≤ 1 + Real.sqrt 6 * n ^ (-(1 / 2 : ℝ)) := by
    have h1 : n / (n - 3) - 1 = 3 / (n - 3) := by
      field_simp [hsub3_pos.ne']
      ring
    have h2 : 3 / (n - 3) ≤ 6 / n := by
      rw [div_le_div_iff₀ hsub3_pos hn_pos]
      linarith
    have h3 : 6 / n ≤ Real.sqrt 6 * (Real.sqrt n)⁻¹ := by
      have h6_div : 6 / n =
          (Real.sqrt 6 * (Real.sqrt n)⁻¹) * (Real.sqrt 6 * (Real.sqrt n)⁻¹) := by
        calc 6 / n = (Real.sqrt 6 * Real.sqrt 6) / (Real.sqrt n * Real.sqrt n) := by
              rw [Real.mul_self_sqrt (by norm_num), hsqrt_n_sq]
          _ = (Real.sqrt 6 * (Real.sqrt n)⁻¹) * (Real.sqrt 6 * (Real.sqrt n)⁻¹) := by
              rw [div_eq_mul_inv, mul_inv]
              ring
      have hdiv : Real.sqrt 6 * (Real.sqrt n)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hsqrt_n_pos]
        exact hsqrt6_le
      have hnonneg : 0 ≤ Real.sqrt 6 * (Real.sqrt n)⁻¹ := by positivity
      rw [h6_div]
      nlinarith
    rw [hrpow_eq]
    linarith
  have hterm2 : Real.sqrt 430 * n / ((n - 3) * Real.sqrt (n - 5)) ≤
      2 * Real.sqrt 2580 * n ^ (-(1 / 2 : ℝ)) := by
    have hratio : n / (n - 3) ≤ 2 := by
      rw [div_le_iff₀ hsub3_pos]
      linarith
    have hsqrt_sub5_pos : 0 < Real.sqrt (n - 5) := Real.sqrt_pos.mpr hsub5_pos
    have hsqrt_comp : Real.sqrt n ≤ Real.sqrt 6 * Real.sqrt (n - 5) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hinv_sub5 : (Real.sqrt (n - 5))⁻¹ ≤ Real.sqrt 6 * (Real.sqrt n)⁻¹ := by
      rw [inv_le_comm₀ hsqrt_sub5_pos (mul_pos hsqrt6_pos (inv_pos.mpr hsqrt_n_pos)),
        mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hsqrt6_pos]
      linarith
    have hprod_sqrt : Real.sqrt 430 * Real.sqrt 6 = Real.sqrt 2580 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    have hrew : Real.sqrt 430 * n / ((n - 3) * Real.sqrt (n - 5)) =
        Real.sqrt 430 * (n / (n - 3)) * (Real.sqrt (n - 5))⁻¹ := by
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring
    rw [hrew, hrpow_eq]
    have h430 : 0 ≤ Real.sqrt 430 := Real.sqrt_nonneg _
    calc Real.sqrt 430 * (n / (n - 3)) * (Real.sqrt (n - 5))⁻¹
        ≤ Real.sqrt 430 * 2 * (Real.sqrt 6 * (Real.sqrt n)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hratio h430) hinv_sub5
            (inv_nonneg.mpr hsqrt_sub5_pos.le) (by positivity)
      _ = 2 * (Real.sqrt 430 * Real.sqrt 6) * (Real.sqrt n)⁻¹ := by ring
      _ = 2 * Real.sqrt 2580 * (Real.sqrt n)⁻¹ := by rw [hprod_sqrt]
  rw [finiteSizeFactor_def]
  linarith

/-! ### 2. Proposition 4.7 (`\label{prop:r2}`): bound on expected ratio of variances -/

section Proposition47

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [Nonempty V]

/-- Integrability of `Var(A_I) / Var(W_I)` on a separable disordered energy landscape over a
regular graph with `n ≥ 6` vertices. -/
theorem integrable_variance_ratio
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hcard : 6 ≤ Fintype.card V)
    {σW σB : ℝ} {W : Ω → V → ℝ} {B : Ω → V → V → ℝ}
    (hland : IsDisorderedEnergyLandscape G σW σB W B P)
    (hsep : IsSeparableDisorderedLandscape G W B P) :
    MeasureTheory.Integrable
      (fun ω ↦ ProbabilityTheory.sampleVariance (barrierLogSum G (B ω)) /
        ProbabilityTheory.sampleVariance (W ω)) P := by
  have hY := memLp_two_sampleVariance_barrierLogSum hreg hland hsep
  have hU := memLp_two_inv_sampleVariance hcard hland.sigmaW_pos hland.indep_W hland.law_W
  exact hY.integrable_mul hU

/-- Proposition 4.7 (`\label{prop:r2}`, exact finite-`n` form): for a regular graph `G` with
`n ≥ 6` vertices and a separable `(σ_W, σ_B)`-disordered energy landscape `(W, B)`,
`E[Var(A_I) / Var(W_I)] ≤ 4 * finiteSizeFactor n * (σ_B / σ_W)^2`. -/
theorem expected_variance_ratio_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hcard : 6 ≤ Fintype.card V)
    {σW σB : ℝ} {W : Ω → V → ℝ} {B : Ω → V → V → ℝ}
    (hland : IsDisorderedEnergyLandscape G σW σB W B P)
    (hsep : IsSeparableDisorderedLandscape G W B P) :
    ∫ ω, ProbabilityTheory.sampleVariance (barrierLogSum G (B ω)) /
        ProbabilityTheory.sampleVariance (W ω) ∂P ≤
      4 * finiteSizeFactor (Fintype.card V : ℝ) * (σB / σW) ^ 2 := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : (6 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hcard
  have hσW : 0 < σW := hland.sigmaW_pos
  have hσB : 0 < σB := hland.sigmaB_pos
  have hsub3 : 0 < n - 3 := by linarith
  have hsub5 : 0 < n - 5 := by linarith
  let Y : Ω → ℝ := fun ω ↦ ProbabilityTheory.sampleVariance (barrierLogSum G (B ω))
  let U : Ω → ℝ := fun ω ↦ (ProbabilityTheory.sampleVariance (W ω))⁻¹
  have hY_nonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω :=
    Filter.Eventually.of_forall fun ω ↦ ProbabilityTheory.sampleVariance_nonneg _
  have hY_lp2 : MeasureTheory.MemLp Y 2 P :=
    memLp_two_sampleVariance_barrierLogSum hreg hland hsep
  have hU_lp2 : MeasureTheory.MemLp U 2 P :=
    memLp_two_inv_sampleVariance hcard hσW hland.indep_W hland.law_W
  have hcs := integral_mul_le_integral_mul_add_sqrt_two_mul_variance hY_nonneg hY_lp2 hU_lp2
  have hEY_le : ∫ ω, Y ω ∂P ≤ 4 * σB ^ 2 :=
    expected_sampleVariance_barrierLogSum_le hreg hland hsep
  have hEY_nonneg : 0 ≤ ∫ ω, Y ω ∂P :=
    integral_nonneg fun ω ↦ ProbabilityTheory.sampleVariance_nonneg _
  have hEU_eq : ∫ ω, U ω ∂P = n / ((n - 3) * σW ^ 2) :=
    integral_inv_sampleVariance hcard hσW hland.indep_W hland.law_W
  have hEU_nonneg : 0 ≤ ∫ ω, U ω ∂P := by
    rw [hEU_eq]
    positivity
  have hEY2_le : ∫ ω, Y ω ^ 2 ∂P ≤ 1720 * σB ^ 4 :=
    expected_sampleVariance_barrierLogSum_sq_le hreg hland hsep
  have hEY2_nonneg : 0 ≤ ∫ ω, Y ω ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hVU_eq : ProbabilityTheory.variance U P =
      2 * n ^ 2 / ((n - 3) ^ 2 * (n - 5) * σW ^ 4) :=
    variance_inv_sampleVariance hcard hσW hland.indep_W hland.law_W
  have hVU_nonneg : 0 ≤ ProbabilityTheory.variance U P :=
    ProbabilityTheory.variance_nonneg U P
  have hprod1 : (∫ ω, Y ω ∂P) * (∫ ω, U ω ∂P) ≤
      4 * (n / (n - 3)) * (σB / σW) ^ 2 := by
    calc (∫ ω, Y ω ∂P) * (∫ ω, U ω ∂P)
        ≤ (4 * σB ^ 2) * (n / ((n - 3) * σW ^ 2)) := by
          rw [← hEU_eq]
          exact mul_le_mul_of_nonneg_right hEY_le hEU_nonneg
      _ = 4 * (n / (n - 3)) * (σB / σW) ^ 2 := by
          field_simp [hsub3.ne', hσW.ne']
  have hprod2 : Real.sqrt ((∫ ω, Y ω ^ 2 ∂P) * (2 * ProbabilityTheory.variance U P)) ≤
      4 * (Real.sqrt 430 * n / ((n - 3) * Real.sqrt (n - 5))) * (σB / σW) ^ 2 := by
    have hinside : (∫ ω, Y ω ^ 2 ∂P) * (2 * ProbabilityTheory.variance U P) ≤
        (4 * (Real.sqrt 430 * n / ((n - 3) * Real.sqrt (n - 5))) * (σB / σW) ^ 2) ^ 2 := by
      calc (∫ ω, Y ω ^ 2 ∂P) * (2 * ProbabilityTheory.variance U P)
          ≤ (1720 * σB ^ 4) * (2 * (2 * n ^ 2 / ((n - 3) ^ 2 * (n - 5) * σW ^ 4))) := by
            rw [← hVU_eq]
            exact mul_le_mul_of_nonneg_right hEY2_le (by linarith)
        _ = (4 * (Real.sqrt 430 * n / ((n - 3) * Real.sqrt (n - 5))) * (σB / σW) ^ 2) ^ 2 := by
            have h430 : Real.sqrt 430 ^ 2 = 430 := Real.sq_sqrt (by norm_num)
            have hsub5_sq : Real.sqrt (n - 5) ^ 2 = n - 5 := Real.sq_sqrt hsub5.le
            simp only [mul_pow, div_pow, h430, hsub5_sq]
            field_simp [hsub3.ne', hsub5.ne', hσW.ne']
            ring
    have hrhs_nonneg :
        0 ≤ 4 * (Real.sqrt 430 * n / ((n - 3) * Real.sqrt (n - 5))) * (σB / σW) ^ 2 := by
      have : 0 < Real.sqrt (n - 5) := Real.sqrt_pos.mpr hsub5
      positivity
    calc Real.sqrt ((∫ ω, Y ω ^ 2 ∂P) * (2 * ProbabilityTheory.variance U P))
        ≤ Real.sqrt ((4 * (Real.sqrt 430 * n / ((n - 3) * Real.sqrt (n - 5))) *
            (σB / σW) ^ 2) ^ 2) := Real.sqrt_le_sqrt hinside
      _ = 4 * (Real.sqrt 430 * n / ((n - 3) * Real.sqrt (n - 5))) * (σB / σW) ^ 2 :=
          Real.sqrt_sq hrhs_nonneg
  have hdiv_eq : (fun ω ↦ ProbabilityTheory.sampleVariance (barrierLogSum G (B ω)) /
      ProbabilityTheory.sampleVariance (W ω)) = fun ω ↦ Y ω * U ω := by
    ext ω
    exact div_eq_mul_inv _ _
  rw [hdiv_eq]
  have hsum : 4 * (n / (n - 3)) * (σB / σW) ^ 2 +
      4 * (Real.sqrt 430 * n / ((n - 3) * Real.sqrt (n - 5))) * (σB / σW) ^ 2 =
      4 * finiteSizeFactor n * (σB / σW) ^ 2 := by
    rw [finiteSizeFactor_def]
    ring
  linarith

/-- Proposition 4.7 (`\label{prop:r2}`, asymptotic `1 + O(n^{-1/2})` form): there exists a universal
constant `C > 0` such that for every regular graph `G` with `n ≥ 6` vertices and every separable
`(σ_W, σ_B)`-disordered energy landscape,
`E[Var(A_I) / Var(W_I)] ≤ 4 * (1 + C * n^{-1/2}) * (σ_B / σ_W)^2`. -/
theorem expected_variance_ratio_le_asymptotic :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [Nonempty V]
        {P : Measure Ω} [IsProbabilityMeasure P]
        {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ},
        G.IsRegularOfDegree d → 6 ≤ Fintype.card V →
        ∀ {σW σB : ℝ} {W : Ω → V → ℝ} {B : Ω → V → V → ℝ},
        IsDisorderedEnergyLandscape G σW σB W B P →
        IsSeparableDisorderedLandscape G W B P →
        ∫ ω, ProbabilityTheory.sampleVariance (barrierLogSum G (B ω)) /
            ProbabilityTheory.sampleVariance (W ω) ∂P ≤
          4 * (1 + C * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ))) * (σB / σW) ^ 2 := by
  refine ⟨Real.sqrt 6 + 2 * Real.sqrt 2580, by positivity, ?_⟩
  intro Ω V _ _ _ P _ G _ d hreg hcard σW σB W B hland hsep
  have hn : (6 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard
  have hfac := finiteSizeFactor_le_one_add_rpow hn
  have hbase := expected_variance_ratio_le hreg hcard hland hsep
  have hsq_nonneg : 0 ≤ 4 * (σB / σW) ^ 2 := by positivity
  calc ∫ ω, ProbabilityTheory.sampleVariance (barrierLogSum G (B ω)) /
          ProbabilityTheory.sampleVariance (W ω) ∂P
      ≤ 4 * finiteSizeFactor (Fintype.card V : ℝ) * (σB / σW) ^ 2 := hbase
    _ = (4 * (σB / σW) ^ 2) * finiteSizeFactor (Fintype.card V : ℝ) := by ring
    _ ≤ (4 * (σB / σW) ^ 2) *
          (1 + (Real.sqrt 6 + 2 * Real.sqrt 2580) * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hfac hsq_nonneg
    _ = 4 * (1 + (Real.sqrt 6 + 2 * Real.sqrt 2580) *
          (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ))) * (σB / σW) ^ 2 := by ring

end Proposition47

/-! ### 3. Theorem 1 (`\label{thm:rho}`): lower bound on expected correlation -/

section Theorem1

private lemma ae_sampleVariance_pos_of_gaussian {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    {P : Measure Ω} [IsProbabilityMeasure P] (hcard : 2 ≤ Fintype.card V)
    {σW : ℝ} (hσW : 0 < σW) {W : Ω → V → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ W ω i) P)
    (hlaw : ∀ i : V, ProbabilityTheory.HasLaw (fun ω ↦ W ω i)
      (ProbabilityTheory.gaussianReal 0 ⟨σW ^ 2, sq_nonneg σW⟩) P) :
    ∀ᵐ ω ∂P, 0 < ProbabilityTheory.sampleVariance (W ω) := by
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  let v : ℝ≥0 := ⟨σW ^ 2, sq_nonneg σW⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    have hval : σW ^ 2 = 0 := congr_arg Subtype.val h0
    exact pow_ne_zero 2 hσW.ne' hval
  have hind : ProbabilityTheory.IndepFun (fun ω ↦ W ω i₀) (fun ω ↦ W ω i₁) P :=
    hindep.indepFun hne
  have hprod : P.map (fun ω ↦ (W ω i₀, W ω i₁)) =
      (ProbabilityTheory.gaussianReal 0 v).prod (ProbabilityTheory.gaussianReal 0 v) := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (hlaw i₀).aemeasurable (hlaw i₁).aemeasurable).mp hind,
      (hlaw i₀).map_eq, (hlaw i₁).map_eq]
  let diag : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = p.2}
  have hdiag_meas : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
  have hpair_meas : AEMeasurable (fun ω ↦ (W ω i₀, W ω i₁)) P :=
    (hlaw i₀).aemeasurable.prodMk (hlaw i₁).aemeasurable
  have hzero : P {ω | W ω i₀ = W ω i₁} = 0 := by
    have hpre : {ω | W ω i₀ = W ω i₁} = (fun ω ↦ (W ω i₀, W ω i₁)) ⁻¹' diag := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hpair_meas hdiag_meas, hprod,
      Measure.prod_apply hdiag_meas]
    have hslice : ∀ x : ℝ, ProbabilityTheory.gaussianReal 0 v (Prod.mk x ⁻¹' diag) = 0 := by
      intro x
      have hset : Prod.mk x ⁻¹' diag = {x} := by
        ext y
        simp [diag, eq_comm]
      rw [hset]
      exact ProbabilityTheory.gaussianReal_absolutelyContinuous 0 hv_ne
        ((Set.countable_singleton x).measure_zero volume)
    simp only [hslice, lintegral_zero]
  have hae_ne : ∀ᵐ ω ∂P, W ω i₀ ≠ W ω i₁ := by
    rw [ae_iff]
    simpa [not_not] using hzero
  filter_upwards [hae_ne] with ω hω
  rw [ProbabilityTheory.sampleVariance_pos_iff]
  exact ⟨i₀, i₁, hω⟩

/-- Almost sure well-definedness of `localGlobalCorr (Arr_G(W, B))` for a separable disordered
energy landscape on a connected graph with `n ≥ 6` vertices and a.s. non-identical exit rates. -/
theorem ae_wellDefinedCorr_arrheniusRateMatrix
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 6 ≤ Fintype.card V)
    {σW σB : ℝ} {W : Ω → V → ℝ} {B : Ω → V → V → ℝ}
    (hland : IsDisorderedEnergyLandscape G σW σB W B P)
    (hexit : ∀ᵐ ω ∂P, ∃ i j : V,
      exitRate (arrheniusRateMatrix G (W ω) (B ω)) i ≠
        exitRate (arrheniusRateMatrix G (W ω) (B ω)) j) :
    ∀ᵐ ω ∂P, WellDefinedCorr (arrheniusRateMatrix G (W ω) (B ω)) := by
  have hae_W := ae_sampleVariance_pos_of_gaussian (by omega) hland.sigmaW_pos
    hland.indep_W hland.law_W
  filter_upwards [hae_W, hexit] with ω hW ⟨i, j, hij⟩
  rw [wellDefinedCorr_arrheniusRateMatrix_iff hconn (by omega) (W ω) (B ω) (hland.symm_B ω)]
  refine ⟨hW, ?_⟩
  rw [ProbabilityTheory.sampleVariance_pos_iff]
  refine ⟨i, j, fun heq ↦ hij ?_⟩
  obtain ⟨ni, hni⟩ := exists_adj_of_connected hconn (by omega) i
  obtain ⟨nj, hnj⟩ := exists_adj_of_connected hconn (by omega) j
  have hlog_i := log_exitRate_arrheniusRateMatrix G (W ω) (B ω) hni
  have hlog_j := log_exitRate_arrheniusRateMatrix G (W ω) (B ω) hnj
  have hpos_i := exitRate_arrheniusRateMatrix_pos G (W ω) (B ω) hni
  have hpos_j := exitRate_arrheniusRateMatrix_pos G (W ω) (B ω) hnj
  rw [← Real.exp_log hpos_i, ← Real.exp_log hpos_j, hlog_i, hlog_j, heq]

/-- Theorem 1 (`\label{thm:rho}`, exact finite-`n` form): if `G` is a connected, regular graph
with `n ≥ 6` vertices, `(W, B)` is a separable `(σ_W, σ_B)`-disordered energy landscape on `G`, and
`Arr_G(W, B)` has a.s. non-identical exit rates, then
`E[ρ(Arr_G(W, B))] ≥ 1 - 8 * finiteSizeFactor n * (σ_B / σ_W)^2`. -/
theorem expected_localGlobalCorr_ge
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d)
    (hcard : 6 ≤ Fintype.card V)
    {σW σB : ℝ} {W : Ω → V → ℝ} {B : Ω → V → V → ℝ}
    (hland : IsDisorderedEnergyLandscape G σW σB W B P)
    (hsep : IsSeparableDisorderedLandscape G W B P)
    (hexit : ∀ᵐ ω ∂P, ∃ i j : V,
      exitRate (arrheniusRateMatrix G (W ω) (B ω)) i ≠
        exitRate (arrheniusRateMatrix G (W ω) (B ω)) j) :
    1 - 8 * finiteSizeFactor (Fintype.card V : ℝ) * (σB / σW) ^ 2 ≤
      ∫ ω, localGlobalCorr (arrheniusRateMatrix G (W ω) (B ω)) ∂P := by
  have : Nonempty V := hconn.nonempty
  have hW_meas : ∀ i : V, AEMeasurable (fun ω ↦ W ω i) P :=
    fun i ↦ (hland.law_W i).aemeasurable
  have hB_meas : ∀ i j : V, G.Adj i j → AEMeasurable (fun ω ↦ B ω i j) P :=
    fun i j hadj ↦ (hland.law_B i j hadj).aemeasurable
  have hwell := ae_wellDefinedCorr_arrheniusRateMatrix hconn hcard hland hexit
  have hint := integrable_variance_ratio hreg hcard hland hsep
  have hprop1 := expected_localGlobalCorr_ge_one_sub_two_mul_expected_variance_ratio
    hconn (by omega) hland.symm_B hW_meas hB_meas hwell hint
  have hprop2 := expected_variance_ratio_le hreg hcard hland hsep
  linarith

/-- Theorem 1 (`\label{thm:rho}`, asymptotic `1 + O(n^{-1/2})` form): there exists a universal
constant `C > 0` such that for every connected regular graph `G` with `n ≥ 6` vertices and every
separable `(σ_W, σ_B)`-disordered energy landscape with a.s. non-identical exit rates,
`E[ρ(Arr_G(W, B))] ≥ 1 - 8 * (1 + C * n^{-1/2}) * (σ_B / σ_W)^2`. -/
theorem expected_localGlobalCorr_ge_asymptotic :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
        {P : Measure Ω} [IsProbabilityMeasure P]
        {G : SimpleGraph V} [DecidableRel G.Adj], G.Connected → ∀ {d : ℕ},
        G.IsRegularOfDegree d → 6 ≤ Fintype.card V →
        ∀ {σW σB : ℝ} {W : Ω → V → ℝ} {B : Ω → V → V → ℝ},
        IsDisorderedEnergyLandscape G σW σB W B P →
        IsSeparableDisorderedLandscape G W B P →
        (∀ᵐ ω ∂P, ∃ i j : V,
          exitRate (arrheniusRateMatrix G (W ω) (B ω)) i ≠
            exitRate (arrheniusRateMatrix G (W ω) (B ω)) j) →
        1 - 8 * (1 + C * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ))) * (σB / σW) ^ 2 ≤
          ∫ ω, localGlobalCorr (arrheniusRateMatrix G (W ω) (B ω)) ∂P := by
  refine ⟨Real.sqrt 6 + 2 * Real.sqrt 2580, by positivity, ?_⟩
  intro Ω V _ _ P _ G _ hconn d hreg hcard σW σB W B hland hsep hexit
  have hn : (6 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard
  have hfac := finiteSizeFactor_le_one_add_rpow hn
  have hbase := expected_localGlobalCorr_ge hconn hreg hcard hland hsep hexit
  have hsq_nonneg : 0 ≤ 8 * (σB / σW) ^ 2 := by positivity
  have hmul : 8 * finiteSizeFactor (Fintype.card V : ℝ) * (σB / σW) ^ 2 ≤
      8 * (1 + (Real.sqrt 6 + 2 * Real.sqrt 2580) *
        (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ))) * (σB / σW) ^ 2 := by
    calc 8 * finiteSizeFactor (Fintype.card V : ℝ) * (σB / σW) ^ 2
        = (8 * (σB / σW) ^ 2) * finiteSizeFactor (Fintype.card V : ℝ) := by ring
      _ ≤ (8 * (σB / σW) ^ 2) *
            (1 + (Real.sqrt 6 + 2 * Real.sqrt 2580) * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hfac hsq_nonneg
      _ = 8 * (1 + (Real.sqrt 6 + 2 * Real.sqrt 2580) *
            (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ))) * (σB / σW) ^ 2 := by ring
  linarith

end Theorem1

/-! ### 4. Theorem 2 (`\label{thm:rem}`): application to spin-glass (REM) dynamics -/

section Theorem2

private lemma continuous_finset_sum_aux {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun a ↦ ∑ i ∈ insert x s, f i a) = fun a ↦ f x a + ∑ i ∈ s, f i a := by
      ext a
      exact Finset.sum_insert hx
    rw [heq]
    exact h1.add h2

private lemma isDisorderedEnergyLandscape_rem
    {Ω V : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    (G : SimpleGraph V) {σW : ℝ} (hσW : 0 < σW) {lam : ℝ} (hlam : lam < 1)
    {W : Ω → V → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ W ω i) P)
    (hlaw : ∀ i : V, ProbabilityTheory.HasLaw (fun ω ↦ W ω i)
      (ProbabilityTheory.gaussianReal 0 ⟨σW ^ 2, sq_nonneg σW⟩) P) :
    IsDisorderedEnergyLandscape G σW (Real.sqrt 2 * (1 - lam) * σW)
      W (fun ω i j ↦ (1 - lam) * (W ω i + W ω j)) P where
  sigmaW_pos := hσW
  sigmaB_pos := by
    have : 0 < 1 - lam := sub_pos.mpr hlam
    positivity
  indep_W := hindep
  law_W := hlaw
  symm_B := fun ω i j _ ↦ by ring
  law_B := by
    intro i j hadj
    have hind_ij : ProbabilityTheory.IndepFun (fun ω ↦ W ω i) (fun ω ↦ W ω j) P :=
      hindep.indepFun hadj.ne
    let vW : ℝ≥0 := NNReal.mk (σW ^ 2) (sq_nonneg σW)
    have hsum : ProbabilityTheory.HasLaw ((fun ω ↦ W ω i) + fun ω ↦ W ω j)
        (ProbabilityTheory.gaussianReal (0 + 0) (vW + vW)) P :=
      ⟨(hlaw i).aemeasurable.add (hlaw j).aemeasurable,
        ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hind_ij (hlaw i) (hlaw j)⟩
    have hmul := (ProbabilityTheory.hasLaw_map
      (measurable_const_mul (1 - lam)).aemeasurable).fun_comp hsum
    rw [ProbabilityTheory.gaussianReal_map_const_mul (1 - lam), add_zero, mul_zero] at hmul
    have hv_eq : NNReal.mk ((1 - lam) ^ 2) (sq_nonneg _) * (vW + vW) =
        NNReal.mk ((Real.sqrt 2 * (1 - lam) * σW) ^ 2) (sq_nonneg _) := by
      ext
      simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_mk, vW]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rwa [hv_eq] at hmul

private lemma isSeparableDisorderedLandscape_rem
    {Ω V : Type*} [MeasurableSpace Ω] [Finite V]
    {P : Measure Ω}
    (G : SimpleGraph V) {σW : ℝ} (hσW : 0 < σW) {lam : ℝ} (hlam : lam < 1)
    {W : Ω → V → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ W ω i) P)
    (hlaw : ∀ i : V, ProbabilityTheory.HasLaw (fun ω ↦ W ω i)
      (ProbabilityTheory.gaussianReal 0 ⟨σW ^ 2, sq_nonneg σW⟩) P) :
    IsSeparableDisorderedLandscape G W (fun ω i j ↦ (1 - lam) * (W ω i + W ω j)) P := by
  have := Fintype.ofFinite V
  classical
  refine ⟨fun x : ℝ ↦ (1 - lam) * x, (1 - lam) * σW, measurable_const_mul (1 - lam),
    mul_pos (sub_pos.mpr hlam) hσW, fun i ↦ ?_⟩
  have hdiff : ∀ (j : G.neighborSet i) (ω : Ω),
      (1 - lam) * (W ω i + W ω j.1) - (1 - lam) * W ω i = (1 - lam) * W ω j.1 := by
    intro j ω
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (hindep.precomp Subtype.val_injective).comp
      (fun (_ : G.neighborSet i) (x : ℝ) ↦ (1 - lam) * x)
      (fun _ ↦ measurable_const_mul (1 - lam))
    refine h1.congr fun j ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    exact (hdiff j ω).symm
  · intro j
    have hmul := (ProbabilityTheory.hasLaw_map
      (measurable_const_mul (1 - lam)).aemeasurable).fun_comp (hlaw j.1)
    have hv_eq : NNReal.mk ((1 - lam) ^ 2) (sq_nonneg _) *
        NNReal.mk (σW ^ 2) (sq_nonneg σW) =
        NNReal.mk (((1 - lam) * σW) ^ 2) (sq_nonneg _) := by
      ext
      simp only [NNReal.coe_mul, NNReal.coe_mk]
      ring
    have hmap_eq : (ProbabilityTheory.gaussianReal 0
        (NNReal.mk (σW ^ 2) (sq_nonneg σW))).map (fun x : ℝ ↦ (1 - lam) * x) =
        ProbabilityTheory.gaussianReal 0 (NNReal.mk (((1 - lam) * σW) ^ 2) (sq_nonneg _)) := by
      rw [ProbabilityTheory.gaussianReal_map_const_mul (1 - lam), mul_zero]
      exact congr_arg (ProbabilityTheory.gaussianReal 0) hv_eq
    have hmul' : ProbabilityTheory.HasLaw (fun ω ↦ (1 - lam) * W ω j.1)
        (ProbabilityTheory.gaussianReal 0 ⟨((1 - lam) * σW) ^ 2, sq_nonneg _⟩) P :=
      ⟨hmul.aemeasurable, hmul.map_eq.trans hmap_eq⟩
    refine ⟨hmul'.aemeasurable.congr (Filter.Eventually.of_forall fun ω ↦ (hdiff j ω).symm), ?_⟩
    have heq : (fun ω ↦ (1 - lam) * (W ω i + W ω j.1) - (1 - lam) * W ω i) =
        fun ω ↦ (1 - lam) * W ω j.1 := by
      ext ω
      exact hdiff j ω
    rw [heq]
    exact hmul'.map_eq
  · have hdisj : Disjoint ({i} : Finset V) (G.neighborFinset i) := by
      rw [Finset.disjoint_singleton_left, mem_neighborFinset]
      exact G.irrefl
    have hind_set := hindep.indepFun_finset₀ ({i} : Finset V) (G.neighborFinset i) hdisj
      (fun k ↦ (hlaw k).aemeasurable)
    let φ₁ : (({i} : Finset V) → ℝ) → ℝ := fun u ↦ u ⟨i, Finset.mem_singleton_self i⟩
    let φ₂ : ((G.neighborFinset i) → ℝ) → (G.neighborSet i) → ℝ :=
      fun v j ↦ (1 - lam) * v ⟨j.1, (mem_neighborFinset G i j.1).mpr j.2⟩
    have hφ₁ : Measurable φ₁ := measurable_pi_apply _
    have hφ₂ : Measurable φ₂ :=
      Measurable.of_eval fun j ↦ (measurable_const_mul (1 - lam)).comp (measurable_pi_apply _)
    have hcomp := hind_set.comp hφ₁ hφ₂
    have heqR : (φ₂ ∘ fun ω (k : G.neighborFinset i) ↦ W ω k.1) =
        fun ω (j : G.neighborSet i) ↦ (1 - lam) * (W ω i + W ω j.1) - (1 - lam) * W ω i := by
      ext ω j
      dsimp [φ₂]
      ring
    rw [heqR] at hcomp
    exact hcomp

private lemma strictAnti_exitRate_remRateMatrix_diff
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (w : V → ℝ) :
    StrictAnti fun x : ℝ ↦
      exitRate (remRateMatrix G lam (Function.update w u x)) v -
        exitRate (remRateMatrix G lam (Function.update w u x)) u := by
  classical
  have heq_u : ∀ x : ℝ,
      exitRate (remRateMatrix G lam (Function.update w u x)) u =
        Real.exp (lam * x) * ∑ j ∈ G.neighborFinset u, Real.exp (-(1 - lam) * w j) := by
    intro x
    rw [remRateMatrix_def, exitRate_arrheniusRateMatrix, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ne : j ≠ u := ((mem_neighborFinset G u j).mp hj).ne'
    simp only [Function.update_self, Function.update_of_ne hj_ne, ← Real.exp_add]
    congr 1
    ring
  have hu_mem : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hadj.symm
  have heq_v : ∀ x : ℝ,
      exitRate (remRateMatrix G lam (Function.update w u x)) v =
        Real.exp (lam * w v - (1 - lam) * x) +
          ∑ k ∈ (G.neighborFinset v).erase u, Real.exp (lam * w v - (1 - lam) * w k) := by
    intro x
    rw [remRateMatrix_def, exitRate_arrheniusRateMatrix, ← Finset.add_sum_erase _ _ hu_mem]
    congr 1
    · simp only [Function.update_self, Function.update_of_ne hadj.ne']
      congr 1
      ring
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ne : k ≠ u := Finset.ne_of_mem_erase hk
      simp only [Function.update_of_ne hadj.ne', Function.update_of_ne hk_ne]
      congr 1
      ring
  have hA_pos : 0 < ∑ j ∈ G.neighborFinset u, Real.exp (-(1 - lam) * w j) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨v, (mem_neighborFinset G u v).mpr hadj⟩
  intro x₁ x₂ hx
  dsimp only
  rw [heq_v x₂, heq_u x₂, heq_v x₁, heq_u x₁]
  have h1 : lam * x₁ ≤ lam * x₂ := mul_le_mul_of_nonneg_left hx.le hlam0
  have hexp1 : Real.exp (lam * x₁) ≤ Real.exp (lam * x₂) := Real.exp_le_exp.mpr h1
  have hmul1 : Real.exp (lam * x₁) * ∑ j ∈ G.neighborFinset u, Real.exp (-(1 - lam) * w j) ≤
      Real.exp (lam * x₂) * ∑ j ∈ G.neighborFinset u, Real.exp (-(1 - lam) * w j) :=
    mul_le_mul_of_nonneg_right hexp1 hA_pos.le
  have h2 : lam * w v - (1 - lam) * x₂ < lam * w v - (1 - lam) * x₁ := by
    have : (1 - lam) * x₁ < (1 - lam) * x₂ := mul_lt_mul_of_pos_left hx (sub_pos.mpr hlam1)
    linarith
  have hexp2 : Real.exp (lam * w v - (1 - lam) * x₂) <
      Real.exp (lam * w v - (1 - lam) * x₁) := Real.exp_lt_exp.mpr h2
  linarith

private lemma ae_nonidentical_exitRate_remRateMatrix
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    {P : Measure Ω}
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 6 ≤ Fintype.card V)
    {σW : ℝ} (hσW : 0 < σW) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {W : Ω → V → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ W ω i) P)
    (hlaw : ∀ i : V, ProbabilityTheory.HasLaw (fun ω ↦ W ω i)
      (ProbabilityTheory.gaussianReal 0 ⟨σW ^ 2, sq_nonneg σW⟩) P) :
    ∀ᵐ ω ∂P, ∃ i j : V,
      exitRate (remRateMatrix G lam (W ω)) i ≠ exitRate (remRateMatrix G lam (W ω)) j := by
  classical
  have : Nonempty V := hconn.nonempty
  let u : V := Classical.arbitrary V
  obtain ⟨v, hadj⟩ := exists_adj_of_connected hconn (by omega) u
  let bad : Set (V → ℝ) :=
    {w : V → ℝ | exitRate (remRateMatrix G lam w) u = exitRate (remRateMatrix G lam w) v}
  have hexit_cont : ∀ z : V, Continuous (fun w : V → ℝ ↦ exitRate (remRateMatrix G lam w) z) := by
    intro z
    have hfun : (fun w : V → ℝ ↦ exitRate (remRateMatrix G lam w) z) =
        fun w ↦ ∑ j ∈ G.neighborFinset z, Real.exp (lam * w z - (1 - lam) * w j) := by
      ext w
      rw [remRateMatrix_def, exitRate_arrheniusRateMatrix]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      ring
    rw [hfun]
    exact continuous_finset_sum_aux _ fun j _ ↦
      Real.continuous_exp.comp
        ((continuous_const.mul (continuous_apply z)).sub
          (continuous_const.mul (continuous_apply j)))
  have hbad_meas : MeasurableSet bad :=
    measurableSet_eq_fun (hexit_cont u).measurable (hexit_cont v).measurable
  let vW : ℝ≥0 := NNReal.mk (σW ^ 2) (sq_nonneg σW)
  let μ₀ : Measure ℝ := ProbabilityTheory.gaussianReal 0 vW
  have : IsProbabilityMeasure μ₀ := by
    unfold μ₀
    infer_instance
  let μPi : Measure (V → ℝ) := Measure.pi fun _ : V ↦ μ₀
  let e : (V → ℝ) ≃ ℝ × ({j : V // j ≠ u} → ℝ) := Equiv.piSplitAt u (fun _ : V ↦ ℝ)
  have he_meas : Measurable e := by
    refine Measurable.prodMk (measurable_pi_apply u) ?_
    exact Measurable.of_eval fun j : {j : V // j ≠ u} ↦ measurable_pi_apply j.1
  have he_symm_meas : Measurable e.symm := by
    refine Measurable.of_eval fun k ↦ ?_
    by_cases hku : k = u
    · subst hku
      have hfst : Measurable fun c : ℝ × ({j : V // j ≠ u} → ℝ) ↦ c.1 := measurable_fst
      simpa [e, Equiv.piSplitAt_symm_apply] using hfst
    · have hsnd : Measurable fun c : ℝ × ({j : V // j ≠ u} → ℝ) ↦ c.2 ⟨k, hku⟩ :=
        (measurable_pi_apply (⟨k, hku⟩ : {j : V // j ≠ u})).comp measurable_snd
      simpa [e, Equiv.piSplitAt_symm_apply, hku] using hsnd
  have hmp : MeasurePreserving e μPi
      (μ₀.prod (Measure.pi fun _ : {j : V // j ≠ u} ↦ μ₀)) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : V ↦ μ₀) u
  have hv_ne : vW ≠ 0 := by
    intro h0
    exact pow_ne_zero 2 hσW.ne' (congr_arg NNReal.toReal h0)
  have hpi_zero : μPi bad = 0 := by
    have hpre_eq : e ⁻¹' (e.symm ⁻¹' bad) = bad := by
      ext w
      simp
    rw [← hpre_eq, hmp.measure_preimage (hbad_meas.preimage he_symm_meas).nullMeasurableSet,
      Measure.prod_apply_symm (hbad_meas.preimage he_symm_meas)]
    have hfiber : ∀ y : {j : V // j ≠ u} → ℝ,
        μ₀ ((fun x : ℝ ↦ (x, y)) ⁻¹' (e.symm ⁻¹' bad)) = 0 := by
      intro y
      let w₀ : V → ℝ := e.symm (0, y)
      have hupd : ∀ x : ℝ, e.symm (x, y) = Function.update w₀ u x := by
        intro x
        ext k
        by_cases hku : k = u
        · subst hku
          simp [e, w₀, Equiv.piSplitAt_symm_apply]
        · simp [e, w₀, Equiv.piSplitAt_symm_apply, hku]
      have hsub : Set.Subsingleton ((fun x : ℝ ↦ (x, y)) ⁻¹' (e.symm ⁻¹' bad)) := by
        intro x₁ hx₁ x₂ hx₂
        have h1 : exitRate (remRateMatrix G lam (Function.update w₀ u x₁)) v -
            exitRate (remRateMatrix G lam (Function.update w₀ u x₁)) u = 0 := by
          have hm : Function.update w₀ u x₁ ∈ bad := by
            rw [← hupd x₁]
            exact hx₁
          exact sub_eq_zero.mpr hm.symm
        have h2 : exitRate (remRateMatrix G lam (Function.update w₀ u x₂)) v -
            exitRate (remRateMatrix G lam (Function.update w₀ u x₂)) u = 0 := by
          have hm : Function.update w₀ u x₂ ∈ bad := by
            rw [← hupd x₂]
            exact hx₂
          exact sub_eq_zero.mpr hm.symm
        exact (strictAnti_exitRate_remRateMatrix_diff hadj hlam0 hlam1 w₀).injective
          (h1.trans h2.symm)
      exact ProbabilityTheory.gaussianReal_absolutelyContinuous 0 hv_ne
        (hsub.countable.measure_zero volume)
    simp only [hfiber, lintegral_zero]
  have hW_law : ProbabilityTheory.HasLaw W μPi P := hindep.hasLaw_pi hlaw
  have hzero : P {ω | exitRate (remRateMatrix G lam (W ω)) u =
      exitRate (remRateMatrix G lam (W ω)) v} = 0 := by
    have hpre : {ω | exitRate (remRateMatrix G lam (W ω)) u =
        exitRate (remRateMatrix G lam (W ω)) v} = W ⁻¹' bad := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hW_law.aemeasurable hbad_meas, hW_law.map_eq,
      hpi_zero]
  have hae_ne : ∀ᵐ ω ∂P,
      exitRate (remRateMatrix G lam (W ω)) u ≠ exitRate (remRateMatrix G lam (W ω)) v := by
    rw [ae_iff]
    simpa [not_not] using hzero
  filter_upwards [hae_ne] with ω hω
  exact ⟨u, v, hω⟩

/-- Theorem 2 (`\label{thm:rem}`, exact finite-`n` form): for a connected regular graph `G` with
`n ≥ 6` vertices, `σ_W > 0`, `λ ∈ [0, 1]`, and `W ~ N(0, σ_W^2 I_n)`, the REM / Bouchaud trap
dynamics `R = REM_G(λ, W)` satisfies
`E[ρ(R)] ≥ 1 - 16 * finiteSizeFactor n * (1 - λ)^2`. -/
theorem expected_localGlobalCorr_remRateMatrix_ge
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d)
    (hcard : 6 ≤ Fintype.card V)
    {σW : ℝ} (hσW : 0 < σW) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {W : Ω → V → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ W ω i) P)
    (hlaw : ∀ i : V, ProbabilityTheory.HasLaw (fun ω ↦ W ω i)
      (ProbabilityTheory.gaussianReal 0 ⟨σW ^ 2, sq_nonneg σW⟩) P) :
    1 - 16 * finiteSizeFactor (Fintype.card V : ℝ) * (1 - lam) ^ 2 ≤
      ∫ ω, localGlobalCorr (remRateMatrix G lam (W ω)) ∂P := by
  classical
  have : Nonempty V := hconn.nonempty
  rcases eq_or_lt_of_le hlam1 with rfl | hlam_lt
  · have hd_pos : 0 < d := by
      obtain ⟨j, hadj⟩ := exists_adj_of_connected hconn (by omega) (Classical.arbitrary V)
      rw [← hreg (Classical.arbitrary V), ← SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_pos]
      exact ⟨j, (mem_neighborFinset G _ j).mpr hadj⟩
    have hrem1 : ∀ w : V → ℝ, remRateMatrix G 1 w = arrheniusRateMatrix G w 0 := by
      intro w
      rw [remRateMatrix_def]
      congr 1
      ext i j
      simp
    have hA0 : ∀ i : V, barrierLogSum G 0 i = Real.log (d : ℝ) := by
      intro i
      have hdec : (let _ := Classical.decRel G.Adj; G.neighborFinset i) = G.neighborFinset i := by
        ext j
        simp
      rw [barrierLogSum_def, Finset.logSumExp_def, hdec]
      congr 1
      have hcard_nb : (G.neighborFinset i).card = d := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg i]
      simp only [Pi.zero_apply, neg_zero, Real.exp_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      exact_mod_cast hcard_nb
    have hae_W := ae_sampleVariance_pos_of_gaussian (by omega) hσW hindep hlaw
    have hae_one : ∀ᵐ ω ∂P, localGlobalCorr (remRateMatrix G 1 (W ω)) = 1 := by
      filter_upwards [hae_W] with ω hW
      rw [hrem1, localGlobalCorr_arrheniusRateMatrix_eq hconn (by omega) (W ω) 0 (fun _ _ _ ↦ rfl)]
      have hWA : (fun i ↦ W ω i + barrierLogSum G 0 i) = fun i ↦ W ω i + Real.log (d : ℝ) := by
        ext i
        rw [hA0]
      rw [hWA, ProbabilityTheory.empiricalCorrelation_add_const_right,
        ProbabilityTheory.empiricalCorrelation_self hW]
    rw [integral_congr_ae hae_one, integral_const, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_smul]
    norm_num
  · let σB : ℝ := Real.sqrt 2 * (1 - lam) * σW
    let B : Ω → V → V → ℝ := fun ω i j ↦ (1 - lam) * (W ω i + W ω j)
    have hland := isDisorderedEnergyLandscape_rem G hσW hlam_lt hindep hlaw
    have hsep := isSeparableDisorderedLandscape_rem G hσW hlam_lt hindep hlaw
    have hexit := ae_nonidentical_exitRate_remRateMatrix hconn hcard hσW hlam0 hlam_lt hindep hlaw
    have hrem_eq : ∀ ω, remRateMatrix G lam (W ω) = arrheniusRateMatrix G (W ω) (B ω) :=
      fun ω ↦ remRateMatrix_def G lam (W ω)
    simp_rw [hrem_eq]
    have hrho := expected_localGlobalCorr_ge hconn hreg hcard hland hsep hexit
    have hratio_sq : (σB / σW) ^ 2 = 2 * (1 - lam) ^ 2 := by
      dsimp [σB]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hσW.ne']
      nlinarith
    rw [hratio_sq] at hrho
    linarith

/-- Theorem 2 (`\label{thm:rem}`, asymptotic `1 + O(n^{-1/2})` form): there exists a universal
constant `C > 0` such that for every connected regular graph `G` with `n ≥ 6` vertices, `σ_W > 0`,
`λ ∈ [0, 1]`, and `W ~ N(0, σ_W^2 I_n)`,
`E[ρ(REM_G(λ, W))] ≥ 1 - 16 * (1 + C * n^{-1/2}) * (1 - λ)^2`. -/
theorem expected_localGlobalCorr_remRateMatrix_ge_asymptotic :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
        {P : Measure Ω} [IsProbabilityMeasure P]
        {G : SimpleGraph V} [DecidableRel G.Adj], G.Connected → ∀ {d : ℕ},
        G.IsRegularOfDegree d → 6 ≤ Fintype.card V →
        ∀ {σW : ℝ}, 0 < σW → ∀ {lam : ℝ}, 0 ≤ lam → lam ≤ 1 →
        ∀ {W : Ω → V → ℝ},
        ProbabilityTheory.iIndepFun (fun i ω ↦ W ω i) P →
        (∀ i : V, ProbabilityTheory.HasLaw (fun ω ↦ W ω i)
          (ProbabilityTheory.gaussianReal 0 ⟨σW ^ 2, sq_nonneg σW⟩) P) →
        1 - 16 * (1 + C * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ))) * (1 - lam) ^ 2 ≤
          ∫ ω, localGlobalCorr (remRateMatrix G lam (W ω)) ∂P := by
  refine ⟨Real.sqrt 6 + 2 * Real.sqrt 2580, by positivity, ?_⟩
  intro Ω V _ _ P _ G _ hconn d hreg hcard σW hσW lam hlam0 hlam1 W hindep hlaw
  have hn : (6 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard
  have hfac := finiteSizeFactor_le_one_add_rpow hn
  have hbase := expected_localGlobalCorr_remRateMatrix_ge
    hconn hreg hcard hσW hlam0 hlam1 hindep hlaw
  have hsq_nonneg : 0 ≤ 16 * (1 - lam) ^ 2 := by positivity
  have hmul : 16 * finiteSizeFactor (Fintype.card V : ℝ) * (1 - lam) ^ 2 ≤
      16 * (1 + (Real.sqrt 6 + 2 * Real.sqrt 2580) *
        (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ))) * (1 - lam) ^ 2 := by
    calc 16 * finiteSizeFactor (Fintype.card V : ℝ) * (1 - lam) ^ 2
        = (16 * (1 - lam) ^ 2) * finiteSizeFactor (Fintype.card V : ℝ) := by ring
      _ ≤ (16 * (1 - lam) ^ 2) *
            (1 + (Real.sqrt 6 + 2 * Real.sqrt 2580) * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hfac hsq_nonneg
      _ = 16 * (1 + (Real.sqrt 6 + 2 * Real.sqrt 2580) *
            (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ))) * (1 - lam) ^ 2 := by ring
  linarith

end Theorem2

end Papers.arxiv_2508_04501
