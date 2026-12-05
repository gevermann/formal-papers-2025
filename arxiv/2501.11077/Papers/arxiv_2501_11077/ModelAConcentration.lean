module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua
   Zhang, "Isolated vertices in two duplication-divergence models with edge deletion",
   arXiv:2501.11077 (v1), https://arxiv.org/abs/2501.11077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11077.ModelATrajectory
public import Papers.arxiv_2501_11077.Parameters

import Papers.arxiv_2501_11077.GammaAsymptotics
import Papers.arxiv_2501_11077.MartingaleTool
import Papers.arxiv_2501_11077.Moments

/-!
# Asymptotic Mean Bounds and Concentration of Isolated Vertices in Model A

This module establishes the asymptotic expectation bounds and quantitative finite-time martingale
concentration inequalities for the isolated-vertex proportion `N_{m, 0} / m` in Model A of
duplication-divergence random graphs with edge deletion (`arXiv:2501.11077v1`, under standard Lean
axioms), together with parameter-regime corollaries, interior non-vacuity witnesses, and exact
repairs and counterexamples for the mean-bound denominator and the post-corollary example range.

## Main declarations

* Expected isolated-vertex proportion bounds and unedited-denominator disproof:
  `Papers.«arxiv-2501.11077».exists_integral_modelADegreeCount_zero_div_bounds_sharp`,
  `Papers.«arxiv-2501.11077».exists_integral_modelADegreeCount_zero_div_bounds`,
  `Papers.«arxiv-2501.11077».exists_integral_modelADegreeCount_zero_div_ddRho_bounds`,
  `Papers.«arxiv-2501.11077».not_exists_unedited_mean_lower_bound`.
* Two-sided martingale concentration for general `p ∈ [0, 1]` and parameter-region observations:
  `Papers.«arxiv-2501.11077».exists_measureReal_modelADegreeCount_zero_div_in_ddRho_of_delta`,
  `Papers.«arxiv-2501.11077».exists_measureReal_modelADegreeCount_zero_div_in_ddRho_of_or`,
  `Papers.«arxiv-2501.11077».exists_measureReal_modelADegreeCount_zero_div_in_ddRho`,
  `Papers.«arxiv-2501.11077».ddRho0_one_left`,
  `Papers.«arxiv-2501.11077».one_le_ddRho1_one_right`,
  `Papers.«arxiv-2501.11077».ddRho1_sub_ddRho0_one_right`,
  `Papers.«arxiv-2501.11077».two_mul_mul_one_sub_zero_right_iff`,
  `Papers.«arxiv-2501.11077».exists_interior_concentration_regime`.
* Almost-all-isolated and positive-non-isolated corollaries and post-corollary analysis:
  `Papers.«arxiv-2501.11077».ddTau_le_zero_of_le_half`,
  `Papers.«arxiv-2501.11077».exists_measureReal_one_sub_le_modelADegreeCount_zero_div`,
  `Papers.«arxiv-2501.11077».exists_measureReal_modelADegreeCount_zero_div_lt_ddRho1`,
  `Papers.«arxiv-2501.11077».ddRho1_lt_one_and_ddTau_lt_one_of_one_third_lt_lt_two_thirds`,
  `Papers.«arxiv-2501.11077».ddRho1_one_third_one_eq_one`,
  `Papers.«arxiv-2501.11077».not_ddRho1_lt_one_at_one_third`,
  `Papers.«arxiv-2501.11077».not_ddTau_zero_lt_one_of_two_thirds_le`.
* Sharpened concentration at `p = 1`:
  `Papers.«arxiv-2501.11077».ddTheta0_eq_one_of_eq_zero`,
  `Papers.«arxiv-2501.11077».exists_measureReal_modelADegreeCount_zero_div_in_ddTheta_of_p_eq_one`.

## Source correspondence

`arXiv:2501.11077v1` (`arxiv_main.tex`):
* Theorem 3.1 (`\label{lem:meanbounds}`, lines 261–268; proof lines 734–759):
  `exists_integral_modelADegreeCount_zero_div_bounds_sharp`,
  `exists_integral_modelADegreeCount_zero_div_bounds`,
  `exists_integral_modelADegreeCount_zero_div_ddRho_bounds`, and
  `not_exists_unedited_mean_lower_bound`.
* Theorem 3.2 (`\label{th:LBk}`, `\eqref{eq:propLB}`, lines 283–293; Remark 3.3(2), line 308;
  proof lines 764–787): `exists_measureReal_modelADegreeCount_zero_div_in_ddRho_of_delta`,
  `exists_measureReal_modelADegreeCount_zero_div_in_ddRho_of_or`,
  `exists_measureReal_modelADegreeCount_zero_div_in_ddRho`, `ddRho0_one_left`,
  `one_le_ddRho1_one_right`, `ddRho1_sub_ddRho0_one_right`, `two_mul_mul_one_sub_zero_right_iff`,
  and `exists_interior_concentration_regime`.
* Corollary 3.1 (`\label{cor}`, Item 1 and Item 2 `\label{CU}`, lines 324–340):
  `ddTau_le_zero_of_le_half`, `exists_measureReal_one_sub_le_modelADegreeCount_zero_div`,
  `exists_measureReal_modelADegreeCount_zero_div_lt_ddRho1`,
  `ddRho1_lt_one_and_ddTau_lt_one_of_one_third_lt_lt_two_thirds`,
  `ddRho1_one_third_one_eq_one`, `not_ddRho1_lt_one_at_one_third`, and
  `not_ddTau_zero_lt_one_of_two_thirds_le`.
* Theorem 3.4 (`\label{th:LBK1}`, `\eqref{eq:propLB1}`, lines 344–353; proof lines 790–811):
  `ddTheta0_eq_one_of_eq_zero` and
  `exists_measureReal_modelADegreeCount_zero_div_in_ddTheta_of_p_eq_one`.

-/

public section
noncomputable section

namespace Papers.arxiv_2501_11077

open Finset Filter MeasureTheory Preorder ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology

/-! ### 1. Expected isolated-vertex proportion bounds and unedited-denominator disproof -/

private lemma integral_modelADegreeCount_zero_step_bounds {m₀ m : ℕ} (hm₀ : 1 ≤ m₀)
    (hm : m₀ + 1 ≤ m) {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    (1 - ddParamU q r / ((m : ℝ) - 1)) *
        (∫ ω, (modelADegreeCount G₀ (m - 1) 0 ω : ℝ) ∂modelAMeasure m₀ p q r) + 2 * (1 - q) ≤
      ∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) ∂modelAMeasure m₀ p q r ∧
    ∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) ∂modelAMeasure m₀ p q r ≤
      (1 - ddParamU q r / ((m : ℝ) - 1)) *
        (∫ ω, (modelADegreeCount G₀ (m - 1) 0 ω : ℝ) ∂modelAMeasure m₀ p q r) +
        (3 * (1 - q) + p * q * (1 - r)) := by
  let μ := modelAMeasure m₀ p q r
  have hce := condExp_modelADegreeCount_zero_eq hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀
  have hint_prev := integrable_modelADegreeCount G₀ (m - 1) 0 μ
  have hint_drift : Integrable (fun ω ↦ ddDriftV p q r (modelAGraph G₀ (m - 1) (by omega) ω)) μ :=
    integrable_of_congr
      (fun _ _ h ↦ congrArg (ddDriftV p q r) (modelAGraph_congr G₀ (m - 1) (by omega) h)) μ
  have heq : ∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) ∂μ =
      (1 - ddParamU q r / ((m : ℝ) - 1)) *
        (∫ ω, (modelADegreeCount G₀ (m - 1) 0 ω : ℝ) ∂μ) +
      ∫ ω, ddDriftV p q r (modelAGraph G₀ (m - 1) (by omega) ω) ∂μ := by
    rw [← integral_condExp ((ddFiltration m₀).le (m - 1)), integral_congr_ae hce,
      integral_add (hint_prev.const_mul _) hint_drift, integral_const_mul,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hlo : 2 * (1 - q) ≤ ∫ ω, ddDriftV p q r (modelAGraph G₀ (m - 1) (by omega) ω) ∂μ := by
    have h := integral_mono (integrable_const (2 * (1 - q))) hint_drift fun ω ↦
      two_mul_one_sub_le_ddDriftV hp₀ hq₀ hq₁ hr₁ (modelAGraph G₀ (m - 1) (by omega) ω)
    simpa [integral_const, measureReal_def] using h
  have hhi : ∫ ω, ddDriftV p q r (modelAGraph G₀ (m - 1) (by omega) ω) ∂μ ≤
      3 * (1 - q) + p * q * (1 - r) := by
    have h := integral_mono hint_drift (integrable_const (3 * (1 - q) + p * q * (1 - r))) fun ω ↦
      ddDriftV_le hp₀ hp₁ hq₀ hq₁ hr₁ (modelAGraph G₀ (m - 1) (by omega) ω)
    simpa [integral_const, measureReal_def] using h
  exact ⟨by linarith, by linarith⟩

private lemma weakBMWeight_telescoping_bounds {e : ℕ → ℝ} {m₁ : ℕ} {u v V : ℝ}
    (hm₁ : 1 ≤ m₁) (hu₀ : 0 ≤ u) (hu₁ : u < (m₁ : ℝ))
    (hstep : ∀ i ≥ m₁ + 1,
      (1 - u / ((i : ℝ) - 1)) * e (i - 1) + v ≤ e i ∧
      e i ≤ (1 - u / ((i : ℝ) - 1)) * e (i - 1) + V) :
    ∀ m ≥ m₁,
      e m₁ + v * (∑ i ∈ Finset.Icc (m₁ + 1) m, weakBMWeight m₁ u i) ≤
        weakBMWeight m₁ u m * e m ∧
      weakBMWeight m₁ u m * e m ≤
        e m₁ + V * (∑ i ∈ Finset.Icc (m₁ + 1) m, weakBMWeight m₁ u i) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    simp [weakBMWeight_of_le (u := u) le_rfl]
  | succ n hn ih =>
    have hIcc : Finset.Icc (m₁ + 1) (n + 1) = insert (n + 1) (Finset.Icc (m₁ + 1) n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc (m₁ + 1) n := by simp only [Finset.mem_Icc]; omega
    have hc_pos : 0 < weakBMWeight m₁ u (n + 1) := weakBMWeight_pos hm₁ hu₀ hu₁ (n + 1)
    have hrec : weakBMWeight m₁ u (n + 1) * (1 - u / (((n + 1 : ℕ) : ℝ) - 1)) =
        weakBMWeight m₁ u n :=
      weakBMWeight_mul_one_sub_div hm₁ hu₁ (by omega : m₁ + 1 ≤ n + 1)
    obtain ⟨hs_lo, hs_hi⟩ := hstep (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hs_lo hs_hi
    have hm_lo := mul_le_mul_of_nonneg_left hs_lo hc_pos.le
    have hm_hi := mul_le_mul_of_nonneg_left hs_hi hc_pos.le
    have hid_lo : weakBMWeight m₁ u (n + 1) * ((1 - u / (((n + 1 : ℕ) : ℝ) - 1)) * e n + v) =
        weakBMWeight m₁ u n * e n + weakBMWeight m₁ u (n + 1) * v := by
      calc weakBMWeight m₁ u (n + 1) * ((1 - u / (((n + 1 : ℕ) : ℝ) - 1)) * e n + v)
          = (weakBMWeight m₁ u (n + 1) * (1 - u / (((n + 1 : ℕ) : ℝ) - 1))) * e n +
              weakBMWeight m₁ u (n + 1) * v := by ring
        _ = weakBMWeight m₁ u n * e n + weakBMWeight m₁ u (n + 1) * v := by rw [hrec]
    have hid_hi : weakBMWeight m₁ u (n + 1) * ((1 - u / (((n + 1 : ℕ) : ℝ) - 1)) * e n + V) =
        weakBMWeight m₁ u n * e n + weakBMWeight m₁ u (n + 1) * V := by
      calc weakBMWeight m₁ u (n + 1) * ((1 - u / (((n + 1 : ℕ) : ℝ) - 1)) * e n + V)
          = (weakBMWeight m₁ u (n + 1) * (1 - u / (((n + 1 : ℕ) : ℝ) - 1))) * e n +
              weakBMWeight m₁ u (n + 1) * V := by ring
        _ = weakBMWeight m₁ u n * e n + weakBMWeight m₁ u (n + 1) * V := by rw [hrec]
    rw [hIcc, Finset.sum_insert hnot, mul_add, mul_add]
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

private lemma exists_inv_mul_weakBMWeight_le_rpow {m₁ : ℕ} {u : ℝ} (hm₁ : 1 ≤ m₁)
    (hu₁ : u < (m₁ : ℝ)) :
    ∃ B > 0, ∀ m ≥ m₁,
      ((m : ℝ) * weakBMWeight m₁ u m)⁻¹ ≤ B * (m : ℝ) ^ (-(u + 1)) := by
  obtain ⟨_, _, c₂, hc₂, hγ⟩ :=
    exists_pos_bounds_gamma_add_div_gamma (a := -u) hm₁ (by linarith : 0 < (m₁ : ℝ) + (-u))
  have hm₁_pos : (0 : ℝ) < m₁ := by positivity
  have hm₁u_pos : 0 < (m₁ : ℝ) - u := by linarith
  have hGm₁ : 0 < Real.Gamma (m₁ : ℝ) := Real.Gamma_pos_of_pos hm₁_pos
  have hGm₁u : 0 < Real.Gamma ((m₁ : ℝ) - u) := Real.Gamma_pos_of_pos hm₁u_pos
  let B := c₂ * (Real.Gamma (m₁ : ℝ) / Real.Gamma ((m₁ : ℝ) - u))
  refine ⟨B, by positivity, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le hm₁_pos (Nat.cast_le.mpr hm)
  have hmu_pos : 0 < (m : ℝ) - u := by linarith [show (m₁ : ℝ) ≤ m from Nat.cast_le.mpr hm]
  have hGm : 0 < Real.Gamma (m : ℝ) := Real.Gamma_pos_of_pos hm_pos
  have hGmu : 0 < Real.Gamma ((m : ℝ) - u) := Real.Gamma_pos_of_pos hmu_pos
  have hc_inv : (weakBMWeight m₁ u m)⁻¹ =
      (Real.Gamma ((m : ℝ) - u) / Real.Gamma m) *
        (Real.Gamma m₁ / Real.Gamma ((m₁ : ℝ) - u)) := by
    rw [weakBMWeight_def, prod_one_sub_div_inv_eq_gamma hm₁ hm hu₁, inv_div]
    field_simp [hGm.ne', hGm₁u.ne']
  have hγ_ub : Real.Gamma ((m : ℝ) - u) / Real.Gamma m ≤ c₂ * (m : ℝ) ^ (-u) := by
    simpa only [sub_eq_add_neg] using (hγ m hm).2
  have hc_le : (weakBMWeight m₁ u m)⁻¹ ≤ B * (m : ℝ) ^ (-u) := by
    rw [hc_inv]
    exact (mul_le_mul_of_nonneg_right hγ_ub (by positivity)).trans_eq (by dsimp [B]; ring)
  calc ((m : ℝ) * weakBMWeight m₁ u m)⁻¹
      = (weakBMWeight m₁ u m)⁻¹ * (m : ℝ)⁻¹ := by rw [mul_inv_rev]
    _ ≤ (B * (m : ℝ) ^ (-u)) * (m : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hc_le (inv_nonneg.mpr hm_pos.le)
    _ = B * ((m : ℝ) ^ (-u) * (m : ℝ) ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
    _ = B * (m : ℝ) ^ (-(u + 1)) := by
        rw [← Real.rpow_add hm_pos]; congr 2; ring

/-- Sharp `O(m^{-(u + 1)})` two-sided asymptotic bounds on the expected isolated-vertex proportion
`𝔼[N_{m, 0} / m]` in Model A whenever `1 ≤ m₀`, `p, q, r ∈ [0, 1]`, and `0 ≤ ddParamU q r`. -/
theorem exists_integral_modelADegreeCount_zero_div_bounds_sharp {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (hu : 0 ≤ ddParamU q r) (G₀ : SimpleGraph (Fin m₀)) :
    ∃ C > 0, ∀ m ≥ m₀,
      2 * (1 - q) / (ddParamU q r + 1) - C * (m : ℝ) ^ (-(ddParamU q r + 1)) ≤
        ∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ∂modelAMeasure m₀ p q r ∧
      ∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ∂modelAMeasure m₀ p q r ≤
        (3 * (1 - q) + p * q * (1 - r)) / (ddParamU q r + 1) +
          C * (m : ℝ) ^ (-(ddParamU q r + 1)) := by
  let μ := modelAMeasure m₀ p q r
  let u := ddParamU q r
  let v := 2 * (1 - q)
  let V := 3 * (1 - q) + p * q * (1 - r)
  let e : ℕ → ℝ := fun m ↦ ∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) ∂μ
  let m₁ := max m₀ 2
  have hm₁_ge1 : 1 ≤ m₁ := by omega
  have hu_le1 : u ≤ 1 := ddParamU_le_one hq₀ hr₁
  have hu_lt_m₁ : u < (m₁ : ℝ) :=
    lt_of_le_of_lt hu_le1 (by exact_mod_cast (show 1 < m₁ by omega))
  have hv_nn : 0 ≤ v := by dsimp [v]; linarith
  have hV_nn : 0 ≤ V := by
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq₁
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr₁
    dsimp [V]; positivity
  have hu1_pos : 0 < u + 1 := by linarith
  have htel := weakBMWeight_telescoping_bounds (e := e) (m₁ := m₁) (u := u) (v := v) (V := V)
    hm₁_ge1 hu hu_lt_m₁ fun i hi ↦
      integral_modelADegreeCount_zero_step_bounds hm₀ (by omega) hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀
  obtain ⟨B, hB, hB_inv⟩ := exists_inv_mul_weakBMWeight_le_rpow hm₁_ge1 hu_lt_m₁
  have he_m₁_nn : 0 ≤ e m₁ := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have he_m₁_le : e m₁ ≤ m₁ := by
    have h := integral_mono (integrable_modelADegreeCount G₀ m₁ 0 μ)
      (integrable_const (m₁ : ℝ)) fun ω ↦
        (Nat.cast_le.mpr (modelADegreeCount_le (le_max_left m₀ 2) G₀ 0 ω))
    simpa [e, integral_const, measureReal_def] using h
  let C_tail := ((m₁ : ℝ) + v * (m₁ : ℝ) / (u + 1)) * B
  let C := max (C_tail + 1) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun m hm ↦ ?_⟩
  rw [integral_div]
  change v / (u + 1) - C * (m : ℝ) ^ (-(u + 1)) ≤ e m / (m : ℝ) ∧
    e m / (m : ℝ) ≤ V / (u + 1) + C * (m : ℝ) ^ (-(u + 1))
  rcases lt_or_ge m m₁ with hm_lt | hm_ge
  · have hm1 : m = 1 := by omega
    have hm₀1 : m₀ = 1 := by omega
    subst hm1
    simp only [Nat.cast_one, Real.one_rpow, mul_one, div_one]
    have he1_nn : 0 ≤ e 1 := integral_nonneg fun _ ↦ Nat.cast_nonneg _
    have he1_le : e 1 ≤ 1 := by
      have h := integral_mono (integrable_modelADegreeCount G₀ 1 0 μ)
        (integrable_const (1 : ℝ)) fun ω ↦
          (by exact_mod_cast modelADegreeCount_le (by omega : m₀ ≤ 1) G₀ 0 ω)
      simpa [e, integral_const, measureReal_def] using h
    have hv_le_u1 : v / (u + 1) ≤ 1 := by
      rw [div_le_one hu1_pos]; dsimp [v, u]; rw [ddParamU_def]; nlinarith
    have hV_div_nn : 0 ≤ V / (u + 1) := div_nonneg hV_nn hu1_pos.le
    have hC1 : 1 ≤ C := le_max_right _ _
    exact ⟨by linarith, by linarith⟩
  · have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) (Nat.cast_le.mpr hm_ge)
    have hc_pos : 0 < weakBMWeight m₁ u m := weakBMWeight_pos hm₁_ge1 hu hu_lt_m₁ m
    have hmc_pos : 0 < (m : ℝ) * weakBMWeight m₁ u m := mul_pos hm_pos hc_pos
    obtain ⟨ht_lo, ht_hi⟩ := htel m hm_ge
    have hsum_id := sum_weakBMWeight_div_eq hm₁_ge1 hm_ge hu hu_lt_m₁
    have hinv_le := hB_inv m hm_ge
    have hrp_nn : 0 ≤ (m : ℝ) ^ (-(u + 1)) := Real.rpow_nonneg hm_pos.le _
    have hC_ge : C_tail ≤ C :=
      (by linarith : C_tail ≤ C_tail + 1).trans (le_max_left _ _)
    have hlhs : (weakBMWeight m₁ u m * e m) / ((m : ℝ) * weakBMWeight m₁ u m) = e m / (m : ℝ) := by
      have hc_ne : weakBMWeight m₁ u m ≠ 0 := hc_pos.ne'
      field_simp
    have hdiv_lo : (v * ∑ i ∈ Finset.Icc (m₁ + 1) m, weakBMWeight m₁ u i) /
        ((m : ℝ) * weakBMWeight m₁ u m) ≤ e m / (m : ℝ) := by
      rw [← hlhs]
      exact div_le_div_of_nonneg_right (by linarith [he_m₁_nn]) hmc_pos.le
    have hdiv_hi : e m / (m : ℝ) ≤
        ((m₁ : ℝ) + V * ∑ i ∈ Finset.Icc (m₁ + 1) m, weakBMWeight m₁ u i) /
          ((m : ℝ) * weakBMWeight m₁ u m) := by
      rw [← hlhs]
      exact div_le_div_of_nonneg_right (by linarith [he_m₁_le]) hmc_pos.le
    have hlo_eq : (v * ∑ i ∈ Finset.Icc (m₁ + 1) m, weakBMWeight m₁ u i) /
          ((m : ℝ) * weakBMWeight m₁ u m) =
        v / (u + 1) - (v * (m₁ : ℝ) / (u + 1)) * ((m : ℝ) * weakBMWeight m₁ u m)⁻¹ := by
      rw [mul_div_assoc, hsum_id]
      dsimp only [u] at hu1_pos ⊢
      have h1 : ddParamU q r + 1 ≠ 0 := hu1_pos.ne'
      have h2 : (m : ℝ) ≠ 0 := hm_pos.ne'
      have h3 : weakBMWeight m₁ (ddParamU q r) m ≠ 0 := hc_pos.ne'
      field_simp
    have hsum_le : (∑ i ∈ Finset.Icc (m₁ + 1) m, weakBMWeight m₁ u i) /
        ((m : ℝ) * weakBMWeight m₁ u m) ≤ 1 / (u + 1) := by
      rw [hsum_id]
      have : 0 ≤ (m₁ : ℝ) / ((u + 1) * (m : ℝ) * weakBMWeight m₁ u m) := by positivity
      linarith
    have hhi_le : ((m₁ : ℝ) + V * ∑ i ∈ Finset.Icc (m₁ + 1) m, weakBMWeight m₁ u i) /
          ((m : ℝ) * weakBMWeight m₁ u m) ≤
        V / (u + 1) + (m₁ : ℝ) * ((m : ℝ) * weakBMWeight m₁ u m)⁻¹ := by
      rw [add_div, mul_div_assoc, div_eq_mul_inv (m₁ : ℝ)]
      have hV_mul := mul_le_mul_of_nonneg_left hsum_le hV_nn
      rw [mul_one_div] at hV_mul
      linarith
    have herr1 : (v * (m₁ : ℝ) / (u + 1)) * ((m : ℝ) * weakBMWeight m₁ u m)⁻¹ ≤
        C * (m : ℝ) ^ (-(u + 1)) := by
      calc (v * (m₁ : ℝ) / (u + 1)) * ((m : ℝ) * weakBMWeight m₁ u m)⁻¹
          ≤ (v * (m₁ : ℝ) / (u + 1)) * (B * (m : ℝ) ^ (-(u + 1))) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ ≤ C_tail * (m : ℝ) ^ (-(u + 1)) := by
            dsimp [C_tail]
            nlinarith [mul_nonneg (Nat.cast_nonneg m₁) (mul_nonneg hB.le hrp_nn)]
        _ ≤ C * (m : ℝ) ^ (-(u + 1)) := mul_le_mul_of_nonneg_right hC_ge hrp_nn
    have herr2 : (m₁ : ℝ) * ((m : ℝ) * weakBMWeight m₁ u m)⁻¹ ≤
        C * (m : ℝ) ^ (-(u + 1)) := by
      calc (m₁ : ℝ) * ((m : ℝ) * weakBMWeight m₁ u m)⁻¹
          ≤ (m₁ : ℝ) * (B * (m : ℝ) ^ (-(u + 1))) :=
            mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg m₁)
        _ ≤ C_tail * (m : ℝ) ^ (-(u + 1)) := by
            dsimp [C_tail]
            have hnn : 0 ≤ (v * (m₁ : ℝ) / (u + 1)) * B * (m : ℝ) ^ (-(u + 1)) := by positivity
            linarith
        _ ≤ C * (m : ℝ) ^ (-(u + 1)) := mul_le_mul_of_nonneg_right hC_ge hrp_nn
    exact ⟨by linarith, by linarith⟩

/-- Two-sided `O(m^{-u})` bounds on the expected isolated-vertex proportion `𝔼[N_{m, 0} / m]` in
Model A with denominator `ddParamU q r + 1` whenever `0 < ddParamU q r`. -/
theorem exists_integral_modelADegreeCount_zero_div_bounds {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (hu : 0 < ddParamU q r) (G₀ : SimpleGraph (Fin m₀)) :
    ∃ C > 0, ∀ m ≥ m₀,
      2 * (1 - q) / (ddParamU q r + 1) - C * (m : ℝ) ^ (-ddParamU q r) ≤
        ∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ∂modelAMeasure m₀ p q r ∧
      ∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ∂modelAMeasure m₀ p q r ≤
        (3 * (1 - q) + p * q * (1 - r)) / (ddParamU q r + 1) +
          C * (m : ℝ) ^ (-ddParamU q r) := by
  obtain ⟨C, hC, h⟩ := exists_integral_modelADegreeCount_zero_div_bounds_sharp
    hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hu.le G₀
  refine ⟨C, hC, fun m hm ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h m hm
  have hrp : (m : ℝ) ^ (-(ddParamU q r + 1)) ≤ (m : ℝ) ^ (-ddParamU q r) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (hm₀.trans hm)) (by linarith)
  have hCrp := mul_le_mul_of_nonneg_left hrp hC.le
  exact ⟨by linarith, by linarith⟩

/-- Two-sided `O(m^{-u})` bounds on `𝔼[N_{m, 0} / m]` in Model A expressed directly in terms of
`ddRho0 q r` and `ddRho1 p q r` whenever `0 < ddParamU q r`. -/
theorem exists_integral_modelADegreeCount_zero_div_ddRho_bounds {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (hu : 0 < ddParamU q r) (G₀ : SimpleGraph (Fin m₀)) :
    ∃ C > 0, ∀ m ≥ m₀,
      ddRho0 q r - C * (m : ℝ) ^ (-ddParamU q r) ≤
        ∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ∂modelAMeasure m₀ p q r ∧
      ∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ∂modelAMeasure m₀ p q r ≤
        ddRho1 p q r + C * (m : ℝ) ^ (-ddParamU q r) := by
  simpa only [two_mul_one_sub_div_ddParamU_add_one, div_ddParamU_add_one_eq_ddRho1] using
    exists_integral_modelADegreeCount_zero_div_bounds hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hu G₀

/-- At `(p, q, r) = (0, 3 / 4, 1)` (where `ddParamU (3 / 4) 1 = 1 > 0` and
`2 * (1 - 3 / 4) / ddParamU (3 / 4) 1 = 1 / 2 > 3 / 8 = ddRho1 0 (3 / 4) 1`), the unedited mean
lower bound with denominator `ddParamU q r` fails for every initial size `m₀ ≥ 1` and every
initial graph `G₀ : SimpleGraph (Fin m₀)`. -/
theorem not_exists_unedited_mean_lower_bound {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) :
    ¬ ∃ C > 0, ∀ m ≥ m₀,
      2 * (1 - (3 / 4 : ℝ)) / ddParamU (3 / 4) 1 -
          C * (m : ℝ) ^ (-ddParamU (3 / 4) 1) ≤
        ∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ)
          ∂modelAMeasure m₀ 0 (3 / 4) 1 := by
  rintro ⟨C₁, hC₁, hlo⟩
  have hu : 0 < ddParamU (3 / 4) 1 := by simp [ddParamU_one_right]
  obtain ⟨C₂, hC₂, hbounds⟩ := exists_integral_modelADegreeCount_zero_div_ddRho_bounds
    hm₀ le_rfl zero_le_one (by norm_num) (by norm_num) zero_le_one le_rfl hu G₀
  let m : ℕ := max m₀ (⌊8 * (C₁ + C₂)⌋₊ + 1)
  have hm_ge : m₀ ≤ m := le_max_left _ _
  have hm_gt : 8 * (C₁ + C₂) < (m : ℝ) := by
    have hfl : 8 * (C₁ + C₂) < (⌊8 * (C₁ + C₂)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : ((⌊8 * (C₁ + C₂)⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    push_cast at hle; linarith
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) (Nat.cast_le.mpr (hm₀.trans hm_ge))
  have h1 := hlo m hm_ge
  have h2 := (hbounds m hm_ge).2
  have hu_eq : ddParamU (3 / 4) 1 = 1 := ddParamU_one_right (3 / 4)
  have hrho1 : ddRho1 0 (3 / 4) 1 = 3 / 8 := by rw [ddRho1_def]; norm_num
  rw [hu_eq, div_one, Real.rpow_neg_one] at h1
  rw [hu_eq, hrho1, Real.rpow_neg_one] at h2
  have hcomb : (1 / 8 : ℝ) ≤ (C₁ + C₂) * (m : ℝ)⁻¹ := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb hm_pos.le
  rw [mul_assoc, inv_mul_cancel₀ hm_pos.ne', mul_one] at hmul
  linarith

/-! ### 2. Martingale concentration of `N_{m, 0} / m` and parameter-region properties -/

private lemma modelA_two_sided_concentration {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r u v V δ : ℝ}
    {v_proc : ℕ → ddTrajSpace m₀ → ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hv₀ : 0 ≤ v)
    (hδ₀ : 0 < δ) (hδ₂ : δ < 2)
    (G₀ : SimpleGraph (Fin m₀))
    (hv_lb : ∀ m ≥ m₀ + 1, (fun _ ↦ v) ≤ᵐ[modelAMeasure m₀ p q r] v_proc m)
    (hv_ub : ∀ m ≥ m₀ + 1, v_proc m ≤ᵐ[modelAMeasure m₀ p q r] fun _ ↦ V)
    (hcond : ∀ m ≥ m₀ + 1,
      (modelAMeasure m₀ p q r)[fun ω ↦ (modelADegreeCount G₀ m 0 ω : ℝ) |
          ddFiltration m₀ (m - 1)] =ᵐ[modelAMeasure m₀ p q r]
        fun ω ↦ (1 - u / ((m : ℝ) - 1)) * (modelADegreeCount G₀ (m - 1) 0 ω : ℝ) +
          v_proc m ω)
    (hsq_ex : ∃ Ctilde > 0, ∀ m ≥ m₀ + 1,
      ∫ ω, ((modelADegreeCount G₀ m 0 ω : ℝ) - (modelADegreeCount G₀ (m - 1) 0 ω : ℝ)) ^ 2
        ∂modelAMeasure m₀ p q r ≤ Ctilde * (m : ℝ) ^ (1 - δ)) :
    ∃ C > 0, ∀ m ≥ m₀,
      1 - C * (m : ℝ) ^ (-δ / 2) ≤
        (modelAMeasure m₀ p q r).real
          {ω | v / (u + 1) - C * (m : ℝ) ^ (-δ / 4) ≤
              (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ∧
            (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ≤
              V / (u + 1) + C * (m : ℝ) ^ (-δ / 4)} := by
  let μ := modelAMeasure m₀ p q r
  obtain ⟨Ctilde, hCtilde, hsq⟩ := hsq_ex
  obtain ⟨C₀, hC₀, hbm⟩ := weakBM_two_sided_bound (μ := μ) (ℱ := ddFiltration m₀)
    (ξ := fun m ω ↦ (modelADegreeCount G₀ m 0 ω : ℝ)) (v_proc := v_proc)
    (ddFiltration_self m₀)
    (stronglyAdapted_modelADegreeCount G₀ 0)
    (fun m _ ↦ integrable_modelADegreeCount G₀ m 0 μ)
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    hu₀ (hu₁.trans (Nat.one_le_cast.mpr hm₀)) hv₀ hv_lb hv_ub hcond
    hCtilde hδ₀ (fun m _ ↦ integrable_sq_sub_modelADegreeCount G₀ m 0 μ) hsq
  let C := max C₀ 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun m hm ↦ ?_⟩
  rcases lt_or_ge m (max m₀ 2) with hm_lt | hm_ge
  · have hm1 : m = 1 := by omega
    subst hm1
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    have hC1 : 1 ≤ C := le_max_right _ _
    linarith [measureReal_nonneg (μ := μ)
      (s := {ω | v / (u + 1) - C ≤ (modelADegreeCount G₀ 1 0 ω : ℝ) / 1 ∧
        (modelADegreeCount G₀ 1 0 ω : ℝ) / 1 ≤ V / (u + 1) + C})]
  · have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) (Nat.cast_le.mpr (hm₀.trans hm))
    have hprob := hbm m hm_ge
    rw [weakBMBeta_of_lt_two m hδ₂, weakBMAlpha_of_lt_two hδ₂] at hprob
    simp_rw [← neg_div] at hprob
    have hC_ge : C₀ ≤ C := le_max_left _ _
    have hrp2_nn : 0 ≤ (m : ℝ) ^ (-δ / 2) := Real.rpow_nonneg hm_pos.le _
    have hrp4_nn : 0 ≤ (m : ℝ) ^ (-δ / 4) := Real.rpow_nonneg hm_pos.le _
    have hsub_set :
        {ω | v / (u + 1) - C₀ * (m : ℝ) ^ (-δ / 4) ≤
            (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ∧
          (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ≤
            V / (u + 1) + C₀ * (m : ℝ) ^ (-δ / 4)} ⊆
        {ω | v / (u + 1) - C * (m : ℝ) ^ (-δ / 4) ≤
            (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ∧
          (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ≤
            V / (u + 1) + C * (m : ℝ) ^ (-δ / 4)} := by
      rintro ω ⟨h1, h2⟩
      have hdev := mul_le_mul_of_nonneg_right hC_ge hrp4_nn
      exact ⟨by linarith, by linarith⟩
    have hmono := measureReal_mono (μ := μ) hsub_set
    have hbeta := mul_le_mul_of_nonneg_right hC_ge hrp2_nn
    dsimp only [μ] at hprob hmono
    linarith

/-- Universal-in-`δ` quantitative two-sided concentration bound for `N_{m, 0} / m` in Model A
between `ddRho0 q r` and `ddRho1 p q r` whenever `1 ≤ m₀`, `p, q, r ∈ [0, 1]`,
`2 * q * (1 - r) ≤ 1`, `ddTau p q < 1`, and `0 < δ < min 1 (1 - max τ κ)`. -/
theorem exists_measureReal_modelADegreeCount_zero_div_in_ddRho_of_delta {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {p q r δ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (hqr : 2 * q * (1 - r) ≤ 1) (hτ : ddTau p q < 1) (hδ₀ : 0 < δ)
    (hδ₁ : δ < min 1 (1 - max (ddTau p q) (ddKappa p q))) (G₀ : SimpleGraph (Fin m₀)) :
    ∃ C > 0, ∀ m ≥ m₀,
      1 - C * (m : ℝ) ^ (-δ / 2) ≤
        (modelAMeasure m₀ p q r).real
          {ω | ddRho0 q r - C * (m : ℝ) ^ (-δ / 4) ≤
              (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ∧
            (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ≤
              ddRho1 p q r + C * (m : ℝ) ^ (-δ / 4)} := by
  let v_proc : ℕ → ddTrajSpace m₀ → ℝ := fun m ω ↦
    if hm : m₀ + 1 ≤ m then ddDriftV p q r (modelAGraph G₀ (m - 1) (by omega) ω) else 0
  have hδ₂ : δ < 2 := by linarith [lt_of_lt_of_le hδ₁ (min_le_left _ _)]
  have h := modelA_two_sided_concentration (u := ddParamU q r) (v := 2 * (1 - q))
    (V := 3 * (1 - q) + p * q * (1 - r)) (v_proc := v_proc)
    hm₀ (ddParamU_nonneg_iff.mpr hqr) (ddParamU_le_one hq₀ hr₁) (by linarith) hδ₀ hδ₂ G₀
    (fun m hm ↦ Filter.Eventually.of_forall fun ω ↦ by
      simp only [v_proc, hm, ↓reduceDIte]
      exact two_mul_one_sub_le_ddDriftV hp₀ hq₀ hq₁ hr₁ _)
    (fun m hm ↦ Filter.Eventually.of_forall fun ω ↦ by
      simp only [v_proc, hm, ↓reduceDIte]
      exact ddDriftV_le hp₀ hp₁ hq₀ hq₁ hr₁ _)
    (fun m hm ↦ (condExp_modelADegreeCount_zero_eq hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀).trans
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [v_proc, hm, ↓reduceDIte, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]))
    (exists_integral_sq_sub_modelADegreeCount_zero_le_rpow hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀
      hτ hδ₀ hδ₁)
  simpa only [two_mul_one_sub_div_ddParamU_add_one, div_ddParamU_add_one_eq_ddRho1] using h

/-- Reformulation of `exists_measureReal_modelADegreeCount_zero_div_in_ddRho_of_delta` under the
disjunctive parameter condition `r = 1 ∨ q ≤ (2 * (1 - r))⁻¹`. -/
theorem exists_measureReal_modelADegreeCount_zero_div_in_ddRho_of_or {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {p q r δ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (hqr : r = 1 ∨ q ≤ (2 * (1 - r))⁻¹) (hτ : ddTau p q < 1) (hδ₀ : 0 < δ)
    (hδ₁ : δ < min 1 (1 - max (ddTau p q) (ddKappa p q))) (G₀ : SimpleGraph (Fin m₀)) :
    ∃ C > 0, ∀ m ≥ m₀,
      1 - C * (m : ℝ) ^ (-δ / 2) ≤
        (modelAMeasure m₀ p q r).real
          {ω | ddRho0 q r - C * (m : ℝ) ^ (-δ / 4) ≤
              (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ∧
            (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ≤
              ddRho1 p q r + C * (m : ℝ) ^ (-δ / 4)} :=
  exists_measureReal_modelADegreeCount_zero_div_in_ddRho_of_delta hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
    ((two_mul_mul_one_sub_le_one_iff hr₁).mpr hqr) hτ hδ₀ hδ₁ G₀

/-- Existential two-sided concentration bound for `N_{m, 0} / m` in Model A when `2 ≤ m₀`,
`p, q, r ∈ [0, 1]`, `2 * q * (1 - r) ≤ 1`, and `ddTau p q < 1`. -/
theorem exists_measureReal_modelADegreeCount_zero_div_in_ddRho {m₀ : ℕ} (hm₀ : 2 ≤ m₀)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (hqr : 2 * q * (1 - r) ≤ 1) (hτ : ddTau p q < 1)
    (G₀ : SimpleGraph (Fin m₀)) :
    ∃ C > 0, ∃ δ > 0, δ < min 1 (1 - max (ddTau p q) (ddKappa p q)) ∧
      ∀ m ≥ m₀,
        1 - C * (m : ℝ) ^ (-δ / 2) ≤
          (modelAMeasure m₀ p q r).real
            {ω | ddRho0 q r - C * (m : ℝ) ^ (-δ / 4) ≤
                (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ∧
              (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ≤
                ddRho1 p q r + C * (m : ℝ) ^ (-δ / 4)} := by
  have hmin_pos := min_one_sub_max_ddTau_ddKappa_pos hp₁ hτ
  let δ := min 1 (1 - max (ddTau p q) (ddKappa p q)) / 2
  have hδ₀ : 0 < δ := half_pos hmin_pos
  have hδ₁ : δ < min 1 (1 - max (ddTau p q) (ddKappa p q)) := half_lt_self hmin_pos
  obtain ⟨C, hC, h⟩ := exists_measureReal_modelADegreeCount_zero_div_in_ddRho_of_delta
    (by omega : 1 ≤ m₀) hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hqr hτ hδ₀ hδ₁ G₀
  exact ⟨C, hC, δ, hδ₀, hδ₁, h⟩

/-- At `q = 1`, the lower proportion constant `ddRho0 1 r` vanishes. -/
@[simp]
theorem ddRho0_one_left (r : ℝ) : ddRho0 1 r = 0 := by
  rw [ddRho0_def, sub_self, zero_div]

/-- At `r = 1` and `q ≤ 1 / 3`, the upper proportion constant `ddRho1 p q 1` is at least `1`. -/
theorem one_le_ddRho1_one_right (p : ℝ) {q : ℝ} (hq : q ≤ 1 / 3) :
    1 ≤ ddRho1 p q 1 := by
  rw [ddRho1_def]
  simp only [sub_self, mul_zero, add_zero, sub_zero, mul_one]
  linarith

/-- At `r = 1`, the gap `ddRho1 p q 1 - ddRho0 q 1` equals `(1 - q) / 2`. -/
theorem ddRho1_sub_ddRho0_one_right (p q : ℝ) :
    ddRho1 p q 1 - ddRho0 q 1 = (1 - q) / 2 := by
  rw [ddRho1_def, ddRho0_def]
  ring

/-- At `r = 0`, the drift condition `2 * q * (1 - 0) ≤ 1` is equivalent to `q ≤ 1 / 2`. -/
theorem two_mul_mul_one_sub_zero_right_iff {q : ℝ} :
    2 * q * (1 - 0) ≤ 1 ↔ q ≤ 1 / 2 := by
  constructor <;> intro h <;> linarith

/-- Joint satisfiability of the Model A concentration hypotheses in the strict interior `(0, 1)³`
on a concrete non-empty, non-complete 3-vertex initial graph, with `0 < ddTau p q < 1` and
nontrivial proportion interval `0 < ddRho0 q r < ddRho1 p q r < 1`. -/
theorem exists_interior_concentration_regime :
    ∃ (G₀ : SimpleGraph (Fin 3)) (p q r : ℝ),
      G₀ ≠ ⊥ ∧ G₀ ≠ ⊤ ∧
      0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < r ∧ r < 1 ∧
      2 * q * (1 - r) ≤ 1 ∧ 0 < ddTau p q ∧ ddTau p q < 1 ∧
      0 < ddRho0 q r ∧ ddRho0 q r < ddRho1 p q r ∧ ddRho1 p q r < 1 := by
  let G₀ : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun u v ↦ u = 0 ∧ v = 1
  have hne_bot : G₀ ≠ ⊥ := by
    intro h
    have hadj : G₀.Adj 0 1 := by
      rw [SimpleGraph.fromRel_adj]
      exact ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
    rw [h] at hadj
    exact hadj
  have hne_top : G₀ ≠ ⊤ := by
    intro h
    have hnot : ¬ G₀.Adj 1 2 := by
      rw [SimpleGraph.fromRel_adj]
      decide
    rw [h] at hnot
    exact hnot (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
  refine ⟨G₀, 1 / 2, 3 / 4, 3 / 4, hne_bot, hne_top, ?_⟩
  rw [ddTau_def, ddRho0_def, ddRho1_def]
  norm_num

/-! ### 3. Almost-all-isolated and positive-non-isolated regimes -/

/-- Whenever `0 ≤ p ≤ 1` and `q ≤ 1 / 2`, the second-moment parameter satisfies
`ddTau p q ≤ 0`. -/
theorem ddTau_le_zero_of_le_half {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₁ : q ≤ 1 / 2) :
    ddTau p q ≤ 0 := by
  rw [ddTau_def]
  have hp_quad : (p - 2) ^ 2 + 2 ≤ 6 := by nlinarith
  have hp_pos : 0 < (p - 2) ^ 2 + 2 := by positivity
  nlinarith [show 6 * q - 4 * p * q + p ^ 2 * q = q * ((p - 2) ^ 2 + 2) by ring]

/-- When `2 ≤ m₀`, `0 ≤ p ≤ 1`, `0 ≤ q ≤ 1 / 2`, and `r = 0`, the lower constant `ddRho0 q 0`
equals `1`, and `N_{m, 0} / m ≥ 1 - C * m^{-δ / 4}` holds with probability at least
`1 - C * m^{-δ / 2}` for every edge-deletion probability `p ∈ [0, 1]`. -/
theorem exists_measureReal_one_sub_le_modelADegreeCount_zero_div {m₀ : ℕ} (hm₀ : 2 ≤ m₀)
    {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (G₀ : SimpleGraph (Fin m₀)) :
    ddRho0 q 0 = 1 ∧
      ∃ C > 0, ∃ δ > 0, δ < min 1 (1 - max (ddTau p q) (ddKappa p q)) ∧
        ∀ m ≥ m₀,
          1 - C * (m : ℝ) ^ (-δ / 2) ≤
            (modelAMeasure m₀ p q 0).real
              {ω | 1 - C * (m : ℝ) ^ (-δ / 4) ≤
                (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ)} := by
  have hrho0 : ddRho0 q 0 = 1 := ddRho0_zero_right (by linarith)
  have hτ : ddTau p q < 1 :=
    lt_of_le_of_lt (ddTau_le_zero_of_le_half hp₀ hp₁ hq₁) zero_lt_one
  obtain ⟨C, hC, δ, hδ₀, hδ₁, hprob⟩ :=
    exists_measureReal_modelADegreeCount_zero_div_in_ddRho hm₀ hp₀ hp₁ hq₀ (by linarith)
      le_rfl zero_le_one (by linarith) hτ G₀
  refine ⟨hrho0, C, hC, δ, hδ₀, hδ₁, fun m hm ↦ (hprob m hm).trans ?_⟩
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, hrho0] at hω ⊢
  exact hω.1

/-- When `2 ≤ m₀`, `p, q, r ∈ [0, 1]`, `2 * q * (1 - r) ≤ 1`, `ddTau p q < 1`,
`0 < 3 - (p + 2) * (1 - r)`, and `(3 - (p + 2) * (1 - r))⁻¹ < q`, the upper constant satisfies
`ddRho1 p q r < 1`, and `N_{m, 0} / m < ddRho1 p q r + C * m^{-δ / 4}` holds with probability at
least `1 - C * m^{-δ / 2}`. -/
theorem exists_measureReal_modelADegreeCount_zero_div_lt_ddRho1 {m₀ : ℕ} (hm₀ : 2 ≤ m₀)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (hqr : 2 * q * (1 - r) ≤ 1) (hτ : ddTau p q < 1)
    (hden : 0 < 3 - (p + 2) * (1 - r)) (hq_gt : (3 - (p + 2) * (1 - r))⁻¹ < q)
    (G₀ : SimpleGraph (Fin m₀)) :
    ddRho1 p q r < 1 ∧
      ∃ C > 0, ∃ δ > 0, δ < min 1 (1 - max (ddTau p q) (ddKappa p q)) ∧
        ∀ m ≥ m₀,
          1 - C * (m : ℝ) ^ (-δ / 2) ≤
            (modelAMeasure m₀ p q r).real
              {ω | (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) <
                ddRho1 p q r + C * (m : ℝ) ^ (-δ / 4)} := by
  have hrho1 : ddRho1 p q r < 1 :=
    ddRho1_lt_one_of_inv_lt (one_sub_mul_one_sub_pos hqr) hden hq_gt
  obtain ⟨C₀, hC₀, δ, hδ₀, hδ₁, hprob⟩ :=
    exists_measureReal_modelADegreeCount_zero_div_in_ddRho hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hqr hτ G₀
  refine ⟨hrho1, C₀ + 1, by positivity, δ, hδ₀, hδ₁, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) (Nat.cast_le.mpr hm)
  have hrp2_pos : 0 < (m : ℝ) ^ (-δ / 2) := Real.rpow_pos_of_pos hm_pos _
  have hrp4_pos : 0 < (m : ℝ) ^ (-δ / 4) := Real.rpow_pos_of_pos hm_pos _
  have h1 : 1 - (C₀ + 1) * (m : ℝ) ^ (-δ / 2) ≤ 1 - C₀ * (m : ℝ) ^ (-δ / 2) := by linarith
  refine h1.trans ((hprob m hm).trans (measureReal_mono fun ω hω ↦ ?_))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [hω.2]

/-- For `1 / 3 < q < 2 / 3`, `r = 1`, and every `p ∈ [0, 1]`, all hypotheses of the strict
upper-bound concentration regime hold simultaneously, including `ddTau p q < 1` and
`ddRho1 p q 1 < 1`. -/
theorem ddRho1_lt_one_and_ddTau_lt_one_of_one_third_lt_lt_two_thirds {p q : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq_lo : 1 / 3 < q) (hq_hi : q < 2 / 3) :
    2 * q * (1 - (1 : ℝ)) ≤ 1 ∧ ddTau p q < 1 ∧
      0 < 3 - (p + 2) * (1 - (1 : ℝ)) ∧
      (3 - (p + 2) * (1 - (1 : ℝ)))⁻¹ < q ∧ ddRho1 p q 1 < 1 := by
  have hτ : ddTau p q < 1 := by
    rw [ddTau_def]
    have hp_quad : (p - 2) ^ 2 + 2 ≤ 6 := by nlinarith
    have hp_pos : 0 < (p - 2) ^ 2 + 2 := by positivity
    have hmul : q * ((p - 2) ^ 2 + 2) < (2 / 3) * 6 := by
      calc q * ((p - 2) ^ 2 + 2) < (2 / 3) * ((p - 2) ^ 2 + 2) :=
            mul_lt_mul_of_pos_right hq_hi hp_pos
        _ ≤ (2 / 3) * 6 := by linarith
    linarith [show 6 * q - 4 * p * q + p ^ 2 * q = q * ((p - 2) ^ 2 + 2) by ring]
  have hrho1 : ddRho1 p q 1 < 1 := by
    rw [ddRho1_def]
    simp only [sub_self, mul_zero, add_zero, sub_zero, mul_one]
    linarith
  exact ⟨by norm_num, hτ, by norm_num, by norm_num; linarith, hrho1⟩

/-- At the boundary `q = 1 / 3` and `r = 1`, `ddRho1 p (1 / 3) 1` equals `1` for every `p : ℝ`. -/
theorem ddRho1_one_third_one_eq_one (p : ℝ) :
    ddRho1 p (1 / 3) 1 = 1 := by
  rw [ddRho1_def]; norm_num

/-- At `q = 1 / 3` and `r = 1`, neither `(3 - (p + 2) * (1 - 1))⁻¹ < 1 / 3` nor
`ddRho1 p (1 / 3) 1 < 1` holds. -/
theorem not_ddRho1_lt_one_at_one_third (p : ℝ) :
    ¬ ((3 - (p + 2) * (1 - (1 : ℝ)))⁻¹ < (1 / 3 : ℝ)) ∧ ¬ (ddRho1 p (1 / 3) 1 < 1) := by
  rw [ddRho1_one_third_one_eq_one]
  norm_num

/-- Whenever `2 / 3 ≤ q`, `ddTau 0 q < 1` fails, showing that `q ≥ 2 / 3` does not satisfy
`ddTau p q < 1` uniformly over `p ∈ [0, 1]`. -/
theorem not_ddTau_zero_lt_one_of_two_thirds_le {q : ℝ} (hq : 2 / 3 ≤ q) :
    ¬ (ddTau 0 q < 1) := by
  rw [ddTau_def]
  linarith

/-! ### 4. Sharpened isolated-vertex concentration at `p = 1` -/

/-- For `q ≤ 1`, if `q = 0` or `r = 0`, then `ddTheta0 q r = 1`. -/
theorem ddTheta0_eq_one_of_eq_zero {q r : ℝ} (hq₁ : q ≤ 1) (h : q = 0 ∨ r = 0) :
    ddTheta0 q r = 1 := by
  rw [ddTheta0_def]
  rcases h with rfl | rfl
  · norm_num
  · have hne : 2 - q * (1 - 0) ≠ 0 := by linarith
    rw [show 2 * (1 - q) + q * (1 - 0) = 2 - q * (1 - 0) by ring]
    exact div_self hne

/-- Quantitative two-sided concentration bound for `N_{m, 0} / m` in Model A at `p = 1` between
`ddTheta0 q r` and `ddTheta1 q r` for every `1 ≤ m₀`, `q, r ∈ [0, 1]`, and `0 < δ < 1`. -/
theorem exists_measureReal_modelADegreeCount_zero_div_in_ddTheta_of_p_eq_one {m₀ : ℕ}
    (hm₀ : 1 ≤ m₀) {q r δ : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (G₀ : SimpleGraph (Fin m₀)) :
    ∃ C > 0, ∀ m ≥ m₀,
      1 - C * (m : ℝ) ^ (-δ / 2) ≤
        (modelAMeasure m₀ 1 q r).real
          {ω | ddTheta0 q r - C * (m : ℝ) ^ (-δ / 4) ≤
              (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ∧
            (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) ≤
              ddTheta1 q r + C * (m : ℝ) ^ (-δ / 4)} := by
  let v_proc : ℕ → ddTrajSpace m₀ → ℝ := fun m ω ↦
    if hm : m₀ + 1 ≤ m then
      q * (1 - r) + (1 - q) *
        (2 + (degreeCount (modelAGraph G₀ (m - 1) (by omega) ω) 1 : ℝ) / ((m - 1 : ℕ) : ℝ))
    else 0
  have hv_nn : 0 ≤ 2 * (1 - q) + q * (1 - r) := by
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq₁
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr₁
    positivity
  have h := modelA_two_sided_concentration (p := 1) (u := 1 - q + q * r)
    (v := 2 * (1 - q) + q * (1 - r)) (V := 3 * (1 - q) + q * (1 - r)) (v_proc := v_proc)
    hm₀ (one_sub_add_mul_nonneg hq₀ hq₁ hr₀) (one_sub_add_mul_le_one hq₀ hr₁) hv_nn hδ₀
    (by linarith : δ < 2) G₀
    (fun m hm ↦ Filter.Eventually.of_forall fun ω ↦ by
      simp only [v_proc, hm, ↓reduceDIte]
      exact (one_p_drift_bounds hq₁ (modelAGraph G₀ (m - 1) (by omega) ω)).1)
    (fun m hm ↦ Filter.Eventually.of_forall fun ω ↦ by
      simp only [v_proc, hm, ↓reduceDIte]
      exact (one_p_drift_bounds hq₁ (modelAGraph G₀ (m - 1) (by omega) ω)).2)
    (fun m hm ↦ (condExp_modelADegreeCount_zero_of_p_eq_one hm₀ hm hq₀ hq₁ hr₀ hr₁ G₀).trans
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [v_proc, hm, ↓reduceDIte, degreeCount_modelAGraph (by omega : m₀ ≤ m - 1),
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]))
    (exists_integral_sq_sub_modelADegreeCount_zero_le_rpow_of_p_eq_one
      hm₀ hq₀ hq₁ hr₀ hr₁ G₀ hδ₀ hδ₁)
  simpa only [div_add_one_eq_ddTheta0, div_add_one_eq_ddTheta1] using h

end Papers.arxiv_2501_11077
