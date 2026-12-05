module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08746.SimilarityRobinLocalPDE
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field

/-!
# Section 3 (Part 2d): Shifted `(13d)^*` and Non-Vacuity Witnesses (`arXiv:2501.08746`)

Formalizes the shifted `(13d)^*` verification away from `t = 0` and unconditional non-vacuity
witnesses for Theorem 3.3 and Remark 3.4 (`main.tex:769-790`) under standard Lean axioms on top of
`SimilarityRobinLocalPDE`:
1. `remark_3_4_shifted_P4Star_integral` and `remark_3_4_shifted_P4Star_eqs`: shifted `(13d)^*`
   integral identity and shifted `(P_4^*)` equations on `[t₀, t]` (`0 < t₀ ≤ t`).
2. `theorem_3_3_and_remark_3_4_nonvacuous`: unconditional non-vacuity witnesses for both `ε = 0`
   (Neumann) and `ε = 1` (Robin).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real TauCeti.Real
open scoped Topology Interval

namespace Papers.arxiv_2501_08746

private theorem robinNeumann_denom_pos {γ h₀ ε : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε) (hh₀ : 0 < h₀) :
    0 < Real.sqrt Real.pi * erf γ + 2 * h₀ * ε := by
  have := erf_pos hγ; have := Real.sqrt_pos.mpr Real.pi_pos; positivity

private theorem robinNeumann_denom_ne_zero {γ h₀ ε : ℝ}
    (hγ : 0 < γ) (hε : 0 ≤ ε) (hh₀ : 0 < h₀) :
    Real.sqrt Real.pi * erf γ + 2 * h₀ * ε ≠ 0 :=
  (robinNeumann_denom_pos hγ hε hh₀).ne'

private theorem robinNeumannSimilarityW_zero_vals (v₀ h₀ L₀ ε γ : ℝ) {t : ℝ} (ht : 0 < t) :
    robinNeumannSimilarityW v₀ h₀ L₀ ε γ 0 t =
        2 * robinNeumannCoeffC v₀ h₀ L₀ ε γ * Real.sqrt t ∧
      partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) 0 t =
        robinNeumannCoeffD v₀ h₀ L₀ ε γ ∧
      partialSpace2 (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) 0 t =
        robinNeumannCoeffC v₀ h₀ L₀ ε γ / Real.sqrt t :=
  ⟨by rw [robinNeumannSimilarityW_eq_similarityFuncT v₀ h₀ L₀ ε γ 0 ht, similarityEta_apply,
      zero_div, similarityFuncT_zero]; ring,
   by rw [robinNeumannSimilarityW_partialSpace v₀ h₀ L₀ ε γ 0 ht, zero_div, erf_zero]; ring,
   by rw [robinNeumannSimilarityW_partialSpace2 v₀ h₀ L₀ ε γ 0 ht, zero_pow two_ne_zero, neg_zero,
      zero_div, Real.exp_zero, mul_one]⟩

private theorem robinNeumann_parametricY0_val {σ m v₀ h₀ L₀ ε γ t : ℝ}
    (hσ : σ ≠ 0) (hm : m ≠ 0) (hC : robinNeumannCoeffC v₀ h₀ L₀ ε γ ≠ 0) (ht : 0 < t) :
    parametricY0FromW σ m (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) t =
      (1 / m) * Real.log (1 - m * robinNeumannCoeffD v₀ h₀ L₀ ε γ /
        (σ * robinNeumannCoeffC v₀ h₀ L₀ ε γ * Real.sqrt t)) := by
  obtain ⟨hw0, hwz0, _⟩ := robinNeumannSimilarityW_zero_vals v₀ h₀ L₀ ε γ ht
  apply mul_left_cancel₀ hm
  rw [parametricY0FromW_apply, parametricYFromW_apply, hw0, hwz0]
  simp only [one_div, mul_inv_cancel_left₀ hm]
  congr 1; field_simp [hσ, hC, (Real.sqrt_pos.mpr ht).ne']

/-! #### Shifted `(13d)^*` Verification -/

/-- Shifted integral identity and shifted `(13d)^*` verification on `[t₀, t]` (`0 < t₀ ≤ t`)
away from `t = 0`, replacing `w_m(0)` by `w^ε(0, t₀)`. -/
theorem remark_3_4_shifted_P4Star_integral
    {σ m ε L₀ v₀ h₀ γ t₀ t : ℝ} (hσ : σ ≠ 0) (hm : m ≠ 0)
    (hγ : 0 < γ) (hε : 0 ≤ ε) (hh₀ : 0 < h₀)
    (hC : robinNeumannCoeffC v₀ h₀ L₀ ε γ ≠ 0) (ht₀ : 0 < t₀) (hle : t₀ ≤ t)
    (hden0 : partialSpace2 (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) 0 1 *
        robinNeumannSimilarityW v₀ h₀ L₀ ε γ 0 1 -
      (partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) 0 1) ^ 2 ≠ 0) :
    let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ; let Y₀ := parametricY0FromW σ m w
    let θ₀ := fun τ ↦ parametricThetaFromW σ m w 0 τ
    let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
    let f := fun τ ↦ σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
      σ * Real.exp (m * Y₀ τ) / (2 * θ₀ τ)
    (∀ τ, 0 < τ → 0 < 1 - m * D / (σ * C * Real.sqrt τ) → f τ = (1 / 2) * τ⁻¹) ∧
      ((∀ τ ∈ Icc t₀ t, 0 < 1 - m * D / (σ * C * Real.sqrt τ)) →
        IntervalIntegrable f volume t₀ t ∧ (∫ τ in t₀..t, f τ) = Real.log (w 0 t / w 0 t₀) ∧
          Real.log (w 0 t / w 0 t₀) = Real.log (Real.sqrt t / Real.sqrt t₀) ∧
          specialHeatTransfer h₀ t * specialFixedFaceTemp v₀ t =
            (specialHeatTransfer h₀ t * ε + σ * (Real.exp (m * Y₀ t) - 1) / (2 * m)) *
              w 0 t₀ * Real.exp (∫ τ in t₀..t, f τ)) := by
  intro w Y₀ θ₀ C D f
  have hden_const : 2 * C ^ 2 - D ^ 2 ≠ 0 := by
    obtain ⟨hw1, hwz1, hwzz1⟩ := robinNeumannSimilarityW_zero_vals v₀ h₀ L₀ ε γ one_pos
    rw [hw1, hwz1, hwzz1, Real.sqrt_one, div_one] at hden0; convert hden0 using 1
    dsimp only [C, D]; ring
  have hpt : ∀ τ, 0 < τ → 0 < 1 - m * D / (σ * C * Real.sqrt τ) → f τ = (1 / 2) * τ⁻¹ :=
    fun τ hτ hdom ↦ remark_3_4_P4Star_integrand_eq_half_inv hσ hm hC hden_const hτ hdom
  refine ⟨hpt, fun hdom_all ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ hle
  have hcongr_Icc : ∀ τ ∈ uIcc t₀ t, f τ = (1 / 2) * τ⁻¹ := fun τ hτ ↦ by
    rw [uIcc_of_le hle] at hτ; exact hpt τ (lt_of_lt_of_le ht₀ hτ.1) (hdom_all τ hτ)
  have hInt : IntervalIntegrable f volume t₀ t :=
    ((intervalIntegrable_inv_iff.mpr (Or.inr fun h0 ↦ by
        rw [uIcc_of_le hle] at h0; linarith [h0.1])).const_mul (1 / 2)).congr_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
        (Filter.Eventually.of_forall fun τ hτ ↦ (hcongr_Icc τ (uIoc_subset_uIcc hτ)).symm))
  have hw_ratio : w 0 t / w 0 t₀ = Real.sqrt t / Real.sqrt t₀ := by
    obtain ⟨hw_t, _, _⟩ := robinNeumannSimilarityW_zero_vals v₀ h₀ L₀ ε γ ht_pos
    obtain ⟨hw_t₀, _, _⟩ := robinNeumannSimilarityW_zero_vals v₀ h₀ L₀ ε γ ht₀
    dsimp only [w]; rw [hw_t, hw_t₀]; field_simp [hC]
  have hIntEq : (∫ τ in t₀..t, f τ) = Real.log (w 0 t / w 0 t₀) := by
    rw [intervalIntegral.integral_congr hcongr_Icc, intervalIntegral.integral_const_mul,
      integral_inv (fun h0 ↦ by rw [uIcc_of_le hle] at h0; linarith [h0.1]),
      hw_ratio, ← Real.sqrt_div ht_pos.le, Real.sqrt_eq_rpow, Real.log_rpow (div_pos ht_pos ht₀)]
  refine ⟨hInt, hIntEq, by rw [hw_ratio], ?_⟩
  have hexpY0_t : Real.exp (m * Y₀ t) = 1 - m * D / (σ * C * Real.sqrt t) := by
    dsimp only [Y₀, w]
    rw [robinNeumann_parametricY0_val hσ hm hC ht_pos, ← mul_assoc, mul_one_div_cancel hm, one_mul,
      Real.exp_log (hdom_all t ⟨hle, le_rfl⟩)]
  have hExpInt : Real.exp (∫ τ in t₀..t, f τ) = Real.sqrt t / Real.sqrt t₀ := by
    rw [hIntEq, hw_ratio, Real.exp_log (div_pos (Real.sqrt_pos.mpr ht_pos) (Real.sqrt_pos.mpr ht₀))]
  obtain ⟨hw_t₀, _, _⟩ := robinNeumannSimilarityW_zero_vals v₀ h₀ L₀ ε γ ht₀
  have hCD_rel : 2 * h₀ * ε * C - D = 2 * h₀ * v₀ := by
    dsimp only [C, D]; rw [robinNeumannCoeffC_apply, robinNeumannCoeffD_apply]
    field_simp [robinNeumann_denom_ne_zero hγ hε hh₀]; ring
  rw [hexpY0_t, hExpInt, show w 0 t₀ = 2 * C * Real.sqrt t₀ from hw_t₀,
    specialHeatTransfer_apply, specialFixedFaceTemp_apply]
  have hsqrt_t : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
  have hsqrt_t₀ : Real.sqrt t₀ ≠ 0 := (Real.sqrt_pos.mpr ht₀).ne'; have hC' : C ≠ 0 := hC
  have h_mid : (h₀ / Real.sqrt t * ε + σ * (1 - m * D / (σ * C * Real.sqrt t) - 1) / (2 * m)) *
      (2 * C * Real.sqrt t₀) * (Real.sqrt t / Real.sqrt t₀) = 2 * h₀ * ε * C - D := by
    field_simp [hσ, hm, hC', hsqrt_t, hsqrt_t₀]; ring
  rw [h_mid, hCD_rel]; field_simp [hsqrt_t]

/-- Remark 3.4 (shifted `(P_4^*)` equations): under `0 < σ`, `0 < m`, `0 < L₀`, `0 < h₀`,
`0 < w_m₀`, `0 ≤ ε`, `ε * w_m₀ < v₀`, `0 < γ` solving `(30)`, and `0 ≤ z ≤ s^ε(t)` with `t > 0`.
-/
theorem remark_3_4_shifted_P4Star_eqs
    {σ m ε L₀ v₀ h₀ w_m₀ γ z t : ℝ} (hσ : 0 < σ) (hm : 0 < m) (hL₀ : 0 < L₀)
    (hh₀ : 0 < h₀) (hwm₀ : 0 < w_m₀) (hε : 0 ≤ ε) (hv₀ : ε * w_m₀ < v₀)
    (hγ : 0 < γ) (ht : 0 < t)
    (htrans : robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ)
    (hz0 : 0 ≤ z) (hzs : z ≤ robinNeumannSimilarityS γ t)
    (hden : partialSpace2 (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z t *
        robinNeumannSimilarityW v₀ h₀ L₀ ε γ z t -
      (partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z t) ^ 2 ≠ 0) :
    let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ; let s := robinNeumannSimilarityS γ
    let y₀ := parametricYFromW σ m w z t; let Y₁ := parametricY1FromW σ m w s
    let L := specialLatentHeat L₀; let w_m := specialMeltingTemp w_m₀
    0 < 1 - 2 * m * partialSpace w z t / (σ * w z t) ∧
      parametricThetaFromW σ m w (s t) t = Real.exp (m * Y₁ t) *
        (-(2 / σ) * (deriv w_m t / w_m t) +
          (σ * (Real.exp (m * Y₁ t) - 1) ^ 2 / (2 * m ^ 2)) * (1 - w_m t / L t))⁻¹ ∧
      ∃ (V : Set (ℝ × ℝ)) (ψ θ : ℝ → ℝ → ℝ),
        IsOpen V ∧ (y₀, t) ∈ V ∧ ψ y₀ t = z ∧
        (∀ q ∈ V, parametricYFromW σ m w (ψ q.1 q.2) q.2 = q.1 ∧
          θ q.1 q.2 = parametricThetaFromW σ m w (ψ q.1 q.2) q.2 ∧ θ q.1 q.2 ≠ 0) ∧
        (∀ y τ, (y, τ) ∈ V → partialTime θ y τ =
          -partialSpace2 (fun η ξ ↦ (θ η ξ)⁻¹) y τ -
            m * partialSpace (fun η ξ ↦ (θ η ξ)⁻¹) y τ + σ * Real.exp (m * y)) := by
  have hdom := robinNeumannSimilarityW_one_add_mul_coleHopf_pos hσ hm hL₀ hh₀ hwm₀ hε hv₀ hγ ht
    htrans hz0 hzs
  obtain ⟨_, _, _, _, hw_ge, _⟩ :=
    robinNeumannSimilarityW_pos_and_partialSpace_neg hL₀ hh₀ hwm₀.le hε hv₀ hγ ht htrans hz0 hzs
  have hw_ne : robinNeumannSimilarityW v₀ h₀ L₀ ε γ z t ≠ 0 :=
    (lt_of_lt_of_le (mul_pos hwm₀ (by positivity)) hw_ge).ne'
  refine ⟨hdom, remark_3_4_parametric_P4Star_bc1 hσ.ne' hm.ne' hL₀.ne' hwm₀ ht hγ hε hh₀ htrans
      (by positivity), remark_3_4_parametric_P4Star_pde_local hσ.ne' hm.ne' ht hw_ne hdom hden⟩

/-! ### 4. Concrete Non-Vacuity Witnesses for `ε = 0` and `ε = 1` -/

private theorem exists_sqrt_pi_mul_erf_eq {γ : ℝ} (hγ : 0 < γ) :
    ∃ c ∈ Ioo 0 γ, Real.sqrt Real.pi * erf γ = 2 * γ * Real.exp (-c ^ 2) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope erf
    (fun x ↦ 2 / Real.sqrt Real.pi * Real.exp (-x ^ 2)) hγ continuous_erf.continuousOn
    fun x _ ↦ hasDerivAt_erf x
  rw [erf_zero, sub_zero, sub_zero] at hslope
  refine ⟨c, hc, ?_⟩
  have h1 : erf γ / γ = 2 / Real.sqrt Real.pi * Real.exp (-c ^ 2) := hslope.symm
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hγ.ne'] at h1 ⊢; linarith

private theorem sqrt_pi_mul_erf_ge {γ M : ℝ} (hγ : 0 < γ) (hM : γ ≤ M) :
    2 * γ * Real.exp (-M ^ 2) ≤ Real.sqrt Real.pi * erf γ := by
  obtain ⟨c, hc, hmul⟩ := exists_sqrt_pi_mul_erf_eq hγ
  have hexp : Real.exp (-M ^ 2) ≤ Real.exp (-c ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [hc.1, hc.2])
  rw [hmul]; nlinarith

private theorem sqrt_pi_mul_erf_le {γ : ℝ} (hγ : 0 < γ) : Real.sqrt Real.pi * erf γ ≤ 2 * γ := by
  obtain ⟨c, _, hmul⟩ := exists_sqrt_pi_mul_erf_eq hγ
  have hexp : Real.exp (-c ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg c))
  rw [hmul]; nlinarith

private theorem rn_nonvacuous_bundle {h₀ v₀ w_m₀ ε γ : ℝ}
    (hh₀ : 0 < h₀) (hwm₀ : 0 < w_m₀) (hε : 0 ≤ ε) (hv₀ : ε * w_m₀ < v₀) (hγ : 0 < γ)
    (htrans : robinNeumannGammaG v₀ h₀ 1 γ = robinNeumannGammaF w_m₀ 1 h₀ ε γ)
    (h2CD : (robinNeumannCoeffD v₀ h₀ 1 ε γ) ^ 2 < 2 * (robinNeumannCoeffC v₀ h₀ 1 ε γ) ^ 2) :
    let w := robinNeumannSimilarityW v₀ h₀ 1 ε γ; let s := robinNeumannSimilarityS γ
    IsProblemP1StarSolution ε (specialHeatTransfer h₀) (specialLatentHeat 1)
      (specialFixedFaceTemp v₀) (specialMeltingTemp w_m₀) w s ∧
    IntervalIntegrable (fun τ ↦
      (1 : ℝ) ^ 2 * (Real.exp (1 * parametricY0FromW 1 1 w τ) - 1) ^ 2 / (4 * 1 ^ 2) -
        1 * Real.exp (1 * parametricY0FromW 1 1 w τ) / (2 * parametricThetaFromW 1 1 w 0 τ))
      volume 1 2 ∧
    (∫ τ in (1 : ℝ)..2,
      ((1 : ℝ) ^ 2 * (Real.exp (1 * parametricY0FromW 1 1 w τ) - 1) ^ 2 / (4 * 1 ^ 2) -
        1 * Real.exp (1 * parametricY0FromW 1 1 w τ) / (2 * parametricThetaFromW 1 1 w 0 τ))) =
      Real.log (w 0 2 / w 0 1) ∧
    0 < 1 - 2 * 1 * partialSpace w 0 2 / (1 * w 0 2) := by
  have hv₀_pos : 0 < v₀ := lt_of_le_of_lt (mul_nonneg hε hwm₀.le) hv₀
  have hC_pos := robinNeumannCoeffC_pos one_pos hh₀ hwm₀.le hε hγ htrans
  have hD_neg := robinNeumannCoeffD_neg zero_le_one hh₀ hv₀_pos hε hγ
  have hden_1 : partialSpace2 (robinNeumannSimilarityW v₀ h₀ 1 ε γ) 0 1 *
      robinNeumannSimilarityW v₀ h₀ 1 ε γ 0 1 -
      (partialSpace (robinNeumannSimilarityW v₀ h₀ 1 ε γ) 0 1) ^ 2 ≠ 0 := by
    obtain ⟨hw0, hwz0, hwzz0⟩ := robinNeumannSimilarityW_zero_vals v₀ h₀ 1 ε γ one_pos
    rw [hw0, hwz0, hwzz0, Real.sqrt_one, div_one, mul_one, mul_left_comm, ← sq]; linarith
  have hdom_all : ∀ τ ∈ Icc (1 : ℝ) 2, 0 < 1 - 1 * robinNeumannCoeffD v₀ h₀ 1 ε γ /
      (1 * robinNeumannCoeffC v₀ h₀ 1 ε γ * Real.sqrt τ) := fun τ hτ ↦ by
    have := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos hτ.1)
    linarith [div_neg_of_neg_of_pos (by linarith : 1 * robinNeumannCoeffD v₀ h₀ 1 ε γ < 0)
      (by positivity : 0 < 1 * robinNeumannCoeffC v₀ h₀ 1 ε γ * Real.sqrt τ)]
  obtain ⟨_, hint⟩ := remark_3_4_shifted_P4Star_integral (σ := 1) (m := 1) (ε := ε) (L₀ := 1)
    (v₀ := v₀) (h₀ := h₀) (γ := γ) (t₀ := 1) (t := 2) one_ne_zero one_ne_zero hγ hε hh₀
    hC_pos.ne' one_pos (by norm_num) hden_1
  obtain ⟨hInt, hIntEq, _, _⟩ := hint hdom_all
  exact ⟨theorem_3_3_robinNeumann_similarity_solution hγ hε hh₀ htrans, hInt, hIntEq,
    robinNeumannSimilarityW_one_add_mul_coleHopf_pos one_pos one_pos one_pos hh₀ hwm₀ hε hv₀ hγ
      (by norm_num : (0 : ℝ) < 2) htrans le_rfl (by rw [robinNeumannSimilarityS_apply]; positivity)⟩

private theorem rn_nonvacuous_eps0 :
    (∃! p : ℝ × ℝ × ℝ, 0 < p.2.2 ∧
      IsRobinNeumannSimilarityODESolution 0 1 4 (1 / 4) 10 (similarityFuncT p.1 p.2.1) p.2.2 ∧
      IsProblemP1StarSolution 0 (specialHeatTransfer (1 / 4)) (specialLatentHeat 1)
        (specialFixedFaceTemp 4) (specialMeltingTemp 10)
        (robinNeumannSimilarityW 4 (1 / 4) 1 0 p.2.2) (robinNeumannSimilarityS p.2.2)) ∧
    ∃ γ₀ : ℝ, let w₀ := robinNeumannSimilarityW 4 (1 / 4) 1 0 γ₀
      0 < γ₀ ∧ γ₀ < 1 / 4 ∧
      robinNeumannGammaG 4 (1 / 4) 1 γ₀ = robinNeumannGammaF 10 1 (1 / 4) 0 γ₀ ∧
      (robinNeumannCoeffD 4 (1 / 4) 1 0 γ₀) ^ 2 < 2 * (robinNeumannCoeffC 4 (1 / 4) 1 0 γ₀) ^ 2 ∧
      IsProblemP1StarSolution 0 (specialHeatTransfer (1 / 4)) (specialLatentHeat 1)
        (specialFixedFaceTemp 4) (specialMeltingTemp 10) w₀ (robinNeumannSimilarityS γ₀) ∧
      IntervalIntegrable (fun τ ↦
        (1 : ℝ) ^ 2 * (Real.exp (1 * parametricY0FromW 1 1 w₀ τ) - 1) ^ 2 / (4 * 1 ^ 2) -
          1 * Real.exp (1 * parametricY0FromW 1 1 w₀ τ) /
            (2 * parametricThetaFromW 1 1 w₀ 0 τ)) volume 1 2 ∧
      (∫ τ in (1 : ℝ)..2, ((1 : ℝ) ^ 2 * (Real.exp (1 * parametricY0FromW 1 1 w₀ τ) - 1) ^ 2 /
        (4 * 1 ^ 2) - 1 * Real.exp (1 * parametricY0FromW 1 1 w₀ τ) /
          (2 * parametricThetaFromW 1 1 w₀ 0 τ))) = Real.log (w₀ 0 2 / w₀ 0 1) ∧
      0 < 1 - 2 * 1 * partialSpace w₀ 0 2 / (1 * w₀ 0 2) := by
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := hpi_pos.ne'
  have heu0 := theorem_3_3_existsUnique_robinNeumann_similarity (L₀ := 1) (h₀ := 1 / 4)
    (v₀ := 4) (w_m₀ := 10) (ε := 0) one_pos (by norm_num) (by norm_num) le_rfl (by norm_num)
  obtain ⟨γ₀, ⟨hγ₀_pos, htrans₀⟩, _⟩ := existsUnique_robinNeumann_gamma (L₀ := 1) (h₀ := 1 / 4)
    (v₀ := 4) (w_m₀ := 10) (ε := 0) one_pos (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hγ₀_cut :=
    robinNeumann_gamma_lt_cutoff one_pos (by norm_num) (by norm_num) le_rfl hγ₀_pos htrans₀
  have h_erf_lb : 15 / 32 ≤ Real.sqrt Real.pi * erf (1 / 4) := by
    have h1 := sqrt_pi_mul_erf_ge (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
    linarith [Real.add_one_le_exp (-((1 / 4 : ℝ) ^ 2))]
  have hγ₀_lt : γ₀ < 1 / 4 := by
    have hG0 : robinNeumannGammaG 4 (1 / 4) 1 (1 / 4) ≤ 7 / 4 := by
      rw [robinNeumannGammaG_apply]
      have : Real.exp (-((1 / 4 : ℝ) ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num); nlinarith
    have hF0 : 75 / 16 ≤ robinNeumannGammaF 10 1 (1 / 4) 0 (1 / 4) := by
      rw [robinNeumannGammaF_apply]; nlinarith
    by_contra hle; push Not at hle
    have := (strictAntiOn_robinNeumannGammaDiff (v₀ := 4) (w_m₀ := 10)
      one_pos (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) le_rfl).antitoneOn
      ⟨by norm_num, (by norm_num : (1 / 4 : ℝ) ≤ 2 * 4 * (1 / 4) / 1)⟩ ⟨hγ₀_pos.le, hγ₀_cut.le⟩ hle
    linarith [sub_eq_zero.mpr htrans₀]
  have h2CD₀ : (robinNeumannCoeffD 4 (1 / 4) 1 0 γ₀) ^ 2 <
      2 * (robinNeumannCoeffC 4 (1 / 4) 1 0 γ₀) ^ 2 := by
    have hpi_erf₀_pos : 0 < Real.sqrt Real.pi * erf γ₀ := mul_pos hpi_pos (erf_pos hγ₀_pos)
    have hD₀_eq : robinNeumannCoeffD 4 (1 / 4) 1 0 γ₀ = -2 := by
      rw [robinNeumannCoeffD_apply]; field_simp [hpi_ne, (erf_pos hγ₀_pos).ne']; ring
    have hpi_erf₀_ub : Real.sqrt Real.pi * erf γ₀ < 1 / 2 := by
      linarith [sqrt_pi_mul_erf_le hγ₀_pos]
    have hC₀_gt : 7 / 2 < robinNeumannCoeffC 4 (1 / 4) 1 0 γ₀ := by
      rw [robinNeumannCoeffC_apply, show Real.sqrt Real.pi * erf γ₀ + 2 * (1 / 4) * 0 =
        Real.sqrt Real.pi * erf γ₀ by ring, lt_div_iff₀ hpi_erf₀_pos]; nlinarith
    rw [hD₀_eq]; nlinarith
  obtain ⟨hp1_0, hInt0, hIntEq0, hdom0⟩ := rn_nonvacuous_bundle (h₀ := 1 / 4) (v₀ := 4)
    (w_m₀ := 10) (ε := 0) (γ := γ₀) (by norm_num) (by norm_num) le_rfl (by norm_num) hγ₀_pos
    htrans₀ h2CD₀
  exact ⟨heu0, γ₀, hγ₀_pos, hγ₀_lt, htrans₀, h2CD₀, hp1_0, hInt0, hIntEq0, hdom0⟩

private theorem rn_nonvacuous_eps1 :
    (∃! p : ℝ × ℝ × ℝ, 0 < p.2.2 ∧
      IsRobinNeumannSimilarityODESolution 1 1 4 10 3 (similarityFuncT p.1 p.2.1) p.2.2 ∧
      IsProblemP1StarSolution 1 (specialHeatTransfer 10) (specialLatentHeat 1)
        (specialFixedFaceTemp 4) (specialMeltingTemp 3)
        (robinNeumannSimilarityW 4 10 1 1 p.2.2) (robinNeumannSimilarityS p.2.2)) ∧
    ∃ γ₁ : ℝ, let w₁ := robinNeumannSimilarityW 4 10 1 1 γ₁
      0 < γ₁ ∧ γ₁ < 1 / 2 ∧
      robinNeumannGammaG 4 10 1 γ₁ = robinNeumannGammaF 3 1 10 1 γ₁ ∧
      (robinNeumannCoeffD 4 10 1 1 γ₁) ^ 2 < 2 * (robinNeumannCoeffC 4 10 1 1 γ₁) ^ 2 ∧
      IsProblemP1StarSolution 1 (specialHeatTransfer 10) (specialLatentHeat 1)
        (specialFixedFaceTemp 4) (specialMeltingTemp 3) w₁ (robinNeumannSimilarityS γ₁) ∧
      IntervalIntegrable (fun τ ↦
        (1 : ℝ) ^ 2 * (Real.exp (1 * parametricY0FromW 1 1 w₁ τ) - 1) ^ 2 / (4 * 1 ^ 2) -
          1 * Real.exp (1 * parametricY0FromW 1 1 w₁ τ) /
            (2 * parametricThetaFromW 1 1 w₁ 0 τ)) volume 1 2 ∧
      (∫ τ in (1 : ℝ)..2, ((1 : ℝ) ^ 2 * (Real.exp (1 * parametricY0FromW 1 1 w₁ τ) - 1) ^ 2 /
        (4 * 1 ^ 2) - 1 * Real.exp (1 * parametricY0FromW 1 1 w₁ τ) /
          (2 * parametricThetaFromW 1 1 w₁ 0 τ))) = Real.log (w₁ 0 2 / w₁ 0 1) ∧
      0 < 1 - 2 * 1 * partialSpace w₁ 0 2 / (1 * w₁ 0 2) := by
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have heu1 := theorem_3_3_existsUnique_robinNeumann_similarity (L₀ := 1) (h₀ := 10)
    (v₀ := 4) (w_m₀ := 3) (ε := 1) one_pos (by norm_num) (by norm_num) zero_le_one (by norm_num)
  obtain ⟨γ₁, ⟨hγ₁_pos, htrans₁⟩, _⟩ := existsUnique_robinNeumann_gamma (L₀ := 1) (h₀ := 10)
    (v₀ := 4) (w_m₀ := 3) (ε := 1) one_pos (by norm_num) (by norm_num) zero_le_one (by norm_num)
  have hγ₁_cut :=
    robinNeumann_gamma_lt_cutoff one_pos (by norm_num) (by norm_num) zero_le_one hγ₁_pos htrans₁
  have hγ₁_lt : γ₁ < 1 / 2 := by
    have hG1 : robinNeumannGammaG 4 10 1 (1 / 2) ≤ 318 / 5 := by
      rw [robinNeumannGammaG_apply, show -((1 / 2 : ℝ) ^ 2) =
        -(1 / 4 : ℝ) by norm_num, Real.exp_neg]
      have : (Real.exp (1 / 4 : ℝ))⁻¹ ≤ (5 / 4 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 4 : ℝ)])
      nlinarith
    have hF1 : 65 ≤ robinNeumannGammaF 3 1 10 1 (1 / 2) := by
      rw [robinNeumannGammaF_apply]; have := erf_pos (by norm_num : (0 : ℝ) < 1 / 2); nlinarith
    by_contra hle; push Not at hle
    have := (strictAntiOn_robinNeumannGammaDiff (v₀ := 4) (w_m₀ := 3)
      one_pos (by norm_num : (0 : ℝ) < 10) (by norm_num) zero_le_one).antitoneOn
      ⟨by norm_num, (by norm_num : (1 / 2 : ℝ) ≤ 2 * 4 * 10 / 1)⟩ ⟨hγ₁_pos.le, hγ₁_cut.le⟩ hle
    linarith [sub_eq_zero.mpr htrans₁]
  have h2CD₁ : (robinNeumannCoeffD 4 10 1 1 γ₁) ^ 2 < 2 * (robinNeumannCoeffC 4 10 1 1 γ₁) ^ 2 := by
    have hpi_erf₁_ub := sqrt_pi_mul_erf_le hγ₁_pos
    have hden₁_lb : 20 < Real.sqrt Real.pi * erf γ₁ + 2 * 10 * 1 := by
      have := mul_pos hpi_pos (erf_pos hγ₁_pos); linarith
    have hC₁_gt : 53 / 14 < robinNeumannCoeffC 4 10 1 1 γ₁ := by
      rw [robinNeumannCoeffC_apply, lt_div_iff₀ (by linarith)]; nlinarith
    have hD₁_abs : |robinNeumannCoeffD 4 10 1 1 γ₁| < 9 / 2 := by
      rw [robinNeumannCoeffD_apply, abs_div, abs_neg]
      have : 0 < 2 * 1 * γ₁ * 10 * 1 + 2 * 10 * 4 * Real.sqrt Real.pi * erf γ₁ := by
        have := erf_pos hγ₁_pos; positivity
      rw [abs_of_pos this, abs_of_pos (by linarith), div_lt_iff₀ (by linarith)]; linarith
    have := sq_lt_sq' (by linarith [(abs_lt.mp hD₁_abs).1]) (abs_lt.mp hD₁_abs).2; nlinarith
  obtain ⟨hp1_1, hInt1, hIntEq1, hdom1⟩ := rn_nonvacuous_bundle (h₀ := 10) (v₀ := 4) (w_m₀ := 3)
    (ε := 1) (γ := γ₁) (by norm_num) (by norm_num) zero_le_one (by norm_num) hγ₁_pos htrans₁ h2CD₁
  exact ⟨heu1, γ₁, hγ₁_pos, hγ₁_lt, htrans₁, h2CD₁, hp1_1, hInt1, hIntEq1, hdom1⟩

/-- Unconditional non-vacuity witnesses for Theorem 3.3 and Remark 3.4 covering both `ε = 0`
(Neumann: `h₀ = 1/4, v₀ = 4, w_m₀ = 10, L₀ = 1, σ = 1, m = 1`) and `ε = 1` (Robin:
`h₀ = 10, v₀ = 4, w_m₀ = 3, L₀ = 1, σ = 1, m = 1`). -/
theorem theorem_3_3_and_remark_3_4_nonvacuous :
    ((∃! p : ℝ × ℝ × ℝ, 0 < p.2.2 ∧
        IsRobinNeumannSimilarityODESolution 0 1 4 (1 / 4) 10 (similarityFuncT p.1 p.2.1) p.2.2 ∧
        IsProblemP1StarSolution 0 (specialHeatTransfer (1 / 4)) (specialLatentHeat 1)
          (specialFixedFaceTemp 4) (specialMeltingTemp 10)
          (robinNeumannSimilarityW 4 (1 / 4) 1 0 p.2.2) (robinNeumannSimilarityS p.2.2)) ∧
      ∃ γ₀ : ℝ, let w₀ := robinNeumannSimilarityW 4 (1 / 4) 1 0 γ₀
        0 < γ₀ ∧ γ₀ < 1 / 4 ∧
        robinNeumannGammaG 4 (1 / 4) 1 γ₀ = robinNeumannGammaF 10 1 (1 / 4) 0 γ₀ ∧
        (robinNeumannCoeffD 4 (1 / 4) 1 0 γ₀) ^ 2 < 2 * (robinNeumannCoeffC 4 (1 / 4) 1 0 γ₀) ^ 2 ∧
        IsProblemP1StarSolution 0 (specialHeatTransfer (1 / 4)) (specialLatentHeat 1)
          (specialFixedFaceTemp 4) (specialMeltingTemp 10) w₀ (robinNeumannSimilarityS γ₀) ∧
        IntervalIntegrable (fun τ ↦
          (1 : ℝ) ^ 2 * (Real.exp (1 * parametricY0FromW 1 1 w₀ τ) - 1) ^ 2 / (4 * 1 ^ 2) -
            1 * Real.exp (1 * parametricY0FromW 1 1 w₀ τ) /
              (2 * parametricThetaFromW 1 1 w₀ 0 τ)) volume 1 2 ∧
        (∫ τ in (1 : ℝ)..2, ((1 : ℝ) ^ 2 * (Real.exp (1 * parametricY0FromW 1 1 w₀ τ) - 1) ^ 2 /
          (4 * 1 ^ 2) - 1 * Real.exp (1 * parametricY0FromW 1 1 w₀ τ) /
            (2 * parametricThetaFromW 1 1 w₀ 0 τ))) = Real.log (w₀ 0 2 / w₀ 0 1) ∧
        0 < 1 - 2 * 1 * partialSpace w₀ 0 2 / (1 * w₀ 0 2)) ∧
    ((∃! p : ℝ × ℝ × ℝ, 0 < p.2.2 ∧
        IsRobinNeumannSimilarityODESolution 1 1 4 10 3 (similarityFuncT p.1 p.2.1) p.2.2 ∧
        IsProblemP1StarSolution 1 (specialHeatTransfer 10) (specialLatentHeat 1)
          (specialFixedFaceTemp 4) (specialMeltingTemp 3)
          (robinNeumannSimilarityW 4 10 1 1 p.2.2) (robinNeumannSimilarityS p.2.2)) ∧
      ∃ γ₁ : ℝ, let w₁ := robinNeumannSimilarityW 4 10 1 1 γ₁
        0 < γ₁ ∧ γ₁ < 1 / 2 ∧
        robinNeumannGammaG 4 10 1 γ₁ = robinNeumannGammaF 3 1 10 1 γ₁ ∧
        (robinNeumannCoeffD 4 10 1 1 γ₁) ^ 2 < 2 * (robinNeumannCoeffC 4 10 1 1 γ₁) ^ 2 ∧
        IsProblemP1StarSolution 1 (specialHeatTransfer 10) (specialLatentHeat 1)
          (specialFixedFaceTemp 4) (specialMeltingTemp 3) w₁ (robinNeumannSimilarityS γ₁) ∧
        IntervalIntegrable (fun τ ↦
          (1 : ℝ) ^ 2 * (Real.exp (1 * parametricY0FromW 1 1 w₁ τ) - 1) ^ 2 / (4 * 1 ^ 2) -
            1 * Real.exp (1 * parametricY0FromW 1 1 w₁ τ) /
              (2 * parametricThetaFromW 1 1 w₁ 0 τ)) volume 1 2 ∧
        (∫ τ in (1 : ℝ)..2, ((1 : ℝ) ^ 2 * (Real.exp (1 * parametricY0FromW 1 1 w₁ τ) - 1) ^ 2 /
          (4 * 1 ^ 2) - 1 * Real.exp (1 * parametricY0FromW 1 1 w₁ τ) /
            (2 * parametricThetaFromW 1 1 w₁ 0 τ))) = Real.log (w₁ 0 2 / w₁ 0 1) ∧
        0 < 1 - 2 * 1 * partialSpace w₁ 0 2 / (1 * w₁ 0 2)) :=
  ⟨rn_nonvacuous_eps0, rn_nonvacuous_eps1⟩

end Papers.arxiv_2501_08746

end
