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

public import Papers.arxiv_2501_08746.SimilarityRobinNonvacuous
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field

/-!
# Section 3 (Part 2c): Remark 3.2 Disproof and Inhabited Witnesses (`arXiv:2501.08746v1`)

Formalizes the disproof of Remark 3.2 (`main.tex:785-789`) and its unconditional
inhabited-hypothesis witnesses under standard Lean axioms on top of `SimilarityRobinNonvacuous`:
1. `remark_3_4_not_isProblemP4StarSolution`: `w_m(0) = 0` vs. `h(t) * v(t) > 0`, refuting
   `IsProblemP4StarCore`, `IsProblemP4StarSolution`, and `IsProblemP4StarPrintedSolution`, plus
   the `O(τ⁻¹)` non-integrability of the `(13d)^*` boundary integrand.
2. `remark_3_4_hypotheses_inhabited`: unconditional inhabited-hypothesis witnesses for both
   `ε = 0` and `ε = 1`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real TauCeti.Real
open scoped Topology Interval

namespace Papers.arxiv_2501_08746

private theorem rn_nonintegrable_mul_inv {k t : ℝ} (hk : 0 < k) (ht : 0 < t) {g : ℝ → ℝ}
    (hg : ∀ τ, 0 < τ → g τ = k * τ⁻¹) : ¬ IntervalIntegrable g volume 0 t := fun hint ↦ by
  have hint_k : IntervalIntegrable (fun τ ↦ k * τ⁻¹) volume 0 t :=
    hint.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (Filter.Eventually.of_forall fun τ hτ ↦ hg τ (by rw [uIoc_of_le ht.le] at hτ; exact hτ.1)))
  have hint_inv : IntervalIntegrable (fun τ : ℝ ↦ τ⁻¹) volume 0 t := by
    simpa [hk.ne'] using hint_k.const_mul k⁻¹
  rcases intervalIntegrable_inv_iff.mp hint_inv with h0 | hmem
  · exact ht.ne h0
  · exact hmem left_mem_uIcc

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

/-- Formal disproof of Remark 3.4 (`main.tex:785-789`): under the standing hypotheses of
Theorem 3.3 and `(20)` with `σ > 0` and `m > 0`, `w_m(0) = 0` whereas `h(t) v(t) = 2 h₀ v₀ > 0`,
so `(P_4^*)` (`IsProblemP4StarCore`, `IsProblemP4StarSolution`, and
`IsProblemP4StarPrintedSolution`) has no solution for any `c₀`, `c₁`, `expArg`, `θ`, `Y₀`, `Y₁`.
Moreover, whenever `γ` solves `(30)` and `θ` matches `(19)` along `z = 0`, the `(13d)^*`
boundary integrand scales as `(1 / 2) * τ⁻¹` (for `2 C^2 - D^2 ≠ 0`) or `(σ^2 / 4) * c * τ⁻¹`
(for `2 C^2 - D^2 = 0`), and is not `IntervalIntegrable` on `0..t` for any `t > 0`. -/
theorem remark_3_4_not_isProblemP4StarSolution
    {σ m ε L₀ v₀ h₀ w_m₀ γ : ℝ} (hσ : 0 < σ) (hm : 0 < m) (hL₀ : 0 < L₀)
    (hh₀ : 0 < h₀) (hwm₀ : 0 ≤ w_m₀) (hε : 0 ≤ ε) (hv₀ : ε * w_m₀ < v₀) (hγ : 0 < γ) :
    let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ
    let Y₀ := parametricY0FromW σ m w
    let L := specialLatentHeat L₀
    let h := specialHeatTransfer h₀
    let v := specialFixedFaceTemp v₀
    let w_m := specialMeltingTemp w_m₀
    let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ
    let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
    let c := D ^ 2 / (σ ^ 2 * C ^ 2)
    w_m 0 = 0 ∧
      (∀ t, 0 < t → 0 < h t * v t) ∧
      (∀ c₀ c₁ expArg θ Y₀' Y₁',
        ¬ IsProblemP4StarCore c₀ c₁ ε σ m h L v w_m expArg θ Y₀' Y₁') ∧
      (∀ θ Y₀' Y₁',
        ¬ IsProblemP4StarSolution ε σ m h L v w_m θ Y₀' Y₁' ∧
          ¬ IsProblemP4StarPrintedSolution ε σ m h L v w_m θ Y₀' Y₁') ∧
      (robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ →
        ∀ t, 0 < t → ∀ θ : ℝ → ℝ → ℝ,
          (∀ τ, 0 < τ → θ (Y₀ τ) τ = parametricThetaFromW σ m w 0 τ) →
          (2 * C ^ 2 - D ^ 2 ≠ 0 → ∀ τ, 0 < τ →
            σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
              σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ) = (1 / 2) * τ⁻¹) ∧
          (2 * C ^ 2 - D ^ 2 = 0 → ∀ τ, 0 < τ →
            θ (Y₀ τ) τ = 0 ∧
            σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
              σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ) = (σ ^ 2 / 4) * c * τ⁻¹) ∧
          ¬ IntervalIntegrable (fun τ ↦
            σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
              σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ)) volume 0 t) := by
  dsimp only
  have hv₀_pos : 0 < v₀ := lt_of_le_of_lt (mul_nonneg hε hwm₀) hv₀
  have hwm0 : specialMeltingTemp w_m₀ 0 = 0 := by simp [specialMeltingTemp_apply]
  have hhv_pos : ∀ t, 0 < t → 0 < specialHeatTransfer h₀ t * specialFixedFaceTemp v₀ t :=
    fun t ht ↦ by
      rw [specialHeatTransfer_apply, specialFixedFaceTemp_apply,
        show h₀ / Real.sqrt t * (2 * v₀ * Real.sqrt t) = 2 * h₀ * v₀ by
          field_simp [(Real.sqrt_pos.mpr ht).ne'] ]
      positivity
  have hnotcore : ∀ c₀ c₁ expArg θ Y₀' Y₁',
      ¬ IsProblemP4StarCore c₀ c₁ ε σ m (specialHeatTransfer h₀) (specialLatentHeat L₀)
        (specialFixedFaceTemp v₀) (specialMeltingTemp w_m₀) expArg θ Y₀' Y₁' := by
    intro c₀ c₁ expArg θ Y₀' Y₁' hcore
    rcases isProblemP4StarCore_iff.mp hcore with ⟨_, _, _, _, _, _, _, h13d, _⟩
    have h1 := (h13d 1 one_pos).2; rw [hwm0, mul_zero, zero_mul] at h1
    linarith [hhv_pos 1 one_pos]
  refine ⟨hwm0, hhv_pos, hnotcore, fun θ Y₀' Y₁' ↦
    ⟨fun hsol ↦ hnotcore 0 0 _ θ Y₀' Y₁' (isProblemP4StarSolution_iff.mp hsol),
     fun hpr ↦ hnotcore 0 0 _ θ Y₀' Y₁' (isProblemP4StarPrintedSolution_iff.mp hpr)⟩, ?_⟩
  intro htrans t ht θ hθ0
  set w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ; set Y₀ := parametricY0FromW σ m w
  set C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; set D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
  set c := D ^ 2 / (σ ^ 2 * C ^ 2)
  have hC_pos := robinNeumannCoeffC_pos hL₀ hh₀ hwm₀ hε hγ htrans
  have hD_neg := robinNeumannCoeffD_neg hL₀.le hh₀ hv₀_pos hε hγ
  have hdom_pos : ∀ τ, 0 < τ → 0 < 1 - m * D / (σ * C * Real.sqrt τ) := fun τ hτ ↦ by
    have := Real.sqrt_pos.mpr hτ
    have : m * D / (σ * C * Real.sqrt τ) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm hD_neg) (by positivity)
    linarith
  have h_ne : 2 * C ^ 2 - D ^ 2 ≠ 0 → ∀ τ, 0 < τ →
      σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
        σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ) = (1 / 2) * τ⁻¹ := fun hden τ hτ ↦ by
    have hden0 : partialSpace2 w 0 1 * w 0 1 - (partialSpace w 0 1) ^ 2 ≠ 0 := by
      obtain ⟨hw1, hwz1, hwzz1⟩ := robinNeumannSimilarityW_zero_vals v₀ h₀ L₀ ε γ one_pos
      dsimp only [w]; rw [hw1, hwz1, hwzz1, Real.sqrt_one, div_one]
      rw [show robinNeumannCoeffC v₀ h₀ L₀ ε γ *
          (2 * robinNeumannCoeffC v₀ h₀ L₀ ε γ * 1) -
          (robinNeumannCoeffD v₀ h₀ L₀ ε γ) ^ 2 = 2 * C ^ 2 - D ^ 2 by
        dsimp only [C, D]; ring]
      exact hden
    rw [hθ0 τ hτ]
    exact (remark_3_4_shifted_P4Star_integral (σ := σ) (m := m) (ε := ε) (L₀ := L₀)
      (v₀ := v₀) (h₀ := h₀) (γ := γ) (t₀ := τ) (t := τ)
      hσ.ne' hm.ne' hγ hε hh₀ hC_pos.ne' hτ le_rfl hden0).1 τ hτ (hdom_pos τ hτ)
  have h_eq : 2 * C ^ 2 - D ^ 2 = 0 → ∀ τ, 0 < τ →
      θ (Y₀ τ) τ = 0 ∧
      σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
        σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ) = (σ ^ 2 / 4) * c * τ⁻¹ :=
    fun hden τ hτ ↦ by
      have hrt : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
      have hsq : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt hτ.le
      have hθz : θ (Y₀ τ) τ = 0 := by
        obtain ⟨hw0, hwz0, hwzz0⟩ := robinNeumannSimilarityW_zero_vals v₀ h₀ L₀ ε γ hτ
        have hden0 : partialSpace2 w 0 τ * w 0 τ - (partialSpace w 0 τ) ^ 2 = 0 := by
          dsimp only [w]; rw [hw0, hwz0, hwzz0]
          calc C / Real.sqrt τ * (2 * C * Real.sqrt τ) - D ^ 2 = 2 * C ^ 2 - D ^ 2 := by
                field_simp [hrt]
            _ = 0 := hden
        rw [hθ0 τ hτ, parametricThetaFromW_apply, hden0, div_zero]
      have hexpY0 : Real.exp (m * Y₀ τ) = 1 - m * D / (σ * C * Real.sqrt τ) := by
        dsimp only [Y₀, w]; rw [robinNeumann_parametricY0_val hσ.ne' hm.ne' hC_pos.ne' hτ,
          ← mul_assoc, mul_one_div_cancel hm.ne', one_mul, Real.exp_log (hdom_pos τ hτ)]
      refine ⟨hθz, ?_⟩
      rw [hθz, mul_zero, div_zero, sub_zero, hexpY0]
      dsimp only [c]; field_simp [hσ.ne', hm.ne', hC_pos.ne', hrt, hτ.ne']; rw [hsq]; ring
  refine ⟨h_ne, h_eq, ?_⟩
  by_cases hden : 2 * C ^ 2 - D ^ 2 = 0
  · have hc_pos : 0 < c := div_pos (sq_pos_of_ne_zero hD_neg.ne)
      (mul_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hC_pos))
    exact rn_nonintegrable_mul_inv (by positivity : 0 < (σ ^ 2 / 4) * c) ht
      fun τ hτ ↦ (h_eq hden τ hτ).2
  · exact rn_nonintegrable_mul_inv (by norm_num) ht (h_ne hden)

private theorem rn_theta_witness_of_params
    {h₀ v₀ w_m₀ ε γ : ℝ} (hh₀ : 0 < h₀) (hwm₀ : 0 < w_m₀) (hε : 0 ≤ ε)
    (hv₀ : ε * w_m₀ < v₀) (hγ : 0 < γ)
    (htrans : robinNeumannGammaG v₀ h₀ 1 γ = robinNeumannGammaF w_m₀ 1 h₀ ε γ)
    (h2CD : (robinNeumannCoeffD v₀ h₀ 1 ε γ) ^ 2 < 2 * (robinNeumannCoeffC v₀ h₀ 1 ε γ) ^ 2)
    (hDC_lt : 1 * γ / w_m₀ < -robinNeumannCoeffD v₀ h₀ 1 ε γ / robinNeumannCoeffC v₀ h₀ 1 ε γ) :
    let w := robinNeumannSimilarityW v₀ h₀ 1 ε γ; let s := robinNeumannSimilarityS γ
    let Y₀ := parametricY0FromW 1 1 w; let Y₁ := parametricY1FromW 1 1 w s
    ∃ θ : ℝ → ℝ → ℝ,
      (∀ τ, 0 < τ → θ (Y₀ τ) τ = parametricThetaFromW 1 1 w 0 τ) ∧
      (∀ t, 0 < t → θ (Y₁ t) t = Real.exp (1 * Y₁ t) *
        (-(2 / 1) * (deriv (specialMeltingTemp w_m₀) t / specialMeltingTemp w_m₀ t) +
          (1 * (Real.exp (1 * Y₁ t) - 1) ^ 2 / (2 * 1 ^ 2)) *
            (1 - specialMeltingTemp w_m₀ t / specialLatentHeat 1 t))⁻¹) ∧
      (∃ (V : Set (ℝ × ℝ)) (ψ : ℝ → ℝ → ℝ),
        IsOpen V ∧ (Y₀ 2, (2 : ℝ)) ∈ V ∧ ψ (Y₀ 2) 2 = 0 ∧
        (∀ q ∈ V, parametricYFromW 1 1 w (ψ q.1 q.2) q.2 = q.1 ∧
          θ q.1 q.2 = parametricThetaFromW 1 1 w (ψ q.1 q.2) q.2 ∧ θ q.1 q.2 ≠ 0) ∧
        (∀ y τ, (y, τ) ∈ V → partialTime θ y τ =
          -partialSpace2 (fun η ξ ↦ (θ η ξ)⁻¹) y τ -
            1 * partialSpace (fun η ξ ↦ (θ η ξ)⁻¹) y τ + 1 * Real.exp (1 * y))) := by
  classical
  dsimp only
  set w := robinNeumannSimilarityW v₀ h₀ 1 ε γ; set s := robinNeumannSimilarityS γ
  set Y₀ := parametricY0FromW 1 1 w; set Y₁ := parametricY1FromW 1 1 w s
  set C := robinNeumannCoeffC v₀ h₀ 1 ε γ; set D := robinNeumannCoeffD v₀ h₀ 1 ε γ
  have hC_pos := robinNeumannCoeffC_pos one_pos hh₀ hwm₀.le hε hγ htrans
  obtain ⟨hw2, hwz2, hwzz2⟩ :=
    robinNeumannSimilarityW_zero_vals v₀ h₀ 1 ε γ (by norm_num : (0 : ℝ) < 2)
  have hw2_ne : w 0 2 ≠ 0 := by dsimp only [w]; rw [hw2]; positivity
  have hdom2 : 0 < 1 - 2 * 1 * partialSpace w 0 2 / (1 * w 0 2) :=
    robinNeumannSimilarityW_one_add_mul_coleHopf_pos one_pos one_pos one_pos hh₀ hwm₀ hε hv₀ hγ
      (by norm_num) htrans le_rfl (by rw [robinNeumannSimilarityS_apply]; positivity)
  have hden2 : partialSpace2 w 0 2 * w 0 2 - (partialSpace w 0 2) ^ 2 ≠ 0 := by
    dsimp only [w]; rw [hw2, hwz2, hwzz2]
    change C / Real.sqrt 2 * (2 * C * Real.sqrt 2) - D ^ 2 ≠ 0
    have h2 : C / Real.sqrt 2 * (2 * C * Real.sqrt 2) - D ^ 2 = 2 * C ^ 2 - D ^ 2 := by
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    rw [h2]; linarith
  obtain ⟨V₀, ψ, θ_loc, hV₀_open, hy2_V₀, hψ2, hψ_zero, hq_V₀, hpde_V₀⟩ :=
    remark_3_4_parametric_P4Star_pde_local_with_zero (σ := 1) (m := 1) (ε := ε) (L₀ := 1)
      (v₀ := v₀) (h₀ := h₀) (γ := γ) (z₀ := 0) (t₀ := 2) one_ne_zero one_ne_zero (by norm_num)
      hw2_ne hdom2 hden2
  have hY1_val : ∀ τ, 0 < τ →
      Y₁ τ = (1 / 1 : ℝ) * Real.log (1 + 1 * 1 * γ / (1 * w_m₀ * Real.sqrt τ)) :=
    fun τ hτ ↦ (remark_3_4_robinNeumann_parametric_P4Star (σ := 1) (m := 1) (ε := ε) (L₀ := 1)
      (v₀ := v₀) (h₀ := h₀) (w_m₀ := w_m₀) (γ := γ) (z := 0) (t := τ)
      one_pos one_pos one_pos hwm₀ hτ hγ hε hh₀ htrans).2.2.2
  let f₁ : ℝ × ℝ → ℝ :=
    fun q ↦ q.1 - (1 / 1 : ℝ) * Real.log (1 + 1 * 1 * γ / (1 * w_m₀ * Real.sqrt q.2))
  have hf₁_cont : ContinuousOn f₁ {q : ℝ × ℝ | (0 : ℝ) < q.2} :=
    continuousOn_fst.sub ((Real.continuousOn_log.comp (continuousOn_const.add
      (continuousOn_const.div ((continuous_sqrt.comp continuous_snd).continuousOn.const_mul
        (1 * w_m₀)) fun q hq ↦ mul_ne_zero (mul_ne_zero one_ne_zero hwm₀.ne')
          (Real.sqrt_pos.mpr hq).ne')) fun q hq ↦ mem_compl_singleton_iff.mpr
            (by dsimp; have := Real.sqrt_pos.mpr hq; positivity)).const_mul (1 / 1))
  let U₁ : Set (ℝ × ℝ) := {q : ℝ × ℝ | (0 : ℝ) < q.2} ∩ f₁ ⁻¹' {x | x ≠ 0}
  have hY_lt : ∀ τ, 0 < τ → Y₁ τ < Y₀ τ := fun τ hτ ↦ by
    have hrt := Real.sqrt_pos.mpr hτ
    have h0 := robinNeumann_parametricY0_val (σ := 1) (m := 1) (v₀ := v₀) (h₀ := h₀) (L₀ := 1)
      (ε := ε) (γ := γ) one_ne_zero one_ne_zero hC_pos.ne' hτ
    rw [hY1_val τ hτ]; dsimp only [Y₀]; rw [h0]; simp only [one_div, inv_one, one_mul]
    have hquot : γ / (w_m₀ * Real.sqrt τ) < -D / C * (Real.sqrt τ)⁻¹ := by
      convert div_lt_div_of_pos_right hDC_lt hrt using 1 <;>
        field_simp [hrt.ne', hwm₀.ne', hC_pos.ne']
    have harg_lt : 1 + γ / (w_m₀ * Real.sqrt τ) < 1 - D / (C * Real.sqrt τ) := by
      rw [show 1 - D / (C * Real.sqrt τ) = 1 + -D / C * (Real.sqrt τ)⁻¹ by
        field_simp [hrt.ne', hC_pos.ne']; ring]; linarith
    exact Real.log_lt_log (by positivity) harg_lt
  let V : Set (ℝ × ℝ) := V₀ ∩ U₁
  have hV_open : IsOpen V := hV₀_open.inter
    (hf₁_cont.isOpen_inter_preimage (isOpen_lt continuous_const continuous_snd) isOpen_ne)
  have hY2_U₁ : (Y₀ 2, (2 : ℝ)) ∈ U₁ := ⟨by norm_num, by
    change f₁ (Y₀ 2, 2) ≠ 0; dsimp only [f₁]
    rw [← hY1_val 2 (by norm_num)]
    exact sub_ne_zero.mpr (hY_lt 2 (by norm_num)).ne'⟩
  let θ : ℝ → ℝ → ℝ := fun η τ ↦ if (η, τ) ∈ V then θ_loc η τ
    else if η = Y₁ τ then parametricThetaFromW 1 1 w (s τ) τ else parametricThetaFromW 1 1 w 0 τ
  have hθ_V : ∀ q ∈ V, θ q.1 q.2 = θ_loc q.1 q.2 := fun q hq ↦ by
    dsimp only [θ]; exact ite_eq_left_iff.mpr fun h ↦ absurd hq h
  refine ⟨θ, fun τ hτ ↦ ?_, fun t ht ↦ ?_, V, ψ, hV_open,
    ⟨by dsimp only [Y₀, w]; rw [parametricY0FromW_apply]; exact hy2_V₀, hY2_U₁⟩,
    by dsimp only [Y₀, w]; rw [parametricY0FromW_apply]; exact hψ2, fun q hq ↦ ?_,
    fun y τ hV_mem ↦ ?_⟩
  · dsimp only [θ]; by_cases hmem : (Y₀ τ, τ) ∈ V
    · have hmem₀ : (parametricYFromW 1 1 w 0 τ, τ) ∈ V₀ := by
        have h1 := hmem.1; dsimp only [Y₀] at h1; rwa [parametricY0FromW_apply] at h1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
      dsimp only [Y₀]; rw [parametricY0FromW_apply, (hq_V₀ _ hmem₀).2.1]
      exact congrArg (fun ξ ↦ parametricThetaFromW 1 1 w ξ τ) (hψ_zero τ hmem₀)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem,
        ite_eq_right_iff.mpr fun h ↦ absurd h (hY_lt τ hτ).ne']
  · have hnot : (Y₁ t, t) ∉ V := fun hmem ↦ hmem.2.2 (by
      dsimp only [f₁]
      rw [← hY1_val t ht]
      exact sub_self _)
    dsimp only [θ]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact remark_3_4_parametric_P4Star_bc1 one_ne_zero one_ne_zero one_ne_zero hwm₀ ht hγ hε hh₀
      htrans (by positivity)
  · rcases hq_V₀ q hq.1 with ⟨h1, h2, h3⟩; rw [hθ_V q hq]; exact ⟨h1, h2, h3⟩
  · have hp := hpde_V₀ y τ hV_mem.1
    rw [partialTime_apply, partialSpace2_apply, partialSpace_apply] at hp
    have hev_t : (fun ξ ↦ θ y ξ) =ᶠ[𝓝 τ] fun ξ ↦ θ_loc y ξ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, (hV_open.preimage
        (continuous_const.prodMk continuous_id)).mem_nhds hV_mem, fun ξ hξ ↦ hθ_V (y, ξ) hξ⟩
    have hV_x : ∀ η₀, (η₀, τ) ∈ V → (fun η ↦ (θ η τ)⁻¹) =ᶠ[𝓝 η₀] fun η ↦ (θ_loc η τ)⁻¹ :=
      fun η₀ hη₀ ↦ Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, (hV_open.preimage
        (continuous_id.prodMk continuous_const)).mem_nhds hη₀,
        fun η hη ↦ congrArg Inv.inv (hθ_V (η, τ) hη)⟩
    have hev_dx : deriv (fun η ↦ (θ η τ)⁻¹) =ᶠ[𝓝 y] deriv (fun η ↦ (θ_loc η τ)⁻¹) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, (hV_open.preimage
        (continuous_id.prodMk continuous_const)).mem_nhds hV_mem,
        fun η₀ hη₀ ↦ (hV_x η₀ hη₀).deriv_eq⟩
    rw [partialTime_apply, hev_t.deriv_eq, partialSpace2_apply, hev_dx.deriv_eq,
      partialSpace_apply, (hV_x y hV_mem).deriv_eq]; exact hp

/-- Unconditional inhabited-hypothesis witnesses for Remark 3.4 covering both `ε = 0`
(Neumann: `h₀ = 1/4, v₀ = 4, w_m₀ = 10, L₀ = 1, σ = 1, m = 1`) and `ε = 1` (Robin:
`h₀ = 10, v₀ = 4, w_m₀ = 3, L₀ = 1, σ = 1, m = 1`), exhibiting Theorem 3.3 data,
`2 * C^2 - D^2 ≠ 0`, local `(13a)` / `(13c)` / `(16)`-matching `θ`, and the refutations of
`(P_4^*)`. -/
theorem remark_3_4_hypotheses_inhabited :
    (∃ (γ₀ : ℝ) (θ₀ : ℝ → ℝ → ℝ),
      let w₀ := robinNeumannSimilarityW 4 (1 / 4) 1 0 γ₀; let s₀ := robinNeumannSimilarityS γ₀
      let Y₀ := parametricY0FromW 1 1 w₀; let Y₁ := parametricY1FromW 1 1 w₀ s₀
      0 < γ₀ ∧ γ₀ < 1 / 4 ∧
      robinNeumannGammaG 4 (1 / 4) 1 γ₀ = robinNeumannGammaF 10 1 (1 / 4) 0 γ₀ ∧
      2 * (robinNeumannCoeffC 4 (1 / 4) 1 0 γ₀) ^ 2 -
        (robinNeumannCoeffD 4 (1 / 4) 1 0 γ₀) ^ 2 ≠ 0 ∧
      IsProblemP1StarSolution 0 (specialHeatTransfer (1 / 4)) (specialLatentHeat 1)
        (specialFixedFaceTemp 4) (specialMeltingTemp 10) w₀ s₀ ∧
      (∀ τ, 0 < τ → θ₀ (Y₀ τ) τ = parametricThetaFromW 1 1 w₀ 0 τ) ∧
      (∀ t, 0 < t → θ₀ (Y₁ t) t = Real.exp (1 * Y₁ t) *
        (-(2 / 1) * (deriv (specialMeltingTemp 10) t / specialMeltingTemp 10 t) +
          (1 * (Real.exp (1 * Y₁ t) - 1) ^ 2 / (2 * 1 ^ 2)) *
            (1 - specialMeltingTemp 10 t / specialLatentHeat 1 t))⁻¹) ∧
      (∃ (V : Set (ℝ × ℝ)) (ψ : ℝ → ℝ → ℝ), IsOpen V ∧ (Y₀ 2, (2 : ℝ)) ∈ V ∧ ψ (Y₀ 2) 2 = 0 ∧
        (∀ q ∈ V, parametricYFromW 1 1 w₀ (ψ q.1 q.2) q.2 = q.1 ∧
          θ₀ q.1 q.2 = parametricThetaFromW 1 1 w₀ (ψ q.1 q.2) q.2 ∧ θ₀ q.1 q.2 ≠ 0) ∧
        (∀ y τ, (y, τ) ∈ V → partialTime θ₀ y τ = -partialSpace2 (fun η ξ ↦ (θ₀ η ξ)⁻¹) y τ -
          1 * partialSpace (fun η ξ ↦ (θ₀ η ξ)⁻¹) y τ + 1 * Real.exp (1 * y))) ∧
      specialMeltingTemp 10 0 = 0 ∧
      (∀ c₀ c₁ expArg, ¬ IsProblemP4StarCore c₀ c₁ 0 1 1 (specialHeatTransfer (1 / 4))
        (specialLatentHeat 1) (specialFixedFaceTemp 4) (specialMeltingTemp 10)
        expArg θ₀ Y₀ Y₁) ∧
      (¬ IsProblemP4StarSolution 0 1 1 (specialHeatTransfer (1 / 4)) (specialLatentHeat 1)
          (specialFixedFaceTemp 4) (specialMeltingTemp 10) θ₀ Y₀ Y₁ ∧
        ¬ IsProblemP4StarPrintedSolution 0 1 1 (specialHeatTransfer (1 / 4)) (specialLatentHeat 1)
          (specialFixedFaceTemp 4) (specialMeltingTemp 10) θ₀ Y₀ Y₁) ∧
      (∀ t, 0 < t → ¬ IntervalIntegrable (fun τ ↦ (1 : ℝ) ^ 2 * (Real.exp (1 * Y₀ τ) - 1) ^ 2 /
        (4 * 1 ^ 2) - 1 * Real.exp (1 * Y₀ τ) / (2 * θ₀ (Y₀ τ) τ)) volume 0 t)) ∧
    (∃ (γ₁ : ℝ) (θ₁ : ℝ → ℝ → ℝ),
      let w₁ := robinNeumannSimilarityW 4 10 1 1 γ₁; let s₁ := robinNeumannSimilarityS γ₁
      let Y₀ := parametricY0FromW 1 1 w₁; let Y₁ := parametricY1FromW 1 1 w₁ s₁
      0 < γ₁ ∧ γ₁ < 1 / 2 ∧
      robinNeumannGammaG 4 10 1 γ₁ = robinNeumannGammaF 3 1 10 1 γ₁ ∧
      2 * (robinNeumannCoeffC 4 10 1 1 γ₁) ^ 2 -
        (robinNeumannCoeffD 4 10 1 1 γ₁) ^ 2 ≠ 0 ∧
      IsProblemP1StarSolution 1 (specialHeatTransfer 10) (specialLatentHeat 1)
        (specialFixedFaceTemp 4) (specialMeltingTemp 3) w₁ s₁ ∧
      (∀ τ, 0 < τ → θ₁ (Y₀ τ) τ = parametricThetaFromW 1 1 w₁ 0 τ) ∧
      (∀ t, 0 < t → θ₁ (Y₁ t) t = Real.exp (1 * Y₁ t) *
        (-(2 / 1) * (deriv (specialMeltingTemp 3) t / specialMeltingTemp 3 t) +
          (1 * (Real.exp (1 * Y₁ t) - 1) ^ 2 / (2 * 1 ^ 2)) *
            (1 - specialMeltingTemp 3 t / specialLatentHeat 1 t))⁻¹) ∧
      (∃ (V : Set (ℝ × ℝ)) (ψ : ℝ → ℝ → ℝ), IsOpen V ∧ (Y₀ 2, (2 : ℝ)) ∈ V ∧ ψ (Y₀ 2) 2 = 0 ∧
        (∀ q ∈ V, parametricYFromW 1 1 w₁ (ψ q.1 q.2) q.2 = q.1 ∧
          θ₁ q.1 q.2 = parametricThetaFromW 1 1 w₁ (ψ q.1 q.2) q.2 ∧ θ₁ q.1 q.2 ≠ 0) ∧
        (∀ y τ, (y, τ) ∈ V → partialTime θ₁ y τ = -partialSpace2 (fun η ξ ↦ (θ₁ η ξ)⁻¹) y τ -
          1 * partialSpace (fun η ξ ↦ (θ₁ η ξ)⁻¹) y τ + 1 * Real.exp (1 * y))) ∧
      specialMeltingTemp 3 0 = 0 ∧
      (∀ c₀ c₁ expArg, ¬ IsProblemP4StarCore c₀ c₁ 1 1 1 (specialHeatTransfer 10)
        (specialLatentHeat 1) (specialFixedFaceTemp 4) (specialMeltingTemp 3)
        expArg θ₁ Y₀ Y₁) ∧
      (¬ IsProblemP4StarSolution 1 1 1 (specialHeatTransfer 10) (specialLatentHeat 1)
          (specialFixedFaceTemp 4) (specialMeltingTemp 3) θ₁ Y₀ Y₁ ∧
        ¬ IsProblemP4StarPrintedSolution 1 1 1 (specialHeatTransfer 10) (specialLatentHeat 1)
          (specialFixedFaceTemp 4) (specialMeltingTemp 3) θ₁ Y₀ Y₁) ∧
      (∀ t, 0 < t → ¬ IntervalIntegrable (fun τ ↦ (1 : ℝ) ^ 2 * (Real.exp (1 * Y₀ τ) - 1) ^ 2 /
        (4 * 1 ^ 2) - 1 * Real.exp (1 * Y₀ τ) / (2 * θ₁ (Y₀ τ) τ)) volume 0 t)) := by
  obtain ⟨⟨_, γ₀, hγ₀_pos, hγ₀_lt, htrans₀, h2CD₀, hp1_0, _⟩,
      ⟨_, γ₁, hγ₁_pos, hγ₁_lt, htrans₁, h2CD₁, hp1_1, _⟩⟩ := theorem_3_3_and_remark_3_4_nonvacuous
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hDC₀ : 1 * γ₀ / 10 <
      -robinNeumannCoeffD 4 (1 / 4) 1 0 γ₀ / robinNeumannCoeffC 4 (1 / 4) 1 0 γ₀ := by
    have hpi_erf₀_pos : 0 < Real.sqrt Real.pi * erf γ₀ := mul_pos hpi_pos (erf_pos hγ₀_pos)
    have htr₀' : (2 - γ₀) * Real.exp (-γ₀ ^ 2) = (10 + γ₀ ^ 2) * (Real.sqrt Real.pi * erf γ₀) := by
      rw [robinNeumannGammaG_apply, robinNeumannGammaF_apply] at htrans₀; linarith
    have h_ratio : -robinNeumannCoeffD 4 (1 / 4) 1 0 γ₀ /
        robinNeumannCoeffC 4 (1 / 4) 1 0 γ₀ = 2 * Real.exp (-γ₀ ^ 2) / (10 + γ₀ ^ 2) := by
      rw [robinNeumannCoeffD_apply, robinNeumannCoeffC_apply, ← neg_div, neg_neg,
        div_div_div_cancel_right₀ (by linarith [hpi_erf₀_pos]),
        show 2 * 1 * γ₀ * (1 / 4) * 0 + 2 * (1 / 4) * 4 * Real.sqrt Real.pi * erf γ₀ =
          2 * (Real.sqrt Real.pi * erf γ₀) by ring,
        show 2 * (1 / 4 : ℝ) * 4 - 1 * γ₀ = 2 - γ₀ by ring,
        div_eq_div_iff (by linarith) (by positivity)]; linarith
    have hexp_lb : 15 / 16 ≤ Real.exp (-γ₀ ^ 2) := by
      have : γ₀ ^ 2 ≤ 1 / 16 := by nlinarith
      linarith [Real.add_one_le_exp (-γ₀ ^ 2)]
    have h10 : 10 + γ₀ ^ 2 ≤ (161 : ℝ) / 16 := by nlinarith
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2 * (15 / 16)) (by positivity) h10,
      div_le_div_of_nonneg_right (by linarith : 2 * (15 / 16 : ℝ) ≤ 2 * Real.exp (-γ₀ ^ 2))
        (by positivity : (0 : ℝ) ≤ 10 + γ₀ ^ 2)]
  have hDC₁ : 1 * γ₁ / 3 < -robinNeumannCoeffD 4 10 1 1 γ₁ / robinNeumannCoeffC 4 10 1 1 γ₁ := by
    have : (3 / 2 : ℝ) * γ₁ ≤ Real.sqrt Real.pi * erf γ₁ := by
      nlinarith [sqrt_pi_mul_erf_ge hγ₁_pos hγ₁_lt.le, Real.add_one_le_exp (-((1 / 2 : ℝ) ^ 2))]
    have hden₁ : 0 < Real.sqrt Real.pi * erf γ₁ + 2 * 10 * 1 := by
      have := erf_pos hγ₁_pos; positivity
    have h_ratio : -robinNeumannCoeffD 4 10 1 1 γ₁ / robinNeumannCoeffC 4 10 1 1 γ₁ =
        (20 * γ₁ + 80 * (Real.sqrt Real.pi * erf γ₁)) / (80 - γ₁) := by
      rw [robinNeumannCoeffD_apply, robinNeumannCoeffC_apply, ← neg_div, neg_neg,
        div_div_div_cancel_right₀ hden₁.ne']; ring_nf
    rw [h_ratio, lt_div_iff₀ (by linarith)]; nlinarith
  obtain ⟨θ₀, hθ0_0, hbc1_0, hpde_0⟩ := rn_theta_witness_of_params (h₀ := 1 / 4) (v₀ := 4)
    (w_m₀ := 10) (ε := 0) (γ := γ₀) (by norm_num) (by norm_num) le_rfl (by norm_num) hγ₀_pos
    htrans₀ h2CD₀ hDC₀
  obtain ⟨θ₁, hθ0_1, hbc1_1, hpde_1⟩ := rn_theta_witness_of_params (h₀ := 10) (v₀ := 4) (w_m₀ := 3)
    (ε := 1) (γ := γ₁) (by norm_num) (by norm_num) zero_le_one (by norm_num) hγ₁_pos htrans₁ h2CD₁
    hDC₁
  obtain ⟨hwm0_0, _, hcore_0, hp4_0, hnonint_0⟩ := remark_3_4_not_isProblemP4StarSolution (σ := 1)
    (m := 1) (ε := 0) (L₀ := 1) (v₀ := 4) (h₀ := 1 / 4) (w_m₀ := 10) (γ := γ₀) one_pos one_pos
    one_pos (by norm_num) (by norm_num) le_rfl (by norm_num) hγ₀_pos
  obtain ⟨hwm0_1, _, hcore_1, hp4_1, hnonint_1⟩ := remark_3_4_not_isProblemP4StarSolution (σ := 1)
    (m := 1) (ε := 1) (L₀ := 1) (v₀ := 4) (h₀ := 10) (w_m₀ := 3) (γ := γ₁) one_pos one_pos
    one_pos (by norm_num) (by norm_num) zero_le_one (by norm_num) hγ₁_pos
  exact ⟨⟨γ₀, θ₀, hγ₀_pos, hγ₀_lt, htrans₀, by linarith, hp1_0, hθ0_0, hbc1_0, hpde_0, hwm0_0,
      fun c₀ c₁ expArg ↦ hcore_0 c₀ c₁ expArg θ₀ _ _, hp4_0 θ₀ _ _,
      fun t ht ↦ (hnonint_0 htrans₀ t ht θ₀ hθ0_0).2.2⟩,
    ⟨γ₁, θ₁, hγ₁_pos, hγ₁_lt, htrans₁, by linarith, hp1_1, hθ0_1, hbc1_1, hpde_1, hwm0_1,
      fun c₀ c₁ expArg ↦ hcore_1 c₀ c₁ expArg θ₁ _ _, hp4_1 θ₁ _ _,
      fun t ht ↦ (hnonint_1 htrans₁ t ht θ₁ hθ0_1).2.2⟩⟩

end Papers.arxiv_2501_08746

end
