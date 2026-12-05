module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyao Lyu, Huan Lei, "A stochastic
   branching particle method for solving non-conservative reaction-diffusion equations",
   arXiv:2510.27615 (v3), https://arxiv.org/abs/2510.27615. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27615.FractionalSobolevEmbeddings

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Agmon Evaluation Embeddings and Trigonometric Multiplication Structure Constants

This module builds on `Papers.«arxiv-2510.27615».FractionalSobolevEmbeddings` to establish:
1. Agmon/Sobolev $C^0$, $C^1$, and higher-order regularity embeddings (`fracSobolevEval`,
   `agmonConst`, `abs_fracSobolevEval_le`, `torusContDiff_fracSobolevEval_of_nat`,
   `torusGrad_fracSobolevEval`, `sum_sq_torusGrad_fracSobolevEval_le`, and
   `torusLaplacian_fracSobolevEval`) together with duality pairing integral identities.
2. Trigonometric triple-product structure constants (`mulCoeff1D`, `box1D`, `mulCoeff`,
   `modeBox`, `sum_abs_mulCoeff_le`, `realTrigProd_mul_eq_sum`, and
   `torusModeWeight_le_of_mem_modeBox`) used to build $H^\sigma$ multiplier operators, proved in
   standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.27615».fracSobolevEval`, `Papers.«arxiv-2510.27615».agmonConst`,
  `Papers.«arxiv-2510.27615».abs_fracSobolevEval_le`, and
  `Papers.«arxiv-2510.27615».sum_sq_torusGrad_fracSobolevEval_le`: Agmon/Sobolev $C^0$ and $C^1$
  evaluation embeddings.
* `Papers.«arxiv-2510.27615».mulCoeff`, `Papers.«arxiv-2510.27615».modeBox`,
  `Papers.«arxiv-2510.27615».sum_abs_mulCoeff_le`, and
  `Papers.«arxiv-2510.27615».torusModeWeight_le_of_mem_modeBox`: Fourier product structure
  constants and Schur $L^1$ mode bounds.

## Source correspondence

* Section 3 (`prop:u_K_mu`, `prop:u_u_K`, and surrounding energy estimates in `arXiv:2510.27615v3`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2510_27615

/-! ### 5. Agmon $C^0$/$C^1$ Evaluation Embeddings, Smooth Multiplier Bounds, and Counterexample -/

section EvaluationAndMultipliers

private def flipCoordEquiv {d : ℕ} (a : Fin d) : (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun k := Function.update k a (-k a)
  invFun k := Function.update k a (-k a)
  left_inv k := by ext i; by_cases hi : i = a <;> [subst hi; skip] <;> simp [*]
  right_inv k := by ext i; by_cases hi : i = a <;> [subst hi; skip] <;> simp [*]

/-- Sobolev/Agmon embedding constant `C_agmon(d, s) = √((2π)^{-d} ∑_k (1 + |k|^2)^{-s})`. -/
def agmonConst (d : ℕ) (s : ℝ) : ℝ :=
  Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * ∑' k : Fin d → ℤ, torusModeWeight k ^ (-s))

/-- Definitional unfolding of `agmonConst`. -/
theorem agmonConst_def (d : ℕ) (s : ℝ) :
    agmonConst d s =
      Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * ∑' k : Fin d → ℤ, torusModeWeight k ^ (-s)) := by
  rfl

/-- `0 ≤ agmonConst d s`. -/
theorem agmonConst_nonneg (d : ℕ) (s : ℝ) : 0 ≤ agmonConst d s := Real.sqrt_nonneg _

/-- Pointwise evaluation map `φ ↦ ∑' k, φ.coeff k * realTrigProd k x` on `TorusFracSobolev d s`. -/
def fracSobolevEval {d : ℕ} {s : ℝ} (φ : TorusFracSobolev d s) (x : Torus2Pi d) : ℝ :=
  ∑' k : Fin d → ℤ, φ.coeff k * realTrigProd k x

/-- Definitional unfolding of `fracSobolevEval`. -/
theorem fracSobolevEval_def {d : ℕ} {s : ℝ} (φ : TorusFracSobolev d s) (x : Torus2Pi d) :
    fracSobolevEval φ x = ∑' k : Fin d → ℤ, φ.coeff k * realTrigProd k x := by rfl

private theorem summable_abs_coeff_mul_weight_pow {d : ℕ} {s : ℝ} (m : ℕ)
    (hs : (d : ℝ) / 2 + (m : ℝ) < s) (φ : TorusFracSobolev d s) :
    Summable fun k : Fin d → ℤ ↦ |φ.coeff k| * (∑ j : Fin d, |(k j : ℝ)|) ^ m := by
  have hs' : (d : ℝ) / 2 < s - (m : ℝ) := by linarith
  have hbound : Summable fun k : Fin d → ℤ ↦
      ((d : ℝ) ^ ((m : ℝ) / 2) / 2) *
        (torusModeWeight k ^ (-(s - (m : ℝ))) + torusModeWeight k ^ s * (φ.coeff k) ^ 2) :=
    ((summable_torusModeWeight_neg_rpow hs').add φ.summable_sq).mul_left _
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _))
    (fun k ↦ ?_) hbound
  by_cases hm0 : m = 0
  · subst hm0; simp only [Nat.cast_zero, zero_div, Real.rpow_zero, pow_zero, mul_one, sub_zero]
    have hsplit : |φ.coeff k| =
        (torusModeWeight k ^ (-s / 2)) * (torusModeWeight k ^ (s / 2) * |φ.coeff k|) := by
      rw [← mul_assoc, ← Real.rpow_add (torusModeWeight_pos k), neg_div, neg_add_cancel,
        Real.rpow_zero, one_mul]
    have hsq1 : (torusModeWeight k ^ (-s / 2)) ^ 2 = torusModeWeight k ^ (-s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (torusModeWeight_pos k).le]; congr 1; ring
    have hsq2 : (torusModeWeight k ^ (s / 2) * |φ.coeff k|) ^ 2 =
        torusModeWeight k ^ s * (φ.coeff k) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (torusModeWeight_pos k).le, sq_abs]
      congr 2; ring
    rw [hsplit]
    linarith [sq_nonneg (torusModeWeight k ^ (-s / 2) - torusModeWeight k ^ (s / 2) * |φ.coeff k|)]
  · have hm_pos : 0 < (m : ℝ) := by positivity
    by_cases hd0 : d = 0
    · subst hd0
      have h0 : ∑ j : Fin 0, |(k j : ℝ)| = 0 := by simp
      rw [h0, zero_pow hm0, mul_zero]
      exact mul_nonneg (by positivity)
        (add_nonneg (torusModeWeight_rpow_pos _ k).le
          (mul_nonneg (torusModeWeight_rpow_pos _ k).le (sq_nonneg _)))
    · have hcs : (∑ j : Fin d, |(k j : ℝ)|) ^ 2 ≤ (d : ℝ) * torusModeWeight k := by
        have h1 : (∑ j : Fin d, (1 : ℝ) * |(k j : ℝ)|) ^ 2 ≤
            (∑ _j : Fin d, (1 : ℝ) ^ 2) * ∑ j : Fin d, |(k j : ℝ)| ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun j ↦ |(k j : ℝ)|)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, sq_abs] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (by rw [torusModeWeight_def]; linarith) (Nat.cast_nonneg d))
      have hpow_le : (∑ j : Fin d, |(k j : ℝ)|) ^ m ≤
          (d : ℝ) ^ ((m : ℝ) / 2) * torusModeWeight k ^ ((m : ℝ) / 2) := by
        have hsqrt : (∑ j : Fin d, |(k j : ℝ)|) ≤ Real.sqrt ((d : ℝ) * torusModeWeight k) :=
          Real.le_sqrt_of_sq_le hcs
        have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsqrt m
        have hdm : 0 ≤ (d : ℝ) * torusModeWeight k :=
          mul_nonneg (Nat.cast_nonneg d) (torusModeWeight_pos k).le
        calc (∑ j : Fin d, |(k j : ℝ)|) ^ m
            ≤ (Real.sqrt ((d : ℝ) * torusModeWeight k)) ^ m := hpow
          _ = (((d : ℝ) * torusModeWeight k) ^ ((1 : ℝ) / 2)) ^ (m : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
          _ = ((d : ℝ) * torusModeWeight k) ^ ((m : ℝ) / 2) := by
              rw [← Real.rpow_mul hdm]; congr 1; ring
          _ = (d : ℝ) ^ ((m : ℝ) / 2) * torusModeWeight k ^ ((m : ℝ) / 2) :=
              Real.mul_rpow (Nat.cast_nonneg d) (torusModeWeight_pos k).le
      have hsplit : |φ.coeff k| * torusModeWeight k ^ ((m : ℝ) / 2) =
          (torusModeWeight k ^ (-(s - (m : ℝ)) / 2)) *
            (torusModeWeight k ^ (s / 2) * |φ.coeff k|) := by
        rw [mul_comm |φ.coeff k| _, ← mul_assoc (torusModeWeight k ^ _),
          ← Real.rpow_add (torusModeWeight_pos k)]
        congr 2; ring
      have hsq1 : (torusModeWeight k ^ (-(s - (m : ℝ)) / 2)) ^ 2 =
          torusModeWeight k ^ (-(s - (m : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (torusModeWeight_pos k).le]; congr 1; ring
      have hsq2 : (torusModeWeight k ^ (s / 2) * |φ.coeff k|) ^ 2 =
          torusModeWeight k ^ s * (φ.coeff k) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (torusModeWeight_pos k).le, sq_abs]
        congr 2; ring
      have hamgm : (torusModeWeight k ^ (-(s - (m : ℝ)) / 2)) *
          (torusModeWeight k ^ (s / 2) * |φ.coeff k|) ≤
          (torusModeWeight k ^ (-(s - (m : ℝ))) + torusModeWeight k ^ s * (φ.coeff k) ^ 2) / 2 := by
        linarith [sq_nonneg (torusModeWeight k ^ (-(s - (m : ℝ)) / 2) -
          torusModeWeight k ^ (s / 2) * |φ.coeff k|)]
      calc |φ.coeff k| * (∑ j : Fin d, |(k j : ℝ)|) ^ m
          ≤ |φ.coeff k| * ((d : ℝ) ^ ((m : ℝ) / 2) * torusModeWeight k ^ ((m : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
        _ = (d : ℝ) ^ ((m : ℝ) / 2) * (|φ.coeff k| * torusModeWeight k ^ ((m : ℝ) / 2)) := by ring
        _ ≤ (d : ℝ) ^ ((m : ℝ) / 2) *
              ((torusModeWeight k ^ (-(s - (m : ℝ))) +
                torusModeWeight k ^ s * (φ.coeff k) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left (hsplit ▸ hamgm) (by positivity)
        _ = ((d : ℝ) ^ ((m : ℝ) / 2) / 2) *
              (torusModeWeight k ^ (-(s - (m : ℝ))) + torusModeWeight k ^ s * (φ.coeff k) ^ 2) := by
            ring

/-- Absolute summability of Fourier coefficients `∑' k, |φ.coeff k| < ∞` for `φ ∈ H^s` when
`s > d / 2`. -/
theorem summable_abs_coeff_of_lt {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (φ : TorusFracSobolev d s) : Summable fun k : Fin d → ℤ ↦ |φ.coeff k| := by
  simpa only [Nat.cast_zero, add_zero, pow_zero, mul_one] using
    summable_abs_coeff_mul_weight_pow 0 (by simpa only [Nat.cast_zero, add_zero] using hs) φ

/-- Continuity of `fracSobolevEval φ` on `Torus2Pi d` for `s > d / 2`. -/
theorem continuous_fracSobolevEval {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (φ : TorusFracSobolev d s) : Continuous (fracSobolevEval φ) := by
  refine continuous_tsum (fun k ↦ continuous_const.mul (continuous_realTrigProd k))
    (summable_abs_coeff_of_lt hs φ) fun k x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_realTrigProd_le_one k x)

/-- Pointwise evaluation `fracSobolevEval φ x` equals the duality pairing with `δ_x`. -/
theorem fracSobolevEval_eq_pairing {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (φ : TorusFracSobolev d s) (x : Torus2Pi d) :
    fracSobolevEval φ x = fracSobolevPairing (diracFracSobolev hs x) φ := by
  rw [fracSobolevPairing_eq_tsum, fracSobolevEval_def]
  exact tsum_congr fun k ↦ by rw [diracFracSobolev_coeff, mul_comm]

/-- **Agmon / Sobolev $C^0$ evaluation bound**:
`|fracSobolevEval φ x| ≤ agmonConst d s * ‖φ‖` for `s > d / 2`. -/
theorem abs_fracSobolevEval_le {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (φ : TorusFracSobolev d s) (x : Torus2Pi d) :
    |fracSobolevEval φ x| ≤ agmonConst d s * ‖φ‖ := by
  rw [fracSobolevEval_eq_pairing hs φ x]
  refine (abs_fracSobolevPairing_le (diracFracSobolev hs x) φ).trans_eq ?_
  rw [agmonConst_def, ← norm_diracFracSobolev_sq hs x, Real.sqrt_sq (norm_nonneg _)]

private theorem cubeTrigCoeff_fracSobolevEval {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (φ : TorusFracSobolev d s) (k : Fin d → ℤ) :
    cubeTrigCoeff (fracSobolevEval φ) k = φ.coeff k := by
  have hint_fn : ∀ l : Fin d → ℤ,
      Integrable (fun x : Torus2Pi d ↦ (φ.coeff l * realTrigProd l x) * realTrigProd k x)
        (torusMeasure d) := fun l ↦
    ((continuous_const.mul (continuous_realTrigProd l)).mul
      (continuous_realTrigProd k)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_tsum : Summable fun l : Fin d → ℤ ↦
      ∫ x : Torus2Pi d, ‖(φ.coeff l * realTrigProd l x) * realTrigProd k x‖ ∂torusMeasure d := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun l ↦ ?_) ((summable_abs_coeff_of_lt hs φ).mul_right ((torusMeasure d).real Set.univ))
    calc ∫ x : Torus2Pi d, ‖(φ.coeff l * realTrigProd l x) * realTrigProd k x‖ ∂torusMeasure d
        ≤ ∫ _ : Torus2Pi d, |φ.coeff l| ∂torusMeasure d :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x ↦ by
              dsimp only; rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _)
                ((mul_le_of_le_one_left (abs_nonneg _) (abs_realTrigProd_le_one l x)).trans
                  (abs_realTrigProd_le_one k x)))
      _ = |φ.coeff l| * (torusMeasure d).real Set.univ := by simp [mul_comm]
  rw [cubeTrigCoeff_def, show (fun x : Torus2Pi d ↦ fracSobolevEval φ x * realTrigProd k x) =
      fun x ↦ ∑' l : Fin d → ℤ, (φ.coeff l * realTrigProd l x) * realTrigProd k x from by
      ext x; rw [fracSobolevEval_def, tsum_mul_right]]
  rw [← integral_tsum_of_summable_integral_norm hint_fn hint_tsum]
  have hterm : ∀ l : Fin d → ℤ,
      ∫ x : Torus2Pi d, (φ.coeff l * realTrigProd l x) * realTrigProd k x ∂torusMeasure d =
        if l = k then φ.coeff k else 0 := fun l ↦ by
    rw [show (fun x : Torus2Pi d ↦ (φ.coeff l * realTrigProd l x) * realTrigProd k x) =
        fun x ↦ φ.coeff l * (realTrigProd l x * realTrigProd k x) from
        funext fun _ ↦ mul_assoc _ _ _, integral_const_mul, integral_realTrigProd_mul]
    by_cases hlk : l = k <;> [subst hlk; skip] <;> simp [*]
  simp_rw [hterm, tsum_ite_eq]

/-- Duality pairing with `measureToFracSobolev hs μ` equals `∫ φ dμ`. -/
theorem fracSobolevPairing_measure_eq_integral {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] (φ : TorusFracSobolev d s) :
    fracSobolevPairing (measureToFracSobolev hs μ) φ =
      ∫ x : Torus2Pi d, fracSobolevEval φ x ∂μ := by
  have hint_fn : ∀ k : Fin d → ℤ,
      Integrable (fun x : Torus2Pi d ↦ φ.coeff k * realTrigProd k x) μ := fun k ↦
    (continuous_const.mul (continuous_realTrigProd k)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint_tsum : Summable fun k : Fin d → ℤ ↦
      ∫ x : Torus2Pi d, ‖φ.coeff k * realTrigProd k x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ((summable_abs_coeff_of_lt hs φ).mul_right (μ.real Set.univ))
    calc ∫ x : Torus2Pi d, ‖φ.coeff k * realTrigProd k x‖ ∂μ
        ≤ ∫ _ : Torus2Pi d, |φ.coeff k| ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x ↦ by
              dsimp only; rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) (abs_realTrigProd_le_one k x))
      _ = |φ.coeff k| * μ.real Set.univ := by simp [mul_comm]
  rw [fracSobolevPairing_eq_tsum, show fracSobolevEval φ =
      fun x ↦ ∑' k : Fin d → ℤ, φ.coeff k * realTrigProd k x from funext (fracSobolevEval_def φ)]
  rw [← integral_tsum_of_summable_integral_norm hint_fn hint_tsum]
  exact tsum_congr fun k ↦ by
    rw [measureToFracSobolev_coeff, integral_const_mul, ← cubeMeasureCoeff_def, mul_comm]

/-- Duality pairing with `l2ToFracSobolev_neg hs u` equals `∫ φ * u ∂torusMeasure d`. -/
theorem fracSobolevPairing_l2_eq_integral {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {u : Torus2Pi d → ℝ} (hu : MemLp u 2 (torusMeasure d)) (φ : TorusFracSobolev d s) :
    fracSobolevPairing (l2ToFracSobolev_neg hs hu) φ =
      ∫ x : Torus2Pi d, fracSobolevEval φ x * u x ∂torusMeasure d := by
  obtain ⟨C, hC⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (continuous_fracSobolevEval hs φ).continuousOn
  have hmemφ : MemLp (fracSobolevEval φ) 2 (torusMeasure d) :=
    MemLp.of_bound (continuous_fracSobolevEval hs φ).aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))
  rw [← (hasSum_cubeTrigCoeff_mul hmemφ hu).tsum_eq, fracSobolevPairing_eq_tsum]
  exact tsum_congr fun k ↦ by
    rw [l2ToFracSobolev_neg_coeff, cubeTrigCoeff_fracSobolevEval hs φ k, mul_comm]

/-- Duality pairing bridge: `⟨u - μ, φ⟩ = ∫ φ u ∂torusMeasure d - ∫ φ dμ`. -/
theorem fracSobolevPairing_l2_sub_measure_eq_integral {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {u : Torus2Pi d → ℝ} (hu : MemLp u 2 (torusMeasure d))
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] (φ : TorusFracSobolev d s) :
    fracSobolevPairing (l2ToFracSobolev_neg hs hu - measureToFracSobolev hs μ) φ =
      (∫ x : Torus2Pi d, fracSobolevEval φ x * u x ∂torusMeasure d) -
        ∫ x : Torus2Pi d, fracSobolevEval φ x ∂μ := by
  rw [fracSobolevPairing_sub_left, fracSobolevPairing_l2_eq_integral hs hu φ,
    fracSobolevPairing_measure_eq_integral hs μ φ]

/-- For `(d : ℝ) / 2 < σ`, `fracSobolevToL2 _ w` agrees almost everywhere with
`fracSobolevEval w`. -/
theorem fracSobolevToL2_ae_eq_fracSobolevEval {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hs : (d : ℝ) / 2 < σ) (w : TorusFracSobolev d σ) :
    (fracSobolevToL2 hσ w : Torus2Pi d → ℝ) =ᵐ[torusMeasure d] fracSobolevEval w := by
  obtain ⟨C, hC⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (continuous_fracSobolevEval hs w).continuousOn
  have hev_mem : MemLp (fracSobolevEval w) 2 (torusMeasure d) :=
    MemLp.of_bound (continuous_fracSobolevEval hs w).aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))
  have heq : fracSobolevToL2 hσ w = hev_mem.toLp (fracSobolevEval w) := by
    rw [← sub_eq_zero]
    refine eq_zero_of_cubeTrigCoeff_eq_zero fun k ↦ ?_
    rw [cubeTrigCoeff_congr_ae (Lp.coeFn_sub _ _), cubeTrigCoeff_def]
    have h1 := integrable_mul_realTrigProd
      ((Lp.memLp (fracSobolevToL2 hσ w)).integrable one_le_two) k
    have h2 := integrable_mul_realTrigProd
      ((Lp.memLp (hev_mem.toLp (fracSobolevEval w))).integrable one_le_two) k
    simp_rw [Pi.sub_apply]
    rw [show (fun x : Torus2Pi d ↦
          ((fracSobolevToL2 hσ w : Torus2Pi d → ℝ) x -
            (hev_mem.toLp (fracSobolevEval w) : Torus2Pi d → ℝ) x) * realTrigProd k x) =
        fun x ↦ (fracSobolevToL2 hσ w : Torus2Pi d → ℝ) x * realTrigProd k x -
          (hev_mem.toLp (fracSobolevEval w) : Torus2Pi d → ℝ) x * realTrigProd k x from
        funext fun _ ↦ sub_mul _ _ _, integral_sub h1 h2, ← cubeTrigCoeff_def, ← cubeTrigCoeff_def,
      cubeTrigCoeff_fracSobolevToL2, cubeTrigCoeff_congr_ae hev_mem.coeFn_toLp,
      cubeTrigCoeff_fracSobolevEval hs w k, sub_self]
  exact heq ▸ hev_mem.coeFn_toLp

private theorem norm_ContinuousLinearMap_proj_le_one {d : ℕ} (j : Fin d) :
    ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa only [one_mul, ContinuousLinearMap.proj_apply, Real.norm_eq_abs] using
      norm_le_pi_norm v j

private theorem contDiff_torusLift_realTrigProd_nat {d : ℕ} (m : ℕ) (k : Fin d → ℤ) :
    ContDiff ℝ m (torusLift (realTrigProd k)) := by
  have h := torusContDiff_realTrigProd (m : ℕ∞) k
  rw [torusContDiff_def] at h
  exact_mod_cast h

/-- Quantitative iterated derivative bound on `torusLift (realTrigProd k)`:
`‖iteratedFDeriv ℝ m (torusLift (realTrigProd k)) x‖ ≤ (∑ j, |(k j : ℝ)|) ^ m`. -/
theorem norm_iteratedFDeriv_torusLift_realTrigProd_le {d : ℕ} (m : ℕ) (k : Fin d → ℤ)
    (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ m (torusLift (realTrigProd k)) x‖ ≤ (∑ j : Fin d, |(k j : ℝ)|) ^ m := by
  induction m generalizing k x with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero, Real.norm_eq_abs, torusLift_def]
    exact abs_realTrigProd_le_one k _
  | succ m ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    let projCLM (j : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j
    let S (j : Fin d) : ℝ →L[ℝ] ((Fin d → ℝ) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (projCLM j)
    have hS_norm (j : Fin d) : ‖S j‖ ≤ 1 := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
        (norm_ContinuousLinearMap_proj_le_one j)
    have hfderiv_eq : fderiv ℝ (torusLift (realTrigProd k)) =
        fun y ↦ ∑ j : Fin d, S j ((k j : ℝ) *
          torusLift (realTrigProd (Function.update k j (-k j))) y) := by
      ext y v
      rw [FunLike.coe_sum, Finset.sum_apply]
      have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
        ext i; simp [Pi.single_apply]
      calc fderiv ℝ (torusLift (realTrigProd k)) y v
          = ∑ j : Fin d, v j * fderiv ℝ (torusLift (realTrigProd k)) y (Pi.single j 1) := by
            conv_lhs => rw [hv, map_sum]
            simp only [map_smul, smul_eq_mul]
        _ = ∑ j : Fin d, v j *
              ((k j : ℝ) * torusLift (realTrigProd (Function.update k j (-k j))) y) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← torusPartialDeriv_coe, torusLift_def, torusPartialDeriv_realTrigProd]
        _ = ∑ j : Fin d, S j ((k j : ℝ) *
              torusLift (realTrigProd (Function.update k j (-k j))) y) v := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [S, projCLM, ContinuousLinearMap.smulRight_apply]; ring
    have hcd (j : Fin d) : ContDiff ℝ m (torusLift (realTrigProd (Function.update k j (-k j)))) :=
      contDiff_torusLift_realTrigProd_nat m (Function.update k j (-k j))
    have hterm_cd (j : Fin d) : ContDiff ℝ m (fun y ↦
        S j ((k j : ℝ) * torusLift (realTrigProd (Function.update k j (-k j))) y)) :=
      (S j).contDiff.comp (contDiff_const.mul (hcd j))
    rw [hfderiv_eq, iteratedFDeriv_fun_sum_apply (fun j _ ↦ (hterm_cd j).contDiffAt)]
    calc ‖∑ j : Fin d, iteratedFDeriv ℝ m (fun y ↦ S j ((k j : ℝ) *
            torusLift (realTrigProd (Function.update k j (-k j))) y)) x‖
        ≤ ∑ j : Fin d, ‖iteratedFDeriv ℝ m (fun y ↦ S j ((k j : ℝ) *
            torusLift (realTrigProd (Function.update k j (-k j))) y)) x‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖S j‖ * ‖iteratedFDeriv ℝ m (fun y ↦ (k j : ℝ) *
            torusLift (realTrigProd (Function.update k j (-k j))) y) x‖ :=
          Finset.sum_le_sum fun j _ ↦
            ContinuousLinearMap.norm_iteratedFDeriv_comp_left (S j)
              ((contDiff_const.mul (hcd j)).contDiffAt) le_rfl
      _ ≤ ∑ j : Fin d, 1 * (|(k j : ℝ)| *
            ‖iteratedFDeriv ℝ m (torusLift (realTrigProd (Function.update k j (-k j)))) x‖) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul (hS_norm j) ?_ (norm_nonneg _) zero_le_one
          rw [show (fun y ↦ (k j : ℝ) * torusLift (realTrigProd (Function.update k j (-k j))) y) =
              fun y ↦ (k j : ℝ) • torusLift (realTrigProd (Function.update k j (-k j))) y from rfl,
            iteratedFDeriv_const_smul_apply' ((hcd j).contDiffAt),
            norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin d, |(k j : ℝ)| * (∑ i : Fin d, |(k i : ℝ)|) ^ m := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [one_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hih := ih (Function.update k j (-k j)) x
          have hsum_eq : ∑ i : Fin d, |(Function.update k j (-k j) i : ℝ)| =
              ∑ i : Fin d, |(k i : ℝ)| := Finset.sum_congr rfl fun i _ ↦ by
            by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
          rwa [hsum_eq] at hih
      _ = (∑ j : Fin d, |(k j : ℝ)|) ^ (m + 1) := by rw [← Finset.sum_mul, pow_succ']

/-- Arbitrary integer-order Sobolev regularity embedding: `s > d / 2 + m` implies
`fracSobolevEval φ` is `TorusContDiff m`. -/
theorem torusContDiff_fracSobolevEval_of_nat {d m : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + (m : ℝ) < s) (φ : TorusFracSobolev d s) :
    TorusContDiff m (fracSobolevEval φ) := by
  rw [torusContDiff_def]
  have hlift : torusLift (fracSobolevEval φ) =
      fun x ↦ ∑' k : Fin d → ℤ, φ.coeff k * torusLift (realTrigProd k) x := by
    ext x; rw [torusLift_def, fracSobolevEval_def]
    exact tsum_congr fun k ↦ by rw [torusLift_def]
  rw [hlift]
  have hcd_k (k : Fin d → ℤ) : ContDiff ℝ m (torusLift (realTrigProd k)) :=
    contDiff_torusLift_realTrigProd_nat m k
  have hres := contDiff_tsum (N := (m : ℕ∞))
    (f := fun k x ↦ φ.coeff k * torusLift (realTrigProd k) x)
    (v := fun j k ↦ |φ.coeff k| * (∑ i : Fin d, |(k i : ℝ)|) ^ j)
    (fun k ↦ contDiff_const.mul (hcd_k k)) (fun j hj ↦ ?_) (fun j k x hj ↦ ?_)
  · exact_mod_cast hres
  · have hjm : j ≤ m := WithTop.coe_le_coe.1 hj
    exact summable_abs_coeff_mul_weight_pow j
      (lt_of_le_of_lt (by gcongr) hs) φ
  · have hsm : ContDiff ℝ j (torusLift (realTrigProd k)) := (hcd_k k).of_le (by exact_mod_cast hj)
    rw [show (fun y ↦ φ.coeff k * torusLift (realTrigProd k) y) =
        fun y ↦ φ.coeff k • torusLift (realTrigProd k) y from rfl,
      iteratedFDeriv_const_smul_apply' hsm.contDiffAt, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_torusLift_realTrigProd_le j k x)
      (abs_nonneg _)

/-- **Agmon / Sobolev $C^1$ regularity embedding**: `s > d / 2 + 1` implies
`TorusContDiff 1 (fracSobolevEval φ)`. -/
theorem torusContDiff_fracSobolevEval {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (φ : TorusFracSobolev d s) : TorusContDiff 1 (fracSobolevEval φ) :=
  torusContDiff_fracSobolevEval_of_nat (by simpa only [Nat.cast_one] using hs) φ

/-- Term-by-term gradient formula for `fracSobolevEval`:
`torusGrad (fracSobolevEval φ) x j = fracSobolevEval (fracPartialDeriv j φ) x`. -/
theorem torusGrad_fracSobolevEval {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (φ : TorusFracSobolev d s) (x : Torus2Pi d) (j : Fin d) :
    torusGrad (fracSobolevEval φ) x j = fracSobolevEval (fracPartialDeriv j φ) x := by
  have hu : Summable fun k : Fin d → ℤ ↦ |φ.coeff k| * ∑ i : Fin d, |(k i : ℝ)| := by
    simpa only [Nat.cast_one, pow_one] using
      summable_abs_coeff_mul_weight_pow 1 (by simpa only [Nat.cast_one] using hs) φ
  have hcd_k (k : Fin d → ℤ) : ContDiff ℝ 1 (torusLift (realTrigProd k)) := by
    simpa only [Nat.cast_one] using contDiff_torusLift_realTrigProd_nat 1 k
  have hf_diff (k : Fin d → ℤ) :
      Differentiable ℝ (fun y : Fin d → ℝ ↦ φ.coeff k * torusLift (realTrigProd k) y) :=
    (contDiff_const.mul (hcd_k k)).differentiable one_ne_zero
  have hf_bound (k : Fin d → ℤ) (y : Fin d → ℝ) :
      ‖fderiv ℝ (fun z ↦ φ.coeff k * torusLift (realTrigProd k) z) y‖ ≤
        |φ.coeff k| * ∑ i : Fin d, |(k i : ℝ)| := by
    rw [← norm_iteratedFDeriv_one,
      show (fun z ↦ φ.coeff k * torusLift (realTrigProd k) z) =
        fun z ↦ φ.coeff k • torusLift (realTrigProd k) z from rfl,
      iteratedFDeriv_const_smul_apply' ((hcd_k k).contDiffAt), norm_smul,
      Real.norm_eq_abs]
    simpa only [pow_one] using mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_torusLift_realTrigProd_le 1 k y) (abs_nonneg _)
  have hf0 : Summable fun k : Fin d → ℤ ↦ φ.coeff k * torusLift (realTrigProd k) 0 := by
    refine Summable.of_norm_bounded (summable_abs_coeff_of_lt (by linarith) φ) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, torusLift_def]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_realTrigProd_le_one k _)
  let x₀ : Fin d → ℝ := fun i ↦ (x i).out
  have hx₀ : (fun i ↦ (x₀ i : AddCircle (2 * Real.pi))) = x :=
    funext fun i ↦ QuotientAddGroup.out_eq' (x i)
  have hfd := fderiv_tsum_apply hu hf_diff hf_bound hf0 x₀
  have hsum_fderiv : Summable fun k : Fin d → ℤ ↦
      fderiv ℝ (fun z ↦ φ.coeff k * torusLift (realTrigProd k) z) x₀ :=
    Summable.of_norm_bounded hu fun k ↦ hf_bound k x₀
  rw [torusGrad_def, torusPartialDeriv_def]
  have hlift : torusLift (fracSobolevEval φ) =
      fun z ↦ ∑' k : Fin d → ℤ, φ.coeff k * torusLift (realTrigProd k) z := by
    ext z; rw [torusLift_def, fracSobolevEval_def]
    exact tsum_congr fun k ↦ by rw [torusLift_def]
  rw [hlift, hfd]
  change (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ)))
      (∑' n : Fin d → ℤ, fderiv ℝ (fun y ↦ φ.coeff n * torusLift (realTrigProd n) y) x₀) = _
  rw [(ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).map_tsum hsum_fderiv,
    fracSobolevEval_def, ← (flipCoordEquiv j).tsum_eq (fun k : Fin d → ℤ ↦
      (fracPartialDeriv j φ).coeff k * realTrigProd k x)]
  refine tsum_congr fun k ↦ ?_
  dsimp only [flipCoordEquiv, Equiv.coe_fn_mk, ContinuousLinearMap.apply_apply]
  have hdiff_k : DifferentiableAt ℝ (torusLift (realTrigProd k)) x₀ :=
    (hcd_k k).differentiable one_ne_zero x₀
  rw [(hdiff_k.hasFDerivAt.const_mul (φ.coeff k)).fderiv,
    smul_apply, smul_eq_mul,
    ← torusPartialDeriv_coe, hx₀, torusPartialDeriv_realTrigProd, fracPartialDeriv_coeff]
  have hupd : Function.update (Function.update k j (-k j)) j (-(-k j)) = k := by
    ext i; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
  simp only [Function.update_self, Int.cast_neg, hupd]
  ring

/-- Gradient evaluation equals pairing with `partialDerivDiracFracSobolev hs j x`. -/
theorem torusGrad_fracSobolevEval_eq_pairing {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (φ : TorusFracSobolev d s) (x : Torus2Pi d) (j : Fin d) :
    torusGrad (fracSobolevEval φ) x j =
      fracSobolevPairing (partialDerivDiracFracSobolev hs j x) φ := by
  rw [torusGrad_fracSobolevEval hs φ x j,
    fracSobolevEval_eq_pairing (by linarith : (d : ℝ) / 2 < s - 1),
    fracSobolevPairing_eq_tsum, fracSobolevPairing_eq_tsum,
    ← (flipCoordEquiv j).tsum_eq (fun k : Fin d → ℤ ↦
      (diracFracSobolev (by linarith : (d : ℝ) / 2 < s - 1) x).coeff k *
        (fracPartialDeriv j φ).coeff k)]
  refine tsum_congr fun k ↦ ?_
  dsimp only [flipCoordEquiv, Equiv.coe_fn_mk]
  rw [diracFracSobolev_coeff, fracPartialDeriv_coeff, partialDerivDiracFracSobolev_coeff]
  have hupd : Function.update (Function.update k j (-k j)) j (-(-k j)) = k := by
    ext i; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
  simp only [Function.update_self, Int.cast_neg, hupd]
  ring

/-- Coordinatewise Agmon gradient bound:
`|torusGrad (fracSobolevEval φ) x j| ≤ agmonConst d (s - 1) * ‖fracPartialDeriv j φ‖`. -/
theorem abs_torusGrad_fracSobolevEval_le {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (φ : TorusFracSobolev d s) (x : Torus2Pi d) (j : Fin d) :
    |torusGrad (fracSobolevEval φ) x j| ≤ agmonConst d (s - 1) * ‖fracPartialDeriv j φ‖ := by
  rw [torusGrad_fracSobolevEval hs φ x j]
  exact abs_fracSobolevEval_le (by linarith) (fracPartialDeriv j φ) x

/-- **Agmon / Sobolev $C^1$ Euclidean gradient bound** for `s > d / 2 + 1`:
`∑ j, (torusGrad (fracSobolevEval φ) x j)^2` is bounded by
`((2π)^d)⁻¹ * (∑' k, (∑ j, (k j)^2) * torusModeWeight k ^ (-s)) * ‖φ‖^2`. -/
theorem sum_sq_torusGrad_fracSobolevEval_le {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (φ : TorusFracSobolev d s) (x : Torus2Pi d) :
    ∑ j : Fin d, (torusGrad (fracSobolevEval φ) x j) ^ 2 ≤
      ((2 * Real.pi) ^ d)⁻¹ *
        (∑' k : Fin d → ℤ, (∑ j : Fin d, (k j : ℝ) ^ 2) * torusModeWeight k ^ (-s)) *
        ‖φ‖ ^ 2 := by
  have hj_le (j : Fin d) :
      (torusGrad (fracSobolevEval φ) x j) ^ 2 ≤
        ‖partialDerivDiracFracSobolev hs j x‖ ^ 2 * ‖φ‖ ^ 2 := by
    rw [torusGrad_fracSobolevEval_eq_pairing hs φ x j, ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_fracSobolevPairing_le _ φ) 2
  calc ∑ j : Fin d, (torusGrad (fracSobolevEval φ) x j) ^ 2
      ≤ ∑ j : Fin d, ‖partialDerivDiracFracSobolev hs j x‖ ^ 2 * ‖φ‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hj_le j
    _ = (∑ j : Fin d, ‖partialDerivDiracFracSobolev hs j x‖ ^ 2) * ‖φ‖ ^ 2 := by
        rw [Finset.sum_mul]
    _ = ((2 * Real.pi) ^ d)⁻¹ *
          (∑' k : Fin d → ℤ, (∑ j : Fin d, (k j : ℝ) ^ 2) * torusModeWeight k ^ (-s)) *
          ‖φ‖ ^ 2 := by rw [sum_norm_partialDerivDiracFracSobolev_sq hs x]

/-- Term-by-term Laplacian formula for `fracSobolevEval` when `s > d / 2 + 2`. -/
theorem torusLaplacian_fracSobolevEval {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 2 < s)
    (φ : TorusFracSobolev d s) (x : Torus2Pi d) :
    torusLaplacian (fracSobolevEval φ) x = fracSobolevEval (fracLaplacian φ) x := by
  rw [torusLaplacian_def]
  have h1 : ∀ j : Fin d, torusPartialDeriv j (fracSobolevEval φ) =
      fracSobolevEval (fracPartialDeriv j φ) := fun j ↦ funext fun z ↦ by
    rw [← torusGrad_def]; exact torusGrad_fracSobolevEval (by linarith) φ z j
  have h2 : ∀ j : Fin d, torusPartialDeriv j (fracSobolevEval (fracPartialDeriv j φ)) x =
      fracSobolevEval (fracPartialDeriv j (fracPartialDeriv j φ)) x := fun j ↦ by
    rw [← torusGrad_def]; exact torusGrad_fracSobolevEval (by linarith) (fracPartialDeriv j φ) x j
  simp_rw [h1, h2, fracSobolevEval_def]
  have hs_sum (j : Fin d) : Summable fun k : Fin d → ℤ ↦
      (fracPartialDeriv j (fracPartialDeriv j φ)).coeff k * realTrigProd k x := by
    refine Summable.of_norm_bounded
      (summable_abs_coeff_of_lt (by linarith : (d : ℝ) / 2 < s - 1 - 1)
        (fracPartialDeriv j (fracPartialDeriv j φ))) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_realTrigProd_le_one k x)
  rw [← (hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ (hs_sum j).hasSum).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have hcoeff (j : Fin d) :
      (fracPartialDeriv j (fracPartialDeriv j φ)).coeff k = -(k j : ℝ) ^ 2 * φ.coeff k := by
    rw [fracPartialDeriv_coeff, fracPartialDeriv_coeff]
    have hupd : Function.update (Function.update k j (-k j)) j (-(-k j)) = k := by
      ext i; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
    simp only [Function.update_self, Int.cast_neg, hupd]; ring
  simp_rw [hcoeff, fracLaplacian_coeff, ← Finset.sum_mul, Finset.sum_neg_distrib]

/-- 1D triple-product Fourier mode coefficient `∫ realTrig1D a * realTrig1D b * realTrig1D c`. -/
def mulCoeff1D (a b c : ℤ) : ℝ :=
  ∫ y : AddCircle (2 * Real.pi), realTrig1D a y * realTrig1D b y * realTrig1D c y

/-- Definitional unfolding of `mulCoeff1D`. -/
theorem mulCoeff1D_def (a b c : ℤ) :
    mulCoeff1D a b c =
      ∫ y : AddCircle (2 * Real.pi), realTrig1D a y * realTrig1D b y * realTrig1D c y := by rfl

/-- Symmetry box `[- (|a| + |b|), |a| + |b|]` containing the support of `mulCoeff1D a b`. -/
def box1D (a b : ℤ) : Finset ℤ := Finset.Icc (-(|a| + |b|)) (|a| + |b|)

/-- Membership characterization for `box1D`. -/
@[simp, grind =] theorem mem_box1D_iff {a b c : ℤ} : c ∈ box1D a b ↔ |c| ≤ |a| + |b| := by
  simp [box1D, Finset.mem_Icc, abs_le]

private theorem inv_sqrt_two_pi_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ (Real.sqrt Real.pi)⁻¹ := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  exact inv_anti₀ hpi (Real.sqrt_le_sqrt (by linarith [Real.pi_pos]))

private theorem half_inv_sqrt_pi_le :
    (2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹ ≤ (Real.sqrt Real.pi)⁻¹ := by
  have h : 0 ≤ (Real.sqrt Real.pi)⁻¹ := by positivity
  linarith

private theorem abs_neg_add_le_abs_add_abs (a b : ℤ) : |-(a + b)| ≤ |a| + |b| := by
  rw [abs_neg]; exact abs_add_le a b

private theorem abs_sub_le_abs_add_abs (a b : ℤ) : |a - b| ≤ |a| + |b| :=
  (abs_sub_le a 0 b).trans (by simp)

private theorem exists_realTrig1D_mul_eq_pos_pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c₁ c₂ : ℝ, ∃ m₁ m₂ : ℤ,
      |c₁| ≤ (Real.sqrt Real.pi)⁻¹ ∧ |c₂| ≤ (Real.sqrt Real.pi)⁻¹ ∧
      |m₁| ≤ |a| + |b| ∧ |m₂| ≤ |a| + |b| ∧
      ∀ y : AddCircle (2 * Real.pi),
        realTrig1D a y * realTrig1D b y = c₁ * realTrig1D m₁ y + c₂ * realTrig1D m₂ y := by
  have hs2_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  have hsq_pi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hsq_2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hinv_pi : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹ = Real.pi⁻¹ := by
    rw [← mul_inv, hsq_pi]
  have hinv_2pi : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, hsq_2pi]
  have hab_pos : 0 < a + b := by omega
  by_cases hab : a = b
  · subst hab
    refine ⟨(2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹, (Real.sqrt (2 * Real.pi))⁻¹, a + a, 0, ?_, ?_,
      abs_add_le a a, by simp, fun y ↦ ?_⟩
    · rw [abs_of_nonneg (by positivity)]; exact half_inv_sqrt_pi_le
    · rw [abs_of_nonneg hs2_nonneg]; exact inv_sqrt_two_pi_le
    · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hne0 : a ≠ 0 := by omega
      have hne2 : a + a ≠ 0 := by omega
      simp only [realTrig1D_coe, hne0, ha, hne2, hab_pos, ↓reduceIte, Int.cast_add]
      have hcos : Real.cos ((a : ℝ) * t) * Real.cos ((a : ℝ) * t) =
          (Real.cos (((a : ℝ) + (a : ℝ)) * t) + 1) / 2 := by
        rw [show ((a : ℝ) + (a : ℝ)) * t = (a : ℝ) * t + (a : ℝ) * t by ring, Real.cos_add]
        have h1 := Real.sin_sq_add_cos_sq ((a : ℝ) * t)
        linarith [show Real.sin ((a : ℝ) * t) ^ 2 = Real.sin ((a : ℝ) * t) * Real.sin ((a : ℝ) * t)
          by ring, show Real.cos ((a : ℝ) * t) ^ 2 = Real.cos ((a : ℝ) * t) * Real.cos ((a : ℝ) * t)
          by ring]
      calc (Real.sqrt Real.pi)⁻¹ * Real.cos ((a : ℝ) * t) *
              ((Real.sqrt Real.pi)⁻¹ * Real.cos ((a : ℝ) * t))
          = Real.pi⁻¹ * (Real.cos ((a : ℝ) * t) * Real.cos ((a : ℝ) * t)) := by
            rw [mul_mul_mul_comm, hinv_pi]
        _ = (2 * Real.pi)⁻¹ * (Real.cos (((a : ℝ) + (a : ℝ)) * t) + 1) := by
            rw [hcos, mul_inv]; ring
        _ = (2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹ *
              ((Real.sqrt Real.pi)⁻¹ * Real.cos (((a : ℝ) + (a : ℝ)) * t)) +
              (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
            rw [hinv_2pi, mul_inv, ← hinv_pi]; ring
  · refine ⟨(2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹, (2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹, a + b, |a - b|,
      ?_, ?_, abs_add_le a b, by rw [abs_abs]; exact abs_sub_le_abs_add_abs a b, fun y ↦ ?_⟩
    · rw [abs_of_nonneg (by positivity)]; exact half_inv_sqrt_pi_le
    · rw [abs_of_nonneg (by positivity)]; exact half_inv_sqrt_pi_le
    · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hne_a : a ≠ 0 := by omega
      have hne_b : b ≠ 0 := by omega
      have hne_sum : a + b ≠ 0 := by omega
      have hne_abs : |a - b| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hab)
      have hpos_abs : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
      simp only [realTrig1D_coe, hne_a, ha, hne_b, hb, hne_sum, hab_pos, hne_abs, hpos_abs,
        ↓reduceIte, Int.cast_add]
      have hcos_abs : Real.cos ((|a - b| : ℤ) * t) = Real.cos ((a : ℝ) * t - (b : ℝ) * t) := by
        rcases le_total (a - b) 0 with hle | hle
        · rw [abs_of_nonpos hle, Int.cast_neg, Int.cast_sub, ← Real.cos_neg]; congr 1; ring
        · rw [abs_of_nonneg hle, Int.cast_sub]; congr 1; ring
      have htrig : Real.cos ((a : ℝ) * t) * Real.cos ((b : ℝ) * t) =
          (Real.cos (((a : ℝ) + (b : ℝ)) * t) + Real.cos ((|a - b| : ℤ) * t)) / 2 := by
        rw [hcos_abs, show ((a : ℝ) + (b : ℝ)) * t = (a : ℝ) * t + (b : ℝ) * t by ring,
          Real.cos_add, Real.cos_sub]; ring
      calc (Real.sqrt Real.pi)⁻¹ * Real.cos ((a : ℝ) * t) *
              ((Real.sqrt Real.pi)⁻¹ * Real.cos ((b : ℝ) * t))
          = Real.pi⁻¹ * (Real.cos ((a : ℝ) * t) * Real.cos ((b : ℝ) * t)) := by
            rw [mul_mul_mul_comm, hinv_pi]
        _ = (2 * Real.pi)⁻¹ *
              (Real.cos (((a : ℝ) + (b : ℝ)) * t) + Real.cos ((|a - b| : ℤ) * t)) := by
            rw [htrig, mul_inv]; ring
        _ = (2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹ *
              ((Real.sqrt Real.pi)⁻¹ * Real.cos (((a : ℝ) + (b : ℝ)) * t)) +
              (2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹ *
              ((Real.sqrt Real.pi)⁻¹ * Real.cos ((|a - b| : ℤ) * t)) := by
            rw [mul_inv, ← hinv_pi]; ring

private theorem exists_realTrig1D_mul_eq_neg_neg {a b : ℤ} (ha : a < 0) (hb : b < 0) :
    ∃ c₁ c₂ : ℝ, ∃ m₁ m₂ : ℤ,
      |c₁| ≤ (Real.sqrt Real.pi)⁻¹ ∧ |c₂| ≤ (Real.sqrt Real.pi)⁻¹ ∧
      |m₁| ≤ |a| + |b| ∧ |m₂| ≤ |a| + |b| ∧
      ∀ y : AddCircle (2 * Real.pi),
        realTrig1D a y * realTrig1D b y = c₁ * realTrig1D m₁ y + c₂ * realTrig1D m₂ y := by
  have hs2_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  have hsq_pi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hsq_2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hinv_pi : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹ = Real.pi⁻¹ := by
    rw [← mul_inv, hsq_pi]
  have hinv_2pi : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, hsq_2pi]
  have hsum_pos : 0 < -(a + b) := by omega
  by_cases hab : a = b
  · subst hab
    refine ⟨-((2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹), (Real.sqrt (2 * Real.pi))⁻¹, -(a + a), 0, ?_, ?_,
      abs_neg_add_le_abs_add_abs a a, by simp, fun y ↦ ?_⟩
    · rw [abs_neg, abs_of_nonneg (by positivity)]; exact half_inv_sqrt_pi_le
    · rw [abs_of_nonneg hs2_nonneg]; exact inv_sqrt_two_pi_le
    · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hne_a : a ≠ 0 := by omega
      have hnot_a : ¬ 0 < a := by omega
      have hne_2a : -(a + a) ≠ 0 := by omega
      simp only [realTrig1D_coe, hne_a, hnot_a, hne_2a, hsum_pos, ↓reduceIte, Int.cast_neg,
        Int.cast_add]
      have hsin : Real.sin ((a : ℝ) * t) * Real.sin ((a : ℝ) * t) =
          (1 - Real.cos ((-((a : ℝ) + (a : ℝ))) * t)) / 2 := by
        rw [show (-((a : ℝ) + (a : ℝ))) * t = -((a : ℝ) * t + (a : ℝ) * t) by ring,
          Real.cos_neg, Real.cos_add]
        have h1 := Real.sin_sq_add_cos_sq ((a : ℝ) * t)
        linarith [show Real.sin ((a : ℝ) * t) ^ 2 = Real.sin ((a : ℝ) * t) * Real.sin ((a : ℝ) * t)
          by ring, show Real.cos ((a : ℝ) * t) ^ 2 = Real.cos ((a : ℝ) * t) * Real.cos ((a : ℝ) * t)
          by ring]
      calc (Real.sqrt Real.pi)⁻¹ * Real.sin ((a : ℝ) * t) *
              ((Real.sqrt Real.pi)⁻¹ * Real.sin ((a : ℝ) * t))
          = Real.pi⁻¹ * (Real.sin ((a : ℝ) * t) * Real.sin ((a : ℝ) * t)) := by
            rw [mul_mul_mul_comm, hinv_pi]
        _ = (2 * Real.pi)⁻¹ * (1 - Real.cos ((-((a : ℝ) + (a : ℝ))) * t)) := by
            rw [hsin, mul_inv]; ring
        _ = -((2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹) *
              ((Real.sqrt Real.pi)⁻¹ * Real.cos ((-((a : ℝ) + (a : ℝ))) * t)) +
              (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
            rw [hinv_2pi, mul_inv, ← hinv_pi]; ring
  · refine ⟨-((2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹), (2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹,
      -(a + b), |a - b|, ?_, ?_, abs_neg_add_le_abs_add_abs a b,
      by rw [abs_abs]; exact abs_sub_le_abs_add_abs a b, fun y ↦ ?_⟩
    · rw [abs_neg, abs_of_nonneg (by positivity)]; exact half_inv_sqrt_pi_le
    · rw [abs_of_nonneg (by positivity)]; exact half_inv_sqrt_pi_le
    · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hne_a : a ≠ 0 := by omega
      have hne_b : b ≠ 0 := by omega
      have hnot_a : ¬ 0 < a := by omega
      have hnot_b : ¬ 0 < b := by omega
      have hne_sum : -(a + b) ≠ 0 := by omega
      have hne_abs : |a - b| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hab)
      have hpos_abs : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
      simp only [realTrig1D_coe, hne_a, hnot_a, hne_b, hnot_b, hne_sum, hsum_pos, hne_abs, hpos_abs,
        ↓reduceIte, Int.cast_neg, Int.cast_add]
      have hcos_abs : Real.cos ((|a - b| : ℤ) * t) = Real.cos ((a : ℝ) * t - (b : ℝ) * t) := by
        rcases le_total (a - b) 0 with hle | hle
        · rw [abs_of_nonpos hle, Int.cast_neg, Int.cast_sub, ← Real.cos_neg]; congr 1; ring
        · rw [abs_of_nonneg hle, Int.cast_sub]; congr 1; ring
      have hsin : Real.sin ((a : ℝ) * t) * Real.sin ((b : ℝ) * t) =
          (Real.cos ((|a - b| : ℤ) * t) - Real.cos ((-((a : ℝ) + (b : ℝ))) * t)) / 2 := by
        rw [hcos_abs, show (-((a : ℝ) + (b : ℝ))) * t = -((a : ℝ) * t + (b : ℝ) * t) by ring,
          Real.cos_neg, Real.cos_add, Real.cos_sub]; ring
      calc (Real.sqrt Real.pi)⁻¹ * Real.sin ((a : ℝ) * t) *
              ((Real.sqrt Real.pi)⁻¹ * Real.sin ((b : ℝ) * t))
          = Real.pi⁻¹ * (Real.sin ((a : ℝ) * t) * Real.sin ((b : ℝ) * t)) := by
            rw [mul_mul_mul_comm, hinv_pi]
        _ = (2 * Real.pi)⁻¹ *
              (Real.cos ((|a - b| : ℤ) * t) - Real.cos ((-((a : ℝ) + (b : ℝ))) * t)) := by
            rw [hsin, mul_inv]; ring
        _ = -((2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹) *
              ((Real.sqrt Real.pi)⁻¹ * Real.cos ((-((a : ℝ) + (b : ℝ))) * t)) +
              (2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹ *
              ((Real.sqrt Real.pi)⁻¹ * Real.cos ((|a - b| : ℤ) * t)) := by
            rw [mul_inv, ← hinv_pi]; ring

private theorem exists_realTrig1D_mul_eq_pos_neg {a b : ℤ} (ha : 0 < a) (hb : b < 0) :
    ∃ c₁ c₂ : ℝ, ∃ m₁ m₂ : ℤ,
      |c₁| ≤ (Real.sqrt Real.pi)⁻¹ ∧ |c₂| ≤ (Real.sqrt Real.pi)⁻¹ ∧
      |m₁| ≤ |a| + |b| ∧ |m₂| ≤ |a| + |b| ∧
      ∀ y : AddCircle (2 * Real.pi),
        realTrig1D a y * realTrig1D b y = c₁ * realTrig1D m₁ y + c₂ * realTrig1D m₂ y := by
  have hs_nonneg : 0 ≤ (Real.sqrt Real.pi)⁻¹ := by positivity
  have hsq_pi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hinv_pi : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹ = Real.pi⁻¹ := by
    rw [← mul_inv, hsq_pi]
  have hne_a : a ≠ 0 := by omega
  have hne_b : b ≠ 0 := by omega
  have hnot_b : ¬ 0 < b := by omega
  have hba_neg : b - a < 0 := by omega
  have hne_ba : b - a ≠ 0 := by omega
  have hnot_ba : ¬ 0 < b - a := by omega
  have hprod_id (t : ℝ) :
      Real.cos ((a : ℝ) * t) * Real.sin ((b : ℝ) * t) =
        (Real.sin (((a : ℝ) + (b : ℝ)) * t) + Real.sin (((b : ℝ) - (a : ℝ)) * t)) / 2 := by
    rw [show ((a : ℝ) + (b : ℝ)) * t = (a : ℝ) * t + (b : ℝ) * t by ring,
      show ((b : ℝ) - (a : ℝ)) * t = (b : ℝ) * t - (a : ℝ) * t by ring,
      Real.sin_add, Real.sin_sub]; ring
  rcases lt_trichotomy (a + b) 0 with hab_neg | hab0 | hab_pos
  · refine ⟨(2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹, (2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹,
      a + b, b - a, ?_, ?_, abs_add_le a b, abs_sub_le_abs_add_abs b a |>.trans_eq (add_comm _ _),
      fun y ↦ ?_⟩
    · rw [abs_of_nonneg (by positivity)]; exact half_inv_sqrt_pi_le
    · rw [abs_of_nonneg (by positivity)]; exact half_inv_sqrt_pi_le
    · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hne_ab : a + b ≠ 0 := by omega
      have hnot_ab : ¬ 0 < a + b := by omega
      simp only [realTrig1D_coe, hne_a, ha, hne_b, hnot_b, hne_ab, hnot_ab, hne_ba, hnot_ba,
        ↓reduceIte, Int.cast_add, Int.cast_sub]
      calc (Real.sqrt Real.pi)⁻¹ * Real.cos ((a : ℝ) * t) *
              ((Real.sqrt Real.pi)⁻¹ * Real.sin ((b : ℝ) * t))
          = Real.pi⁻¹ * (Real.cos ((a : ℝ) * t) * Real.sin ((b : ℝ) * t)) := by
            rw [mul_mul_mul_comm, hinv_pi]
        _ = (2 * Real.pi)⁻¹ *
              (Real.sin (((a : ℝ) + (b : ℝ)) * t) + Real.sin (((b : ℝ) - (a : ℝ)) * t)) := by
            rw [hprod_id, mul_inv]; ring
        _ = (2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹ *
              ((Real.sqrt Real.pi)⁻¹ * Real.sin (((a : ℝ) + (b : ℝ)) * t)) +
              (2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹ *
              ((Real.sqrt Real.pi)⁻¹ * Real.sin (((b : ℝ) - (a : ℝ)) * t)) := by
            rw [mul_inv, ← hinv_pi]; ring
  · refine ⟨0, (2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹, 0, b - a, ?_, ?_,
      by rw [abs_zero]; exact add_nonneg (abs_nonneg a) (abs_nonneg b),
      abs_sub_le_abs_add_abs b a |>.trans_eq (add_comm _ _), fun y ↦ ?_⟩
    · rw [abs_zero]; exact hs_nonneg
    · rw [abs_of_nonneg (by positivity)]; exact half_inv_sqrt_pi_le
    · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hab_eq : (a : ℝ) + (b : ℝ) = 0 := by exact_mod_cast hab0
      simp only [realTrig1D_coe, hne_a, ha, hne_b, hnot_b, hne_ba, hnot_ba, ↓reduceIte,
        Int.cast_sub, zero_mul, zero_add]
      calc (Real.sqrt Real.pi)⁻¹ * Real.cos ((a : ℝ) * t) *
              ((Real.sqrt Real.pi)⁻¹ * Real.sin ((b : ℝ) * t))
          = Real.pi⁻¹ * (Real.cos ((a : ℝ) * t) * Real.sin ((b : ℝ) * t)) := by
            rw [mul_mul_mul_comm, hinv_pi]
        _ = (2 * Real.pi)⁻¹ * Real.sin (((b : ℝ) - (a : ℝ)) * t) := by
            rw [hprod_id, hab_eq, zero_mul, Real.sin_zero, zero_add, mul_inv]; ring
        _ = (2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹ *
              ((Real.sqrt Real.pi)⁻¹ * Real.sin (((b : ℝ) - (a : ℝ)) * t)) := by
            rw [mul_inv, ← hinv_pi]; ring
  · refine ⟨-((2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹), (2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹,
      -(a + b), b - a, ?_, ?_, abs_neg_add_le_abs_add_abs a b,
      abs_sub_le_abs_add_abs b a |>.trans_eq (add_comm _ _), fun y ↦ ?_⟩
    · rw [abs_neg, abs_of_nonneg (by positivity)]; exact half_inv_sqrt_pi_le
    · rw [abs_of_nonneg (by positivity)]; exact half_inv_sqrt_pi_le
    · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hne_nab : -(a + b) ≠ 0 := by omega
      have hnot_nab : ¬ 0 < -(a + b) := by omega
      simp only [realTrig1D_coe, hne_a, ha, hne_b, hnot_b, hne_nab, hnot_nab, hne_ba, hnot_ba,
        ↓reduceIte, Int.cast_neg, Int.cast_add, Int.cast_sub]
      have hsin_neg : Real.sin ((-((a : ℝ) + (b : ℝ))) * t) =
          -Real.sin (((a : ℝ) + (b : ℝ)) * t) := by
        rw [← Real.sin_neg]; congr 1; ring
      calc (Real.sqrt Real.pi)⁻¹ * Real.cos ((a : ℝ) * t) *
              ((Real.sqrt Real.pi)⁻¹ * Real.sin ((b : ℝ) * t))
          = Real.pi⁻¹ * (Real.cos ((a : ℝ) * t) * Real.sin ((b : ℝ) * t)) := by
            rw [mul_mul_mul_comm, hinv_pi]
        _ = (2 * Real.pi)⁻¹ *
              (Real.sin (((a : ℝ) + (b : ℝ)) * t) + Real.sin (((b : ℝ) - (a : ℝ)) * t)) := by
            rw [hprod_id, mul_inv]; ring
        _ = -((2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹) *
              ((Real.sqrt Real.pi)⁻¹ * Real.sin ((-((a : ℝ) + (b : ℝ))) * t)) +
              (2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹ *
              ((Real.sqrt Real.pi)⁻¹ * Real.sin (((b : ℝ) - (a : ℝ)) * t)) := by
            rw [hsin_neg, mul_inv, ← hinv_pi]; ring

private theorem exists_realTrig1D_mul_eq (a b : ℤ) :
    ∃ c₁ c₂ : ℝ, ∃ m₁ m₂ : ℤ,
      |c₁| ≤ (Real.sqrt Real.pi)⁻¹ ∧ |c₂| ≤ (Real.sqrt Real.pi)⁻¹ ∧
      |m₁| ≤ |a| + |b| ∧ |m₂| ≤ |a| + |b| ∧
      ∀ y : AddCircle (2 * Real.pi),
        realTrig1D a y * realTrig1D b y = c₁ * realTrig1D m₁ y + c₂ * realTrig1D m₂ y := by
  have htrig0 (y : AddCircle (2 * Real.pi)) : realTrig1D 0 y = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [realTrig1D_def]; simp
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · exact exists_realTrig1D_mul_eq_neg_neg ha hb
    · refine ⟨(Real.sqrt (2 * Real.pi))⁻¹, 0, a, 0, ?_, ?_, by simp, by simp, fun y ↦ ?_⟩
      · rw [abs_of_nonneg (by positivity)]; exact inv_sqrt_two_pi_le
      · rw [abs_zero]; positivity
      · rw [htrig0 y, mul_comm, zero_mul, add_zero]
    · obtain ⟨c₁, c₂, m₁, m₂, hc₁, hc₂, hm₁, hm₂, heq⟩ := exists_realTrig1D_mul_eq_pos_neg hb ha
      exact ⟨c₁, c₂, m₁, m₂, hc₁, hc₂, by omega, by omega, fun y ↦ by rw [mul_comm, heq y]⟩
  · refine ⟨(Real.sqrt (2 * Real.pi))⁻¹, 0, b, 0, ?_, ?_, by simp, by simp, fun y ↦ ?_⟩
    · rw [abs_of_nonneg (by positivity)]; exact inv_sqrt_two_pi_le
    · rw [abs_zero]; positivity
    · rw [htrig0 y, zero_mul, add_zero]
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · exact exists_realTrig1D_mul_eq_pos_neg ha hb
    · refine ⟨(Real.sqrt (2 * Real.pi))⁻¹, 0, a, 0, ?_, ?_, by simp, by simp, fun y ↦ ?_⟩
      · rw [abs_of_nonneg (by positivity)]; exact inv_sqrt_two_pi_le
      · rw [abs_zero]; positivity
      · rw [htrig0 y, mul_comm, zero_mul, add_zero]
    · exact exists_realTrig1D_mul_eq_pos_pos ha hb

/-- Exact 1D `mulCoeff1D` representation and support/sum bounds. -/
theorem mulCoeff1D_eq_zero_of_not_mem {a b c : ℤ} (hc : c ∉ box1D a b) :
    mulCoeff1D a b c = 0 := by
  obtain ⟨c₁, c₂, m₁, m₂, _, _, hm₁, hm₂, heq⟩ := exists_realTrig1D_mul_eq a b
  rw [mem_box1D_iff] at hc
  have hm₁_ne : m₁ ≠ c := fun h ↦ hc (h ▸ hm₁)
  have hm₂_ne : m₂ ≠ c := fun h ↦ hc (h ▸ hm₂)
  have hint1 : Integrable (fun y : AddCircle (2 * Real.pi) ↦ realTrig1D m₁ y * realTrig1D c y) :=
    ((continuous_realTrig1D m₁).mul (continuous_realTrig1D c)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint2 : Integrable (fun y : AddCircle (2 * Real.pi) ↦ realTrig1D m₂ y * realTrig1D c y) :=
    ((continuous_realTrig1D m₂).mul (continuous_realTrig1D c)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [mulCoeff1D_def]
  simp_rw [heq, add_mul, mul_assoc]
  rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
    integral_const_mul, integral_realTrig1D_mul, integral_realTrig1D_mul]
  simp [hm₁_ne, hm₂_ne]

/-- 1D product expansion: `realTrig1D a y * realTrig1D b y = ∑ c ∈ box1D a b, mulCoeff1D a b c *
realTrig1D c y`. -/
theorem realTrig1D_mul_eq_sum (a b : ℤ) (y : AddCircle (2 * Real.pi)) :
    realTrig1D a y * realTrig1D b y = ∑ c ∈ box1D a b, mulCoeff1D a b c * realTrig1D c y := by
  obtain ⟨c₁, c₂, m₁, m₂, _, _, hm₁, hm₂, heq⟩ := exists_realTrig1D_mul_eq a b
  have hmc : ∀ c : ℤ, mulCoeff1D a b c =
      c₁ * (if m₁ = c then 1 else 0) + c₂ * (if m₂ = c then 1 else 0) := fun c ↦ by
    have h1 : Integrable (fun z : AddCircle (2 * Real.pi) ↦ realTrig1D m₁ z * realTrig1D c z) :=
      ((continuous_realTrig1D m₁).mul (continuous_realTrig1D c)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have h2 : Integrable (fun z : AddCircle (2 * Real.pi) ↦ realTrig1D m₂ z * realTrig1D c z) :=
      ((continuous_realTrig1D m₂).mul (continuous_realTrig1D c)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [mulCoeff1D_def]
    simp_rw [heq, add_mul, mul_assoc]
    rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul,
      integral_const_mul, integral_realTrig1D_mul, integral_realTrig1D_mul]
  have hm₁_mem : m₁ ∈ box1D a b := mem_box1D_iff.2 hm₁
  have hm₂_mem : m₂ ∈ box1D a b := mem_box1D_iff.2 hm₂
  simp_rw [hmc, add_mul, Finset.sum_add_distrib, mul_assoc]
  have hs1 : ∑ c ∈ box1D a b, c₁ * ((if m₁ = c then (1 : ℝ) else 0) * realTrig1D c y) =
      c₁ * realTrig1D m₁ y := by
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left_iff]
    exact fun h ↦ absurd hm₁_mem h
  have hs2 : ∑ c ∈ box1D a b, c₂ * ((if m₂ = c then (1 : ℝ) else 0) * realTrig1D c y) =
      c₂ * realTrig1D m₂ y := by
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left_iff]
    exact fun h ↦ absurd hm₂_mem h
  rw [hs1, hs2, heq]

/-- Absolute sum bound `∑ c ∈ box1D a b, |mulCoeff1D a b c| ≤ 2`. -/
theorem sum_abs_mulCoeff1D_le (a b : ℤ) :
    ∑ c ∈ box1D a b, |mulCoeff1D a b c| ≤ 2 := by
  obtain ⟨c₁, c₂, m₁, m₂, hc₁, hc₂, _, _, heq⟩ := exists_realTrig1D_mul_eq a b
  have hmc : ∀ c : ℤ, mulCoeff1D a b c =
      c₁ * (if m₁ = c then 1 else 0) + c₂ * (if m₂ = c then 1 else 0) := fun c ↦ by
    have h1 : Integrable (fun z : AddCircle (2 * Real.pi) ↦ realTrig1D m₁ z * realTrig1D c z) :=
      ((continuous_realTrig1D m₁).mul (continuous_realTrig1D c)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have h2 : Integrable (fun z : AddCircle (2 * Real.pi) ↦ realTrig1D m₂ z * realTrig1D c z) :=
      ((continuous_realTrig1D m₂).mul (continuous_realTrig1D c)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [mulCoeff1D_def]
    simp_rw [heq, add_mul, mul_assoc]
    rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul,
      integral_const_mul, integral_realTrig1D_mul, integral_realTrig1D_mul]
  have hs_le : ∑ c ∈ box1D a b, |mulCoeff1D a b c| ≤ |c₁| + |c₂| := by
    calc ∑ c ∈ box1D a b, |mulCoeff1D a b c|
        ≤ ∑ c ∈ box1D a b, (|c₁ * (if m₁ = c then (1 : ℝ) else 0)| +
            |c₂ * (if m₂ = c then (1 : ℝ) else 0)|) :=
          Finset.sum_le_sum fun c _ ↦ by rw [hmc c]; exact abs_add_le _ _
      _ = (∑ c ∈ box1D a b, (if m₁ = c then |c₁| else 0)) +
            (∑ c ∈ box1D a b, (if m₂ = c then |c₂| else 0)) := by
          rw [Finset.sum_add_distrib]
          congr 1 <;> refine Finset.sum_congr rfl fun c _ ↦ ?_ <;>
            split_ifs <;> simp
      _ ≤ |c₁| + |c₂| := by
          simp only [Finset.sum_ite_eq]
          gcongr <;> split_ifs <;> simp [abs_nonneg]
  have hpi : (Real.sqrt Real.pi)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    right; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  linarith

/-- Multivariate triple-product Fourier coefficient
`mulCoeff l m k = ∫ x, realTrigProd l x * realTrigProd m x * realTrigProd k x`. -/
def mulCoeff {d : ℕ} (l m k : Fin d → ℤ) : ℝ :=
  ∫ x : Torus2Pi d, realTrigProd l x * realTrigProd m x * realTrigProd k x ∂torusMeasure d

/-- Definitional unfolding of `mulCoeff`. -/
theorem mulCoeff_def {d : ℕ} (l m k : Fin d → ℤ) :
    mulCoeff l m k =
      ∫ x : Torus2Pi d, realTrigProd l x * realTrigProd m x * realTrigProd k x ∂torusMeasure d :=
  by rfl

/-- Multivariate mode support box `modeBox a b = {k | ∀ i, |k i| ≤ |a i| + |b i|}`. -/
def modeBox {d : ℕ} (a b : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i : Fin d ↦ box1D (a i) (b i)

/-- Membership characterization for `modeBox`. -/
@[simp, grind =] theorem mem_modeBox_iff {d : ℕ} {a b k : Fin d → ℤ} :
    k ∈ modeBox a b ↔ ∀ i : Fin d, |k i| ≤ |a i| + |b i| := by
  simp [modeBox, Fintype.mem_piFinset]

/-- Factorization `mulCoeff l m k = ∏ i, mulCoeff1D (l i) (m i) (k i)`. -/
theorem mulCoeff_eq_prod {d : ℕ} (l m k : Fin d → ℤ) :
    mulCoeff l m k = ∏ i : Fin d, mulCoeff1D (l i) (m i) (k i) := by
  have hpt : (fun x : Torus2Pi d ↦ realTrigProd l x * realTrigProd m x * realTrigProd k x) =
      fun x ↦ ∏ i : Fin d, (realTrig1D (l i) (x i) * realTrig1D (m i) (x i) *
        realTrig1D (k i) (x i)) := by
    ext x; simp [realTrigProd_def, Finset.prod_mul_distrib]
  rw [mulCoeff_def, hpt, torusMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun i y ↦ realTrig1D (l i) y * realTrig1D (m i) y * realTrig1D (k i) y)]
  rfl

/-- Symmetry of `mulCoeff l m k` in its last two arguments. -/
theorem mulCoeff_comm_mk {d : ℕ} (l m k : Fin d → ℤ) : mulCoeff l m k = mulCoeff l k m := by
  simp_rw [mulCoeff_def, mul_assoc, mul_comm (realTrigProd m _)]

/-- Vanishing outside `modeBox l m`. -/
theorem mulCoeff_eq_zero_of_not_mem {d : ℕ} {l m k : Fin d → ℤ} (hk : k ∉ modeBox l m) :
    mulCoeff l m k = 0 := by
  rw [mem_modeBox_iff] at hk; push Not at hk
  obtain ⟨i, hi⟩ := hk
  rw [mulCoeff_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (mulCoeff1D_eq_zero_of_not_mem (by rw [mem_box1D_iff]; omega))

/-- Multivariate Schur $L^1$ bound `∑ k ∈ modeBox l m, |mulCoeff l m k| ≤ 2 ^ d`. -/
theorem sum_abs_mulCoeff_le {d : ℕ} (l m : Fin d → ℤ) :
    ∑ k ∈ modeBox l m, |mulCoeff l m k| ≤ (2 : ℝ) ^ d := by
  have hprod : ∑ k ∈ modeBox l m, |mulCoeff l m k| =
      ∏ i : Fin d, ∑ c ∈ box1D (l i) (m i), |mulCoeff1D (l i) (m i) c| := by
    simp_rw [mulCoeff_eq_prod, Finset.abs_prod, modeBox]
    exact (Finset.prod_univ_sum (fun i : Fin d ↦ box1D (l i) (m i))
      (fun i c ↦ |mulCoeff1D (l i) (m i) c|)).symm
  rw [hprod]
  suffices ∀ s : Finset (Fin d),
      ∏ i ∈ s, ∑ c ∈ box1D (l i) (m i), |mulCoeff1D (l i) (m i) c| ≤ ∏ _i ∈ s, (2 : ℝ) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul (sum_abs_mulCoeff1D_le (l a) (m a)) ih
      (Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun c _ ↦ abs_nonneg _) zero_le_two

/-- Pointwise finite trigonometric expansion `realTrigProd l x * realTrigProd m x =
∑ k ∈ modeBox l m, mulCoeff l m k * realTrigProd k x`. -/
theorem realTrigProd_mul_eq_sum {d : ℕ} (l m : Fin d → ℤ) (x : Torus2Pi d) :
    realTrigProd l x * realTrigProd m x =
      ∑ k ∈ modeBox l m, mulCoeff l m k * realTrigProd k x := by
  have h1 : realTrigProd l x * realTrigProd m x =
      ∏ i : Fin d, ∑ c ∈ box1D (l i) (m i), mulCoeff1D (l i) (m i) c * realTrig1D c (x i) := by
    rw [realTrigProd_def, realTrigProd_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ realTrig1D_mul_eq_sum (l i) (m i) (x i)
  rw [h1, modeBox, Finset.prod_univ_sum (fun i : Fin d ↦ box1D (l i) (m i))
    (fun i c ↦ mulCoeff1D (l i) (m i) c * realTrig1D c (x i))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_mul_distrib, mulCoeff_eq_prod, realTrigProd_def]

/-- Weight growth bound inside `modeBox l m`:
`torusModeWeight k ≤ 2 * torusModeWeight l * torusModeWeight m`. -/
theorem torusModeWeight_le_of_mem_modeBox {d : ℕ} {l m k : Fin d → ℤ} (hk : k ∈ modeBox l m) :
    torusModeWeight k ≤ 2 * torusModeWeight l * torusModeWeight m := by
  rw [mem_modeBox_iff] at hk
  have hsq (i : Fin d) : (k i : ℝ) ^ 2 ≤ 2 * (l i : ℝ) ^ 2 + 2 * (m i : ℝ) ^ 2 := by
    have hki : |(k i : ℝ)| ≤ |(l i : ℝ)| + |(m i : ℝ)| := by exact_mod_cast hk i
    have h1 : (k i : ℝ) ^ 2 ≤ (|(l i : ℝ)| + |(m i : ℝ)|) ^ 2 := by
      rw [← sq_abs (k i : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hki 2
    have h2 : 2 * |(l i : ℝ)| * |(m i : ℝ)| ≤ (l i : ℝ) ^ 2 + (m i : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (|(l i : ℝ)| - |(m i : ℝ)|), sq_abs (l i : ℝ), sq_abs (m i : ℝ)]
    linarith [sq_abs (l i : ℝ), sq_abs (m i : ℝ)]
  have hsum : ∑ i : Fin d, (k i : ℝ) ^ 2 ≤
      2 * (∑ i : Fin d, (l i : ℝ) ^ 2) + 2 * (∑ i : Fin d, (m i : ℝ) ^ 2) := by
    calc ∑ i : Fin d, (k i : ℝ) ^ 2
        ≤ ∑ i : Fin d, (2 * (l i : ℝ) ^ 2 + 2 * (m i : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hsq i
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hnl : 0 ≤ ∑ i : Fin d, (l i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnm : 0 ≤ ∑ i : Fin d, (m i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [torusModeWeight_def, torusModeWeight_def, torusModeWeight_def]
  nlinarith


end EvaluationAndMultipliers

end Papers.arxiv_2510_27615
