module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sicheng He, Hang Li, Kivanc Ekici, "Torus
   Time-Spectral Method for Quasi-Periodic Problems", arXiv:2512.13631 (v1),
   https://arxiv.org/abs/2512.13631. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2512_13631.Defs
public import Papers.arxiv_2512_13631.SpectralDiff

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_13631.StabilityWitness

/-!
# Errata Counterexamples: Even Grids and Algebraic Rate

This module formalizes two counterexamples to literal statement discrepancies under standard Lean
axioms for He, Li, and Ekici, *Torus Time-Spectral Method for Quasi-Periodic Problems*
(`arXiv:2512.13631v1`):

* `erratum_even_grid_inconsistent`: even-grid (`N = 2`) inconsistency of `eq:time-spectral-D`.
* `erratum_algebraic_rate_no_log_false`: failure of the literal `eq:algebraic-rate` bound without
  a logarithmic factor on `C²(𝕋²)`.
-/

namespace Papers.arxiv_2512_13631

open scoped Matrix

noncomputable section

public section

/-! ### Erratum 1: Even-grid inconsistency of `eq:time-spectral-D` -/

/-- Erratum 1: on the even grid `N = 2`, the literal `eq:time-spectral-D` matrix fails to
annihilate constant functions (`(D₂ 1)_0 = 1/2 ≠ 0`), so the stacked differentiation operator
`ω₁ 𝓓₁ + ω₂ 𝓓₂` is inconsistent on constants for even grid sizes. -/
theorem erratum_even_grid_inconsistent :
    (spectralDiffMatrix 2).mulVec (fun _ ↦ (1 : ℝ)) 0 = 1 / 2 ∧
    (spectralDiffMatrix 2).mulVec (fun _ ↦ (1 : ℝ)) 0 ≠ 0 ∧
    ((1 : ℝ) • stackedDiff₁ 2 1 1 + (0 : ℝ) • stackedDiff₂ 2 1 1).mulVec
      (sampleTorus 2 1 (fun _ _ _ ↦ (1 : ℝ))) ≠ 0 := by
  have hval : (spectralDiffMatrix 2).mulVec (fun _ ↦ (1 : ℝ)) 0 = 1 / 2 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, spectralDiffMatrix_apply]
    have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
    simp only [ite_true, h01, ite_false, mul_one, zero_add]
    have hpow : (-1 : ℝ) ^ (((0 : Fin 2).val : ℤ) - ((1 : Fin 2).val : ℤ)) = -1 := by
      norm_num
    have harg :
        ((((0 : Fin 2).val : ℤ) : ℝ) - (((1 : Fin 2).val : ℤ) : ℝ)) * Real.pi / (2 : ℕ) =
        -(Real.pi / 2) := by norm_num; ring
    rw [hpow, harg, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  refine ⟨hval, by rw [hval]; norm_num, ?_⟩
  intro hzero
  have h0 := congr_fun hzero ((0, 0), 0)
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    one_mul, zero_mul, add_zero, stackedDiff₁_mulVec, sampleTorus_apply, Pi.zero_apply] at h0
  change (spectralDiffMatrix 2).mulVec (fun _ ↦ (1 : ℝ)) 0 = 0 at h0
  linarith

/-! #### Erratum 2: Lacunary `C²(𝕋²)` counterexample to `eq:algebraic-rate` without `log` -/

private def gBlock (K : ℕ) (θ : ℝ) : ℝ :=
  (2 / ((K + 1 : ℝ) ^ 2)) * Real.cos ((K + 1 : ℝ) * θ) *
    ∑ r ∈ Finset.Icc 1 (K / 2), Real.sin ((r : ℝ) * θ) / (r : ℝ)

private def gBlockDeriv (K : ℕ) (θ : ℝ) : ℝ :=
  (2 / ((K + 1 : ℝ) ^ 2)) *
    (-((K + 1 : ℝ)) * Real.sin ((K + 1 : ℝ) * θ) *
        (∑ r ∈ Finset.Icc 1 (K / 2), Real.sin ((r : ℝ) * θ) / (r : ℝ)) +
      Real.cos ((K + 1 : ℝ) * θ) *
        (∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * θ)))

private def gBlockDeriv2 (K : ℕ) (θ : ℝ) : ℝ :=
  (2 / ((K + 1 : ℝ) ^ 2)) *
    (-((K + 1 : ℝ) ^ 2) * Real.cos ((K + 1 : ℝ) * θ) *
        (∑ r ∈ Finset.Icc 1 (K / 2), Real.sin ((r : ℝ) * θ) / (r : ℝ)) -
      2 * (K + 1 : ℝ) * Real.sin ((K + 1 : ℝ) * θ) *
        (∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * θ)) -
      Real.cos ((K + 1 : ℝ) * θ) *
        (∑ r ∈ Finset.Icc 1 (K / 2), (r : ℝ) * Real.sin ((r : ℝ) * θ)))

private lemma hasDerivAt_gBlock (K : ℕ) (θ : ℝ) :
    HasDerivAt (gBlock K) (gBlockDeriv K θ) θ := by
  have hc : HasDerivAt (fun t : ℝ ↦ Real.cos ((K + 1 : ℝ) * t))
      (-((K + 1 : ℝ)) * Real.sin ((K + 1 : ℝ) * θ)) θ := by
    have h := (Real.hasDerivAt_cos ((K + 1 : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (K + 1 : ℝ))
    simpa [Function.comp_def] using h.congr_deriv (by ring)
  have hs : HasDerivAt
      (fun t : ℝ ↦ ∑ r ∈ Finset.Icc 1 (K / 2), Real.sin ((r : ℝ) * t) / (r : ℝ))
      (∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * θ)) θ := by
    refine HasDerivAt.fun_sum fun r hr ↦ ?_
    have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hr).1; omega)
    have h := ((Real.hasDerivAt_sin ((r : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (r : ℝ))).div_const (r : ℝ)
    simpa [Function.comp_def] using h.congr_deriv (by field_simp [hrne])
  have hmul := (hc.mul hs).const_mul (2 / ((K + 1 : ℝ) ^ 2))
  exact hmul.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [gBlock, mul_assoc])

private lemma hasDerivAt_gBlockDeriv (K : ℕ) (θ : ℝ) :
    HasDerivAt (gBlockDeriv K) (gBlockDeriv2 K θ) θ := by
  have hc : HasDerivAt (fun t : ℝ ↦ Real.cos ((K + 1 : ℝ) * t))
      (-((K + 1 : ℝ)) * Real.sin ((K + 1 : ℝ) * θ)) θ := by
    have h := (Real.hasDerivAt_cos ((K + 1 : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (K + 1 : ℝ))
    simpa [Function.comp_def] using h.congr_deriv (by ring)
  have hsn : HasDerivAt (fun t : ℝ ↦ Real.sin ((K + 1 : ℝ) * t))
      ((K + 1 : ℝ) * Real.cos ((K + 1 : ℝ) * θ)) θ := by
    have h := (Real.hasDerivAt_sin ((K + 1 : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (K + 1 : ℝ))
    simpa [Function.comp_def] using h.congr_deriv (by ring)
  have hs : HasDerivAt
      (fun t : ℝ ↦ ∑ r ∈ Finset.Icc 1 (K / 2), Real.sin ((r : ℝ) * t) / (r : ℝ))
      (∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * θ)) θ := by
    refine HasDerivAt.fun_sum fun r hr ↦ ?_
    have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hr).1; omega)
    have h := ((Real.hasDerivAt_sin ((r : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (r : ℝ))).div_const (r : ℝ)
    simpa [Function.comp_def] using h.congr_deriv (by field_simp [hrne])
  have hs' : HasDerivAt
      (fun t : ℝ ↦ ∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * t))
      (-(∑ r ∈ Finset.Icc 1 (K / 2), (r : ℝ) * Real.sin ((r : ℝ) * θ))) θ := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    have h := (Real.hasDerivAt_cos ((r : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (r : ℝ))
    simpa [Function.comp_def] using h.congr_deriv (by ring)
  have h1 := (hsn.const_mul (-((K + 1 : ℝ)))).mul hs
  have h2 := hc.mul hs'
  have hall := (h1.add h2).const_mul (2 / ((K + 1 : ℝ) ^ 2))
  refine (hall.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [gBlockDeriv])).congr_deriv ?_
  dsimp only [gBlockDeriv2]
  ring

private lemma abs_gBlock_le (K : ℕ) (θ : ℝ) :
    |gBlock K θ| ≤ 16 / ((K + 1 : ℝ) ^ 2) := by
  have ha : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have hpi : 1 + 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_d4]
  dsimp only [gBlock]
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ((K + 1 : ℝ) ^ 2))]
  calc (2 / ((K + 1 : ℝ) ^ 2)) * |Real.cos ((K + 1 : ℝ) * θ)| *
          |∑ r ∈ Finset.Icc 1 (K / 2), Real.sin ((r : ℝ) * θ) / (r : ℝ)|
      ≤ (2 / ((K + 1 : ℝ) ^ 2)) * 1 * 8 := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact (abs_sum_sin_div_le (K / 2) θ).trans hpi
    _ = 16 / ((K + 1 : ℝ) ^ 2) := by ring

private lemma abs_gBlockDeriv_le (K : ℕ) (θ : ℝ) :
    |gBlockDeriv K θ| ≤ 18 / (K + 1 : ℝ) := by
  have ha : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have hpi : 1 + 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_d4]
  have hcos_sum : |∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * θ)| ≤ (K + 1 : ℝ) := by
    calc |∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * θ)|
        ≤ ∑ r ∈ Finset.Icc 1 (K / 2), |Real.cos ((r : ℝ) * θ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.Icc 1 (K / 2), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ Real.abs_cos_le_one _
      _ = ((K / 2 : ℕ) : ℝ) := by simp [Nat.card_Icc]
      _ ≤ (K + 1 : ℝ) := by exact_mod_cast (by omega : K / 2 ≤ K + 1)
  dsimp only [gBlockDeriv]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ((K + 1 : ℝ) ^ 2))]
  have h1 : |-((K + 1 : ℝ)) * Real.sin ((K + 1 : ℝ) * θ) *
      (∑ r ∈ Finset.Icc 1 (K / 2), Real.sin ((r : ℝ) * θ) / (r : ℝ))| ≤ 8 * (K + 1 : ℝ) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos ha]
    calc (K + 1 : ℝ) * |Real.sin ((K + 1 : ℝ) * θ)| *
            |∑ r ∈ Finset.Icc 1 (K / 2), Real.sin ((r : ℝ) * θ) / (r : ℝ)|
        ≤ (K + 1 : ℝ) * 1 * 8 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact (abs_sum_sin_div_le (K / 2) θ).trans hpi
      _ = 8 * (K + 1 : ℝ) := by ring
  have h2 : |Real.cos ((K + 1 : ℝ) * θ) *
      (∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * θ))| ≤ (K + 1 : ℝ) := by
    rw [abs_mul]
    calc |Real.cos ((K + 1 : ℝ) * θ)| * |∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * θ)|
        ≤ 1 * (K + 1 : ℝ) := mul_le_mul (Real.abs_cos_le_one _) hcos_sum (abs_nonneg _) zero_le_one
      _ = (K + 1 : ℝ) := one_mul _
  have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
  calc (2 / ((K + 1 : ℝ) ^ 2)) *
          |-((K + 1 : ℝ)) * Real.sin ((K + 1 : ℝ) * θ) *
              (∑ r ∈ Finset.Icc 1 (K / 2), Real.sin ((r : ℝ) * θ) / (r : ℝ)) +
            Real.cos ((K + 1 : ℝ) * θ) *
              (∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * θ))|
      ≤ (2 / ((K + 1 : ℝ) ^ 2)) * (9 * (K + 1 : ℝ)) := by
        gcongr; linarith
    _ = 18 / (K + 1 : ℝ) := by field_simp [ne_of_gt ha]; ring

private lemma abs_gBlockDeriv2_le (K : ℕ) (θ : ℝ) :
    |gBlockDeriv2 K θ| ≤ 25 := by
  have ha : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have hpi : 1 + 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_d4]
  have hcos_sum : |∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * θ)| ≤ (K + 1 : ℝ) := by
    calc |∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * θ)|
        ≤ ∑ r ∈ Finset.Icc 1 (K / 2), |Real.cos ((r : ℝ) * θ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.Icc 1 (K / 2), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ Real.abs_cos_le_one _
      _ = ((K / 2 : ℕ) : ℝ) := by simp [Nat.card_Icc]
      _ ≤ (K + 1 : ℝ) := by exact_mod_cast (by omega : K / 2 ≤ K + 1)
  have hsin_sum : |∑ r ∈ Finset.Icc 1 (K / 2), (r : ℝ) * Real.sin ((r : ℝ) * θ)| ≤
      (K + 1 : ℝ) ^ 2 := by
    calc |∑ r ∈ Finset.Icc 1 (K / 2), (r : ℝ) * Real.sin ((r : ℝ) * θ)|
        ≤ ∑ r ∈ Finset.Icc 1 (K / 2), |(r : ℝ) * Real.sin ((r : ℝ) * θ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.Icc 1 (K / 2), (K + 1 : ℝ) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
          have hrle : (r : ℝ) ≤ (K + 1 : ℝ) := by
            have := (Finset.mem_Icc.mp hr).2; exact_mod_cast (by omega : r ≤ K + 1)
          calc (r : ℝ) * |Real.sin ((r : ℝ) * θ)| ≤ (r : ℝ) * 1 := by
                gcongr; exact Real.abs_sin_le_one _
            _ ≤ (K + 1 : ℝ) := by linarith
      _ = ((K / 2 : ℕ) : ℝ) * (K + 1 : ℝ) := by simp [Nat.card_Icc]; ring
      _ ≤ (K + 1 : ℝ) ^ 2 := by
          have hle : ((K / 2 : ℕ) : ℝ) ≤ (K + 1 : ℝ) := by exact_mod_cast (by omega : K / 2 ≤ K + 1)
          nlinarith
  dsimp only [gBlockDeriv2]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ((K + 1 : ℝ) ^ 2))]
  have h1 : |-((K + 1 : ℝ) ^ 2) * Real.cos ((K + 1 : ℝ) * θ) *
      (∑ r ∈ Finset.Icc 1 (K / 2), Real.sin ((r : ℝ) * θ) / (r : ℝ))| ≤
      8 * (K + 1 : ℝ) ^ 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos ha)]
    calc (K + 1 : ℝ) ^ 2 * |Real.cos ((K + 1 : ℝ) * θ)| *
            |∑ r ∈ Finset.Icc 1 (K / 2), Real.sin ((r : ℝ) * θ) / (r : ℝ)|
        ≤ (K + 1 : ℝ) ^ 2 * 1 * 8 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact (abs_sum_sin_div_le (K / 2) θ).trans hpi
      _ = 8 * (K + 1 : ℝ) ^ 2 := by ring
  have h2 : |2 * (K + 1 : ℝ) * Real.sin ((K + 1 : ℝ) * θ) *
      (∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * θ))| ≤ 2 * (K + 1 : ℝ) ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ha]
    calc 2 * (K + 1 : ℝ) * |Real.sin ((K + 1 : ℝ) * θ)| *
            |∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * θ)|
        ≤ 2 * (K + 1 : ℝ) * 1 * (K + 1 : ℝ) := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = 2 * (K + 1 : ℝ) ^ 2 := by ring
  have h3 : |Real.cos ((K + 1 : ℝ) * θ) *
      (∑ r ∈ Finset.Icc 1 (K / 2), (r : ℝ) * Real.sin ((r : ℝ) * θ))| ≤ (K + 1 : ℝ) ^ 2 := by
    rw [abs_mul]
    calc |Real.cos ((K + 1 : ℝ) * θ)| *
            |∑ r ∈ Finset.Icc 1 (K / 2), (r : ℝ) * Real.sin ((r : ℝ) * θ)|
        ≤ 1 * (K + 1 : ℝ) ^ 2 :=
          mul_le_mul (Real.abs_cos_le_one _) hsin_sum (abs_nonneg _) zero_le_one
      _ = (K + 1 : ℝ) ^ 2 := one_mul _
  have htri : |-((K + 1 : ℝ) ^ 2) * Real.cos ((K + 1 : ℝ) * θ) *
        (∑ r ∈ Finset.Icc 1 (K / 2), Real.sin ((r : ℝ) * θ) / (r : ℝ)) -
      2 * (K + 1 : ℝ) * Real.sin ((K + 1 : ℝ) * θ) *
        (∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * θ)) -
      Real.cos ((K + 1 : ℝ) * θ) *
        (∑ r ∈ Finset.Icc 1 (K / 2), (r : ℝ) * Real.sin ((r : ℝ) * θ))| ≤
      11 * (K + 1 : ℝ) ^ 2 := by
    have ht : |-((K + 1 : ℝ) ^ 2) * Real.cos ((K + 1 : ℝ) * θ) *
          (∑ r ∈ Finset.Icc 1 (K / 2), Real.sin ((r : ℝ) * θ) / (r : ℝ)) -
        2 * (K + 1 : ℝ) * Real.sin ((K + 1 : ℝ) * θ) *
          (∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * θ)) -
        Real.cos ((K + 1 : ℝ) * θ) *
          (∑ r ∈ Finset.Icc 1 (K / 2), (r : ℝ) * Real.sin ((r : ℝ) * θ))| ≤
        |-((K + 1 : ℝ) ^ 2) * Real.cos ((K + 1 : ℝ) * θ) *
          (∑ r ∈ Finset.Icc 1 (K / 2), Real.sin ((r : ℝ) * θ) / (r : ℝ))| +
        |2 * (K + 1 : ℝ) * Real.sin ((K + 1 : ℝ) * θ) *
          (∑ r ∈ Finset.Icc 1 (K / 2), Real.cos ((r : ℝ) * θ))| +
        |Real.cos ((K + 1 : ℝ) * θ) *
          (∑ r ∈ Finset.Icc 1 (K / 2), (r : ℝ) * Real.sin ((r : ℝ) * θ))| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    linarith
  calc (2 / ((K + 1 : ℝ) ^ 2)) * _ ≤ (2 / ((K + 1 : ℝ) ^ 2)) * (11 * (K + 1 : ℝ) ^ 2) := by
        gcongr
    _ = 22 := by field_simp [ne_of_gt ha]; ring
    _ ≤ 25 := by norm_num

private lemma gBlock_eq_sum_sin (K : ℕ) (θ : ℝ) :
    gBlock K θ = (1 / ((K + 1 : ℝ) ^ 2)) *
      ∑ r ∈ Finset.Icc 1 (K / 2),
        (Real.sin (((K + 1 + r : ℕ) : ℝ) * θ) -
          Real.sin (((K + 1 - r : ℕ) : ℝ) * θ)) / (r : ℝ) := by
  dsimp only [gBlock]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ K + 1 := by have := (Finset.mem_Icc.mp hr).2; omega
  have h1 : (((K + 1 + r : ℕ) : ℝ) * θ) = (K + 1 : ℝ) * θ + (r : ℝ) * θ := by push_cast; ring
  have h2 : (((K + 1 - r : ℕ) : ℝ) * θ) = (K + 1 : ℝ) * θ - (r : ℝ) * θ := by
    rw [Nat.cast_sub hrle]; push_cast; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

private lemma gBlock_diff_error_zero_of_le (K M : ℕ) (hKM : 2 * K ≤ M) :
    (∑ p : Fin (2 * M + 1),
      spectralDiffMatrix (2 * M + 1) ⟨0, by omega⟩ p *
        gBlock K (collocNode (2 * M + 1) p)) - gBlockDeriv K 0 = 0 := by
  have hd0 : gBlockDeriv K 0 = (2 / ((K + 1 : ℝ) ^ 2)) * ((K / 2 : ℕ) : ℝ) := by
    simp [gBlockDeriv, Nat.card_Icc]
  have hsum : ∑ p : Fin (2 * M + 1),
      spectralDiffMatrix (2 * M + 1) ⟨0, by omega⟩ p *
        gBlock K (collocNode (2 * M + 1) p) =
      (1 / ((K + 1 : ℝ) ^ 2)) * ∑ r ∈ Finset.Icc 1 (K / 2),
        (((K + 1 + r : ℕ) : ℝ) - ((K + 1 - r : ℕ) : ℝ)) / (r : ℝ) := by
    simp_rw [gBlock_eq_sum_sin, ← mul_assoc, mul_comm _ (1 / ((K + 1 : ℝ) ^ 2)), mul_assoc,
      ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr2 : r ≤ K / 2 := (Finset.mem_Icc.mp hr).2
    have hpull : ∑ p : Fin (2 * M + 1),
        spectralDiffMatrix (2 * M + 1) ⟨0, by omega⟩ p *
          ((Real.sin (((K + 1 + r : ℕ) : ℝ) * collocNode (2 * M + 1) p) -
            Real.sin (((K + 1 - r : ℕ) : ℝ) * collocNode (2 * M + 1) p)) / (r : ℝ)) =
        ((∑ p : Fin (2 * M + 1),
            spectralDiffMatrix (2 * M + 1) ⟨0, by omega⟩ p *
              Real.sin (((K + 1 + r : ℕ) : ℝ) * collocNode (2 * M + 1) p)) -
         (∑ p : Fin (2 * M + 1),
            spectralDiffMatrix (2 * M + 1) ⟨0, by omega⟩ p *
              Real.sin (((K + 1 - r : ℕ) : ℝ) * collocNode (2 * M + 1) p))) / (r : ℝ) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hpull, spectralDiffMatrix_mulVec_sin_alias_zero,
      spectralDiffMatrix_mulVec_sin_alias_zero]
    rw [centeredMod_eq_self M ((K + 1 + r : ℕ) : ℤ) (by rw [abs_of_nonneg (by omega)]; omega),
      centeredMod_eq_self M ((K + 1 - r : ℕ) : ℤ) (by rw [abs_of_nonneg (by omega)]; omega)]
    simp
  rw [hsum, hd0]
  have h2 : ∑ r ∈ Finset.Icc 1 (K / 2),
      (((K + 1 + r : ℕ) : ℝ) - ((K + 1 - r : ℕ) : ℝ)) / (r : ℝ) =
      2 * ((K / 2 : ℕ) : ℝ) := by
    have hterm : ∀ r ∈ Finset.Icc 1 (K / 2),
        (((K + 1 + r : ℕ) : ℝ) - ((K + 1 - r : ℕ) : ℝ)) / (r : ℝ) = 2 := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr2 : r ≤ K / 2 := (Finset.mem_Icc.mp hr).2
      have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega : r ≤ K + 1)]
      push_cast; field_simp [hrne]; ring
    rw [Finset.sum_congr rfl hterm]
    simp [Nat.card_Icc, mul_comm]
  rw [h2]; ring

private lemma gBlock_diff_error_self (K : ℕ) (hK : 2 ≤ K) :
    (∑ p : Fin (2 * K + 1),
      spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p *
        gBlock K (collocNode (2 * K + 1) p)) - gBlockDeriv K 0 =
      -(((2 * K + 1 : ℕ) : ℝ) / ((K + 1 : ℝ) ^ 2)) *
        ∑ r ∈ Finset.Icc 1 (K / 2), (1 : ℝ) / (r : ℝ) := by
  have hd0 : gBlockDeriv K 0 = (1 / ((K + 1 : ℝ) ^ 2)) *
      ∑ r ∈ Finset.Icc 1 (K / 2), (2 : ℝ) := by
    simp [gBlockDeriv, Nat.card_Icc]; ring
  have hsum : ∑ p : Fin (2 * K + 1),
      spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p *
        gBlock K (collocNode (2 * K + 1) p) =
      (1 / ((K + 1 : ℝ) ^ 2)) * ∑ r ∈ Finset.Icc 1 (K / 2),
        (2 - ((2 * K + 1 : ℕ) : ℝ) / (r : ℝ)) := by
    simp_rw [gBlock_eq_sum_sin, ← mul_assoc, mul_comm _ (1 / ((K + 1 : ℝ) ^ 2)), mul_assoc,
      ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr2 : r ≤ K / 2 := (Finset.mem_Icc.mp hr).2
    have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpull : ∑ p : Fin (2 * K + 1),
        spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p *
          ((Real.sin (((K + 1 + r : ℕ) : ℝ) * collocNode (2 * K + 1) p) -
            Real.sin (((K + 1 - r : ℕ) : ℝ) * collocNode (2 * K + 1) p)) / (r : ℝ)) =
        ((∑ p : Fin (2 * K + 1),
            spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p *
              Real.sin (((K + 1 + r : ℕ) : ℝ) * collocNode (2 * K + 1) p)) -
         (∑ p : Fin (2 * K + 1),
            spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p *
              Real.sin (((K + 1 - r : ℕ) : ℝ) * collocNode (2 * K + 1) p))) / (r : ℝ) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hpull, spectralDiffMatrix_mulVec_sin_alias_zero,
      spectralDiffMatrix_mulVec_sin_alias_zero]
    have hcm1 : centeredMod K ((K + 1 + r : ℕ) : ℤ) = (r : ℤ) - (K : ℤ) := by
      rw [centeredMod_def]
      have hmod : (((K + 1 + r : ℕ) : ℤ) + (K : ℤ)) % ((2 * K + 1 : ℕ) : ℤ) = (r : ℤ) := by
        have hrew : ((K + 1 + r : ℕ) : ℤ) + (K : ℤ) = (r : ℤ) + ((2 * K + 1 : ℕ) : ℤ) := by
          omega
        rw [hrew, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    have hcm2 : centeredMod K ((K + 1 - r : ℕ) : ℤ) = ((K + 1 - r : ℕ) : ℤ) :=
      centeredMod_eq_self K _ (by rw [abs_of_nonneg (by omega)]; omega)
    rw [hcm1, hcm2]
    have hsub : ((K + 1 - r : ℕ) : ℝ) = (K : ℝ) + 1 - (r : ℝ) := by
      rw [Nat.cast_sub (by omega : r ≤ K + 1)]; push_cast; ring
    simp only [Int.cast_sub, Int.cast_natCast, hsub]
    push_cast
    field_simp [hrne]
    ring
  rw [hsum, hd0, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [sub_sub_cancel_left, Finset.sum_neg_distrib]
  have hrew : ∑ r ∈ Finset.Icc 1 (K / 2), ((2 * K + 1 : ℕ) : ℝ) / (r : ℝ) =
      ((2 * K + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.Icc 1 (K / 2), (1 : ℝ) / (r : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hrew]; ring

private lemma harmonic_two_pow_ge (s : ℕ) :
    1 + (s : ℝ) / 2 ≤ ∑ r ∈ Finset.Icc (1 : ℕ) (2 ^ s), (1 : ℝ) / (r : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsplit : ∑ r ∈ Finset.Icc (1 : ℕ) (2 ^ (s + 1)), (1 : ℝ) / (r : ℝ) =
        (∑ r ∈ Finset.Icc (1 : ℕ) (2 ^ s), (1 : ℝ) / (r : ℝ)) +
        (∑ r ∈ Finset.Ico (2 ^ s + 1 : ℕ) (2 ^ (s + 1) + 1), (1 : ℝ) / (r : ℝ)) := by
      have hIcc : ∀ b : ℕ, Finset.Icc (1 : ℕ) b = Finset.Ico 1 (b + 1) := fun b ↦ by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc, hIcc,
        Finset.sum_Ico_consecutive _ (by have := Nat.one_le_two_pow (n := s); omega)
          (by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_succ s); omega)]
    rw [hsplit]
    have hblock : (1 : ℝ) / 2 ≤
        ∑ r ∈ Finset.Ico (2 ^ s + 1 : ℕ) (2 ^ (s + 1) + 1), (1 : ℝ) / (r : ℝ) := by
      have hpos : (0 : ℝ) < ((2 ^ (s + 1) : ℕ) : ℝ) := by positivity
      calc (1 : ℝ) / 2
          = ((2 ^ s : ℕ) : ℝ) * (1 / ((2 ^ (s + 1) : ℕ) : ℝ)) := by
              rw [pow_succ]; push_cast; field_simp [ne_of_gt hpos]
        _ = ∑ _r ∈ Finset.Ico (2 ^ s + 1 : ℕ) (2 ^ (s + 1) + 1),
              (1 : ℝ) / ((2 ^ (s + 1) : ℕ) : ℝ) := by
              simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              congr 1; exact_mod_cast (by rw [pow_succ]; omega)
        _ ≤ ∑ r ∈ Finset.Ico (2 ^ s + 1 : ℕ) (2 ^ (s + 1) + 1), (1 : ℝ) / (r : ℝ) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hr1 : 1 ≤ r :=
                le_trans (Nat.le_add_left 1 (2 ^ s)) (Finset.mem_Ico.mp hr).1
              have hr2 : r ≤ 2 ^ (s + 1) := by have := (Finset.mem_Ico.mp hr).2; omega
              exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
                (Nat.cast_le.mpr hr2)
    push_cast
    linarith

/-- Erratum 2: the literal `eq:algebraic-rate` bound `O(n₁^{1 - s} + n₂^{1 - s})` without a
logarithmic factor fails on `C²(𝕋²)` (`s = 2`). There exists a `2π`-periodic `C²` function `g`
generating a smooth solution of `SolvesTorusInvariance 1 (√2) f q⋆` whose odd-grid nodal
truncation error exceeds `C (n₁⁻¹ + n₂⁻¹)` for arbitrarily large odd grids `n₁, n₂`. -/
theorem erratum_algebraic_rate_no_log_false :
    ∃ g : ℝ → ℝ,
      Function.Periodic g (2 * Real.pi) ∧
      ContDiff ℝ 2 g ∧
      let qStar : ℝ → ℝ → Fin 1 → ℝ := fun θ₁ _ _ ↦ g θ₁
      let f : (Fin 1 → ℝ) → ℝ → ℝ → Fin 1 → ℝ := fun y θ₁ _ _ ↦ -(y 0) + deriv g θ₁ + g θ₁
      SolvesTorusInvariance 1 (Real.sqrt 2) f qStar ∧
      ∀ C : ℝ, ∀ N₀ : ℕ, ∃ n₁ n₂ : ℕ, Odd n₁ ∧ Odd n₂ ∧ N₀ ≤ n₁ ∧ N₀ ≤ n₂ ∧
        C * ((n₁ : ℝ) ^ (-1 : ℤ) + (n₂ : ℝ) ^ (-1 : ℤ)) <
          ‖nodalTruncationError n₁ n₂ 1 (Real.sqrt 2) f qStar‖ := by
  let K : ℕ → ℕ := fun j ↦ 2 ^ (4 ^ (j + 1))
  let u : ℕ → ℝ → ℝ := fun j θ ↦ (2 : ℝ)⁻¹ ^ j * gBlock (K j) θ
  let u₁ : ℕ → ℝ → ℝ := fun j θ ↦ (2 : ℝ)⁻¹ ^ j * gBlockDeriv (K j) θ
  let u₂ : ℕ → ℝ → ℝ := fun j θ ↦ (2 : ℝ)⁻¹ ^ j * gBlockDeriv2 (K j) θ
  let g : ℝ → ℝ := fun θ ↦ ∑' j : ℕ, u j θ
  let g₁ : ℝ → ℝ := fun θ ↦ ∑' j : ℕ, u₁ j θ
  let g₂ : ℝ → ℝ := fun θ ↦ ∑' j : ℕ, u₂ j θ
  have hsum_half : Summable fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hu_le : ∀ j θ, ‖u j θ‖ ≤ 16 * (2 : ℝ)⁻¹ ^ j := by
    intro j θ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    have hK1 : (1 : ℝ) ≤ (K j + 1 : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (K j + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (K j)]
      nlinarith
    have hb : |gBlock (K j) θ| ≤ 16 := (abs_gBlock_le (K j) θ).trans
      (div_le_self (by norm_num) hK1)
    calc (2 : ℝ)⁻¹ ^ j * |gBlock (K j) θ| ≤ (2 : ℝ)⁻¹ ^ j * 16 := by gcongr
      _ = 16 * (2 : ℝ)⁻¹ ^ j := by ring
  have hu₁_le : ∀ j θ, ‖u₁ j θ‖ ≤ 18 * (2 : ℝ)⁻¹ ^ j := by
    intro j θ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    have hb : |gBlockDeriv (K j) θ| ≤ 18 := (abs_gBlockDeriv_le (K j) θ).trans
      (div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (K j)]))
    calc (2 : ℝ)⁻¹ ^ j * |gBlockDeriv (K j) θ| ≤ (2 : ℝ)⁻¹ ^ j * 18 := by gcongr
      _ = 18 * (2 : ℝ)⁻¹ ^ j := by ring
  have hu₂_le : ∀ j θ, ‖u₂ j θ‖ ≤ 25 * (2 : ℝ)⁻¹ ^ j := by
    intro j θ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    calc (2 : ℝ)⁻¹ ^ j * |gBlockDeriv2 (K j) θ| ≤ (2 : ℝ)⁻¹ ^ j * 25 := by
          gcongr; exact abs_gBlockDeriv2_le (K j) θ
      _ = 25 * (2 : ℝ)⁻¹ ^ j := by ring
  have hsum_u : ∀ θ, Summable fun j ↦ u j θ := fun θ ↦
    Summable.of_norm_bounded (hsum_half.mul_left 16) (fun j ↦ hu_le j θ)
  have hsum_u₁ : ∀ θ, Summable fun j ↦ u₁ j θ := fun θ ↦
    Summable.of_norm_bounded (hsum_half.mul_left 18) (fun j ↦ hu₁_le j θ)
  have hg_deriv : ∀ θ, HasDerivAt g (g₁ θ) θ := fun θ ↦
    hasDerivAt_tsum (hsum_half.mul_left 18)
      (fun j t ↦ (hasDerivAt_gBlock (K j) t).const_mul ((2 : ℝ)⁻¹ ^ j))
      hu₁_le (hsum_u 0) θ
  have hg₁_deriv : ∀ θ, HasDerivAt g₁ (g₂ θ) θ := fun θ ↦
    hasDerivAt_tsum (hsum_half.mul_left 25)
      (fun j t ↦ (hasDerivAt_gBlockDeriv (K j) t).const_mul ((2 : ℝ)⁻¹ ^ j))
      hu₂_le (hsum_u₁ 0) θ
  have hg₂_cont : Continuous g₂ := by
    refine continuous_tsum (fun j ↦ ?_) (hsum_half.mul_left 25) hu₂_le
    dsimp only [u₂, gBlockDeriv2]
    fun_prop
  have hg_c2 : ContDiff ℝ 2 g := by
    have hdg : deriv g = g₁ := funext fun θ ↦ (hg_deriv θ).deriv
    have hdg₁ : deriv g₁ = g₂ := funext fun θ ↦ (hg₁_deriv θ).deriv
    have hg₁_c1 : ContDiff ℝ 1 g₁ :=
      contDiff_one_iff_deriv.mpr ⟨fun θ ↦ (hg₁_deriv θ).differentiableAt, by rwa [hdg₁]⟩
    exact (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun θ ↦ (hg_deriv θ).differentiableAt, by simp, by rwa [hdg]⟩
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro θ
    dsimp only [g, u, gBlock]
    refine tsum_congr fun j ↦ ?_
    have hcos : Real.cos ((K j + 1 : ℝ) * (θ + 2 * Real.pi)) = Real.cos ((K j + 1 : ℝ) * θ) := by
      have harg : (K j + 1 : ℝ) * (θ + 2 * Real.pi) =
          (K j + 1 : ℝ) * θ + ((K j + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [harg, Real.cos_add_nat_mul_two_pi]
    have hsin : ∀ r : ℕ, Real.sin ((r : ℝ) * (θ + 2 * Real.pi)) = Real.sin ((r : ℝ) * θ) := by
      intro r
      have harg : (r : ℝ) * (θ + 2 * Real.pi) = (r : ℝ) * θ + (r : ℝ) * (2 * Real.pi) := by ring
      rw [harg, Real.sin_add_nat_mul_two_pi]
    rw [hcos]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hsin r]
  refine ⟨g, hg_per, hg_c2, ?_, ?_⟩
  · rw [solvesTorusInvariance_iff, isDoublyPeriodic_iff]
    refine ⟨⟨fun _ θ₁ ↦ funext fun _ ↦ hg_per θ₁, fun _ _ ↦ rfl⟩,
      fun θ₁ θ₂ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
    · exact differentiableAt_pi.mpr fun _ ↦
        (hg_deriv θ₁).differentiableAt.comp (θ₁, θ₂) differentiableAt_fst
    · ext i; fin_cases i
      have hd1 : HasDerivAt (fun s : ℝ ↦ (fun _ : Fin 1 ↦ g s)) (fun _ ↦ deriv g θ₁) θ₁ :=
        hasDerivAt_pi.mpr fun _ ↦ (hg_deriv θ₁).differentiableAt.hasDerivAt
      simp [hd1.deriv]
  · intro C N₀
    have hKj_ge : ∀ j : ℕ, 16 ≤ K j := by
      intro j
      have h4 : 4 ≤ 4 ^ (j + 1) := by
        calc 4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact (by norm_num : 16 = 2 ^ 4) ▸ Nat.pow_le_pow_right (by norm_num) h4
    have hK_grow : ∀ j : ℕ, 2 * K j + 1 ≥ j := by
      intro j
      have : j ≤ 4 ^ (j + 1) := by
        calc j ≤ 2 ^ j := le_of_lt Nat.lt_two_pow_self
          _ ≤ 4 ^ j := Nat.pow_le_pow_left (by norm_num) j
          _ ≤ 4 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)
      have : 4 ^ (j + 1) ≤ K j := le_of_lt Nat.lt_two_pow_self
      omega
    obtain ⟨j₀, hj₀⟩ := exists_nat_gt (max (2 * C) (N₀ : ℝ))
    let j : ℕ := max j₀ N₀
    let N : ℕ := 2 * K j + 1
    have hN_ge : N₀ ≤ N := le_trans (le_max_right j₀ N₀) (hK_grow j)
    refine ⟨N, N, ⟨K j, rfl⟩, ⟨K j, rfl⟩, hN_ge, hN_ge, ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let err : ℕ → ℝ := fun i ↦
      (2 : ℝ)⁻¹ ^ i *
        ((∑ p : Fin N, spectralDiffMatrix N ⟨0, by omega⟩ p * gBlock (K i) (collocNode N p)) -
          gBlockDeriv (K i) 0)
    have hnodal : nodalTruncationError N N 1 (Real.sqrt 2)
        (fun (y : Fin 1 → ℝ) θ₁ _ _ ↦ -(y 0) + deriv g θ₁ + g θ₁) (fun θ₁ _ _ ↦ g θ₁)
        ((⟨0, by omega⟩, ⟨0, by omega⟩), 0) = ∑' i : ℕ, err i := by
      have hsol : SolvesTorusInvariance 1 (Real.sqrt 2)
          (fun (y : Fin 1 → ℝ) θ₁ _ _ ↦ -(y 0) + deriv g θ₁ + g θ₁) (fun θ₁ _ _ ↦ g θ₁) := by
        rw [solvesTorusInvariance_iff, isDoublyPeriodic_iff]
        refine ⟨⟨fun _ θ₁ ↦ funext fun _ ↦ hg_per θ₁, fun _ _ ↦ rfl⟩,
          fun θ₁ θ₂ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
        · exact differentiableAt_pi.mpr fun _ ↦
            (hg_deriv θ₁).differentiableAt.comp (θ₁, θ₂) differentiableAt_fst
        · ext a; fin_cases a
          have hd1 : HasDerivAt (fun s : ℝ ↦ (fun _ : Fin 1 ↦ g s)) (fun _ ↦ deriv g θ₁) θ₁ :=
            hasDerivAt_pi.mpr fun _ ↦ (hg_deriv θ₁).differentiableAt.hasDerivAt
          simp [hd1.deriv]
      rw [nodalTruncationError_eq_diff_errors hsol ⟨0, by omega⟩ ⟨0, by omega⟩ 0]
      have hconst_diff : (∑ r : Fin N, spectralDiffMatrix N ⟨0, by omega⟩ r *
            g (collocNode N ⟨0, by omega⟩)) -
          deriv (fun _ : ℝ ↦ (fun _ : Fin 1 ↦ g (collocNode N ⟨0, by omega⟩)))
            (collocNode N ⟨0, by omega⟩) 0 = 0 := by
        rw [← Finset.sum_mul, spectralDiffMatrix_row_sum_zero_odd ⟨K j, rfl⟩, zero_mul,
          deriv_const, Pi.zero_apply, sub_zero]
      rw [hconst_diff, mul_zero, add_zero, one_mul]
      have hd_pi : HasDerivAt (fun s : ℝ ↦ (fun _ : Fin 1 ↦ g s)) (fun _ ↦ g₁ 0) 0 :=
        hasDerivAt_pi.mpr fun _ ↦ hg_deriv 0
      have hcol0 : collocNode N ⟨0, by omega⟩ = 0 := by simp [collocNode_def]
      rw [hcol0, hd_pi.deriv]
      have hswap : ∑ p : Fin N, spectralDiffMatrix N ⟨0, by omega⟩ p * g (collocNode N p) =
          ∑' i : ℕ, ∑ p : Fin N, spectralDiffMatrix N ⟨0, by omega⟩ p * u i (collocNode N p) := by
        dsimp only [g]
        simp_rw [← tsum_mul_left]
        exact (Summable.tsum_finsetSum fun p _ ↦
          (hsum_u (collocNode N p)).mul_left _).symm
      rw [hswap]
      have hsum1 : Summable fun i ↦ ∑ p : Fin N,
          spectralDiffMatrix N ⟨0, by omega⟩ p * u i (collocNode N p) :=
        summable_sum fun p _ ↦ (hsum_u (collocNode N p)).mul_left _
      rw [← hsum1.tsum_sub (hsum_u₁ 0)]
      refine tsum_congr fun i ↦ ?_
      dsimp only [err, u, u₁]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hsum_err : Summable err := by
      have h1 : Summable fun i ↦ ∑ p : Fin N,
          spectralDiffMatrix N ⟨0, by omega⟩ p * u i (collocNode N p) :=
        summable_sum fun p _ ↦ (hsum_u (collocNode N p)).mul_left _
      have heq : err = fun i ↦ (∑ p : Fin N,
          spectralDiffMatrix N ⟨0, by omega⟩ p * u i (collocNode N p)) - u₁ i 0 := by
        ext i; dsimp only [err, u, u₁]
        rw [mul_sub, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [heq]
      exact h1.sub (hsum_u₁ 0)
    have herr_lt : ∀ i < j, err i = 0 := by
      intro i hij
      dsimp only [err]
      have h2K : 2 * K i ≤ K j := by
        have h4 : 4 ^ (i + 1) + 1 ≤ 4 ^ (j + 1) := by
          have hpow : 4 ^ (i + 1) * 4 ≤ 4 ^ (j + 1) := by
            rw [← pow_succ]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          have hpos : 1 ≤ 4 ^ (i + 1) := Nat.one_le_pow _ _ (by norm_num)
          omega
        calc 2 * K i = 2 ^ (4 ^ (i + 1) + 1) := by
              dsimp only [K]; rw [pow_succ (2 : ℕ), mul_comm]
          _ ≤ 2 ^ (4 ^ (j + 1)) := Nat.pow_le_pow_right (by norm_num) h4
      rw [gBlock_diff_error_zero_of_le (K i) (K j) h2K, mul_zero]
    have herr_eq : err j ≤ -(2 * (2 : ℝ) ^ j / (N : ℝ)) := by
      dsimp only [err]
      rw [gBlock_diff_error_self (K j) (by have := hKj_ge j; omega)]
      have hH : 2 * (4 : ℝ) ^ j ≤ ∑ r ∈ Finset.Icc 1 (K j / 2), (1 : ℝ) / (r : ℝ) := by
        have hdiv : K j / 2 = 2 ^ (4 ^ (j + 1) - 1) := by
          dsimp only [K]
          have hpos : 1 ≤ 4 ^ (j + 1) := Nat.one_le_pow _ _ (by norm_num)
          have hrew : 2 ^ (4 ^ (j + 1)) = 2 ^ (4 ^ (j + 1) - 1) * 2 := by
            rw [← pow_succ, Nat.sub_add_cancel hpos]
          rw [hrew, Nat.mul_div_cancel _ (by norm_num)]
        rw [hdiv]
        have hh := harmonic_two_pow_ge (4 ^ (j + 1) - 1)
        have hcast : ((4 ^ (j + 1) - 1 : ℕ) : ℝ) = 4 * (4 : ℝ) ^ j - 1 := by
          rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), pow_succ]; push_cast; ring
        rw [hcast] at hh
        linarith
      have hfrac : 1 / (N : ℝ) ≤ (N : ℝ) / ((K j + 1 : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ hNpos (by positivity)]
        have hN_cast : (N : ℝ) = 2 * (K j : ℝ) + 1 := by push_cast [N]; ring
        rw [hN_cast]; nlinarith
      have hprod : (2 : ℝ)⁻¹ ^ j * ((N : ℝ) / ((K j + 1 : ℝ) ^ 2)) *
          (∑ r ∈ Finset.Icc 1 (K j / 2), (1 : ℝ) / (r : ℝ)) ≥
          2 * (2 : ℝ) ^ j / (N : ℝ) := by
        have hpow : (2 : ℝ)⁻¹ ^ j * (2 * (4 : ℝ) ^ j) = 2 * (2 : ℝ) ^ j := by
          have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
            rw [← mul_pow]; norm_num
          rw [h4, inv_pow]
          have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp [h2ne]
        calc 2 * (2 : ℝ) ^ j / (N : ℝ)
            = (2 : ℝ)⁻¹ ^ j * (1 / (N : ℝ)) * (2 * (4 : ℝ) ^ j) := by
                rw [← hpow]; ring
          _ ≤ (2 : ℝ)⁻¹ ^ j * ((N : ℝ) / ((K j + 1 : ℝ) ^ 2)) *
                (∑ r ∈ Finset.Icc 1 (K j / 2), (1 : ℝ) / (r : ℝ)) := by
                gcongr
      linarith
    have hD_row : ∑ p : Fin N, |spectralDiffMatrix N ⟨0, by omega⟩ p| ≤ (N : ℝ) ^ 2 := by
      have h3 : 3 ≤ N := by have := hKj_ge j; omega
      have hle := spectralDiffMatrix_row_abs_sum_le ⟨K j, rfl⟩ h3 ⟨0, by omega⟩
      have hlog : Real.log (N : ℝ) ≤ (N : ℝ) :=
        (Real.log_le_sub_one_of_pos hNpos).trans (by linarith)
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h3
      calc ∑ p : Fin N, |spectralDiffMatrix N ⟨0, by omega⟩ p|
          ≤ ((N : ℝ) / 2) * (1 + Real.log (N : ℝ)) := hle
        _ ≤ ((N : ℝ) / 2) * (1 + (N : ℝ)) := by gcongr
        _ ≤ (N : ℝ) ^ 2 := by nlinarith
    have herr_gt : ∀ i, j + 1 ≤ i → |err i| ≤ (2 : ℝ)⁻¹ ^ i * (1 / (N : ℝ)) := by
      intro i hi
      dsimp only [err]
      rw [abs_mul, abs_of_pos (by positivity)]
      gcongr
      have hKi_ge : (K j : ℝ) ^ 4 ≤ (K i : ℝ) := by
        have h4 : 4 * 4 ^ (j + 1) ≤ 4 ^ (i + 1) := by
          rw [mul_comm, ← pow_succ]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hnat : (K j) ^ 4 ≤ K i := by
          dsimp only [K]
          rw [← pow_mul, mul_comm (4 ^ (j + 1)) 4]
          exact Nat.pow_le_pow_right (by norm_num) h4
        exact_mod_cast hnat
      have hKj16 : (16 : ℝ) ≤ (K j : ℝ) := Nat.cast_le.mpr (hKj_ge j)
      have hNle : (N : ℝ) ≤ 3 * (K j : ℝ) := by
        have hN_cast : (N : ℝ) = 2 * (K j : ℝ) + 1 := by push_cast [N]; ring
        linarith
      have hKi_pos : (0 : ℝ) < (K i + 1 : ℝ) := by positivity
      have hb1 : |∑ p : Fin N, spectralDiffMatrix N ⟨0, by omega⟩ p *
          gBlock (K i) (collocNode N p)| ≤ 1 / (2 * (N : ℝ)) := by
        calc |∑ p : Fin N, spectralDiffMatrix N ⟨0, by omega⟩ p *
              gBlock (K i) (collocNode N p)|
            ≤ ∑ p : Fin N, |spectralDiffMatrix N ⟨0, by omega⟩ p *
                gBlock (K i) (collocNode N p)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p : Fin N, |spectralDiffMatrix N ⟨0, by omega⟩ p| *
                (16 / ((K i + 1 : ℝ) ^ 2)) := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_gBlock_le (K i) _) (abs_nonneg _)
          _ = (∑ p : Fin N, |spectralDiffMatrix N ⟨0, by omega⟩ p|) *
                (16 / ((K i + 1 : ℝ) ^ 2)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (N : ℝ) ^ 2 * (16 / ((K i + 1 : ℝ) ^ 2)) := by gcongr
          _ ≤ 1 / (2 * (N : ℝ)) := by
              rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hKi_pos) (by positivity)]
              have hN3 : (N : ℝ) ^ 3 ≤ 27 * (K j : ℝ) ^ 3 := by
                calc (N : ℝ) ^ 3 ≤ (3 * (K j : ℝ)) ^ 3 := by gcongr
                  _ = 27 * (K j : ℝ) ^ 3 := by ring
              have hKi2 : (K j : ℝ) ^ 8 ≤ (K i + 1 : ℝ) ^ 2 := by
                have h1 : (K j : ℝ) ^ 4 ≤ (K i + 1 : ℝ) := by linarith
                have h2 : ((K j : ℝ) ^ 4) ^ 2 ≤ (K i + 1 : ℝ) ^ 2 := by gcongr
                linarith [show ((K j : ℝ) ^ 4) ^ 2 = (K j : ℝ) ^ 8 by ring]
              have hpow : 32 * (27 * (K j : ℝ) ^ 3) ≤ (K j : ℝ) ^ 8 := by
                have h5 : (16 : ℝ) ^ 5 ≤ (K j : ℝ) ^ 5 := by gcongr
                have hpos3 : (0 : ℝ) ≤ (K j : ℝ) ^ 3 := by positivity
                nlinarith [show (16 : ℝ) ^ 5 = 1048576 by norm_num,
                  show (K j : ℝ) ^ 8 = (K j : ℝ) ^ 3 * (K j : ℝ) ^ 5 by ring]
              nlinarith
      have hb2 : |gBlockDeriv (K i) 0| ≤ 1 / (2 * (N : ℝ)) := by
        refine (abs_gBlockDeriv_le (K i) 0).trans ?_
        rw [div_le_div_iff₀ hKi_pos (by positivity)]
        have h3 : (16 : ℝ) ^ 3 ≤ (K j : ℝ) ^ 3 := by gcongr
        nlinarith [show (16 : ℝ) ^ 3 = 4096 by norm_num,
          show (K j : ℝ) ^ 4 = (K j : ℝ) * (K j : ℝ) ^ 3 by ring]
      exact (abs_sub _ _).trans (by
        have hhalf : 1 / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) = 1 / (N : ℝ) := by ring
        linarith)
    have hsplit_tsum : ∑' i : ℕ, err i =
        err j + ∑' m : ℕ, err (m + (j + 1)) := by
      have h1 := (hsum_err.sum_add_tsum_nat_add (j + 1)).symm
      rw [h1]
      congr 1
      rw [Finset.sum_range_succ]
      have h0 : ∑ i ∈ Finset.range j, err i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ herr_lt i (Finset.mem_range.mp hi)
      rw [h0, zero_add]
    have htail_bound : |∑' m : ℕ, err (m + (j + 1))| ≤ 1 / (N : ℝ) := by
      have hsum_shift : Summable fun m : ℕ ↦ err (m + (j + 1)) :=
        (summable_nat_add_iff (j + 1)).mpr hsum_err
      have hdom : Summable fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + (j + 1)) * (1 / (N : ℝ)) :=
        ((summable_nat_add_iff (j + 1)).mpr hsum_half).mul_right _
      have hnorm : ‖∑' m : ℕ, err (m + (j + 1))‖ ≤
          ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + (j + 1)) * (1 / (N : ℝ)) := by
        calc ‖∑' m : ℕ, err (m + (j + 1))‖
            ≤ ∑' m : ℕ, ‖err (m + (j + 1))‖ :=
              norm_tsum_le_tsum_norm hsum_shift.norm
          _ ≤ ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + (j + 1)) * (1 / (N : ℝ)) :=
              Summable.tsum_le_tsum (fun m ↦ herr_gt (m + (j + 1)) (by omega))
                hsum_shift.norm hdom
      rw [Real.norm_eq_abs] at hnorm
      have hgeom : ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + (j + 1)) * (1 / (N : ℝ)) =
          (2 : ℝ)⁻¹ ^ j * (1 / (N : ℝ)) := by
        have hrew : (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + (j + 1)) * (1 / (N : ℝ))) =
            fun m ↦ ((2 : ℝ)⁻¹ ^ (j + 1) * (1 / (N : ℝ))) * ((1 : ℝ) / 2) ^ m := by
          ext m; rw [pow_add, one_div]; ring
        rw [hrew, tsum_mul_left, hasSum_geometric_two.tsum_eq, pow_succ]
        ring
      rw [hgeom] at hnorm
      have hle1 : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact hnorm.trans (by nlinarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity])
    have hlow : (2 : ℝ) ^ j / (N : ℝ) ≤ |∑' i : ℕ, err i| := by
      rw [hsplit_tsum]
      have hneg : err j + ∑' m : ℕ, err (m + (j + 1)) ≤ -((2 : ℝ) ^ j / (N : ℝ)) := by
        have htail_le : ∑' m : ℕ, err (m + (j + 1)) ≤ 1 / (N : ℝ) :=
          (le_abs_self _).trans htail_bound
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hdiv : 1 / (N : ℝ) ≤ (2 : ℝ) ^ j / (N : ℝ) := by gcongr
        have h2_eq : -(2 * (2 : ℝ) ^ j / (N : ℝ)) + (2 : ℝ) ^ j / (N : ℝ) =
            -((2 : ℝ) ^ j / (N : ℝ)) := by ring
        linarith
      have habs : -(err j + ∑' m : ℕ, err (m + (j + 1))) ≤ |err j + ∑' m : ℕ, err (m + (j + 1))| :=
        neg_le_abs _
      linarith
    have hC_lt : 2 * C < (2 : ℝ) ^ j := by
      have hj_gt : 2 * C < (j : ℝ) := lt_of_le_of_lt (le_max_left _ _)
        (lt_of_lt_of_le hj₀ (Nat.cast_le.mpr (le_max_left j₀ N₀)))
      have hj2 : (j : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
      linarith
    have hcoord_le : |nodalTruncationError N N 1 (Real.sqrt 2)
        (fun (y : Fin 1 → ℝ) θ₁ _ _ ↦ -(y 0) + deriv g θ₁ + g θ₁) (fun θ₁ _ _ ↦ g θ₁)
        ((⟨0, by omega⟩, ⟨0, by omega⟩), 0)| ≤
        ‖nodalTruncationError N N 1 (Real.sqrt 2)
          (fun (y : Fin 1 → ℝ) θ₁ _ _ ↦ -(y 0) + deriv g θ₁ + g θ₁) (fun θ₁ _ _ ↦ g θ₁)‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm
        (nodalTruncationError N N 1 (Real.sqrt 2)
          (fun (y : Fin 1 → ℝ) θ₁ _ _ ↦ -(y 0) + deriv g θ₁ + g θ₁) (fun θ₁ _ _ ↦ g θ₁))
        ((⟨0, by omega⟩, ⟨0, by omega⟩), 0)
    have hpow_neg1 : C * ((N : ℝ) ^ (-1 : ℤ) + (N : ℝ) ^ (-1 : ℤ)) = 2 * C / (N : ℝ) := by
      rw [zpow_neg_one]; ring
    rw [hpow_neg1]
    calc 2 * C / (N : ℝ) < (2 : ℝ) ^ j / (N : ℝ) := by gcongr
      _ ≤ |∑' i : ℕ, err i| := hlow
      _ = |nodalTruncationError N N 1 (Real.sqrt 2)
            (fun y θ₁ _ _ ↦ -(y 0) + deriv g θ₁ + g θ₁) (fun θ₁ _ _ ↦ g θ₁)
            ((⟨0, by omega⟩, ⟨0, by omega⟩), 0)| := by rw [hnodal]
      _ ≤ ‖nodalTruncationError N N 1 (Real.sqrt 2)
            (fun y θ₁ _ _ ↦ -(y 0) + deriv g θ₁ + g θ₁) (fun θ₁ _ _ ↦ g θ₁)‖ := hcoord_le


end

end

end Papers.arxiv_2512_13631
