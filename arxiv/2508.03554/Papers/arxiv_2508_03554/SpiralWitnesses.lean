module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Cieślak, Piotr Kokocki,
   Przemysław Kosewski, "Uniqueness problem for Prandtl spirals", arXiv:2508.03554,
   https://arxiv.org/abs/2508.03554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2508_03554.MultiStripAlgebra

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Non-Vacuity Witnesses for Single and Multi-Spiral Flows

Explicit non-degenerate solutions to the single-spiral and multi-spiral discrete
pressure-matching equations at spiral slopes `a = 1` (`μ = 0`, exhibiting the artificial sine
pole in the trigonometric strip formula) and `a = 2` (`μ > 0`, `g > 0`).

## Source correspondence
In `Prandtl_conformal_508.tex` (arXiv:2508.03554v1):
* Sec. 4–5:
  `singleSpiral_witness_a_one`, `singleWitnessTwoG`, `singleWitnessTwoMu`,
  `singleSpiral_witness_a_two`.
* Sec. 7–8: `multiSpiral_witness_a_one`, `multiWitnessTwoGVal`,
  `multiWitnessTwoMu`, `multiSpiral_witness_a_two`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace Papers.arxiv_2508_03554
noncomputable section

private lemma exp_sub_exp_neg_norm_sq (z : ℂ) : ‖Complex.exp z - Complex.exp (-z)‖ ^ 2 =
    Real.exp (2 * z.re) + Real.exp (-2 * z.re) - 2 * Real.cos (2 * z.im) := by
  have hre : (Complex.exp z - Complex.exp (-z)).re =
      (Real.exp z.re - Real.exp (-z.re)) * Real.cos z.im := by simp [Complex.exp_re]; ring
  have him : (Complex.exp z - Complex.exp (-z)).im =
      (Real.exp z.re + Real.exp (-z.re)) * Real.sin z.im := by simp [Complex.exp_im]; ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Real.cos_two_mul',
    show Real.exp (2 * z.re) = Real.exp z.re ^ 2 by rw [sq, ← Real.exp_add, two_mul],
    show Real.exp (-2 * z.re) = Real.exp (-z.re) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf]
  have h0 : Real.exp z.re * Real.exp (-z.re) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (Real.exp z.re ^ 2 + Real.exp (-z.re) ^ 2) * (Real.cos_sq_add_sin_sq z.im) -
    2 * (Real.cos z.im ^ 2 - Real.sin z.im ^ 2) * h0

private lemma exp_sub_exp_neg_ne_zero_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) :
    Complex.exp z - Complex.exp (-z) ≠ 0 := fun h ↦ by
  have hn := congrArg norm (sub_eq_zero.mp h); simp only [Complex.norm_exp, Complex.neg_re] at hn
  exact hz (by linarith [Real.exp_injective hn])

private lemma tanh_pi_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma pi_paramA_one_eq :
    Real.pi * spiralParamA 1 = -(Real.pi : ℂ) - Real.pi * Complex.I := by
  rw [show spiralParamA 1 = -1 - Complex.I by
    rw [spiralParamA_def, div_eq_iff (spiralParamA_add_I_ne_zero 1)]
    push_cast; ring_nf; simp; ring]; ring

private lemma cosh_pi_paramA_one :
    Complex.cosh (Real.pi * spiralParamA 1) = -(Real.cosh Real.pi : ℂ) := by
  rw [pi_paramA_one_eq, show -(Real.pi : ℂ) - Real.pi * Complex.I =
      -((Real.pi : ℂ) + Real.pi * Complex.I) by ring,
    Complex.cosh_neg, Complex.cosh_add_pi_mul_I, ← Complex.ofReal_cosh]

private lemma sinh_pi_paramA_one :
    Complex.sinh (Real.pi * spiralParamA 1) = (Real.sinh Real.pi : ℂ) := by
  rw [pi_paramA_one_eq, show -(Real.pi : ℂ) - Real.pi * Complex.I =
      -((Real.pi : ℂ) + Real.pi * Complex.I) by ring,
    Complex.sinh_neg, Complex.sinh_add_pi_mul_I, neg_neg, ← Complex.ofReal_sinh]

private lemma witness_two_complex_eq (Epos Eneg s D₂ : ℝ) (hd : Epos - Eneg - s ≠ 0)
    (hD : D₂ ≠ 0) :
    ((5 - 2 * (-5 * s / (2 * (Epos - Eneg - s))) : ℝ) : ℂ) +
        ((4 * (-5 * s / (2 * (Epos - Eneg - s))) : ℝ) : ℂ) * Complex.I =
      -(8 * (5 * D₂ / (8 * (Epos - Eneg - s))) : ℝ) *
        ((((Eneg - Epos : ℝ) : ℂ) - ((2 * -s : ℝ) : ℂ) * Complex.I) / (D₂ : ℂ)) := by
  have hmul : ∀ a c d D : ℝ, (a : ℂ) * (((c : ℂ) - (d : ℂ) * Complex.I) / (D : ℂ)) =
      ((a * c / D : ℝ) : ℂ) + ((-a * d / D : ℝ) : ℂ) * Complex.I := fun a c d D ↦ by
    apply Complex.ext <;> simp <;> ring
  rw [← Complex.ofReal_neg, hmul]
  have hre : 5 - 2 * (-5 * s / (2 * (Epos - Eneg - s))) =
      -(8 * (5 * D₂ / (8 * (Epos - Eneg - s)))) * (Eneg - Epos) / D₂ := by
    field_simp [hd, hD]; ring
  have him : 4 * (-5 * s / (2 * (Epos - Eneg - s))) =
      -(-(8 * (5 * D₂ / (8 * (Epos - Eneg - s))))) * (2 * -s) / D₂ := by
    field_simp [hd, hD]; ring
  rw [hre, him]

/-- Single-spiral witness at `a = 1`, `μ = 0`, `g = tanh π`. -/
theorem singleSpiral_witness_a_one :
    (0 : ℝ) < 1 ∧ Real.tanh Real.pi ≠ 0 ∧ singlePressureDiscCond 1 0 (Real.tanh Real.pi) ∧
      singleImagPressureCond 1 0 (Real.tanh Real.pi) ∧
      Real.sin (4 * Real.pi * 1 ^ 2 / (1 + 1 ^ 2)) = 0 ∧
      singleStripVelNonSing 1 (Real.tanh Real.pi) 0 ≠ 0 ∧ singleStripVelC 1 0 0 = 0 := by
  have htanh := tanh_pi_pos Real.pi_pos
  have hcoth : Complex.coth (Real.pi * spiralParamA 1) = -((Real.tanh Real.pi)⁻¹ : ℂ) := by
    have hth : (Real.tanh Real.pi)⁻¹ = Real.cosh Real.pi / Real.sinh Real.pi := by
      rw [Real.tanh_eq_sinh_div_cosh, inv_div]
    rw [Complex.coth_def, cosh_pi_paramA_one, sinh_pi_paramA_one, neg_div, ← Complex.ofReal_div,
      ← hth, Complex.ofReal_inv]
  have hdisc : singlePressureDiscCond 1 0 (Real.tanh Real.pi) := by
    have hlhs : (((1 : ℝ) : ℂ) ^ 2 + 1 - 2 * ((0 : ℝ) : ℂ) +
        ((2 * (1 : ℝ) * (0 : ℝ) : ℝ) : ℂ) * Complex.I) = 2 := by norm_num
    have hneg : -((2 * (1 : ℝ) ^ 2 * Real.tanh Real.pi : ℝ) : ℂ) *
        -(((Real.tanh Real.pi) : ℂ)⁻¹) = 2 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        neg_mul_neg, one_pow, mul_one, mul_assoc, mul_inv_cancel₀ htanh.ne', mul_one,
        Complex.ofReal_ofNat]
    rw [singlePressureDiscCond_def, hcoth, hlhs]; exact hneg.symm
  have hsin : Real.sin (4 * Real.pi * 1 ^ 2 / (1 + 1 ^ 2)) = 0 := by
    rw [show (4 * Real.pi * (1 : ℝ) ^ 2 / (1 + 1 ^ 2)) = 2 * Real.pi by ring, Real.sin_two_pi]
  have hvel_ne : singleStripVelNonSing 1 (Real.tanh Real.pi) 0 ≠ 0 := by
    intro hz
    have hA1 : singleCoeffA₁ 1 (Real.tanh Real.pi) = 0 := by
      simpa [singleStripVelNonSing_im] using congrArg Complex.im hz
    have hre1 : 2 * Real.pi * (spiralParamA 1).re = -2 * Real.pi := by rw [spiralParamA_re]; ring
    have him1 : 2 * Real.pi * (spiralParamA 1).im = -(2 * Real.pi) := by
      rw [spiralParamA_im]; ring
    rw [singleCoeffA₁_def, hre1, him1, Real.cos_neg, Real.cos_two_pi] at hA1
    have hnum := (div_eq_zero_iff.mp hA1).resolve_right (spiralDenomD_pos one_pos).ne'
    have hexp_lt : Real.exp (-2 * Real.pi) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    exact mul_ne_zero (mul_ne_zero (by norm_num) htanh.ne') (by linarith) hnum
  exact ⟨one_pos, htanh.ne', hdisc, hdisc.im_eq one_pos, hsin, hvel_ne,
    by apply Complex.ext <;> simp⟩

/-- Explicit circulation parameter `g > 0` for the single-spiral witness at `a = 2`. -/
def singleWitnessTwoG : ℝ := 5 * spiralDenomD 2 /
  (8 * (Real.exp (8 * Real.pi / 5) - Real.exp (-8 * Real.pi / 5) - Real.sin (16 * Real.pi / 5)))

/-- Explicit self-similarity exponent `μ > 0` for the single-spiral witness at `a = 2`. -/
def singleWitnessTwoMu : ℝ := -5 * Real.sin (16 * Real.pi / 5) /
  (2 * (Real.exp (8 * Real.pi / 5) - Real.exp (-8 * Real.pi / 5) - Real.sin (16 * Real.pi / 5)))

/-- Single-spiral witness at `a = 2`: `singleWitnessTwoMu > 0` and `singleWitnessTwoG > 0`
explicitly solve `singlePressureDiscCond 2` with `sin(4π * 2^2 / (1 + 2^2)) ≠ 0`. -/
theorem singleSpiral_witness_a_two :
    (0 : ℝ) < 2 ∧ 0 < singleWitnessTwoMu ∧ 0 < singleWitnessTwoG ∧
      singlePressureDiscCond 2 singleWitnessTwoMu singleWitnessTwoG ∧
      singleImagPressureCond 2 singleWitnessTwoMu singleWitnessTwoG ∧
      Real.sin (4 * Real.pi * 2 ^ 2 / (1 + 2 ^ 2)) ≠ 0 := by
  have hsin_neg : Real.sin (16 * Real.pi / 5) < 0 := by
    rw [show 16 * Real.pi / 5 = (6 * Real.pi / 5) + 2 * Real.pi by ring, Real.sin_add_two_pi,
      show 6 * Real.pi / 5 = (-4 * Real.pi / 5) + 2 * Real.pi by ring, Real.sin_add_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hexp_gt : Real.exp (-8 * Real.pi / 5) < Real.exp (8 * Real.pi / 5) :=
    Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])
  have hdenom_pos : 0 < Real.exp (8 * Real.pi / 5) - Real.exp (-8 * Real.pi / 5) -
      Real.sin (16 * Real.pi / 5) := by linarith
  have hD2 := spiralDenomD_pos (a := 2) (by norm_num)
  have hdisc : singlePressureDiscCond 2 singleWitnessTwoMu singleWitnessTwoG := by
    rw [singlePressureDiscCond_def, coth_pi_paramA,
      show 2 * Real.pi * (spiralParamA 2).re = -8 * Real.pi / 5 by rw [spiralParamA_re]; ring,
      show -2 * Real.pi * (spiralParamA 2).re = 8 * Real.pi / 5 by rw [spiralParamA_re]; ring,
      show 2 * Real.pi * (spiralParamA 2).im = -(16 * Real.pi / 5) by rw [spiralParamA_im]; ring,
      Real.sin_neg, singleWitnessTwoMu, singleWitnessTwoG]
    set s := Real.sin (16 * Real.pi / 5)
    set den := Real.exp (8 * Real.pi / 5) - Real.exp (-8 * Real.pi / 5) - s
    rw [show ((2 : ℝ) : ℂ) ^ 2 + 1 - 2 * (-5 * s / (2 * den) : ℝ) +
        (2 * (2 : ℝ) * (-5 * s / (2 * den)) : ℝ) * Complex.I =
      ((5 - 2 * (-5 * s / (2 * den)) : ℝ) : ℂ) +
        ((4 * (-5 * s / (2 * den)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (2 * (2 : ℝ) ^ 2 * (5 * spiralDenomD 2 / (8 * den))) =
        8 * (5 * spiralDenomD 2 / (8 * den)) by ring]
    exact witness_two_complex_eq (Real.exp (8 * Real.pi / 5)) (Real.exp (-8 * Real.pi / 5)) s
      (spiralDenomD 2) hdenom_pos.ne' hD2.ne'
  exact ⟨by norm_num, by rw [singleWitnessTwoMu]; exact div_pos (by nlinarith) (by positivity),
    by rw [singleWitnessTwoG]; exact div_pos (by positivity) (by positivity), hdisc,
    hdisc.im_eq (by norm_num), by
      rw [show (4 * Real.pi * (2 : ℝ) ^ 2 / (1 + 2 ^ 2)) = 16 * Real.pi / 5 by ring]
      exact hsin_neg.ne⟩

private lemma multiMatrixB_two_sum (a : ℝ) (m : Fin 2) :
    multiMatrixB a ![0, Real.pi] m 0 + multiMatrixB a ![0, Real.pi] m 1 =
      (Complex.cosh (Real.pi * spiralParamA a) + 1) /
        Complex.sinh (Real.pi * spiralParamA a) := by
  fin_cases m <;> dsimp
  · have hlt : (0 : Fin 2) < 1 := Fin.lt_def.mpr Nat.zero_lt_one
    have h00 : multiMatrixA a ![0, Real.pi] 0 0 = Complex.cosh (Real.pi * spiralParamA a) := by
      simp [multiMatrixA_def]
    have h01 : multiMatrixA a ![0, Real.pi] 0 1 = 1 := by
      simp only [multiMatrixA_def, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, hlt,
        ↓reduceIte]
      rw [← Complex.exp_add,
        show spiralParamA a * (Real.pi : ℂ) + -Real.pi * spiralParamA a = 0 by ring,
        Complex.exp_zero]
    rw [multiMatrixB_def, multiMatrixB_def, h00, h01, add_div]
  · have hnot : ¬ (1 : Fin 2) < 0 := not_lt.mpr (Fin.zero_le 1)
    have h10 : multiMatrixA a ![0, Real.pi] 1 0 = 1 := by
      simp only [multiMatrixA_def, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, hnot,
        Fin.zero_ne_one, ↓reduceIte, Complex.ofReal_neg]
      rw [← Complex.exp_add,
        show spiralParamA a * -(Real.pi : ℂ) + Real.pi * spiralParamA a = 0 by ring,
        Complex.exp_zero]
    have h11 : multiMatrixA a ![0, Real.pi] 1 1 = Complex.cosh (Real.pi * spiralParamA a) := by
      simp [multiMatrixA_def]
    rw [multiMatrixB_def, multiMatrixB_def, h10, h11, add_div, add_comm (1 / _)]

private lemma theta_two_props : let θ : Fin 2 → ℝ := ![0, Real.pi]
    θ 0 = 0 ∧ StrictMono θ ∧ ∀ k : Fin 2, θ k < 2 * Real.pi :=
  ⟨rfl, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Real.pi_pos],
    fun k ↦ by fin_cases k <;> simp <;> linarith [Real.pi_pos]⟩

/-- Multi-spiral witness at `a = 1`, `M = 2`, `θ = ![0, π]`, `μ = 0`. -/
theorem multiSpiral_witness_a_one :
    let θ : Fin 2 → ℝ := ![0, Real.pi]
    let g : Fin 2 → ℝ := ![1 / Real.tanh (Real.pi / 2), 1 / Real.tanh (Real.pi / 2)]
    (0 : ℝ) < 1 ∧ θ 0 = 0 ∧ StrictMono θ ∧ (∀ k : Fin 2, θ k < 2 * Real.pi) ∧
      (∀ k : Fin 2, g k ≠ 0) ∧ multiPressureDiscCond 1 0 θ g := by
  intro θ g
  have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have htanh := tanh_pi_pos hpi2
  have hhalf : (Complex.cosh (Real.pi * spiralParamA 1) + 1) /
      Complex.sinh (Real.pi * spiralParamA 1) = -((Real.tanh (Real.pi / 2) : ℂ)) := by
    rw [cosh_pi_paramA_one, sinh_pi_paramA_one]
    have hreal : (-(Real.cosh Real.pi : ℝ) + 1) / Real.sinh Real.pi =
        -Real.tanh (Real.pi / 2) := by
      have ha : Real.pi / 2 + Real.pi / 2 = Real.pi := add_halves Real.pi
      have hc2 : Real.cosh Real.pi =
          Real.cosh (Real.pi / 2) ^ 2 + Real.sinh (Real.pi / 2) ^ 2 := by
        simpa [ha, sq] using Real.cosh_add (Real.pi / 2) (Real.pi / 2)
      have hs2 : Real.sinh Real.pi = 2 * Real.sinh (Real.pi / 2) * Real.cosh (Real.pi / 2) := by
        simpa [ha] using (by rw [Real.sinh_add]; ring :
          Real.sinh (Real.pi / 2 + Real.pi / 2) =
            2 * Real.sinh (Real.pi / 2) * Real.cosh (Real.pi / 2))
      rw [Real.tanh_eq_sinh_div_cosh, hc2, hs2]
      field_simp [(Real.sinh_pos_iff.mpr hpi2).ne', (Real.cosh_pos _).ne']
      linear_combination -(Real.cosh_sq_sub_sinh_sq (Real.pi / 2))
    exact_mod_cast hreal
  have hdisc : multiPressureDiscCond 1 0 θ g := fun m ↦ by
    rw [Fin.sum_univ_two]
    have hg01 : (g 0 : ℂ) = ((Real.tanh (Real.pi / 2))⁻¹ : ℂ) ∧
        (g 1 : ℂ) = ((Real.tanh (Real.pi / 2))⁻¹ : ℂ) := by simp [g]
    rw [hg01.1, hg01.2, ← add_mul, multiMatrixB_two_sum 1 m, hhalf]
    have ht_c : (Real.tanh (Real.pi / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htanh.ne'
    calc -(Real.tanh (Real.pi / 2) : ℂ) * (Real.tanh (Real.pi / 2) : ℂ)⁻¹ = -1 := by
          rw [neg_mul, mul_inv_cancel₀ ht_c]
      _ = _ := by norm_num
  exact ⟨one_pos, theta_two_props.1, theta_two_props.2.1, theta_two_props.2.2,
    fun k ↦ by fin_cases k <;> simp [g, htanh.ne'], hdisc⟩

/-- Explicit circulation value `g_val > 0` for the two-spiral witness at `a = 2`. -/
def multiWitnessTwoGVal : ℝ :=
  5 * (Real.exp (4 * Real.pi / 5) + Real.exp (-4 * Real.pi / 5) -
    2 * Real.cos (8 * Real.pi / 5)) /
  (8 * (Real.exp (4 * Real.pi / 5) - Real.exp (-4 * Real.pi / 5) - Real.sin (8 * Real.pi / 5)))

/-- Explicit self-similarity exponent `μ > 0` for the two-spiral witness at `a = 2`. -/
def multiWitnessTwoMu : ℝ := -5 * Real.sin (8 * Real.pi / 5) /
  (2 * (Real.exp (4 * Real.pi / 5) - Real.exp (-4 * Real.pi / 5) - Real.sin (8 * Real.pi / 5)))

/-- Multi-spiral witness at `a = 2`, `M = 2`, `θ = ![0, π]`: `multiWitnessTwoMu > 0` and
`multiWitnessTwoGVal > 0` explicitly solve `multiPressureDiscCond 2`. -/
theorem multiSpiral_witness_a_two :
    let θ : Fin 2 → ℝ := ![0, Real.pi]
    let g : Fin 2 → ℝ := ![multiWitnessTwoGVal, multiWitnessTwoGVal]
    (0 : ℝ) < 2 ∧ 0 < multiWitnessTwoMu ∧ 0 < multiWitnessTwoGVal ∧ θ 0 = 0 ∧ StrictMono θ ∧
      (∀ k : Fin 2, θ k < 2 * Real.pi) ∧ (∀ k : Fin 2, g k ≠ 0) ∧
      multiPressureDiscCond 2 multiWitnessTwoMu θ g := by
  intro θ g
  have hsin_neg : Real.sin (8 * Real.pi / 5) < 0 := by
    rw [show 8 * Real.pi / 5 = (-2 * Real.pi / 5) + 2 * Real.pi by ring, Real.sin_add_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  set zHalf : ℂ := Real.pi * spiralParamA 2 / 2
  have hre_half : zHalf.re = -2 * Real.pi / 5 := by simp [zHalf, spiralParamA_re]; ring
  have him_half : zHalf.im = -4 * Real.pi / 5 := by simp [zHalf, spiralParamA_im]; ring
  set dHalf : ℝ :=
    Real.exp (4 * Real.pi / 5) + Real.exp (-4 * Real.pi / 5) - 2 * Real.cos (8 * Real.pi / 5)
  have hD_half_pos : 0 < dHalf := by
    have hnorm := exp_sub_exp_neg_norm_sq zHalf
    rw [show 2 * zHalf.re = -4 * Real.pi / 5 by rw [hre_half]; ring,
      show -2 * zHalf.re = 4 * Real.pi / 5 by rw [hre_half]; ring,
      show 2 * zHalf.im = -(8 * Real.pi / 5) by rw [him_half]; ring, Real.cos_neg] at hnorm
    have hne : zHalf.re ≠ 0 := by
      rw [hre_half]; exact div_ne_zero (by linarith [Real.pi_pos]) (by norm_num)
    have hpos := sq_pos_of_pos (norm_pos_iff.mpr (exp_sub_exp_neg_ne_zero_of_re_ne_zero hne))
    dsimp [dHalf]; linarith
  have hexp_gt : Real.exp (-4 * Real.pi / 5) < Real.exp (4 * Real.pi / 5) :=
    Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])
  have hdenom_pos : 0 < Real.exp (4 * Real.pi / 5) - Real.exp (-4 * Real.pi / 5) -
      Real.sin (8 * Real.pi / 5) := by linarith
  have hg_pos : 0 < multiWitnessTwoGVal := by
    rw [multiWitnessTwoGVal]; exact div_pos (by positivity) (by positivity)
  have hcoth_half : (Complex.cosh (Real.pi * spiralParamA 2) + 1) /
      Complex.sinh (Real.pi * spiralParamA 2) = Complex.coth zHalf := by
    have h2z : Real.pi * spiralParamA 2 = 2 * zHalf := by dsimp [zHalf]; ring
    have hcosh2 : Complex.cosh (2 * zHalf) + 1 = 2 * Complex.cosh zHalf ^ 2 := by
      have hc := Complex.cosh_add zHalf zHalf
      rw [show zHalf + zHalf = 2 * zHalf by ring] at hc
      rw [hc]; linear_combination -(Complex.cosh_sq_sub_sinh_sq zHalf)
    have hsinh2 : Complex.sinh (2 * zHalf) = 2 * Complex.sinh zHalf * Complex.cosh zHalf := by
      have hs := Complex.sinh_add zHalf zHalf
      rw [show zHalf + zHalf = 2 * zHalf by ring] at hs; rw [hs]; ring
    have hcosh_ne : Complex.cosh zHalf ≠ 0 := fun h0 ↦ by
      have hsinh_ne : Complex.sinh (2 * zHalf) ≠ 0 := by
        rw [← h2z]; exact sinh_pi_paramA_ne_zero (by norm_num)
      rw [hsinh2, h0, mul_zero] at hsinh_ne; exact hsinh_ne rfl
    rw [h2z, hcosh2, hsinh2, Complex.coth_def]; field_simp [hcosh_ne]
  have hdisc : multiPressureDiscCond 2 multiWitnessTwoMu θ g := fun m ↦ by
    rw [Fin.sum_univ_two]
    have hg01 : (g 0 : ℂ) = (multiWitnessTwoGVal : ℂ) ∧
        (g 1 : ℂ) = (multiWitnessTwoGVal : ℂ) := by simp [g]
    rw [hg01.1, hg01.2, ← add_mul, multiMatrixB_two_sum 2 m, hcoth_half, coth_eq_re_im,
      show 2 * zHalf.re = -4 * Real.pi / 5 by rw [hre_half]; ring,
      show -2 * zHalf.re = 4 * Real.pi / 5 by rw [hre_half]; ring,
      show 2 * zHalf.im = -(8 * Real.pi / 5) by rw [him_half]; ring, Real.cos_neg, Real.sin_neg,
      show Real.exp (-4 * Real.pi / 5) + Real.exp (4 * Real.pi / 5) -
        2 * Real.cos (8 * Real.pi / 5) = dHalf by dsimp [dHalf]; ring,
      multiWitnessTwoGVal, multiWitnessTwoMu]
    set s := Real.sin (8 * Real.pi / 5)
    set den := Real.exp (4 * Real.pi / 5) - Real.exp (-4 * Real.pi / 5) - s
    rw [show Real.exp (4 * Real.pi / 5) + Real.exp (-4 * Real.pi / 5) -
      2 * Real.cos (8 * Real.pi / 5) = dHalf from rfl]
    have hdC : (dHalf : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_half_pos.ne'
    have hdenC : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenom_pos.ne'
    push_cast; field_simp [hdC, hdenC]; dsimp [den]; push_cast; ring_nf
  exact ⟨by norm_num, by rw [multiWitnessTwoMu]; exact div_pos (by nlinarith) (by positivity),
    hg_pos, theta_two_props.1, theta_two_props.2.1, theta_two_props.2.2,
    fun k ↦ by fin_cases k <;> simp [g, hg_pos.ne'], hdisc⟩

end
end Papers.arxiv_2508_03554
