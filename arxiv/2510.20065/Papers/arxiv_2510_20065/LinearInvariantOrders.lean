module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Arbelaez, Martin Chuaqui, Rodrigo
   Hernandez, Willy Sierra, "On the localization of the poles of the best Mobius approximations
   of f", arXiv:2510.20065, https://arxiv.org/abs/2510.20065. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20065.Basic
public import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Localization of Best Möbius Approximation Poles via Linear-Invariant Orders

This module formalizes Section 3 (together with Section 1–2 complements on `α_f ≥ 1` and
Remark 2.2) of Hugo Arbeláez, Martin Chuaqui, Rodrigo Hernández, and Willy Sierra,
*On the localization of the poles of the best Möbius approximations of $f$* (`arXiv:2510.20065`).

## Main declarations

* `Papers.«arxiv-2510.20065».one_le_upperLinearOrder_of_bddAbove`: lower bound
  `1 ≤ upperLinearOrder f` for every locally univalent function on `Metric.ball (0 : ℂ) 1` of
  finite linear-invariant order.
* `Papers.«arxiv-2510.20065».powerCayley`: the power-Cayley family
  $f_a(z) = ((1 + z) / (1 - z))^a$ on the open unit disk `Metric.ball (0 : ℂ) 1`.
* `Papers.«arxiv-2510.20065».remark_2_2_counterexample`: counterexample to Remark 2.2 showing that
  the concave function `powerCayley 2` has non-concave radial dilations for every `r ∈ (0, 1)`.
* `Papers.«arxiv-2510.20065».theorem_3_1_repaired`,
  `Papers.«arxiv-2510.20065».norm_bmaPole_le_one_of_isConcaveOnDisc`,
  `Papers.«arxiv-2510.20065».theorem_3_1_sharp`,
  `Papers.«arxiv-2510.20065».theorem_3_1_counterexample`: repaired radial pole bound for
  $1 \le \mu_f$, its concave-mapping corollary, sharpness at $a = 1$, and counterexample for
  $0 < \mu_f < 1$.
* `Papers.«arxiv-2510.20065».isLocallyUnivalentOnDisc_powerCayley`,
  `Papers.«arxiv-2510.20065».bmaPole_powerCayley`,
  `Papers.«arxiv-2510.20065».lowerLinearOrder_powerCayley`,
  `Papers.«arxiv-2510.20065».upperLinearOrder_powerCayley`,
  `Papers.«arxiv-2510.20065».bmaPole_powerCayley_image_of_abs_lt_one`,
  `Papers.«arxiv-2510.20065».example_3_2_power_cayley`: explicit pole and linear-invariant order
  formulas for $((1 + z) / (1 - z))^a$.
* `Papers.«arxiv-2510.20065».prop_3_3_pole_notMem_image_ball`,
  `Papers.«arxiv-2510.20065».prop_3_3_norm_inv_moebius_ge`: exclusion of $P_f(a)$ from the
  Möbius image disk $\sigma_a(B(0, 1/\alpha_f))$.
* `Papers.«arxiv-2510.20065».theorem_3_4_i`, `Papers.«arxiv-2510.20065».theorem_3_4_ii`:
  Apollonian disk localization of $P_f(z)$ in terms of $\alpha_f$ and $\mu_f$.
* `Papers.«arxiv-2510.20065».norm_pommerenkeOp_le_two_of_isSchlicht`,
  `Papers.«arxiv-2510.20065».upperLinearOrder_le_two_of_isSchlicht`,
  `Papers.«arxiv-2510.20065».remark_3_5_schlicht`: linear-invariant order bound $\alpha_f \le 2$
  and disk-exterior localization for normalized univalent functions $f \in \mathcal{S}$.

## Source correspondence

Corresponds to `BMA-Polos_1.tex`, Section 2 (Remark 2.2, lines
214–217) and Section 3 (lines 242–300):

* `1 ≤ α_f` (Section 1.1) and Remark 2.2: `one_le_upperLinearOrder_of_bddAbove`,
  `remark_2_2_counterexample`.
* Theorem 3.1 (`\label{order inf}`, repaired) and concave corollary:
  `theorem_3_1_repaired`, `norm_bmaPole_le_one_of_isConcaveOnDisc`, `theorem_3_1_sharp`,
  `theorem_3_1_counterexample`.
* Example 3.2: `powerCayley`, `isLocallyUnivalentOnDisc_powerCayley`, `bmaPole_powerCayley`,
  `lowerLinearOrder_powerCayley`, `upperLinearOrder_powerCayley`,
  `bmaPole_powerCayley_image_of_abs_lt_one`, `example_3_2_power_cayley`.
* Proposition 3.3: `prop_3_3_pole_notMem_image_ball`, `prop_3_3_norm_inv_moebius_ge`.
* Theorem 3.4: `theorem_3_4_i`, `theorem_3_4_ii`.
* Remark 3.5: `norm_bmaPole_ge_one_of_upperLinearOrder_eq_one`,
  `norm_bmaPole_le_one_of_lowerLinearOrder_eq_one`, `norm_pommerenkeOp_le_two_of_isSchlicht`,
  `upperLinearOrder_le_two_of_isSchlicht`, `remark_3_5_schlicht`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Complex Metric Set Topology Filter
open scoped ComplexConjugate

/-! ### Power-Cayley family `((1 + z) / (1 - z)) ^ a` -/

section PowerCayley

/-- The principal-branch power-Cayley function `f_a(z) = exp(a * log ((1 + z) / (1 - z)))`. -/
noncomputable def powerCayley (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((a : ℂ) * Complex.log ((1 + z) / (1 - z)))

/-- Definitional formula for `powerCayley`. -/
theorem powerCayley_def (a : ℝ) :
    powerCayley a = fun z ↦ Complex.exp ((a : ℂ) * Complex.log ((1 + z) / (1 - z))) :=
  rfl

/-- Pointwise evaluation formula for `powerCayley`. -/
@[simp, grind =]
theorem powerCayley_apply (a : ℝ) (z : ℂ) :
    powerCayley a z = Complex.exp ((a : ℂ) * Complex.log ((1 + z) / (1 - z))) :=
  rfl

private lemma one_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ≠ 0 := by
  intro h0
  have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
  rw [mem_ball_zero_iff, hz1, norm_one] at hz
  exact lt_irrefl 1 hz

private lemma one_add_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z ≠ 0 := by
  intro h0
  have hz1 : z = -1 := eq_neg_of_add_eq_zero_right h0
  rw [mem_ball_zero_iff, hz1, norm_neg, norm_one] at hz
  exact lt_irrefl 1 hz

private lemma one_sub_sq_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ^ 2 ≠ 0 := by
  intro h0
  have h1 : (1 - z) * (1 + z) = 0 := by linear_combination h0
  rcases mul_eq_zero.mp h1 with h | h
  · exact one_sub_ne_zero_of_mem_ball hz h
  · exact one_add_ne_zero_of_mem_ball hz h

private lemma cayley_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + z) / (1 - z) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  have hden_pos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr h1z
  have hdiv : ((1 + z) / (1 - z)).re =
      ((1 + z) * starRingEnd ℂ (1 - z)).re / Complex.normSq (1 - z) := by
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.ofReal_inv, ← div_eq_mul_inv,
      Complex.div_ofReal_re]
  rw [hdiv]
  refine div_pos ?_ hden_pos
  have hre : ((1 + z) * starRingEnd ℂ (1 - z)).re = 1 - ‖z‖ ^ 2 := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, sub_re, sub_im, one_re, one_im,
      mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre]
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma hasDerivAt_cayley {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ (1 + w) / (1 - w)) (2 / (1 - z) ^ 2) z := by
  have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  have hnum : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by
    simpa using (hasDerivAt_id z).const_add (1 : ℂ)
  have hden : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := (hasDerivAt_id z).const_sub (1 : ℂ)
  convert hnum.div hden h1z using 1
  ring

private lemma hasDerivAt_powerCayley (a : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (powerCayley a) (2 * (a : ℂ) * powerCayley a z / (1 - z ^ 2)) z := by
  have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  have h1pz : 1 + z ≠ 0 := one_add_ne_zero_of_mem_ball hz
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log ((1 + w) / (1 - w)))
      ((2 / (1 - z) ^ 2) / ((1 + z) / (1 - z))) z :=
    (hasDerivAt_cayley hz).clog (cayley_mem_slitPlane_of_mem_ball hz)
  have hmul : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * Complex.log ((1 + w) / (1 - w)))
      ((a : ℂ) * ((2 / (1 - z) ^ 2) / ((1 + z) / (1 - z)))) z :=
    hlog.const_mul (a : ℂ)
  have hexp : HasDerivAt (powerCayley a)
      (Complex.exp ((a : ℂ) * Complex.log ((1 + z) / (1 - z))) *
        ((a : ℂ) * ((2 / (1 - z) ^ 2) / ((1 + z) / (1 - z))))) z :=
    (Complex.hasDerivAt_exp _).comp z hmul
  refine hexp.congr_deriv ?_
  rw [← powerCayley_apply]
  have h1z2 : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
  rw [h1z2]
  field_simp [h1z, h1pz]

/-- At `a = 1`, `powerCayley 1` coincides on `Metric.ball (0 : ℂ) 1` with the Cayley transform
`z ↦ (1 + z) / (1 - z)`. -/
theorem powerCayley_one_eq_on_ball :
    Set.EqOn (powerCayley 1) (fun z ↦ (1 + z) / (1 - z)) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  rw [powerCayley_apply, Complex.ofReal_one, one_mul]
  exact Complex.exp_log (Complex.slitPlane_ne_zero (cayley_mem_slitPlane_of_mem_ball hz))

private lemma deriv_powerCayley_eq (a : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (powerCayley a) z = 2 * (a : ℂ) * powerCayley a z / (1 - z ^ 2) :=
  (hasDerivAt_powerCayley a hz).deriv

private lemma iteratedDeriv_two_powerCayley_eq (a : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv 2 (powerCayley a) z =
      4 * (a : ℂ) * ((a : ℂ) + z) * powerCayley a z / (1 - z ^ 2) ^ 2 := by
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_mem_ball hz
  have hev : deriv (powerCayley a) =ᶠ[𝓝 z]
      fun w ↦ 2 * (a : ℂ) * powerCayley a w / (1 - w ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact deriv_powerCayley_eq a hw
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  have hnum : HasDerivAt (fun w : ℂ ↦ 2 * (a : ℂ) * powerCayley a w)
      (2 * (a : ℂ) * (2 * (a : ℂ) * powerCayley a z / (1 - z ^ 2))) z :=
    (hasDerivAt_powerCayley a hz).const_mul (2 * (a : ℂ))
  have hden : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z := by
    have hpow : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z ^ 1 * 1) z := (hasDerivAt_id z).pow 2
    convert (hasDerivAt_const z (1 : ℂ)).sub hpow using 1
    ring
  have hq : HasDerivAt (fun w : ℂ ↦ 2 * (a : ℂ) * powerCayley a w / (1 - w ^ 2))
      ((2 * (a : ℂ) * (2 * (a : ℂ) * powerCayley a z / (1 - z ^ 2)) * (1 - z ^ 2) -
        2 * (a : ℂ) * powerCayley a z * (-2 * z)) / (1 - z ^ 2) ^ 2) z :=
    hnum.div hden h1z2
  rw [hq.deriv]
  field_simp [h1z2]
  ring

private lemma preSchwarzian_powerCayley_eq {a : ℝ} (ha : a ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    preSchwarzian (powerCayley a) z = 2 * ((a : ℂ) + z) / (1 - z ^ 2) := by
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hexp : powerCayley a z ≠ 0 := Complex.exp_ne_zero _
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_mem_ball hz
  rw [preSchwarzian_apply, iteratedDeriv_two_powerCayley_eq a hz, deriv_powerCayley_eq a hz]
  field_simp [hac, hexp, h1z2]
  ring

private lemma pommerenkeOp_powerCayley_eq {a : ℝ} (ha : a ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    pommerenkeOp (powerCayley a) z =
      ((a : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + (z - starRingEnd ℂ z)) / (1 - z ^ 2) := by
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_mem_ball hz
  have h1z_eq : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * starRingEnd ℂ z := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul', mul_comm]
  rw [pommerenkeOp_apply, preSchwarzian_powerCayley_eq ha hz, Complex.ofReal_div,
    Complex.ofReal_ofNat, eq_div_iff h1z2]
  have hmul : (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / 2 * (2 * ((a : ℂ) + z) / (1 - z ^ 2)) -
      starRingEnd ℂ z) * (1 - z ^ 2) =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * ((a : ℂ) + z) - starRingEnd ℂ z * (1 - z ^ 2) := by
    field_simp [h1z2]
  rw [hmul, h1z_eq]
  ring

private lemma norm_sq_pommerenkeOp_powerCayley {a : ℝ} (ha : a ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖pommerenkeOp (powerCayley a) z‖ ^ 2 =
      (a ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 + 4 * z.im ^ 2) / ((1 - ‖z‖ ^ 2) ^ 2 + 4 * z.im ^ 2) := by
  rw [pommerenkeOp_powerCayley_eq ha hz, norm_div, div_pow]
  have hnum : ‖(a : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + (z - starRingEnd ℂ z)‖ ^ 2 =
      a ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 + 4 * z.im ^ 2 := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
      ofReal_re, ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have hden : ‖1 - z ^ 2‖ ^ 2 = (1 - ‖z‖ ^ 2) ^ 2 + 4 * z.im ^ 2 := by
    simp only [← normSq_eq_norm_sq]
    simp only [normSq_apply, sub_re, sub_im, one_re, one_im, sq, mul_re, mul_im]
    ring
  rw [hnum, hden]

/-- **Example 3.2 (local univalence)**: for any real `a ≠ 0`, `powerCayley a` is locally univalent
and holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem isLocallyUnivalentOnDisc_powerCayley {a : ℝ} (ha : a ≠ 0) :
    IsLocallyUnivalentOnDisc (powerCayley a) := by
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  refine ⟨fun z hz ↦ (hasDerivAt_powerCayley a hz).differentiableAt.differentiableWithinAt, ?_⟩
  intro z hz
  rw [deriv_powerCayley_eq a hz]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hac) (Complex.exp_ne_zero _))
    (one_sub_sq_ne_zero_of_mem_ball hz)

/-- For `a ≠ 0` and `z ∈ Metric.ball (0 : ℂ) 1`, the second derivative of `powerCayley a`
vanishes at `z` if and only if `z = -a`. -/
theorem iteratedDeriv_two_powerCayley_eq_zero_iff {a : ℝ} (ha : a ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv 2 (powerCayley a) z = 0 ↔ (a : ℂ) + z = 0 := by
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_mem_ball hz
  rw [iteratedDeriv_two_powerCayley_eq a hz, div_eq_zero_iff]
  simp [hac, h1z2]

/-- **Example 3.2 (pole formula)**: for `a ≠ 0` and `z ∈ Metric.ball (0 : ℂ) 1` with `a + z ≠ 0`,
`bmaPole (powerCayley a) z = (1 + a * z) / (a + z)`. -/
theorem bmaPole_powerCayley {a : ℝ} (ha : a ≠ 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (haz : (a : ℂ) + z ≠ 0) :
    bmaPole (powerCayley a) z = (1 + (a : ℂ) * z) / ((a : ℂ) + z) := by
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_mem_ball hz
  rw [bmaPole_eq_add_two_div_preSchwarzian, preSchwarzian_powerCayley_eq ha hz]
  field_simp [haz, h1z2]
  ring

private lemma powerCayley_imag_seq_mem_ball (n : ℕ) :
    (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hpos : 0 < (n : ℝ) + 2 := by positivity
  have h1 : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hpos
  have h2 : 1 / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one hpos]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [abs_of_pos (by linarith)]
  linarith

private lemma tendsto_norm_pommerenkeOp_powerCayley_imag {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun n : ℕ ↦ ‖pommerenkeOp (powerCayley a)
        ((((1 - 1 / ((n : ℝ) + 2)) : ℝ) : ℂ) * Complex.I)‖)
      atTop (𝓝 1) := by
  let y : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hy_mem : ∀ n : ℕ, ((y n : ℝ) : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) 1 :=
    fun n ↦ powerCayley_imag_seq_mem_ball n
  have hy_lim : Tendsto y atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
        ring
    simpa [y] using tendsto_const_nhds.sub hdiv
  have hsq_lim : Tendsto (fun n : ℕ ↦ ‖pommerenkeOp (powerCayley a)
      (((y n : ℝ) : ℂ) * Complex.I)‖ ^ 2) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ ‖pommerenkeOp (powerCayley a) (((y n : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
        fun n : ℕ ↦ (a ^ 2 * (1 - (y n) ^ 2) ^ 2 + 4 * (y n) ^ 2) /
          ((1 - (y n) ^ 2) ^ 2 + 4 * (y n) ^ 2) := by
      ext n
      rw [norm_sq_pommerenkeOp_powerCayley ha (hy_mem n)]
      have hnorm_y : ‖((y n : ℝ) : ℂ) * Complex.I‖ = |y n| := by
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      have him_y : (((y n : ℝ) : ℂ) * Complex.I).im = y n := by simp
      rw [hnorm_y, sq_abs, him_y]
    rw [heq]
    have hnum : Tendsto (fun n : ℕ ↦ a ^ 2 * (1 - (y n) ^ 2) ^ 2 + 4 * (y n) ^ 2)
        atTop (𝓝 (a ^ 2 * (1 - 1 ^ 2) ^ 2 + 4 * 1 ^ 2)) :=
      ((tendsto_const_nhds.sub (hy_lim.pow 2)).pow 2 |>.const_mul (a ^ 2)).add
        ((hy_lim.pow 2).const_mul 4)
    have hden : Tendsto (fun n : ℕ ↦ (1 - (y n) ^ 2) ^ 2 + 4 * (y n) ^ 2)
        atTop (𝓝 ((1 - 1 ^ 2) ^ 2 + 4 * 1 ^ 2)) :=
      ((tendsto_const_nhds.sub (hy_lim.pow 2)).pow 2).add ((hy_lim.pow 2).const_mul 4)
    have hq := hnum.div hden (by norm_num)
    convert hq using 2
    norm_num
  have hsqrt := hsq_lim.sqrt
  simpa [y, Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using hsqrt

private lemma norm_pommerenkeOp_powerCayley_zero {a : ℝ} (ha : a ≠ 0) :
    ‖pommerenkeOp (powerCayley a) 0‖ = |a| := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsq := norm_sq_pommerenkeOp_powerCayley ha h0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    one_pow, mul_one, zero_im, mul_zero, add_zero, div_one] at hsq
  have h := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h
  exact h

private lemma norm_pommerenkeOp_powerCayley_bounds {a : ℝ} (ha : a ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    min |a| 1 ≤ ‖pommerenkeOp (powerCayley a) z‖ ∧
      ‖pommerenkeOp (powerCayley a) z‖ ≤ max |a| 1 := by
  have hsq := norm_sq_pommerenkeOp_powerCayley ha hz
  have hu : 0 < (1 - ‖z‖ ^ 2) ^ 2 :=
    sq_pos_of_pos (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z])
  have hv : 0 ≤ 4 * z.im ^ 2 := by positivity
  have huv : 0 < (1 - ‖z‖ ^ 2) ^ 2 + 4 * z.im ^ 2 := by linarith
  rcases le_total |a| 1 with ha1 | ha1
  · have hasq : a ^ 2 ≤ 1 := by nlinarith [sq_abs a, abs_nonneg a]
    have hlow : |a| ^ 2 ≤ ‖pommerenkeOp (powerCayley a) z‖ ^ 2 := by
      rw [sq_abs, hsq, le_div_iff₀ huv]
      nlinarith
    have hhigh : ‖pommerenkeOp (powerCayley a) z‖ ^ 2 ≤ 1 ^ 2 := by
      rw [hsq, div_le_iff₀ huv]
      nlinarith
    rw [min_eq_left ha1, max_eq_right ha1]
    exact ⟨by nlinarith [norm_nonneg (pommerenkeOp (powerCayley a) z), abs_nonneg a],
      by nlinarith [norm_nonneg (pommerenkeOp (powerCayley a) z)]⟩
  · have hasq : 1 ≤ a ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
    have hlow : 1 ^ 2 ≤ ‖pommerenkeOp (powerCayley a) z‖ ^ 2 := by
      rw [hsq, le_div_iff₀ huv]
      nlinarith
    have hhigh : ‖pommerenkeOp (powerCayley a) z‖ ^ 2 ≤ |a| ^ 2 := by
      rw [sq_abs, hsq, div_le_iff₀ huv]
      nlinarith
    rw [min_eq_right ha1, max_eq_left ha1]
    exact ⟨by nlinarith [norm_nonneg (pommerenkeOp (powerCayley a) z)],
      by nlinarith [norm_nonneg (pommerenkeOp (powerCayley a) z), abs_nonneg a]⟩

/-- **Example 3.2 (lower linear-invariant order)**: for any real `a ≠ 0`,
`lowerLinearOrder (powerCayley a) = min |a| 1`. -/
theorem lowerLinearOrder_powerCayley {a : ℝ} (ha : a ≠ 0) :
    lowerLinearOrder (powerCayley a) = min |a| 1 := by
  have hle_all : min |a| 1 ≤ lowerLinearOrder (powerCayley a) := by
    rw [lowerLinearOrder_def]
    refine le_csInf ⟨‖pommerenkeOp (powerCayley a) 0‖, 0, mem_ball_self one_pos, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (norm_pommerenkeOp_powerCayley_bounds ha hz).1
  have hge_all : lowerLinearOrder (powerCayley a) ≤ min |a| 1 := by
    rcases le_total |a| 1 with ha1 | ha1
    · rw [min_eq_left ha1, ← norm_pommerenkeOp_powerCayley_zero ha]
      exact lowerLinearOrder_le_norm_pommerenkeOp (powerCayley a) (mem_ball_self one_pos)
    · rw [min_eq_right ha1]
      refine ge_of_tendsto' (tendsto_norm_pommerenkeOp_powerCayley_imag ha) fun n ↦ ?_
      exact lowerLinearOrder_le_norm_pommerenkeOp (powerCayley a)
        (powerCayley_imag_seq_mem_ball n)
  exact le_antisymm hge_all hle_all

/-- **Example 3.2 (upper linear-invariant order)**: for any real `a ≠ 0`,
`upperLinearOrder (powerCayley a) = max |a| 1`. -/
theorem upperLinearOrder_powerCayley {a : ℝ} (ha : a ≠ 0) :
    upperLinearOrder (powerCayley a) = max |a| 1 := by
  have hbdd : BddAbove ((fun z ↦ ‖pommerenkeOp (powerCayley a) z‖) '' Metric.ball (0 : ℂ) 1) :=
    ⟨max |a| 1, by rintro _ ⟨z, hz, rfl⟩; exact (norm_pommerenkeOp_powerCayley_bounds ha hz).2⟩
  have hge_all : upperLinearOrder (powerCayley a) ≤ max |a| 1 := by
    rw [upperLinearOrder_def]
    refine csSup_le ⟨‖pommerenkeOp (powerCayley a) 0‖, 0, mem_ball_self one_pos, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (norm_pommerenkeOp_powerCayley_bounds ha hz).2
  have hle_all : max |a| 1 ≤ upperLinearOrder (powerCayley a) := by
    rcases le_total |a| 1 with ha1 | ha1
    · rw [max_eq_right ha1]
      refine le_of_tendsto' (tendsto_norm_pommerenkeOp_powerCayley_imag ha) fun n ↦ ?_
      exact norm_pommerenkeOp_le_upperLinearOrder hbdd (powerCayley_imag_seq_mem_ball n)
    · rw [max_eq_left ha1, ← norm_pommerenkeOp_powerCayley_zero ha]
      exact norm_pommerenkeOp_le_upperLinearOrder hbdd (mem_ball_self one_pos)
  exact le_antisymm hge_all hle_all

/-- **Example 3.2 (pole image for `|a| < 1`)**: when `0 < |a| < 1`, `bmaPole (powerCayley a)` maps
`Metric.ball (0 : ℂ) 1 \ {-(a : ℂ)}` onto the exterior of the closed unit disk
`{w : ℂ | 1 < ‖w‖}`. -/
theorem bmaPole_powerCayley_image_of_abs_lt_one {a : ℝ} (ha : a ≠ 0) (ha1 : |a| < 1) :
    bmaPole (powerCayley a) '' (Metric.ball (0 : ℂ) 1 \ {-(a : ℂ)}) = {w : ℂ | 1 < ‖w‖} := by
  have ha_sq : 1 - a ^ 2 > 0 := by nlinarith [sq_abs a, abs_nonneg a]
  ext w
  simp only [mem_image, Set.mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨hz, hzne⟩, rfl⟩
    have haz : (a : ℂ) + z ≠ 0 := by
      intro h0
      exact hzne (eq_neg_of_add_eq_zero_right h0)
    rw [bmaPole_powerCayley ha hz haz, norm_div, one_lt_div (norm_pos_iff.mpr haz)]
    have hid : ‖1 + (a : ℂ) * z‖ ^ 2 - ‖(a : ℂ) + z‖ ^ 2 = (1 - a ^ 2) * (1 - ‖z‖ ^ 2) := by
      simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im,
        ofReal_re, ofReal_im]
      ring
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have hsq : ‖(a : ℂ) + z‖ ^ 2 < ‖1 + (a : ℂ) * z‖ ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  · intro hw
    have hwa : w - (a : ℂ) ≠ 0 := by
      intro h0
      have hw_eq : w = (a : ℂ) := sub_eq_zero.mp h0
      rw [hw_eq, Complex.norm_real, Real.norm_eq_abs] at hw
      linarith
    let z : ℂ := (1 - (a : ℂ) * w) / (w - (a : ℂ))
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      dsimp [z]
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hwa)]
      have hid : ‖w - (a : ℂ)‖ ^ 2 - ‖1 - (a : ℂ) * w‖ ^ 2 = (1 - a ^ 2) * (‖w‖ ^ 2 - 1) := by
        simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im, mul_re,
          mul_im, ofReal_re, ofReal_im]
        ring
      have hw1 : 0 < ‖w‖ ^ 2 - 1 := by nlinarith
      have hsq : ‖1 - (a : ℂ) * w‖ ^ 2 < ‖w - (a : ℂ)‖ ^ 2 := by nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
    have haz : (a : ℂ) + z ≠ 0 := by
      have heq : (a : ℂ) + z = ((1 - a ^ 2 : ℝ) : ℂ) / (w - (a : ℂ)) := by
        dsimp [z]
        rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
        field_simp [hwa]
        ring
      rw [heq]
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr ha_sq.ne') hwa
    have hzne : z ≠ -(a : ℂ) := by
      intro h0
      apply haz
      rw [h0, add_neg_cancel]
    refine ⟨z, ⟨hz_ball, hzne⟩, ?_⟩
    rw [bmaPole_powerCayley ha hz_ball haz]
    dsimp [z]
    have ha_sqc : 1 - (a : ℂ) ^ 2 ≠ 0 := by
      have h1 : ((1 - a ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_sq.ne'
      simpa using h1
    have hnum_eq : 1 + (a : ℂ) * ((1 - (a : ℂ) * w) / (w - (a : ℂ))) =
        (w * (1 - (a : ℂ) ^ 2)) / (w - (a : ℂ)) := by
      field_simp [hwa]
      ring
    have hden_eq : (a : ℂ) + (1 - (a : ℂ) * w) / (w - (a : ℂ)) =
        (1 - (a : ℂ) ^ 2) / (w - (a : ℂ)) := by
      field_simp [hwa]
      ring
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hwa, mul_div_cancel_right₀ _ ha_sqc]

/-- **Example 3.2 (summary)**: for `a ∈ ℝ` with `a ≠ 0`, `f_a(z) = ((1 + z) / (1 - z))^a` is
locally univalent on `Metric.ball (0 : ℂ) 1`, satisfies `P_{f_a}(z) = (1 + a * z) / (a + z)` for
`z ≠ -a`, has `μ_{f_a} = min |a| 1` and `α_{f_a} = max |a| 1`, and maps
`Metric.ball (0 : ℂ) 1 \ {-a}` onto `{w : ℂ | 1 < ‖w‖}` when `|a| < 1`. -/
theorem example_3_2_power_cayley {a : ℝ} (ha : a ≠ 0) :
    IsLocallyUnivalentOnDisc (powerCayley a) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, (a : ℂ) + z ≠ 0 →
        bmaPole (powerCayley a) z = (1 + (a : ℂ) * z) / ((a : ℂ) + z)) ∧
      lowerLinearOrder (powerCayley a) = min |a| 1 ∧
      upperLinearOrder (powerCayley a) = max |a| 1 ∧
      (|a| < 1 →
        bmaPole (powerCayley a) '' (Metric.ball (0 : ℂ) 1 \ {-(a : ℂ)}) = {w : ℂ | 1 < ‖w‖}) :=
  ⟨isLocallyUnivalentOnDisc_powerCayley ha, fun _ hz haz ↦ bmaPole_powerCayley ha hz haz,
    lowerLinearOrder_powerCayley ha, upperLinearOrder_powerCayley ha,
    bmaPole_powerCayley_image_of_abs_lt_one ha⟩

end PowerCayley

/-! ### Theorem 3.1 (repaired), concave corollary, sharpness, and counterexample -/

section Theorem31

/-- **Theorem 3.1 (repaired)**: if `f` is locally univalent on `Metric.ball (0 : ℂ) 1` and
`1 ≤ lowerLinearOrder f`, then `f''(z) ≠ 0` throughout `Metric.ball (0 : ℂ) 1` and
`‖bmaPole f z‖ ≤ (1 + lowerLinearOrder f * ‖z‖) / (‖z‖ + lowerLinearOrder f)` for every
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem theorem_3_1_repaired {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    (hμ : 1 ≤ lowerLinearOrder f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖bmaPole f z‖ ≤ (1 + lowerLinearOrder f * ‖z‖) / (‖z‖ + lowerLinearOrder f) := by
  set μ : ℝ := lowerLinearOrder f
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hμ_pos : 0 < μ := by linarith
  have hμ_le_A : μ ≤ ‖pommerenkeOp f z‖ := lowerLinearOrder_le_norm_pommerenkeOp f hz
  have h2 : iteratedDeriv 2 f z ≠ 0 := by
    intro h2z
    rw [pommerenkeOp_apply, preSchwarzian_apply, h2z, zero_div, mul_zero, zero_sub, norm_neg,
      Complex.norm_conj] at hμ_le_A
    linarith
  have hA_pos : 0 < ‖pommerenkeOp f z‖ := lt_of_lt_of_le hμ_pos hμ_le_A
  have hA_ne : pommerenkeOp f z ≠ 0 := norm_pos_iff.mp hA_pos
  rw [bmaPole_eq_moebius_inv_pommerenkeOp hf hz hA_ne h2]
  set w : ℂ := (pommerenkeOp f z)⁻¹
  have hw_norm : ‖w‖ = ‖pommerenkeOp f z‖⁻¹ := norm_inv _
  have hw_le_inv : ‖w‖ ≤ μ⁻¹ := by
    rw [hw_norm]
    exact inv_anti₀ hμ_pos hμ_le_A
  have hw_le_one : ‖w‖ ≤ 1 := hw_le_inv.trans (inv_le_one_of_one_le₀ hμ)
  have hden_pos : 0 < ‖1 + starRingEnd ℂ z * w‖ := by
    have htri : 1 - ‖z‖ * ‖w‖ ≤ ‖1 + starRingEnd ℂ z * w‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (-(starRingEnd ℂ z * w))
      simpa [norm_mul, Complex.norm_conj] using h1
    nlinarith [norm_nonneg z, norm_nonneg w]
  have hden_le : ‖1 + starRingEnd ℂ z * w‖ ≤ 1 + ‖z‖ * μ⁻¹ := by
    calc
      ‖1 + starRingEnd ℂ z * w‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ z * w‖ := norm_add_le _ _
      _ = 1 + ‖z‖ * ‖w‖ := by simp
      _ ≤ 1 + ‖z‖ * μ⁻¹ := by gcongr
  have hden_le_pos : 0 < 1 + ‖z‖ * μ⁻¹ := by positivity
  have h1w_ge : 1 - μ⁻¹ ^ 2 ≤ 1 - ‖w‖ ^ 2 := by
    nlinarith [norm_nonneg w, inv_nonneg.mpr hμ_pos.le]
  have h1μ_nonneg : 0 ≤ 1 - μ⁻¹ ^ 2 := by
    have hinv1 : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ
    nlinarith [inv_nonneg.mpr hμ_pos.le]
  have hid : ‖w + z‖ ^ 2 = ‖1 + starRingEnd ℂ z * w‖ ^ 2 - (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hsq_pole : ‖(w + z) / (1 + starRingEnd ℂ z * w)‖ ^ 2 =
      1 - (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 + starRingEnd ℂ z * w‖ ^ 2 := by
    rw [norm_div, div_pow, hid, sub_div, div_self (sq_pos_of_pos hden_pos).ne']
  have hnum_ge : (1 - ‖z‖ ^ 2) * (1 - μ⁻¹ ^ 2) ≤ (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h1w_ge h1z_pos.le
  have hden_sq_le : ‖1 + starRingEnd ℂ z * w‖ ^ 2 ≤ (1 + ‖z‖ * μ⁻¹) ^ 2 :=
    pow_le_pow_left₀ hden_pos.le hden_le 2
  have hfrac_ge : (1 - ‖z‖ ^ 2) * (1 - μ⁻¹ ^ 2) / (1 + ‖z‖ * μ⁻¹) ^ 2 ≤
      (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 + starRingEnd ℂ z * w‖ ^ 2 := by
    calc
      (1 - ‖z‖ ^ 2) * (1 - μ⁻¹ ^ 2) / (1 + ‖z‖ * μ⁻¹) ^ 2
        ≤ (1 - ‖z‖ ^ 2) * (1 - μ⁻¹ ^ 2) / ‖1 + starRingEnd ℂ z * w‖ ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg h1z_pos.le h1μ_nonneg)
            (sq_pos_of_pos hden_pos) hden_sq_le
      _ ≤ (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 + starRingEnd ℂ z * w‖ ^ 2 :=
          div_le_div_of_nonneg_right hnum_ge (sq_nonneg _)
  have halg : 1 - (1 - ‖z‖ ^ 2) * (1 - μ⁻¹ ^ 2) / (1 + ‖z‖ * μ⁻¹) ^ 2 =
      ((1 + μ * ‖z‖) / (‖z‖ + μ)) ^ 2 := by
    have h1 : 1 + ‖z‖ * μ⁻¹ ≠ 0 := hden_le_pos.ne'
    have h2' : ‖z‖ + μ ≠ 0 := by linarith [norm_nonneg z]
    field_simp [hμ_pos.ne', h1, h2']
    ring
  have hsq_le : ‖(w + z) / (1 + starRingEnd ℂ z * w)‖ ^ 2 ≤
      ((1 + μ * ‖z‖) / (‖z‖ + μ)) ^ 2 := by
    rw [hsq_pole, ← halg]
    linarith
  have hrhs_nonneg : 0 ≤ (1 + μ * ‖z‖) / (‖z‖ + μ) := by positivity
  nlinarith [norm_nonneg ((w + z) / (1 + starRingEnd ℂ z * w))]

/-- **Corollary to Theorem 3.1**: if `f` is concave on `Metric.ball (0 : ℂ) 1`, then
`‖bmaPole f z‖ ≤ 1` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_bmaPole_le_one_of_isConcaveOnDisc {f : ℂ → ℂ} (hf : IsConcaveOnDisc f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖bmaPole f z‖ ≤ 1 := by
  have hlu : IsLocallyUnivalentOnDisc f := hf.1
  have hgt_all : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 < ‖pommerenkeOp f w‖ :=
    (isConcaveOnDisc_iff_norm_pommerenkeOp_gt_one hlu).mp hf
  have hμ : 1 ≤ lowerLinearOrder f := by
    rw [lowerLinearOrder_def]
    refine le_csInf ⟨‖pommerenkeOp f 0‖, 0, mem_ball_self one_pos, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (hgt_all w hw).le
  have hbound := theorem_3_1_repaired hlu hμ hz
  have hden_pos : 0 < ‖z‖ + lowerLinearOrder f := by linarith [norm_nonneg z]
  have hnum_le : 1 + lowerLinearOrder f * ‖z‖ ≤ ‖z‖ + lowerLinearOrder f := by
    nlinarith [mem_ball_zero_iff.mp hz]
  exact hbound.trans ((div_le_one hden_pos).mpr hnum_le)

/-- **Sharpness of Theorem 3.1**: for the Cayley transform `f(z) = (1 + z) / (1 - z)` (`a = 1`),
`lowerLinearOrder f = 1` and equality holds in `theorem_3_1_repaired` for every
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem theorem_3_1_sharp :
    let f : ℂ → ℂ := fun z ↦ (1 + z) / (1 - z)
    IsLocallyUnivalentOnDisc f ∧ lowerLinearOrder f = 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        iteratedDeriv 2 f z ≠ 0 ∧
          ‖bmaPole f z‖ = (1 + lowerLinearOrder f * ‖z‖) / (‖z‖ + lowerLinearOrder f) := by
  dsimp only
  let f : ℂ → ℂ := fun z ↦ (1 + z) / (1 - z)
  have heq : Set.EqOn (powerCayley 1) f (Metric.ball (0 : ℂ) 1) := powerCayley_one_eq_on_ball
  have hlu : IsLocallyUnivalentOnDisc f :=
    (isLocallyUnivalentOnDisc_powerCayley one_ne_zero).congr heq
  have hpom_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      pommerenkeOp f z = pommerenkeOp (powerCayley 1) z := by
    intro z hz
    have hev : f =ᶠ[𝓝 z] powerCayley 1 :=
      heq.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    rw [pommerenkeOp_apply, pommerenkeOp_apply, preSchwarzian_apply, preSchwarzian_apply,
      hev.deriv_eq, hev.iteratedDeriv_eq 2]
  have hμ : lowerLinearOrder f = 1 := by
    rw [lowerLinearOrder_def]
    have himg : ((fun z ↦ ‖pommerenkeOp f z‖) '' Metric.ball (0 : ℂ) 1) =
        ((fun z ↦ ‖pommerenkeOp (powerCayley 1) z‖) '' Metric.ball (0 : ℂ) 1) := by
      ext x
      simp only [mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, by rw [hpom_eq z hz]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, by rw [hpom_eq z hz]⟩
    rw [himg, ← lowerLinearOrder_def, lowerLinearOrder_powerCayley one_ne_zero]
    norm_num
  refine ⟨hlu, hμ, fun z hz ↦ ?_⟩
  have hev : f =ᶠ[𝓝 z] powerCayley 1 := heq.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  have h1z : (1 : ℂ) + z ≠ 0 := one_add_ne_zero_of_mem_ball hz
  have h2 : iteratedDeriv 2 f z ≠ 0 := by
    rw [hev.iteratedDeriv_eq 2, ne_eq, iteratedDeriv_two_powerCayley_eq_zero_iff one_ne_zero hz]
    simpa using h1z
  have hpole : bmaPole f z = 1 := by
    rw [bmaPole_apply, hev.deriv_eq, hev.iteratedDeriv_eq 2, ← bmaPole_apply,
      bmaPole_powerCayley one_ne_zero hz (by simpa using h1z)]
    simp [div_self h1z]
  refine ⟨h2, ?_⟩
  rw [hpole, norm_one, hμ]
  have hden : ‖z‖ + 1 ≠ 0 := by linarith [norm_nonneg z]
  field_simp [hden]
  ring

/-- **Counterexample to unguarded Theorem 3.1**: for `f(z) = ((1 + z) / (1 - z)) ^ (1 / 2)` and
`z = -1 / 4`, we have `IsLocallyUnivalentOnDisc f`, `lowerLinearOrder f = 1 / 2 > 0`, and
`‖bmaPole f (-1 / 4)‖ = 7 / 2 > 3 / 2 = (1 + μ_f * ‖-1 / 4‖) / (‖-1 / 4‖ + μ_f)`. -/
theorem theorem_3_1_counterexample :
    ∃ (f : ℂ → ℂ) (z : ℂ),
      IsLocallyUnivalentOnDisc f ∧ 0 < lowerLinearOrder f ∧
        z ∈ Metric.ball (0 : ℂ) 1 ∧ iteratedDeriv 2 f z ≠ 0 ∧
        (1 + lowerLinearOrder f * ‖z‖) / (‖z‖ + lowerLinearOrder f) < ‖bmaPole f z‖ := by
  have ha : (1 / 2 : ℝ) ≠ 0 := by norm_num
  let z : ℂ := (-1 / 4 : ℂ)
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    dsimp [z]
    norm_num
  have haz : (((1 / 2 : ℝ) : ℂ) + z) ≠ 0 := by
    dsimp [z]
    norm_num
  have hμ : lowerLinearOrder (powerCayley (1 / 2)) = 1 / 2 := by
    rw [lowerLinearOrder_powerCayley ha]
    norm_num
  have h2 : iteratedDeriv 2 (powerCayley (1 / 2)) z ≠ 0 := by
    rw [ne_eq, iteratedDeriv_two_powerCayley_eq_zero_iff ha hz]
    exact haz
  have hpole : bmaPole (powerCayley (1 / 2)) z = (7 / 2 : ℂ) := by
    rw [bmaPole_powerCayley ha hz haz]
    dsimp [z]
    norm_num
  refine ⟨powerCayley (1 / 2), z, isLocallyUnivalentOnDisc_powerCayley ha, ?_, hz, h2, ?_⟩
  · linarith
  · rw [hμ, hpole]
    dsimp [z]
    norm_num

end Theorem31

/-! ### Proposition 3.3 and Theorem 3.4: Apollonian localization via `α_f` and `μ_f` -/

section Localization

private lemma mobius_den_ne_zero_of_mem_ball (a : Complex.UnitDisc) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 + starRingEnd ℂ (a : ℂ) * w ≠ 0 := by
  have htri : 1 - ‖(a : ℂ)‖ * ‖w‖ ≤ ‖1 + starRingEnd ℂ (a : ℂ) * w‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-(starRingEnd ℂ (a : ℂ) * w))
    simpa [norm_mul, Complex.norm_conj] using h1
  have hpos : 0 < ‖1 + starRingEnd ℂ (a : ℂ) * w‖ := by
    nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ), mem_ball_zero_iff.mp hw, norm_nonneg w]
  exact norm_pos_iff.mp hpos

private lemma norm_mobius_lt_one_of_mem_ball (a : Complex.UnitDisc) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖(w + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * w)‖ < 1 := by
  have hden : 1 + starRingEnd ℂ (a : ℂ) * w ≠ 0 := mobius_den_ne_zero_of_mem_ball a hw
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  have hid : ‖1 + starRingEnd ℂ (a : ℂ) * w‖ ^ 2 - ‖w + (a : ℂ)‖ ^ 2 =
      (1 - ‖(a : ℂ)‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have h1a : 0 < 1 - ‖(a : ℂ)‖ ^ 2 := by nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ)]
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
  have hsq : ‖w + (a : ℂ)‖ ^ 2 < ‖1 + starRingEnd ℂ (a : ℂ) * w‖ ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

private lemma bddAbove_norm_pommerenkeOp_of_one_le_upperLinearOrder {f : ℂ → ℂ}
    (hα : 1 ≤ upperLinearOrder f) :
    BddAbove ((fun z ↦ ‖pommerenkeOp f z‖) '' Metric.ball (0 : ℂ) 1) := by
  by_contra hnot
  have h0 : upperLinearOrder f = 0 := by
    rw [upperLinearOrder_def]
    exact Real.sSup_of_not_bddAbove hnot
  linarith

/-- **Proposition 3.3**: for locally univalent `f` with `1 ≤ upperLinearOrder f`,
`a : Complex.UnitDisc`, and `f''(a) ≠ 0`, the pole `bmaPole f a` lies outside the image of
`Metric.ball 0 (upperLinearOrder f)⁻¹` under the disk automorphism
`σ_a(w) = (w + a) / (1 + conj a * w)`. -/
theorem prop_3_3_pole_notMem_image_ball {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    (hα : 1 ≤ upperLinearOrder f) (a : Complex.UnitDisc)
    (h2 : iteratedDeriv 2 f (a : ℂ) ≠ 0) :
    bmaPole f (a : ℂ) ∉
      (fun w ↦ (w + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * w)) ''
        Metric.ball (0 : ℂ) (upperLinearOrder f)⁻¹ := by
  rintro ⟨w, hw, hpole_eq⟩
  dsimp only at hpole_eq
  have hα_pos : 0 < upperLinearOrder f := by linarith
  have hinv_le : (upperLinearOrder f)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
  have hw_lt_inv : ‖w‖ < (upperLinearOrder f)⁻¹ := mem_ball_zero_iff.mp hw
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw_lt_inv.trans_le hinv_le)
  have hpole_lt : ‖bmaPole f (a : ℂ)‖ < 1 := by
    rw [← hpole_eq]
    exact norm_mobius_lt_one_of_mem_ball a hw_ball
  have ha_mem : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr a.norm_lt_one
  have hA_gt : 1 < ‖pommerenkeOp f (a : ℂ)‖ :=
    (norm_pommerenkeOp_gt_one_iff_norm_bmaPole_lt_one hf ha_mem h2).mpr hpole_lt
  have hA_ne : pommerenkeOp f (a : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
  have hA_le : ‖pommerenkeOp f (a : ℂ)‖ ≤ upperLinearOrder f :=
    norm_pommerenkeOp_le_upperLinearOrder (bddAbove_norm_pommerenkeOp_of_one_le_upperLinearOrder hα)
      ha_mem
  rw [bmaPole_eq_moebius_inv_pommerenkeOp hf ha_mem hA_ne h2] at hpole_eq
  set u : ℂ := (pommerenkeOp f (a : ℂ))⁻¹
  have hden_w : 1 + starRingEnd ℂ (a : ℂ) * w ≠ 0 := mobius_den_ne_zero_of_mem_ball a hw_ball
  have hden_u : 1 + starRingEnd ℂ (a : ℂ) * u ≠ 0 := by
    intro h0
    have hmul : (1 + starRingEnd ℂ (a : ℂ) * (pommerenkeOp f (a : ℂ))⁻¹) *
        pommerenkeOp f (a : ℂ) = 0 := by
      change (1 + starRingEnd ℂ (a : ℂ) * u) * pommerenkeOp f (a : ℂ) = 0
      rw [h0, zero_mul]
    rw [add_mul, mul_assoc, inv_mul_cancel₀ hA_ne, mul_one, pommerenkeOp_apply] at hmul
    have h1a_eq : ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 - (a : ℂ) * starRingEnd ℂ (a : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul',
        mul_comm]
    have h1a_ne : 1 - (a : ℂ) * starRingEnd ℂ (a : ℂ) ≠ 0 := by
      rw [← h1a_eq]
      exact Complex.ofReal_ne_zero.mpr (by nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ)])
    have hP_zero : (1 - (a : ℂ) * starRingEnd ℂ (a : ℂ)) * preSchwarzian f (a : ℂ) = 0 := by
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, h1a_eq] at hmul
      linear_combination 2 * hmul
    have hP0 : preSchwarzian f (a : ℂ) = 0 := (mul_eq_zero.mp hP_zero).resolve_left h1a_ne
    exact h2 ((div_eq_zero_iff.mp hP0).resolve_right (hf.2 (a : ℂ) ha_mem))
  have hcross : (w + (a : ℂ)) * (1 + starRingEnd ℂ (a : ℂ) * u) =
      (u + (a : ℂ)) * (1 + starRingEnd ℂ (a : ℂ) * w) :=
    (div_eq_div_iff hden_w hden_u).mp hpole_eq
  have h1a_ne : 1 - (a : ℂ) * starRingEnd ℂ (a : ℂ) ≠ 0 := by
    have h1a_eq : ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 - (a : ℂ) * starRingEnd ℂ (a : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul',
        mul_comm]
    rw [← h1a_eq]
    exact Complex.ofReal_ne_zero.mpr (by nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ)])
  have hwu_mul : (w - u) * (1 - (a : ℂ) * starRingEnd ℂ (a : ℂ)) = 0 := by
    linear_combination hcross
  have hwu : w = u := sub_eq_zero.mp ((mul_eq_zero.mp hwu_mul).resolve_right h1a_ne)
  have hu_ge : (upperLinearOrder f)⁻¹ ≤ ‖u‖ := by
    dsimp [u]
    rw [norm_inv]
    exact inv_anti₀ (zero_lt_one.trans hA_gt) hA_le
  rw [hwu] at hw_lt_inv
  linarith

/-- **Proposition 3.3 (inverse-Möbius norm form)**: under the hypotheses of
`prop_3_3_pole_notMem_image_ball`, when `(f ∘ σ_a)''(0) ≠ 0`,
`(upperLinearOrder f)⁻¹ ≤ ‖(bmaPole f a - a) / (1 - conj a * bmaPole f a)‖`. -/
theorem prop_3_3_norm_inv_moebius_ge {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    (hα : 1 ≤ upperLinearOrder f) (a : Complex.UnitDisc)
    (h2 : iteratedDeriv 2 f (a : ℂ) ≠ 0)
    (h2F : iteratedDeriv 2
      (fun w ↦ f ((w + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * w))) 0 ≠ 0) :
    (upperLinearOrder f)⁻¹ ≤
      ‖(bmaPole f (a : ℂ) - (a : ℂ)) /
        (1 - starRingEnd ℂ (a : ℂ) * bmaPole f (a : ℂ))‖ := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have ha_mem : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr a.norm_lt_one
  have hσ0 : ((0 : ℂ) + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * 0) = (a : ℂ) := by simp
  have h2f' : iteratedDeriv 2 f (((0 : ℂ) + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * 0)) ≠ 0 := by
    rwa [hσ0]
  have hcomp := bmaPole_comp_discMoebius hf a h0_mem h2f' h2F
  rw [hσ0] at hcomp
  let F : ℂ → ℂ := fun w ↦ f ((w + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * w))
  have hF : IsLocallyUnivalentOnDisc F := hf.comp_discMoebius a
  have hA0 : pommerenkeOp F 0 = (1 / 2 : ℂ) * preSchwarzian F 0 := by
    rw [pommerenkeOp_apply]
    simp
  have hP0 : bmaPole F 0 = 2 / preSchwarzian F 0 := by
    rw [bmaPole_eq_add_two_div_preSchwarzian, zero_add]
  have hPF_ne : preSchwarzian F 0 ≠ 0 := div_ne_zero h2F (hF.2 0 h0_mem)
  have hnorm_P0 : ‖bmaPole F 0‖ = ‖pommerenkeOp F 0‖⁻¹ := by
    rw [hP0, hA0, norm_div, norm_mul, norm_div, Complex.norm_ofNat, norm_one]
    field_simp [norm_ne_zero_iff.mpr hPF_ne]
  have hnorm_AF0 : ‖pommerenkeOp F 0‖ = ‖pommerenkeOp f (a : ℂ)‖ := by
    have hcomp_op : pommerenkeOp F 0 = pommerenkeOp f (a : ℂ) := by
      have h1F : deriv F 0 ≠ 0 := hF.2 0 h0_mem
      have h1f : deriv f (a : ℂ) ≠ 0 := hf.2 (a : ℂ) ha_mem
      have hA_ne : pommerenkeOp f (a : ℂ) ≠ 0 := by
        intro h0
        have hp : preSchwarzian f (a : ℂ) = 2 * starRingEnd ℂ (a : ℂ) /
            ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
          have h1a_ne : ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (by nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ)])
          rw [pommerenkeOp_apply, Complex.ofReal_div, Complex.ofReal_ofNat] at h0
          rw [eq_div_iff h1a_ne]
          linear_combination 2 * h0
        have hpole_a : bmaPole f (a : ℂ) = (starRingEnd ℂ (a : ℂ))⁻¹ := by
          have ha_ne : (a : ℂ) ≠ 0 := by
            intro ha0
            rw [ha0] at hp h2 h1f
            rw [map_zero, mul_zero, zero_div] at hp
            exact h2 ((div_eq_zero_iff.mp hp).resolve_right h1f)
          have hca : starRingEnd ℂ (a : ℂ) ≠ 0 := star_ne_zero.mpr ha_ne
          have h1a_eq : ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 - (a : ℂ) * starRingEnd ℂ (a : ℂ) := by
            rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul',
              mul_comm]
          rw [bmaPole_eq_add_two_div_preSchwarzian, hp, h1a_eq]
          field_simp [hca]
          ring
        have ha_ne : (a : ℂ) ≠ 0 := by
          intro ha0
          rw [ha0] at hp h2 h1f
          rw [map_zero, mul_zero, zero_div] at hp
          exact h2 ((div_eq_zero_iff.mp hp).resolve_right h1f)
        have hca : starRingEnd ℂ (a : ℂ) ≠ 0 := star_ne_zero.mpr ha_ne
        have hP0_zero : bmaPole F 0 = 0 := by
          change bmaPole F 0 =
            (bmaPole f (a : ℂ) - (a : ℂ)) /
              (1 - starRingEnd ℂ (a : ℂ) * bmaPole f (a : ℂ)) at hcomp
          rw [hcomp, hpole_a, mul_inv_cancel₀ hca, sub_self, div_zero]
        rw [hP0, div_eq_zero_iff] at hP0_zero
        rcases hP0_zero with h20 | hPF0
        · exact two_ne_zero h20
        · exact hPF_ne hPF0
      have hlem := bmaPole_eq_moebius_inv_pommerenkeOp hf ha_mem hA_ne h2
      have hden_a : 1 - starRingEnd ℂ (a : ℂ) * bmaPole f (a : ℂ) ≠ 0 := by
        intro h0
        have hP0_zero : bmaPole F 0 = 0 := by
          change bmaPole F 0 =
            (bmaPole f (a : ℂ) - (a : ℂ)) /
              (1 - starRingEnd ℂ (a : ℂ) * bmaPole f (a : ℂ)) at hcomp
          rw [hcomp, h0, div_zero]
        rw [hP0, div_eq_zero_iff] at hP0_zero
        rcases hP0_zero with h20 | hPF0
        · exact two_ne_zero h20
        · exact hPF_ne hPF0
      have hden_u : 1 + starRingEnd ℂ (a : ℂ) * (pommerenkeOp f (a : ℂ))⁻¹ ≠ 0 := by
        intro h0
        apply h2
        have hmul : (1 + starRingEnd ℂ (a : ℂ) * (pommerenkeOp f (a : ℂ))⁻¹) *
            pommerenkeOp f (a : ℂ) = 0 := by
          rw [h0, zero_mul]
        rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hA_ne, mul_one, pommerenkeOp_apply] at hmul
        have h1a_eq : ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 - (a : ℂ) * starRingEnd ℂ (a : ℂ) := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul',
            mul_comm]
        have h1a_ne' : 1 - (a : ℂ) * starRingEnd ℂ (a : ℂ) ≠ 0 := by
          rw [← h1a_eq]
          exact Complex.ofReal_ne_zero.mpr (by nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ)])
        have hP_zero : (1 - (a : ℂ) * starRingEnd ℂ (a : ℂ)) * preSchwarzian f (a : ℂ) = 0 := by
          rw [Complex.ofReal_div, Complex.ofReal_ofNat, h1a_eq] at hmul
          linear_combination 2 * hmul
        have hP0' : preSchwarzian f (a : ℂ) = 0 := (mul_eq_zero.mp hP_zero).resolve_left h1a_ne'
        exact (div_eq_zero_iff.mp hP0').resolve_right h1f
      have h1a_ne : 1 - (a : ℂ) * starRingEnd ℂ (a : ℂ) ≠ 0 := by
        have h1a_eq : ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 - (a : ℂ) * starRingEnd ℂ (a : ℂ) := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul',
            mul_comm]
        rw [← h1a_eq]
        exact Complex.ofReal_ne_zero.mpr (by nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ)])
      have hP0_inv : bmaPole F 0 = (pommerenkeOp f (a : ℂ))⁻¹ := by
        change bmaPole F 0 =
          (bmaPole f (a : ℂ) - (a : ℂ)) /
            (1 - starRingEnd ℂ (a : ℂ) * bmaPole f (a : ℂ)) at hcomp
        rw [hcomp, hlem]
        set u : ℂ := (pommerenkeOp f (a : ℂ))⁻¹
        have hnum_eq : (u + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * u) - (a : ℂ) =
            u * (1 - (a : ℂ) * starRingEnd ℂ (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * u) := by
          rw [div_sub' hden_u]
          congr 1
          ring
        have hden_eq :
            1 - starRingEnd ℂ (a : ℂ) * ((u + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * u)) =
              (1 - (a : ℂ) * starRingEnd ℂ (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * u) := by
          rw [← mul_div_assoc, one_sub_div hden_u]
          congr 1
          ring
        rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hden_u, mul_div_cancel_right₀ _ h1a_ne]
      have hP0_inv' : ((1 / 2 : ℂ) * preSchwarzian F 0)⁻¹ = (pommerenkeOp f (a : ℂ))⁻¹ := by
        rw [hP0] at hP0_inv
        convert hP0_inv using 1
        field_simp [hPF_ne]
      rw [hA0]
      exact inv_injective hP0_inv'
    rw [hcomp_op]
  rw [← hcomp]
  change (upperLinearOrder f)⁻¹ ≤ ‖bmaPole F 0‖
  rw [hnorm_P0, hnorm_AF0]
  have hA_le : ‖pommerenkeOp f (a : ℂ)‖ ≤ upperLinearOrder f :=
    norm_pommerenkeOp_le_upperLinearOrder (bddAbove_norm_pommerenkeOp_of_one_le_upperLinearOrder hα)
      ha_mem
  have hAF0_ne : pommerenkeOp F 0 ≠ 0 := by
    rw [hA0]
    exact mul_ne_zero (by norm_num) hPF_ne
  have hA_pos : 0 < ‖pommerenkeOp f (a : ℂ)‖ := by
    rw [← hnorm_AF0]
    exact norm_pos_iff.mpr hAF0_ne
  exact inv_anti₀ hA_pos hA_le

private lemma apollonian_moebius_diff {z w : ℂ} (hden : 1 + starRingEnd ℂ z * w ≠ 0) {c : ℝ}
    (hc : c ^ 2 - ‖z‖ ^ 2 ≠ 0) :
    (w + z) / (1 + starRingEnd ℂ z * w) -
        (((c ^ 2 - 1) / (c ^ 2 - ‖z‖ ^ 2) : ℝ) : ℂ) * z =
      (((1 - ‖z‖ ^ 2) / (c ^ 2 - ‖z‖ ^ 2) : ℝ) : ℂ) *
        (((c : ℂ) ^ 2 * w + z) / (1 + starRingEnd ℂ z * w)) := by
  have hzc : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', mul_comm]
  have hcc : (c : ℂ) ^ 2 - z * starRingEnd ℂ z ≠ 0 := by
    rw [← Complex.ofReal_pow, ← hzc, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hc
  push_cast at hzc ⊢
  rw [hzc, div_mul_eq_mul_div, div_sub_div _ _ hden hcc, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hden hcc) (mul_ne_zero hcc hden)]
  ring

private lemma apollonian_norm_sq_diff (z w : ℂ) (c : ℝ) :
    ‖(c : ℂ) ^ 2 * w + z‖ ^ 2 - c ^ 2 * ‖1 + starRingEnd ℂ z * w‖ ^ 2 =
      (c ^ 2 - ‖z‖ ^ 2) * (c ^ 2 * ‖w‖ ^ 2 - 1) := by
  simp only [← normSq_eq_norm_sq]
  simp only [normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im, sq, ofReal_re,
    ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma apollonian_lower_of_norm_pommerenkeOp_le {f : ℂ → ℂ}
    (hf : IsLocallyUnivalentOnDisc f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h2 : iteratedDeriv 2 f z ≠ 0) {c : ℝ} (hc1 : 1 ≤ c) (hA_le : ‖pommerenkeOp f z‖ ≤ c) :
    c * (1 - ‖z‖ ^ 2) / (c ^ 2 - ‖z‖ ^ 2) ≤
      ‖bmaPole f z - (((c ^ 2 - 1) / (c ^ 2 - ‖z‖ ^ 2) : ℝ) : ℂ) * z‖ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hc_pos : 0 < c := by linarith
  have hcz_pos : 0 < c ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  by_cases hA : pommerenkeOp f z = 0
  · have h1 : deriv f z ≠ 0 := hf.2 z hz
    have hP : preSchwarzian f z ≠ 0 := div_ne_zero h2 h1
    have hz_ne : z ≠ 0 := by
      rintro rfl
      rw [pommerenkeOp_apply] at hA
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        ofReal_div, ofReal_one, ofReal_ofNat, map_zero] at hA
      exact hP (by linear_combination 2 * hA)
    have h1z_eq : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * starRingEnd ℂ z := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul',
        mul_comm]
    have h1zc : 1 - z * starRingEnd ℂ z ≠ 0 := by
      rw [← h1z_eq]
      exact Complex.ofReal_ne_zero.mpr h1z_pos.ne'
    have hP_val : preSchwarzian f z = 2 * starRingEnd ℂ z / (1 - z * starRingEnd ℂ z) := by
      rw [pommerenkeOp_apply, Complex.ofReal_div, Complex.ofReal_ofNat, h1z_eq] at hA
      rw [eq_div_iff h1zc]
      linear_combination 2 * hA
    have hcz : starRingEnd ℂ z ≠ 0 := star_ne_zero.mpr hz_ne
    have hpole_eq : bmaPole f z = (starRingEnd ℂ z)⁻¹ := by
      rw [bmaPole_eq_add_two_div_preSchwarzian, hP_val]
      field_simp [hcz, h1zc]
      ring
    have hdiff_eq : bmaPole f z - (((c ^ 2 - 1) / (c ^ 2 - ‖z‖ ^ 2) : ℝ) : ℂ) * z =
        (((c ^ 2 * (1 - ‖z‖ ^ 2)) / (‖z‖ ^ 2 * (c ^ 2 - ‖z‖ ^ 2)) : ℝ) : ℂ) * z := by
      have hzc : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
        rw [Complex.ofReal_pow, ← Complex.conj_mul', mul_comm]
      have hzc_ne : z * starRingEnd ℂ z ≠ 0 := mul_ne_zero hz_ne hcz
      have hcc_ne : (c : ℂ) ^ 2 - z * starRingEnd ℂ z ≠ 0 := by
        rw [← hzc, ← Complex.ofReal_pow, ← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr hcz_pos.ne'
      rw [hpole_eq]
      push_cast at hzc ⊢
      rw [hzc, ← one_div (starRingEnd ℂ z), div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_sub_div _ _ hcz hcc_ne, div_eq_div_iff (mul_ne_zero hcz hcc_ne)
          (mul_ne_zero hzc_ne hcc_ne)]
      ring
    rw [hdiff_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have halg : c ^ 2 * (1 - ‖z‖ ^ 2) / (‖z‖ ^ 2 * (c ^ 2 - ‖z‖ ^ 2)) * ‖z‖ =
        (c / ‖z‖) * (c * (1 - ‖z‖ ^ 2) / (c ^ 2 - ‖z‖ ^ 2)) := by
      field_simp [hz_pos.ne', hcz_pos.ne']
    rw [halg]
    have hc_div : 1 ≤ c / ‖z‖ := (one_le_div hz_pos).mpr (by linarith)
    nlinarith [div_pos (mul_pos hc_pos h1z_pos) hcz_pos]
  · have hA_pos : 0 < ‖pommerenkeOp f z‖ := norm_pos_iff.mpr hA
    rw [bmaPole_eq_moebius_inv_pommerenkeOp hf hz hA h2]
    set w : ℂ := (pommerenkeOp f z)⁻¹
    have hw_ge : c⁻¹ ≤ ‖w‖ := by
      dsimp [w]
      rw [norm_inv]
      exact inv_anti₀ hA_pos hA_le
    have hden_ne : 1 + starRingEnd ℂ z * w ≠ 0 := by
      intro h0
      apply h2
      have h1 : deriv f z ≠ 0 := hf.2 z hz
      have h1z_eq : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * starRingEnd ℂ z := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul',
          mul_comm]
      have h1zc : 1 - z * starRingEnd ℂ z ≠ 0 := by
        rw [← h1z_eq]
        exact Complex.ofReal_ne_zero.mpr h1z_pos.ne'
      have hmul : (1 + starRingEnd ℂ z * (pommerenkeOp f z)⁻¹) * pommerenkeOp f z = 0 := by
        change (1 + starRingEnd ℂ z * w) * pommerenkeOp f z = 0
        rw [h0, zero_mul]
      rw [add_mul, mul_assoc, inv_mul_cancel₀ hA, mul_one, pommerenkeOp_apply,
        Complex.ofReal_div, Complex.ofReal_ofNat, h1z_eq] at hmul
      have hsub : (1 - z * starRingEnd ℂ z) * preSchwarzian f z = 0 := by
        linear_combination 2 * hmul
      have hp : preSchwarzian f z = 0 := (mul_eq_zero.mp hsub).resolve_left h1zc
      exact (div_eq_zero_iff.mp hp).resolve_right h1
    rw [apollonian_moebius_diff hden_ne hcz_pos.ne', norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg h1z_pos.le hcz_pos.le), norm_div, ← mul_div_assoc,
      le_div_iff₀ (norm_pos_iff.mpr hden_ne)]
    have hcw : 1 ≤ c * ‖w‖ := by
      have h := mul_le_mul_of_nonneg_left hw_ge hc_pos.le
      rwa [mul_inv_cancel₀ hc_pos.ne'] at h
    have hw1 : 0 ≤ c ^ 2 * ‖w‖ ^ 2 - 1 := by
      nlinarith [mul_nonneg hc_pos.le (norm_nonneg w)]
    have hprod : 0 ≤ (c ^ 2 - ‖z‖ ^ 2) * (c ^ 2 * ‖w‖ ^ 2 - 1) :=
      mul_nonneg hcz_pos.le hw1
    have hsq_diff := apollonian_norm_sq_diff z w c
    have hsq_ge : c ^ 2 * ‖1 + starRingEnd ℂ z * w‖ ^ 2 ≤ ‖(c : ℂ) ^ 2 * w + z‖ ^ 2 := by
      linarith
    have hnorm_ge : c * ‖1 + starRingEnd ℂ z * w‖ ≤ ‖(c : ℂ) ^ 2 * w + z‖ := by
      nlinarith [norm_nonneg ((c : ℂ) ^ 2 * w + z),
        mul_nonneg hc_pos.le (norm_nonneg (1 + starRingEnd ℂ z * w))]
    calc
      c * (1 - ‖z‖ ^ 2) / (c ^ 2 - ‖z‖ ^ 2) * ‖1 + starRingEnd ℂ z * w‖
        = (1 - ‖z‖ ^ 2) / (c ^ 2 - ‖z‖ ^ 2) * (c * ‖1 + starRingEnd ℂ z * w‖) := by ring
      _ ≤ (1 - ‖z‖ ^ 2) / (c ^ 2 - ‖z‖ ^ 2) * ‖(c : ℂ) ^ 2 * w + z‖ :=
          mul_le_mul_of_nonneg_left hnorm_ge (div_nonneg h1z_pos.le hcz_pos.le)

/-- **Theorem 3.4 (i)**: for locally univalent `f` with `1 ≤ upperLinearOrder f` and
`z ∈ Metric.ball (0 : ℂ) 1` with `f''(z) ≠ 0`, `P_f(z)` lies outside the open Apollonian disk
centered at `((α_f^2 - 1) / (α_f^2 - ‖z‖^2)) * z` of radius
`α_f * (1 - ‖z‖^2) / (α_f^2 - ‖z‖^2)`. -/
theorem theorem_3_4_i {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    (hα : 1 ≤ upperLinearOrder f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h2 : iteratedDeriv 2 f z ≠ 0) :
    upperLinearOrder f * (1 - ‖z‖ ^ 2) / (upperLinearOrder f ^ 2 - ‖z‖ ^ 2) ≤
      ‖bmaPole f z -
        (((upperLinearOrder f ^ 2 - 1) / (upperLinearOrder f ^ 2 - ‖z‖ ^ 2) : ℝ) : ℂ) * z‖ :=
  apollonian_lower_of_norm_pommerenkeOp_le hf hz h2 hα
    (norm_pommerenkeOp_le_upperLinearOrder
      (bddAbove_norm_pommerenkeOp_of_one_le_upperLinearOrder hα) hz)

/-- **Theorem 3.4 (ii)**: for locally univalent `f` and `z ∈ Metric.ball (0 : ℂ) 1` with
`‖z‖ < lowerLinearOrder f`, `f''(z) ≠ 0` automatically and `P_f(z)` lies inside the closed
Apollonian disk centered at `((μ_f^2 - 1) / (μ_f^2 - ‖z‖^2)) * z` of radius
`μ_f * (1 - ‖z‖^2) / (μ_f^2 - ‖z‖^2)`. -/
theorem theorem_3_4_ii {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    {z : ℂ} (hz1 : z ∈ Metric.ball (0 : ℂ) 1) (hz : ‖z‖ < lowerLinearOrder f) :
    ‖bmaPole f z -
      (((lowerLinearOrder f ^ 2 - 1) / (lowerLinearOrder f ^ 2 - ‖z‖ ^ 2) : ℝ) : ℂ) * z‖ ≤
      lowerLinearOrder f * (1 - ‖z‖ ^ 2) / (lowerLinearOrder f ^ 2 - ‖z‖ ^ 2) := by
  set μ : ℝ := lowerLinearOrder f
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz1
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hμ_pos : 0 < μ := lt_of_le_of_lt (norm_nonneg z) hz
  have hμz_pos : 0 < μ ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hμ_le_A : μ ≤ ‖pommerenkeOp f z‖ := lowerLinearOrder_le_norm_pommerenkeOp f hz1
  have h2 : iteratedDeriv 2 f z ≠ 0 := by
    intro h2z
    rw [pommerenkeOp_apply, preSchwarzian_apply, h2z, zero_div, mul_zero, zero_sub, norm_neg,
      Complex.norm_conj] at hμ_le_A
    linarith
  have hA_pos : 0 < ‖pommerenkeOp f z‖ := lt_of_lt_of_le hμ_pos hμ_le_A
  have hA_ne : pommerenkeOp f z ≠ 0 := norm_pos_iff.mp hA_pos
  rw [bmaPole_eq_moebius_inv_pommerenkeOp hf hz1 hA_ne h2]
  set w : ℂ := (pommerenkeOp f z)⁻¹
  have hw_le : ‖w‖ ≤ μ⁻¹ := by
    dsimp [w]
    rw [norm_inv]
    exact inv_anti₀ hμ_pos hμ_le_A
  have hden_ne : 1 + starRingEnd ℂ z * w ≠ 0 := by
    intro h0
    apply h2
    have h1 : deriv f z ≠ 0 := hf.2 z hz1
    have h1z_eq : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * starRingEnd ℂ z := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul',
        mul_comm]
    have h1zc : 1 - z * starRingEnd ℂ z ≠ 0 := by
      rw [← h1z_eq]
      exact Complex.ofReal_ne_zero.mpr h1z_pos.ne'
    have hmul : (1 + starRingEnd ℂ z * (pommerenkeOp f z)⁻¹) * pommerenkeOp f z = 0 := by
      change (1 + starRingEnd ℂ z * w) * pommerenkeOp f z = 0
      rw [h0, zero_mul]
    rw [add_mul, mul_assoc, inv_mul_cancel₀ hA_ne, mul_one, pommerenkeOp_apply,
      Complex.ofReal_div, Complex.ofReal_ofNat, h1z_eq] at hmul
    have hsub : (1 - z * starRingEnd ℂ z) * preSchwarzian f z = 0 := by
      linear_combination 2 * hmul
    have hp : preSchwarzian f z = 0 := (mul_eq_zero.mp hsub).resolve_left h1zc
    exact (div_eq_zero_iff.mp hp).resolve_right h1
  rw [apollonian_moebius_diff hden_ne hμz_pos.ne', norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg h1z_pos.le hμz_pos.le), norm_div, ← mul_div_assoc,
    div_le_iff₀ (norm_pos_iff.mpr hden_ne)]
  have hμw : μ * ‖w‖ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hw_le hμ_pos.le
    rwa [mul_inv_cancel₀ hμ_pos.ne'] at h
  have hw1 : μ ^ 2 * ‖w‖ ^ 2 - 1 ≤ 0 := by
    nlinarith [mul_nonneg hμ_pos.le (norm_nonneg w)]
  have hprod : (μ ^ 2 - ‖z‖ ^ 2) * (μ ^ 2 * ‖w‖ ^ 2 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hμz_pos.le hw1
  have hsq_diff := apollonian_norm_sq_diff z w μ
  have hsq_le : ‖(μ : ℂ) ^ 2 * w + z‖ ^ 2 ≤ μ ^ 2 * ‖1 + starRingEnd ℂ z * w‖ ^ 2 := by
    linarith
  have hnorm_le : ‖(μ : ℂ) ^ 2 * w + z‖ ≤ μ * ‖1 + starRingEnd ℂ z * w‖ := by
    nlinarith [norm_nonneg ((μ : ℂ) ^ 2 * w + z),
      mul_nonneg hμ_pos.le (norm_nonneg (1 + starRingEnd ℂ z * w))]
  calc
    (1 - ‖z‖ ^ 2) / (μ ^ 2 - ‖z‖ ^ 2) * ‖(μ : ℂ) ^ 2 * w + z‖
      ≤ (1 - ‖z‖ ^ 2) / (μ ^ 2 - ‖z‖ ^ 2) * (μ * ‖1 + starRingEnd ℂ z * w‖) :=
        mul_le_mul_of_nonneg_left hnorm_le (div_nonneg h1z_pos.le hμz_pos.le)
    _ = μ * (1 - ‖z‖ ^ 2) / (μ ^ 2 - ‖z‖ ^ 2) * ‖1 + starRingEnd ℂ z * w‖ := by ring

end Localization

/-! ### Remark 3.5: convex/concave limits and normalized schlicht functions `S` -/

section Remark35

/-- **Remark 3.5 (convex limit `α_f = 1`)**: if `upperLinearOrder f = 1`, then `1 ≤ ‖bmaPole f z‖`
for every `z ∈ Metric.ball (0 : ℂ) 1` with `f''(z) ≠ 0`. -/
theorem norm_bmaPole_ge_one_of_upperLinearOrder_eq_one {f : ℂ → ℂ}
    (hf : IsLocallyUnivalentOnDisc f) (hα : upperLinearOrder f = 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (h2 : iteratedDeriv 2 f z ≠ 0) :
    1 ≤ ‖bmaPole f z‖ := by
  have h := theorem_3_4_i hf (by linarith) hz h2
  rw [hα] at h
  have hden : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  simpa [div_self hden] using h

/-- **Remark 3.5 (concave limit `μ_f = 1`)**: if `lowerLinearOrder f = 1`, then `‖bmaPole f z‖ ≤ 1`
for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_bmaPole_le_one_of_lowerLinearOrder_eq_one {f : ℂ → ℂ}
    (hf : IsLocallyUnivalentOnDisc f) (hμ : lowerLinearOrder f = 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖bmaPole f z‖ ≤ 1 := by
  have hz' : ‖z‖ < lowerLinearOrder f := by
    rw [hμ]
    exact mem_ball_zero_iff.mp hz
  have h := theorem_3_4_ii hf hz hz'
  rw [hμ] at h
  have hden : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  simpa [div_self hden] using h

/-- Every normalized univalent (*schlicht*) function `f ∈ S` is locally univalent on
`Metric.ball (0 : ℂ) 1`. -/
theorem isLocallyUnivalentOnDisc_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    IsLocallyUnivalentOnDisc f :=
  ⟨hf.differentiableOn, fun _ hz ↦ TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn
    isOpen_ball hf.injOn hz⟩

/-- Pointwise Pommerenke bound `‖A_f(z)‖ ≤ 2` for normalized univalent functions `f ∈ S` on
`Metric.ball (0 : ℂ) 1`. -/
theorem norm_pommerenkeOp_le_two_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖pommerenkeOp f z‖ ≤ 2 := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [pommerenkeOp_apply, preSchwarzian_apply, hf.deriv_zero]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      ofReal_div, ofReal_one, ofReal_ofNat, div_one, map_zero]
    have hb := Complex.norm_iteratedDeriv_two_zero_div_two_le_two hf
    have heq : (1 / 2 : ℂ) * iteratedDeriv 2 f 0 = iteratedDeriv 2 f 0 / 2 := by ring
    rwa [heq]
  · have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have h1z_ne : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1z_pos.ne'
    have hzc : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      rw [Complex.ofReal_pow, ← Complex.conj_mul', mul_comm]
    have hid : pommerenkeOp f z =
        (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (2 * z)) *
          (z * preSchwarzian f z - ((2 * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ)) := by
      rw [pommerenkeOp_apply, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_ofNat, hzc]
      field_simp [hz0, h1z_ne]
    have hdist := Complex.norm_mul_iteratedDeriv_two_div_deriv_sub_le hf hz
    rw [← preSchwarzian_apply] at hdist
    rw [hid, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg h1z_pos.le,
      norm_mul, Complex.norm_ofNat]
    calc
      (1 - ‖z‖ ^ 2) / (2 * ‖z‖) *
          ‖z * preSchwarzian f z - ((2 * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ)‖
        ≤ (1 - ‖z‖ ^ 2) / (2 * ‖z‖) * (4 * ‖z‖ / (1 - ‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = 2 := by field_simp [hz_pos.ne', h1z_pos.ne']; ring

/-- **Remark 3.5 (linear-invariant order bound for `S`)**: every normalized univalent function
`f ∈ S` satisfies `upperLinearOrder f ≤ 2`. -/
theorem upperLinearOrder_le_two_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    upperLinearOrder f ≤ 2 := by
  rw [upperLinearOrder_def]
  refine csSup_le ⟨‖pommerenkeOp f 0‖, 0, mem_ball_self one_pos, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact norm_pommerenkeOp_le_two_of_isSchlicht hf hz

/-- **Remark 3.5 (pole localization for `S`)**: for every normalized univalent function `f ∈ S` and
every `z ∈ Metric.ball (0 : ℂ) 1` with `f''(z) ≠ 0`,
`2 * (1 - ‖z‖ ^ 2) / (4 - ‖z‖ ^ 2) ≤ ‖bmaPole f z - (3 / (4 - ‖z‖ ^ 2)) * z‖`. -/
theorem remark_3_5_schlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (h2 : iteratedDeriv 2 f z ≠ 0) :
    2 * (1 - ‖z‖ ^ 2) / (4 - ‖z‖ ^ 2) ≤
      ‖bmaPole f z - (((3 : ℝ) / (4 - ‖z‖ ^ 2) : ℝ) : ℂ) * z‖ := by
  have h := apollonian_lower_of_norm_pommerenkeOp_le (isLocallyUnivalentOnDisc_of_isSchlicht hf)
    hz h2 (by norm_num : (1 : ℝ) ≤ 2) (norm_pommerenkeOp_le_two_of_isSchlicht hf hz)
  have hcalc : (2 : ℝ) ^ 2 - ‖z‖ ^ 2 = 4 - ‖z‖ ^ 2 := by ring
  have hnum : ((2 : ℝ) ^ 2 - 1) = 3 := by norm_num
  simpa [hcalc, hnum] using h

end Remark35

/-! ### Section 1–2 complements: `1 ≤ α_f` and Remark 2.2 counterexample -/

section Complements

/-- **Pommerenke's lower bound on the upper linear-invariant order**: for every locally univalent
holomorphic function `f` on `Metric.ball (0 : ℂ) 1` whose Pommerenke operator norm is bounded
above on `Metric.ball (0 : ℂ) 1`, `1 ≤ upperLinearOrder f`. -/
theorem one_le_upperLinearOrder_of_bddAbove {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    (hbdd : BddAbove ((fun z ↦ ‖pommerenkeOp f z‖) '' Metric.ball (0 : ℂ) 1)) :
    1 ≤ upperLinearOrder f := by
  have hpre_diff : DifferentiableOn ℂ (preSchwarzian f) (Metric.ball (0 : ℂ) 1) := by
    intro u hu
    have han : AnalyticAt ℂ f u := hf.analyticAt hu
    have hd1 : DifferentiableAt ℂ (deriv f) u := han.deriv.differentiableAt
    have hd2 : DifferentiableAt ℂ (iteratedDeriv 2 f) u := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact han.deriv.deriv.differentiableAt
    exact (hd2.div hd1 (hf.2 u hu)).differentiableWithinAt
  have hr_le : ∀ r : ℝ, 0 < r → r < 1 → r ≤ upperLinearOrder f := by
    intro r hr0 hr1
    let φ : ℂ → ℂ := fun z ↦
      (((1 - r ^ 2) / 2 : ℝ) : ℂ) * z * preSchwarzian f z - ((r ^ 2 : ℝ) : ℂ)
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
      (((differentiableOn_const _).mul differentiableOn_id).mul hpre_diff).sub
        (differentiableOn_const _)
    have hφ_dc : DiffContOnCl ℂ φ (Metric.ball (0 : ℂ) r) :=
      hφ_diff.diffContOnCl_ball (closedBall_subset_ball hr1)
    have hbound : ∀ z ∈ frontier (Metric.ball (0 : ℂ) r),
        ‖φ z‖ ≤ r * upperLinearOrder f := by
      intro z hz
      rw [frontier_ball (0 : ℂ) hr0.ne', mem_sphere_zero_iff_norm] at hz
      have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz ▸ hr1)
      have hzc : ((r ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
        rw [← hz, Complex.ofReal_pow, ← Complex.conj_mul', mul_comm]
      have hφ_eq : φ z = z * pommerenkeOp f z := by
        simp only [φ, pommerenkeOp_apply, preSchwarzian_apply, hz]
        rw [hzc]
        ring
      rw [hφ_eq, norm_mul, hz]
      exact mul_le_mul_of_nonneg_left (norm_pommerenkeOp_le_upperLinearOrder hbdd hz_ball) hr0.le
    have h0_mem : (0 : ℂ) ∈ closure (Metric.ball (0 : ℂ) r) := by
      rw [closure_ball (0 : ℂ) hr0.ne', mem_closedBall_zero_iff, norm_zero]
      exact hr0.le
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hφ_dc hbound h0_mem
    have hφ0 : ‖φ 0‖ = r ^ 2 := by
      simp [φ]
    rw [hφ0, sq] at hmax
    exact le_of_mul_le_mul_left hmax hr0
  by_contra hlt
  push Not at hlt
  let r : ℝ := max (1 / 2) ((1 + upperLinearOrder f) / 2)
  have hα_nonneg : 0 ≤ upperLinearOrder f :=
    Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _
  have hr0 : 0 < r := lt_max_of_lt_left (by norm_num)
  have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
  have h1 : r ≤ upperLinearOrder f := hr_le r hr0 hr1
  have h2 : upperLinearOrder f < r := lt_max_of_lt_right (by linarith)
  linarith

/-- **Counterexample to Remark 2.2**: the power-Cayley function `f = powerCayley 2` is concave on
`Metric.ball (0 : ℂ) 1`, yet `‖bmaPole f 0‖ = 1 / 2 > 0`, and for every radial dilation
`r ∈ (0, 1)`, `f_r(w) = f(r * w)` satisfies `1 < ‖bmaPole f_r ((1 + r) / 2)‖`, so `f_r` is not
concave on `Metric.ball (0 : ℂ) 1`. -/
theorem remark_2_2_counterexample :
    IsConcaveOnDisc (powerCayley 2) ∧
      0 < ‖bmaPole (powerCayley 2) 0‖ ∧
      ∀ r : ℝ, 0 < r → r < 1 →
        let f_r : ℂ → ℂ := fun w ↦ powerCayley 2 ((r : ℂ) * w)
        let z₀ : ℂ := (((1 + r) / 2 : ℝ) : ℂ)
        IsLocallyUnivalentOnDisc f_r ∧ z₀ ∈ Metric.ball (0 : ℂ) 1 ∧
          iteratedDeriv 2 f_r z₀ ≠ 0 ∧ 1 < ‖bmaPole f_r z₀‖ ∧ ¬ IsConcaveOnDisc f_r := by
  have ha2 : (2 : ℝ) ≠ 0 := by norm_num
  have hlu : IsLocallyUnivalentOnDisc (powerCayley 2) := isLocallyUnivalentOnDisc_powerCayley ha2
  have hconc : IsConcaveOnDisc (powerCayley 2) := by
    rw [isConcaveOnDisc_iff_norm_pommerenkeOp_gt_one hlu]
    intro z hz
    have h1z : 0 < (1 - ‖z‖ ^ 2) ^ 2 :=
      sq_pos_of_pos (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z])
    have him : 0 ≤ 4 * z.im ^ 2 := by positivity
    have hden : 0 < (1 - ‖z‖ ^ 2) ^ 2 + 4 * z.im ^ 2 := by linarith
    have hsq := norm_sq_pommerenkeOp_powerCayley ha2 hz
    have hgt1 : 1 < ‖pommerenkeOp (powerCayley 2) z‖ ^ 2 := by
      rw [hsq, one_lt_div hden]
      nlinarith
    nlinarith [norm_nonneg (pommerenkeOp (powerCayley 2) z)]
  have hp0 : 0 < ‖bmaPole (powerCayley 2) 0‖ := by
    rw [bmaPole_powerCayley ha2 (mem_ball_self one_pos) (by norm_num)]
    norm_num
  refine ⟨hconc, hp0, fun r hr0 hr1 ↦ ?_⟩
  dsimp only
  let f_r : ℂ → ℂ := fun w ↦ powerCayley 2 ((r : ℂ) * w)
  let z₀ : ℂ := (((1 + r) / 2 : ℝ) : ℂ)
  have hz₀_real : 0 < (1 + r) / 2 ∧ (1 + r) / 2 < 1 := ⟨by linarith, by linarith⟩
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    dsimp [z₀]
    rw [Complex.norm_real, Real.norm_of_nonneg hz₀_real.1.le]
    exact hz₀_real.2
  have hrz_mem : (r : ℂ) * z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith [mem_ball_zero_iff.mp hz₀_mem, norm_nonneg z₀]
  have hden_pos : 0 < 2 + r * ((1 + r) / 2) := by positivity
  have haz : ((2 : ℝ) : ℂ) + (r : ℂ) * z₀ ≠ 0 := by
    have hid : ((2 : ℝ) : ℂ) + (r : ℂ) * z₀ = ((2 + r * ((1 + r) / 2) : ℝ) : ℂ) := by
      dsimp [z₀]
      push_cast
      ring
    rw [hid]
    exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have h2_rz : iteratedDeriv 2 (powerCayley 2) ((r : ℂ) * z₀) ≠ 0 := by
    rw [ne_eq, iteratedDeriv_two_powerCayley_eq_zero_iff ha2 hrz_mem]
    simpa using haz
  have h2_r : iteratedDeriv 2 f_r z₀ ≠ 0 := by
    intro h0
    have hd := bmaPoleSphere_dilation_eq_top_iff (powerCayley 2) hr0 z₀
    change bmaPoleSphere f_r z₀ = OnePoint.infty ↔ _ at hd
    rw [bmaPoleSphere_of_iteratedDeriv_two_eq_zero h0,
      bmaPoleSphere_of_iteratedDeriv_two_ne_zero h2_rz] at hd
    exact OnePoint.infty_ne_coe _ (hd.mp rfl).symm
  have hpole_val : bmaPole f_r z₀ =
      (((1 + 2 * r * ((1 + r) / 2)) / (r * (2 + r * ((1 + r) / 2))) : ℝ) : ℂ) := by
    change bmaPole (fun w ↦ powerCayley 2 ((r : ℂ) * w)) z₀ = _
    rw [bmaPole_dilation (powerCayley 2) hr0 z₀, bmaPole_powerCayley ha2 hrz_mem haz]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have hden_c : (2 : ℂ) + (r : ℂ) * (1 / 2 : ℂ) + (r : ℂ) ^ 2 * (1 / 2 : ℂ) ≠ 0 := by
      have hid : (2 : ℂ) + (r : ℂ) * (1 / 2 : ℂ) + (r : ℂ) ^ 2 * (1 / 2 : ℂ) =
          ((2 + r * ((1 + r) / 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hid]
      exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
    dsimp [z₀]
    push_cast
    field_simp [hrc, hden_c]
  have hpole_gt : 1 < ‖bmaPole f_r z₀‖ := by
    rw [hpole_val, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      one_lt_div (mul_pos hr0 hden_pos)]
    have hdiff : (1 + 2 * r * ((1 + r) / 2)) - r * (2 + r * ((1 + r) / 2)) =
        (1 - r) * (2 + r ^ 2) / 2 := by ring
    nlinarith [sub_pos.mpr hr1, sq_nonneg r]
  refine ⟨hlu.dilation hr0 hr1, hz₀_mem, h2_r, hpole_gt, fun hconc_r ↦ ?_⟩
  linarith [(hconc_r.2 z₀ hz₀_mem).2]

end Complements

end Papers.arxiv_2510_20065
