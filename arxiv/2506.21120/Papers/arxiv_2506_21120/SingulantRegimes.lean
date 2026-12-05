module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Inês Aniceto,
   Panayotis G. Kevrekidis, "Borel-Padé exponential asymptotics for the discrete nonlinear
   Schrödinger model with next-to-nearest neighbour interactions", arXiv:2506.21120 (v1),
   https://arxiv.org/abs/2506.21120v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21120.LateOrderAsymptotics
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Singulant Root Locus, Parameter Regimes, and Dominance Thresholds

This module formalizes the complete zero locus `\eqref{e:chifam}` of the singulant characteristic
equation, the `ℓ = 0` norm minimality, the classification of `χ'_{2,±}` across Regimes 1–3
(Fig. 1), and the exact `|χ'_{2,±}| < 2π` dominance thresholds from Section 3.1 of Lustri,
Aniceto, and Kevrekidis (`arXiv:2506.21120v1`).

## Main declarations

- `chi2Prime_regime1`, `chi2Prime_regime2`, `chi2Prime_regime3`: classification of `χ'_{2,±}`
  across `μ < -1/4` (purely imaginary, `0 < |Im| < π`), `-1/4 < μ < 0` (real nonzero), and
  `0 < μ` (`Im = π`, `Re ≠ 0`) (lines 266–271, Fig. 1).
- `chi2Prime_eq_neg_of_lt`, `chi2Prime_eq_neg_add_two_pi_mul_I_of_pos`, `charFn_eq_zero_iff`:
  antipodal relations and complete root locus `\eqref{e:chifam}` (`2π i ℓ` and
  `χ'_{2,±} + 2π i ℓ`, lines 257–260).
- `norm_chi2Prime_le_add_two_pi_mul_I`, `norm_chi2Prime_regime1_lt_pi`: `ℓ = 0` minimality for
  `μ < 0` and strict dominance `|χ'_{2,±}| < π` throughout Regime 1 (lines 261, 271).
- `norm_chi2Prime_lt_two_pi_iff_of_neg`, `norm_chi2Prime_lt_two_pi_iff_of_pos`: exact dominance
  thresholds `-1/(2(cosh(2π)+1)) < μ` (Regime 2) and `1/(2(cosh(√3 π)-1)) < μ` (Regime 3)
  plus equal-modulus conjugate roots `star (chi2Prime μ sgn)` (lines 266–272).

## Source correspondence

- `Main_ArXiv.tex`, Section 3.1 (`\eqref{e:chifam}`, lines
  255–272) and Figure 1.
-/

namespace Papers.arxiv_2506_21120

open Filter Topology

public section

private lemma chi2Root_mul_conjugate' {μ : ℝ} (hμ : μ ≠ 0) :
    (-(1 + 2 * (μ : ℂ) + betaC μ) / (2 * (μ : ℂ))) *
      (-(1 + 2 * (μ : ℂ) - betaC μ) / (2 * (μ : ℂ))) = 1 := by
  have h2μ : (2 * (μ : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hμ)
  have hb2 := betaC_sq μ
  rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h2μ h2μ)]
  linear_combination -hb2

/-- Regime 1 (`μ < -1 / 4`): `χ'_{2,±}` is purely imaginary (`Re(χ'_{2,±}) = 0`) with
`0 < |Im(χ'_{2,±})| < π` (lines 269–271, Fig. 1). -/
theorem chi2Prime_regime1 {μ : ℝ} (hμ : μ < -1 / 4) (sgn : Bool) :
    (chi2Prime μ sgn).re = 0 ∧ 0 < |(chi2Prime μ sgn).im| ∧ |(chi2Prime μ sgn).im| < Real.pi := by
  have hneg : 0 < -(1 + 4 * μ) := by linarith
  set s : ℝ := Real.sqrt (-(1 + 4 * μ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hneg
  have hs_sq : s ^ 2 = -(1 + 4 * μ) := Real.sq_sqrt hneg.le
  have hbetaC : betaC μ = Complex.I * (s : ℂ) := by
    have hne : 1 + 4 * (μ : ℂ) ≠ 0 := by
      have : ((1 + 4 * μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      push_cast at this ⊢
      exact this
    have harg : (1 + 4 * (μ : ℂ)).arg = Real.pi := by
      rw [Complex.arg_eq_pi_iff]
      exact ⟨by
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
          Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero]
        linarith, by simp⟩
    have hnorm : ‖1 + 4 * (μ : ℂ)‖ = -(1 + 4 * μ) := by
      have hcast : 1 + 4 * (μ : ℂ) = ((1 + 4 * μ : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
    rw [betaC_def, Complex.sqrt, Complex.cpow_def_of_ne_zero hne]
    have hlog : Complex.log (1 + 4 * (μ : ℂ)) =
        (Real.log (-(1 + 4 * μ)) : ℂ) + (Real.pi : ℂ) * Complex.I := by
      rw [Complex.log, hnorm, harg]
    rw [hlog, add_mul, Complex.exp_add]
    have hexp_re : Complex.exp ((Real.log (-(1 + 4 * μ)) : ℂ) * (2⁻¹ : ℂ)) = (s : ℂ) := by
      rw [show (Real.log (-(1 + 4 * μ)) : ℂ) * (2⁻¹ : ℂ) =
          ((Real.log (-(1 + 4 * μ)) * (1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hneg, ← Real.sqrt_eq_rpow]
    have hexp_im : Complex.exp ((Real.pi : ℂ) * Complex.I * (2⁻¹ : ℂ)) = Complex.I := by
      rw [show (Real.pi : ℂ) * Complex.I * (2⁻¹ : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two,
        ← Complex.ofReal_sin, Real.sin_pi_div_two]
      simp
    rw [hexp_re, hexp_im, mul_comm]
  let r := -(1 + 2 * (μ : ℂ) + (if sgn then 1 else -1) * betaC μ) / (2 * (μ : ℂ))
  have hr_re : r.re = -(1 + 2 * μ) / (2 * μ) := by
    dsimp [r]
    rw [hbetaC]
    have hden : (2 * (μ : ℂ)) = ((2 * μ : ℝ) : ℂ) := by push_cast; ring
    rw [hden, Complex.div_ofReal_re]
    cases sgn <;> simp
  have hr_im : r.im = -((if sgn then (1 : ℝ) else -1) * s) / (2 * μ) := by
    dsimp [r]
    rw [hbetaC]
    have hden : (2 * (μ : ℂ)) = ((2 * μ : ℝ) : ℂ) := by push_cast; ring
    rw [hden, Complex.div_ofReal_im]
    cases sgn <;> simp
  have hr_norm : ‖r‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg r) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply,
      hr_re, hr_im]
    have hsgn2 : (if sgn then (1 : ℝ) else -1) ^ 2 = 1 := by cases sgn <;> norm_num
    have h2μ : (2 * μ) ≠ 0 := by linarith
    rw [← sq, ← sq, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h2μ)]
    calc
      (-(1 + 2 * μ)) ^ 2 + (-((if sgn then 1 else -1) * s)) ^ 2 =
          (1 + 2 * μ) ^ 2 + (if sgn then (1 : ℝ) else -1) ^ 2 * s ^ 2 := by ring
      _ = (1 + 2 * μ) ^ 2 + 1 * (-(1 + 4 * μ)) := by rw [hsgn2, hs_sq]
      _ = (2 * μ) ^ 2 := by ring
  have hr_im_ne : r.im ≠ 0 := by
    rw [hr_im, div_ne_zero_iff]
    refine ⟨neg_ne_zero.mpr (mul_ne_zero ?_ hs_pos.ne'), by linarith⟩
    cases sgn <;> norm_num
  have hchi_eq : chi2Prime μ sgn = Complex.log r := by rw [chi2Prime_def]
  have hre_log : (chi2Prime μ sgn).re = 0 := by
    rw [hchi_eq, Complex.log_re, hr_norm, Real.log_one]
  have him_log : (chi2Prime μ sgn).im = r.arg := by
    rw [hchi_eq, Complex.log_im]
  refine ⟨hre_log, ?_, ?_⟩
  · rw [him_log, abs_pos]
    intro harg0
    exact hr_im_ne (Complex.arg_eq_zero_iff.mp harg0).2
  · rw [him_log, abs_lt]
    refine ⟨Complex.neg_pi_lt_arg r, lt_of_le_of_ne (Complex.arg_le_pi r) fun hpi ↦ ?_⟩
    exact hr_im_ne (Complex.arg_eq_pi_iff.mp hpi).2

/-- Regime 2 (`-1 / 4 < μ < 0`): `χ'_{2,±}` is real and nonzero (line 269, Fig. 1). -/
theorem chi2Prime_regime2 {μ : ℝ} (hμ_low : -1 / 4 < μ) (hμ_high : μ < 0) (sgn : Bool) :
    (chi2Prime μ sgn).im = 0 ∧ (chi2Prime μ sgn).re ≠ 0 := by
  have hb_pos : 0 < beta μ := beta_pos hμ_low
  have hb_sq : (beta μ) ^ 2 = 1 + 4 * μ := beta_sq hμ_low.le
  have hbetaC : betaC μ = (beta μ : ℂ) := betaC_of_ge hμ_low.le
  let x : ℝ := -(1 + 2 * μ + (if sgn then 1 else -1) * beta μ) / (2 * μ)
  have hx_pos : 0 < x := by
    have hnum_neg : 0 < 1 + 2 * μ + (if sgn then 1 else -1) * beta μ := by
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
        nlinarith
      · simp only [↓reduceIte, one_mul]
        linarith
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hx_ne_one : x ≠ 1 := by
    intro hx1
    have h2μ : 2 * μ ≠ 0 := by linarith
    have hnum : -(1 + 2 * μ + (if sgn then 1 else -1) * beta μ) = 2 * μ := by
      rw [div_eq_iff h2μ] at hx1
      linarith
    have hb_lt1 : beta μ < 1 := by nlinarith
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hnum
      nlinarith
    · simp only [↓reduceIte, one_mul] at hnum
      linarith
  have hr_eq :
      -(1 + 2 * (μ : ℂ) + (if sgn then 1 else -1) * betaC μ) / (2 * (μ : ℂ)) = (x : ℂ) := by
    rw [hbetaC]
    dsimp [x]
    cases sgn <;> simp
  have hlog : chi2Prime μ sgn = ((Real.log x : ℝ) : ℂ) := by
    rw [chi2Prime_def, hr_eq, ← Complex.ofReal_log hx_pos.le]
  rw [hlog]
  exact ⟨Complex.ofReal_im _, by simpa using Real.log_ne_zero_of_pos_of_ne_one hx_pos hx_ne_one⟩

/-- Regime 3 (`0 < μ`): `χ'_{2,±}` has `Im(χ'_{2,±}) = π` and `Re(χ'_{2,±}) ≠ 0`
(lines 266–269, Fig. 1). -/
theorem chi2Prime_regime3 {μ : ℝ} (hμ : 0 < μ) (sgn : Bool) :
    (chi2Prime μ sgn).im = Real.pi ∧ (chi2Prime μ sgn).re ≠ 0 := by
  have hb_pos : 0 < beta μ := beta_pos (by linarith)
  have hb_sq : (beta μ) ^ 2 = 1 + 4 * μ := beta_sq (by linarith)
  have hbetaC : betaC μ = (beta μ : ℂ) := betaC_of_ge (by linarith)
  let x : ℝ := -(1 + 2 * μ + (if sgn then 1 else -1) * beta μ) / (2 * μ)
  have hx_neg : x < 0 := by
    have hnum_pos : 0 < 1 + 2 * μ + (if sgn then 1 else -1) * beta μ := by
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
        nlinarith
      · simp only [↓reduceIte, one_mul]
        linarith
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hx_ne_neg_one : x ≠ -1 := by
    intro hx1
    have h2μ : 2 * μ ≠ 0 := by linarith
    have hnum : -(1 + 2 * μ + (if sgn then 1 else -1) * beta μ) = -2 * μ := by
      rw [div_eq_iff h2μ] at hx1
      linarith
    have hb_gt1 : 1 < beta μ := by nlinarith [hb_sq, hb_pos, hμ]
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hnum
      linarith
    · simp only [↓reduceIte, one_mul] at hnum
      linarith
  have hr_eq :
      -(1 + 2 * (μ : ℂ) + (if sgn then 1 else -1) * betaC μ) / (2 * (μ : ℂ)) = (x : ℂ) := by
    rw [hbetaC]
    dsimp [x]
    cases sgn <;> simp
  rw [chi2Prime_def, hr_eq]
  refine ⟨?_, ?_⟩
  · rw [Complex.log_im, Complex.arg_ofReal_of_neg hx_neg]
  · rw [Complex.log_re, Complex.norm_real, Real.norm_of_nonpos hx_neg.le]
    exact Real.log_ne_zero_of_pos_of_ne_one (neg_pos.mpr hx_neg)
      (fun h ↦ hx_ne_neg_one (by linarith))

/-- For all `μ < 0`, the NNN singulants satisfy `χ'_{2,-} = -χ'_{2,+}`. -/
theorem chi2Prime_eq_neg_of_lt {μ : ℝ} (hμ : μ < 0) :
    chi2Prime μ false = -chi2Prime μ true := by
  have hμ0 : μ ≠ 0 := hμ.ne
  let rp := -(1 + 2 * (μ : ℂ) + betaC μ) / (2 * (μ : ℂ))
  let rm := -(1 + 2 * (μ : ℂ) - betaC μ) / (2 * (μ : ℂ))
  have hrp_eq : chi2Prime μ true = Complex.log rp := by
    rw [chi2Prime_def]
    simp [rp]
  have hrm_eq : chi2Prime μ false = Complex.log rm := by
    rw [chi2Prime_def]
    simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    simp only [rm, sub_eq_add_neg]
  have hrm : rm = rp⁻¹ := by
    dsimp [rp, rm]
    exact (inv_eq_of_mul_eq_one_right (chi2Root_mul_conjugate' hμ0)).symm
  have harg_ne : rp.arg ≠ Real.pi := by
    rcases lt_trichotomy μ (-1 / 4) with hlt | heq | hgt
    · have hreg := chi2Prime_regime1 hlt true
      rw [hrp_eq, Complex.log_im] at hreg
      exact (abs_lt.mp hreg.2.2).2.ne
    · subst heq
      have hrp : rp = 1 := by
        have hbc : betaC (-1 / 4) = 0 := by rw [betaC_def]; norm_num
        simp only [rp, hbc]
        norm_num
      rw [hrp]
      simp [Real.pi_ne_zero.symm]
    · have hreg := chi2Prime_regime2 hgt hμ true
      rw [hrp_eq, Complex.log_im] at hreg
      rw [hreg.1]
      exact Real.pi_ne_zero.symm
  rw [hrm_eq, hrp_eq, hrm, Complex.log_inv rp harg_ne]

/-- For all `0 < μ`, the NNN singulants satisfy `χ'_{2,-} = -χ'_{2,+} + 2π i`. -/
theorem chi2Prime_eq_neg_add_two_pi_mul_I_of_pos {μ : ℝ} (hμ : 0 < μ) :
    chi2Prime μ false = -chi2Prime μ true + 2 * (Real.pi : ℂ) * Complex.I := by
  have hb : betaC μ = (beta μ : ℂ) := betaC_of_ge (by linarith)
  have hbp : 0 < beta μ := beta_pos (by linarith)
  let xp : ℝ := -(1 + 2 * μ + beta μ) / (2 * μ)
  let xm : ℝ := -(1 + 2 * μ - beta μ) / (2 * μ)
  have hxp_neg : xp < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hxm_neg : xm < 0 := by
    have hsq : (beta μ) ^ 2 = 1 + 4 * μ := beta_sq (by linarith)
    have hlt : beta μ < 1 + 2 * μ := by nlinarith
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hmul : xp * xm = 1 := by
    have h2μ : 2 * μ ≠ 0 := by linarith
    have hsq : (beta μ) ^ 2 = 1 + 4 * μ := beta_sq (by linarith)
    dsimp [xp, xm]
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h2μ h2μ)]
    calc
      -(1 + 2 * μ + beta μ) * -(1 + 2 * μ - beta μ) = (1 + 2 * μ) ^ 2 - (beta μ) ^ 2 := by ring
      _ = (1 + 2 * μ) ^ 2 - (1 + 4 * μ) := by rw [hsq]
      _ = 2 * μ * (2 * μ) := by ring
  have hp_eq : -(1 + 2 * (μ : ℂ) + (1 : ℂ) * betaC μ) / (2 * (μ : ℂ)) = (xp : ℂ) := by
    rw [hb]; dsimp [xp]; push_cast; ring
  have hm_eq : -(1 + 2 * (μ : ℂ) + (-1 : ℂ) * betaC μ) / (2 * (μ : ℂ)) = (xm : ℂ) := by
    rw [hb]; dsimp [xm]; push_cast; ring
  rw [chi2Prime_def, chi2Prime_def]
  simp only [Bool.false_eq_true, ↓reduceIte, hp_eq, hm_eq]
  have hlog_neg : ∀ x : ℝ, x < 0 →
      Complex.log (x : ℂ) = (Real.log (-x) : ℂ) + Real.pi * Complex.I := fun x hx ↦ by
    rw [Complex.log, Complex.norm_real, Real.norm_of_nonpos hx.le,
      Complex.arg_ofReal_of_neg hx]
  rw [hlog_neg xp hxp_neg, hlog_neg xm hxm_neg]
  have hxm_pos : -xm = (-xp)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    linarith
  rw [hxm_pos, Real.log_inv, Complex.ofReal_neg]
  ring

private lemma cosh_eq_cosh_iff_exp_or {ξ w : ℂ} :
    Complex.cosh ξ = Complex.cosh w ↔
      Complex.exp ξ = Complex.exp w ∨ Complex.exp ξ = Complex.exp (-w) := by
  have hexp_ξ : Complex.exp ξ ≠ 0 := Complex.exp_ne_zero ξ
  have hexp_w : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
  rw [Complex.cosh, Complex.cosh, Complex.exp_neg, Complex.exp_neg]
  have hfac :
      (Complex.exp ξ + (Complex.exp ξ)⁻¹) / 2 - (Complex.exp w + (Complex.exp w)⁻¹) / 2 =
        (Complex.exp ξ - Complex.exp w) * (Complex.exp ξ * Complex.exp w - 1) /
          (2 * Complex.exp ξ * Complex.exp w) := by
    field_simp
    ring
  rw [← sub_eq_zero, hfac, div_eq_zero_iff]
  have hden : 2 * Complex.exp ξ * Complex.exp w ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hexp_ξ) hexp_w
  rw [or_iff_left hden, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      exact eq_inv_of_mul_eq_one_left h
  · rintro (h | h)
    · exact Or.inl h
    · right
      rw [h, inv_mul_cancel₀ hexp_w]

/-- Complete zero locus of `charFn μ`: every root is either `2π i ℓ` or (when `μ ≠ 0`)
`χ'_{2,±} + 2π i ℓ` (`\eqref{e:chifam}`, lines 257–260). -/
theorem charFn_eq_zero_iff (μ : ℝ) (ξ : ℂ) :
    charFn μ ξ = 0 ↔
      (∃ ℓ : ℤ, ξ = 2 * (Real.pi : ℂ) * Complex.I * (ℓ : ℂ)) ∨
        (μ ≠ 0 ∧ ∃ (sgn : Bool) (ℓ : ℤ),
          ξ = chi2Prime μ sgn + 2 * (Real.pi : ℂ) * Complex.I * (ℓ : ℂ)) := by
  rw [charFn_eq_factor, mul_assoc, mul_eq_zero, or_iff_right two_ne_zero, mul_eq_zero,
    sub_eq_zero]
  have h1 : Complex.cosh ξ = 1 ↔ ∃ ℓ : ℤ, ξ = 2 * (Real.pi : ℂ) * Complex.I * (ℓ : ℂ) := by
    have hc0 : Complex.cosh 0 = 1 := Complex.cosh_zero
    rw [← hc0, cosh_eq_cosh_iff_exp_or, neg_zero, or_self, Complex.exp_zero,
      Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨ℓ, rfl⟩
      exact ⟨ℓ, by ring⟩
    · rintro ⟨ℓ, rfl⟩
      exact ⟨ℓ, by ring⟩
  rw [h1]
  by_cases hμ : μ = 0
  · subst hμ
    simp
  · have h2μ : 2 * (μ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hμ)
    have h2 : 1 + 2 * (μ : ℂ) * (Complex.cosh ξ + 1) = 0 ↔
        ∃ (sgn : Bool) (ℓ : ℤ),
          ξ = chi2Prime μ sgn + 2 * (Real.pi : ℂ) * Complex.I * (ℓ : ℂ) := by
      have hcosh_eq : 1 + 2 * (μ : ℂ) * (Complex.cosh ξ + 1) = 0 ↔
          Complex.cosh ξ = Complex.cosh (chi2Prime μ true) := by
        rw [cosh_chi2Prime hμ true]
        constructor
        · intro h
          have hmul : 2 * (μ : ℂ) * Complex.cosh ξ = -(1 + 2 * (μ : ℂ)) := by
            linear_combination h
          exact eq_div_of_mul_eq h2μ (by linear_combination hmul)
        · intro h
          rw [h, mul_add, mul_div_cancel₀ _ h2μ]
          ring
      rw [hcosh_eq, cosh_eq_cosh_iff_exp_or, Complex.exp_eq_exp_iff_exists_int,
        Complex.exp_eq_exp_iff_exists_int]
      constructor
      · rintro (⟨ℓ, hℓ⟩ | ⟨ℓ, hℓ⟩)
        · refine ⟨true, ℓ, ?_⟩
          linear_combination hℓ
        · rcases lt_or_gt_of_ne hμ with hlt | hgt
          · refine ⟨false, ℓ, ?_⟩
            rw [chi2Prime_eq_neg_of_lt hlt]
            linear_combination hℓ
          · refine ⟨false, ℓ - 1, ?_⟩
            rw [chi2Prime_eq_neg_add_two_pi_mul_I_of_pos hgt]
            push_cast
            linear_combination hℓ
      · rintro ⟨sgn, ℓ, rfl⟩
        cases sgn
        · right
          rcases lt_or_gt_of_ne hμ with hlt | hgt
          · refine ⟨ℓ, ?_⟩
            rw [chi2Prime_eq_neg_of_lt hlt]
            ring
          · refine ⟨ℓ + 1, ?_⟩
            rw [chi2Prime_eq_neg_add_two_pi_mul_I_of_pos hgt]
            push_cast
            ring
        · left
          refine ⟨ℓ, ?_⟩
          ring
    rw [h2]
    simp [hμ]

/-- For `μ < 0`, the `ℓ = 0` branch `chi2Prime μ sgn` minimizes modulus among all
`chi2Prime μ sgn + 2π i ℓ` (`ℓ ∈ ℤ`) (line 261). -/
theorem norm_chi2Prime_le_add_two_pi_mul_I {μ : ℝ} (hμ : μ < 0) (sgn : Bool) (ℓ : ℤ) :
    ‖chi2Prime μ sgn‖ ≤ ‖chi2Prime μ sgn + 2 * (Real.pi : ℂ) * Complex.I * (ℓ : ℂ)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  have hre : (chi2Prime μ sgn + 2 * (Real.pi : ℂ) * Complex.I * (ℓ : ℂ)).re =
      (chi2Prime μ sgn).re := by
    simp
  have him : (chi2Prime μ sgn + 2 * (Real.pi : ℂ) * Complex.I * (ℓ : ℂ)).im =
      (chi2Prime μ sgn).im + 2 * Real.pi * (ℓ : ℝ) := by
    simp
  rw [hre, him]
  rcases lt_trichotomy μ (-1 / 4) with hlt | heq | hgt
  · have hreg := chi2Prime_regime1 hlt sgn
    have hlt_pi : |(chi2Prime μ sgn).im| < Real.pi := hreg.2.2
    have him_sq :
        (chi2Prime μ sgn).im ^ 2 ≤ ((chi2Prime μ sgn).im + 2 * Real.pi * (ℓ : ℝ)) ^ 2 := by
      rcases eq_or_ne ℓ 0 with rfl | hℓ
      · simp
      · have hpi := Real.pi_pos
        have h_abs_ge : Real.pi ≤ |(chi2Prime μ sgn).im + 2 * Real.pi * (ℓ : ℝ)| := by
          have h2pi_le : 2 * Real.pi ≤ |2 * Real.pi * (ℓ : ℝ)| := by
            rw [abs_mul, abs_of_pos (by positivity)]
            have h1 : (1 : ℝ) ≤ |(ℓ : ℝ)| := by exact_mod_cast Int.one_le_abs hℓ
            nlinarith
          have htri := abs_sub_abs_le_abs_sub (2 * Real.pi * (ℓ : ℝ)) (-(chi2Prime μ sgn).im)
          rw [abs_neg, sub_neg_eq_add, add_comm] at htri
          linarith
        have hsq1 := sq_abs (chi2Prime μ sgn).im
        have hsq2 := sq_abs ((chi2Prime μ sgn).im + 2 * Real.pi * (ℓ : ℝ))
        nlinarith
    linarith
  · subst heq
    have hc : chi2Prime (-1 / 4) sgn = 0 := by
      rw [chi2Prime_def]
      have hbc : betaC (-1 / 4) = 0 := by rw [betaC_def]; norm_num
      rw [hbc, mul_zero, add_zero]
      have h1 : -(1 + 2 * ((-1 / 4 : ℝ) : ℂ)) / (2 * ((-1 / 4 : ℝ) : ℂ)) = 1 := by norm_num
      rw [h1, Complex.log_one]
    rw [hc]
    simp only [Complex.zero_re, Complex.zero_im, zero_add]
    nlinarith [sq_nonneg (2 * Real.pi * (ℓ : ℝ))]
  · have hreg := chi2Prime_regime2 hgt hμ sgn
    rw [hreg.1]
    nlinarith [sq_nonneg (2 * Real.pi * (ℓ : ℝ))]

/-- In Regime 1 (`μ < -1 / 4`), `|χ'_{2,±}| < π < 2π` (line 271). -/
theorem norm_chi2Prime_regime1_lt_pi {μ : ℝ} (hμ : μ < -1 / 4) (sgn : Bool) :
    ‖chi2Prime μ sgn‖ < Real.pi := by
  have hreg := chi2Prime_regime1 hμ sgn
  have hnorm : ‖chi2Prime μ sgn‖ = |(chi2Prime μ sgn).im| := by
    calc
      ‖chi2Prime μ sgn‖ =
          ‖((chi2Prime μ sgn).re : ℂ) + ((chi2Prime μ sgn).im : ℂ) * Complex.I‖ := by
        rw [Complex.re_add_im]
      _ = ‖((chi2Prime μ sgn).im : ℂ) * Complex.I‖ := by
        rw [hreg.1, Complex.ofReal_zero, zero_add]
      _ = |(chi2Prime μ sgn).im| := by
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  rw [hnorm]
  exact hreg.2.2

private lemma add_inv_lt_iff_of_one_lt {t E : ℝ} (ht : 1 < t) (hE : 1 < E) :
    t < E ↔ t + t⁻¹ < E + E⁻¹ := by
  have ht0 : 0 < t := by linarith
  have hE0 : 0 < E := by linarith
  have hdiff : (E + E⁻¹) - (t + t⁻¹) = (E - t) * (1 - (E * t)⁻¹) := by
    field_simp
    ring
  have h1 : 0 < 1 - (E * t)⁻¹ := by
    have hgt : 1 < E * t := by nlinarith
    have hinv : (E * t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    linarith
  constructor
  · intro hlt
    have hpos : 0 < (E - t) * (1 - (E * t)⁻¹) := mul_pos (sub_pos.mpr hlt) h1
    linarith
  · intro hlt
    have hpos : 0 < (E - t) * (1 - (E * t)⁻¹) := by linarith
    exact sub_pos.mp (pos_of_mul_pos_left hpos h1.le)

/-- In Regime 2 (`-1 / 4 < μ < 0`), `|χ'_{2,±}| < 2π` holds if and only if
`μ < -1 / (2 (cosh(2π) + 1))` (`≈ -0.00186...`, line 271). -/
theorem norm_chi2Prime_lt_two_pi_iff_of_neg {μ : ℝ} (hμ_low : -1 / 4 < μ) (hμ_high : μ < 0)
    (sgn : Bool) :
    ‖chi2Prime μ sgn‖ < 2 * Real.pi ↔ μ < -1 / (2 * (Real.cosh (2 * Real.pi) + 1)) := by
  have hb_pos : 0 < beta μ := beta_pos hμ_low
  have hb_sq : (beta μ) ^ 2 = 1 + 4 * μ := beta_sq hμ_low.le
  have hbetaC : betaC μ = (beta μ : ℂ) := betaC_of_ge hμ_low.le
  let xp : ℝ := -(1 + 2 * μ + beta μ) / (2 * μ)
  let xm : ℝ := -(1 + 2 * μ - beta μ) / (2 * μ)
  have hxp_gt : 1 < xp := by
    dsimp [xp]
    rw [one_lt_div_of_neg (by linarith)]
    have hb_lt1 : beta μ < 1 := by nlinarith
    nlinarith
  have hmul : xp * xm = 1 := by
    have h2μ : 2 * μ ≠ 0 := by linarith
    dsimp [xp, xm]
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h2μ h2μ)]
    calc
      -(1 + 2 * μ + beta μ) * -(1 + 2 * μ - beta μ) = (1 + 2 * μ) ^ 2 - (beta μ) ^ 2 := by ring
      _ = (1 + 2 * μ) ^ 2 - (1 + 4 * μ) := by rw [hb_sq]
      _ = 2 * μ * (2 * μ) := by ring
  have hxm_inv : xm = xp⁻¹ := eq_inv_of_mul_eq_one_right hmul
  have hlog_true : chi2Prime μ true = (Real.log xp : ℂ) := by
    rw [chi2Prime_def, hbetaC]
    have hr : -(1 + 2 * (μ : ℂ) + (1 : ℂ) * (beta μ : ℂ)) / (2 * (μ : ℂ)) = (xp : ℂ) := by
      dsimp [xp]; push_cast; ring
    simp only [↓reduceIte, hr]
    exact (Complex.ofReal_log (by linarith)).symm
  have hnorm_sgn : ‖chi2Prime μ sgn‖ = Real.log xp := by
    have hnorm_true : ‖chi2Prime μ true‖ = Real.log xp := by
      rw [hlog_true, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hxp_gt.le)]
    cases sgn
    · rw [chi2Prime_eq_neg_of_lt hμ_high, norm_neg, hnorm_true]
    · exact hnorm_true
  have hE_gt : 1 < Real.exp (2 * Real.pi) := Real.one_lt_exp_iff.mpr (by positivity)
  rw [hnorm_sgn, Real.log_lt_iff_lt_exp (by linarith), add_inv_lt_iff_of_one_lt hxp_gt hE_gt,
    ← hxm_inv]
  have hsum : xp + xm = -(1 + 2 * μ) / μ := by
    have h2μ : 2 * μ ≠ 0 := by linarith
    dsimp [xp, xm]
    field_simp
    ring
  have hEsum : Real.exp (2 * Real.pi) + (Real.exp (2 * Real.pi))⁻¹ =
      2 * Real.cosh (2 * Real.pi) := by
    rw [Real.cosh_eq, ← Real.exp_neg]
    ring
  rw [hsum, hEsum]
  have hden_pos : 0 < 2 * (Real.cosh (2 * Real.pi) + 1) := by
    positivity [Real.cosh_pos (2 * Real.pi)]
  have hneg_div : -1 / (2 * (Real.cosh (2 * Real.pi) + 1)) =
      -(1 / (2 * (Real.cosh (2 * Real.pi) + 1))) := by
    ring
  constructor
  · intro h
    have h1 : -1 / μ < 2 * (Real.cosh (2 * Real.pi) + 1) := by
      have h' : -(1 + 2 * μ) / μ = -1 / μ - 2 := by field_simp [hμ_high.ne]; ring
      linarith
    have h2 : 1 < 2 * (Real.cosh (2 * Real.pi) + 1) * (-μ) := by
      have h1' : 1 / (-μ) < 2 * (Real.cosh (2 * Real.pi) + 1) := by
        convert h1 using 1; ring
      exact (div_lt_iff₀ (neg_pos.mpr hμ_high)).mp h1'
    have h3 : 1 / (2 * (Real.cosh (2 * Real.pi) + 1)) < -μ :=
      (div_lt_iff₀ hden_pos).mpr (by linarith)
    linarith
  · intro h
    have h1 : 1 / (2 * (Real.cosh (2 * Real.pi) + 1)) < -μ := by linarith
    have h2 : 1 < (-μ) * (2 * (Real.cosh (2 * Real.pi) + 1)) := (div_lt_iff₀ hden_pos).mp h1
    have h3 : 1 / (-μ) < 2 * (Real.cosh (2 * Real.pi) + 1) :=
      (div_lt_iff₀ (neg_pos.mpr hμ_high)).mpr (by linarith)
    have h' : -(1 + 2 * μ) / μ = 1 / (-μ) - 2 := by field_simp [hμ_high.ne]; ring
    linarith

/-- In Regime 3 (`0 < μ`), `|χ'_{2,±}| < 2π` holds if and only if
`1 / (2 (cosh(√3 π) - 1)) < μ` (`≈ 0.00437...`, line 271), and the conjugate roots
`star (chi2Prime μ sgn)` have equal modulus and `Im = -π` (line 266). -/
theorem norm_chi2Prime_lt_two_pi_iff_of_pos {μ : ℝ} (hμ : 0 < μ) (sgn : Bool) :
    (‖chi2Prime μ sgn‖ < 2 * Real.pi ↔ 1 / (2 * (Real.cosh (Real.sqrt 3 * Real.pi) - 1)) < μ) ∧
      (star (chi2Prime μ sgn)).im = -Real.pi ∧ ‖star (chi2Prime μ sgn)‖ = ‖chi2Prime μ sgn‖ := by
  have hb_pos : 0 < beta μ := beta_pos (by linarith)
  have hb_sq : (beta μ) ^ 2 = 1 + 4 * μ := beta_sq (by linarith)
  have hbetaC : betaC μ = (beta μ : ℂ) := betaC_of_ge (by linarith)
  let tp : ℝ := (1 + 2 * μ + beta μ) / (2 * μ)
  let tm : ℝ := (1 + 2 * μ - beta μ) / (2 * μ)
  have htp_gt : 1 < tp := by
    dsimp [tp]
    rw [one_lt_div (by linarith)]
    linarith
  have hmul : tp * tm = 1 := by
    have h2μ : 2 * μ ≠ 0 := by linarith
    dsimp [tp, tm]
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h2μ h2μ)]
    calc
      (1 + 2 * μ + beta μ) * (1 + 2 * μ - beta μ) = (1 + 2 * μ) ^ 2 - (beta μ) ^ 2 := by ring
      _ = (1 + 2 * μ) ^ 2 - (1 + 4 * μ) := by rw [hb_sq]
      _ = 2 * μ * (2 * μ) := by ring
  have htm_inv : tm = tp⁻¹ := eq_inv_of_mul_eq_one_right hmul
  have hnorm_true : ‖chi2Prime μ true‖ ^ 2 = (Real.log tp) ^ 2 + Real.pi ^ 2 := by
    have hr : -(1 + 2 * (μ : ℂ) + (1 : ℂ) * betaC μ) / (2 * (μ : ℂ)) = ((-tp : ℝ) : ℂ) := by
      rw [hbetaC]; dsimp [tp]; push_cast; ring
    have hlog_true : chi2Prime μ true = (Real.log tp : ℂ) + (Real.pi : ℂ) * Complex.I := by
      rw [chi2Prime_def]
      simp only [↓reduceIte, hr]
      rw [Complex.log, Complex.norm_real, Real.norm_of_nonpos (by linarith : -tp ≤ 0), neg_neg,
        Complex.arg_ofReal_of_neg (by linarith : -tp < 0)]
    rw [Complex.sq_norm, Complex.normSq_apply, hlog_true]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    ring
  have hnorm_eq : ‖chi2Prime μ false‖ = ‖chi2Prime μ true‖ := by
    have hre_f : (chi2Prime μ false).re = -(chi2Prime μ true).re := by
      rw [chi2Prime_eq_neg_add_two_pi_mul_I_of_pos hμ]
      simp
    have him_f : (chi2Prime μ false).im = Real.pi := (chi2Prime_regime3 hμ false).1
    have him_t : (chi2Prime μ true).im = Real.pi := (chi2Prime_regime3 hμ true).1
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, hre_f, him_f, him_t]
    ring
  have hnorm_sgn : ‖chi2Prime μ sgn‖ ^ 2 = (Real.log tp) ^ 2 + Real.pi ^ 2 := by
    cases sgn
    · rw [hnorm_eq, hnorm_true]
    · exact hnorm_true
  have hE_gt : 1 < Real.exp (Real.sqrt 3 * Real.pi) :=
    Real.one_lt_exp_iff.mpr (mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos)
  have hcosh_gt : 1 < Real.cosh (Real.sqrt 3 * Real.pi) := by
    have hexp_ne : Real.exp (Real.sqrt 3 * Real.pi) ≠ 0 := Real.exp_ne_zero _
    rw [Real.cosh_eq, Real.exp_neg]
    have hsq : (Real.exp (Real.sqrt 3 * Real.pi) - 1) ^ 2 > 0 := by
      nlinarith
    have hpos_e : 0 < Real.exp (Real.sqrt 3 * Real.pi) := Real.exp_pos _
    have hid : (Real.exp (Real.sqrt 3 * Real.pi) + (Real.exp (Real.sqrt 3 * Real.pi))⁻¹) / 2 - 1 =
        (Real.exp (Real.sqrt 3 * Real.pi) - 1) ^ 2 / (2 * Real.exp (Real.sqrt 3 * Real.pi)) := by
      field_simp
      ring
    linarith [div_pos hsq (by positivity : 0 < 2 * Real.exp (Real.sqrt 3 * Real.pi))]
  have hden_pos : 0 < 2 * (Real.cosh (Real.sqrt 3 * Real.pi) - 1) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ‖chi2Prime μ sgn‖ < 2 * Real.pi ↔ Real.log tp < Real.sqrt 3 * Real.pi := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity [Real.pi_pos]), hnorm_sgn]
      have hlog_pos : 0 < Real.log tp := Real.log_pos htp_gt
      have hrhs_pos : 0 < Real.sqrt 3 * Real.pi :=
        mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos
      have hsq3 : (Real.sqrt 3 * Real.pi) ^ 2 = 3 * Real.pi ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      constructor
      · intro h
        have hlt_sq : (Real.log tp) ^ 2 < (Real.sqrt 3 * Real.pi) ^ 2 := by linarith
        exact (sq_lt_sq₀ hlog_pos.le hrhs_pos.le).mp hlt_sq
      · intro h
        have hlt_sq : (Real.log tp) ^ 2 < (Real.sqrt 3 * Real.pi) ^ 2 :=
          (sq_lt_sq₀ hlog_pos.le hrhs_pos.le).mpr h
        linarith
    rw [h1, Real.log_lt_iff_lt_exp (by linarith), add_inv_lt_iff_of_one_lt htp_gt hE_gt, ← htm_inv]
    have hsum : tp + tm = (1 + 2 * μ) / μ := by
      have h2μ : 2 * μ ≠ 0 := by linarith
      dsimp [tp, tm]
      field_simp
      ring
    have hEsum : Real.exp (Real.sqrt 3 * Real.pi) + (Real.exp (Real.sqrt 3 * Real.pi))⁻¹ =
        2 * Real.cosh (Real.sqrt 3 * Real.pi) := by
      rw [Real.cosh_eq, ← Real.exp_neg]
      ring
    rw [hsum, hEsum]
    have hrew : (1 + 2 * μ) / μ = 1 / μ + 2 := by field_simp [hμ.ne']
    rw [hrew]
    constructor
    · intro h
      have hlt : 1 / μ < 2 * (Real.cosh (Real.sqrt 3 * Real.pi) - 1) := by linarith
      have hmul' := (div_lt_iff₀ hμ).mp hlt
      exact (div_lt_iff₀ hden_pos).mpr (by linarith)
    · intro h
      have hmul' := (div_lt_iff₀ hden_pos).mp h
      have hlt : 1 / μ < 2 * (Real.cosh (Real.sqrt 3 * Real.pi) - 1) :=
        (div_lt_iff₀ hμ).mpr (by linarith)
      linarith
  · simp [(chi2Prime_regime3 hμ sgn).1]
  · simp

end

end Papers.arxiv_2506_21120
