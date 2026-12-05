module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "Critical
   lack of equilibrium in stochastic kinetic proofreading", arXiv:2508.19983,
   https://arxiv.org/abs/2508.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2508_19983.Parameters

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic Square Root Branch $\sqrt{w^2 - 1}$ and Half-Line Spectral Variables

This module constructs the canonical analytic branch `sqrtW2SubOne` of $\sqrt{w^2 - 1}$ on
$\mathbb{C} \setminus [-1, 1]$ together with the half-line Laplace characteristic polynomial
`halfOmega`, the rational pole formulas (`halfPoleS`, `halfPoleA`, `halfCoeffA`,
`halfLaplaceSFormula`), the true branch points $z_1^* < z_1 < z_2$, and the rescaled discriminant
$\sqrt{\Omega(z)^2 - 4\alpha^2 e^{E+\Delta}}$ from Section 5 of E. Franco and J. J. L. Velázquez,
*Critical lack of equilibrium in stochastic kinetic proofreading* (`arXiv:2508.19983`).

## Main declarations

- `Papers.arxiv_2508_19983.sqrtW2SubOne`,
  `Papers.arxiv_2508_19983.differentiableOn_sqrtW2SubOne`,
  `Papers.arxiv_2508_19983.norm_add_sqrtW2SubOne_ge`: analytic branch of $\sqrt{w^2 - 1}$ on
  $\mathbb{C} \setminus [-1, 1]$ and sharp vertical-line modulus lower bound.
- `Papers.arxiv_2508_19983.halfOmega`, `Papers.arxiv_2508_19983.halfPoleS`,
  `Papers.arxiv_2508_19983.halfLaplaceSFormula`, `Papers.arxiv_2508_19983.halfPoleA`,
  `Papers.arxiv_2508_19983.halfCoeffA`, `Papers.arxiv_2508_19983.halfBranchZ1Star`,
  `Papers.arxiv_2508_19983.halfBranchZ1Written`, `Papers.arxiv_2508_19983.halfBranchZ2`,
  `Papers.arxiv_2508_19983.halfRescaledW`, `Papers.arxiv_2508_19983.halfSqrtDisc`: explicit
  spectral quantities, branch points, and scaled discriminant.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`), Section 5:
- `\eqref{Omega}`, `\eqref{zS}`, `\eqref{n_S roof}`, `\eqref{pole of A}`, `\eqref{A}`:
  `halfOmega`, `halfPoleS`, `halfLaplaceSFormula`, `halfPoleA`, `halfCoeffA`.
- `\eqref{z_1 and z_2}` and rescaled variable $w$ (lines 1295–1300, 1359): `halfBranchZ1Star`,
  `halfBranchZ1Written`, `halfBranchZ2`, `halfRescaledW`, `halfSqrtDisc`.
-/

@[expose] public section

open Complex Filter Set Topology

namespace Papers.arxiv_2508_19983

/-! ### Analytic Square Root of $w^2 - 1$ on $\mathbb{C} \setminus [-1, 1]$ -/

section SqrtBranch

/-- Canonical analytic branch of $\sqrt{w^2 - 1}$ on $\mathbb{C} \setminus [-1, 1]$, defined by
$(w - 1)^{1/2} (w + 1)^{1/2}$ with the principal complex square root. -/
noncomputable def sqrtW2SubOne (w : ℂ) : ℂ :=
  (w - 1) ^ ((1 : ℂ) / 2) * (w + 1) ^ ((1 : ℂ) / 2)

private lemma cpow_half_sq (u : ℂ) : (u ^ ((1 : ℂ) / 2)) ^ 2 = u := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [sq, ← Complex.cpow_add _ _ hu]; norm_num

private lemma cpow_half_re_pos_of_slitPlane {u : ℂ} (hu : u ∈ Complex.slitPlane) :
    0 < (u ^ ((1 : ℂ) / 2)).re := by
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hu), Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have him : (Complex.log u * ((1 : ℂ) / 2)).im = u.arg / 2 := by
    rw [show ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl]
    simp [Complex.log_im]; ring
  rw [him]
  have hlt : u.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi u) (Complex.mem_slitPlane_iff_arg.mp hu).1
  exact ⟨by linarith [Complex.neg_pi_lt_arg u], by linarith⟩

/-- Squaring identity `sqrtW2SubOne w ^ 2 = w ^ 2 - 1` for every $w \in \mathbb{C}$. -/
theorem sqrtW2SubOne_sq (w : ℂ) : sqrtW2SubOne w ^ 2 = w ^ 2 - 1 := by
  rw [sqrtW2SubOne, mul_pow, cpow_half_sq, cpow_half_sq]; ring

/-- Product identity $(w + \sqrt{w^2 - 1})(w - \sqrt{w^2 - 1}) = 1$. -/
theorem add_sqrtW2SubOne_mul_sub (w : ℂ) : (w + sqrtW2SubOne w) * (w - sqrtW2SubOne w) = 1 := by
  linear_combination -(sqrtW2SubOne_sq w)

/-- Nonvanishing of $w + \sqrt{w^2 - 1}$ for every $w \in \mathbb{C}$. -/
theorem add_sqrtW2SubOne_ne_zero (w : ℂ) : w + sqrtW2SubOne w ≠ 0 := fun h ↦ by
  have h1 := add_sqrtW2SubOne_mul_sub w; rw [h, zero_mul] at h1; exact zero_ne_one h1

private lemma ofReal_cpow_half {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) ^ ((1 : ℂ) / 2)) = (Real.sqrt r : ℂ) := by
  rw [Real.sqrt_eq_rpow, show ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hr]

/-- Real evaluation of `sqrtW2SubOne` for $x \ge 1$. -/
theorem sqrtW2SubOne_ofReal_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    sqrtW2SubOne (x : ℂ) = (Real.sqrt (x ^ 2 - 1) : ℂ) := by
  rw [sqrtW2SubOne, show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring,
    show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; ring,
    ofReal_cpow_half (by linarith), ofReal_cpow_half (by linarith),
    ← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith)]
  congr 2; ring

private lemma cpow_half_neg_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    (-u) ^ ((1 : ℂ) / 2) =
      (if 0 < u.im then -Complex.I else Complex.I) * u ^ ((1 : ℂ) / 2) := by
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hu_ne), Complex.cpow_def_of_ne_zero hu_ne]
  have hlog : Complex.log (-u) = Complex.log u +
      (if 0 < u.im then -((Real.pi : ℂ) * Complex.I) else (Real.pi : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [Complex.log_re, norm_neg, Complex.add_re]; split_ifs <;> simp
    · simp only [Complex.log_im, Complex.add_im]
      split_ifs with him
      · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]; simp [sub_eq_add_neg]
      · push Not at him
        rcases eq_or_lt_of_le him with him0 | him_neg
        · rw [Complex.arg_eq_zero_iff.mpr ⟨hu.le, him0⟩,
            Complex.arg_eq_pi_iff.mpr ⟨by simpa using hu, by simp [him0]⟩]; simp
        · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him_neg]; simp
  rw [hlog, add_mul, Complex.exp_add]
  split_ifs
  · rw [show -((Real.pi : ℂ) * Complex.I) * ((1 : ℂ) / 2) = -((Real.pi / 2 : ℂ) * Complex.I) by
      ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I, mul_comm]
  · rw [show ((Real.pi : ℂ) * Complex.I) * ((1 : ℂ) / 2) = (Real.pi / 2 : ℂ) * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I, mul_comm]

/-- Oddness of `sqrtW2SubOne` on $\{\mathrm{Re}(w) < -1\}$, removing $(-\infty, -1)$ from the
branch cut. -/
theorem sqrtW2SubOne_neg_of_re_lt_neg_one {w : ℂ} (hw : w.re < -1) :
    sqrtW2SubOne w = -sqrtW2SubOne (-w) := by
  let a : ℂ := 1 - w
  let b : ℂ := -1 - w
  have ha : 0 < a.re := by simp only [a, sub_re, one_re]; linarith
  have hb : 0 < b.re := by simp only [b, sub_re, neg_re, one_re]; linarith
  have him : a.im = b.im := by simp [a, b]
  rw [sqrtW2SubOne, sqrtW2SubOne, show w - 1 = -a by simp [a], show w + 1 = -b by simp [b],
    show -w - 1 = b by simp only [b]; ring, show -w + 1 = a by simp only [a]; ring,
    cpow_half_neg_of_re_pos ha, cpow_half_neg_of_re_pos hb, him]
  split_ifs <;>
    calc _ = (Complex.I * Complex.I) * (b ^ ((1 : ℂ) / 2) * a ^ ((1 : ℂ) / 2)) := by ring
      _ = -(b ^ ((1 : ℂ) / 2) * a ^ ((1 : ℂ) / 2)) := by rw [Complex.I_mul_I]; ring

/-- On $\{\mathrm{Re}(w) > 1\}$, `sqrtW2SubOne w` has strictly positive real part. -/
theorem sqrtW2SubOne_re_pos_of_one_lt_re {w : ℂ} (hw : 1 < w.re) :
    0 < (sqrtW2SubOne w).re := by
  have h1re : 0 < (w - 1).re := by simp only [sub_re, one_re]; linarith
  have h2re : 0 < (w + 1).re := by simp only [add_re, one_re]; linarith
  have ha1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1re))
  have ha2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2re))
  rw [sqrtW2SubOne, Complex.cpow_def_of_ne_zero (fun h ↦ by simp [h] at h1re),
    Complex.cpow_def_of_ne_zero (fun h ↦ by simp [h] at h2re), ← Complex.exp_add, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have him : (Complex.log (w - 1) * ((1 : ℂ) / 2) + Complex.log (w + 1) * ((1 : ℂ) / 2)).im =
      ((w - 1).arg + (w + 1).arg) / 2 := by
    rw [show ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl]
    simp [Complex.log_im]; ring
  rw [him]; exact ⟨by linarith, by linarith⟩

/-- On $\{\mathrm{Re}(w) > 1\}$, `sqrtW2SubOne w` agrees with the principal square root
$(w^2 - 1)^{1/2}$. -/
theorem sqrtW2SubOne_eq_cpow_of_one_lt_re {w : ℂ} (hw : 1 < w.re) :
    sqrtW2SubOne w = (w ^ 2 - 1) ^ ((1 : ℂ) / 2) := by
  have hslit : w ^ 2 - 1 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases him : w.im = 0
    · left; simp only [sub_re, sq, mul_re, one_re, him, mul_zero, sub_zero]; nlinarith
    · right
      simp only [sub_im, sq, mul_im, one_im, sub_zero]
      rw [show w.re * w.im + w.im * w.re = 2 * w.re * w.im by ring]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (by linarith : (0 : ℝ) < w.re).ne') him
  have hsq : sqrtW2SubOne w ^ 2 = ((w ^ 2 - 1) ^ ((1 : ℂ) / 2)) ^ 2 := by
    rw [sqrtW2SubOne_sq, cpow_half_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have h1 := sqrtW2SubOne_re_pos_of_one_lt_re hw
    have h2 := cpow_half_re_pos_of_slitPlane hslit
    rw [h, neg_re] at h1; linarith

/-- Schwarz conjugate symmetry of `sqrtW2SubOne` off $[-1, 1]$. -/
theorem sqrtW2SubOne_conj {w : ℂ} (hw : w ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    sqrtW2SubOne (star w) = star (sqrtW2SubOne w) := by
  by_cases hcut : w.im = 0 ∧ w.re < -1
  · have hstar : star w = w := Complex.ext rfl (by simp [hcut.1])
    have hneg : -w = ((-w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hcut.1])
    rw [hstar, sqrtW2SubOne_neg_of_re_lt_neg_one hcut.2, hneg,
      sqrtW2SubOne_ofReal_of_one_le (by linarith)]
    simp
  · have h1arg : (w - 1).arg ≠ Real.pi := by
      rw [ne_eq, Complex.arg_eq_pi_iff]; rintro ⟨hre, him⟩
      have him0 : w.im = 0 := by simpa using him
      have hre1 : w.re < 1 := by simpa using hre
      have hge : -1 ≤ w.re := by by_contra hlt; exact hcut ⟨him0, not_le.mp hlt⟩
      exact hw ⟨w.re, ⟨hge, hre1.le⟩, Complex.ext rfl him0.symm⟩
    have h2arg : (w + 1).arg ≠ Real.pi := by
      rw [ne_eq, Complex.arg_eq_pi_iff]; rintro ⟨hre, him⟩
      have hre1 : w.re + 1 < 0 := by simpa using hre
      exact hcut ⟨by simpa using him, by linarith⟩
    have hc1 := Complex.cpow_conj (w - 1) ((1 : ℂ) / 2) h1arg
    have hc2 := Complex.cpow_conj (w + 1) ((1 : ℂ) / 2) h2arg
    have hhalf : (starRingEnd ℂ) ((1 : ℂ) / 2) = (1 : ℂ) / 2 := by
      rw [map_div₀, map_one, map_ofNat]
    rw [hhalf] at hc1 hc2
    have h1 : (starRingEnd ℂ) (w - 1) ^ ((1 : ℂ) / 2) =
        (starRingEnd ℂ) ((w - 1) ^ ((1 : ℂ) / 2)) := by
      rw [hc1, Complex.conj_conj]
    have h2 : (starRingEnd ℂ) (w + 1) ^ ((1 : ℂ) / 2) =
        (starRingEnd ℂ) ((w + 1) ^ ((1 : ℂ) / 2)) := by
      rw [hc2, Complex.conj_conj]
    rw [sqrtW2SubOne, sqrtW2SubOne, show star w - 1 = (starRingEnd ℂ) (w - 1) by simp,
      show star w + 1 = (starRingEnd ℂ) (w + 1) by simp, h1, h2]
    change (starRingEnd ℂ) ((w - 1) ^ ((1 : ℂ) / 2)) * (starRingEnd ℂ) ((w + 1) ^ ((1 : ℂ) / 2)) =
      (starRingEnd ℂ) ((w - 1) ^ ((1 : ℂ) / 2) * (w + 1) ^ ((1 : ℂ) / 2))
    rw [map_mul]

/-- Complex differentiability of `sqrtW2SubOne` at every point outside $[-1, 1]$. -/
theorem differentiableAt_sqrtW2SubOne {w : ℂ} (hw : w ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    DifferentiableAt ℂ sqrtW2SubOne w := by
  by_cases hre : w.re < -1
  · have hev : sqrtW2SubOne =ᶠ[𝓝 w] fun u : ℂ ↦ -sqrtW2SubOne (-u) :=
      Filter.eventually_of_mem ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hre)
        fun _ hu ↦ sqrtW2SubOne_neg_of_re_lt_neg_one hu
    have hnw1 : (-w - 1) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    have hnw2 : (-w + 1) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    have hd : DifferentiableAt ℂ sqrtW2SubOne (-w) :=
      ((differentiableAt_id.sub (differentiableAt_const 1)).cpow_const hnw1).mul
        ((differentiableAt_id.add (differentiableAt_const 1)).cpow_const hnw2)
    exact (hd.comp w differentiableAt_id.neg).neg.congr_of_eventuallyEq hev
  · push Not at hre
    have hslit : ∀ c : ℝ, c ≤ 1 → w - (c : ℂ) ∈ Complex.slitPlane := fun c hc ↦ by
      rw [Complex.mem_slitPlane_iff]
      by_cases him : w.im = 0
      · left
        have hgt : 1 < w.re := by
          by_contra hle
          exact hw ⟨w.re, ⟨hre, not_lt.mp hle⟩, Complex.ext rfl him.symm⟩
        simp only [sub_re, ofReal_re]; linarith
      · right; simpa using him
    have h1 : w - 1 ∈ Complex.slitPlane := by simpa using hslit 1 le_rfl
    have h2 : w + 1 ∈ Complex.slitPlane := by
      simpa [sub_neg_eq_add] using hslit (-1) (by norm_num)
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).cpow_const h1).mul
      ((differentiableAt_id.add (differentiableAt_const 1)).cpow_const h2)

/-- Holomorphy of `sqrtW2SubOne` on $\mathbb{C} \setminus [-1, 1]$. -/
theorem differentiableOn_sqrtW2SubOne :
    DifferentiableOn ℂ sqrtW2SubOne (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ :=
  fun _ hw ↦ (differentiableAt_sqrtW2SubOne hw).differentiableWithinAt

/-- Sharp vertical-line modulus lower bound: for $\mathrm{Re}(w) > 1$,
$\mathrm{Re}(w) + \sqrt{\mathrm{Re}(w)^2 - 1} \le \|w + \sqrt{w^2 - 1}\|$. -/
theorem norm_add_sqrtW2SubOne_ge {w : ℂ} (hw : 1 < w.re) :
    w.re + Real.sqrt (w.re ^ 2 - 1) ≤ ‖w + sqrtW2SubOne w‖ := by
  set u : ℂ := w + sqrtW2SubOne w
  have hu_inv : u⁻¹ = w - sqrtW2SubOne w :=
    inv_eq_of_mul_eq_one_right (add_sqrtW2SubOne_mul_sub w)
  have h2w : 2 * w = u + u⁻¹ := by rw [hu_inv]; simp only [u]; ring
  have hs_re : 0 < (sqrtW2SubOne w).re := sqrtW2SubOne_re_pos_of_one_lt_re hw
  have hu_re_gt : w.re < u.re := by simp only [u, add_re]; linarith
  have hu_re_le : u.re ≤ ‖u‖ := Complex.re_le_norm u
  have hnorm_pos : 0 < ‖u‖ := by linarith
  have hre_eq : 2 * w.re = u.re * (1 + (‖u‖ ^ 2)⁻¹) := by
    have h := congrArg Complex.re h2w
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, add_re, Complex.inv_re,
      Complex.normSq_eq_norm_sq] at h
    rw [h, div_eq_mul_inv]; ring
  have h2w_le : 2 * w.re ≤ ‖u‖ + ‖u‖⁻¹ :=
    calc 2 * w.re = u.re * (1 + (‖u‖ ^ 2)⁻¹) := hre_eq
      _ ≤ ‖u‖ * (1 + (‖u‖ ^ 2)⁻¹) := mul_le_mul_of_nonneg_right hu_re_le (by positivity)
      _ = ‖u‖ + ‖u‖⁻¹ := by field_simp [hnorm_pos.ne']
  have hquad : w.re ^ 2 - 1 ≤ (‖u‖ - w.re) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h2w_le hnorm_pos.le
    rw [show ‖u‖ * (‖u‖ + ‖u‖⁻¹) = ‖u‖ ^ 2 + 1 by field_simp [hnorm_pos.ne']] at hmul
    nlinarith
  have hsqrt : Real.sqrt (w.re ^ 2 - 1) ≤ ‖u‖ - w.re := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ ‖u‖ - w.re)]
    exact Real.sqrt_le_sqrt hquad
  linarith

/-- Large-$|w|$ lower bound $\|w\| \le \|w + \sqrt{w^2 - 1}\|$ on $\{\mathrm{Re}(w) > 1\}$. -/
theorem norm_le_norm_add_sqrtW2SubOne {w : ℂ} (hw : 1 < w.re) :
    ‖w‖ ≤ ‖w + sqrtW2SubOne w‖ := by
  set u : ℂ := w + sqrtW2SubOne w
  have hu_inv : u⁻¹ = w - sqrtW2SubOne w :=
    inv_eq_of_mul_eq_one_right (add_sqrtW2SubOne_mul_sub w)
  have h2w : 2 * w = u + u⁻¹ := by rw [hu_inv]; simp only [u]; ring
  have h1lt : 1 < ‖u‖ := by
    linarith [norm_add_sqrtW2SubOne_ge hw, Real.sqrt_nonneg (w.re ^ 2 - 1)]
  have hinv_le : ‖u⁻¹‖ ≤ ‖u‖ := by
    rw [norm_inv]; exact (inv_le_one_of_one_le₀ h1lt.le).trans h1lt.le
  have h2norm : 2 * ‖w‖ ≤ 2 * ‖u‖ := by
    calc 2 * ‖w‖ = ‖(2 : ℂ) * w‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ = ‖u + u⁻¹‖ := by rw [h2w]
      _ ≤ ‖u‖ + ‖u⁻¹‖ := norm_add_le _ _
      _ ≤ ‖u‖ + ‖u‖ := add_le_add_right hinv_le _
      _ = 2 * ‖u‖ := by ring
  linarith

end SqrtBranch

/-! ### Spectral Polynomial, Poles, Branch Points, and Scaled Discriminant -/

section SpectralDefinitions

private lemma exp_half_sq (x : ℝ) : Real.exp (x / 2) ^ 2 = Real.exp x := by
  rw [sq, ← Real.exp_add, add_halves]

private lemma exp_half_add_sq (E Δ : ℝ) :
    (Real.exp (E / 2) + Real.exp (Δ / 2)) ^ 2 =
      Real.exp E + Real.exp Δ + 2 * Real.exp ((E + Δ) / 2) := by
  have hmul : Real.exp (E / 2) * Real.exp (Δ / 2) = Real.exp ((E + Δ) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.exp (E / 2) + Real.exp (Δ / 2)) ^ 2
      = Real.exp (E / 2) ^ 2 + Real.exp (Δ / 2) ^ 2 +
          2 * (Real.exp (E / 2) * Real.exp (Δ / 2)) := by ring
    _ = Real.exp E + Real.exp Δ + 2 * Real.exp ((E + Δ) / 2) := by
          rw [exp_half_sq, exp_half_sq, hmul]

private lemma exp_half_sub_sq (E Δ : ℝ) :
    (Real.exp (E / 2) - Real.exp (Δ / 2)) ^ 2 =
      Real.exp E + Real.exp Δ - 2 * Real.exp ((E + Δ) / 2) := by
  have hmul : Real.exp (E / 2) * Real.exp (Δ / 2) = Real.exp ((E + Δ) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.exp (E / 2) - Real.exp (Δ / 2)) ^ 2
      = Real.exp (E / 2) ^ 2 + Real.exp (Δ / 2) ^ 2 -
          2 * (Real.exp (E / 2) * Real.exp (Δ / 2)) := by ring
    _ = Real.exp E + Real.exp Δ - 2 * Real.exp ((E + Δ) / 2) := by
          rw [exp_half_sq, exp_half_sq, hmul]

/-- Characteristic sum $\Omega(z) = z + e^\sigma + \alpha e^\Delta + \alpha e^E$
(`\eqref{Omega}`). -/
noncomputable def halfOmega (α E Δ σ : ℝ) (z : ℂ) : ℂ :=
  z + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) + (α : ℂ) * Complex.exp (E : ℂ)

theorem halfOmega_def (α E Δ σ : ℝ) (z : ℂ) :
    halfOmega α E Δ σ z =
      z + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) + (α : ℂ) * Complex.exp (E : ℂ) :=
  rfl

@[simp]
theorem halfOmega_zero (α E Δ σ : ℝ) : halfOmega α E Δ σ 0 = (omegaZero α E Δ σ : ℂ) := by
  rw [halfOmega, omegaZero_def]; push_cast [Complex.ofReal_exp]; ring

/-- Nonzero pole $z_S = -\left(\frac{1}{1 - e^{-E}} + e^\sigma\right)$ of $\hat{n}_S(z)$
(`\eqref{zS}`). -/
noncomputable def halfPoleS (E σ : ℝ) : ℝ := -((1 - Real.exp (-E))⁻¹ + Real.exp σ)

theorem halfPoleS_def (E σ : ℝ) :
    halfPoleS E σ = -((1 - Real.exp (-E))⁻¹ + Real.exp σ) := rfl

theorem halfPoleS_lt_neg_exp {E : ℝ} (hE : 0 < E) (σ : ℝ) : halfPoleS E σ < -Real.exp σ := by
  rw [halfPoleS]
  linarith [inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hE)))]

theorem halfPoleS_neg {E : ℝ} (hE : 0 < E) (σ : ℝ) : halfPoleS E σ < 0 :=
  (halfPoleS_lt_neg_exp hE σ).trans (neg_lt_zero.mpr (Real.exp_pos σ))

/-- Residue identity $-e^\sigma / z_S = \overline{n}_S$ connecting `halfPoleS` to
`steadySignalFrac`. -/
theorem neg_exp_div_halfPoleS {E : ℝ} (hE : 0 < E) (σ : ℝ) :
    -Real.exp σ / halfPoleS E σ = steadySignalFrac E σ := by
  rw [halfPoleS, steadySignalFrac_def]
  have hE1 : Real.exp E - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)).ne'
  have h1m : 1 - Real.exp (-E) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hE))).ne'
  have hrec : (1 - Real.exp (-E))⁻¹ = Real.exp E / (Real.exp E - 1) := by
    rw [Real.exp_neg]; have hEne := Real.exp_ne_zero E; field_simp
  rw [hrec]
  have hden : Real.exp E / (Real.exp E - 1) + Real.exp σ ≠ 0 := by
    have : 0 < Real.exp E / (Real.exp E - 1) :=
      div_pos (Real.exp_pos E) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE))
    linarith [Real.exp_pos σ]
  field_simp; ring

/-- Explicit rational formula $\hat{n}_S(z) = \frac{z + e^\sigma}{z(z - z_S)}$
(`\eqref{n_S roof}`). -/
noncomputable def halfLaplaceSFormula (E σ : ℝ) (z : ℂ) : ℂ :=
  (z + Complex.exp (σ : ℂ)) / (z * (z - (halfPoleS E σ : ℂ)))

theorem halfLaplaceSFormula_def (E σ : ℝ) (z : ℂ) :
    halfLaplaceSFormula E σ z = (z + Complex.exp (σ : ℂ)) / (z * (z - (halfPoleS E σ : ℂ))) :=
  rfl

/-- Pole $z_A = \alpha(e^E - 1)(e^\Delta - 1) - e^\sigma$ of $A(z)$ (`\eqref{pole of A}`). -/
noncomputable def halfPoleA (α E Δ σ : ℝ) : ℝ :=
  α * (Real.exp E - 1) * (Real.exp Δ - 1) - Real.exp σ

theorem halfPoleA_def (α E Δ σ : ℝ) :
    halfPoleA α E Δ σ = α * (Real.exp E - 1) * (Real.exp Δ - 1) - Real.exp σ := rfl

theorem halfPoleA_eq_mul_sub_exp_critDelta {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    halfPoleA α E Δ σ = α * (Real.exp E - 1) * (Real.exp Δ - Real.exp (critDelta α E σ)) := by
  rw [halfPoleA, exp_critDelta hα hE σ]
  have hE1 : Real.exp E - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)).ne'
  field_simp [hα.ne', hE1]; ring

theorem halfPoleA_lt_zero_iff {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    halfPoleA α E Δ σ < 0 ↔ Δ < critDelta α E σ := by
  rw [halfPoleA_eq_mul_sub_exp_critDelta hα hE Δ σ]
  have hpos : 0 < α * (Real.exp E - 1) := mul_pos hα (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE))
  rw [mul_neg_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ Real.exp_lt_exp.mp (sub_neg.mp h2))
      (fun ⟨h1, _⟩ ↦ by linarith),
    fun h ↦ Or.inl ⟨hpos, sub_neg.mpr (Real.exp_lt_exp.mpr h)⟩⟩

theorem halfPoleA_eq_zero_iff {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    halfPoleA α E Δ σ = 0 ↔ Δ = critDelta α E σ := by
  rw [halfPoleA_eq_mul_sub_exp_critDelta hα hE Δ σ]
  have hpos : 0 < α * (Real.exp E - 1) := mul_pos hα (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE))
  simp [hpos.ne', sub_eq_zero, Real.exp_injective.eq_iff]

theorem halfPoleA_pos_iff {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    0 < halfPoleA α E Δ σ ↔ critDelta α E σ < Δ := by
  rw [halfPoleA_eq_mul_sub_exp_critDelta hα hE Δ σ]
  have hpos : 0 < α * (Real.exp E - 1) := mul_pos hα (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE))
  rw [mul_pos_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ Real.exp_lt_exp.mp (sub_pos.mp h2))
      (fun ⟨h1, _⟩ ↦ by linarith),
    fun h ↦ Or.inl ⟨hpos, sub_pos.mpr (Real.exp_lt_exp.mpr h)⟩⟩

/-- Particular-solution prefactor $A(z) = (z - z_A)^{-1}$ (`\eqref{A}`). -/
noncomputable def halfCoeffA (α E Δ σ : ℝ) (z : ℂ) : ℂ := (z - (halfPoleA α E Δ σ : ℂ))⁻¹

theorem halfCoeffA_def (α E Δ σ : ℝ) (z : ℂ) :
    halfCoeffA α E Δ σ z = (z - (halfPoleA α E Δ σ : ℂ))⁻¹ := rfl

theorem halfOmega_sub_eq_sub_halfPoleA (α E Δ σ : ℝ) (z : ℂ) :
    halfOmega α E Δ σ z - (α : ℂ) * (1 + Complex.exp ((E + Δ : ℝ) : ℂ)) =
      z - (halfPoleA α E Δ σ : ℂ) := by
  rw [halfOmega, halfPoleA]; push_cast [Complex.ofReal_exp, Complex.exp_add]; ring

theorem halfCoeffA_eq_inv_omega_sub (α E Δ σ : ℝ) (z : ℂ) :
    halfCoeffA α E Δ σ z =
      (halfOmega α E Δ σ z - (α : ℂ) * (1 + Complex.exp ((E + Δ : ℝ) : ℂ)))⁻¹ := by
  rw [halfCoeffA, halfOmega_sub_eq_sub_halfPoleA]

theorem halfCoeffA_zero (α E Δ σ : ℝ) : halfCoeffA α E Δ σ 0 = (coeffAZero α E Δ σ : ℂ) := by
  rw [halfCoeffA, halfPoleA, coeffAZero_def]; push_cast; congr 1; ring

/-- True left branch point $z_1^* = -e^\sigma - \alpha(e^{E/2} + e^{\Delta/2})^2$ of
$\sqrt{\Omega(z)^2 - 4\alpha^2 e^{E+\Delta}}$. -/
noncomputable def halfBranchZ1Star (α E Δ σ : ℝ) : ℝ :=
  -Real.exp σ - α * (Real.exp (E / 2) + Real.exp (Δ / 2)) ^ 2

theorem halfBranchZ1Star_def (α E Δ σ : ℝ) :
    halfBranchZ1Star α E Δ σ = -Real.exp σ - α * (Real.exp (E / 2) + Real.exp (Δ / 2)) ^ 2 :=
  rfl

/-- Left branch point $z_1 = -e^\sigma - \alpha(e^E + e^\Delta)$ as written in `\eqref{z_1 and z_2}`
(line 1298 of `main.tex`). -/
noncomputable def halfBranchZ1Written (α E Δ σ : ℝ) : ℝ :=
  -Real.exp σ - α * (Real.exp E + Real.exp Δ)

theorem halfBranchZ1Written_def (α E Δ σ : ℝ) :
    halfBranchZ1Written α E Δ σ = -Real.exp σ - α * (Real.exp E + Real.exp Δ) := rfl

/-- Right branch point $z_2 = -e^\sigma - \alpha(e^{E/2} - e^{\Delta/2})^2$
(`\eqref{z_1 and z_2}`). -/
noncomputable def halfBranchZ2 (α E Δ σ : ℝ) : ℝ :=
  -Real.exp σ - α * (Real.exp (E / 2) - Real.exp (Δ / 2)) ^ 2

theorem halfBranchZ2_def (α E Δ σ : ℝ) :
    halfBranchZ2 α E Δ σ = -Real.exp σ - α * (Real.exp (E / 2) - Real.exp (Δ / 2)) ^ 2 := rfl

theorem halfBranchZ1Star_lt_written {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    halfBranchZ1Star α E Δ σ < halfBranchZ1Written α E Δ σ := by
  rw [halfBranchZ1Star, halfBranchZ1Written, exp_half_add_sq]
  nlinarith [Real.exp_pos ((E + Δ) / 2)]

theorem halfBranchZ1Written_lt_z2 {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    halfBranchZ1Written α E Δ σ < halfBranchZ2 α E Δ σ := by
  rw [halfBranchZ1Written, halfBranchZ2, exp_half_sub_sq]
  nlinarith [Real.exp_pos ((E + Δ) / 2)]

theorem halfBranchZ2_le_neg_exp {α : ℝ} (hα : 0 ≤ α) (E Δ σ : ℝ) :
    halfBranchZ2 α E Δ σ ≤ -Real.exp σ := by
  rw [halfBranchZ2]; nlinarith [sq_nonneg (Real.exp (E / 2) - Real.exp (Δ / 2))]

theorem halfBranchZ2_neg {α : ℝ} (hα : 0 ≤ α) (E Δ σ : ℝ) : halfBranchZ2 α E Δ σ < 0 :=
  (halfBranchZ2_le_neg_exp hα E Δ σ).trans_lt (neg_lt_zero.mpr (Real.exp_pos σ))

theorem halfBranchZ2_lt_halfPoleA {α E Δ : ℝ} (hα : 0 < α) (hED : E + Δ ≠ 0) (σ : ℝ) :
    halfBranchZ2 α E Δ σ < halfPoleA α E Δ σ := by
  rw [halfBranchZ2, halfPoleA]
  have hid : (Real.exp E - 1) * (Real.exp Δ - 1) + (Real.exp (E / 2) - Real.exp (Δ / 2)) ^ 2 =
      (Real.exp ((E + Δ) / 2) - 1) ^ 2 := by
    rw [exp_half_sub_sq]
    have hEΔ : Real.exp E * Real.exp Δ = Real.exp ((E + Δ) / 2) ^ 2 := by
      rw [← Real.exp_add, exp_half_sq]
    linarith [hEΔ]
  have hne : Real.exp ((E + Δ) / 2) - 1 ≠ 0 := fun h ↦ hED <| by
    have := Real.exp_injective (by linarith [Real.exp_zero] : Real.exp ((E + Δ) / 2) = Real.exp 0)
    linarith
  nlinarith [mul_pos hα (sq_pos_of_ne_zero hne), hid]

/-- Rescaled spectral variable $w(z) = \frac{\Omega(z)}{2\alpha e^{(E + \Delta)/2}}$. -/
noncomputable def halfRescaledW (α E Δ σ : ℝ) (z : ℂ) : ℂ :=
  halfOmega α E Δ σ z / (2 * (α : ℂ) * Complex.exp (((E + Δ) / 2 : ℝ) : ℂ))

theorem halfRescaledW_def (α E Δ σ : ℝ) (z : ℂ) :
    halfRescaledW α E Δ σ z =
      halfOmega α E Δ σ z / (2 * (α : ℂ) * Complex.exp (((E + Δ) / 2 : ℝ) : ℂ)) := rfl

theorem halfRescaledW_re (α E Δ σ : ℝ) (z : ℂ) :
    (halfRescaledW α E Δ σ z).re =
      (z.re + Real.exp σ + α * Real.exp Δ + α * Real.exp E) /
        (2 * α * Real.exp ((E + Δ) / 2)) := by
  rw [halfRescaledW, halfOmega, show 2 * (α : ℂ) * Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) =
      ((2 * α * Real.exp ((E + Δ) / 2) : ℝ) : ℂ) by push_cast [Complex.ofReal_exp]; ring,
    Complex.div_ofReal_re]
  simp [Complex.exp_ofReal_re]

theorem one_lt_halfRescaledW_re_iff {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) (z : ℂ) :
    1 < (halfRescaledW α E Δ σ z).re ↔ halfBranchZ2 α E Δ σ < z.re := by
  rw [halfRescaledW_re, one_lt_div (by positivity), halfBranchZ2, exp_half_sub_sq]
  constructor <;> intro h <;> linarith

theorem halfRescaledW_mem_Icc_iff {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) (z : ℂ) :
    halfRescaledW α E Δ σ z ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 ↔
      z ∈ Complex.ofReal '' Set.Icc (halfBranchZ1Star α E Δ σ) (halfBranchZ2 α E Δ σ) := by
  have hc_pos : 0 < 2 * α * Real.exp ((E + Δ) / 2) := by positivity
  have hden : 2 * (α : ℂ) * Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) =
      ((2 * α * Real.exp ((E + Δ) / 2) : ℝ) : ℂ) := by push_cast [Complex.ofReal_exp]; ring
  have hz1 : halfBranchZ1Star α E Δ σ + Real.exp σ + α * Real.exp Δ + α * Real.exp E =
      -(2 * α * Real.exp ((E + Δ) / 2)) := by rw [halfBranchZ1Star, exp_half_add_sq]; ring
  have hz2 : halfBranchZ2 α E Δ σ + Real.exp σ + α * Real.exp Δ + α * Real.exp E =
      2 * α * Real.exp ((E + Δ) / 2) := by rw [halfBranchZ2, exp_half_sub_sq]; ring
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, hweq⟩
    have him : z.im = 0 := by
      have hi := (congrArg Complex.im hweq).symm
      rw [halfRescaledW, hden, Complex.div_ofReal_im, Complex.ofReal_im] at hi
      have h0 : (halfOmega α E Δ σ z).im = 0 :=
        (div_eq_zero_iff.mp hi).resolve_right hc_pos.ne'
      simpa [halfOmega, Complex.exp_ofReal_im] using h0
    have hre_eq : (z.re + Real.exp σ + α * Real.exp Δ + α * Real.exp E) /
        (2 * α * Real.exp ((E + Δ) / 2)) = w := by
      have hr := (congrArg Complex.re hweq).symm
      rwa [halfRescaledW_re, Complex.ofReal_re] at hr
    have hmul := (div_eq_iff hc_pos.ne').mp hre_eq
    exact ⟨z.re, ⟨by nlinarith, by nlinarith⟩, Complex.ext rfl him.symm⟩
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨(x + Real.exp σ + α * Real.exp Δ + α * Real.exp E) /
        (2 * α * Real.exp ((E + Δ) / 2)),
      ⟨(le_div_iff₀ hc_pos).mpr (by linarith), (div_le_iff₀ hc_pos).mpr (by linarith)⟩, ?_⟩
    rw [halfRescaledW, halfOmega, hden]; push_cast [Complex.ofReal_exp]; ring

/-- Analytic square root $\sqrt{\Omega(z)^2 - 4\alpha^2 e^{E+\Delta}}$ on
$\mathbb{C} \setminus [z_1^*, z_2]$, scaled from `sqrtW2SubOne`. -/
noncomputable def halfSqrtDisc (α E Δ σ : ℝ) (z : ℂ) : ℂ :=
  2 * (α : ℂ) * Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) * sqrtW2SubOne (halfRescaledW α E Δ σ z)

theorem halfSqrtDisc_def (α E Δ σ : ℝ) (z : ℂ) :
    halfSqrtDisc α E Δ σ z =
      2 * (α : ℂ) * Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) *
        sqrtW2SubOne (halfRescaledW α E Δ σ z) :=
  rfl

theorem halfSqrtDisc_sq {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (z : ℂ) :
    halfSqrtDisc α E Δ σ z ^ 2 =
      halfOmega α E Δ σ z ^ 2 - 4 * (α : ℂ) ^ 2 * Complex.exp ((E + Δ : ℝ) : ℂ) := by
  rw [halfSqrtDisc, mul_pow, sqrtW2SubOne_sq, halfRescaledW]
  set c : ℂ := 2 * (α : ℂ) * Complex.exp (((E + Δ) / 2 : ℝ) : ℂ)
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hα)) (Complex.exp_ne_zero _)
  have hexp2 : Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) ^ 2 = Complex.exp ((E + Δ : ℝ) : ℂ) := by
    rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hcsq : c ^ 2 = 4 * (α : ℂ) ^ 2 * Complex.exp ((E + Δ : ℝ) : ℂ) := by
    simp only [c]; rw [show (2 * (α : ℂ) * Complex.exp (((E + Δ) / 2 : ℝ) : ℂ)) ^ 2 =
      4 * (α : ℂ) ^ 2 * Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) ^ 2 by ring, hexp2]
  rw [mul_sub, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hc), mul_one, hcsq]

/-- On $\{\mathrm{Re}(z) > z_2\}$, `halfSqrtDisc` agrees with the principal complex square root
$(\Omega(z)^2 - 4\alpha^2 e^{E+\Delta})^{1/2}$. -/
theorem halfSqrtDisc_eq_cpow_of_gt_z2 {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {z : ℂ}
    (hz : halfBranchZ2 α E Δ σ < z.re) :
    halfSqrtDisc α E Δ σ z =
      (halfOmega α E Δ σ z ^ 2 - 4 * (α : ℂ) ^ 2 * Complex.exp ((E + Δ : ℝ) : ℂ)) ^
        ((1 : ℂ) / 2) := by
  have hw : 1 < (halfRescaledW α E Δ σ z).re := (one_lt_halfRescaledW_re_iff hα E Δ σ z).mpr hz
  have hc_pos : 0 < 2 * α * Real.exp ((E + Δ) / 2) := by positivity
  have hre_lhs : 0 < (halfSqrtDisc α E Δ σ z).re := by
    rw [halfSqrtDisc, show 2 * (α : ℂ) * Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) =
      ((2 * α * Real.exp ((E + Δ) / 2) : ℝ) : ℂ) by push_cast [Complex.ofReal_exp]; ring,
      Complex.re_ofReal_mul]
    exact mul_pos hc_pos (sqrtW2SubOne_re_pos_of_one_lt_re hw)
  have hslit : halfOmega α E Δ σ z ^ 2 - 4 * (α : ℂ) ^ 2 * Complex.exp ((E + Δ : ℝ) : ℂ) ∈
      Complex.slitPlane := by
    rw [← halfSqrtDisc_sq hα.ne', halfSqrtDisc, mul_pow, sqrtW2SubOne_sq,
      show (2 * (α : ℂ) * Complex.exp (((E + Δ) / 2 : ℝ) : ℂ)) ^ 2 =
        (((2 * α * Real.exp ((E + Δ) / 2)) ^ 2 : ℝ) : ℂ) by push_cast [Complex.ofReal_exp]; ring,
      Complex.mem_slitPlane_iff]
    by_cases him : (halfRescaledW α E Δ σ z).im = 0
    · left; rw [Complex.re_ofReal_mul]
      refine mul_pos (sq_pos_of_pos hc_pos) ?_
      simp only [sub_re, sq, mul_re, one_re, him, mul_zero, sub_zero]; nlinarith
    · right; rw [Complex.im_ofReal_mul]
      refine mul_ne_zero (sq_pos_of_pos hc_pos).ne' ?_
      simp only [sub_im, sq, mul_im, one_im, sub_zero]
      rw [show (halfRescaledW α E Δ σ z).re * (halfRescaledW α E Δ σ z).im +
          (halfRescaledW α E Δ σ z).im * (halfRescaledW α E Δ σ z).re =
          2 * (halfRescaledW α E Δ σ z).re * (halfRescaledW α E Δ σ z).im by ring]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (by linarith : (0 : ℝ) < _).ne') him
  have hsq : halfSqrtDisc α E Δ σ z ^ 2 =
      ((halfOmega α E Δ σ z ^ 2 - 4 * (α : ℂ) ^ 2 * Complex.exp ((E + Δ : ℝ) : ℂ)) ^
        ((1 : ℂ) / 2)) ^ 2 := by rw [halfSqrtDisc_sq hα.ne', cpow_half_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have h2 := cpow_half_re_pos_of_slitPlane hslit
    rw [h, neg_re] at hre_lhs; linarith

end SpectralDefinitions

end Papers.arxiv_2508_19983
