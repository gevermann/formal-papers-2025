module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhe Xue, Weiran Sun, Zhennan Zhou, Min
   Tang, "Crossover from ballistic transport to normal diffusion: a kinetic view",
   arXiv:2501.02240 (v1), https://arxiv.org/abs/2501.02240. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02240.Defs
public import TauCeti.Analysis.Complex.Sqrt
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Laplace–Fourier Characteristic Roots and Spectral Bounds

Defines the Laplace–Fourier frequency parameter `freqParam`, the quadratic characteristic roots
`lambdaRoot` and `nuRoot` solving the split `m > 0` and `m < 0` constant-coefficient ODEs,
conjugate symmetry, strict half-plane spectral bounds, algebraic identities for the renewal
integrand `(-λ(ν - λ - 2ε^γ))⁻¹`, its strict unit-disk contraction bound, and continuity/
integrability on `VelocitySpace d`.

## Main declarations

- `Papers.«arxiv-2501.02240».freqParam`: complex frequency `z = ε^{1+μ} s + i ε ⟨ξ, v⟩`.
- `Papers.«arxiv-2501.02240».lambdaRoot`, `Papers.«arxiv-2501.02240».nuRoot`: characteristic roots
  with `Re(λ) < -ε^γ < 0` and `Re(ν) > ε^γ > 0`, together with `lambdaRoot_conj` and `nuRoot_conj`.
- `Papers.«arxiv-2501.02240».neg_lambdaRoot_mul_nuRoot_mul_diff_eq`,
  `Papers.«arxiv-2501.02240».inv_neg_lambdaRoot_mul_diff_eq`: exact rational identities reducing
  `(-λ(ν - λ - 2ε^γ))⁻¹` to `(1 + ((ν - λ) / ν) z)⁻¹`.
- `Papers.«arxiv-2501.02240».norm_inv_neg_lambdaRoot_mul_diff_lt_one`: strict contraction bound on
  the renewal integrand for all `ε > 0`, `γ ∈ ℝ`, `Re(z) > 0`.

## Source correspondence

In `main.tex` (`\S4.1`):
- `\eqref{eigeqnlambda}`, `\eqref{a2}`, `\eqref{b2}`, `\eqref{eqAgamma<3/2}`:
  `lambdaRoot`, `lambdaRoot_eq`, `lambdaRoot_real_imag_eq`, `lambdaRoot_quad_A`
- `\eqref{eigeqnnu}`, `\eqref{c2}`, `\eqref{d2}`:
  `nuRoot`, `nuRoot_eq`, `nuRoot_real_imag_eq`, `nuRoot_quad_B`

## Formalization notes

None in the declarations of this module.
-/

@[expose] public section

namespace Papers.arxiv_2501_02240

open MeasureTheory Complex Real Filter Topology
open scoped RealInnerProductSpace InnerProductSpace

noncomputable section

/-- Complex Laplace–Fourier frequency `z(ε, μ, s, ξ, v) = ε^{1+μ} s + i ε ⟨ξ, v⟩`. -/
def freqParam {d : ℕ} (eps mu s : ℝ) (xi : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) : ℂ :=
  ((eps ^ (1 + mu) * s : ℝ) : ℂ) +
    Complex.I * ((eps * ⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ : ℝ) : ℂ)

/-- Unfolding lemma for `freqParam`. -/
lemma freqParam_def {d : ℕ} (eps mu s : ℝ) (xi : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) :
    freqParam eps mu s xi v =
      ((eps ^ (1 + mu) * s : ℝ) : ℂ) +
        Complex.I * ((eps * ⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
lemma freqParam_re {d : ℕ} (eps mu s : ℝ) (xi : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) :
    (freqParam eps mu s xi v).re = eps ^ (1 + mu) * s := by
  simp [freqParam_def]

@[simp, grind =]
lemma freqParam_im {d : ℕ} (eps mu s : ℝ) (xi : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) :
    (freqParam eps mu s xi v).im = eps * ⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ := by
  simp [freqParam_def]

lemma freqParam_re_pos {d : ℕ} {eps mu s : ℝ} (heps : 0 < eps) (hs : 0 < s)
    (xi : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) :
    0 < (freqParam eps mu s xi v).re := by
  rw [freqParam_re]
  exact mul_pos (rpow_pos_of_pos heps _) hs

lemma freqParam_neg {d : ℕ} (eps mu s : ℝ) (xi : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) :
    freqParam eps mu s xi (-v) = starRingEnd ℂ (freqParam eps mu s xi v) := by
  apply Complex.ext
  · simp [freqParam_re]
  · simp [freqParam_im, inner_neg_right]

lemma continuous_freqParam {d : ℕ} (eps mu s : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun v : VelocitySpace d ↦ freqParam eps mu s xi v) := by
  simp only [freqParam_def]
  fun_prop

lemma norm_freqParam_le {d : ℕ} {eps : ℝ} (heps : 0 ≤ eps) (mu : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (xi : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) :
    ‖freqParam eps mu s xi v‖ ≤ eps ^ (1 + mu) * s + eps * ‖xi‖ := by
  have hv : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  have him : |eps * ⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫| ≤ eps * ‖xi‖ := by
    rw [abs_mul, abs_of_nonneg heps]
    calc eps * |⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫|
        ≤ eps * (‖xi‖ * ‖(v : EuclideanSpace ℝ (Fin d))‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) heps
      _ = eps * ‖xi‖ := by rw [hv, mul_one]
  calc ‖freqParam eps mu s xi v‖
      ≤ ‖((eps ^ (1 + mu) * s : ℝ) : ℂ)‖ +
          ‖Complex.I * ((eps * ⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ : ℝ) : ℂ)‖ := by
        rw [freqParam_def]; exact norm_add_le _ _
    _ = eps ^ (1 + mu) * s + |eps * ⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫| := by
        simp [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg heps _), abs_of_nonneg hs]
    _ ≤ eps ^ (1 + mu) * s + eps * ‖xi‖ := add_le_add_right him _

/-- Characteristic root `λ = -(ε^γ + √(ε^{2γ} + 4(1 + z))) / 2` solving
`λ² + ε^γ λ - (1 + z) = 0` with `Re λ < 0`. -/
def lambdaRoot (eps gamma : ℝ) (z : ℂ) : ℂ :=
  -(((eps ^ gamma : ℝ) : ℂ) + Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + z))) / 2

/-- Unfolding lemma for `lambdaRoot`. -/
lemma lambdaRoot_def (eps gamma : ℝ) (z : ℂ) :
    lambdaRoot eps gamma z =
      -(((eps ^ gamma : ℝ) : ℂ) +
        Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + z))) / 2 :=
  rfl

/-- Characteristic root `ν = (ε^γ + √(ε^{2γ} + 4 z)) / 2` solving `ν² - ε^γ ν - z = 0` with
`Re ν > 0`. -/
def nuRoot (eps gamma : ℝ) (z : ℂ) : ℂ :=
  (((eps ^ gamma : ℝ) : ℂ) + Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * z)) / 2

/-- Unfolding lemma for `nuRoot`. -/
lemma nuRoot_def (eps gamma : ℝ) (z : ℂ) :
    nuRoot eps gamma z =
      (((eps ^ gamma : ℝ) : ℂ) + Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * z)) / 2 :=
  rfl

/-- `lambdaRoot` satisfies `\eqref{eigeqnlambda}`: `λ² + ε^γ λ - (1 + z) = 0`. -/
lemma lambdaRoot_eq (eps gamma : ℝ) (z : ℂ) :
    lambdaRoot eps gamma z ^ 2 +
      ((eps ^ gamma : ℝ) : ℂ) * lambdaRoot eps gamma z - (1 + z) = 0 := by
  rw [lambdaRoot_def]
  set p : ℂ := ((eps ^ gamma : ℝ) : ℂ)
  set w : ℂ := Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + z))
  have hw : w ^ 2 = p ^ 2 + 4 * (1 + z) := by
    have hsq : (((eps ^ gamma) ^ 2 : ℝ) : ℂ) = p ^ 2 := by push_cast [p]; rfl
    dsimp [w]
    rw [hsq, Complex.sq_sqrt]
  calc (-(p + w) / 2) ^ 2 + p * (-(p + w) / 2) - (1 + z)
      = (w ^ 2 - (p ^ 2 + 4 * (1 + z))) / 4 := by ring
    _ = 0 := by rw [hw, sub_self, zero_div]

/-- `nuRoot` satisfies `\eqref{eigeqnnu}`: `ν² - ε^γ ν - z = 0`. -/
lemma nuRoot_eq (eps gamma : ℝ) (z : ℂ) :
    nuRoot eps gamma z ^ 2 - ((eps ^ gamma : ℝ) : ℂ) * nuRoot eps gamma z - z = 0 := by
  rw [nuRoot_def]
  set p : ℂ := ((eps ^ gamma : ℝ) : ℂ)
  set w : ℂ := Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * z)
  have hw : w ^ 2 = p ^ 2 + 4 * z := by
    have hsq : (((eps ^ gamma) ^ 2 : ℝ) : ℂ) = p ^ 2 := by push_cast [p]; rfl
    dsimp [w]
    rw [hsq, Complex.sq_sqrt]
  calc ((p + w) / 2) ^ 2 - p * ((p + w) / 2) - z
      = (w ^ 2 - (p ^ 2 + 4 * z)) / 4 := by ring
    _ = 0 := by rw [hw, sub_self, zero_div]

/-- Real and imaginary parts of `λ = a + i b` satisfy `\eqref{a2}` and `\eqref{b2}`. -/
lemma lambdaRoot_real_imag_eq (eps gamma : ℝ) (z : ℂ) :
    let l := lambdaRoot eps gamma z
    l.re ^ 2 - l.im ^ 2 + eps ^ gamma * l.re - (z.re + 1) = 0 ∧
      2 * l.re * l.im + eps ^ gamma * l.im - z.im = 0 := by
  have h := lambdaRoot_eq eps gamma z
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, sq,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im] at hre him
  constructor <;> linarith

/-- Real and imaginary parts of `ν = c + i d` satisfy `\eqref{c2}` and `\eqref{d2}`. -/
lemma nuRoot_real_imag_eq (eps gamma : ℝ) (z : ℂ) :
    let n := nuRoot eps gamma z
    n.re ^ 2 - n.im ^ 2 - eps ^ gamma * n.re - z.re = 0 ∧
      2 * n.re * n.im - eps ^ gamma * n.im - z.im = 0 := by
  have h := nuRoot_eq eps gamma z
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, sq, Complex.ofReal_re, Complex.ofReal_im] at hre him
  constructor <;> linarith

/-- The variable `A = a² + ε^γ a` satisfies `\eqref{eqAgamma<3/2}`. -/
lemma lambdaRoot_quad_A (eps gamma : ℝ) (z : ℂ) :
    let l := lambdaRoot eps gamma z
    let A := l.re ^ 2 + eps ^ gamma * l.re
    4 * A ^ 2 + ((eps ^ gamma) ^ 2 - 4 * z.re - 4) * A -
      (eps ^ gamma) ^ 2 * (z.re + 1) - z.im ^ 2 = 0 := by
  obtain ⟨h1, h2⟩ := lambdaRoot_real_imag_eq eps gamma z
  set a := (lambdaRoot eps gamma z).re
  set b := (lambdaRoot eps gamma z).im
  set p := eps ^ gamma
  have hb : b * (2 * a + p) = z.im := by linarith
  have hsq : b ^ 2 * (4 * (a ^ 2 + p * a) + p ^ 2) = z.im ^ 2 := by
    calc b ^ 2 * (4 * (a ^ 2 + p * a) + p ^ 2)
        = (b * (2 * a + p)) ^ 2 := by ring
      _ = z.im ^ 2 := by rw [hb]
  have ha : b ^ 2 = (a ^ 2 + p * a) - (z.re + 1) := by linarith
  rw [ha] at hsq
  set A := a ^ 2 + p * a
  linear_combination (hsq : (A - (z.re + 1)) * (4 * A + p ^ 2) = z.im ^ 2)

/-- The variable `B = c² - ε^γ c` satisfies the quadratic equation in `\S4.1`. -/
lemma nuRoot_quad_B (eps gamma : ℝ) (z : ℂ) :
    let n := nuRoot eps gamma z
    let B := n.re ^ 2 - eps ^ gamma * n.re
    4 * B ^ 2 + ((eps ^ gamma) ^ 2 - 4 * z.re) * B -
      (eps ^ gamma) ^ 2 * z.re - z.im ^ 2 = 0 := by
  obtain ⟨h1, h2⟩ := nuRoot_real_imag_eq eps gamma z
  set c := (nuRoot eps gamma z).re
  set d := (nuRoot eps gamma z).im
  set p := eps ^ gamma
  have hd : d * (2 * c - p) = z.im := by linarith
  have hsq : d ^ 2 * (4 * (c ^ 2 - p * c) + p ^ 2) = z.im ^ 2 := by
    calc d ^ 2 * (4 * (c ^ 2 - p * c) + p ^ 2)
        = (d * (2 * c - p)) ^ 2 := by ring
      _ = z.im ^ 2 := by rw [hd]
  have hc : d ^ 2 = (c ^ 2 - p * c) - z.re := by linarith
  rw [hc] at hsq
  set B := c ^ 2 - p * c
  linear_combination (hsq : (B - z.re) * (4 * B + p ^ 2) = z.im ^ 2)

private lemma sqrt_re_gt_of_sq_eq {p : ℝ} (hp : 0 ≤ p) {α w : ℂ}
    (hα : 0 < α.re) (hw_re : 0 ≤ w.re) (hw_sq : w ^ 2 = (p : ℂ) ^ 2 + 4 * α) :
    p < w.re := by
  have hre : w.re ^ 2 - w.im ^ 2 = p ^ 2 + 4 * α.re := by
    have h := congrArg Complex.re hw_sq
    simp only [Complex.add_re, Complex.mul_re, sq, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat] at h
    linarith
  have hlt : p ^ 2 < w.re ^ 2 := by linarith [sq_nonneg w.im]
  by_contra! hle
  have hsq_le : w.re ^ 2 ≤ p ^ 2 := sq_le_sq' (by linarith) hle
  linarith

/-- Strict spectral bound `Re(ν) > ε^γ` for `ε > 0` and `Re(z) > 0`. -/
lemma nuRoot_re_gt_eps_rpow {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ} (hz : 0 < z.re) :
    eps ^ gamma < (nuRoot eps gamma z).re := by
  have hp : 0 ≤ eps ^ gamma := (rpow_pos_of_pos heps gamma).le
  set w := Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * z)
  have hw_sq : w ^ 2 = ((eps ^ gamma : ℝ) : ℂ) ^ 2 + 4 * z := by
    have hsq : (((eps ^ gamma) ^ 2 : ℝ) : ℂ) = ((eps ^ gamma : ℝ) : ℂ) ^ 2 := by
      push_cast; rfl
    dsimp [w]
    rw [hsq, Complex.sq_sqrt]
  have hgt : eps ^ gamma < w.re := sqrt_re_gt_of_sq_eq hp hz (Complex.sqrt_re_nonneg _) hw_sq
  rw [nuRoot_def]
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re]
  change (eps ^ gamma + w.re) / 2 > eps ^ gamma
  linarith

lemma nuRoot_re_pos {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ} (hz : 0 < z.re) :
    0 < (nuRoot eps gamma z).re :=
  lt_trans (rpow_pos_of_pos heps gamma) (nuRoot_re_gt_eps_rpow heps hz)

lemma nuRoot_ne_zero {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ} (hz : 0 < z.re) :
    nuRoot eps gamma z ≠ 0 := by
  intro h
  have hpos := nuRoot_re_pos (eps := eps) (gamma := gamma) heps hz
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

/-- Strict spectral bound `Re(λ) < -ε^γ` for `ε > 0` and `Re(z) > 0`. -/
lemma lambdaRoot_re_lt_neg_eps_rpow {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ} (hz : 0 < z.re) :
    (lambdaRoot eps gamma z).re < -(eps ^ gamma) := by
  have hp : 0 ≤ eps ^ gamma := (rpow_pos_of_pos heps gamma).le
  have h1z : 0 < (1 + z).re := by simp; linarith
  set w := Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + z))
  have hw_sq : w ^ 2 = ((eps ^ gamma : ℝ) : ℂ) ^ 2 + 4 * (1 + z) := by
    have hsq : (((eps ^ gamma) ^ 2 : ℝ) : ℂ) = ((eps ^ gamma : ℝ) : ℂ) ^ 2 := by
      push_cast; rfl
    dsimp [w]
    rw [hsq, Complex.sq_sqrt]
  have hgt : eps ^ gamma < w.re := sqrt_re_gt_of_sq_eq hp h1z (Complex.sqrt_re_nonneg _) hw_sq
  rw [lambdaRoot_def]
  simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re]
  change -(eps ^ gamma + w.re) / 2 < -(eps ^ gamma)
  linarith

lemma lambdaRoot_re_neg {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ} (hz : 0 < z.re) :
    (lambdaRoot eps gamma z).re < 0 :=
  lt_trans (lambdaRoot_re_lt_neg_eps_rpow heps hz)
    (neg_lt_zero.mpr (rpow_pos_of_pos heps gamma))

lemma lambdaRoot_ne_zero {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ} (hz : 0 < z.re) :
    lambdaRoot eps gamma z ≠ 0 := by
  intro h
  have hneg := lambdaRoot_re_neg (eps := eps) (gamma := gamma) heps hz
  rw [h, Complex.zero_re] at hneg
  exact lt_irrefl _ hneg

/-- The companion root `-ε^γ - λ` of `\eqref{eigeqnlambda}` has strictly positive real part. -/
lemma neg_eps_rpow_sub_lambdaRoot_re_pos {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ}
    (hz : 0 < z.re) :
    0 < (-((eps ^ gamma : ℝ) : ℂ) - lambdaRoot eps gamma z).re := by
  have h := lambdaRoot_re_lt_neg_eps_rpow (gamma := gamma) heps hz
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
  linarith

/-- The companion root `ε^γ - ν` of `\eqref{eigeqnnu}` has strictly negative real part. -/
lemma eps_rpow_sub_nuRoot_re_neg {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ} (hz : 0 < z.re) :
    (((eps ^ gamma : ℝ) : ℂ) - nuRoot eps gamma z).re < 0 := by
  have h := nuRoot_re_gt_eps_rpow (gamma := gamma) heps hz
  simp only [Complex.sub_re, Complex.ofReal_re]
  linarith

/-- The shifted difference `ν - λ - 2ε^γ` has strictly positive real part. -/
lemma nuRoot_sub_lambdaRoot_sub_re_pos {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ}
    (hz : 0 < z.re) :
    0 < (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)).re := by
  have hnu := nuRoot_re_gt_eps_rpow (gamma := gamma) heps hz
  have hlam := lambdaRoot_re_lt_neg_eps_rpow (gamma := gamma) heps hz
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  linarith

lemma nuRoot_sub_lambdaRoot_sub_ne_zero {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ}
    (hz : 0 < z.re) :
    nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ) ≠ 0 := by
  intro h
  have hpos := nuRoot_sub_lambdaRoot_sub_re_pos (eps := eps) (gamma := gamma) heps hz
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

lemma nuRoot_sub_lambdaRoot_re_pos {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ} (hz : 0 < z.re) :
    0 < (nuRoot eps gamma z - lambdaRoot eps gamma z).re := by
  have hnu := nuRoot_re_pos (gamma := gamma) heps hz
  have hlam := lambdaRoot_re_neg (gamma := gamma) heps hz
  simp only [Complex.sub_re]
  linarith

lemma nuRoot_sub_lambdaRoot_ne_zero {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ} (hz : 0 < z.re) :
    nuRoot eps gamma z - lambdaRoot eps gamma z ≠ 0 := by
  intro h
  have hpos := nuRoot_sub_lambdaRoot_re_pos (eps := eps) (gamma := gamma) heps hz
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

/-- Conjugate symmetry of `Complex.sqrt` on the open right half-plane `Re w > 0`. -/
lemma sqrt_conj_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    Complex.sqrt (starRingEnd ℂ w) = starRingEnd ℂ (Complex.sqrt w) := by
  set a := Complex.sqrt (starRingEnd ℂ w)
  set b := starRingEnd ℂ (Complex.sqrt w)
  have ha_sq : a ^ 2 = starRingEnd ℂ w := Complex.sq_sqrt _
  have hb_sq : b ^ 2 = starRingEnd ℂ w := by
    calc (starRingEnd ℂ (Complex.sqrt w)) ^ 2
        = starRingEnd ℂ ((Complex.sqrt w) ^ 2) := (map_pow _ _ 2).symm
      _ = starRingEnd ℂ w := by rw [Complex.sq_sqrt]
  have hmul : (a - b) * (a + b) = 0 := by linear_combination ha_sq - hb_sq
  rcases mul_eq_zero.mp hmul with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hw_pos : 0 < (Complex.sqrt w).re := by
      have hre := Complex.sqrt_re_nonneg w
      refine lt_of_le_of_ne hre ?_
      intro h0
      have hsq := congrArg Complex.re (Complex.sq_sqrt w)
      simp only [sq, Complex.mul_re] at hsq
      have him2 : -(Complex.sqrt w).im ^ 2 = w.re := by nlinarith
      linarith [sq_nonneg (Complex.sqrt w).im]
    have ha_re : 0 ≤ a.re := Complex.sqrt_re_nonneg _
    have hb_re : 0 < b.re := by simpa [b] using hw_pos
    have hre0 := congrArg Complex.re hadd
    simp only [Complex.add_re, Complex.zero_re] at hre0
    linarith

/-- Conjugate symmetry `λ(conj z) = conj (λ(z))` when `Re(z) > 0`. -/
lemma lambdaRoot_conj (eps gamma : ℝ) {z : ℂ} (hz : 0 < z.re) :
    lambdaRoot eps gamma (starRingEnd ℂ z) = starRingEnd ℂ (lambdaRoot eps gamma z) := by
  have hw : 0 < ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + z)).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.one_re]
    nlinarith [sq_nonneg (eps ^ gamma)]
  have hconj :
      (((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + starRingEnd ℂ z) =
        starRingEnd ℂ ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + z)) := by
    simp [map_add, map_mul, map_ofNat, Complex.conj_ofReal]
  rw [lambdaRoot_def, lambdaRoot_def, hconj, sqrt_conj_of_re_pos hw]
  simp [map_div₀, map_neg, map_add, map_ofNat, Complex.conj_ofReal]

/-- Conjugate symmetry `ν(conj z) = conj (ν(z))` when `Re(z) > 0`. -/
lemma nuRoot_conj (eps gamma : ℝ) {z : ℂ} (hz : 0 < z.re) :
    nuRoot eps gamma (starRingEnd ℂ z) = starRingEnd ℂ (nuRoot eps gamma z) := by
  have hw : 0 < ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * z).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat]
    nlinarith [sq_nonneg (eps ^ gamma)]
  have hconj :
      (((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * starRingEnd ℂ z =
        starRingEnd ℂ ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * z) := by
    simp [map_add, map_mul, map_ofNat, Complex.conj_ofReal]
  rw [nuRoot_def, nuRoot_def, hconj, sqrt_conj_of_re_pos hw]
  simp [map_div₀, map_add, map_ofNat, Complex.conj_ofReal]

/-- Exact characteristic identity `-λ ν (ν - λ - 2ε^γ) = ν + (ν - λ) z`. -/
lemma neg_lambdaRoot_mul_nuRoot_mul_diff_eq (eps gamma : ℝ) (z : ℂ) :
    -lambdaRoot eps gamma z * nuRoot eps gamma z *
        (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)) =
      nuRoot eps gamma z + (nuRoot eps gamma z - lambdaRoot eps gamma z) * z := by
  set l := lambdaRoot eps gamma z
  set n := nuRoot eps gamma z
  set p : ℂ := ((eps ^ gamma : ℝ) : ℂ)
  have hl : l ^ 2 = -p * l + (1 + z) := by linear_combination lambdaRoot_eq eps gamma z
  have hn : n ^ 2 = p * n + z := by linear_combination nuRoot_eq eps gamma z
  calc -l * n * (n - l - 2 * p)
      = -l * n ^ 2 + l ^ 2 * n + 2 * p * l * n := by ring
    _ = -l * (p * n + z) + (-p * l + (1 + z)) * n + 2 * p * l * n := by rw [hl, hn]
    _ = n + (n - l) * z := by ring

/-- Exact renewal denominator identity `-λ (ν - λ - 2ε^γ) = 1 + ((ν - λ) / ν) z`. -/
lemma neg_lambdaRoot_mul_diff_eq {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ} (hz : 0 < z.re) :
    -lambdaRoot eps gamma z *
        (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)) =
      1 + ((nuRoot eps gamma z - lambdaRoot eps gamma z) / nuRoot eps gamma z) * z := by
  have hn : nuRoot eps gamma z ≠ 0 := nuRoot_ne_zero heps hz
  have hid := neg_lambdaRoot_mul_nuRoot_mul_diff_eq eps gamma z
  apply mul_right_cancel₀ hn
  calc -lambdaRoot eps gamma z *
          (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)) *
          nuRoot eps gamma z
      = -lambdaRoot eps gamma z * nuRoot eps gamma z *
          (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)) := by ring
    _ = nuRoot eps gamma z + (nuRoot eps gamma z - lambdaRoot eps gamma z) * z := hid
    _ = (1 + ((nuRoot eps gamma z - lambdaRoot eps gamma z) / nuRoot eps gamma z) * z) *
          nuRoot eps gamma z := by
        field_simp [hn]

/-- Exact reciprocal identity
`(-λ (ν - λ - 2ε^γ))⁻¹ = (1 + ((ν - λ) / ν) z)⁻¹`. -/
lemma inv_neg_lambdaRoot_mul_diff_eq {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ}
    (hz : 0 < z.re) :
    (-lambdaRoot eps gamma z *
        (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ =
      (1 + ((nuRoot eps gamma z - lambdaRoot eps gamma z) / nuRoot eps gamma z) * z)⁻¹ := by
  rw [neg_lambdaRoot_mul_diff_eq heps hz]

private lemma re_mul_div_nonneg_of_sqrt {p : ℝ} (hp : 0 < p) {z w1 w2 : ℂ} (hz : 0 < z.re)
    (hw1_re : 0 ≤ w1.re) (hw2_re : 0 ≤ w2.re)
    (hw1_sq : w1 ^ 2 = (p : ℂ) ^ 2 + 4 * (1 + z))
    (hw2_sq : w2 ^ 2 = (p : ℂ) ^ 2 + 4 * z) :
    0 ≤ (z * (((p : ℂ) + w1) / ((p : ℂ) + w2))).re := by
  have hw2_gt : p < w2.re := sqrt_re_gt_of_sq_eq hp.le hz hw2_re hw2_sq
  have hw1_gt : p < w1.re :=
    sqrt_re_gt_of_sq_eq hp.le (by simp; linarith) hw1_re hw1_sq
  have hw1_re_pos : 0 < w1.re := lt_trans hp hw1_gt
  have hw2_re_pos : 0 < w2.re := lt_trans hp hw2_gt
  have hw1_sq_re : w1.re ^ 2 - w1.im ^ 2 = p ^ 2 + 4 + 4 * z.re := by
    have h := congrArg Complex.re hw1_sq
    simp only [Complex.add_re, Complex.mul_re, sq, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.one_re] at h
    linarith
  have hw1_sq_im : 2 * w1.re * w1.im = 4 * z.im := by
    have h := congrArg Complex.im hw1_sq
    simp only [Complex.add_im, Complex.mul_im, sq, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.one_im] at h
    linarith
  have hw2_sq_re : w2.re ^ 2 - w2.im ^ 2 = p ^ 2 + 4 * z.re := by
    have h := congrArg Complex.re hw2_sq
    simp only [Complex.add_re, Complex.mul_re, sq, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat] at h
    linarith
  have hw2_sq_im : 2 * w2.re * w2.im = 4 * z.im := by
    have h := congrArg Complex.im hw2_sq
    simp only [Complex.add_im, Complex.mul_im, sq, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat] at h
    linarith
  have hw12_re : w2.re < w1.re := by
    by_contra! hle
    have hsq12 : w1.re ^ 2 ≤ w2.re ^ 2 := sq_le_sq' (by linarith) hle
    have him_eq : w1.re * w1.im = w2.re * w2.im := by linarith
    have him_sq : w1.re ^ 2 * w1.im ^ 2 = w2.re ^ 2 * w2.im ^ 2 := by
      calc w1.re ^ 2 * w1.im ^ 2 = (w1.re * w1.im) ^ 2 := by ring
        _ = (w2.re * w2.im) ^ 2 := by rw [him_eq]
        _ = w2.re ^ 2 * w2.im ^ 2 := by ring
    have hb_le : w2.im ^ 2 ≤ w1.im ^ 2 := by nlinarith [sq_nonneg w2.im, sq_nonneg w1.im]
    linarith
  have hden_pos : 0 < Complex.normSq ((p : ℂ) + w2) := by
    rw [Complex.normSq_pos]
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hnum_nonneg :
      0 ≤ (z * ((p : ℂ) + w1) * starRingEnd ℂ ((p : ℂ) + w2)).re := by
    have him_eq : w1.re * w1.im = w2.re * w2.im := by linarith
    have hw1_im_val : w1.im = 2 * z.im / w1.re := by
      field_simp [hw1_re_pos.ne']; linarith
    have hw2_im_val : w2.im = 2 * z.im / w2.re := by
      field_simp [hw2_re_pos.ne']; linarith
    have hcross : z.im * ((p + w2.re) * w1.im - (p + w1.re) * w2.im) ≤ 0 := by
      rw [hw1_im_val, hw2_im_val]
      have hfact :
          z.im * ((p + w2.re) * (2 * z.im / w1.re) - (p + w1.re) * (2 * z.im / w2.re)) =
            2 * z.im ^ 2 * (p * (w2.re - w1.re) + (w2.re ^ 2 - w1.re ^ 2)) /
              (w1.re * w2.re) := by
        field_simp [hw1_re_pos.ne', hw2_re_pos.ne']
        ring
      rw [hfact]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_pos hw1_re_pos hw2_re_pos).le
      have h1 : p * (w2.re - w1.re) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)
      have h2 : w2.re ^ 2 - w1.re ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg z.im]
    have hre1 : ((p : ℂ) + w1).re = p + w1.re := by simp
    have him1 : ((p : ℂ) + w1).im = w1.im := by simp
    have hre2 : ((p : ℂ) + w2).re = p + w2.re := by simp
    have him2 : ((p : ℂ) + w2).im = w2.im := by simp
    have hprod :
        (z * ((p : ℂ) + w1) * starRingEnd ℂ ((p : ℂ) + w2)).re =
          z.re * ((p + w1.re) * (p + w2.re) + w1.im * w2.im) -
            z.im * ((p + w2.re) * w1.im - (p + w1.re) * w2.im) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        hre1, him1, hre2, him2]
      ring
    have him_prod_nn : 0 ≤ w1.im * w2.im := by
      rw [hw1_im_val, hw2_im_val]
      have : 2 * z.im / w1.re * (2 * z.im / w2.re) = 4 * z.im ^ 2 / (w1.re * w2.re) := by ring
      rw [this]
      exact div_nonneg (by positivity) (mul_pos hw1_re_pos hw2_re_pos).le
    rw [hprod]
    have hterm1 : 0 ≤ z.re * ((p + w1.re) * (p + w2.re) + w1.im * w2.im) :=
      mul_nonneg hz.le (add_nonneg (mul_nonneg (by linarith) (by linarith)) him_prod_nn)
    linarith
  have hdiv_eq :
      (z * (((p : ℂ) + w1) / ((p : ℂ) + w2))).re =
        (z * ((p : ℂ) + w1) * starRingEnd ℂ ((p : ℂ) + w2)).re /
          Complex.normSq ((p : ℂ) + w2) := by
    rw [div_eq_mul_inv, Complex.inv_def]
    have hassoc :
        z * (((p : ℂ) + w1) * (starRingEnd ℂ ((p : ℂ) + w2) *
          (((Complex.normSq ((p : ℂ) + w2))⁻¹ : ℝ) : ℂ))) =
          (z * ((p : ℂ) + w1) * starRingEnd ℂ ((p : ℂ) + w2)) *
            (((Complex.normSq ((p : ℂ) + w2))⁻¹ : ℝ) : ℂ) := by
      ring
    rw [hassoc, Complex.re_mul_ofReal, div_eq_mul_inv]
  rw [hdiv_eq]
  exact div_nonneg hnum_nonneg hden_pos.le

/-- Strict lower bound `1 < ‖-λ (ν - λ - 2ε^γ)‖` for `ε > 0` and `Re(z) > 0`. -/
lemma norm_neg_lambdaRoot_mul_diff_gt_one {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ}
    (hz : 0 < z.re) :
    1 < ‖-lambdaRoot eps gamma z *
      (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ))‖ := by
  set p : ℝ := eps ^ gamma
  have hp : 0 < p := rpow_pos_of_pos heps gamma
  set w1 : ℂ := Complex.sqrt (((p ^ 2 : ℝ) : ℂ) + 4 * (1 + z))
  set w2 : ℂ := Complex.sqrt (((p ^ 2 : ℝ) : ℂ) + 4 * z)
  have hw1_sq : w1 ^ 2 = (p : ℂ) ^ 2 + 4 * (1 + z) := by
    have hsq : (((p ^ 2 : ℝ) : ℂ)) = (p : ℂ) ^ 2 := by push_cast; rfl
    dsimp [w1]
    rw [hsq, Complex.sq_sqrt]
  have hw2_sq : w2 ^ 2 = (p : ℂ) ^ 2 + 4 * z := by
    have hsq : (((p ^ 2 : ℝ) : ℂ)) = (p : ℂ) ^ 2 := by push_cast; rfl
    dsimp [w2]
    rw [hsq, Complex.sq_sqrt]
  have hw2_gt : p < w2.re := sqrt_re_gt_of_sq_eq hp.le hz (Complex.sqrt_re_nonneg _) hw2_sq
  have hden_ne : (p : ℂ) + w2 ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hid :
      -lambdaRoot eps gamma z *
        (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)) =
        1 + z + z * (((p : ℂ) + w1) / ((p : ℂ) + w2)) := by
    have hid_mul :
        -lambdaRoot eps gamma z *
          (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)) *
          ((p : ℂ) + w2) =
          (1 + z) * ((p : ℂ) + w2) + z * ((p : ℂ) + w1) := by
      rw [lambdaRoot_def, nuRoot_def]
      have hp_eq : ((eps ^ gamma : ℝ) : ℂ) = (p : ℂ) := rfl
      have hw1_eq : Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + z)) = w1 := rfl
      have hw2_eq : Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * z) = w2 := rfl
      rw [hp_eq, hw1_eq, hw2_eq]
      have h1 : 4 * (1 + z) = w1 ^ 2 - (p : ℂ) ^ 2 := by linear_combination -hw1_sq
      have h2 : 4 * z = w2 ^ 2 - (p : ℂ) ^ 2 := by linear_combination -hw2_sq
      calc -(-((p : ℂ) + w1) / 2) *
              (((p : ℂ) + w2) / 2 - -((p : ℂ) + w1) / 2 - 2 * (p : ℂ)) * ((p : ℂ) + w2)
          = (((p : ℂ) + w2) * (w1 ^ 2 - (p : ℂ) ^ 2) +
              ((p : ℂ) + w1) * (w2 ^ 2 - (p : ℂ) ^ 2)) / 4 := by ring
        _ = (((p : ℂ) + w2) * (4 * (1 + z)) + ((p : ℂ) + w1) * (4 * z)) / 4 := by
            rw [h1, h2]
        _ = (1 + z) * ((p : ℂ) + w2) + z * ((p : ℂ) + w1) := by ring
    apply mul_right_cancel₀ hden_ne
    rw [hid_mul, add_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hden_ne]
    ring
  have hre_nonneg : 0 ≤ (z * (((p : ℂ) + w1) / ((p : ℂ) + w2))).re :=
    re_mul_div_nonneg_of_sqrt hp hz (Complex.sqrt_re_nonneg _) (Complex.sqrt_re_nonneg _)
      hw1_sq hw2_sq
  have hre_gt_one :
      1 < (-lambdaRoot eps gamma z *
        (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ))).re := by
    rw [hid]
    simp only [Complex.add_re, Complex.one_re]
    linarith
  exact lt_of_lt_of_le hre_gt_one (Complex.re_le_norm _)

/-- Strict contraction bound `‖1 / (-λ (ν - λ - 2ε^γ))‖ < 1` for `ε > 0` and `Re(z) > 0`. -/
lemma norm_inv_neg_lambdaRoot_mul_diff_lt_one {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ}
    (hz : 0 < z.re) :
    ‖(-lambdaRoot eps gamma z *
      (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹‖ < 1 := by
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ (norm_neg_lambdaRoot_mul_diff_gt_one heps hz)

/-- Continuity of `v ↦ lambdaRoot ε γ (freqParam ε μ s ξ v)` on `VelocitySpace d`. -/
lemma continuous_lambdaRoot_freqParam {d : ℕ} {eps gamma mu s : ℝ} (heps : 0 < eps) (hs : 0 < s)
    (xi : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun v : VelocitySpace d ↦ lambdaRoot eps gamma (freqParam eps mu s xi v)) := by
  have harg : ∀ v : VelocitySpace d,
      0 ≤ ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + freqParam eps mu s xi v)).re := by
    intro v
    have hfp := freqParam_re_pos (mu := mu) heps hs xi v
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.one_re]
    nlinarith [sq_nonneg (eps ^ gamma)]
  have hcont_inner : Continuous (fun v : VelocitySpace d ↦
      (((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + freqParam eps mu s xi v)) :=
    continuous_const.add
      (continuous_const.mul (continuous_const.add (continuous_freqParam _ _ _ _)))
  rw [funext fun v ↦ lambdaRoot_def eps gamma (freqParam eps mu s xi v)]
  refine Continuous.div_const (Continuous.neg (continuous_const.add ?_)) _
  refine continuous_iff_continuousAt.mpr fun v ↦ ?_
  exact (Complex.continuousAt_sqrt (Or.inl (harg v))).comp
    (f := fun v : VelocitySpace d ↦
      (((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + freqParam eps mu s xi v))
    hcont_inner.continuousAt

/-- Continuity of `v ↦ nuRoot ε γ (freqParam ε μ s ξ v)` on `VelocitySpace d`. -/
lemma continuous_nuRoot_freqParam {d : ℕ} {eps gamma mu s : ℝ} (heps : 0 < eps) (hs : 0 < s)
    (xi : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun v : VelocitySpace d ↦ nuRoot eps gamma (freqParam eps mu s xi v)) := by
  have harg : ∀ v : VelocitySpace d,
      0 ≤ ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * freqParam eps mu s xi v).re := by
    intro v
    have hfp := freqParam_re_pos (mu := mu) heps hs xi v
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat]
    nlinarith [sq_nonneg (eps ^ gamma)]
  have hcont_inner : Continuous (fun v : VelocitySpace d ↦
      (((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * freqParam eps mu s xi v) :=
    continuous_const.add (continuous_const.mul (continuous_freqParam _ _ _ _))
  rw [funext fun v ↦ nuRoot_def eps gamma (freqParam eps mu s xi v)]
  refine Continuous.div_const (continuous_const.add ?_) _
  refine continuous_iff_continuousAt.mpr fun v ↦ ?_
  exact (Complex.continuousAt_sqrt (Or.inl (harg v))).comp
    (f := fun v : VelocitySpace d ↦
      (((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * freqParam eps mu s xi v)
    hcont_inner.continuousAt

lemma continuous_inv_neg_lambdaRoot_mul_diff {d : ℕ} {eps gamma mu s : ℝ} (heps : 0 < eps)
    (hs : 0 < s) (xi : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun v : VelocitySpace d ↦
      (-lambdaRoot eps gamma (freqParam eps mu s xi v) *
        (nuRoot eps gamma (freqParam eps mu s xi v) -
          lambdaRoot eps gamma (freqParam eps mu s xi v) -
          2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹) := by
  have hcont_l := continuous_lambdaRoot_freqParam (gamma := gamma) (mu := mu) heps hs xi
  have hcont_n := continuous_nuRoot_freqParam (gamma := gamma) (mu := mu) heps hs xi
  refine (hcont_l.neg.mul ((hcont_n.sub hcont_l).sub continuous_const)).inv₀ fun v ↦ ?_
  exact mul_ne_zero (neg_ne_zero.mpr (lambdaRoot_ne_zero heps (freqParam_re_pos heps hs xi v)))
    (nuRoot_sub_lambdaRoot_sub_ne_zero heps (freqParam_re_pos heps hs xi v))

lemma continuous_inv_nuRoot_mul_diff {d : ℕ} {eps gamma mu s : ℝ} (heps : 0 < eps) (hs : 0 < s)
    (xi : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun v : VelocitySpace d ↦
      (nuRoot eps gamma (freqParam eps mu s xi v) *
        (nuRoot eps gamma (freqParam eps mu s xi v) -
          lambdaRoot eps gamma (freqParam eps mu s xi v) -
          2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹) := by
  have hcont_l := continuous_lambdaRoot_freqParam (gamma := gamma) (mu := mu) heps hs xi
  have hcont_n := continuous_nuRoot_freqParam (gamma := gamma) (mu := mu) heps hs xi
  refine (hcont_n.mul ((hcont_n.sub hcont_l).sub continuous_const)).inv₀ fun v ↦ ?_
  exact mul_ne_zero (nuRoot_ne_zero heps (freqParam_re_pos heps hs xi v))
    (nuRoot_sub_lambdaRoot_sub_ne_zero heps (freqParam_re_pos heps hs xi v))

lemma integrable_inv_neg_lambdaRoot_mul_diff {d : ℕ} [NeZero d] {eps gamma mu s : ℝ}
    (heps : 0 < eps) (hs : 0 < s) (xi : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v : VelocitySpace d ↦
      (-lambdaRoot eps gamma (freqParam eps mu s xi v) *
        (nuRoot eps gamma (freqParam eps mu s xi v) -
          lambdaRoot eps gamma (freqParam eps mu s xi v) -
          2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹) (velocityMeasure d) :=
  (continuous_inv_neg_lambdaRoot_mul_diff heps hs xi).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma integrable_inv_nuRoot_mul_diff {d : ℕ} [NeZero d] {eps gamma mu s : ℝ}
    (heps : 0 < eps) (hs : 0 < s) (xi : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v : VelocitySpace d ↦
      (nuRoot eps gamma (freqParam eps mu s xi v) *
        (nuRoot eps gamma (freqParam eps mu s xi v) -
          lambdaRoot eps gamma (freqParam eps mu s xi v) -
          2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹) (velocityMeasure d) :=
  (continuous_inv_nuRoot_mul_diff heps hs xi).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end

end Papers.arxiv_2501_02240
