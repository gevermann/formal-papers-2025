module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Giblin, Alexander Wettig, "Envelopes
   of lines, unfoldings and breaking symmetry", arXiv:2506.16547,
   https://arxiv.org/abs/2506.16547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2506_16547.GeneralEnvelope

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Envelopes of Lines Joining Two Concentric Circles (`TwoCircleEnvelope`)

Formalization of Section 4 (`\S\ref{s:2circles}`) of Giblin and Wettig
(`arXiv:2506.16547`): the one-parameter family of lines joining $(\cos t, \sin t)$ on the unit
circle to $(r\cos mt, r\sin mt)$ on the concentric circle of radius $r > 1$, its explicit
envelope parametrization, escape of the envelope to infinity, cusp counts, and the caustic by
reflexion specialization $m = 2$.

## Source correspondence

* `Wettig-Giblin.tex` (`arXiv:2506.16547`):
  * Equations `\label{eq:F-2circles}`, and Remark `\label{rem:T}`.
  * Proposition `\label{prop:env-infty}` and `\label{eq:env-infty}`.
  * Equations `\label{eq:cusps-2circles}`, Remarks 4.3, and Proposition
    `\label{prop:cusps-2circles}`.
  * Figures `\label{fig:env-infty}`, `\label{fig:2circles1}` and Remark `\label{rem:caustic}`.

## Formalization notes

Repairable Case-1 statement discrepancies in `\label{eq:cusps-2circles}`, Remarks 4.3(2), and
`\label{prop:cusps-2circles}` are documented with counterexamples and sharp repairs in
`Papers/arxiv_2506_16547/README.md`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2506_16547

/-! ### 1. Two-circle line family -/

/-- Coefficient $A(t) = r\sin(mt) - \sin t$ of the two-circle line family. -/
noncomputable def twoCircleA (m r t : ℝ) : ℝ := r * Real.sin (m * t) - Real.sin t

/-- Coefficient $B(t) = -(r\cos(mt) - \cos t)$ of the two-circle line family. -/
noncomputable def twoCircleB (m r t : ℝ) : ℝ := -(r * Real.cos (m * t) - Real.cos t)

/-- Coefficient $C(t) = -r\sin((m - 1)t)$ of the two-circle line family. -/
noncomputable def twoCircleC (m r t : ℝ) : ℝ := -r * Real.sin ((m - 1) * t)

/-- Two-circle line family
$F(t, x, y, r) = x(r\sin mt - \sin t) - y(r\cos mt - \cos t) - r\sin((m - 1)t)$. -/
noncomputable def twoCircleLineFamily (m r t x y : ℝ) : ℝ :=
  lineFamily (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t x y

@[simp] theorem twoCircleA_apply (m r t : ℝ) :
    twoCircleA m r t = r * Real.sin (m * t) - Real.sin t := rfl

@[simp] theorem twoCircleB_apply (m r t : ℝ) :
    twoCircleB m r t = -(r * Real.cos (m * t) - Real.cos t) := rfl

@[simp] theorem twoCircleC_apply (m r t : ℝ) :
    twoCircleC m r t = -r * Real.sin ((m - 1) * t) := rfl

@[simp] theorem twoCircleLineFamily_apply (m r t x y : ℝ) :
    twoCircleLineFamily m r t x y =
      x * (r * Real.sin (m * t) - Real.sin t) - y * (r * Real.cos (m * t) - Real.cos t) -
        r * Real.sin ((m - 1) * t) := by
  simp only [twoCircleLineFamily, lineFamily_apply, twoCircleA_apply, twoCircleB_apply,
    twoCircleC_apply]; ring

/-- The line $F(t, x, y, r) = 0$ passes through $(\cos t, \sin t)$ on the unit circle. -/
theorem twoCircleLineFamily_unitCircle_eq_zero (m r t : ℝ) :
    twoCircleLineFamily m r t (Real.cos t) (Real.sin t) = 0 := by
  rw [twoCircleLineFamily_apply, sub_mul, Real.sin_sub]; ring

/-- The line $F(t, x, y, r) = 0$ passes through $(r\cos mt, r\sin mt)$ on the circle of radius
$r$. -/
theorem twoCircleLineFamily_outerCircle_eq_zero (m r t : ℝ) :
    twoCircleLineFamily m r t (r * Real.cos (m * t)) (r * Real.sin (m * t)) = 0 := by
  rw [twoCircleLineFamily_apply, sub_mul, Real.sin_sub]; ring

/-- Reparametrized line family
$\widetilde{F}(T, x, y, r) = x(r\sin aT - \sin bT) - y(r\cos aT - \cos bT) - r\sin((a - b)T)$
joining $(\cos bT, \sin bT)$ to $(r\cos aT, r\sin aT)$. -/
noncomputable def twoCircleTildeLineFamily (a b r T x y : ℝ) : ℝ :=
  x * (r * Real.sin (a * T) - Real.sin (b * T)) -
    y * (r * Real.cos (a * T) - Real.cos (b * T)) - r * Real.sin ((a - b) * T)

@[simp] theorem twoCircleTildeLineFamily_apply (a b r T x y : ℝ) :
    twoCircleTildeLineFamily a b r T x y =
      x * (r * Real.sin (a * T) - Real.sin (b * T)) -
        y * (r * Real.cos (a * T) - Real.cos (b * T)) - r * Real.sin ((a - b) * T) := rfl

/-- Substituting $t = bT$ with $m = a / b$ ($b \ne 0$) identifies $\widetilde{F}(T, x, y, r)$ with
$F(bT, x, y, r)$. -/
theorem twoCircleTildeLineFamily_eq_twoCircleLineFamily {a b : ℝ} (hb : b ≠ 0) (r T x y : ℝ) :
    twoCircleTildeLineFamily a b r T x y = twoCircleLineFamily (a / b) r (b * T) x y := by
  rw [twoCircleTildeLineFamily_apply, twoCircleLineFamily_apply,
    show a / b * (b * T) = a * T by field_simp,
    show (a / b - 1) * (b * T) = (a - b) * T by field_simp]

/-! ### 2. Explicit envelope parametrization -/

/-- Denominator $r(m + 1)\cos((m - 1)t) - (mr^2 + 1)$ of the two-circle envelope. -/
noncomputable def twoCircleDenom (m r t : ℝ) : ℝ :=
  r * (m + 1) * Real.cos ((m - 1) * t) - (m * r ^ 2 + 1)

/-- Numerator of the $x$-coordinate of the two-circle envelope. -/
noncomputable def twoCircleNumX (m r t : ℝ) : ℝ :=
  r * (Real.cos (m * t) * (r * Real.cos ((m - 1) * t) - 1) +
    m * Real.cos t * (Real.cos ((m - 1) * t) - r))

/-- Numerator of the $y$-coordinate of the two-circle envelope. -/
noncomputable def twoCircleNumY (m r t : ℝ) : ℝ :=
  r * (Real.sin (m * t) * (r * Real.cos ((m - 1) * t) - 1) +
    m * Real.sin t * (Real.cos ((m - 1) * t) - r))

/-- Explicit first coordinate $X(t)$ of the two-circle envelope. -/
noncomputable def twoCircleEnvelopeX (m r t : ℝ) : ℝ := twoCircleNumX m r t / twoCircleDenom m r t

/-- Explicit second coordinate $Y(t)$ of the two-circle envelope. -/
noncomputable def twoCircleEnvelopeY (m r t : ℝ) : ℝ := twoCircleNumY m r t / twoCircleDenom m r t

/-- Explicit parametrization $t \mapsto (X(t), Y(t))$ of the two-circle envelope. -/
noncomputable def twoCircleEnvelope (m r t : ℝ) : ℝ × ℝ :=
  (twoCircleEnvelopeX m r t, twoCircleEnvelopeY m r t)

@[simp] theorem twoCircleDenom_apply (m r t : ℝ) :
    twoCircleDenom m r t = r * (m + 1) * Real.cos ((m - 1) * t) - (m * r ^ 2 + 1) := rfl

@[simp] theorem twoCircleNumX_apply (m r t : ℝ) :
    twoCircleNumX m r t =
      r * (Real.cos (m * t) * (r * Real.cos ((m - 1) * t) - 1) +
        m * Real.cos t * (Real.cos ((m - 1) * t) - r)) := rfl

@[simp] theorem twoCircleNumY_apply (m r t : ℝ) :
    twoCircleNumY m r t =
      r * (Real.sin (m * t) * (r * Real.cos ((m - 1) * t) - 1) +
        m * Real.sin t * (Real.cos ((m - 1) * t) - r)) := rfl

theorem twoCircleEnvelopeX_apply (m r t : ℝ) :
    twoCircleEnvelopeX m r t = twoCircleNumX m r t / twoCircleDenom m r t := rfl

theorem twoCircleEnvelopeY_apply (m r t : ℝ) :
    twoCircleEnvelopeY m r t = twoCircleNumY m r t / twoCircleDenom m r t := rfl

private lemma deriv_twoCircleA (m r : ℝ) :
    deriv (twoCircleA m r) = fun t ↦ r * m * Real.cos (m * t) - Real.cos t := by
  ext t; exact ((((Real.hasDerivAt_sin (m * t)).comp t ((hasDerivAt_id t).const_mul m)).const_mul
    r).sub (Real.hasDerivAt_sin t)).deriv.trans (by ring)
private lemma deriv_twoCircleB (m r : ℝ) :
    deriv (twoCircleB m r) = fun t ↦ r * m * Real.sin (m * t) - Real.sin t := by
  ext t; exact ((((Real.hasDerivAt_cos (m * t)).comp t ((hasDerivAt_id t).const_mul m)).const_mul
    r).sub (Real.hasDerivAt_cos t)).neg.deriv.trans (by ring)
private lemma deriv_twoCircleC (m r : ℝ) :
    deriv (twoCircleC m r) = fun t ↦ -r * (m - 1) * Real.cos ((m - 1) * t) := by
  ext t; exact (((Real.hasDerivAt_sin ((m - 1) * t)).comp t
    ((hasDerivAt_id t).const_mul (m - 1))).const_mul (-r)).deriv.trans (by ring)
private lemma contDiff_twoCircleA (m r : ℝ) : ContDiff ℝ 2 (twoCircleA m r) :=
  (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).sub
    Real.contDiff_sin
private lemma contDiff_twoCircleB (m r : ℝ) : ContDiff ℝ 2 (twoCircleB m r) :=
  ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).sub
    Real.contDiff_cos).neg
private lemma contDiff_twoCircleC (m r : ℝ) : ContDiff ℝ 2 (twoCircleC m r) :=
  contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
private lemma cos_sub_mul_id (m t : ℝ) :
    Real.cos ((m - 1) * t) = Real.cos (m * t) * Real.cos t + Real.sin (m * t) * Real.sin t := by
  rw [sub_mul, one_mul, Real.cos_sub]
private lemma sin_sub_mul_id (m t : ℝ) :
    Real.sin ((m - 1) * t) = Real.sin (m * t) * Real.cos t - Real.cos (m * t) * Real.sin t := by
  rw [sub_mul, one_mul, Real.sin_sub]
private lemma cos_diff_id (m t : ℝ) : Real.cos t =
    Real.cos (m * t) * Real.cos ((m - 1) * t) + Real.sin (m * t) * Real.sin ((m - 1) * t) := by
  rw [← Real.cos_sub]; congr 1; ring
private lemma cos_sum_id (m t : ℝ) : Real.cos (m * t) =
    Real.cos ((m - 1) * t) * Real.cos t - Real.sin ((m - 1) * t) * Real.sin t := by
  rw [← Real.cos_add]; congr 1; ring
private lemma sin_diff_id (m t : ℝ) : Real.sin t =
    Real.sin (m * t) * Real.cos ((m - 1) * t) - Real.cos (m * t) * Real.sin ((m - 1) * t) := by
  rw [← Real.sin_sub]; congr 1; ring
private lemma sin_sum_id (m t : ℝ) : Real.sin (m * t) =
    Real.sin ((m - 1) * t) * Real.cos t + Real.cos ((m - 1) * t) * Real.sin t := by
  rw [← Real.sin_add]; congr 1; ring

/-- The general envelope denominator $AB' - A'B$ for the two-circle line family is the negative
of `twoCircleDenom m r t`. -/
theorem envelopeDenom_twoCircle (m r t : ℝ) :
    envelopeDenom (twoCircleA m r) (twoCircleB m r) t = -twoCircleDenom m r t := by
  rw [envelopeDenom_apply, deriv_twoCircleA, deriv_twoCircleB]
  simp only [twoCircleA_apply, twoCircleB_apply, twoCircleDenom_apply]
  linear_combination r ^ 2 * m * Real.sin_sq_add_cos_sq (m * t) +
    Real.sin_sq_add_cos_sq t + r * (m + 1) * cos_sub_mul_id m t

private lemma twoCircle_numX_general (m r t : ℝ) :
    twoCircleB m r t * deriv (twoCircleC m r) t - deriv (twoCircleB m r) t * twoCircleC m r t =
      -twoCircleNumX m r t := by
  rw [deriv_twoCircleB, deriv_twoCircleC]
  simp only [twoCircleB_apply, twoCircleC_apply, twoCircleNumX_apply]
  linear_combination -r ^ 2 * m * cos_diff_id m t - r * cos_sum_id m t
private lemma twoCircle_numY_general (m r t : ℝ) :
    deriv (twoCircleA m r) t * twoCircleC m r t - twoCircleA m r t * deriv (twoCircleC m r) t =
      -twoCircleNumY m r t := by
  rw [deriv_twoCircleA, deriv_twoCircleC]
  simp only [twoCircleA_apply, twoCircleC_apply, twoCircleNumY_apply]
  linear_combination -r ^ 2 * m * sin_diff_id m t - r * sin_sum_id m t

/-- `envelopeX` of the two-circle line family agrees with `twoCircleEnvelopeX`. -/
theorem envelopeX_twoCircle (m r t : ℝ) :
    envelopeX (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t = twoCircleEnvelopeX m r t := by
  rw [envelopeX_apply, envelopeDenom_twoCircle, twoCircle_numX_general, twoCircleEnvelopeX_apply]
  exact neg_div_neg_eq _ _

/-- `envelopeY` of the two-circle line family agrees with `twoCircleEnvelopeY`. -/
theorem envelopeY_twoCircle (m r t : ℝ) :
    envelopeY (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t = twoCircleEnvelopeY m r t := by
  rw [envelopeY_apply, envelopeDenom_twoCircle, twoCircle_numY_general, twoCircleEnvelopeY_apply]
  exact neg_div_neg_eq _ _

/-- `envelopeCurve` of the two-circle line family agrees with `twoCircleEnvelope`. -/
theorem envelopeCurve_twoCircle (m r t : ℝ) :
    envelopeCurve (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t =
      twoCircleEnvelope m r t :=
  Prod.ext (envelopeX_twoCircle m r t) (envelopeY_twoCircle m r t)

/-- Wherever `twoCircleDenom m r t ≠ 0`, the two-circle line family vanishes on
`twoCircleEnvelope`. -/
theorem twoCircleLineFamily_envelope_eq_zero {m r t : ℝ} (hdenom : twoCircleDenom m r t ≠ 0) :
    twoCircleLineFamily m r t (twoCircleEnvelopeX m r t) (twoCircleEnvelopeY m r t) = 0 := by
  have hd : envelopeDenom (twoCircleA m r) (twoCircleB m r) t ≠ 0 := by
    rw [envelopeDenom_twoCircle]; exact neg_ne_zero.mpr hdenom
  rw [← envelopeX_twoCircle, ← envelopeY_twoCircle]
  exact lineFamily_envelopeCurve_eq_zero hd

/-- Wherever `twoCircleDenom m r t ≠ 0`, the $t$-derivative of the two-circle line family
vanishes on `twoCircleEnvelope`. -/
theorem twoCircleLineFamilyDt_envelope_eq_zero {m r t : ℝ} (hdenom : twoCircleDenom m r t ≠ 0) :
    lineFamilyDt (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t
      (twoCircleEnvelopeX m r t) (twoCircleEnvelopeY m r t) = 0 := by
  have hd : envelopeDenom (twoCircleA m r) (twoCircleB m r) t ≠ 0 := by
    rw [envelopeDenom_twoCircle]; exact neg_ne_zero.mpr hdenom
  rw [← envelopeX_twoCircle, ← envelopeY_twoCircle]
  exact lineFamilyDt_envelopeCurve_eq_zero hd

/-- Radial combination of the two-circle envelope numerators at a zero of `twoCircleDenom`. -/
theorem twoCircleNum_radial_combination_of_denom_eq_zero {m r t : ℝ}
    (hdenom : twoCircleDenom m r t = 0) (hrm : r * (m + 1) ≠ 0) :
    twoCircleNumX m r t * Real.cos t + twoCircleNumY m r t * Real.sin t =
      m ^ 2 * (r ^ 2 - 1) ^ 2 / (m + 1) ^ 2 := by
  have hcos : Real.cos ((m - 1) * t) = (m * r ^ 2 + 1) / (r * (m + 1)) := by
    rw [twoCircleDenom_apply, sub_eq_zero, mul_comm (r * (m + 1))] at hdenom
    exact (eq_div_iff hrm).mpr hdenom
  have hdot :
      twoCircleNumX m r t * Real.cos t + twoCircleNumY m r t * Real.sin t =
        r * (Real.cos ((m - 1) * t) * (r * Real.cos ((m - 1) * t) - 1) +
          m * (Real.cos ((m - 1) * t) - r)) := by
    simp only [twoCircleNumX_apply, twoCircleNumY_apply]
    linear_combination r * m * (Real.cos ((m - 1) * t) - r) * Real.sin_sq_add_cos_sq t -
      r * (r * Real.cos ((m - 1) * t) - 1) * cos_sub_mul_id m t
  have hr : r ≠ 0 := left_ne_zero_of_mul hrm
  have hm1 : m + 1 ≠ 0 := right_ne_zero_of_mul hrm
  rw [hdot, hcos]; field_simp; ring

/-- When $r > 1$ and $m \notin \{-1, 0\}$, the numerators `twoCircleNumX` and `twoCircleNumY`
never vanish simultaneously at a zero of `twoCircleDenom` (lines 293–295). -/
theorem twoCircleNum_not_both_zero_of_denom_eq_zero {m r t : ℝ}
    (hdenom : twoCircleDenom m r t = 0) (hr : 1 < r) (hm0 : m ≠ 0) (hm1 : m ≠ -1) :
    ¬ (twoCircleNumX m r t = 0 ∧ twoCircleNumY m r t = 0) := by
  have hm1' : m + 1 ≠ 0 := fun h ↦ hm1 (by linarith)
  rintro ⟨hx, hy⟩
  have hcomb := twoCircleNum_radial_combination_of_denom_eq_zero hdenom
    (mul_ne_zero (by linarith) hm1')
  rw [hx, hy, zero_mul, zero_mul, add_zero] at hcomb
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hm0) (pow_ne_zero 2 (by nlinarith)))
    (pow_ne_zero 2 hm1') hcomb.symm

/-! ### 3. Counting trigonometric solutions on `[0, 2bπ)` -/

private lemma cos_eq_neg_one_iff_exists (u : ℝ) :
    Real.cos u = -1 ↔ ∃ n : ℤ, u = (n : ℝ) * (2 * Real.pi) + Real.pi := by
  rw [show (Real.cos u = -1) ↔ Real.cos (u - Real.pi) = 1 by
    rw [Real.cos_sub_pi, neg_eq_iff_eq_neg], Real.cos_eq_one_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, by linarith⟩, fun ⟨n, hn⟩ ↦ ⟨n, by linarith⟩⟩
private lemma cos_eq_cos_iff_exists (u θ : ℝ) :
    Real.cos u = Real.cos θ ↔
      ∃ n : ℤ, u = (n : ℝ) * (2 * Real.pi) + θ ∨
        u = (n : ℝ) * (2 * Real.pi) + (2 * Real.pi - θ) := by
  have h1 : Real.cos u = Real.cos θ ↔
      Real.sin ((u + θ) / 2) = 0 ∨ Real.sin ((u - θ) / 2) = 0 := by
    rw [← sub_eq_zero, Real.cos_sub_cos, mul_eq_zero, mul_eq_zero]
    simp only [show (-2 : ℝ) ≠ 0 by norm_num, false_or]
  rw [h1, Real.sin_eq_zero_iff, Real.sin_eq_zero_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨n, hn⟩ ↦ ⟨n - 1, Or.inr (by push_cast; linarith)⟩)
      (fun ⟨n, hn⟩ ↦ ⟨n, Or.inl (by linarith)⟩),
    fun ⟨n, h⟩ ↦ h.elim (fun h1 ↦ Or.inr ⟨n, by linarith⟩)
      (fun h2 ↦ Or.inl ⟨n + 1, by push_cast; linarith⟩)⟩
private lemma shift_Ico_eq_image (N : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 2 * Real.pi) :
    {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) |
        ∃ n : ℤ, u = (n : ℝ) * (2 * Real.pi) + α} =
      (fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi) + α) '' ↑(Finset.range N) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2N : 2 * (N : ℝ) * Real.pi = (N : ℝ) * (2 * Real.pi) := by ring
  ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_image, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨⟨hu0, huN⟩, n, rfl⟩; rw [h2N] at huN
    have hn0 : (0 : ℤ) ≤ n := by
      by_contra hlt; push Not at hlt
      have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    lift n to ℕ using hn0; push_cast at hu0 huN; refine ⟨n, ?_, rfl⟩
    by_contra hge
    have hgeR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_lt hge); nlinarith
  · rintro ⟨k, hk, rfl⟩; rw [h2N]
    have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
    refine ⟨⟨by positivity, by nlinarith⟩, (k : ℤ), by push_cast; ring⟩
private lemma finite_and_ncard_shift_Ico (N : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 2 * Real.pi) :
    {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) |
        ∃ n : ℤ, u = (n : ℝ) * (2 * Real.pi) + α}.Finite ∧
      Set.ncard {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) |
        ∃ n : ℤ, u = (n : ℝ) * (2 * Real.pi) + α} = N := by
  rw [shift_Ico_eq_image N α hα0 hα1, Set.ncard_image_of_injective,
    Set.ncard_coe_finset, Finset.card_range]
  · exact ⟨(Finset.finite_toSet _).image _, rfl⟩
  · intro i j hij
    exact Nat.cast_injective
      (mul_right_cancel₀ (by positivity [Real.pi_pos]) (add_right_cancel hij))
private lemma finite_and_ncard_cos_eq_one_Ico (N : ℕ) :
    {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) | Real.cos u = 1}.Finite ∧
      Set.ncard {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) | Real.cos u = 1} = N := by
  rw [show {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) | Real.cos u = 1} =
      {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) | ∃ n : ℤ, u = (n : ℝ) * (2 * Real.pi) + 0} by
    ext u; simp only [Set.mem_ofPred_eq, Real.cos_eq_one_iff, add_zero, and_congr_right_iff]
    exact fun _ ↦ ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩⟩]
  exact finite_and_ncard_shift_Ico N 0 le_rfl (by positivity [Real.pi_pos])
private lemma finite_and_ncard_cos_eq_neg_one_Ico (N : ℕ) :
    {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) | Real.cos u = -1}.Finite ∧
      Set.ncard {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) | Real.cos u = -1} = N := by
  rw [show {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) | Real.cos u = -1} =
      {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) |
        ∃ n : ℤ, u = (n : ℝ) * (2 * Real.pi) + Real.pi} by
    ext u; simp only [Set.mem_ofPred_eq, cos_eq_neg_one_iff_exists]]
  exact finite_and_ncard_shift_Ico N Real.pi Real.pi_pos.le (by linarith [Real.pi_pos])
private lemma finite_and_ncard_cos_eq_of_lt_lt_Ico (N : ℕ) {c : ℝ} (hc1 : -1 < c) (hc2 : c < 1) :
    {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) | Real.cos u = c}.Finite ∧
      Set.ncard {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) | Real.cos u = c} = 2 * N := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set θ := Real.arccos c
  have hθ0 : 0 < θ := Real.arccos_pos.mpr hc2
  have hθpi : θ < Real.pi := Real.arccos_lt_pi.mpr hc1
  set S₁ : Set ℝ := {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) |
    ∃ n : ℤ, u = (n : ℝ) * (2 * Real.pi) + θ}
  set S₂ : Set ℝ := {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) |
    ∃ n : ℤ, u = (n : ℝ) * (2 * Real.pi) + (2 * Real.pi - θ)}
  have heq : {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) | Real.cos u = c} = S₁ ∪ S₂ := by
    ext u; simp only [S₁, S₂, Set.mem_ofPred_eq, Set.mem_union]
    rw [← Real.cos_arccos hc1.le hc2.le, cos_eq_cos_iff_exists]
    exact ⟨fun ⟨hu, n, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨hu, n, h1⟩) (fun h2 ↦ Or.inr ⟨hu, n, h2⟩),
      fun h ↦ h.elim (fun ⟨hu, n, h1⟩ ↦ ⟨hu, n, Or.inl h1⟩) (fun ⟨hu, n, h2⟩ ↦ ⟨hu, n, Or.inr h2⟩)⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; rintro u ⟨_, n₁, h1⟩ ⟨_, n₂, h2⟩
    set d : ℤ := n₂ + 1 - n₁
    have hdiff : (d : ℝ) * (2 * Real.pi) = 2 * θ := by dsimp [d]; push_cast; linarith
    have hd_pos : (0 : ℤ) < d := by
      by_contra hle; push Not at hle
      have hd0 : (d : ℝ) ≤ 0 := by exact_mod_cast hle
      nlinarith
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    nlinarith
  obtain ⟨hf1, hc1'⟩ := finite_and_ncard_shift_Ico N θ hθ0.le (by linarith)
  obtain ⟨hf2, hc2'⟩ := finite_and_ncard_shift_Ico N (2 * Real.pi - θ) (by linarith) (by linarith)
  rw [heq]; exact ⟨hf1.union hf2, by rw [Set.ncard_union_eq hdisj hf1 hf2, hc1', hc2', two_mul]⟩
private lemma finite_and_ncard_cos_eq_rational {a b : ℤ} (hb : 0 < b) (hab : a ≠ b) (c : ℝ) :
    ({t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
        Real.cos (((a : ℝ) / (b : ℝ) - 1) * t) = c}.Finite ↔
      {u ∈ Set.Ico (0 : ℝ) (2 * ((Int.natAbs (a - b) : ℕ) : ℝ) * Real.pi) |
        Real.cos u = c}.Finite) ∧
    Set.ncard {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
      Real.cos (((a : ℝ) / (b : ℝ) - 1) * t) = c} =
    Set.ncard {u ∈ Set.Ico (0 : ℝ) (2 * ((Int.natAbs (a - b) : ℕ) : ℝ) * Real.pi) |
      Real.cos u = c} := by
  set N : ℕ := Int.natAbs (a - b)
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (sub_ne_zero.mpr hab))
  have hb_real : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  let φ : ℝ → ℝ := fun t ↦ (N : ℝ) / (b : ℝ) * t
  have hφ_inj : Function.Injective φ := mul_right_injective₀ (div_ne_zero hN_real.ne' hb_real.ne')
  have hcos_eq : ∀ t : ℝ, Real.cos (((a : ℝ) / (b : ℝ) - 1) * t) = Real.cos (φ t) := by
    intro t
    have hdiff : (a : ℝ) / (b : ℝ) - 1 = ((a - b : ℤ) : ℝ) / (b : ℝ) := by push_cast; field_simp
    rcases le_or_gt 0 (a - b) with hnonneg | hneg
    · rw [hdiff, Int.cast_inj.mpr (Int.natAbs_of_nonneg hnonneg).symm]; rfl
    · have h2 : (N : ℝ) = -((a - b : ℤ) : ℝ) :=
        (Int.cast_inj.mpr (Int.ofNat_natAbs_of_nonpos hneg.le)).trans (Int.cast_neg _)
      rw [hdiff, show ((a - b : ℤ) : ℝ) = -(N : ℝ) by linarith,
        show -(N : ℝ) / (b : ℝ) * t = -φ t by dsimp [φ]; ring, Real.cos_neg]
  have himg : φ '' {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
      Real.cos (((a : ℝ) / (b : ℝ) - 1) * t) = c} =
      {u ∈ Set.Ico (0 : ℝ) (2 * (N : ℝ) * Real.pi) | Real.cos u = c} := by
    ext u; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨t, ⟨⟨ht0, htb⟩, hct⟩, rfl⟩; rw [hcos_eq] at hct
      refine ⟨⟨mul_nonneg (div_nonneg hN_real.le hb_real.le) ht0, ?_⟩, hct⟩
      calc φ t < (N : ℝ) / (b : ℝ) * (2 * (b : ℝ) * Real.pi) :=
            mul_lt_mul_of_pos_left htb (div_pos hN_real hb_real)
        _ = 2 * (N : ℝ) * Real.pi := by field_simp
    · rintro ⟨⟨hu0, huN⟩, hcu⟩
      have hφu : φ ((b : ℝ) / (N : ℝ) * u) = u := by dsimp [φ]; field_simp
      refine ⟨(b : ℝ) / (N : ℝ) * u, ⟨⟨mul_nonneg (div_nonneg hb_real.le hN_real.le) hu0, ?_⟩,
        by rw [hcos_eq, hφu, hcu]⟩, hφu⟩
      calc (b : ℝ) / (N : ℝ) * u < (b : ℝ) / (N : ℝ) * (2 * (N : ℝ) * Real.pi) :=
            mul_lt_mul_of_pos_left huN (div_pos hb_real hN_real)
        _ = 2 * (b : ℝ) * Real.pi := by field_simp
  rw [← himg]
  exact ⟨(Set.finite_image_iff hφ_inj.injOn).symm, (Set.ncard_image_of_injective _ hφ_inj).symm⟩
private lemma finite_and_ncard_sin_eq_zero_rational {a b : ℤ} (hb : 0 < b) (hab : a ≠ b) :
    {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
        Real.sin (((a : ℝ) / (b : ℝ) - 1) * t) = 0}.Finite ∧
      Set.ncard {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
        Real.sin (((a : ℝ) / (b : ℝ) - 1) * t) = 0} = 2 * Int.natAbs (a - b) := by
  have heq : {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
        Real.sin (((a : ℝ) / (b : ℝ) - 1) * t) = 0} =
      {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
        Real.cos (((a : ℝ) / (b : ℝ) - 1) * t) = 1} ∪
      {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
        Real.cos (((a : ℝ) / (b : ℝ) - 1) * t) = -1} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Real.sin_eq_zero_iff_cos_eq]; tauto
  have hdisj : Disjoint
      {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) | Real.cos (((a : ℝ) / (b : ℝ) - 1) * t) = 1}
      {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
        Real.cos (((a : ℝ) / (b : ℝ) - 1) * t) = -1} := by
    rw [Set.disjoint_left]; rintro t ⟨_, h1⟩ ⟨_, hm1⟩; linarith
  obtain ⟨hfin_iff1, hcard1⟩ := finite_and_ncard_cos_eq_rational hb hab 1
  obtain ⟨hfin_iff2, hcard2⟩ := finite_and_ncard_cos_eq_rational hb hab (-1)
  have hf1 := hfin_iff1.mpr (finite_and_ncard_cos_eq_one_Ico _).1
  have hf2 := hfin_iff2.mpr (finite_and_ncard_cos_eq_neg_one_Ico _).1
  rw [heq]; exact ⟨hf1.union hf2, by rw [Set.ncard_union_eq hdisj hf1 hf2, hcard1, hcard2,
    (finite_and_ncard_cos_eq_one_Ico _).2, (finite_and_ncard_cos_eq_neg_one_Ico _).2, two_mul]⟩

/-! ### 4. Escape of the two-circle envelope to infinity (Proposition 4.2) -/

/-- For $r \ne 0$ and $m \ne -1$, the two-circle envelope denominator vanishes if and only if
$\cos((m - 1)t) = \frac{mr^2 + 1}{r(m + 1)}$. -/
theorem twoCircleDenom_eq_zero_iff_cos_eq {m r t : ℝ} (hr : r ≠ 0) (hm1 : m ≠ -1) :
    twoCircleDenom m r t = 0 ↔ Real.cos ((m - 1) * t) = (m * r ^ 2 + 1) / (r * (m + 1)) := by
  have hm1' : m + 1 ≠ 0 := fun h ↦ hm1 (by linarith)
  rw [twoCircleDenom_apply, sub_eq_zero, eq_div_iff (mul_ne_zero hr hm1'), mul_comm]

private lemma denom_rhs_mem_Icc_iff {m r : ℝ} (hr : 1 < r) (hm_neg1 : m ≠ -1) (hm0 : m ≠ 0) :
    (-1 ≤ (m * r ^ 2 + 1) / (r * (m + 1)) ∧ (m * r ^ 2 + 1) / (r * (m + 1)) ≤ 1) ↔
      |m| < 1 ∧ r ≤ 1 / |m| := by
  have hr0 : 0 < r := by linarith
  have habs_pos : 0 < |m| := abs_pos.mpr hm0
  have hm1' : m + 1 ≠ 0 := fun h ↦ hm_neg1 (by linarith)
  have hdiff1 : 1 - (m * r ^ 2 + 1) / (r * (m + 1)) = (r - 1) * (1 - m * r) / (r * (m + 1)) := by
    field_simp; ring
  have hdiff2 : (m * r ^ 2 + 1) / (r * (m + 1)) - (-1) =
      (r + 1) * (1 + m * r) / (r * (m + 1)) := by field_simp; ring
  rcases lt_or_gt_of_ne hm_neg1 with hm_lt | hm_gt
  · constructor
    · rintro ⟨hlo, hhi⟩
      have hden_neg : r * (m + 1) < 0 := by nlinarith
      have hnum1 : (r - 1) * (1 - m * r) ≤ 0 := by
        by_contra h; push Not at h; linarith [div_neg_of_pos_of_neg h hden_neg]
      have hnum2 : (r + 1) * (1 + m * r) ≤ 0 := by
        by_contra h; push Not at h; linarith [div_neg_of_pos_of_neg h hden_neg]
      nlinarith
    · rintro ⟨hm_abs, _⟩; linarith [(abs_lt.mp hm_abs).1]
  · have hden_pos : 0 < r * (m + 1) := by nlinarith
    constructor
    · rintro ⟨hlo, hhi⟩
      have hnum1 : 0 ≤ (r - 1) * (1 - m * r) := by
        by_contra h; push Not at h; linarith [div_neg_of_neg_of_pos h hden_pos]
      have hnum2 : 0 ≤ (r + 1) * (1 + m * r) := by
        by_contra h; push Not at h; linarith [div_neg_of_neg_of_pos h hden_pos]
      have habs_mr : r * |m| ≤ 1 := by
        rw [← abs_of_pos hr0, ← abs_mul, abs_le]; constructor <;> nlinarith
      exact ⟨by nlinarith, (le_div_iff₀ habs_pos).mpr habs_mr⟩
    · rintro ⟨_, hr_le⟩
      have habs_mr : |r * m| ≤ 1 := by
        rw [abs_mul, abs_of_pos hr0]; exact (le_div_iff₀ habs_pos).mp hr_le
      rw [abs_le] at habs_mr
      have hp1 : 0 ≤ (r - 1) * (1 - m * r) / (r * (m + 1)) := div_nonneg (by nlinarith) hden_pos.le
      have hp2 : 0 ≤ (r + 1) * (1 + m * r) / (r * (m + 1)) := div_nonneg (by nlinarith) hden_pos.le
      constructor <;> linarith

/-- Existence criterion for denominator zeros: for $r > 1$ and $m \notin \{-1, 0\}$,
`twoCircleDenom m r t = 0` has a real solution $t$ if and only if $|m| < 1$ and $r \le 1 / |m|$.
-/
theorem exists_twoCircleDenom_eq_zero_iff {m r : ℝ} (hr : 1 < r)
    (hm_neg1 : m ≠ -1) (hm0 : m ≠ 0) :
    (∃ t, twoCircleDenom m r t = 0) ↔ |m| < 1 ∧ r ≤ 1 / |m| := by
  simp only [twoCircleDenom_eq_zero_iff_cos_eq (by linarith : r ≠ 0) hm_neg1]
  rw [← denom_rhs_mem_Icc_iff hr hm_neg1 hm0]
  refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  refine ⟨Real.arccos ((m * r ^ 2 + 1) / (r * (m + 1))) / (m - 1), ?_⟩
  have hm1 : m - 1 ≠ 0 := by
    intro h; have hm_eq : m = 1 := by linarith
    have : (-1 : ℝ) ≤ (1 * r ^ 2 + 1) / (r * (1 + 1)) ∧
        (1 * r ^ 2 + 1) / (r * (1 + 1)) ≤ 1 := by simpa [hm_eq] using And.intro hlo hhi
    rw [div_le_one (by linarith : 0 < r * (1 + 1))] at this; nlinarith
  rw [mul_div_cancel₀ _ hm1]; exact Real.cos_arccos hlo hhi

private lemma ncard_twoCircleDenom_aux {m r : ℝ} {a b : ℤ}
    (hm : m = (a : ℝ) / (b : ℝ)) (hb : 0 < b) (hr : 1 < r) (hm_abs : |m| < 1) :
    Set.ncard {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) | twoCircleDenom m r t = 0} =
      Set.ncard {u ∈ Set.Ico (0 : ℝ) (2 * ((Int.natAbs (b - a) : ℕ) : ℝ) * Real.pi) |
        Real.cos u = (m * r ^ 2 + 1) / (r * (m + 1))} := by
  have hm_neg1 : m ≠ -1 := fun h ↦ by rw [h, abs_neg, abs_one] at hm_abs; linarith
  have hab : a ≠ b := fun h ↦ by
    rw [hm, h, div_self (Int.cast_ne_zero.mpr hb.ne'), abs_one] at hm_abs; linarith
  have hset : {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) | twoCircleDenom m r t = 0} =
      {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
        Real.cos (((a : ℝ) / (b : ℝ) - 1) * t) = (m * r ^ 2 + 1) / (r * (m + 1))} := by
    ext t; simp only [Set.mem_ofPred_eq]
    rw [twoCircleDenom_eq_zero_iff_cos_eq (by linarith : r ≠ 0) hm_neg1, hm]
  rw [hset, (finite_and_ncard_cos_eq_rational hb hab _).2,
    show Int.natAbs (a - b) = Int.natAbs (b - a) by rw [← Int.natAbs_neg]; congr 1; ring]

/-- Interior count of denominator zeros: when $m = a/b$ ($b > 0$), $|m| < 1$, and
$1 < r < 1 / |m|$, there are $2|b - a|$ solutions of `twoCircleDenom m r t = 0` in $[0, 2b\pi)$. -/
theorem ncard_twoCircleDenom_eq_zero_of_lt {m r : ℝ} {a b : ℤ}
    (hm : m = (a : ℝ) / (b : ℝ)) (hb : 0 < b)
    (hr : 1 < r) (hm0 : m ≠ 0) (hm_abs : |m| < 1) (hr_lt : r < 1 / |m|) :
    Set.ncard {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) | twoCircleDenom m r t = 0} =
      2 * Int.natAbs (b - a) := by
  have hr0 : 0 < r := by linarith
  have hm1' : m + 1 ≠ 0 := by linarith [(abs_lt.mp hm_abs).1]
  have habs_mr : |r * m| < 1 := by
    rw [abs_mul, abs_of_pos hr0]; exact (lt_div_iff₀ (abs_pos.mpr hm0)).mp hr_lt
  rw [abs_lt] at habs_mr
  have hden_pos : 0 < r * (m + 1) := mul_pos hr0 (by linarith [(abs_lt.mp hm_abs).1])
  set c := (m * r ^ 2 + 1) / (r * (m + 1))
  have hc1 : -1 < c := by
    rw [← sub_pos, show c - (-1) = (r + 1) * (1 + m * r) / (r * (m + 1)) by
      dsimp [c]; field_simp; ring]
    exact div_pos (by nlinarith) hden_pos
  have hc2 : c < 1 := by
    rw [← sub_pos, show 1 - c = (r - 1) * (1 - m * r) / (r * (m + 1)) by
      dsimp [c]; field_simp; ring]
    exact div_pos (by nlinarith) hden_pos
  rw [ncard_twoCircleDenom_aux hm hb hr hm_abs,
    (finite_and_ncard_cos_eq_of_lt_lt_Ico _ hc1 hc2).2]

/-- Boundary count of denominator zeros: when $m = a/b$ ($b > 0$), $|m| < 1$, and
$r = 1 / |m|$, there are $|b - a|$ solutions of `twoCircleDenom m r t = 0` in $[0, 2b\pi)$. -/
theorem ncard_twoCircleDenom_eq_zero_of_eq {m r : ℝ} {a b : ℤ}
    (hm : m = (a : ℝ) / (b : ℝ)) (hb : 0 < b)
    (hr : 1 < r) (hm0 : m ≠ 0) (hm_abs : |m| < 1) (hr_eq : r = 1 / |m|) :
    Set.ncard {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) | twoCircleDenom m r t = 0} =
      Int.natAbs (b - a) := by
  have hr0 : 0 < r := by linarith
  have hm1' : m + 1 ≠ 0 := by linarith [(abs_lt.mp hm_abs).1]
  have habs_mr : |m| * r = 1 := by rw [hr_eq, mul_one_div_cancel (abs_pos.mpr hm0).ne']
  rw [ncard_twoCircleDenom_aux hm hb hr hm_abs]
  rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
  · rw [abs_of_neg hm_neg] at habs_mr
    rw [show (m * r ^ 2 + 1) / (r * (m + 1)) = -1 by
      rw [div_eq_iff (mul_ne_zero hr0.ne' hm1')]; linear_combination (r + 1) * (-habs_mr)]
    exact (finite_and_ncard_cos_eq_neg_one_Ico _).2
  · rw [abs_of_pos hm_pos] at habs_mr
    rw [show (m * r ^ 2 + 1) / (r * (m + 1)) = 1 by
      rw [div_eq_iff (mul_ne_zero hr0.ne' hm1')]; linear_combination (r - 1) * habs_mr]
    exact (finite_and_ncard_cos_eq_one_Ico _).2

/-! ### 5. Cusps and higher singularities (Formula, Remark 4.3,
Proposition 4.4) -/

private lemma iteratedDeriv_two_twoCircleA (m r t : ℝ) :
    iteratedDeriv 2 (twoCircleA m r) t = -r * m ^ 2 * Real.sin (m * t) + Real.sin t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_twoCircleA]
  exact ((((Real.hasDerivAt_cos (m * t)).comp t ((hasDerivAt_id t).const_mul m)).const_mul
    (r * m)).sub (Real.hasDerivAt_cos t)).deriv.trans (by ring)
private lemma iteratedDeriv_two_twoCircleB (m r t : ℝ) :
    iteratedDeriv 2 (twoCircleB m r) t = r * m ^ 2 * Real.cos (m * t) - Real.cos t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_twoCircleB]
  exact ((((Real.hasDerivAt_sin (m * t)).comp t ((hasDerivAt_id t).const_mul m)).const_mul
    (r * m)).sub (Real.hasDerivAt_sin t)).deriv.trans (by ring)
private lemma iteratedDeriv_two_twoCircleC (m r t : ℝ) :
    iteratedDeriv 2 (twoCircleC m r) t = r * (m - 1) ^ 2 * Real.sin ((m - 1) * t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_twoCircleC]
  exact (((Real.hasDerivAt_cos ((m - 1) * t)).comp t
    ((hasDerivAt_id t).const_mul (m - 1))).const_mul (-r * (m - 1))).deriv.trans (by ring)

/-- Exact formula for $\partial_{tt} F(t, X(t), Y(t))$ on the two-circle envelope wherever
`twoCircleDenom m r t ≠ 0`, including the $-1 / \mathrm{Denom}$ factor. -/
theorem lineFamilyDtt_twoCircleEnvelope {m r t : ℝ} (hdenom : twoCircleDenom m r t ≠ 0) :
    lineFamilyDtt (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t
        (twoCircleEnvelopeX m r t) (twoCircleEnvelopeY m r t) =
      -(r * m * Real.sin ((m - 1) * t) *
        (m - 2 + r * (m + 1) * Real.cos ((m - 1) * t) + r ^ 2 * (1 - 2 * m))) /
        twoCircleDenom m r t := by
  rw [lineFamilyDtt_apply, iteratedDeriv_two_twoCircleA, iteratedDeriv_two_twoCircleB,
    iteratedDeriv_two_twoCircleC, twoCircleEnvelopeX_apply, twoCircleEnvelopeY_apply]
  rw [show ∀ a b c e z : ℝ, a * (b / twoCircleDenom m r t) + c * (e / twoCircleDenom m r t) + z =
      (a * b + c * e + z * twoCircleDenom m r t) / twoCircleDenom m r t by
    intro a b c e z; field_simp, div_eq_div_iff hdenom hdenom]
  simp only [twoCircleNumX_apply, twoCircleNumY_apply, twoCircleDenom_apply]
  rw [show (-r * m ^ 2 * Real.sin (m * t) + Real.sin t) *
        (r * (Real.cos (m * t) * (r * Real.cos ((m - 1) * t) - 1) +
          m * Real.cos t * (Real.cos ((m - 1) * t) - r))) +
      (r * m ^ 2 * Real.cos (m * t) - Real.cos t) *
        (r * (Real.sin (m * t) * (r * Real.cos ((m - 1) * t) - 1) +
          m * Real.sin t * (Real.cos ((m - 1) * t) - r))) =
    -r * Real.sin ((m - 1) * t) *
      (r * (m ^ 3 + 1) * Real.cos ((m - 1) * t) - (m ^ 3 * r ^ 2 + 1)) by
    linear_combination (r ^ 2 * m ^ 3 * (Real.cos ((m - 1) * t) - r) +
      r * (r * Real.cos ((m - 1) * t) - 1)) * sin_sub_mul_id m t]; ring

/-- Solutions of the extra-cusp factor $m - 2 + r(m + 1)\cos((m - 1)t) + r^2(1 - 2m) = 0$ cannot
coincide with zeros of `twoCircleDenom m r t` when $r > 1$ and $m \ne 1$. -/
theorem twoCircleExtraCusp_denom_ne_zero {m r t : ℝ} (hr : 1 < r) (hm1 : m ≠ 1)
    (hextra : m - 2 + r * (m + 1) * Real.cos ((m - 1) * t) + r ^ 2 * (1 - 2 * m) = 0) :
    twoCircleDenom m r t ≠ 0 := by
  intro hdenom; rw [twoCircleDenom_apply] at hdenom
  rcases mul_eq_zero.mp (by linarith : (m - 1) * (r ^ 2 - 1) = 0) with h1 | h2
  · exact hm1 (sub_eq_zero.mp h1)
  · nlinarith

/-- For $r > 1$ and $m \notin \{0, 1\}$, a general cusp $\sin((m - 1)t) = 0$ coincides with
`twoCircleDenom m r t = 0` for some $t$ if and only if $r = 1 / |m|$. -/
theorem exists_sin_eq_zero_and_twoCircleDenom_eq_zero_iff {m r : ℝ}
    (hr : 1 < r) (hm0 : m ≠ 0) (hm1 : m ≠ 1) :
    (∃ t, Real.sin ((m - 1) * t) = 0 ∧ twoCircleDenom m r t = 0) ↔ r = 1 / |m| := by
  constructor
  · rintro ⟨t, hsin, hdenom⟩
    have hcos_sq : Real.cos ((m - 1) * t) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq ((m - 1) * t); rw [hsin] at this; linarith
    rw [twoCircleDenom_apply] at hdenom
    rcases sq_eq_one_iff.mp hcos_sq with hc1 | hcm1
    · rw [hc1, mul_one] at hdenom
      have hm_eq : m * r = 1 := by
        rcases mul_eq_zero.mp (by linarith : (r - 1) * (1 - m * r) = 0) with h | h <;> linarith
      rw [abs_of_pos (by nlinarith : 0 < m)]; exact eq_one_div_of_mul_eq_one_right hm_eq
    · rw [hcm1, mul_neg_one] at hdenom
      have hm_eq : m * r = -1 := by
        rcases mul_eq_zero.mp (by linarith : (r + 1) * (1 + m * r) = 0) with h | h <;> linarith
      rw [abs_of_neg (by nlinarith : m < 0)]
      exact eq_one_div_of_mul_eq_one_right (by linarith : -m * r = 1)
  · intro hr_eq
    have habs_mr : |m| * r = 1 := by rw [hr_eq, mul_one_div_cancel (abs_pos.mpr hm0).ne']
    rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
    · refine ⟨Real.pi / (m - 1), by rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hm1), Real.sin_pi], ?_⟩
      rw [twoCircleDenom_apply, mul_div_cancel₀ _ (sub_ne_zero.mpr hm1), Real.cos_pi,
        abs_of_neg hm_neg] at *; linear_combination (r + 1) * habs_mr
    · refine ⟨0, by simp, ?_⟩
      rw [twoCircleDenom_apply, mul_zero, Real.cos_zero, abs_of_pos hm_pos] at *
      linear_combination (r - 1) * (-habs_mr)

/-- Characterization of singular parameters of the two-circle envelope where
`twoCircleDenom m r t ≠ 0`. -/
theorem twoCircle_singular_iff {m r t : ℝ} (hdenom : twoCircleDenom m r t ≠ 0)
    (hr : r ≠ 0) (hm0 : m ≠ 0) :
    (deriv (twoCircleEnvelopeX m r) t = 0 ∧ deriv (twoCircleEnvelopeY m r) t = 0) ↔
      Real.sin ((m - 1) * t) = 0 ∨
        m - 2 + r * (m + 1) * Real.cos ((m - 1) * t) + r ^ 2 * (1 - 2 * m) = 0 := by
  have hd : envelopeDenom (twoCircleA m r) (twoCircleB m r) t ≠ 0 := by
    rw [envelopeDenom_twoCircle]; exact neg_ne_zero.mpr hdenom
  rw [← show envelopeX (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) =
      twoCircleEnvelopeX m r from funext (envelopeX_twoCircle m r),
    ← show envelopeY (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) =
      twoCircleEnvelopeY m r from funext (envelopeY_twoCircle m r),
    ← lineFamilyDtt_envelopeCurve_eq_zero_iff (contDiff_twoCircleA m r).contDiffAt
      (contDiff_twoCircleB m r).contDiffAt (contDiff_twoCircleC m r).contDiffAt hd,
    envelopeX_twoCircle, envelopeY_twoCircle,
    lineFamilyDtt_twoCircleEnvelope hdenom, div_eq_zero_iff]
  simp only [mul_eq_zero, neg_eq_zero, hr, hm0, false_or, hdenom, or_false]

private def twoCircleGeneralCuspSet (m r : ℝ) (b : ℤ) : Set ℝ :=
  {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
    twoCircleDenom m r t ≠ 0 ∧ Real.sin ((m - 1) * t) = 0}
private def twoCircleExtraCuspSet (m r : ℝ) (b : ℤ) : Set ℝ :=
  {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
    m - 2 + r * (m + 1) * Real.cos ((m - 1) * t) + r ^ 2 * (1 - 2 * m) = 0}
private lemma finite_and_ncard_generalCuspSet {m r : ℝ} {a b : ℤ}
    (hm : m = (a : ℝ) / (b : ℝ)) (hb : 0 < b) (hab : a ≠ b) (hr : 1 < r) (hm0 : m ≠ 0) :
    (twoCircleGeneralCuspSet m r b).Finite ∧
      Set.ncard (twoCircleGeneralCuspSet m r b) =
        if r = 1 / |m| then Int.natAbs (a - b) else 2 * Int.natAbs (a - b) := by
  refine ⟨(finite_and_ncard_sin_eq_zero_rational hb hab).1.subset (fun t ht ↦ by
    simp only [twoCircleGeneralCuspSet, Set.mem_ofPred_eq, hm] at ht ⊢; exact ⟨ht.1, ht.2.2⟩), ?_⟩
  split_ifs with hr_eq
  · have habs_mr : |m| * r = 1 := by rw [hr_eq, mul_one_div_cancel (abs_pos.mpr hm0).ne']
    rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
    · rw [abs_of_neg hm_neg] at habs_mr
      rw [show twoCircleGeneralCuspSet m r b =
          {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
            Real.cos (((a : ℝ) / (b : ℝ) - 1) * t) = 1} by
        ext t; simp only [twoCircleGeneralCuspSet, Set.mem_ofPred_eq, Real.sin_eq_zero_iff_cos_eq]
        rw [← hm]
        refine ⟨fun ⟨ht, hden, hcos⟩ ↦ ⟨ht, hcos.resolve_right (fun hm1 ↦ hden (by
          rw [twoCircleDenom_apply, hm1, mul_neg_one]; linear_combination (r + 1) * habs_mr))⟩,
          fun ⟨ht, hcos⟩ ↦ ⟨ht, fun h0 ↦ by
            rw [twoCircleDenom_apply, hcos, mul_one] at h0; nlinarith, Or.inl hcos⟩⟩,
        (finite_and_ncard_cos_eq_rational hb hab 1).2, (finite_and_ncard_cos_eq_one_Ico _).2]
    · rw [abs_of_pos hm_pos] at habs_mr
      rw [show twoCircleGeneralCuspSet m r b =
          {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
            Real.cos (((a : ℝ) / (b : ℝ) - 1) * t) = -1} by
        ext t; simp only [twoCircleGeneralCuspSet, Set.mem_ofPred_eq, Real.sin_eq_zero_iff_cos_eq]
        rw [← hm]
        refine ⟨fun ⟨ht, hden, hcos⟩ ↦ ⟨ht, hcos.resolve_left (fun h1 ↦ hden (by
          rw [twoCircleDenom_apply, h1, mul_one]; linear_combination (r - 1) * (-habs_mr)))⟩,
          fun ⟨ht, hcos⟩ ↦ ⟨ht, fun h0 ↦ by
            rw [twoCircleDenom_apply, hcos, mul_neg_one] at h0; nlinarith, Or.inr hcos⟩⟩,
        (finite_and_ncard_cos_eq_rational hb hab (-1)).2, (finite_and_ncard_cos_eq_neg_one_Ico _).2]
  · rw [show twoCircleGeneralCuspSet m r b =
        {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
          Real.sin (((a : ℝ) / (b : ℝ) - 1) * t) = 0} by
      ext t; simp only [twoCircleGeneralCuspSet, Set.mem_ofPred_eq]; rw [← hm]
      refine ⟨fun ⟨ht, _, hsin⟩ ↦ ⟨ht, hsin⟩, fun ⟨ht, hsin⟩ ↦ ⟨ht, fun hden ↦ hr_eq ?_, hsin⟩⟩
      have hm1 : m ≠ 1 := fun h1 ↦ hab (Int.cast_injective
        ((div_eq_one_iff_eq (Int.cast_ne_zero.mpr hb.ne')).mp (hm.symm.trans h1)))
      exact (exists_sin_eq_zero_and_twoCircleDenom_eq_zero_iff hr hm0 hm1).mp ⟨t, hsin, hden⟩,
      (finite_and_ncard_sin_eq_zero_rational hb hab).2]
private lemma extraCusp_eq_cos_iff {m r t : ℝ} (hr : r ≠ 0) (hm_neg1 : m ≠ -1) :
    (m - 2 + r * (m + 1) * Real.cos ((m - 1) * t) + r ^ 2 * (1 - 2 * m) = 0) ↔
      Real.cos ((m - 1) * t) = ((2 * m - 1) * r ^ 2 + (2 - m)) / (r * (m + 1)) := by
  have hm1' : m + 1 ≠ 0 := fun h ↦ hm_neg1 (by linarith)
  rw [eq_div_iff (mul_ne_zero hr hm1')]; constructor <;> intro h <;> linarith
private lemma empty_extraCuspSet_of_one_lt_abs {m r : ℝ} {b : ℤ}
    (hr : 1 < r) (hm_abs : 1 < |m|) : twoCircleExtraCuspSet m r b = ∅ := by
  have hm_neg1 : m ≠ -1 := fun h ↦ by rw [h, abs_neg, abs_one] at hm_abs; linarith
  have hm1' : m + 1 ≠ 0 := fun h ↦ hm_neg1 (by linarith)
  ext t; simp only [twoCircleExtraCuspSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro _ hextra; rw [extraCusp_eq_cos_iff (by linarith : r ≠ 0) hm_neg1] at hextra
  have hle1 : Real.cos ((m - 1) * t) ≤ 1 := Real.cos_le_one _; rw [hextra] at hle1
  have hdiff : 1 - ((2 * m - 1) * r ^ 2 + (2 - m)) / (r * (m + 1)) =
      (r - 1) * ((2 - m) - (2 * m - 1) * r) / (r * (m + 1)) := by field_simp; ring
  rcases lt_abs.mp hm_abs with hm_gt | hm_lt
  · have hlin : 2 * m - 1 < (2 * m - 1) * r := lt_mul_of_one_lt_right (by linarith) hr
    have hnum := mul_neg_of_pos_of_neg (by linarith : 0 < r - 1)
      (by linarith : (2 - m) - (2 * m - 1) * r < 0)
    linarith [div_neg_of_neg_of_pos hnum (by nlinarith : 0 < r * (m + 1))]
  · have hm_lt' : m < -1 := by linarith
    have hlin : 1 - 2 * m < (1 - 2 * m) * r := lt_mul_of_one_lt_right (by linarith) hr
    have hnum := mul_pos (by linarith : 0 < r - 1) (by linarith : 0 < (2 - m) - (2 * m - 1) * r)
    linarith [div_neg_of_pos_of_neg hnum (by nlinarith : r * (m + 1) < 0)]
private lemma extraCuspSet_of_half {m r : ℝ} {a b : ℤ}
    (hm : m = (a : ℝ) / (b : ℝ)) (hb : 0 < b) (hab : a ≠ b) (hr : 1 < r) (hm_half : m = 1 / 2) :
    (twoCircleExtraCuspSet m r b).Finite ∧
      Set.ncard (twoCircleExtraCuspSet m r b) = 2 * Int.natAbs (a - b) ∧
      Disjoint (twoCircleGeneralCuspSet m r b) (twoCircleExtraCuspSet m r b) := by
  have hr0 : 0 < r := by linarith
  have hm_neg1 : m ≠ -1 := by linarith
  have hM : ((2 * m - 1) * r ^ 2 + (2 - m)) / (r * (m + 1)) = 1 / r := by
    rw [hm_half]; field_simp; ring
  have hset : twoCircleExtraCuspSet m r b =
      {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
        Real.cos (((a : ℝ) / (b : ℝ) - 1) * t) = 1 / r} := by
    ext t; simp only [twoCircleExtraCuspSet, Set.mem_ofPred_eq]
    rw [extraCusp_eq_cos_iff hr0.ne' hm_neg1, hM, hm]
  have hdisj : Disjoint (twoCircleGeneralCuspSet m r b) (twoCircleExtraCuspSet m r b) := by
    rw [Set.disjoint_left]; rintro t ⟨_, _, hsin⟩ ⟨_, hextra⟩
    rw [extraCusp_eq_cos_iff hr0.ne' hm_neg1, hM] at hextra
    have hcos_sq : Real.cos ((m - 1) * t) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq ((m - 1) * t); rw [hsin] at this; linarith
    rw [hextra] at hcos_sq; field_simp at hcos_sq; nlinarith
  obtain ⟨hfin_iff, hcard⟩ := finite_and_ncard_cos_eq_rational hb hab (1 / r)
  obtain ⟨hfin0, hcard0⟩ := finite_and_ncard_cos_eq_of_lt_lt_Ico (Int.natAbs (a - b))
    (by linarith [div_pos zero_lt_one hr0]) ((div_lt_one hr0).mpr hr)
  rw [hset] at hdisj ⊢; exact ⟨hfin_iff.mpr hfin0, by rw [hcard, hcard0], hdisj⟩
private lemma extraCusp_M_bounds_of_abs_lt_one {m r : ℝ} (hr : 1 < r)
    (hm_abs : |m| < 1) (hm_half : m ≠ 1 / 2) :
    let M := ((2 * m - 1) * r ^ 2 + (2 - m)) / (r * (m + 1))
    (-1 < M ∧ M < 1 ↔ r < |2 - m| / |2 * m - 1|) ∧
      ((M = 1 ∨ M = -1) ↔ r = |2 - m| / |2 * m - 1|) ∧
      ((M < -1 ∨ 1 < M) ↔ |2 - m| / |2 * m - 1| < r) := by
  intro M
  have hr0 : 0 < r := by linarith
  have hm_bounds := abs_lt.mp hm_abs
  have hm1' : m + 1 ≠ 0 := by linarith
  have hden : 0 < r * (m + 1) := by nlinarith
  have h2m1 : 0 < |2 * m - 1| := abs_pos.mpr (fun h ↦ hm_half (by linarith))
  have h2m : |2 - m| = 2 - m := abs_of_pos (by linarith)
  have hdiff1 : 1 - M = (r - 1) * ((2 - m) - (2 * m - 1) * r) / (r * (m + 1)) := by
    dsimp [M]; field_simp; ring
  have hdiff2 : M - (-1) = (r + 1) * ((2 - m) + (2 * m - 1) * r) / (r * (m + 1)) := by
    dsimp [M]; field_simp; ring
  have hlt1 : M < 1 ↔ (2 * m - 1) * r < 2 - m := by
    rw [← sub_pos, hdiff1, div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left (by linarith)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hgt1 : -1 < M ↔ -(2 - m) < (2 * m - 1) * r := by
    rw [← sub_pos, hdiff2, div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left (by linarith)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have heq1 : M = 1 ↔ (2 * m - 1) * r = 2 - m := by
    rw [show M = 1 ↔ 1 - M = 0 from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      hdiff1, div_eq_zero_iff, mul_eq_zero]
    simp only [show r - 1 ≠ 0 by linarith, hden.ne', or_false, false_or]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have heqm1 : M = -1 ↔ (2 * m - 1) * r = -(2 - m) := by
    rw [show M = -1 ↔ M - (-1) = 0 from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      hdiff2, div_eq_zero_iff, mul_eq_zero]
    simp only [show r + 1 ≠ 0 by linarith, hden.ne', or_false, false_or]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have habs_eq : |r * (2 * m - 1)| = |(2 * m - 1) * r| := by ring_nf
  have hlt_iff : (-1 < M ∧ M < 1) ↔ r < |2 - m| / |2 * m - 1| := by
    rw [lt_div_iff₀ h2m1, h2m, ← abs_of_pos hr0, ← abs_mul, habs_eq, abs_lt, hgt1, hlt1, and_comm]
  have heq_iff : (M = 1 ∨ M = -1) ↔ r = |2 - m| / |2 * m - 1| := by
    rw [eq_div_iff h2m1.ne', h2m, ← abs_of_pos hr0, ← abs_mul, habs_eq,
      abs_eq (by linarith : 0 ≤ 2 - m), heq1, heqm1]
  refine ⟨hlt_iff, heq_iff, ⟨fun hgt ↦ ?_, fun hgt ↦ ?_⟩⟩
  · by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨h1, h2⟩ := hlt_iff.mpr hlt; rcases hgt with h | h <;> linarith
    · rcases heq_iff.mpr heq with h | h <;> rcases hgt with h' | h' <;> linarith
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle.1 with hm1 | hlo
    · linarith [heq_iff.mp (Or.inr hm1.symm)]
    · rcases eq_or_lt_of_le hle.2 with h1 | hhi
      · linarith [heq_iff.mp (Or.inl h1)]
      · linarith [hlt_iff.mp ⟨hlo, hhi⟩]

/-- Unified regular-denominator singular count: for $r > 1$ and $m = a/b \notin \{-1, 0, 1\}$
($b > 0$), the exact number of singular parameters $t \in [0, 2b\pi)$ with
`twoCircleDenom m r t ≠ 0` is:
- $2|a - b|$ when $|m| > 1$, or when $|m| < 1$, $m \ne 1/2$, $r \ge |2 - m| / |2m - 1|$, and
  $r \ne 1 / |m|$;
- $4|a - b|$ when $m = 1/2$ and $r \ne 2$, or when $|m| < 1$, $m \ne 1/2$,
  $1 < r < |2 - m| / |2m - 1|$, and $r \ne 1 / |m|$;
- $3|a - b|$ when $|m| < 1$, $r = 1 / |m|$, and ($m = 1/2$ or $r < |2 - m| / |2m - 1|$);
- $|a - b|$ when $|m| < 1$, $m \ne 1/2$, $r = 1 / |m|$, and $|2 - m| / |2m - 1| \le r$. -/
theorem ncard_twoCircleSingular {m r : ℝ} {a b : ℤ}
    (hm : m = (a : ℝ) / (b : ℝ)) (hb : 0 < b)
    (hr : 1 < r) (hm_neg1 : m ≠ -1) (hm0 : m ≠ 0) (hm1 : m ≠ 1) :
    Set.ncard {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
      twoCircleDenom m r t ≠ 0 ∧
        deriv (twoCircleEnvelopeX m r) t = 0 ∧ deriv (twoCircleEnvelopeY m r) t = 0} =
      (if r = 1 / |m| then Int.natAbs (a - b) else 2 * Int.natAbs (a - b)) +
        (if m = 1 / 2 ∨ (|m| < 1 ∧ r < |2 - m| / |2 * m - 1|) then 2 * Int.natAbs (a - b)
         else 0) := by
  have hr0 : 0 < r := by linarith
  have hab : a ≠ b := fun h ↦ hm1 (by rw [hm, h, div_self (Int.cast_ne_zero.mpr hb.ne')])
  rw [show {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) | twoCircleDenom m r t ≠ 0 ∧
        deriv (twoCircleEnvelopeX m r) t = 0 ∧ deriv (twoCircleEnvelopeY m r) t = 0} =
      twoCircleGeneralCuspSet m r b ∪ twoCircleExtraCuspSet m r b by
    ext t; simp only [twoCircleGeneralCuspSet, twoCircleExtraCuspSet, Set.mem_ofPred_eq,
      Set.mem_union]
    refine ⟨fun ⟨ht, hden, hsing⟩ ↦ ((twoCircle_singular_iff hden hr0.ne' hm0).mp hsing).elim
        (fun hsin ↦ Or.inl ⟨ht, hden, hsin⟩) (fun hextra ↦ Or.inr ⟨ht, hextra⟩),
      fun h ↦ h.elim (fun ⟨ht, hden, hsin⟩ ↦
          ⟨ht, hden, (twoCircle_singular_iff hden hr0.ne' hm0).mpr (Or.inl hsin)⟩)
        (fun ⟨ht, hextra⟩ ↦ have hden := twoCircleExtraCusp_denom_ne_zero hr hm1 hextra;
          ⟨ht, hden, (twoCircle_singular_iff hden hr0.ne' hm0).mpr (Or.inr hextra)⟩)⟩]
  obtain ⟨hfinG, hgen⟩ := finite_and_ncard_generalCuspSet hm hb hab hr hm0
  have habs_ne1 : |m| ≠ 1 := fun h ↦
    (abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h).elim hm1 hm_neg1
  rcases lt_or_gt_of_ne habs_ne1 with hm_abs_lt | hm_abs_gt
  · by_cases hm_half : m = 1 / 2
    · obtain ⟨hfinE, hextra_card, hdisj⟩ := extraCuspSet_of_half hm hb hab hr hm_half
      rw [Set.ncard_union_eq hdisj hfinG hfinE, hgen, hextra_card,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hm_half) h)]
    · have hm_half' : m ≠ 2⁻¹ := by norm_num at hm_half ⊢; exact hm_half
      have hcond_false : ¬ (m = 1 / 2 ∨ (|m| < 1 ∧ r < |2 - m| / |2 * m - 1|)) ↔
          |2 - m| / |2 * m - 1| ≤ r := by simp [hm_half', hm_abs_lt]
      obtain ⟨hlt_iff, heq_iff, hgt_iff⟩ := extraCusp_M_bounds_of_abs_lt_one hr hm_abs_lt hm_half
      set M := ((2 * m - 1) * r ^ 2 + (2 - m)) / (r * (m + 1))
      rcases lt_trichotomy r (|2 - m| / |2 * m - 1|) with hr_lt | hr_eq | hr_gt
      · have hM_lt := hlt_iff.mpr hr_lt
        have hextra_set : twoCircleExtraCuspSet m r b =
            {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
              Real.cos (((a : ℝ) / (b : ℝ) - 1) * t) = M} := by
          ext t; simp only [twoCircleExtraCuspSet, Set.mem_ofPred_eq, and_congr_right_iff]
          intro _; rw [extraCusp_eq_cos_iff hr0.ne' hm_neg1]; dsimp [M]; rw [hm]
        have hdisj : Disjoint (twoCircleGeneralCuspSet m r b) (twoCircleExtraCuspSet m r b) := by
          rw [Set.disjoint_left]; rintro t ⟨_, _, hsin⟩ ⟨_, hextra⟩
          rw [extraCusp_eq_cos_iff hr0.ne' hm_neg1] at hextra
          have hcos_sq : Real.cos ((m - 1) * t) ^ 2 = 1 := by
            have := Real.sin_sq_add_cos_sq ((m - 1) * t); rw [hsin] at this; linarith
          rcases sq_eq_one_iff.mp hcos_sq with h1 | hm1' <;> linarith [hM_lt.1, hM_lt.2]
        obtain ⟨hfin_iff, hcardE⟩ := finite_and_ncard_cos_eq_rational hb hab M
        obtain ⟨hfin0, hcard0⟩ := finite_and_ncard_cos_eq_of_lt_lt_Ico (Int.natAbs (a - b))
          hM_lt.1 hM_lt.2
        rw [Set.ncard_union_eq hdisj hfinG (by rw [hextra_set]; exact hfin_iff.mpr hfin0),
          hgen, hextra_set, hcardE, hcard0,
          ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr ⟨hm_abs_lt, hr_lt⟩) h)]
      · have hsub : twoCircleExtraCuspSet m r b ⊆ twoCircleGeneralCuspSet m r b := by
          rintro t ⟨ht, hextra⟩
          refine ⟨ht, twoCircleExtraCusp_denom_ne_zero hr hm1 hextra, ?_⟩
          rw [extraCusp_eq_cos_iff hr0.ne' hm_neg1] at hextra
          have hcos_sq : Real.cos ((m - 1) * t) ^ 2 = 1 := by
            rcases heq_iff.mpr hr_eq with h1 | hm1'
            · rw [hextra]; dsimp [M] at h1; rw [h1]; norm_num
            · rw [hextra]; dsimp [M] at hm1'; rw [hm1']; norm_num
          have := Real.sin_sq_add_cos_sq ((m - 1) * t); nlinarith
        rw [Set.union_eq_left.mpr hsub, hgen,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (hcond_false.mpr hr_eq.ge)), add_zero]
      · have hemp : twoCircleExtraCuspSet m r b = ∅ := by
          ext t; simp only [twoCircleExtraCuspSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro _ hextra; rw [extraCusp_eq_cos_iff hr0.ne' hm_neg1] at hextra
          rcases hgt_iff.mpr hr_gt with h1 | h2 <;>
            linarith [Real.neg_one_le_cos ((m - 1) * t), Real.cos_le_one ((m - 1) * t)]
        rw [hemp, Set.union_empty, hgen,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (hcond_false.mpr hr_gt.le)), add_zero]
  · have hcond : ¬ (m = 1 / 2 ∨ (|m| < 1 ∧ r < |2 - m| / |2 * m - 1|)) := by
      rintro (hm_half | ⟨hm_lt, _⟩)
      · rw [hm_half] at hm_abs_gt; norm_num at hm_abs_gt
      · linarith
    rw [empty_extraCuspSet_of_one_lt_abs hr hm_abs_gt, Set.union_empty, hgen,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), add_zero]

/-- Source discrepancy counterexample for the missing $-1 / \mathrm{Denom}$ factor in the
second-derivative formula on the two-circle envelope at $(m, r, t) = (2, 3, \pi / 2)$. -/
theorem erratum_eq_cusps_2circles_counterexample :
    twoCircleDenom 2 3 (Real.pi / 2) = -19 ∧
    lineFamilyDtt (twoCircleA 2 3) (twoCircleB 2 3) (twoCircleC 2 3) (Real.pi / 2)
      (twoCircleEnvelopeX 2 3 (Real.pi / 2)) (twoCircleEnvelopeY 2 3 (Real.pi / 2)) =
        -162 / 19 ∧
    lineFamilyDtt (twoCircleA 2 3) (twoCircleB 2 3) (twoCircleC 2 3) (Real.pi / 2)
      (twoCircleEnvelopeX 2 3 (Real.pi / 2)) (twoCircleEnvelopeY 2 3 (Real.pi / 2)) ≠
      3 * 2 * Real.sin ((2 - 1) * (Real.pi / 2)) *
        (2 - 2 + 3 * (2 + 1) * Real.cos ((2 - 1) * (Real.pi / 2)) + 3 ^ 2 * (1 - 2 * 2)) := by
  have hden : twoCircleDenom 2 3 (Real.pi / 2) = -19 := by
    rw [twoCircleDenom_apply, show (2 - 1 : ℝ) * (Real.pi / 2) = Real.pi / 2 by ring,
      Real.cos_pi_div_two]
    norm_num
  have hdtt :
      lineFamilyDtt (twoCircleA 2 3) (twoCircleB 2 3) (twoCircleC 2 3) (Real.pi / 2)
        (twoCircleEnvelopeX 2 3 (Real.pi / 2)) (twoCircleEnvelopeY 2 3 (Real.pi / 2)) =
          -162 / 19 := by
    rw [lineFamilyDtt_twoCircleEnvelope (by rw [hden]; norm_num), hden,
      show (2 - 1 : ℝ) * (Real.pi / 2) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  refine ⟨hden, hdtt, ?_⟩
  rw [hdtt, show (2 - 1 : ℝ) * (Real.pi / 2) = Real.pi / 2 by ring,
    Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num

/-- Source discrepancy counterexample for the reversed inequality in the $m = 1/2$
escape-to-infinity criterion: for $r = 3 \ge 2$ the denominator never vanishes, while for
$r = 3/2 \in (1, 2)$ it vanishes for some $t$. -/
theorem erratum_remark_4_3_2_counterexample :
    ((2 : ℝ) ≤ 3 ∧ ∀ t : ℝ, twoCircleDenom (1 / 2) 3 t ≠ 0) ∧
    ((1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2 ∧ ∃ t : ℝ, twoCircleDenom (1 / 2) (3 / 2) t = 0) := by
  refine ⟨⟨by norm_num, fun t ht ↦ ?_⟩, by norm_num, by norm_num, ?_⟩
  · have h := (exists_twoCircleDenom_eq_zero_iff (m := 1 / 2) (r := 3)
      (by norm_num) (by norm_num) (by norm_num)).mp ⟨t, ht⟩
    norm_num at h
  · exact (exists_twoCircleDenom_eq_zero_iff (m := 1 / 2) (r := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Source discrepancy counterexample for the boundary case $r = 1 / |m|$ of the finite
singular-parameter count: $|a - b|$ general cusps escape to infinity (`twoCircleDenom = 0`),
leaving $|a - b|$ finite general cusps instead of $2|a - b|$, illustrated for
$(a, b, r) = (-2, 3, 3/2)$ (count $5$) and $(a, b, r) = (2, 3, 3/2)$ (count $3$). -/
theorem erratum_prop_cusps_2circles_counterexample :
    (Set.ncard {t ∈ Set.Ico (0 : ℝ) (2 * ((3 : ℤ) : ℝ) * Real.pi) |
        twoCircleDenom (-2 / 3) (3 / 2) t ≠ 0 ∧
          deriv (twoCircleEnvelopeX (-2 / 3) (3 / 2)) t = 0 ∧
          deriv (twoCircleEnvelopeY (-2 / 3) (3 / 2)) t = 0} = 5 ∧
      twoCircleDenom (-2 / 3) (3 / 2) (3 * Real.pi / 5) = 0 ∧
      Real.sin (((-2 / 3 : ℝ) - 1) * (3 * Real.pi / 5)) = 0) ∧
    (Set.ncard {t ∈ Set.Ico (0 : ℝ) (2 * ((3 : ℤ) : ℝ) * Real.pi) |
        twoCircleDenom (2 / 3) (3 / 2) t ≠ 0 ∧
          deriv (twoCircleEnvelopeX (2 / 3) (3 / 2)) t = 0 ∧
          deriv (twoCircleEnvelopeY (2 / 3) (3 / 2)) t = 0} = 3 ∧
      twoCircleDenom (2 / 3) (3 / 2) 0 = 0 ∧
      Real.sin (((2 / 3 : ℝ) - 1) * 0) = 0) := by
  have h1 := ncard_twoCircleSingular (m := -2 / 3) (r := 3 / 2) (a := -2) (b := 3)
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ncard_twoCircleSingular (m := 2 / 3) (r := 3 / 2) (a := 2) (b := 3)
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have harg : ((-2 / 3 : ℝ) - 1) * (3 * Real.pi / 5) = -Real.pi := by ring
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [h1]; norm_num
  · rw [twoCircleDenom_apply, harg, Real.cos_neg, Real.cos_pi]; norm_num
  · rw [harg, Real.sin_neg, Real.sin_pi, neg_zero]
  · rw [h2]; norm_num
  · rw [twoCircleDenom_apply, mul_zero, Real.cos_zero]; norm_num
  · simp

/-- Behavior of the two-circle envelope for $m = 1 / 2$ and $r > 1$: the denominator vanishes for
some $t$ if and only if $r \le 2$, the number of finite singular parameters on $[0, 4\pi)$ is $3$
when $r = 2$ and $4$ otherwise, and at $r = 2$ the general cusp parameter $t = 0$ escapes to
infinity. -/
theorem twoCircle_half_remark {r : ℝ} (hr : 1 < r) :
    ((∃ t, twoCircleDenom (1 / 2) r t = 0) ↔ r ≤ 2) ∧
    Set.ncard {t ∈ Set.Ico (0 : ℝ) (2 * ((2 : ℤ) : ℝ) * Real.pi) |
      twoCircleDenom (1 / 2) r t ≠ 0 ∧
        deriv (twoCircleEnvelopeX (1 / 2) r) t = 0 ∧
        deriv (twoCircleEnvelopeY (1 / 2) r) t = 0} = (if r = 2 then 3 else 4) ∧
    (twoCircleDenom (1 / 2) 2 0 = 0 ∧ Real.sin (((1 / 2 : ℝ) - 1) * 0) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [exists_twoCircleDenom_eq_zero_iff hr (by norm_num) (by norm_num)]
    norm_num
  · rw [ncard_twoCircleSingular (a := 1) (b := 2)
      (by norm_num) (by decide) hr (by norm_num) (by norm_num) (by norm_num)]
    norm_num
    split_ifs <;> norm_num
  · rw [twoCircleDenom_apply, mul_zero, Real.cos_zero]; norm_num
  · simp

/-- Concrete parameter counts for the two-circle envelope examples with $m = -2/3$, $m = -4/3$,
and $m = 3/4$. -/
theorem twoCircle_figures_examples :
    (∀ t : ℝ, twoCircleDenom (-2 / 3) 2 t ≠ 0) ∧
    Set.ncard {t ∈ Set.Ico (0 : ℝ) (2 * ((3 : ℤ) : ℝ) * Real.pi) |
      twoCircleDenom (-2 / 3) (5 / 4) t = 0} = 10 ∧
    Set.ncard {t ∈ Set.Ico (0 : ℝ) (2 * ((3 : ℤ) : ℝ) * Real.pi) |
      twoCircleDenom (-2 / 3) (11 / 10) t ≠ 0 ∧
        deriv (twoCircleEnvelopeX (-2 / 3) (11 / 10)) t = 0 ∧
        deriv (twoCircleEnvelopeY (-2 / 3) (11 / 10)) t = 0} = 20 ∧
    Set.ncard {t ∈ Set.Ico (0 : ℝ) (2 * ((3 : ℤ) : ℝ) * Real.pi) |
      twoCircleDenom (-4 / 3) (7 / 2) t ≠ 0 ∧
        deriv (twoCircleEnvelopeX (-4 / 3) (7 / 2)) t = 0 ∧
        deriv (twoCircleEnvelopeY (-4 / 3) (7 / 2)) t = 0} = 14 ∧
    Set.ncard {t ∈ Set.Ico (0 : ℝ) (2 * ((4 : ℤ) : ℝ) * Real.pi) |
      twoCircleDenom (3 / 4) 2 t ≠ 0 ∧
        deriv (twoCircleEnvelopeX (3 / 4) 2) t = 0 ∧
        deriv (twoCircleEnvelopeY (3 / 4) 2) t = 0} = 4 ∧
    Set.ncard {t ∈ Set.Ico (0 : ℝ) (2 * ((4 : ℤ) : ℝ) * Real.pi) |
      twoCircleDenom (3 / 4) (5 / 2) t ≠ 0 ∧
        deriv (twoCircleEnvelopeX (3 / 4) (5 / 2)) t = 0 ∧
        deriv (twoCircleEnvelopeY (3 / 4) (5 / 2)) t = 0} = 2 := by
  refine ⟨fun t ht ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (exists_twoCircleDenom_eq_zero_iff (m := -2 / 3) (r := 2)
      (by norm_num) (by norm_num) (by norm_num)).mp ⟨t, ht⟩
    norm_num at h
  · rw [ncard_twoCircleDenom_eq_zero_of_lt (a := -2) (b := 3)
      (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [ncard_twoCircleSingular (a := -2) (b := 3)
      (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [ncard_twoCircleSingular (a := -4) (b := 3)
      (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [ncard_twoCircleSingular (a := 3) (b := 4)
      (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [ncard_twoCircleSingular (a := 3) (b := 4)
      (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-! ### 6. Caustic by reflexion specialization -/

/-- Equation of the ray from $(r, 0)$ reflected in the unit circle at $(\cos t, \sin t)$. -/
noncomputable def causticReflectedLineFamily (r t x y : ℝ) : ℝ :=
  Real.sin t * (2 * r * Real.cos t - 1) * x + (Real.cos t - r * Real.cos (2 * t)) * y -
    r * Real.sin t

@[simp] theorem causticReflectedLineFamily_apply (r t x y : ℝ) :
    causticReflectedLineFamily r t x y =
      Real.sin t * (2 * r * Real.cos t - 1) * x + (Real.cos t - r * Real.cos (2 * t)) * y -
        r * Real.sin t := rfl

/-- The reflected-ray family coincides with the two-circle line family for $m = 2$ and every
$r, t \in \mathbb{R}$ (including $0 < r < 1$). -/
theorem causticReflectedLineFamily_eq_twoCircleLineFamily (r t x y : ℝ) :
    causticReflectedLineFamily r t x y = twoCircleLineFamily 2 r t x y := by
  rw [causticReflectedLineFamily_apply, twoCircleLineFamily_apply, Real.sin_two_mul,
    show (2 - 1) * t = t by ring]; ring

/-- The reflected ray passes through $(\cos t, \sin t)$ on the unit circle for all $r, t \in
\mathbb{R}$. -/
theorem causticReflectedLineFamily_unitCircle_eq_zero (r t : ℝ) :
    causticReflectedLineFamily r t (Real.cos t) (Real.sin t) = 0 := by
  rw [causticReflectedLineFamily_eq_twoCircleLineFamily]
  exact twoCircleLineFamily_unitCircle_eq_zero 2 r t

/-- The reflected ray passes through $(r\cos 2t, r\sin 2t)$ for all $r, t \in \mathbb{R}$. -/
theorem causticReflectedLineFamily_outerCircle_eq_zero (r t : ℝ) :
    causticReflectedLineFamily r t (r * Real.cos (2 * t)) (r * Real.sin (2 * t)) = 0 := by
  rw [causticReflectedLineFamily_eq_twoCircleLineFamily]
  exact twoCircleLineFamily_outerCircle_eq_zero 2 r t

/-- Law of reflection and triangle congruence for the caustic ray from $C = (r, 0)$ reflected at
$P = (\cos t, \sin t)$ on the unit circle toward $Q = (r\cos 2t, r\sin 2t)$: the incident and
reflected displacement vectors from $P$ have equal radial components, opposite tangential
components, equal lengths, and $Q$ lies on the circle of radius $|r|$. -/
theorem caustic_law_of_reflection (r t : ℝ) :
    let ux := r - Real.cos t
    let uy := -Real.sin t
    let vx := r * Real.cos (2 * t) - Real.cos t
    let vy := r * Real.sin (2 * t) - Real.sin t
    ux * Real.cos t + uy * Real.sin t = vx * Real.cos t + vy * Real.sin t ∧
    ux * (-Real.sin t) + uy * Real.cos t = -(vx * (-Real.sin t) + vy * Real.cos t) ∧
    ux ^ 2 + uy ^ 2 = vx ^ 2 + vy ^ 2 ∧
    (r * Real.cos (2 * t)) ^ 2 + (r * Real.sin (2 * t)) ^ 2 = r ^ 2 := by
  dsimp only
  have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hsc2 : Real.sin (2 * t) ^ 2 + Real.cos (2 * t) ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * t)
  have hc2 : Real.cos (2 * t) = Real.cos t ^ 2 - Real.sin t ^ 2 := Real.cos_two_mul' t
  have hs2 : Real.sin (2 * t) = 2 * Real.sin t * Real.cos t := Real.sin_two_mul t
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc2, hs2]; linear_combination -r * Real.cos t * hsc
  · rw [hc2, hs2]; linear_combination r * Real.sin t * hsc
  · rw [hc2, hs2]
    linear_combination
      -(r ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) + r ^ 2 - 2 * r * Real.cos t) * hsc
  · linear_combination r ^ 2 * hsc2

/-- Scaling duality $(m, r) \leftrightarrow (1/m, 1/r)$ for the two-circle line family, relating
$m = 2$ and $m = 1/2$ via the rescaled parameter $mt$ and coordinates $(x/r, y/r)$. -/
theorem twoCircleLineFamily_inv_scaling {m r : ℝ} (hm : m ≠ 0) (hr : r ≠ 0) (t x y : ℝ) :
    twoCircleLineFamily (1 / m) (1 / r) (m * t) (x / r) (y / r) =
      -(1 / r ^ 2) * twoCircleLineFamily m r t x y := by
  rw [twoCircleLineFamily_apply, twoCircleLineFamily_apply,
    show 1 / m * (m * t) = t by field_simp,
    show (1 / m - 1) * (m * t) = -((m - 1) * t) by field_simp; ring,
    Real.sin_neg]
  field_simp
  ring

end Papers.arxiv_2506_16547
