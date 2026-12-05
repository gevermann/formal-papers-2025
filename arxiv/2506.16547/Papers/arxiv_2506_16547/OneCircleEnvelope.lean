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

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2506_16547.GeneralEnvelope

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Envelopes of Chords on One Circle (`OneCircleEnvelope`)

Formalization of Section 2 (`\label{s:1circle}`, Theorem 2.1(i) and tangency/cusp
characterizations of Theorem 2.1(ii)) of Giblin and Wettig (`arXiv:2506.16547`): the envelope of
chords joining $(\cos t, \sin t)$ to $(\cos mt, \sin mt)$ on the unit circle for a rational slope
$m = a/b \notin \{-1, 0, 1\}$ in lowest terms ($b > 0$), including its smooth parametrization
across removable singularities, its minimal period $2b\pi$, the exact count $|a - b|$ of
tangencies with the unit circle, and the characterization of cusps. See
`Papers.arxiv_2506_16547.OneCircleSelfCrossings` for the cusp count, $A_2$ cusp simplicity
(Remark 2.2), and self-crossing count (Theorem 2.1(iii)).

## Main declarations

* `Papers.arxiv_2506_16547.oneCircleLineFamily`: chord equation
  $x(\sin mt - \sin t) - y(\cos mt - \cos t) - \sin((m-1)t) = 0$.
* `Papers.arxiv_2506_16547.oneCircleEnvelopeX`, `oneCircleEnvelopeY`, `oneCircleEnvelope`:
  the smooth envelope parametrization
  $(X(t), Y(t)) = \frac{1}{m+1}(m\cos t + \cos mt,\, m\sin t + \sin mt)$.
* `Papers.arxiv_2506_16547.oneCircleEnvelope_periodic`,
  `Papers.arxiv_2506_16547.oneCircleEnvelope_eq_initial_iff`,
  `Papers.arxiv_2506_16547.oneCircleEnvelope_minimal_period`: closure at $t = 2b\pi$ and
  minimal period $2b\pi$ (Theorem 2.1(i)).
* `Papers.arxiv_2506_16547.oneCircleEnvelope_norm_sq_eq_one_iff`,
  `Papers.arxiv_2506_16547.oneCircleEnvelope_tangency_orthogonal`,
  `Papers.arxiv_2506_16547.oneCircleTangencyTimes_ncard`,
  `Papers.arxiv_2506_16547.oneCircleTangencyPoints_ncard`: tangency with the unit circle
  whenever $(m-1)t \in 2\pi\mathbb{Z}$, orthogonality of velocity to the radial vector, and
  $|a - b|$ tangencies on $[0, 2b\pi)$ (Theorem 2.1(ii), first part).
* `Papers.arxiv_2506_16547.oneCircleEnvelope_deriv_eq_zero_iff`: characterization of cusps by
  $(m-1)t \in (2\mathbb{Z} + 1)\pi$ (Theorem 2.1(ii), second part).

## Source correspondence

* `Wettig-Giblin.tex` (`arXiv:2506.16547`):
  * Equation `\label{eq:F1circle}`: `oneCircleLineFamily`.
  * Equation `\label{eq:xy}`: `oneCircleEnvelopeX`, `oneCircleEnvelopeY`, `oneCircleEnvelope`.
  * Theorem `\label{th}`(i): `oneCircleEnvelope_periodic`, `oneCircleEnvelope_eq_initial_iff`,
    `oneCircleEnvelope_ne_initial_on_Ioo`, `oneCircleEnvelope_minimal_period`.
  * Theorem `\label{th}`(ii) & `\S2.1`–`\S2.2`: `oneCircleEnvelope_norm_sq_eq_one_iff`,
    `oneCircleEnvelope_tangency_regular`, `oneCircleEnvelope_tangency_orthogonal`,
    `oneCircleTangencyTimes_ncard`, `oneCircleTangencyPoints_ncard`,
    `oneCircleEnvelope_deriv_eq_zero_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_16547

/-! ### 1. Chord family and smooth envelope parametrization (`eq:F1circle`, `eq:xy`) -/

/-- Coefficient $A(t) = \sin(mt) - \sin t$ in the one-circle chord equation. -/
noncomputable def oneCircleA (m t : ℝ) : ℝ :=
  Real.sin (m * t) - Real.sin t

/-- Coefficient $B(t) = -(\cos(mt) - \cos t)$ in the one-circle chord equation. -/
noncomputable def oneCircleB (m t : ℝ) : ℝ :=
  -(Real.cos (m * t) - Real.cos t)

/-- Coefficient $C(t) = -\sin((m - 1)t)$ in the one-circle chord equation. -/
noncomputable def oneCircleC (m t : ℝ) : ℝ :=
  -Real.sin ((m - 1) * t)

/-- Equation $F(t, x, y) = x(\sin mt - \sin t) - y(\cos mt - \cos t) - \sin((m - 1)t)$ of the
chord joining $(\cos t, \sin t)$ and $(\cos mt, \sin mt)$. -/
noncomputable def oneCircleLineFamily (m t x y : ℝ) : ℝ :=
  lineFamily (oneCircleA m) (oneCircleB m) (oneCircleC m) t x y

/-- First coordinate $X(t) = \frac{1}{m + 1}(m\cos t + \cos mt)$ of the one-circle envelope. -/
noncomputable def oneCircleEnvelopeX (m t : ℝ) : ℝ :=
  (m * Real.cos t + Real.cos (m * t)) / (m + 1)

/-- Second coordinate $Y(t) = \frac{1}{m + 1}(m\sin t + \sin mt)$ of the one-circle envelope. -/
noncomputable def oneCircleEnvelopeY (m t : ℝ) : ℝ :=
  (m * Real.sin t + Real.sin (m * t)) / (m + 1)

/-- Smooth parametrization $t \mapsto (X(t), Y(t))$ of the one-circle envelope. -/
noncomputable def oneCircleEnvelope (m t : ℝ) : ℝ × ℝ :=
  (oneCircleEnvelopeX m t, oneCircleEnvelopeY m t)

@[simp]
theorem oneCircleA_apply (m t : ℝ) :
    oneCircleA m t = Real.sin (m * t) - Real.sin t := rfl

@[simp]
theorem oneCircleB_apply (m t : ℝ) :
    oneCircleB m t = -(Real.cos (m * t) - Real.cos t) := rfl

@[simp]
theorem oneCircleC_apply (m t : ℝ) :
    oneCircleC m t = -Real.sin ((m - 1) * t) := rfl

theorem oneCircleLineFamily_apply (m t x y : ℝ) :
    oneCircleLineFamily m t x y =
      (Real.sin (m * t) - Real.sin t) * x - (Real.cos (m * t) - Real.cos t) * y -
        Real.sin ((m - 1) * t) := by
  simp only [oneCircleLineFamily, lineFamily_apply, oneCircleA, oneCircleB, oneCircleC]
  ring

theorem oneCircleEnvelopeX_apply (m t : ℝ) :
    oneCircleEnvelopeX m t = (m * Real.cos t + Real.cos (m * t)) / (m + 1) := rfl

theorem oneCircleEnvelopeY_apply (m t : ℝ) :
    oneCircleEnvelopeY m t = (m * Real.sin t + Real.sin (m * t)) / (m + 1) := rfl

theorem oneCircleEnvelope_apply (m t : ℝ) :
    oneCircleEnvelope m t = (oneCircleEnvelopeX m t, oneCircleEnvelopeY m t) := rfl

/-- The chord at parameter $t$ passes through $(\cos t, \sin t)$. -/
theorem oneCircleLineFamily_unit_left (m t : ℝ) :
    oneCircleLineFamily m t (Real.cos t) (Real.sin t) = 0 := by
  rw [oneCircleLineFamily_apply]
  have hsub : (m - 1) * t = m * t - t := by ring
  rw [hsub, Real.sin_sub]
  ring

/-- The chord at parameter $t$ passes through $(\cos mt, \sin mt)$. -/
theorem oneCircleLineFamily_unit_right (m t : ℝ) :
    oneCircleLineFamily m t (Real.cos (m * t)) (Real.sin (m * t)) = 0 := by
  rw [oneCircleLineFamily_apply]
  have hsub : (m - 1) * t = m * t - t := by ring
  rw [hsub, Real.sin_sub]
  ring

/-! ### 2. Derivatives and removable singularities (`\S2.1`, `\S3`) -/

private lemma hasDerivAt_oneCircleA (m t : ℝ) :
    HasDerivAt (oneCircleA m) (m * Real.cos (m * t) - Real.cos t) t := by
  unfold oneCircleA
  have h1 : HasDerivAt (fun u ↦ Real.sin (m * u)) (Real.cos (m * t) * m) t :=
    (Real.hasDerivAt_sin (m * t)).comp t (hasDerivAt_const_mul m)
  convert h1.sub (Real.hasDerivAt_sin t) using 1
  ring

private lemma hasDerivAt_oneCircleB (m t : ℝ) :
    HasDerivAt (oneCircleB m) (m * Real.sin (m * t) - Real.sin t) t := by
  unfold oneCircleB
  have h1 : HasDerivAt (fun u ↦ Real.cos (m * u)) (-Real.sin (m * t) * m) t :=
    (Real.hasDerivAt_cos (m * t)).comp t (hasDerivAt_const_mul m)
  convert (h1.sub (Real.hasDerivAt_cos t)).neg using 1
  ring

private lemma hasDerivAt_oneCircleC (m t : ℝ) :
    HasDerivAt (oneCircleC m) (-(m - 1) * Real.cos ((m - 1) * t)) t := by
  unfold oneCircleC
  have h1 : HasDerivAt (fun u ↦ Real.sin ((m - 1) * u))
      (Real.cos ((m - 1) * t) * (m - 1)) t :=
    (Real.hasDerivAt_sin ((m - 1) * t)).comp t (hasDerivAt_const_mul (m - 1))
  convert h1.neg using 1
  ring

private lemma deriv_oneCircleA (m t : ℝ) :
    deriv (oneCircleA m) t = m * Real.cos (m * t) - Real.cos t :=
  (hasDerivAt_oneCircleA m t).deriv

private lemma deriv_oneCircleB (m t : ℝ) :
    deriv (oneCircleB m) t = m * Real.sin (m * t) - Real.sin t :=
  (hasDerivAt_oneCircleB m t).deriv

private lemma deriv_oneCircleC (m t : ℝ) :
    deriv (oneCircleC m) t = -(m - 1) * Real.cos ((m - 1) * t) :=
  (hasDerivAt_oneCircleC m t).deriv

private lemma cos_sub_trig (m t : ℝ) :
    Real.cos ((m - 1) * t) =
      Real.cos (m * t) * Real.cos t + Real.sin (m * t) * Real.sin t := by
  have h : (m - 1) * t = m * t - t := by ring
  rw [h, Real.cos_sub]

private lemma sin_sub_trig (m t : ℝ) :
    Real.sin ((m - 1) * t) =
      Real.sin (m * t) * Real.cos t - Real.cos (m * t) * Real.sin t := by
  have h : (m - 1) * t = m * t - t := by ring
  rw [h, Real.sin_sub]

/-- Discriminant determinant $AB' - A'B = (m + 1)(1 - \cos((m - 1)t))$ for the one-circle chord
family. -/
theorem envelopeDenom_oneCircle (m t : ℝ) :
    envelopeDenom (oneCircleA m) (oneCircleB m) t =
      (m + 1) * (1 - Real.cos ((m - 1) * t)) := by
  rw [envelopeDenom_apply, deriv_oneCircleA, deriv_oneCircleB, cos_sub_trig]
  simp only [oneCircleA, oneCircleB]
  have hs1' : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := eq_sub_of_add_eq (Real.sin_sq_add_cos_sq t)
  have hs2' : Real.sin (m * t) ^ 2 = 1 - Real.cos (m * t) ^ 2 :=
    eq_sub_of_add_eq (Real.sin_sq_add_cos_sq (m * t))
  ring_nf
  rw [hs1', hs2']
  ring

/-- Away from $(m - 1)t \in 2\pi\mathbb{Z}$, the general envelope formula agrees with the smooth
parametrization `(oneCircleEnvelopeX m t, oneCircleEnvelopeY m t)`. -/
theorem envelopeCurve_oneCircle_eq {m t : ℝ} (hm : m + 1 ≠ 0)
    (hcos : 1 - Real.cos ((m - 1) * t) ≠ 0) :
    envelopeCurve (oneCircleA m) (oneCircleB m) (oneCircleC m) t =
      oneCircleEnvelope m t := by
  have hden : envelopeDenom (oneCircleA m) (oneCircleB m) t ≠ 0 := by
    rw [envelopeDenom_oneCircle]
    exact mul_ne_zero hm hcos
  have hs1' : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := eq_sub_of_add_eq (Real.sin_sq_add_cos_sq t)
  have hs2' : Real.sin (m * t) ^ 2 = 1 - Real.cos (m * t) ^ 2 :=
    eq_sub_of_add_eq (Real.sin_sq_add_cos_sq (m * t))
  ext
  · simp only [envelopeCurve_apply, envelopeX_apply, deriv_oneCircleB,
      deriv_oneCircleC, oneCircleEnvelope, oneCircleEnvelopeX_apply, oneCircleB, oneCircleC]
    rw [div_eq_div_iff hden hm, envelopeDenom_oneCircle, cos_sub_trig, sin_sub_trig]
    ring_nf
    rw [hs1', hs2']
    ring
  · simp only [envelopeCurve_apply, envelopeY_apply, deriv_oneCircleA,
      deriv_oneCircleC, oneCircleEnvelope, oneCircleEnvelopeY_apply, oneCircleA, oneCircleC]
    rw [div_eq_div_iff hden hm, envelopeDenom_oneCircle, cos_sub_trig, sin_sub_trig]
    ring_nf
    rw [hs1', hs2']
    ring

/-- The smooth envelope parametrization satisfies $F(t, X(t), Y(t)) = 0$ for all $t \in \mathbb{R}$,
including across the removable singularities $(m - 1)t \in 2\pi\mathbb{Z}$. -/
theorem oneCircleLineFamily_envelope_eq_zero {m : ℝ} (hm : m + 1 ≠ 0) (t : ℝ) :
    oneCircleLineFamily m t (oneCircleEnvelopeX m t) (oneCircleEnvelopeY m t) = 0 := by
  rw [oneCircleLineFamily_apply, oneCircleEnvelopeX_apply, oneCircleEnvelopeY_apply,
    sin_sub_trig]
  field_simp [hm]
  ring_nf

/-- The smooth envelope parametrization satisfies $\partial_t F(t, X(t), Y(t)) = 0$ for all
$t \in \mathbb{R}$. -/
theorem oneCircleLineFamilyDt_envelope_eq_zero {m : ℝ} (hm : m + 1 ≠ 0) (t : ℝ) :
    lineFamilyDt (oneCircleA m) (oneCircleB m) (oneCircleC m) t
      (oneCircleEnvelopeX m t) (oneCircleEnvelopeY m t) = 0 := by
  rw [lineFamilyDt_apply, deriv_oneCircleA, deriv_oneCircleB, deriv_oneCircleC,
    oneCircleEnvelopeX_apply, oneCircleEnvelopeY_apply, cos_sub_trig]
  have hs1' : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := eq_sub_of_add_eq (Real.sin_sq_add_cos_sq t)
  have hs2' : Real.sin (m * t) ^ 2 = 1 - Real.cos (m * t) ^ 2 :=
    eq_sub_of_add_eq (Real.sin_sq_add_cos_sq (m * t))
  field_simp [hm]
  ring_nf
  rw [hs1', hs2']
  ring

/-! ### 3. Periodicity and closure at `t = 2bπ` (`Theorem 2.1(i)`) -/

/-- For $m = a/b$ with $b > 0$, the one-circle envelope is periodic with period $2b\pi$. -/
theorem oneCircleEnvelope_periodic (a : ℤ) {b : ℕ} (hb : 0 < b) (t : ℝ) :
    oneCircleEnvelope ((a : ℝ) / b) (t + 2 * b * Real.pi) =
      oneCircleEnvelope ((a : ℝ) / b) t := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have h1 : t + 2 * b * Real.pi = t + (b : ℤ) * (2 * Real.pi) := by
    push_cast
    ring
  simp only [oneCircleEnvelope, oneCircleEnvelopeX_apply, oneCircleEnvelopeY_apply]
  rw [h1]
  have h2 : ((a : ℝ) / b) * (t + (b : ℤ) * (2 * Real.pi)) =
      ((a : ℝ) / b) * t + (a : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp [hb0]
  rw [h2, Real.cos_add_int_mul_two_pi (((a : ℝ) / b) * t) a,
    Real.sin_add_int_mul_two_pi (((a : ℝ) / b) * t) a,
    Real.cos_add_int_mul_two_pi t (b : ℤ),
    Real.sin_add_int_mul_two_pi t (b : ℤ)]

/-- For $m = a/b \notin \{-1, 0, 1\}$ in lowest terms ($b > 0$),
$(X(t), Y(t)) = (X(0), Y(0)) = (1, 0)$ if and only if $t = 2b\pi k$ for some $k \in \mathbb{Z}$. -/
theorem oneCircleEnvelope_eq_initial_iff {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hcop : Nat.Coprime a.natAbs b) (ha0 : a ≠ 0) (hab : a ≠ b) (haneg : a ≠ -(b : ℤ)) (t : ℝ) :
    oneCircleEnvelope ((a : ℝ) / b) t = oneCircleEnvelope ((a : ℝ) / b) 0 ↔
      ∃ k : ℤ, t = 2 * b * Real.pi * k := by
  set m : ℝ := (a : ℝ) / b
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hm0 : m ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr ha0) hb0
  have hm1 : m ≠ 1 := by
    intro h
    apply hab
    have : (a : ℝ) = (b : ℝ) := (div_eq_one_iff_eq hb0).mp h
    exact Int.cast_inj.mp this
  have hmn1 : m + 1 ≠ 0 := by
    intro h
    apply haneg
    have h' : (a : ℝ) = -(b : ℝ) := by
      have h1 := (div_eq_iff hb0).mp (eq_neg_of_add_eq_zero_left h)
      linarith
    exact Int.cast_inj.mp (by simpa using h')
  have hinit : oneCircleEnvelope m 0 = (1, 0) := by
    simp only [oneCircleEnvelope, oneCircleEnvelopeX_apply, oneCircleEnvelopeY_apply,
      mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero]
    exact Prod.ext (div_self hmn1) (zero_div _)
  rw [hinit]
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := Prod.mk.inj h
    simp only [oneCircleEnvelopeX_apply, oneCircleEnvelopeY_apply] at hx hy
    have hx' : m * Real.cos t + Real.cos (m * t) = m + 1 := by
      have := (div_eq_iff hmn1).mp hx
      linarith
    have hy' : m * Real.sin t + Real.sin (m * t) = 0 := (div_eq_zero_iff.mp hy).resolve_right hmn1
    have hsq : (m * Real.cos t + Real.cos (m * t)) ^ 2 +
        (m * Real.sin t + Real.sin (m * t)) ^ 2 = (m + 1) ^ 2 := by
      rw [hx', hy']
      ring
    have hcos_sub : Real.cos ((m - 1) * t) = 1 := by
      rw [cos_sub_trig]
      have hs1 := Real.sin_sq_add_cos_sq t
      have hs2 := Real.sin_sq_add_cos_sq (m * t)
      have hmul :
          2 * m * (Real.cos (m * t) * Real.cos t + Real.sin (m * t) * Real.sin t - 1) = 0 := by
        linear_combination hsq - m ^ 2 * hs1 - hs2
      have hfac := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hm0)
      linarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hcos_sub
    have hsin_sub : Real.sin ((m - 1) * t) = 0 := by
      rw [← hn]
      simpa using Real.sin_add_int_mul_two_pi 0 n
    have hcos_eq : Real.cos (m * t) = Real.cos t := by
      have hc := cos_sub_trig m t
      have hs := sin_sub_trig m t
      rw [hcos_sub] at hc
      rw [hsin_sub] at hs
      have hs1' : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := eq_sub_of_add_eq (Real.sin_sq_add_cos_sq t)
      have hrel1 : Real.cos (m * t) * Real.cos t + Real.sin (m * t) * Real.sin t = 1 := by linarith
      have hrel2 : Real.sin (m * t) * Real.cos t - Real.cos (m * t) * Real.sin t = 0 := by linarith
      have hcomb : (Real.cos (m * t) * Real.cos t + Real.sin (m * t) * Real.sin t) * Real.cos t -
          (Real.sin (m * t) * Real.cos t - Real.cos (m * t) * Real.sin t) * Real.sin t =
          1 * Real.cos t - 0 * Real.sin t := by
        rw [hrel1, hrel2]
      ring_nf at hcomb ⊢
      rw [hs1'] at hcomb
      linarith
    have hcost : Real.cos t = 1 := by
      rw [hcos_eq] at hx'
      apply mul_left_cancel₀ hmn1
      linarith
    obtain ⟨k₁, hk₁⟩ := (Real.cos_eq_one_iff _).mp hcost
    have hcosmt : Real.cos (m * t) = 1 := by rw [hcos_eq, hcost]
    obtain ⟨k₂, hk₂⟩ := (Real.cos_eq_one_iff _).mp hcosmt
    have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hrel : a * k₁ = (b : ℤ) * k₂ := by
      have hr : (a : ℝ) * (k₁ : ℝ) = (b : ℝ) * (k₂ : ℝ) := by
        apply mul_right_cancel₀ hpi
        have hm_eq : m * t = (k₂ : ℝ) * (2 * Real.pi) := hk₂.symm
        rw [← hk₁] at hm_eq
        dsimp [m] at hm_eq
        rw [div_mul_eq_mul_div, div_eq_iff hb0] at hm_eq
        linarith
      have hr' : ((a * k₁ : ℤ) : ℝ) = (((b : ℤ) * k₂ : ℤ) : ℝ) := by
        rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast]
        exact hr
      exact Int.cast_inj.mp hr'
    have hdvd_nat : b ∣ a.natAbs * k₁.natAbs := by
      rw [← Int.natAbs_mul, hrel, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_right _ _
    obtain ⟨q, hq⟩ := hcop.symm.dvd_of_dvd_mul_left hdvd_nat
    have hk₁_dvd : (b : ℤ) ∣ k₁ := by
      rcases Int.natAbs_eq k₁ with hpos | hneg
      · refine ⟨(q : ℤ), ?_⟩
        rw [hpos, hq, Nat.cast_mul]
      · refine ⟨-(q : ℤ), ?_⟩
        have hq' : (k₁.natAbs : ℤ) = (b : ℤ) * (q : ℤ) := by exact_mod_cast hq
        linarith
    obtain ⟨k, hk⟩ := hk₁_dvd
    refine ⟨k, ?_⟩
    rw [← hk₁, hk, Int.cast_mul, Int.cast_natCast]
    ring
  · rintro ⟨k, rfl⟩
    have h1' : 2 * (b : ℝ) * Real.pi * (k : ℝ) = ((b : ℤ) * k : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    simp only [oneCircleEnvelope, oneCircleEnvelopeX_apply, oneCircleEnvelopeY_apply]
    rw [h1']
    have h2 : m * (((b : ℤ) * k : ℤ) * (2 * Real.pi)) = ((a : ℤ) * k : ℤ) * (2 * Real.pi) := by
      push_cast
      dsimp [m]
      field_simp [hb0]
    have hsin0 : ∀ z : ℤ, Real.sin ((z : ℝ) * (2 * Real.pi)) = 0 := fun z ↦ by
      simpa using Real.sin_add_int_mul_two_pi 0 z
    rw [h2, Real.cos_int_mul_two_pi, Real.cos_int_mul_two_pi, hsin0, hsin0,
      mul_one, mul_zero, add_zero, div_self hmn1, zero_div]

/-- On the open interval $(0, 2b\pi)$, the envelope never returns to its starting point
$(X(0), Y(0))$. -/
theorem oneCircleEnvelope_ne_initial_on_Ioo {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hcop : Nat.Coprime a.natAbs b) (ha0 : a ≠ 0) (hab : a ≠ b) (haneg : a ≠ -(b : ℤ))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * b * Real.pi)) :
    oneCircleEnvelope ((a : ℝ) / b) t ≠ oneCircleEnvelope ((a : ℝ) / b) 0 := by
  intro heq
  obtain ⟨k, hk⟩ := (oneCircleEnvelope_eq_initial_iff hb hcop ha0 hab haneg t).mp heq
  have hpos : 0 < 2 * (b : ℝ) * Real.pi := by positivity [Real.pi_pos]
  rw [hk] at ht
  have hk0 : (0 : ℝ) < (k : ℝ) := by nlinarith [ht.1]
  have hk1 : (k : ℝ) < 1 := by nlinarith [ht.2]
  have hk0' : (0 : ℤ) < k := by exact_mod_cast hk0
  have hk1' : k < 1 := by exact_mod_cast hk1
  omega

/-- For $m = a/b \notin \{-1, 0, 1\}$ in lowest terms ($b > 0$), $2b\pi$ is the smallest positive
period of the one-circle envelope. -/
theorem oneCircleEnvelope_minimal_period {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hcop : Nat.Coprime a.natAbs b) (ha0 : a ≠ 0) (hab : a ≠ b) (haneg : a ≠ -(b : ℤ))
    {T : ℝ} (hT : 0 < T)
    (hper : ∀ t : ℝ, oneCircleEnvelope ((a : ℝ) / b) (t + T) =
      oneCircleEnvelope ((a : ℝ) / b) t) :
    2 * (b : ℝ) * Real.pi ≤ T := by
  have h0 : oneCircleEnvelope ((a : ℝ) / b) T = oneCircleEnvelope ((a : ℝ) / b) 0 := by
    simpa using hper 0
  obtain ⟨k, hk⟩ := (oneCircleEnvelope_eq_initial_iff hb hcop ha0 hab haneg T).mp h0
  have hpos : 0 < 2 * (b : ℝ) * Real.pi := by positivity [Real.pi_pos]
  have hk0 : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk1 : (1 : ℤ) ≤ k := Int.cast_pos.mp hk0
  have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  nlinarith

/-! ### 4. Derivatives of `(X, Y)`, tangencies with the circle, and cusps (`Theorem 2.1(ii)`) -/

private lemma hasDerivAt_oneCircleEnvelopeX (m t : ℝ) :
    HasDerivAt (oneCircleEnvelopeX m) (-(m / (m + 1)) * (Real.sin t + Real.sin (m * t))) t := by
  unfold oneCircleEnvelopeX
  have h1 : HasDerivAt (fun u ↦ Real.sin (m * u)) (Real.cos (m * t) * m) t :=
    (Real.hasDerivAt_sin (m * t)).comp t (hasDerivAt_const_mul m)
  convert (((Real.hasDerivAt_cos t).const_mul m).add (by
    have h1' : HasDerivAt (fun u ↦ Real.cos (m * u)) (-Real.sin (m * t) * m) t :=
      (Real.hasDerivAt_cos (m * t)).comp t (hasDerivAt_const_mul m)
    exact h1')).div_const (m + 1) using 1
  ring

private lemma hasDerivAt_oneCircleEnvelopeY (m t : ℝ) :
    HasDerivAt (oneCircleEnvelopeY m) ((m / (m + 1)) * (Real.cos t + Real.cos (m * t))) t := by
  unfold oneCircleEnvelopeY
  have h1 : HasDerivAt (fun u ↦ Real.sin (m * u)) (Real.cos (m * t) * m) t :=
    (Real.hasDerivAt_sin (m * t)).comp t (hasDerivAt_const_mul m)
  convert (((Real.hasDerivAt_sin t).const_mul m).add h1).div_const (m + 1) using 1
  ring

theorem deriv_oneCircleEnvelopeX (m t : ℝ) :
    deriv (oneCircleEnvelopeX m) t = -(m / (m + 1)) * (Real.sin t + Real.sin (m * t)) :=
  (hasDerivAt_oneCircleEnvelopeX m t).deriv

theorem deriv_oneCircleEnvelopeY (m t : ℝ) :
    deriv (oneCircleEnvelopeY m) t = (m / (m + 1)) * (Real.cos t + Real.cos (m * t)) :=
  (hasDerivAt_oneCircleEnvelopeY m t).deriv

/-- For $m \ne 0$ and $m + 1 \ne 0$, $(X(t), Y(t))$ lies on the unit circle
$X(t)^2 + Y(t)^2 = 1$ if and only if $(m - 1)t = 2n\pi$ for some $n \in \mathbb{Z}$. -/
theorem oneCircleEnvelope_norm_sq_eq_one_iff {m : ℝ} (hm0 : m ≠ 0) (hmn1 : m + 1 ≠ 0) (t : ℝ) :
    oneCircleEnvelopeX m t ^ 2 + oneCircleEnvelopeY m t ^ 2 = 1 ↔
      ∃ n : ℤ, (m - 1) * t = 2 * n * Real.pi := by
  simp only [oneCircleEnvelopeX_apply, oneCircleEnvelopeY_apply]
  have hsq : (m + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hmn1
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq hsq]
  have hc := cos_sub_trig m t
  have hs1 := Real.sin_sq_add_cos_sq t
  have hs2 := Real.sin_sq_add_cos_sq (m * t)
  have hid : (m * Real.cos t + Real.cos (m * t)) ^ 2 +
      (m * Real.sin t + Real.sin (m * t)) ^ 2 - (m + 1) ^ 2 =
      2 * m * (Real.cos ((m - 1) * t) - 1) := by
    rw [hc]
    linear_combination m ^ 2 * hs1 + hs2
  constructor
  · intro h
    have hmul : 2 * m * (Real.cos ((m - 1) * t) - 1) = 0 := by linarith
    have hcos1 : Real.cos ((m - 1) * t) = 1 := by
      have := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hm0)
      linarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hcos1
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    have hcos1 : Real.cos ((m - 1) * t) = 1 := by
      have : (m - 1) * t = (n : ℝ) * (2 * Real.pi) := by linarith
      rw [this, Real.cos_int_mul_two_pi]
    rw [hcos1, sub_self, mul_zero, sub_eq_zero] at hid
    exact hid

/-- At any tangency parameter $(m - 1)t = 2n\pi$, the envelope passes through $(\cos t, \sin t)$
and has non-vanishing velocity $(-\frac{2m}{m+1}\sin t, \frac{2m}{m+1}\cos t)$. -/
theorem oneCircleEnvelope_tangency_regular {m : ℝ} (hm0 : m ≠ 0) (hmn1 : m + 1 ≠ 0) {t : ℝ}
    {n : ℤ} (hn : (m - 1) * t = 2 * n * Real.pi) :
    oneCircleEnvelope m t = (Real.cos t, Real.sin t) ∧
      (deriv (oneCircleEnvelopeX m) t ≠ 0 ∨ deriv (oneCircleEnvelopeY m) t ≠ 0) := by
  have hmt : m * t = t + (n : ℝ) * (2 * Real.pi) := by linarith
  have hcos : Real.cos (m * t) = Real.cos t := by rw [hmt, Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin (m * t) = Real.sin t := by rw [hmt, Real.sin_add_int_mul_two_pi]
  refine ⟨?_, ?_⟩
  · ext
    · simp only [oneCircleEnvelope, oneCircleEnvelopeX_apply]
      rw [hcos]
      have : m * Real.cos t + Real.cos t = (m + 1) * Real.cos t := by ring
      rw [this, mul_div_cancel_left₀ _ hmn1]
    · simp only [oneCircleEnvelope, oneCircleEnvelopeY_apply]
      rw [hsin]
      have : m * Real.sin t + Real.sin t = (m + 1) * Real.sin t := by ring
      rw [this, mul_div_cancel_left₀ _ hmn1]
  · rw [deriv_oneCircleEnvelopeX, deriv_oneCircleEnvelopeY, hsin, hcos]
    have h1 : -(m / (m + 1)) * (Real.sin t + Real.sin t) = -(2 * m / (m + 1)) * Real.sin t := by
      ring
    have h2 : (m / (m + 1)) * (Real.cos t + Real.cos t) = (2 * m / (m + 1)) * Real.cos t := by
      ring
    rw [h1, h2]
    have hc : 2 * m / (m + 1) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hm0) hmn1
    by_cases hs : Real.sin t = 0
    · right
      have hcs : Real.cos t ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
      have hcn : Real.cos t ≠ 0 := by intro h0; rw [h0] at hcs; norm_num at hcs
      exact mul_ne_zero hc hcn
    · left
      exact mul_ne_zero (neg_ne_zero.mpr hc) hs

/-- At any tangency parameter $(m - 1)t = 2n\pi$, the velocity $(X'(t), Y'(t))$ is orthogonal
to the unit circle radial vector $(X(t), Y(t)) = (\cos t, \sin t)$. -/
theorem oneCircleEnvelope_tangency_orthogonal {m : ℝ} (hmn1 : m + 1 ≠ 0) {t : ℝ} {n : ℤ}
    (hn : (m - 1) * t = 2 * n * Real.pi) :
    oneCircleEnvelopeX m t * deriv (oneCircleEnvelopeX m) t +
      oneCircleEnvelopeY m t * deriv (oneCircleEnvelopeY m) t = 0 := by
  have hmt : m * t = t + (n : ℝ) * (2 * Real.pi) := by linarith
  have hcos : Real.cos (m * t) = Real.cos t := by rw [hmt, Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin (m * t) = Real.sin t := by rw [hmt, Real.sin_add_int_mul_two_pi]
  have hx : oneCircleEnvelopeX m t = Real.cos t := by
    rw [oneCircleEnvelopeX_apply, hcos]
    have hnum : m * Real.cos t + Real.cos t = (m + 1) * Real.cos t := by ring
    rw [hnum, mul_div_cancel_left₀ _ hmn1]
  have hy : oneCircleEnvelopeY m t = Real.sin t := by
    rw [oneCircleEnvelopeY_apply, hsin]
    have hnum : m * Real.sin t + Real.sin t = (m + 1) * Real.sin t := by ring
    rw [hnum, mul_div_cancel_left₀ _ hmn1]
  rw [hx, hy, deriv_oneCircleEnvelopeX, deriv_oneCircleEnvelopeY, hsin, hcos]
  ring

/-- For $m \ne 0$ and $m + 1 \ne 0$, the velocity $(X'(t), Y'(t))$ vanishes if and only if
$(m - 1)t = (2k - 1)\pi$ for some $k \in \mathbb{Z}$. -/
theorem oneCircleEnvelope_deriv_eq_zero_iff {m : ℝ} (hm0 : m ≠ 0) (hmn1 : m + 1 ≠ 0) (t : ℝ) :
    deriv (oneCircleEnvelopeX m) t = 0 ∧ deriv (oneCircleEnvelopeY m) t = 0 ↔
      ∃ k : ℤ, (m - 1) * t = (2 * k - 1) * Real.pi := by
  rw [deriv_oneCircleEnvelopeX, deriv_oneCircleEnvelopeY]
  have hmdiv : m / (m + 1) ≠ 0 := div_ne_zero hm0 hmn1
  have h1 : -(m / (m + 1)) * (Real.sin t + Real.sin (m * t)) = 0 ↔
      Real.sin t + Real.sin (m * t) = 0 := by
    rw [mul_eq_zero, neg_eq_zero]
    exact or_iff_right_of_imp (fun h ↦ False.elim (hmdiv h))
  have h2 : (m / (m + 1)) * (Real.cos t + Real.cos (m * t)) = 0 ↔
      Real.cos t + Real.cos (m * t) = 0 := by
    rw [mul_eq_zero]
    exact or_iff_right_of_imp (fun h ↦ False.elim (hmdiv h))
  rw [h1, h2]
  constructor
  · rintro ⟨hs, hc⟩
    have hsum : (Real.sin t + Real.sin (m * t)) ^ 2 + (Real.cos t + Real.cos (m * t)) ^ 2 = 0 := by
      rw [hs, hc]
      ring
    have hcos_neg1 : Real.cos ((m - 1) * t) = -1 := by
      rw [cos_sub_trig]
      have hs1 := Real.sin_sq_add_cos_sq t
      have hs2 := Real.sin_sq_add_cos_sq (m * t)
      linarith
    have hcos1 : Real.cos ((m - 1) * t - Real.pi) = 1 := by
      rw [Real.cos_sub_pi, hcos_neg1, neg_neg]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos1
    exact ⟨k + 1, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    have hcos_neg1 : Real.cos ((m - 1) * t) = -1 := by
      have : (m - 1) * t = ((k - 1 : ℤ) : ℝ) * (2 * Real.pi) + Real.pi := by push_cast; linarith
      rw [this, Real.cos_int_mul_two_pi_add_pi]
    have hsum : (Real.sin t + Real.sin (m * t)) ^ 2 + (Real.cos t + Real.cos (m * t)) ^ 2 = 0 := by
      rw [cos_sub_trig] at hcos_neg1
      have hs1 := Real.sin_sq_add_cos_sq t
      have hs2 := Real.sin_sq_add_cos_sq (m * t)
      linarith
    have hsq1 : (Real.sin t + Real.sin (m * t)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.cos t + Real.cos (m * t))]
    have hsq2 : (Real.cos t + Real.cos (m * t)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.sin t + Real.sin (m * t))]
    exact ⟨sq_eq_zero_iff.mp hsq1, sq_eq_zero_iff.mp hsq2⟩

/-! ### 5. Exact counts of tangencies and cusps on `[0, 2bπ)` (`Theorem 2.1(ii)`) -/

private lemma natAbs_sub_pos {a : ℤ} {b : ℕ} (hab : a ≠ b) : 0 < Int.natAbs (a - b) :=
  Int.natAbs_pos.mpr (sub_ne_zero.mpr hab)

private lemma int_nonneg_lt_of_real {k : ℤ} {d : ℕ}
    (h0 : (0 : ℝ) ≤ (k : ℝ)) (hd : (k : ℝ) < (d : ℝ)) :
    ∃ j : Fin d, (j : ℝ) = (k : ℝ) := by
  have hk0 : 0 ≤ k := Int.cast_nonneg_iff.mp h0
  have hkd : k < d := Int.cast_lt.mp hd
  have hj : k.toNat < d := by omega
  refine ⟨⟨k.toNat, hj⟩, ?_⟩
  exact_mod_cast Int.toNat_of_nonneg hk0

private lemma int_odd_nonneg_lt_of_real {k : ℤ} {d : ℕ}
    (h0 : (0 : ℝ) ≤ 2 * (k : ℝ) + 1) (hd : 2 * (k : ℝ) + 1 < 2 * (d : ℝ)) :
    ∃ j : Fin d, (j : ℝ) = (k : ℝ) := by
  have h0' : ((0 : ℤ) : ℝ) ≤ ((2 * k + 1 : ℤ) : ℝ) := by
    simp only [Int.cast_zero, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    exact h0
  have hkd' : ((2 * k + 1 : ℤ) : ℝ) < ((2 * (d : ℤ) : ℤ) : ℝ) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_natCast]
    exact hd
  have h0'' : (0 : ℤ) ≤ 2 * k + 1 := Int.cast_le.mp h0'
  have hkd'' : 2 * k + 1 < 2 * (d : ℤ) := Int.cast_lt.mp hkd'
  have hk0 : 0 ≤ k := by omega
  have hkd : k < d := by omega
  have hj : k.toNat < d := by omega
  refine ⟨⟨k.toNat, hj⟩, ?_⟩
  exact_mod_cast Int.toNat_of_nonneg hk0

/-- On $[0, 2b\pi)$ with $b > 0$ and $a \notin \{-b, 0, b\}$, there are exactly $|a - b|$
parameter values at which the one-circle envelope is tangent to the unit circle. -/
theorem oneCircleTangencyTimes_ncard {a : ℤ} {b : ℕ} (hb : 0 < b)
    (ha0 : a ≠ 0) (hab : a ≠ b) (haneg : a ≠ -(b : ℤ)) :
    {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
      oneCircleEnvelopeX ((a : ℝ) / b) t ^ 2 +
        oneCircleEnvelopeY ((a : ℝ) / b) t ^ 2 = 1}.ncard = Int.natAbs (a - b) := by
  set d : ℕ := Int.natAbs (a - b)
  have hd_pos : 0 < d := natAbs_sub_pos hab
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hm0 : (a : ℝ) / b ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr ha0) hb0
  have hmn1 : (a : ℝ) / b + 1 ≠ 0 := by
    intro h
    apply haneg
    have h' : (a : ℝ) = -(b : ℝ) := by
      have h1 := (div_eq_iff hb0).mp (eq_neg_of_add_eq_zero_left h)
      linarith
    exact Int.cast_inj.mp (by simpa using h')
  set S : Set ℝ := {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
    oneCircleEnvelopeX ((a : ℝ) / b) t ^ 2 + oneCircleEnvelopeY ((a : ℝ) / b) t ^ 2 = 1}
  let f : Fin d → ℝ := fun j ↦ 2 * (b : ℝ) * Real.pi * (j : ℝ) / d
  have hf_mem : ∀ j : Fin d, f j ∈ S := by
    intro j
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp [f]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg b))
        (le_of_lt Real.pi_pos)) (Nat.cast_nonneg j)) (Nat.cast_nonneg d)
    · dsimp [f]
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hd_pos)]
      have hj : (j : ℝ) < (d : ℝ) := Nat.cast_lt.mpr j.isLt
      have hc : 0 < 2 * (b : ℝ) * Real.pi :=
        mul_pos (mul_pos two_pos ((Nat.cast_pos (α := ℝ)).mpr hb)) Real.pi_pos
      exact mul_lt_mul_of_pos_left hj hc
    · rw [oneCircleEnvelope_norm_sq_eq_one_iff hm0 hmn1]
      rcases le_or_gt (b : ℤ) a with hle | hlt
      · refine ⟨(j : ℤ), ?_⟩
        have hd_eq : (d : ℝ) = (a : ℝ) - b := by
          have h1 : (d : ℤ) = a - (b : ℤ) := by dsimp [d]; omega
          exact_mod_cast h1
        dsimp [f]
        rw [hd_eq]
        have hab0 : (a : ℝ) - b ≠ 0 := by
          have h1 : ((a : ℤ) - (b : ℤ) : ℤ) ≠ 0 := sub_ne_zero.mpr hab
          simpa using (Int.cast_ne_zero.mpr h1)
        push_cast
        field_simp [hb0, hab0]
      · refine ⟨-(j : ℤ), ?_⟩
        have hd_eq : (d : ℝ) = (b : ℝ) - a := by
          have h1 : (d : ℤ) = (b : ℤ) - a := by dsimp [d]; omega
          exact_mod_cast h1
        dsimp [f]
        rw [hd_eq]
        have hba0 : (b : ℝ) - a ≠ 0 := by
          have h1 : ((b : ℤ) - a : ℤ) ≠ 0 := sub_ne_zero.mpr hab.symm
          simpa using (Int.cast_ne_zero.mpr h1)
        push_cast
        field_simp [hb0, hba0]
        ring
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    dsimp [f] at h
    have h1 := (div_eq_div_iff hd0 hd0).mp h
    have hc : 2 * (b : ℝ) * Real.pi * (d : ℝ) ≠ 0 := by positivity [Real.pi_pos]
    have hmul : (j₁ : ℝ) = (j₂ : ℝ) := mul_left_cancel₀ hc (by linarith)
    exact Fin.ext (Nat.cast_inj.mp hmul)
  have hS_eq : S = Set.range f := by
    ext t
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨ht0, ht1⟩, hnorm⟩
      obtain ⟨n, hn⟩ := (oneCircleEnvelope_norm_sq_eq_one_iff hm0 hmn1 t).mp hnorm
      have hm1 : (a : ℝ) / b - 1 = ((a : ℝ) - b) / b := by field_simp [hb0]
      rw [hm1] at hn
      have hpos : 0 < 2 * (b : ℝ) * Real.pi := by positivity [Real.pi_pos]
      have hd_pos' : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      rcases le_or_gt (b : ℤ) a with hle | hlt
      · have hd_eq : (d : ℝ) = (a : ℝ) - b := by
          have h1 : (d : ℤ) = a - (b : ℤ) := by dsimp [d]; omega
          exact_mod_cast h1
        have ht_eq : t = 2 * (b : ℝ) * Real.pi * (n : ℝ) / d := by
          rw [hd_eq]
          have hab0 : (a : ℝ) - b ≠ 0 := by
            have h1 : ((a : ℤ) - (b : ℤ) : ℤ) ≠ 0 := sub_ne_zero.mpr hab
            simpa using (Int.cast_ne_zero.mpr h1)
          field_simp [hb0, hab0] at hn ⊢
          linarith
        rw [ht_eq] at ht0 ht1
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := by
          rw [le_div_iff₀ hd_pos', zero_mul] at ht0
          nlinarith
        have hnd : (n : ℝ) < (d : ℝ) := by
          rw [div_lt_iff₀ hd_pos'] at ht1
          nlinarith
        obtain ⟨j, hj⟩ := int_nonneg_lt_of_real hn0 hnd
        exact ⟨j, by dsimp [f]; rw [hj, ← ht_eq]⟩
      · have hd_eq : (d : ℝ) = (b : ℝ) - a := by
          have h1 : (d : ℤ) = (b : ℤ) - a := by dsimp [d]; omega
          exact_mod_cast h1
        have ht_eq : t = 2 * (b : ℝ) * Real.pi * ((-n : ℤ) : ℝ) / d := by
          rw [hd_eq, Int.cast_neg]
          have hba0 : (b : ℝ) - a ≠ 0 := by
            have h1 : ((b : ℤ) - a : ℤ) ≠ 0 := sub_ne_zero.mpr hab.symm
            simpa using (Int.cast_ne_zero.mpr h1)
          field_simp [hb0, hba0] at hn ⊢
          linarith
        rw [ht_eq] at ht0 ht1
        have hn0 : (0 : ℝ) ≤ ((-n : ℤ) : ℝ) := by
          rw [le_div_iff₀ hd_pos', zero_mul] at ht0
          nlinarith
        have hnd : ((-n : ℤ) : ℝ) < (d : ℝ) := by
          rw [div_lt_iff₀ hd_pos'] at ht1
          nlinarith
        obtain ⟨j, hj⟩ := int_nonneg_lt_of_real hn0 hnd
        exact ⟨j, by dsimp [f]; rw [hj, ← ht_eq]⟩
    · rintro ⟨j, rfl⟩
      exact hf_mem j
  rw [hS_eq, Set.ncard_range_of_injective hf_inj, Nat.card_fin]

/-- For $m = a/b \notin \{-1, 0, 1\}$ in lowest terms ($b > 0$), the one-circle envelope meets
the unit circle in exactly $|a - b|$ distinct points in $\mathbb{R}^2$. -/
theorem oneCircleTangencyPoints_ncard {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hcop : Nat.Coprime a.natAbs b) (ha0 : a ≠ 0) (hab : a ≠ b) (haneg : a ≠ -(b : ℤ)) :
    {w : ℝ × ℝ | ∃ t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi),
      oneCircleEnvelope ((a : ℝ) / b) t = w ∧ w.1 ^ 2 + w.2 ^ 2 = 1}.ncard =
      Int.natAbs (a - b) := by
  set m : ℝ := (a : ℝ) / b
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hm0 : m ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr ha0) hb0
  have hmn1 : m + 1 ≠ 0 := by
    intro h
    apply haneg
    have h' : (a : ℝ) = -(b : ℝ) := by
      have h1 := (div_eq_iff hb0).mp (eq_neg_of_add_eq_zero_left h)
      linarith
    exact Int.cast_inj.mp (by simpa using h')
  set S : Set ℝ := {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
    oneCircleEnvelopeX m t ^ 2 + oneCircleEnvelopeY m t ^ 2 = 1}
  have hset :
      {w : ℝ × ℝ | ∃ t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi),
        oneCircleEnvelope m t = w ∧ w.1 ^ 2 + w.2 ^ 2 = 1} =
        oneCircleEnvelope m '' S := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, S]
    constructor
    · rintro ⟨t, ht, rfl, hw⟩
      exact ⟨t, ⟨ht, hw⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hw⟩, rfl⟩
      exact ⟨t, ht, rfl, hw⟩
  have hinj : Set.InjOn (oneCircleEnvelope m) S := by
    rintro t₁ ⟨ht₁, hnorm₁⟩ t₂ ⟨ht₂, hnorm₂⟩ henv
    obtain ⟨n₁, hn₁⟩ := (oneCircleEnvelope_norm_sq_eq_one_iff hm0 hmn1 t₁).mp hnorm₁
    obtain ⟨n₂, hn₂⟩ := (oneCircleEnvelope_norm_sq_eq_one_iff hm0 hmn1 t₂).mp hnorm₂
    have hpt₁ := (oneCircleEnvelope_tangency_regular hm0 hmn1 hn₁).1
    have hpt₂ := (oneCircleEnvelope_tangency_regular hm0 hmn1 hn₂).1
    have hpair : (Real.cos t₁, Real.sin t₁) = (Real.cos t₂, Real.sin t₂) :=
      hpt₁.symm.trans (henv.trans hpt₂)
    obtain ⟨hcos, hsin⟩ := Prod.mk.inj hpair
    have hcos_sub : Real.cos (t₁ - t₂) = 1 := by
      rw [Real.cos_sub, hcos, hsin]
      simpa [sq] using Real.cos_sq_add_sin_sq t₂
    obtain ⟨k₁, hk₁⟩ := (Real.cos_eq_one_iff _).mp hcos_sub
    have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hrel : a * k₁ = (b : ℤ) * (k₁ + n₁ - n₂) := by
      have hr : (a : ℝ) * (k₁ : ℝ) = (b : ℝ) * ((k₁ + n₁ - n₂ : ℤ) : ℝ) := by
        apply mul_right_cancel₀ hpi
        have hm_eq : m * (t₁ - t₂) = (t₁ - t₂) + (m - 1) * t₁ - (m - 1) * t₂ := by ring
        rw [← hk₁, hn₁, hn₂] at hm_eq
        dsimp [m] at hm_eq
        rw [div_mul_eq_mul_div, div_eq_iff hb0] at hm_eq
        push_cast
        linarith
      have hr' : ((a * k₁ : ℤ) : ℝ) = (((b : ℤ) * (k₁ + n₁ - n₂) : ℤ) : ℝ) := by
        rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast]
        exact hr
      exact Int.cast_inj.mp hr'
    have hdvd_nat : b ∣ a.natAbs * k₁.natAbs := by
      rw [← Int.natAbs_mul, hrel, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_right _ _
    obtain ⟨q, hq⟩ := hcop.symm.dvd_of_dvd_mul_left hdvd_nat
    have hk₁_dvd : (b : ℤ) ∣ k₁ := by
      rcases Int.natAbs_eq k₁ with hpos | hneg
      · refine ⟨(q : ℤ), ?_⟩
        rw [hpos, hq, Nat.cast_mul]
      · refine ⟨-(q : ℤ), ?_⟩
        have hq' : (k₁.natAbs : ℤ) = (b : ℤ) * (q : ℤ) := by exact_mod_cast hq
        linarith
    obtain ⟨k, hk⟩ := hk₁_dvd
    have huv_eq : t₁ - t₂ = (k : ℝ) * (2 * (b : ℝ) * Real.pi) := by
      rw [← hk₁, hk, Int.cast_mul, Int.cast_natCast]
      ring
    have hpos : 0 < 2 * (b : ℝ) * Real.pi := by positivity [Real.pi_pos]
    have hk0 : k = 0 := by
      have hlt1 : (k : ℝ) < 1 := by
        have : (k : ℝ) * (2 * (b : ℝ) * Real.pi) < 2 * (b : ℝ) * Real.pi := by
          linarith [ht₁.2, ht₂.1]
        nlinarith
      have hgt1 : (-1 : ℝ) < (k : ℝ) := by
        have : -(2 * (b : ℝ) * Real.pi) < (k : ℝ) * (2 * (b : ℝ) * Real.pi) := by
          linarith [ht₁.1, ht₂.2]
        nlinarith
      have hk_lt : k < 1 := by exact_mod_cast hlt1
      have hk_gt : -1 < k := by
        have : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; exact hgt1
        exact Int.cast_lt.mp this
      omega
    rw [hk0, Int.cast_zero, zero_mul] at huv_eq
    linarith
  rw [hset, hinj.ncard_image]
  exact oneCircleTangencyTimes_ncard hb ha0 hab haneg

end Papers.arxiv_2506_16547
