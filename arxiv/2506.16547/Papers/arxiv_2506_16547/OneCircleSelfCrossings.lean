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
public import Papers.arxiv_2506_16547.OneCircleEnvelope

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cusps, Simplicity, and Self-Crossings of the One-Circle Envelope (`OneCircleSelfCrossings`)

Formalization of the cusp count in Theorem 2.1(ii), Remark 2.2 ($A_2$ simplicity of all cusps),
the self-crossing count in Theorem 2.1(iii), and the concrete examples in Figure 1 of Giblin and
Wettig (`arXiv:2506.16547`).

## Main declarations

* `Papers.arxiv_2506_16547.oneCircleCuspTimes_ncard`,
  `Papers.arxiv_2506_16547.oneCircleCuspPoints_ncard`: exact count $|a - b|$ of cusps on
  $[0, 2b\pi)$ in parameter space and $\mathbb{R}^2$ (Theorem 2.1(ii), second part).
* `Papers.arxiv_2506_16547.higherCuspDet_oneCircle`,
  `Papers.arxiv_2506_16547.oneCircleLineFamilyDttt_envelope_eq`,
  `Papers.arxiv_2506_16547.oneCircleEnvelope_cusps_simple`: closed-form formulas for
  $X''Y''' - X'''Y''$ and $F_{ttt}$ proving all cusps are simple ($A_2$) cusps (Remark 2.2).
* `Papers.arxiv_2506_16547.oneCircleEnvelope_no_triple_point`: absence of triple intersections
  on $[0, 2b\pi)$ (since $\|w - m e^{it}\| = 1$ cuts the unit circle in at most two points).
* `Papers.arxiv_2506_16547.oneCircleEnvelope_no_selfCrossing_of_denom_one`: absence of
  self-crossings when $b = 1$ (integer $m = a \notin \{-1, 0, 1\}$, e.g. $m = 3$).
* `Papers.arxiv_2506_16547.oneCircleSelfCrossingCount`,
  `Papers.arxiv_2506_16547.oneCircleSelfCrossingSet_ncard`: exact self-crossing count
  $(|a| - 1)|a - b|$ for $|m| < 1$ and $(b - 1)|a - b|$ for $|m| > 1$ (Theorem 2.1(iii)).
* `Papers.arxiv_2506_16547.figure1_m3_cusps_and_crossings`,
  `Papers.arxiv_2506_16547.figure1_m5over4_cusps_and_crossings`: verification of the two
  examples in Figure 1 ($m = 3$ with $2$ cusps and $0$ self-crossings; $m = 5/4$ with $1$ cusp
  and $3$ self-crossings).

## Source correspondence

* `Wettig-Giblin.tex` (`arXiv:2506.16547`):
  * Theorem `\label{th}`(ii) & `\S2.2`: `oneCircleCuspTimes_ncard`, `oneCircleCuspPoints_ncard`.
  * Remark `\label{simple}` and `\S\ref{s:general}` (lines 305–309): `higherCuspDet_oneCircle`,
    `oneCircleLineFamilyDttt_envelope_eq`, `oneCircleEnvelope_cusps_simple`.
  * Theorem `\label{th}`(iii): `oneCircleEnvelope_no_triple_point`,
    `oneCircleEnvelope_no_selfCrossing_of_denom_one`, `oneCircleSelfCrossingCount`,
    `oneCircleSelfCrossingSet_ncard`.
  * Figure `\label{fig:exs1}`: `figure1_m3_cusps_and_crossings`,
    `figure1_m5over4_cusps_and_crossings`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_16547

/-! ### 1. Exact count of cusps on `[0, 2bπ)` (`Theorem 2.1(ii)`, second part) -/

private lemma natAbs_sub_pos' {a : ℤ} {b : ℕ} (hab : a ≠ b) : 0 < Int.natAbs (a - b) :=
  Int.natAbs_pos.mpr (sub_ne_zero.mpr hab)

private lemma int_odd_nonneg_lt_of_real' {k : ℤ} {d : ℕ}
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

/-- On $[0, 2b\pi)$ with $b > 0$ and $a \notin \{-b, 0, b\}$, there are exactly $|a - b|$ cusp
parameter values where $(X'(t), Y'(t)) = (0, 0)$. -/
theorem oneCircleCuspTimes_ncard {a : ℤ} {b : ℕ} (hb : 0 < b)
    (ha0 : a ≠ 0) (hab : a ≠ b) (haneg : a ≠ -(b : ℤ)) :
    {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
      deriv (oneCircleEnvelopeX ((a : ℝ) / b)) t = 0 ∧
        deriv (oneCircleEnvelopeY ((a : ℝ) / b)) t = 0}.ncard = Int.natAbs (a - b) := by
  set d : ℕ := Int.natAbs (a - b)
  have hd_pos : 0 < d := natAbs_sub_pos' hab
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
    deriv (oneCircleEnvelopeX ((a : ℝ) / b)) t = 0 ∧
      deriv (oneCircleEnvelopeY ((a : ℝ) / b)) t = 0}
  let f : Fin d → ℝ := fun j ↦ (2 * (j : ℝ) + 1) * (b : ℝ) * Real.pi / d
  have hf_mem : ∀ j : Fin d, f j ∈ S := by
    intro j
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp [f]
      exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg b))
        (le_of_lt Real.pi_pos)) (Nat.cast_nonneg d)
    · dsimp [f]
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hd_pos)]
      have hj : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
      have h1 : (2 * (j : ℝ) + 1) * (b : ℝ) * Real.pi < (2 * (d : ℝ)) * (b : ℝ) * Real.pi :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith)
          ((Nat.cast_pos (α := ℝ)).mpr hb)) Real.pi_pos
      linarith
    · rw [oneCircleEnvelope_deriv_eq_zero_iff hm0 hmn1]
      rcases le_or_gt (b : ℤ) a with hle | hlt
      · refine ⟨(j : ℤ) + 1, ?_⟩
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
        ring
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
    · rintro ⟨⟨ht0, ht1⟩, hderiv⟩
      obtain ⟨k, hk⟩ := (oneCircleEnvelope_deriv_eq_zero_iff hm0 hmn1 t).mp hderiv
      have hm1 : (a : ℝ) / b - 1 = ((a : ℝ) - b) / b := by field_simp [hb0]
      rw [hm1] at hk
      have hpos : 0 < (b : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hb) Real.pi_pos
      have hd_pos' : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      rcases le_or_gt (b : ℤ) a with hle | hlt
      · have hd_eq : (d : ℝ) = (a : ℝ) - b := by
          have h1 : (d : ℤ) = a - (b : ℤ) := by dsimp [d]; omega
          exact_mod_cast h1
        have ht_eq : t = (2 * ((k - 1 : ℤ) : ℝ) + 1) * (b : ℝ) * Real.pi / d := by
          rw [hd_eq, Int.cast_sub, Int.cast_one]
          have hab0 : (a : ℝ) - b ≠ 0 := by
            have h1 : ((a : ℤ) - (b : ℤ) : ℤ) ≠ 0 := sub_ne_zero.mpr hab
            simpa using (Int.cast_ne_zero.mpr h1)
          field_simp [hb0, hab0] at hk ⊢
          linarith
        rw [ht_eq] at ht0 ht1
        have hk_gt : (0 : ℝ) ≤ 2 * ((k - 1 : ℤ) : ℝ) + 1 := by
          rw [le_div_iff₀ hd_pos', zero_mul] at ht0
          nlinarith
        have hk_lt : 2 * ((k - 1 : ℤ) : ℝ) + 1 < 2 * (d : ℝ) := by
          rw [div_lt_iff₀ hd_pos'] at ht1
          nlinarith
        obtain ⟨j, hj⟩ := int_odd_nonneg_lt_of_real' hk_gt hk_lt
        exact ⟨j, by dsimp [f]; rw [hj, ← ht_eq]⟩
      · have hd_eq : (d : ℝ) = (b : ℝ) - a := by
          have h1 : (d : ℤ) = (b : ℤ) - a := by dsimp [d]; omega
          exact_mod_cast h1
        have ht_eq : t = (2 * ((-k : ℤ) : ℝ) + 1) * (b : ℝ) * Real.pi / d := by
          rw [hd_eq, Int.cast_neg]
          have hba0 : (b : ℝ) - a ≠ 0 := by
            have h1 : ((b : ℤ) - a : ℤ) ≠ 0 := sub_ne_zero.mpr hab.symm
            simpa using (Int.cast_ne_zero.mpr h1)
          field_simp [hb0, hba0] at hk ⊢
          linarith
        rw [ht_eq] at ht0 ht1
        have hk_gt : (0 : ℝ) ≤ 2 * ((-k : ℤ) : ℝ) + 1 := by
          rw [le_div_iff₀ hd_pos', zero_mul] at ht0
          nlinarith
        have hk_lt : 2 * ((-k : ℤ) : ℝ) + 1 < 2 * (d : ℝ) := by
          rw [div_lt_iff₀ hd_pos'] at ht1
          nlinarith
        obtain ⟨j, hj⟩ := int_odd_nonneg_lt_of_real' hk_gt hk_lt
        exact ⟨j, by dsimp [f]; rw [hj, ← ht_eq]⟩
    · rintro ⟨j, rfl⟩
      exact hf_mem j
  rw [hS_eq, Set.ncard_range_of_injective hf_inj, Nat.card_fin]

/-! ### 2. Simplicity (`A_2`) of all cusps on the one-circle envelope (`Remark 2.2`) -/

private lemma iteratedDeriv_two_oneCircleEnvelopeX (m t : ℝ) :
    iteratedDeriv 2 (oneCircleEnvelopeX m) t =
      -(m / (m + 1)) * (Real.cos t + m * Real.cos (m * t)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (oneCircleEnvelopeX m) =
      fun u ↦ -(m / (m + 1)) * (Real.sin u + Real.sin (m * u)) := by
    ext u; exact deriv_oneCircleEnvelopeX m u
  rw [heq]
  have h1 : HasDerivAt (fun u ↦ Real.sin (m * u)) (Real.cos (m * t) * m) t :=
    (Real.hasDerivAt_sin (m * t)).comp t (hasDerivAt_const_mul m)
  have hd := (((Real.hasDerivAt_sin t).add h1).const_mul (-(m / (m + 1)))).deriv
  convert hd using 1
  ring

private lemma iteratedDeriv_three_oneCircleEnvelopeX (m t : ℝ) :
    iteratedDeriv 3 (oneCircleEnvelopeX m) t =
      (m / (m + 1)) * (Real.sin t + m ^ 2 * Real.sin (m * t)) := by
  rw [iteratedDeriv_succ]
  have heq : iteratedDeriv 2 (oneCircleEnvelopeX m) =
      fun u ↦ -(m / (m + 1)) * (Real.cos u + m * Real.cos (m * u)) := by
    ext u; exact iteratedDeriv_two_oneCircleEnvelopeX m u
  rw [heq]
  have h1 : HasDerivAt (fun u ↦ Real.cos (m * u)) (-Real.sin (m * t) * m) t :=
    (Real.hasDerivAt_cos (m * t)).comp t (hasDerivAt_const_mul m)
  have hd := (((Real.hasDerivAt_cos t).add (h1.const_mul m)).const_mul (-(m / (m + 1)))).deriv
  convert hd using 1
  ring

private lemma iteratedDeriv_two_oneCircleEnvelopeY (m t : ℝ) :
    iteratedDeriv 2 (oneCircleEnvelopeY m) t =
      -(m / (m + 1)) * (Real.sin t + m * Real.sin (m * t)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (oneCircleEnvelopeY m) =
      fun u ↦ (m / (m + 1)) * (Real.cos u + Real.cos (m * u)) := by
    ext u; exact deriv_oneCircleEnvelopeY m u
  rw [heq]
  have h1 : HasDerivAt (fun u ↦ Real.cos (m * u)) (-Real.sin (m * t) * m) t :=
    (Real.hasDerivAt_cos (m * t)).comp t (hasDerivAt_const_mul m)
  have hd := (((Real.hasDerivAt_cos t).add h1).const_mul (m / (m + 1))).deriv
  convert hd using 1
  ring

private lemma iteratedDeriv_three_oneCircleEnvelopeY (m t : ℝ) :
    iteratedDeriv 3 (oneCircleEnvelopeY m) t =
      -(m / (m + 1)) * (Real.cos t + m ^ 2 * Real.cos (m * t)) := by
  rw [iteratedDeriv_succ]
  have heq : iteratedDeriv 2 (oneCircleEnvelopeY m) =
      fun u ↦ -(m / (m + 1)) * (Real.sin u + m * Real.sin (m * u)) := by
    ext u; exact iteratedDeriv_two_oneCircleEnvelopeY m u
  rw [heq]
  have h1 : HasDerivAt (fun u ↦ Real.sin (m * u)) (Real.cos (m * t) * m) t :=
    (Real.hasDerivAt_sin (m * t)).comp t (hasDerivAt_const_mul m)
  have hd := (((Real.hasDerivAt_sin t).add (h1.const_mul m)).const_mul (-(m / (m + 1)))).deriv
  convert hd using 1
  ring

private lemma cos_sub_trig' (m t : ℝ) :
    Real.cos ((m - 1) * t) =
      Real.cos (m * t) * Real.cos t + Real.sin (m * t) * Real.sin t := by
  have h : (m - 1) * t = m * t - t := by ring
  rw [h, Real.cos_sub]

/-- Explicit formula for the higher-cusp determinant $X''(t)Y'''(t) - X'''(t)Y''(t)$ on the
one-circle envelope when $m + 1 \ne 0$. -/
theorem higherCuspDet_oneCircle {m : ℝ} (hmn1 : m + 1 ≠ 0) (t : ℝ) :
    higherCuspDet (oneCircleEnvelopeX m) (oneCircleEnvelopeY m) t =
      m ^ 2 / (m + 1) * (m * Real.cos ((m - 1) * t) + m ^ 2 - m + 1) := by
  have hsq : (m + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hmn1
  apply mul_left_cancel₀ hsq
  rw [higherCuspDet_apply, iteratedDeriv_two_oneCircleEnvelopeX,
    iteratedDeriv_three_oneCircleEnvelopeX, iteratedDeriv_two_oneCircleEnvelopeY,
    iteratedDeriv_three_oneCircleEnvelopeY, cos_sub_trig']
  have hL : (m + 1) ^ 2 *
      ((-(m / (m + 1)) * (Real.cos t + m * Real.cos (m * t))) *
        (-(m / (m + 1)) * (Real.cos t + m ^ 2 * Real.cos (m * t))) -
        ((m / (m + 1)) * (Real.sin t + m ^ 2 * Real.sin (m * t))) *
          (-(m / (m + 1)) * (Real.sin t + m * Real.sin (m * t)))) =
      m ^ 2 * ((Real.cos t + m * Real.cos (m * t)) * (Real.cos t + m ^ 2 * Real.cos (m * t)) +
        (Real.sin t + m * Real.sin (m * t)) * (Real.sin t + m ^ 2 * Real.sin (m * t))) := by
    field_simp [hmn1]
    ring
  have hR : (m + 1) ^ 2 *
      (m ^ 2 / (m + 1) *
        (m * (Real.cos (m * t) * Real.cos t + Real.sin (m * t) * Real.sin t) + m ^ 2 - m + 1)) =
      (m + 1) * m ^ 2 *
        (m * (Real.cos (m * t) * Real.cos t + Real.sin (m * t) * Real.sin t) + m ^ 2 - m + 1) := by
    field_simp [hmn1]
  rw [hL, hR]
  have hs1' : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := eq_sub_of_add_eq (Real.sin_sq_add_cos_sq t)
  have hs2' : Real.sin (m * t) ^ 2 = 1 - Real.cos (m * t) ^ 2 :=
    eq_sub_of_add_eq (Real.sin_sq_add_cos_sq (m * t))
  ring_nf
  rw [hs1', hs2']
  ring

private lemma deriv_oneCircleA' (m t : ℝ) :
    deriv (oneCircleA m) t = m * Real.cos (m * t) - Real.cos t := by
  rw [show oneCircleA m = fun u ↦ Real.sin (m * u) - Real.sin u by
    ext u; exact oneCircleA_apply m u]
  have h1 : HasDerivAt (fun u ↦ Real.sin (m * u)) (Real.cos (m * t) * m) t :=
    (Real.hasDerivAt_sin (m * t)).comp t (hasDerivAt_const_mul m)
  convert (h1.sub (Real.hasDerivAt_sin t)).deriv using 1
  ring

private lemma deriv_oneCircleB' (m t : ℝ) :
    deriv (oneCircleB m) t = -Real.sin t + m * Real.sin (m * t) := by
  have heq : oneCircleB m = fun u ↦ -Real.cos (m * u) + Real.cos u := by
    ext u; simp [oneCircleB_apply]; ring
  rw [heq]
  have h1 : HasDerivAt (fun u ↦ Real.cos (m * u)) (-Real.sin (m * t) * m) t :=
    (Real.hasDerivAt_cos (m * t)).comp t (hasDerivAt_const_mul m)
  have hd := (h1.neg.add (Real.hasDerivAt_cos t)).deriv
  convert hd using 1
  ring

private lemma deriv_oneCircleC' (m t : ℝ) :
    deriv (oneCircleC m) t = -(m - 1) * Real.cos ((m - 1) * t) := by
  rw [show oneCircleC m = fun u ↦ -Real.sin ((m - 1) * u) by ext u; exact oneCircleC_apply m u]
  have h1 : HasDerivAt (fun u ↦ Real.sin ((m - 1) * u))
      (Real.cos ((m - 1) * t) * (m - 1)) t :=
    (Real.hasDerivAt_sin ((m - 1) * t)).comp t (hasDerivAt_const_mul (m - 1))
  convert h1.neg.deriv using 1
  ring

/-- Explicit formula for $F_{ttt}(t, X(t), Y(t))$ on the one-circle envelope when $m + 1 \ne 0$. -/
theorem oneCircleLineFamilyDttt_envelope_eq {m : ℝ} (hmn1 : m + 1 ≠ 0) (t : ℝ) :
    lineFamilyDttt (oneCircleA m) (oneCircleB m) (oneCircleC m) t
      (oneCircleEnvelopeX m t) (oneCircleEnvelopeY m t) =
      -m * (m - 1) * (2 * Real.cos ((m - 1) * t) + 1) := by
  have hA3 : iteratedDeriv 3 (oneCircleA m) t = -m ^ 3 * Real.cos (m * t) + Real.cos t := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (oneCircleA m) = fun u ↦ m * Real.cos (m * u) - Real.cos u := by
      ext u; exact deriv_oneCircleA' m u
    rw [h1]
    have h2 : deriv (fun u ↦ m * Real.cos (m * u) - Real.cos u) =
        fun u ↦ -m ^ 2 * Real.sin (m * u) + Real.sin u := by
      ext u
      have hc : HasDerivAt (fun v ↦ Real.cos (m * v)) (-Real.sin (m * u) * m) u :=
        (Real.hasDerivAt_cos (m * u)).comp u (hasDerivAt_const_mul m)
      convert ((hc.const_mul m).sub (Real.hasDerivAt_cos u)).deriv using 1
      ring
    rw [h2]
    have hs : HasDerivAt (fun v ↦ Real.sin (m * v)) (Real.cos (m * t) * m) t :=
      (Real.hasDerivAt_sin (m * t)).comp t (hasDerivAt_const_mul m)
    convert ((hs.const_mul (-m ^ 2)).add (Real.hasDerivAt_sin t)).deriv using 1
    ring
  have hB3 : iteratedDeriv 3 (oneCircleB m) t = -m ^ 3 * Real.sin (m * t) + Real.sin t := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (oneCircleB m) = fun u ↦ -Real.sin u + m * Real.sin (m * u) := by
      ext u; exact deriv_oneCircleB' m u
    rw [h1]
    have h2 : deriv (fun u ↦ -Real.sin u + m * Real.sin (m * u)) =
        fun u ↦ m ^ 2 * Real.cos (m * u) - Real.cos u := by
      ext u
      have hs : HasDerivAt (fun v ↦ Real.sin (m * v)) (Real.cos (m * u) * m) u :=
        (Real.hasDerivAt_sin (m * u)).comp u (hasDerivAt_const_mul m)
      convert ((Real.hasDerivAt_sin u).neg.add (hs.const_mul m)).deriv using 1
      ring
    rw [h2]
    have hc : HasDerivAt (fun v ↦ Real.cos (m * v)) (-Real.sin (m * t) * m) t :=
      (Real.hasDerivAt_cos (m * t)).comp t (hasDerivAt_const_mul m)
    convert ((hc.const_mul (m ^ 2)).sub (Real.hasDerivAt_cos t)).deriv using 1
    ring
  have hC3 : iteratedDeriv 3 (oneCircleC m) t = (m - 1) ^ 3 * Real.cos ((m - 1) * t) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (oneCircleC m) = fun u ↦ -(m - 1) * Real.cos ((m - 1) * u) := by
      ext u; exact deriv_oneCircleC' m u
    rw [h1]
    have h2 : deriv (fun u ↦ -(m - 1) * Real.cos ((m - 1) * u)) =
        fun u ↦ (m - 1) ^ 2 * Real.sin ((m - 1) * u) := by
      ext u
      have hc : HasDerivAt (fun v ↦ Real.cos ((m - 1) * v))
          (-Real.sin ((m - 1) * u) * (m - 1)) u :=
        (Real.hasDerivAt_cos ((m - 1) * u)).comp u (hasDerivAt_const_mul (m - 1))
      convert (hc.const_mul (-(m - 1))).deriv using 1
      ring
    rw [h2]
    have hs : HasDerivAt (fun v ↦ Real.sin ((m - 1) * v))
        (Real.cos ((m - 1) * t) * (m - 1)) t :=
      (Real.hasDerivAt_sin ((m - 1) * t)).comp t (hasDerivAt_const_mul (m - 1))
    convert (hs.const_mul ((m - 1) ^ 2)).deriv using 1
    ring
  rw [lineFamilyDttt_apply, hA3, hB3, hC3, oneCircleEnvelopeX_apply, oneCircleEnvelopeY_apply,
    cos_sub_trig']
  have hs1 := Real.sin_sq_add_cos_sq t
  have hs2 := Real.sin_sq_add_cos_sq (m * t)
  field_simp [hmn1]
  linear_combination m * hs1 - m ^ 3 * hs2

/-- For $m \notin \{-1, 0, 1\}$, every cusp of the one-circle envelope satisfies
$X''(t)Y'''(t) - X'''(t)Y''(t) \ne 0$ and $F_{ttt}(t, X(t), Y(t)) \ne 0$. -/
theorem oneCircleEnvelope_cusps_simple {m : ℝ} (hm0 : m ≠ 0) (hm1 : m ≠ 1) (hmn1 : m + 1 ≠ 0)
    {t : ℝ} (hcusp : deriv (oneCircleEnvelopeX m) t = 0 ∧ deriv (oneCircleEnvelopeY m) t = 0) :
    higherCuspDet (oneCircleEnvelopeX m) (oneCircleEnvelopeY m) t ≠ 0 ∧
      lineFamilyDttt (oneCircleA m) (oneCircleB m) (oneCircleC m) t
        (oneCircleEnvelopeX m t) (oneCircleEnvelopeY m t) ≠ 0 := by
  obtain ⟨k, hk⟩ := (oneCircleEnvelope_deriv_eq_zero_iff hm0 hmn1 t).mp hcusp
  have hcos : Real.cos ((m - 1) * t) = -1 := by
    have : (m - 1) * t = ((k - 1 : ℤ) : ℝ) * (2 * Real.pi) + Real.pi := by push_cast; linarith
    rw [this, Real.cos_int_mul_two_pi_add_pi]
  rw [higherCuspDet_oneCircle hmn1, oneCircleLineFamilyDttt_envelope_eq hmn1, hcos]
  have hm_sub : m - 1 ≠ 0 := sub_ne_zero.mpr hm1
  refine ⟨?_, ?_⟩
  · have hfac : m * (-1) + m ^ 2 - m + 1 = (m - 1) ^ 2 := by ring
    rw [hfac]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 hm0) hmn1) (pow_ne_zero 2 hm_sub)
  · have hfac : -m * (m - 1) * (2 * (-1) + 1) = m * (m - 1) := by ring
    rw [hfac]
    exact mul_ne_zero hm0 hm_sub

/-! ### 3. Absence of triple points on `[0, 2bπ)` (`Theorem 2.1(iii)`) -/

private lemma unitCircle_pair_eq_of_oneCircleEnvelope_eq {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hcop : Nat.Coprime a.natAbs b) (haneg : a ≠ -(b : ℤ))
    {u v : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi))
    (hv : v ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi))
    (henv : oneCircleEnvelope ((a : ℝ) / b) u = oneCircleEnvelope ((a : ℝ) / b) v)
    (hcos : Real.cos u = Real.cos v) (hsin : Real.sin u = Real.sin v) :
    u = v := by
  set m : ℝ := (a : ℝ) / b
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hmn1 : m + 1 ≠ 0 := by
    intro h
    apply haneg
    have h' : (a : ℝ) = -(b : ℝ) := by
      have h1 := (div_eq_iff hb0).mp (eq_neg_of_add_eq_zero_left h)
      linarith
    exact Int.cast_inj.mp (by simpa using h')
  obtain ⟨hx, hy⟩ := Prod.mk.inj henv
  simp only [oneCircleEnvelopeX_apply, oneCircleEnvelopeY_apply] at hx hy
  have hx' : m * Real.cos u + Real.cos (m * u) = m * Real.cos v + Real.cos (m * v) := by
    have := (div_eq_div_iff hmn1 hmn1).mp hx
    exact mul_right_cancel₀ hmn1 this
  have hy' : m * Real.sin u + Real.sin (m * u) = m * Real.sin v + Real.sin (m * v) := by
    have := (div_eq_div_iff hmn1 hmn1).mp hy
    exact mul_right_cancel₀ hmn1 this
  have hcosm : Real.cos (m * u) = Real.cos (m * v) := by rw [hcos] at hx'; linarith
  have hsinm : Real.sin (m * u) = Real.sin (m * v) := by rw [hsin] at hy'; linarith
  have hcos_uv : Real.cos (u - v) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    simpa [sq] using Real.cos_sq_add_sin_sq v
  have hcos_muv : Real.cos (m * u - m * v) = 1 := by
    rw [Real.cos_sub, hcosm, hsinm]
    simpa [sq] using Real.cos_sq_add_sin_sq (m * v)
  obtain ⟨k₁, hk₁⟩ := (Real.cos_eq_one_iff _).mp hcos_uv
  obtain ⟨k₂, hk₂⟩ := (Real.cos_eq_one_iff _).mp hcos_muv
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hrel : a * k₁ = (b : ℤ) * k₂ := by
    have hr : (a : ℝ) * (k₁ : ℝ) = (b : ℝ) * (k₂ : ℝ) := by
      apply mul_right_cancel₀ hpi
      have hm_eq : m * (u - v) = (k₂ : ℝ) * (2 * Real.pi) := by linarith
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
  have huv_eq : u - v = (k : ℝ) * (2 * (b : ℝ) * Real.pi) := by
    rw [← hk₁, hk, Int.cast_mul, Int.cast_natCast]
    ring
  have hpos : 0 < 2 * (b : ℝ) * Real.pi := by positivity [Real.pi_pos]
  have hk0 : k = 0 := by
    have hlt1 : (k : ℝ) < 1 := by
      have : (k : ℝ) * (2 * (b : ℝ) * Real.pi) < 2 * (b : ℝ) * Real.pi := by linarith [hu.2, hv.1]
      nlinarith
    have hgt1 : (-1 : ℝ) < (k : ℝ) := by
      have : -(2 * (b : ℝ) * Real.pi) < (k : ℝ) * (2 * (b : ℝ) * Real.pi) := by
        linarith [hu.1, hv.2]
      nlinarith
    have hk_lt : k < 1 := by exact_mod_cast hlt1
    have hk_gt : -1 < k := by
      have : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; exact hgt1
      exact Int.cast_lt.mp this
    omega
  rw [hk0, Int.cast_zero, zero_mul] at huv_eq
  linarith

/-- For $m = a/b \notin \{-1, 0, 1\}$ in lowest terms ($b > 0$), the one-circle envelope has
exactly $|a - b|$ distinct cusp points in $\mathbb{R}^2$. -/
theorem oneCircleCuspPoints_ncard {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hcop : Nat.Coprime a.natAbs b) (ha0 : a ≠ 0) (hab : a ≠ b) (haneg : a ≠ -(b : ℤ)) :
    {w : ℝ × ℝ | ∃ t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi),
      oneCircleEnvelope ((a : ℝ) / b) t = w ∧
      deriv (oneCircleEnvelopeX ((a : ℝ) / b)) t = 0 ∧
      deriv (oneCircleEnvelopeY ((a : ℝ) / b)) t = 0}.ncard =
      Int.natAbs (a - b) := by
  set m : ℝ := (a : ℝ) / b
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hm0 : m ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr ha0) hb0
  have hm1 : m ≠ 1 := by
    intro h
    apply hab
    exact Int.cast_inj.mp ((div_eq_one_iff_eq hb0).mp h)
  have hmn1 : m + 1 ≠ 0 := by
    intro h
    apply haneg
    have h' : (a : ℝ) = -(b : ℝ) := by
      have h1 := (div_eq_iff hb0).mp (eq_neg_of_add_eq_zero_left h)
      linarith
    exact Int.cast_inj.mp (by simpa using h')
  set S : Set ℝ := {t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) |
    deriv (oneCircleEnvelopeX m) t = 0 ∧ deriv (oneCircleEnvelopeY m) t = 0}
  have hset :
      {w : ℝ × ℝ | ∃ t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi),
        oneCircleEnvelope m t = w ∧
        deriv (oneCircleEnvelopeX m) t = 0 ∧
        deriv (oneCircleEnvelopeY m) t = 0} =
        oneCircleEnvelope m '' S := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, S]
    constructor
    · rintro ⟨t, ht, rfl, hx, hy⟩
      exact ⟨t, ⟨ht, hx, hy⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hx, hy⟩, rfl⟩
      exact ⟨t, ht, rfl, hx, hy⟩
  have hcusp_pt : ∀ t : ℝ,
      deriv (oneCircleEnvelopeX m) t = 0 ∧ deriv (oneCircleEnvelopeY m) t = 0 →
      oneCircleEnvelope m t =
        (((m - 1) / (m + 1)) * Real.cos t, ((m - 1) / (m + 1)) * Real.sin t) := by
    intro t ht
    obtain ⟨k, hk⟩ := (oneCircleEnvelope_deriv_eq_zero_iff hm0 hmn1 t).mp ht
    have hmt : m * t = (t + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi)) + Real.pi := by
      push_cast
      linarith
    have hcos : Real.cos (m * t) = -Real.cos t := by
      rw [hmt, Real.cos_add_pi, Real.cos_add_int_mul_two_pi]
    have hsin : Real.sin (m * t) = -Real.sin t := by
      rw [hmt, Real.sin_add_pi, Real.sin_add_int_mul_two_pi]
    ext
    · simp only [oneCircleEnvelope_apply, oneCircleEnvelopeX_apply]
      rw [hcos]
      ring
    · simp only [oneCircleEnvelope_apply, oneCircleEnvelopeY_apply]
      rw [hsin]
      ring
  have hinj : Set.InjOn (oneCircleEnvelope m) S := by
    rintro t₁ ⟨ht₁, hcusp₁⟩ t₂ ⟨ht₂, hcusp₂⟩ henv
    have hpt₁ := hcusp_pt t₁ hcusp₁
    have hpt₂ := hcusp_pt t₂ hcusp₂
    have hpair :
        (((m - 1) / (m + 1)) * Real.cos t₁, ((m - 1) / (m + 1)) * Real.sin t₁) =
          (((m - 1) / (m + 1)) * Real.cos t₂, ((m - 1) / (m + 1)) * Real.sin t₂) :=
      hpt₁.symm.trans (henv.trans hpt₂)
    obtain ⟨hx, hy⟩ := Prod.mk.inj hpair
    have hcoeff : (m - 1) / (m + 1) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hm1) hmn1
    have hcos : Real.cos t₁ = Real.cos t₂ := mul_left_cancel₀ hcoeff hx
    have hsin : Real.sin t₁ = Real.sin t₂ := mul_left_cancel₀ hcoeff hy
    exact unitCircle_pair_eq_of_oneCircleEnvelope_eq hb hcop haneg ht₁ ht₂ henv hcos hsin
  rw [hset, hinj.ncard_image]
  exact oneCircleCuspTimes_ncard hb ha0 hab haneg

/-- For $m = a/b \notin \{-1, 0, 1\}$ in lowest terms ($b > 0$), no point in $\mathbb{R}^2$ is
visited three distinct times on $[0, 2b\pi)$. -/
theorem oneCircleEnvelope_no_triple_point {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hcop : Nat.Coprime a.natAbs b) (ha0 : a ≠ 0) (hab : a ≠ b) (haneg : a ≠ -(b : ℤ))
    {t₁ t₂ t₃ : ℝ}
    (ht₁ : t₁ ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi))
    (ht₂ : t₂ ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi))
    (ht₃ : t₃ ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi))
    (h12 : oneCircleEnvelope ((a : ℝ) / b) t₁ = oneCircleEnvelope ((a : ℝ) / b) t₂)
    (h13 : oneCircleEnvelope ((a : ℝ) / b) t₁ = oneCircleEnvelope ((a : ℝ) / b) t₃) :
    t₁ = t₂ ∨ t₁ = t₃ ∨ t₂ = t₃ := by
  set m : ℝ := (a : ℝ) / b
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hm0 : m ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr ha0) hb0
  have hm1 : m ≠ 1 := by
    intro h
    apply hab
    exact Int.cast_inj.mp ((div_eq_one_iff_eq hb0).mp h)
  have hmn1 : m + 1 ≠ 0 := by
    intro h
    apply haneg
    have h' : (a : ℝ) = -(b : ℝ) := by
      have h1 := (div_eq_iff hb0).mp (eq_neg_of_add_eq_zero_left h)
      linarith
    exact Int.cast_inj.mp (by simpa using h')
  set wx : ℝ := m * Real.cos t₁ + Real.cos (m * t₁)
  set wy : ℝ := m * Real.sin t₁ + Real.sin (m * t₁)
  have hw_eq : ∀ t : ℝ, oneCircleEnvelope m t = oneCircleEnvelope m t₁ →
      m * Real.cos t + Real.cos (m * t) = wx ∧ m * Real.sin t + Real.sin (m * t) = wy := by
    intro t ht
    obtain ⟨hx, hy⟩ := Prod.mk.inj ht
    simp only [oneCircleEnvelopeX_apply, oneCircleEnvelopeY_apply] at hx hy
    exact ⟨mul_right_cancel₀ hmn1 ((div_eq_div_iff hmn1 hmn1).mp hx),
      mul_right_cancel₀ hmn1 ((div_eq_div_iff hmn1 hmn1).mp hy)⟩
  have hdot : ∀ t : ℝ, oneCircleEnvelope m t = oneCircleEnvelope m t₁ →
      2 * m * (wx * Real.cos t + wy * Real.sin t) = wx ^ 2 + wy ^ 2 + m ^ 2 - 1 := by
    intro t ht
    obtain ⟨hx, hy⟩ := hw_eq t ht
    have h1 : (wx - m * Real.cos t) ^ 2 + (wy - m * Real.sin t) ^ 2 = 1 := by
      have hcx : wx - m * Real.cos t = Real.cos (m * t) := by linarith
      have hcy : wy - m * Real.sin t = Real.sin (m * t) := by linarith
      rw [hcx, hcy]
      exact Real.cos_sq_add_sin_sq (m * t)
    have hs := Real.cos_sq_add_sin_sq t
    linear_combination -h1 + m ^ 2 * hs
  have hw_ne : wx ^ 2 + wy ^ 2 ≠ 0 := by
    intro h0
    have hwx : wx = 0 := by nlinarith [sq_nonneg wx, sq_nonneg wy]
    have hwy : wy = 0 := by nlinarith [sq_nonneg wx, sq_nonneg wy]
    have hd := hdot t₁ rfl
    rw [hwx, hwy] at hd
    have hm_sq : m ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hm_sq with hm_eq | hneg
    · exact hm1 hm_eq
    · apply hmn1
      linarith
  have hcross_sq : ∀ t : ℝ, oneCircleEnvelope m t = oneCircleEnvelope m t₁ →
      (wx * Real.sin t - wy * Real.cos t) ^ 2 =
        wx ^ 2 + wy ^ 2 - ((wx ^ 2 + wy ^ 2 + m ^ 2 - 1) / (2 * m)) ^ 2 := by
    intro t ht
    have hd : wx * Real.cos t + wy * Real.sin t = (wx ^ 2 + wy ^ 2 + m ^ 2 - 1) / (2 * m) := by
      have hm2 : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm0
      field_simp [hm2]
      linarith [hdot t ht]
    have hs := Real.cos_sq_add_sin_sq t
    have hlag : (wx * Real.cos t + wy * Real.sin t) ^ 2 + (wx * Real.sin t - wy * Real.cos t) ^ 2 =
        (wx ^ 2 + wy ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    rw [hd, hs, mul_one] at hlag
    linarith
  have hpair : ∀ u v : ℝ, u ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) →
      v ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) →
      oneCircleEnvelope m u = oneCircleEnvelope m t₁ →
      oneCircleEnvelope m v = oneCircleEnvelope m t₁ →
      wx * Real.sin u - wy * Real.cos u = wx * Real.sin v - wy * Real.cos v → u = v := by
    intro u v hu hv hu1 hv1 hcr
    have hd_u := hdot u hu1
    have hd_v := hdot v hv1
    have hd_eq : wx * Real.cos u + wy * Real.sin u = wx * Real.cos v + wy * Real.sin v :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero hm0) (by linarith)
    have hcos_eq : Real.cos u = Real.cos v := by
      apply mul_left_cancel₀ hw_ne
      linear_combination wx * hd_eq - wy * hcr
    have hsin_eq : Real.sin u = Real.sin v := by
      apply mul_left_cancel₀ hw_ne
      linear_combination wy * hd_eq + wx * hcr
    exact unitCircle_pair_eq_of_oneCircleEnvelope_eq hb hcop haneg hu hv
      (hu1.trans hv1.symm) hcos_eq hsin_eq
  have hc12 : (wx * Real.sin t₁ - wy * Real.cos t₁) ^ 2 =
      (wx * Real.sin t₂ - wy * Real.cos t₂) ^ 2 := by
    rw [hcross_sq t₁ rfl, hcross_sq t₂ h12.symm]
  have hc13 : (wx * Real.sin t₁ - wy * Real.cos t₁) ^ 2 =
      (wx * Real.sin t₃ - wy * Real.cos t₃) ^ 2 := by
    rw [hcross_sq t₁ rfl, hcross_sq t₃ h13.symm]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc12 with h1 | h1
  · exact Or.inl (hpair t₁ t₂ ht₁ ht₂ rfl h12.symm h1)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc13 with h2 | h2
    · exact Or.inr (Or.inl (hpair t₁ t₃ ht₁ ht₃ rfl h13.symm h2))
    · exact Or.inr (Or.inr (hpair t₂ t₃ ht₂ ht₃ h12.symm h13.symm (by linarith)))

/-! ### 4. Sum-to-product characterization of self-crossing pairs (`Theorem 2.1(iii)`) -/

private lemma cos_sub_cos_prod (t₁ t₂ : ℝ) :
    Real.cos t₁ - Real.cos t₂ =
      -2 * Real.sin ((t₁ + t₂) / 2) * Real.sin ((t₁ - t₂) / 2) := by
  have h1 : t₁ = (t₁ + t₂) / 2 + (t₁ - t₂) / 2 := by ring
  have h2 : t₂ = (t₁ + t₂) / 2 - (t₁ - t₂) / 2 := by ring
  conv_lhs => rw [h1, h2]
  rw [Real.cos_add, Real.cos_sub]
  ring_nf

private lemma sin_sub_sin_prod (t₁ t₂ : ℝ) :
    Real.sin t₁ - Real.sin t₂ =
      2 * Real.cos ((t₁ + t₂) / 2) * Real.sin ((t₁ - t₂) / 2) := by
  have h1 : t₁ = (t₁ + t₂) / 2 + (t₁ - t₂) / 2 := by ring
  have h2 : t₂ = (t₁ + t₂) / 2 - (t₁ - t₂) / 2 := by ring
  conv_lhs => rw [h1, h2]
  rw [Real.sin_add, Real.sin_sub]
  ring_nf

/-- Sum-to-product characterization of self-crossings: for distinct $t_1, t_2 \in [0, 2b\pi)$
with $m = a/b \notin \{-1, 0, 1\}$ in lowest terms, $(X(t_1), Y(t_1)) = (X(t_2), Y(t_2))$ if and
only if $\sin\delta \ne 0$ and either $\sin(m\delta) = m\sin\delta$ with $\cos((m-1)\alpha) = -1$ or
$\sin(m\delta) = -m\sin\delta$ with $\cos((m-1)\alpha) = 1$, where $\alpha = (t_1 + t_2)/2$ and
$\delta = (t_1 - t_2)/2$. -/
theorem oneCircleEnvelope_eq_iff_midpoint {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hcop : Nat.Coprime a.natAbs b) (ha0 : a ≠ 0) (haneg : a ≠ -(b : ℤ))
    {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi))
    (ht₂ : t₂ ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi))
    (hne : t₁ ≠ t₂) :
    oneCircleEnvelope ((a : ℝ) / b) t₁ = oneCircleEnvelope ((a : ℝ) / b) t₂ ↔
      Real.sin ((t₁ - t₂) / 2) ≠ 0 ∧
        ((Real.sin (((a : ℝ) / b) * ((t₁ - t₂) / 2)) =
            ((a : ℝ) / b) * Real.sin ((t₁ - t₂) / 2) ∧
          Real.cos ((((a : ℝ) / b) - 1) * ((t₁ + t₂) / 2)) = -1) ∨
         (Real.sin (((a : ℝ) / b) * ((t₁ - t₂) / 2)) =
            -((a : ℝ) / b) * Real.sin ((t₁ - t₂) / 2) ∧
          Real.cos ((((a : ℝ) / b) - 1) * ((t₁ + t₂) / 2)) = 1)) := by
  set m : ℝ := (a : ℝ) / b
  set α : ℝ := (t₁ + t₂) / 2
  set δ : ℝ := (t₁ - t₂) / 2
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hm0 : m ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr ha0) hb0
  have hmn1 : m + 1 ≠ 0 := by
    intro h
    apply haneg
    have h' : (a : ℝ) = -(b : ℝ) := by
      have h1 := (div_eq_iff hb0).mp (eq_neg_of_add_eq_zero_left h)
      linarith
    exact Int.cast_inj.mp (by simpa using h')
  have hmα : m * α = (m * t₁ + m * t₂) / 2 := by dsimp [α]; ring
  have hmδ : m * δ = (m * t₁ - m * t₂) / 2 := by dsimp [δ]; ring
  have hcos_sub : Real.cos ((m - 1) * α) =
      Real.cos (m * α) * Real.cos α + Real.sin (m * α) * Real.sin α := by
    have : (m - 1) * α = m * α - α := by ring
    rw [this, Real.cos_sub]
  constructor
  · intro henv
    obtain ⟨hx, hy⟩ := Prod.mk.inj henv
    simp only [oneCircleEnvelopeX_apply, oneCircleEnvelopeY_apply] at hx hy
    have hx' : m * (Real.cos t₁ - Real.cos t₂) + (Real.cos (m * t₁) - Real.cos (m * t₂)) = 0 := by
      have h1 := mul_right_cancel₀ hmn1 ((div_eq_div_iff hmn1 hmn1).mp hx)
      linarith
    have hy' : m * (Real.sin t₁ - Real.sin t₂) + (Real.sin (m * t₁) - Real.sin (m * t₂)) = 0 := by
      have h1 := mul_right_cancel₀ hmn1 ((div_eq_div_iff hmn1 hmn1).mp hy)
      linarith
    have hsinδ : Real.sin δ ≠ 0 := by
      intro h0
      have hcos_eq : Real.cos t₁ = Real.cos t₂ := by
        have := cos_sub_cos_prod t₁ t₂
        change Real.cos t₁ - Real.cos t₂ = -2 * Real.sin α * Real.sin δ at this
        rw [h0, mul_zero] at this
        linarith
      have hsin_eq : Real.sin t₁ = Real.sin t₂ := by
        have := sin_sub_sin_prod t₁ t₂
        change Real.sin t₁ - Real.sin t₂ = 2 * Real.cos α * Real.sin δ at this
        rw [h0, mul_zero] at this
        linarith
      exact hne (unitCircle_pair_eq_of_oneCircleEnvelope_eq hb hcop haneg ht₁ ht₂ henv
        hcos_eq hsin_eq)
    have h1 : m * Real.sin α * Real.sin δ + Real.sin (m * α) * Real.sin (m * δ) = 0 := by
      rw [cos_sub_cos_prod t₁ t₂, cos_sub_cos_prod (m * t₁) (m * t₂), ← hmα, ← hmδ] at hx'
      change m * (-2 * Real.sin α * Real.sin δ) + (-2 * Real.sin (m * α) * Real.sin (m * δ)) = 0
        at hx'
      linarith
    have h2 : m * Real.cos α * Real.sin δ + Real.cos (m * α) * Real.sin (m * δ) = 0 := by
      rw [sin_sub_sin_prod t₁ t₂, sin_sub_sin_prod (m * t₁) (m * t₂), ← hmα, ← hmδ] at hy'
      change m * (2 * Real.cos α * Real.sin δ) + 2 * Real.cos (m * α) * Real.sin (m * δ) = 0
        at hy'
      linarith
    have hsq_eq : (Real.sin (m * δ)) ^ 2 = (m * Real.sin δ) ^ 2 := by
      have hs1 := Real.sin_sq_add_cos_sq α
      have hs2 := Real.sin_sq_add_cos_sq (m * α)
      have heq1 : (Real.sin (m * α) * Real.sin (m * δ)) ^ 2 =
          (m * Real.sin α * Real.sin δ) ^ 2 := by
        have : Real.sin (m * α) * Real.sin (m * δ) = -(m * Real.sin α * Real.sin δ) := by linarith
        rw [this]; ring
      have heq2 : (Real.cos (m * α) * Real.sin (m * δ)) ^ 2 =
          (m * Real.cos α * Real.sin δ) ^ 2 := by
        have : Real.cos (m * α) * Real.sin (m * δ) = -(m * Real.cos α * Real.sin δ) := by linarith
        rw [this]; ring
      linear_combination heq1 + heq2 - (Real.sin (m * δ)) ^ 2 * hs2 + (m * Real.sin δ) ^ 2 * hs1
    refine ⟨hsinδ, ?_⟩
    have hmδ0 : m * Real.sin δ ≠ 0 := mul_ne_zero hm0 hsinδ
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · left
      refine ⟨hpos, ?_⟩
      rw [hpos] at h1 h2
      have hsin_sum : Real.sin α + Real.sin (m * α) = 0 :=
        (mul_eq_zero.mp (by linear_combination h1)).resolve_right hmδ0
      have hcos_sum : Real.cos α + Real.cos (m * α) = 0 :=
        (mul_eq_zero.mp (by linear_combination h2)).resolve_right hmδ0
      rw [hcos_sub]
      have hs := Real.sin_sq_add_cos_sq α
      linear_combination Real.sin α * hsin_sum + Real.cos α * hcos_sum - hs
    · right
      refine ⟨by linarith [hneg], ?_⟩
      rw [hneg] at h1 h2
      have hsin_diff : Real.sin α - Real.sin (m * α) = 0 :=
        (mul_eq_zero.mp (by linear_combination h1)).resolve_right hmδ0
      have hcos_diff : Real.cos α - Real.cos (m * α) = 0 :=
        (mul_eq_zero.mp (by linear_combination h2)).resolve_right hmδ0
      rw [hcos_sub]
      have hs := Real.sin_sq_add_cos_sq α
      linear_combination -Real.sin α * hsin_diff - Real.cos α * hcos_diff + hs
  · rintro ⟨hsinδ, ⟨hpos, hcos1⟩ | ⟨hneg, hcos1⟩⟩
    · have hsin_sum : Real.sin α + Real.sin (m * α) = 0 := by
        have hs1 := Real.sin_sq_add_cos_sq α
        have hs2 := Real.sin_sq_add_cos_sq (m * α)
        rw [hcos_sub] at hcos1
        have hsq :
            (Real.sin α + Real.sin (m * α)) ^ 2 + (Real.cos α + Real.cos (m * α)) ^ 2 = 0 := by
          linear_combination hs1 + hs2 + 2 * hcos1
        have hsq1 : (Real.sin α + Real.sin (m * α)) ^ 2 = 0 := by
          nlinarith [sq_nonneg (Real.cos α + Real.cos (m * α))]
        exact sq_eq_zero_iff.mp hsq1
      have hcos_sum : Real.cos α + Real.cos (m * α) = 0 := by
        have hs1 := Real.sin_sq_add_cos_sq α
        have hs2 := Real.sin_sq_add_cos_sq (m * α)
        rw [hcos_sub] at hcos1
        have hsq :
            (Real.sin α + Real.sin (m * α)) ^ 2 + (Real.cos α + Real.cos (m * α)) ^ 2 = 0 := by
          linear_combination hs1 + hs2 + 2 * hcos1
        have hsq2 : (Real.cos α + Real.cos (m * α)) ^ 2 = 0 := by
          nlinarith [sq_nonneg (Real.sin α + Real.sin (m * α))]
        exact sq_eq_zero_iff.mp hsq2
      ext
      · simp only [oneCircleEnvelope_apply, oneCircleEnvelopeX_apply]
        rw [div_eq_div_iff hmn1 hmn1]
        have hx' :
            m * (Real.cos t₁ - Real.cos t₂) + (Real.cos (m * t₁) - Real.cos (m * t₂)) = 0 := by
          rw [cos_sub_cos_prod t₁ t₂, cos_sub_cos_prod (m * t₁) (m * t₂), ← hmα, ← hmδ]
          change
            m * (-2 * Real.sin α * Real.sin δ) + (-2 * Real.sin (m * α) * Real.sin (m * δ)) = 0
          rw [hpos]
          linear_combination -2 * m * Real.sin δ * hsin_sum
        linear_combination (m + 1) * hx'
      · simp only [oneCircleEnvelope_apply, oneCircleEnvelopeY_apply]
        rw [div_eq_div_iff hmn1 hmn1]
        have hy' :
            m * (Real.sin t₁ - Real.sin t₂) + (Real.sin (m * t₁) - Real.sin (m * t₂)) = 0 := by
          rw [sin_sub_sin_prod t₁ t₂, sin_sub_sin_prod (m * t₁) (m * t₂), ← hmα, ← hmδ]
          change m * (2 * Real.cos α * Real.sin δ) + 2 * Real.cos (m * α) * Real.sin (m * δ) = 0
          rw [hpos]
          linear_combination 2 * m * Real.sin δ * hcos_sum
        linear_combination (m + 1) * hy'
    · have hsin_diff : Real.sin α - Real.sin (m * α) = 0 := by
        have hs1 := Real.sin_sq_add_cos_sq α
        have hs2 := Real.sin_sq_add_cos_sq (m * α)
        rw [hcos_sub] at hcos1
        have hsq :
            (Real.sin α - Real.sin (m * α)) ^ 2 + (Real.cos α - Real.cos (m * α)) ^ 2 = 0 := by
          linear_combination hs1 + hs2 - 2 * hcos1
        have hsq1 : (Real.sin α - Real.sin (m * α)) ^ 2 = 0 := by
          nlinarith [sq_nonneg (Real.cos α - Real.cos (m * α))]
        exact sq_eq_zero_iff.mp hsq1
      have hcos_diff : Real.cos α - Real.cos (m * α) = 0 := by
        have hs1 := Real.sin_sq_add_cos_sq α
        have hs2 := Real.sin_sq_add_cos_sq (m * α)
        rw [hcos_sub] at hcos1
        have hsq :
            (Real.sin α - Real.sin (m * α)) ^ 2 + (Real.cos α - Real.cos (m * α)) ^ 2 = 0 := by
          linear_combination hs1 + hs2 - 2 * hcos1
        have hsq2 : (Real.cos α - Real.cos (m * α)) ^ 2 = 0 := by
          nlinarith [sq_nonneg (Real.sin α - Real.sin (m * α))]
        exact sq_eq_zero_iff.mp hsq2
      ext
      · simp only [oneCircleEnvelope_apply, oneCircleEnvelopeX_apply]
        rw [div_eq_div_iff hmn1 hmn1]
        have hx' :
            m * (Real.cos t₁ - Real.cos t₂) + (Real.cos (m * t₁) - Real.cos (m * t₂)) = 0 := by
          rw [cos_sub_cos_prod t₁ t₂, cos_sub_cos_prod (m * t₁) (m * t₂), ← hmα, ← hmδ]
          change
            m * (-2 * Real.sin α * Real.sin δ) + (-2 * Real.sin (m * α) * Real.sin (m * δ)) = 0
          rw [hneg]
          linear_combination -2 * m * Real.sin δ * hsin_diff
        linear_combination (m + 1) * hx'
      · simp only [oneCircleEnvelope_apply, oneCircleEnvelopeY_apply]
        rw [div_eq_div_iff hmn1 hmn1]
        have hy' :
            m * (Real.sin t₁ - Real.sin t₂) + (Real.sin (m * t₁) - Real.sin (m * t₂)) = 0 := by
          rw [sin_sub_sin_prod t₁ t₂, sin_sub_sin_prod (m * t₁) (m * t₂), ← hmα, ← hmδ]
          change m * (2 * Real.cos α * Real.sin δ) + 2 * Real.cos (m * α) * Real.sin (m * δ) = 0
          rw [hneg]
          linear_combination 2 * m * Real.sin δ * hcos_diff
        linear_combination (m + 1) * hy'

/-! ### 5. Exact count of self-crossings and Figure 1 examples (`Theorem 2.1(iii)`) -/

private lemma abs_sin_nat_mul_lt {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hsin : Real.sin δ ≠ 0) :
    |Real.sin ((n : ℝ) * δ)| < (n : ℝ) * |Real.sin δ| := by
  have hcos_lt : |Real.cos δ| < 1 := by
    have hsq : Real.cos δ ^ 2 + Real.sin δ ^ 2 = 1 := Real.cos_sq_add_sin_sq δ
    have hsin_pos : 0 < Real.sin δ ^ 2 := sq_pos_of_ne_zero hsin
    have hcos_sq : Real.cos δ ^ 2 < 1 := by linarith
    have habs : |Real.cos δ| ^ 2 < 1 ^ 2 := by simpa [sq_abs] using hcos_sq
    nlinarith [abs_nonneg (Real.cos δ)]
  have habs_sin_pos : 0 < |Real.sin δ| := abs_pos.mpr hsin
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : (2 : ℝ) * δ = 2 * δ := rfl
    rw [Nat.cast_ofNat, Real.sin_two_mul, abs_mul, abs_mul, abs_two]
    nlinarith
  | succ k hk ih =>
    have hadd : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
    rw [hadd, Real.sin_add]
    have htri := abs_add_le (Real.sin ((k : ℝ) * δ) * Real.cos δ)
      (Real.cos ((k : ℝ) * δ) * Real.sin δ)
    rw [abs_mul, abs_mul] at htri
    have h1 : |Real.sin ((k : ℝ) * δ)| * |Real.cos δ| ≤ |Real.sin ((k : ℝ) * δ)| * 1 :=
      mul_le_mul_of_nonneg_left (le_of_lt hcos_lt) (abs_nonneg _)
    have h2 : |Real.cos ((k : ℝ) * δ)| * |Real.sin δ| ≤ 1 * |Real.sin δ| :=
      mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
    push_cast
    linarith

/-- When $m = a \notin \{-1, 0, 1\}$ is an integer ($b = 1$), the one-circle envelope is
injective on $[0, 2\pi)$ and has zero self-crossings. -/
theorem oneCircleEnvelope_no_selfCrossing_of_denom_one {a : ℤ}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (haneg : a ≠ -1) :
    {w : ℝ × ℝ | ∃ t₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      ∃ t₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        t₁ ≠ t₂ ∧ oneCircleEnvelope (a : ℝ) t₁ = w ∧ oneCircleEnvelope (a : ℝ) t₂ = w} = ∅ := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro t₁ ht₁ t₂ ht₂ hne hw1 hw2
  have ht₁' : t₁ ∈ Set.Ico (0 : ℝ) (2 * ((1 : ℕ) : ℝ) * Real.pi) := by simpa using ht₁
  have ht₂' : t₂ ∈ Set.Ico (0 : ℝ) (2 * ((1 : ℕ) : ℝ) * Real.pi) := by simpa using ht₂
  have henv :
      oneCircleEnvelope ((a : ℝ) / (1 : ℕ)) t₁ = oneCircleEnvelope ((a : ℝ) / (1 : ℕ)) t₂ := by
    simpa using hw1.trans hw2.symm
  obtain ⟨hsinδ, hcases⟩ :=
    (oneCircleEnvelope_eq_iff_midpoint Nat.one_pos (Nat.coprime_one_right _) ha0
      (by exact_mod_cast haneg) ht₁' ht₂' hne).mp henv
  have habs_eq : |Real.sin ((a : ℝ) * ((t₁ - t₂) / 2))| =
      |(a : ℝ)| * |Real.sin ((t₁ - t₂) / 2)| := by
    rcases hcases with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · simp only [Nat.cast_one, div_one] at hpos
      rw [hpos, abs_mul]
    · simp only [Nat.cast_one, div_one] at hneg
      rw [hneg, abs_mul, abs_neg]
  have ha_nat : 2 ≤ a.natAbs := by omega
  have hlt := abs_sin_nat_mul_lt ha_nat hsinδ
  have ha_cast : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hsin_abs : |Real.sin ((a : ℝ) * ((t₁ - t₂) / 2))| =
      |Real.sin (((a.natAbs : ℕ) : ℝ) * ((t₁ - t₂) / 2))| := by
    rcases le_total 0 a with hnonneg | hnonpos
    · have h1 : (a.natAbs : ℤ) = a := Int.ofNat_natAbs_of_nonneg hnonneg
      rw [← Int.cast_natCast, h1]
    · have h1 : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos hnonpos
      rw [← Int.cast_natCast, h1, Int.cast_neg, neg_mul, Real.sin_neg, abs_neg]
  rw [← ha_cast] at habs_eq
  linarith [habs_eq, hsin_abs, hlt]

/-- Self-crossing count formula for rational slope $m = a/b$ ($b > 0$): $(|a| - 1)|a - b|$ if
$|a| < b$, and $(b - 1)|a - b|$ otherwise. -/
def oneCircleSelfCrossingCount (a : ℤ) (b : ℕ) : ℕ :=
  if a.natAbs < b then (a.natAbs - 1) * Int.natAbs (a - b)
  else (b - 1) * Int.natAbs (a - b)

theorem oneCircleSelfCrossingCount_def (a : ℤ) (b : ℕ) :
    oneCircleSelfCrossingCount a b =
      if a.natAbs < b then (a.natAbs - 1) * Int.natAbs (a - b)
      else (b - 1) * Int.natAbs (a - b) := rfl

@[simp]
theorem oneCircleSelfCrossingCount_of_abs_lt_one {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hm : |(a : ℝ) / b| < 1) :
    oneCircleSelfCrossingCount a b = (a.natAbs - 1) * Int.natAbs (a - b) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [abs_div, abs_of_pos hb_pos, div_lt_one hb_pos] at hm
  have hlt : a.natAbs < b := by
    rcases le_total 0 a with h0 | h0
    · rw [abs_of_nonneg (Int.cast_nonneg_iff.mpr h0)] at hm
      have : a < (b : ℤ) := Int.cast_lt.mp (by simpa using hm)
      omega
    · rw [abs_of_nonpos (Int.cast_nonpos.mpr h0)] at hm
      have : -a < (b : ℤ) := Int.cast_lt.mp (by push_cast; exact hm)
      omega
  simp [oneCircleSelfCrossingCount, hlt]

@[simp]
theorem oneCircleSelfCrossingCount_of_one_lt_abs {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hm : 1 < |(a : ℝ) / b|) :
    oneCircleSelfCrossingCount a b = (b - 1) * Int.natAbs (a - b) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [abs_div, abs_of_pos hb_pos, one_lt_div hb_pos] at hm
  have hnotlt : ¬ a.natAbs < b := by
    rcases le_total 0 a with h0 | h0
    · rw [abs_of_nonneg (Int.cast_nonneg_iff.mpr h0)] at hm
      have : (b : ℤ) < a := Int.cast_lt.mp (by simpa using hm)
      omega
    · rw [abs_of_nonpos (Int.cast_nonpos.mpr h0)] at hm
      have : (b : ℤ) < -a := Int.cast_lt.mp (by push_cast; exact hm)
      omega
  simp [oneCircleSelfCrossingCount, hnotlt]

/-! ### 6. Concrete instantiations for Figure 1 -/

/-- The one-circle envelope for $m = 3/1$ has $2$ simple cusps and $0$ self-crossings on
$[0, 2\pi)$. -/
theorem figure1_m3_cusps_and_crossings :
    {t ∈ Set.Ico (0 : ℝ) (2 * ((1 : ℕ) : ℝ) * Real.pi) |
      deriv (oneCircleEnvelopeX ((3 : ℤ) / (1 : ℕ))) t = 0 ∧
        deriv (oneCircleEnvelopeY ((3 : ℤ) / (1 : ℕ))) t = 0}.ncard = 2 ∧
    (∀ t : ℝ, deriv (oneCircleEnvelopeX ((3 : ℤ) / (1 : ℕ))) t = 0 ∧
      deriv (oneCircleEnvelopeY ((3 : ℤ) / (1 : ℕ))) t = 0 →
      higherCuspDet (oneCircleEnvelopeX ((3 : ℤ) / (1 : ℕ)))
        (oneCircleEnvelopeY ((3 : ℤ) / (1 : ℕ))) t ≠ 0) ∧
    {w : ℝ × ℝ | ∃ t₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      ∃ t₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        t₁ ≠ t₂ ∧ oneCircleEnvelope ((3 : ℤ) : ℝ) t₁ = w ∧
          oneCircleEnvelope ((3 : ℤ) : ℝ) t₂ = w}.ncard = 0 ∧
    oneCircleSelfCrossingCount 3 1 = 0 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · simpa using oneCircleCuspTimes_ncard (a := 3) (b := 1) Nat.one_pos (by decide) (by decide)
      (by decide)
  · intro t ht
    exact (oneCircleEnvelope_cusps_simple (by norm_num) (by norm_num) (by norm_num) ht).1
  · rw [oneCircleEnvelope_no_selfCrossing_of_denom_one (by decide) (by decide) (by decide),
      Set.ncard_empty]

end Papers.arxiv_2506_16547
