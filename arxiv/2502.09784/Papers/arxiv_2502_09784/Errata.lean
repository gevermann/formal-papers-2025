module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2502_09784.WindingAndIndex

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Formalization Notes: Counterexamples and Intended-Domain Witnesses (`arXiv:2502.09784v1`)

This module provides compiling counterexamples on genuine smooth Jordan curves to the two
discrepancies recorded in `README.md#formalization-notes` for `arXiv:2502.09784v1`, together
with intended-domain non-vacuity witnesses for the main theorems:

1. **Counterexample to unoriented Proposition `\label{oct25p1}`** (`main.tex`, lines 2667–2671):
   the clockwise unit circle `γ(t) = exp (-t * I)` on `[0, 2π]` is a smooth (hence piecewise
   smooth) parameterized Jordan curve with `0 ∈ curveIn γ 0 (2π)` (so `jordanCurveIndex = 1`), yet
   `TauCeti.Contour.windingNumber γ 0 (2π) 0 = -1 ≠ 1`.
2. **Counterexample to the stated parity of Corollary `\label{aug08c1}`** (`main.tex`, lines
   2200–2225): the standard unit circle `γ(t) = exp (t * I)` on `[0, 2π]` crossed horizontally by
   the real axis from `ζ₀ = -2` through `ζ₁ = -1` (one crossing, `N = 2`, even) to `ζ₂ = 0` gives
   `ind(ζ₂; γ) = 1 = 1 - ind(ζ₀; γ)` — the opposite of the printed even/odd parity in Corollary
   `\label{aug08c1}` (`counterexample_aug08c1_even_N_flips_index` formalizes this `N = 2` witness).
3. **Intended-domain witness for positively oriented Proposition `\label{oct25p1}`**: the standard
   counterclockwise unit circle `γ(t) = exp (t * I)` on `[0, 2π]` satisfies every hypothesis of
   both `IsParamJordanCurve.windingNumber_eq_jordanCurveIndex_of_jordanSign_eq_one` and
   `IsParamJordanCurve.windingNumber_eq_jordanCurveIndex_of_inward_normal` (at smooth parameter
   `t₀ = π` with inward normal ray `(unitCirclePos π, unitCirclePos π + (1 / 2) • (I * γ'(π))]`),
   giving `windingNumber γ 0 (2π) 0 = 1 = jordanCurveIndex γ 0 (2π) 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

open Metric Set Topology

/-! ### 1. Positive and negative unit circle witnesses -/

/-- The standard counterclockwise unit circle `t ↦ exp (t * I)` on `[0, 2π]`. -/
def unitCirclePos (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

/-- The clockwise unit circle `t ↦ exp (-t * I)` on `[0, 2π]`. -/
def unitCircleNeg (t : ℝ) : ℂ := Complex.exp (-(t * Complex.I))

theorem unitCirclePos_def (t : ℝ) : unitCirclePos t = Complex.exp (t * Complex.I) := by rfl

theorem unitCircleNeg_def (t : ℝ) : unitCircleNeg t = Complex.exp (-(t * Complex.I)) := by rfl

private lemma unitCirclePos_eq : unitCirclePos = fun t : ℝ ↦ Complex.exp (t * Complex.I) :=
  funext unitCirclePos_def

private lemma isParamJordanCurve_unitCirclePos :
    IsParamJordanCurve unitCirclePos 0 (2 * Real.pi) :=
  unitCirclePos_eq.symm ▸ isParamJordanCurve_exp_mul_I.1

private lemma isSmoothPath_unitCirclePos :
    IsSmoothPath unitCirclePos 0 (2 * Real.pi) :=
  unitCirclePos_eq.symm ▸ isParamJordanCurve_exp_mul_I.2

private lemma unitCirclePos_eq_circleMap : unitCirclePos = circleMap (0 : ℂ) 1 := by
  ext t; simp [unitCirclePos_def, circleMap]

private lemma pathCarrier_unitCirclePos :
    pathCarrier unitCirclePos 0 (2 * Real.pi) = Metric.sphere (0 : ℂ) 1 := by
  rw [isParamJordanCurve_unitCirclePos.isParamPath.pathCarrier_eq_image]
  ext z
  simp only [mem_image, Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨t, -, rfl⟩
    simp [unitCirclePos_def]
  · intro hz
    have hz_ne : z ≠ 0 := by intro h0; simp [h0] at hz
    have hexp : Complex.exp (Complex.arg z * Complex.I) = z := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz, Complex.ofReal_one, one_mul] at h
    set θ : ℝ := Complex.arg z
    set t : ℝ := θ - Int.floor (θ / (2 * Real.pi)) * (2 * Real.pi)
    refine ⟨t, ?_, ?_⟩
    · have hfl := Int.floor_le (θ / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (θ / (2 * Real.pi))
      have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
      constructor
      · have := (le_div_iff₀ h2pi).mp hfl; linarith
      · have := (div_lt_iff₀ h2pi).mp hlt; linarith
    · rw [unitCirclePos_def]
      have hsub : (t : ℂ) * Complex.I =
          (θ : ℂ) * Complex.I -
            (Int.floor (θ / (2 * Real.pi)) : ℤ) * (2 * Real.pi * Complex.I) := by
        dsimp only [t]; push_cast; ring
      rw [hsub, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, hexp]

private lemma zero_mem_curveIn_unitCirclePos :
    (0 : ℂ) ∈ curveIn unitCirclePos 0 (2 * Real.pi) := by
  rw [curveIn_eq_jordanInside, pathCarrier_unitCirclePos, TauCeti.mem_jordanInside_iff,
    TauCeti.filledHull_sphere (0 : ℂ) zero_le_one]
  exact ⟨Metric.mem_closedBall_self zero_le_one, by simp⟩

/-! ### 2. Counterexample to unoriented Proposition `\label{oct25p1}` -/

/-- **Counterexample to unoriented Proposition `\label{oct25p1}`** (`arXiv:2502.09784v1`,
`main.tex`, lines 2667–2671): `unitCircleNeg(t) = exp (-t * I)` on `[0, 2π]` is a smooth (hence
piecewise smooth) parameterized Jordan curve with
`0 ∈ metricCompl (pathCarrier unitCircleNeg 0 (2π))`,
`jordanCurveIndex unitCircleNeg 0 (2π) 0 = 1`, and
`TauCeti.Contour.windingNumber unitCircleNeg 0 (2π) 0 = -1 ≠ 1`. -/
theorem counterexample_oct25p1_clockwise_circle :
    IsParamJordanCurve unitCircleNeg 0 (2 * Real.pi) ∧
      IsPiecewiseSmoothPath unitCircleNeg 0 (2 * Real.pi) ∧
      (0 : ℂ) ∈ metricCompl (pathCarrier unitCircleNeg 0 (2 * Real.pi)) ∧
      jordanCurveIndex unitCircleNeg 0 (2 * Real.pi) 0 = 1 ∧
      TauCeti.Contour.windingNumber unitCircleNeg 0 (2 * Real.pi) 0 = -1 ∧
      TauCeti.Contour.windingNumber unitCircleNeg 0 (2 * Real.pi) 0 ≠
        (jordanCurveIndex unitCircleNeg 0 (2 * Real.pi) 0 : ℂ) := by
  have hrev_eq : ∀ t : ℝ, unitCircleNeg t = unitCirclePos (0 + 2 * Real.pi - t) := fun t ↦ by
    rw [unitCircleNeg_def, unitCirclePos_def, zero_add]
    have h : ((2 * Real.pi - t : ℝ) : ℂ) * Complex.I =
        -(t * Complex.I) + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hpos_j := isParamJordanCurve_unitCirclePos
  have hpos_sm := isSmoothPath_unitCirclePos
  have hneg_sm : IsSmoothPath unitCircleNeg 0 (2 * Real.pi) := by
    have heq : unitCircleNeg = fun s : ℝ ↦ Complex.exp (s • (-Complex.I)) := by
      ext s; rw [unitCircleNeg_def, Complex.real_smul]; ring_nf
    have hc : ContDiffOn ℝ 1 (fun s : ℝ ↦ Complex.exp (s • (-Complex.I)))
        (Icc 0 (2 * Real.pi)) := by fun_prop
    refine isSmoothPath_iff.mpr
      ⟨isDiffPath_iff_contDiffOn.mpr ⟨Real.two_pi_pos, heq.symm ▸ hc⟩, fun t _ ↦ ?_⟩
    have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp (s • (-Complex.I)))
        (Complex.exp (t • (-Complex.I)) * ((1 : ℝ) • (-Complex.I))) t :=
      ((hasDerivAt_id' t).smul_const (-Complex.I)).cexp
    rw [heq, hd.deriv, one_smul]
    exact mul_ne_zero (Complex.exp_ne_zero _) (neg_ne_zero.mpr Complex.I_ne_zero)
  have hneg_j : IsParamJordanCurve unitCircleNeg 0 (2 * Real.pi) := by
    rw [isParamJordanCurve_iff_closed_and_injOn_Ico]
    refine ⟨isClosedParamPath_iff.mpr ⟨hneg_sm.isDiffPath.isPiecewiseDiffPath.isParamPath, by
        simp [unitCircleNeg_def, Complex.exp_neg, Complex.exp_two_pi_mul_I]⟩,
      fun s hs t ht hst ↦ ?_⟩
    rw [unitCircleNeg_def, unitCircleNeg_def] at hst
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hst
    have him : -s = -t + n * (2 * Real.pi) := by
      have h' := congrArg Complex.im hn; simpa [mul_assoc, mul_comm, mul_left_comm] using h'
    have hn0 : n = 0 := by
      have h1 : n < (1 : ℤ) := by
        exact_mod_cast (by nlinarith [hs.1, ht.2, Real.pi_pos] : (n : ℝ) < 1)
      have h2 : (-1 : ℤ) < n := by
        exact_mod_cast (by nlinarith [hs.2, ht.1, Real.pi_pos] : (-1 : ℝ) < (n : ℝ))
      omega
    linarith [show -s = -t by simpa [hn0] using him]
  have hcar_eq : pathCarrier unitCircleNeg 0 (2 * Real.pi) =
      pathCarrier unitCirclePos 0 (2 * Real.pi) := by
    rw [hneg_j.isParamPath.pathCarrier_eq_image, hpos_j.isParamPath.pathCarrier_eq_image]
    ext z; simp only [mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨2 * Real.pi - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by
        simpa [zero_add] using (hrev_eq t).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨2 * Real.pi - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by
        rw [hrev_eq]; congr 1; ring⟩
  have h0_in : (0 : ℂ) ∈ curveIn unitCircleNeg 0 (2 * Real.pi) := by
    rw [curveIn_eq_jordanInside, hcar_eq, ← curveIn_eq_jordanInside]
    exact zero_mem_curveIn_unitCirclePos
  have h0_mc : (0 : ℂ) ∈ metricCompl (pathCarrier unitCircleNeg 0 (2 * Real.pi)) :=
    (curveIn_def _ _ _ ▸ h0_in).1
  have h0_idx : jordanCurveIndex unitCircleNeg 0 (2 * Real.pi) 0 = 1 :=
    (curveIn_def _ _ _ ▸ h0_in).2
  have hsign_pos : TauCeti.Contour.jordanSign unitCirclePos 0 (2 * Real.pi) = 1 := by
    rw [unitCirclePos_eq_circleMap]
    exact TauCeti.Contour.jordanSign_circleMap 0 one_ne_zero
  have hsign_neg : TauCeti.Contour.jordanSign unitCircleNeg 0 (2 * Real.pi) = -1 := by
    have heq_fun : unitCircleNeg = fun t ↦ unitCirclePos (0 + 2 * Real.pi - t) := funext hrev_eq
    rw [heq_fun,
      hpos_sm.isDiffPath.isPiecewiseDiffPath.absolutelyContinuousOnInterval.jordanSign_comp_sub,
      hsign_pos]
  have hwind : TauCeti.Contour.windingNumber unitCircleNeg 0 (2 * Real.pi) 0 = -1 := by
    rw [hneg_j.windingNumber_eq_neg_jordanCurveIndex_of_jordanSign_eq_neg_one
      hneg_sm.isDiffPath.isPiecewiseDiffPath hsign_neg h0_mc, h0_idx, Nat.cast_one]
  refine ⟨hneg_j, hneg_sm.isPiecewiseSmoothPath, h0_mc, h0_idx, hwind, ?_⟩
  rw [hwind, h0_idx, Nat.cast_one]
  norm_num

/-! ### 3. Counterexample to the stated parity of Corollary `\label{aug08c1}` -/

/-- **Counterexample to the printed parity in Corollary `\label{aug08c1}`** (`arXiv:2502.09784v1`,
`main.tex`, lines 2200–2225): for the standard smooth unit circle `unitCirclePos` on `[0, 2π]`,
unit vector `v = 1`, basepoint `ζ₀ = -2`, and `N = 2` (even) with `λ = ![0, 1, 2]` (crossing the
circle transversely once at `ζ₁ = -1` from `ζ₀ = -2` to `ζ₂ = 0`), every hypothesis of Corollary
`\label{aug08c1}` holds, yet `ind(ζ₂; γ) = 1 ≠ 0 = ind(ζ₀; γ)` (matching the repaired parity in
`IsParamJordanCurve.jordanCurveIndex_line_crossings`). -/
theorem counterexample_aug08c1_even_N_flips_index :
    let γ := unitCirclePos
    let v : ℂ := 1
    let ζ₀ : ℂ := -2
    let lam : Fin 3 → ℝ := ![0, 1, 2]
    IsParamJordanCurve γ 0 (2 * Real.pi) ∧
      IsPiecewiseSmoothPath γ 0 (2 * Real.pi) ∧
      ‖v‖ = 1 ∧ lam 0 = 0 ∧ StrictMono lam ∧
      icoSegment (ζ₀ + lam 0 • v) (ζ₀ + lam ⟨1, by omega⟩ • v) ⊆
        metricCompl (pathCarrier γ 0 (2 * Real.pi)) ∧
      iocSegment (ζ₀ + lam ⟨1, by omega⟩ • v) (ζ₀ + lam (Fin.last 2) • v) ⊆
        metricCompl (pathCarrier γ 0 (2 * Real.pi)) ∧
      IsSmoothPointOf γ 0 (2 * Real.pi) (ζ₀ + lam ⟨1, by omega⟩ • v) ∧
      IntersectsUniquelyAt (lineThrough ζ₀ v)
        (tangentLineAtPoint γ 0 (2 * Real.pi) (ζ₀ + lam ⟨1, by omega⟩ • v))
        (ζ₀ + lam ⟨1, by omega⟩ • v) ∧
      Even (2 : ℕ) ∧
      jordanCurveIndex γ 0 (2 * Real.pi) (ζ₀ + lam (Fin.last 2) • v) = 1 ∧
      jordanCurveIndex γ 0 (2 * Real.pi) ζ₀ = 0 ∧
      jordanCurveIndex γ 0 (2 * Real.pi) (ζ₀ + lam (Fin.last 2) • v) ≠
        jordanCurveIndex γ 0 (2 * Real.pi) ζ₀ := by
  intro γ v ζ₀ lam
  have hγ := isParamJordanCurve_unitCirclePos
  have hsm := isSmoothPath_unitCirclePos
  have hlam_sm : StrictMono lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lam]
  have hpt0 : ζ₀ + lam 0 • v = (-2 : ℂ) := by simp [ζ₀, lam, v]
  have hpt1 : ζ₀ + lam ⟨1, by omega⟩ • v = (-1 : ℂ) := by
    simp [ζ₀, lam, v]; norm_num
  have hpt2 : ζ₀ + lam (Fin.last 2) • v = (0 : ℂ) := by
    simp [ζ₀, lam, v, Fin.last]
  have hmc_eq : metricCompl (pathCarrier γ 0 (2 * Real.pi)) = (Metric.sphere (0 : ℂ) 1)ᶜ := by
    rw [metricCompl_eq_compl_closure, pathCarrier_unitCirclePos, isClosed_sphere.closure_eq]
  have hinit : icoSegment (ζ₀ + lam 0 • v) (ζ₀ + lam ⟨1, by omega⟩ • v) ⊆
      metricCompl (pathCarrier γ 0 (2 * Real.pi)) := by
    rw [hpt0, hpt1, hmc_eq]
    intro z hz hsp
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := mem_icoSegment_iff.mp hz
    rw [Metric.mem_sphere, dist_zero_right] at hsp
    have heq : (1 - t) • (-2 : ℂ) + t • (-1 : ℂ) = (((t - 2 : ℝ) : ℂ)) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_ofNat]; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hsp
    linarith
  have hfinal : iocSegment (ζ₀ + lam ⟨1, by omega⟩ • v) (ζ₀ + lam (Fin.last 2) • v) ⊆
      metricCompl (pathCarrier γ 0 (2 * Real.pi)) := by
    rw [hpt1, hpt2, hmc_eq]
    intro z hz hsp
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := mem_iocSegment_iff.mp hz
    rw [Metric.mem_sphere, dist_zero_right] at hsp
    have heq : (1 - t) • (-1 : ℂ) + t • (0 : ℂ) = (((t - 1 : ℝ) : ℂ)) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)] at hsp
    linarith
  have hpi_sm : IsSmoothParamAt γ 0 (2 * Real.pi) Real.pi :=
    isSmoothParamAt_iff.mpr ⟨0, 2 * Real.pi, le_rfl, Real.pi_pos, by linarith [Real.pi_pos], le_rfl,
      (isDiffPath_iff.mp hsm.isDiffPath).2,
      hsm.deriv_ne_zero ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩⟩
  have hγpi : γ Real.pi = -1 := by
    simp [γ, unitCirclePos_def, Complex.exp_pi_mul_I]
  have hderiv_pi : deriv γ Real.pi = -Complex.I := by
    have heq : γ = fun s : ℝ ↦ Complex.exp (s • Complex.I) := by
      ext s; dsimp only [γ]; rw [unitCirclePos_def, Complex.real_smul]
    have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp (s • Complex.I))
        (Complex.exp (Real.pi • Complex.I) * ((1 : ℝ) • Complex.I)) Real.pi :=
      ((hasDerivAt_id' Real.pi).smul_const Complex.I).cexp
    rw [heq, hd.deriv, one_smul, Complex.real_smul, Complex.exp_pi_mul_I, neg_one_mul]
  have hsmooth1 : IsSmoothPointOf γ 0 (2 * Real.pi) (ζ₀ + lam ⟨1, by omega⟩ • v) := by
    rw [hpt1]; exact isSmoothPointOf_iff.mpr ⟨Real.pi, hpi_sm, hγpi⟩
  have htrans1 : IntersectsUniquelyAt (lineThrough ζ₀ v)
      (tangentLineAtPoint γ 0 (2 * Real.pi) (ζ₀ + lam ⟨1, by omega⟩ • v))
      (ζ₀ + lam ⟨1, by omega⟩ • v) := by
    rw [hpt1, ← hγpi, hγ.satisfiesJ1.tangentLineAtPoint_apply hpi_sm.mem_Ioo, tangentLineAt_def,
      hderiv_pi]
    have hline_eq : lineThrough ζ₀ v = lineThrough (γ Real.pi) (1 : ℂ) := by
      rw [hγpi]
      exact (lineThrough_eq_of_mem (mem_lineThrough_iff.mpr ⟨1, by simp [ζ₀, v]; norm_num⟩)).symm
    rw [hline_eq,
      intersectsUniquelyAt_lineThrough_iff one_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)]
    simp
  have hidx2 : jordanCurveIndex γ 0 (2 * Real.pi) (ζ₀ + lam (Fin.last 2) • v) = 1 := by
    rw [hpt2]; exact (curveIn_def _ _ _ ▸ zero_mem_curveIn_unitCirclePos).2
  have hidx0 : jordanCurveIndex γ 0 (2 * Real.pi) ζ₀ = 0 := by
    rw [jordanCurveIndex_eq_zero_iff, pathCarrier_unitCirclePos, TauCeti.mem_jordanInside_iff,
      TauCeti.filledHull_sphere (0 : ℂ) zero_le_one]
    intro hmem
    have hle := hmem.1
    rw [Metric.mem_closedBall, dist_zero_right] at hle
    have hnorm : ‖ζ₀‖ = 2 := by simp [ζ₀]
    linarith
  exact ⟨hγ, hsm.isPiecewiseSmoothPath, by simp [v], by simp [lam], hlam_sm, hinit, hfinal,
    hsmooth1, htrans1, even_two, hidx2, hidx0, by rw [hidx2, hidx0]; decide⟩

/-! ### 4. Intended-domain witness for positively oriented Proposition `\label{oct25p1}` -/

/-- **Intended-domain witness for positively oriented Proposition `\label{oct25p1}`**: the
counterclockwise unit circle `unitCirclePos` on `[0, 2π]` satisfies every hypothesis of both
`IsParamJordanCurve.windingNumber_eq_jordanCurveIndex_of_jordanSign_eq_one` and
`IsParamJordanCurve.windingNumber_eq_jordanCurveIndex_of_inward_normal` (at smooth parameter
`t₀ = π` with inward normal ray `(γ π, γ π + (1 / 2) • (I * γ'(π))] ⊆ curveIn`), giving
`TauCeti.Contour.windingNumber unitCirclePos 0 (2π) 0 =
  jordanCurveIndex unitCirclePos 0 (2π) 0 = 1`. -/
theorem witness_oct25p1_positive_unitCircle :
    IsParamJordanCurve unitCirclePos 0 (2 * Real.pi) ∧
      IsPiecewiseSmoothPath unitCirclePos 0 (2 * Real.pi) ∧
      TauCeti.Contour.jordanSign unitCirclePos 0 (2 * Real.pi) = 1 ∧
      IsSmoothParamAt unitCirclePos 0 (2 * Real.pi) Real.pi ∧
      iocSegment (unitCirclePos Real.pi)
        (unitCirclePos Real.pi + (1 / 2 : ℝ) • (Complex.I * deriv unitCirclePos Real.pi)) ⊆
        curveIn unitCirclePos 0 (2 * Real.pi) ∧
      (0 : ℂ) ∈ curveIn unitCirclePos 0 (2 * Real.pi) ∧
      TauCeti.Contour.windingNumber unitCirclePos 0 (2 * Real.pi) 0 =
        (jordanCurveIndex unitCirclePos 0 (2 * Real.pi) 0 : ℂ) ∧
      TauCeti.Contour.windingNumber unitCirclePos 0 (2 * Real.pi) 0 = 1 := by
  have hγ := isParamJordanCurve_unitCirclePos
  have hsm := isSmoothPath_unitCirclePos
  have hsign : TauCeti.Contour.jordanSign unitCirclePos 0 (2 * Real.pi) = 1 := by
    rw [unitCirclePos_eq_circleMap]
    exact TauCeti.Contour.jordanSign_circleMap 0 one_ne_zero
  have hpi_sm : IsSmoothParamAt unitCirclePos 0 (2 * Real.pi) Real.pi :=
    isSmoothParamAt_iff.mpr ⟨0, 2 * Real.pi, le_rfl, Real.pi_pos, by linarith [Real.pi_pos], le_rfl,
      (isDiffPath_iff.mp hsm.isDiffPath).2,
      hsm.deriv_ne_zero ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩⟩
  have hγpi : unitCirclePos Real.pi = -1 := by
    simp [unitCirclePos_def, Complex.exp_pi_mul_I]
  have hderiv_pi : deriv unitCirclePos Real.pi = -Complex.I := by
    have heq : unitCirclePos = fun s : ℝ ↦ Complex.exp (s • Complex.I) := by
      ext s; rw [unitCirclePos_def, Complex.real_smul]
    have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp (s • Complex.I))
        (Complex.exp (Real.pi • Complex.I) * ((1 : ℝ) • Complex.I)) Real.pi :=
      ((hasDerivAt_id' Real.pi).smul_const Complex.I).cexp
    rw [heq, hd.deriv, one_smul, Complex.real_smul, Complex.exp_pi_mul_I, neg_one_mul]
  have hinward : iocSegment (unitCirclePos Real.pi)
      (unitCirclePos Real.pi + (1 / 2 : ℝ) • (Complex.I * deriv unitCirclePos Real.pi)) ⊆
      curveIn unitCirclePos 0 (2 * Real.pi) := by
    intro z hz
    rw [hγpi, hderiv_pi, mul_neg, Complex.I_mul_I, neg_neg] at hz
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := mem_iocSegment_iff.mp hz
    have hnorm : ‖(1 - t) • (-1 : ℂ) + t • ((-1 : ℂ) + (1 / 2 : ℝ) • 1)‖ = 1 - t / 2 := by
      have heq : (1 - t) • (-1 : ℂ) + t • ((-1 : ℂ) + (1 / 2 : ℝ) • 1) =
          (((t / 2 - 1 : ℝ) : ℂ)) := by
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_div, Complex.ofReal_ofNat]
        ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      ring
    rw [curveIn_eq_jordanInside, pathCarrier_unitCirclePos, TauCeti.mem_jordanInside_iff,
      TauCeti.filledHull_sphere (0 : ℂ) zero_le_one]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, hnorm]; linarith
    · rw [Metric.mem_sphere, dist_zero_right, hnorm]; linarith
  have h0_in := zero_mem_curveIn_unitCirclePos
  have h0_mc := (curveIn_def _ _ _ ▸ h0_in).1
  have h0_idx := (curveIn_def _ _ _ ▸ h0_in).2
  have hwind := hγ.windingNumber_eq_jordanCurveIndex_of_inward_normal
    hsm.isDiffPath.isPiecewiseDiffPath hpi_sm (by norm_num) hinward h0_mc
  exact ⟨hγ, hsm.isPiecewiseSmoothPath, hsign, hpi_sm, hinward, h0_in, hwind,
    by rw [hwind, h0_idx, Nat.cast_one]⟩

end Papers.arxiv_2502_09784

end

end
