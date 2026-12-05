/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2502_15106.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2502_15106.Nonlinearity
import Papers.arxiv_2502_15106.PotentialCalculus
import Papers.arxiv_2502_15106.SobolevTools

/-!
# Higher-Order Boussinesq System: Model Nonlinearity Example (a)

Verification that the model nonlinearity Example (a) in Capistrano-Filho, Muñoz, and Quintero
(`arXiv:2502.15106`, `5-KdV-existence-numerics-R2.tex`, lines 393–394) satisfies `ContDiff ℝ 2`,
`F 0 = 0`, and structural assumptions (a), (b), and (c).

## Main declarations

* `Papers.arxiv_2502_15106.F_exA`, `Papers.arxiv_2502_15106.F_exA_zero`,
  `Papers.arxiv_2502_15106.contDiff_two_F_exA`, `Papers.arxiv_2502_15106.F_exA_cond_a`,
  `Papers.arxiv_2502_15106.F_exA_cond_b`, `Papers.arxiv_2502_15106.F_exA_cond_c`,
  `Papers.arxiv_2502_15106.F_exA_satisfies_assumptions`: Example (a) power-sum nonlinearity
  `F(u, v) = F₁(u) + F₁(v)` with `F₁(u) = |u|^{q+2}/(q+2) + |u|^{p+2}/(p+2)` (`0 < p < q`).

## Source correspondence

* `5-KdV-existence-numerics-R2.tex` (`arXiv:2502.15106`,
  lines 393–394): Example (a).

## Formalization notes

None in this module.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2502_15106

private lemma rpow_add_one_of_pos {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    x ^ (q + 1) = x ^ q * x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [Real.zero_rpow (by linarith), mul_zero]
  · rw [Real.rpow_add hxpos, Real.rpow_one]

private lemma rpow_add_two_of_pos {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    x ^ (q + 2) = x ^ q * x ^ 2 := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [Real.zero_rpow (by linarith), zero_pow (by norm_num), mul_zero]
  · rw [Real.rpow_add hxpos, Real.rpow_two]

private def coordR4 (i : Fin 4) : R4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i

private def phiPow (r x : ℝ) : ℝ := |x| ^ (r + 2) / (r + 2)

private lemma hasDerivAt_phiPow {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (phiPow r) (|x| ^ r * x) x := by
  have hr2 : (0 : ℝ) < r + 2 := by linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpow : HasDerivAt (fun t : ℝ ↦ (-t) ^ (r + 2)) ((r + 2) * (-x) ^ (r + 2 - 1) * (-1)) x :=
      (Real.hasDerivAt_rpow_const (p := r + 2) (Or.inl (neg_pos.mpr hx).ne')).comp x
        (hasDerivAt_id' x).neg
    refine ((hpow.div_const (r + 2)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun t (ht : t < 0) ↦ by
        simp only [phiPow, abs_of_neg ht])).congr_deriv ?_
    rw [abs_of_neg hx, show r + 2 - 1 = r + 1 by ring, rpow_add_one_of_pos (neg_pos.mpr hx).le hr]
    field_simp [hr2.ne']
  · rw [hasDerivAt_iff_tendsto_slope_zero, abs_zero, mul_zero]
    have heq : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        t⁻¹ • (phiPow r (0 + t) - phiPow r 0) = |t| ^ (r + 1) * (|t| / t) / (r + 2) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp only [zero_add, phiPow, abs_zero, Real.zero_rpow hr2.ne', zero_div, sub_zero,
        smul_eq_mul]
      rw [show r + 2 = (r + 1) + 1 by ring, rpow_add_one_of_pos (abs_nonneg t) (by linarith)]
      field_simp [ht, hr2.ne']
    refine Filter.Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t| ^ (r + 1) / (r + 2))
      (Eventually.of_forall fun t ↦ ?_) ?_
    · by_cases ht : t = 0
      · subst ht; simp [Real.zero_rpow (by linarith : r + 1 ≠ 0)]
      · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
          abs_div, abs_abs, div_self (abs_ne_zero.mpr ht), mul_one, abs_of_pos hr2]
    · have hc : Continuous (fun t : ℝ ↦ |t| ^ (r + 1) / (r + 2)) :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).div_const _
      simpa only [abs_zero, Real.zero_rpow (by linarith : r + 1 ≠ 0), zero_div] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · refine (((Real.hasDerivAt_rpow_const (p := r + 2) (Or.inl hx.ne')).div_const
      (r + 2)).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hx)
        fun t (ht : 0 < t) ↦ by simp only [phiPow, abs_of_pos ht])).congr_deriv ?_
    rw [abs_of_pos hx, show r + 2 - 1 = r + 1 by ring, rpow_add_one_of_pos hx.le hr]
    field_simp [hr2.ne']

private lemma hasDerivAt_phiPow' {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ r * t) ((r + 1) * |x| ^ r) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpow := ((Real.hasDerivAt_rpow_const (p := r + 1)
      (Or.inl (neg_pos.mpr hx).ne')).comp x (hasDerivAt_id' x).neg).neg
    refine (hpow.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hx)
      fun t (ht : t < 0) ↦ by
        dsimp only [Function.comp_apply, Pi.neg_apply]
        rw [abs_of_neg ht, rpow_add_one_of_pos (neg_pos.mpr ht).le hr]; ring)).congr_deriv ?_
    rw [abs_of_neg hx, show r + 1 - 1 = r by ring]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero, abs_zero, Real.zero_rpow hr.ne', mul_zero]
    have heq : ∀ᶠ t : ℝ in 𝓝[≠] 0, t⁻¹ • (|0 + t| ^ r * (0 + t) - 0) = |t| ^ r := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp only [zero_add, sub_zero, smul_eq_mul]
      calc t⁻¹ * (|t| ^ r * t) = (t⁻¹ * t) * |t| ^ r := by ring
        _ = |t| ^ r := by rw [inv_mul_cancel₀ ht, one_mul]
    refine Filter.Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    have hc : Continuous (fun t : ℝ ↦ |t| ^ r) := continuous_abs.rpow_const fun _ ↦ Or.inr hr.le
    simpa only [abs_zero, Real.zero_rpow hr.ne', mul_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · refine ((Real.hasDerivAt_rpow_const (p := r + 1) (Or.inl hx.ne')).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t (ht : 0 < t) ↦ by
        dsimp only; rw [abs_of_pos ht, rpow_add_one_of_pos ht.le hr])).congr_deriv ?_
    rw [abs_of_pos hx, show r + 1 - 1 = r by ring]

private lemma contDiff_two_phiPow {r : ℝ} (hr : 0 < r) : ContDiff ℝ 2 (phiPow r) := by
  have h2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
  rw [h2, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_phiPow hr x).differentiableAt, by simp, ?_⟩
  have hd : deriv (phiPow r) = fun x ↦ |x| ^ r * x := funext fun x ↦ (hasDerivAt_phiPow hr x).deriv
  have h1 : ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 := rfl
  rw [hd, h1, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_phiPow' hr x).differentiableAt, by simp, ?_⟩
  have hd2 : deriv (fun x ↦ |x| ^ r * x) = fun x ↦ (r + 1) * |x| ^ r :=
    funext fun x ↦ (hasDerivAt_phiPow' hr x).deriv
  have h0 : ((0 : ℕ) : WithTop ℕ∞) = 0 := rfl
  rw [hd2, h0, contDiff_zero]
  exact continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hr.le)

/-- Example (a) nonlinearity (line 393):
`F(w) = |w₀|^{q+2}/(q+2) + |w₀|^{p+2}/(p+2) + |w₂|^{q+2}/(q+2) + |w₂|^{p+2}/(p+2)`. -/
def F_exA (p q : ℝ) (w : R4) : ℝ :=
  |w 0| ^ (q + 2) / (q + 2) + |w 0| ^ (p + 2) / (p + 2) +
    |w 2| ^ (q + 2) / (q + 2) + |w 2| ^ (p + 2) / (p + 2)

theorem F_exA_def (p q : ℝ) (w : R4) :
    F_exA p q w =
      |w 0| ^ (q + 2) / (q + 2) + |w 0| ^ (p + 2) / (p + 2) +
        |w 2| ^ (q + 2) / (q + 2) + |w 2| ^ (p + 2) / (p + 2) := (rfl)

/-- `F_exA p q 0 = 0` for `0 < p < q`. -/
theorem F_exA_zero {p q : ℝ} (hp : 0 < p) (hpq : p < q) : F_exA p q 0 = 0 := by
  simp [F_exA_def, Real.zero_rpow (by linarith : p + 2 ≠ 0),
    Real.zero_rpow (by linarith : q + 2 ≠ 0)]

/-- `F_exA p q` is `C²` on `ℝ⁴` for `0 < p < q`. -/
theorem contDiff_two_F_exA {p q : ℝ} (hp : 0 < p) (hpq : p < q) : ContDiff ℝ 2 (F_exA p q) := by
  have hq : 0 < q := lt_trans hp hpq
  have heq : F_exA p q = (phiPow q ∘ coordR4 0) + (phiPow p ∘ coordR4 0) +
      ((phiPow q ∘ coordR4 2) + (phiPow p ∘ coordR4 2)) := by
    ext w
    simp only [Pi.add_apply, Function.comp_apply, F_exA_def, phiPow]
    change |w.ofLp 0| ^ (q + 2) / (q + 2) + |w.ofLp 0| ^ (p + 2) / (p + 2) +
      |w.ofLp 2| ^ (q + 2) / (q + 2) + |w.ofLp 2| ^ (p + 2) / (p + 2) =
      |w.ofLp 0| ^ (q + 2) / (q + 2) + |w.ofLp 0| ^ (p + 2) / (p + 2) +
      (|w.ofLp 2| ^ (q + 2) / (q + 2) + |w.ofLp 2| ^ (p + 2) / (p + 2))
    ring
  rw [heq]
  exact (((contDiff_two_phiPow hq).comp (coordR4 0).contDiff).add
    ((contDiff_two_phiPow hp).comp (coordR4 0).contDiff)).add
    (((contDiff_two_phiPow hq).comp (coordR4 2).contDiff).add
      ((contDiff_two_phiPow hp).comp (coordR4 2).contDiff))

private lemma hasFDerivAt_F_exA {p q : ℝ} (hp : 0 < p) (hpq : p < q) (w : R4) :
    HasFDerivAt (F_exA p q) ((|w 0| ^ q * w 0 + |w 0| ^ p * w 0) • coordR4 0 +
        (|w 2| ^ q * w 2 + |w 2| ^ p * w 2) • coordR4 2) w := by
  have hq : 0 < q := lt_trans hp hpq
  have h0q := (hasDerivAt_phiPow hq (w 0)).comp_hasFDerivAt w (coordR4 0).hasFDerivAt
  have h0p := (hasDerivAt_phiPow hp (w 0)).comp_hasFDerivAt w (coordR4 0).hasFDerivAt
  have h2q := (hasDerivAt_phiPow hq (w 2)).comp_hasFDerivAt w (coordR4 2).hasFDerivAt
  have h2p := (hasDerivAt_phiPow hp (w 2)).comp_hasFDerivAt w (coordR4 2).hasFDerivAt
  have heq : F_exA p q = (phiPow q ∘ coordR4 0) + (phiPow p ∘ coordR4 0) +
      (phiPow q ∘ coordR4 2) + (phiPow p ∘ coordR4 2) := by
    ext y
    simp only [Pi.add_apply, Function.comp_apply, F_exA_def, phiPow]
    rfl
  rw [heq]
  convert ((h0q.add h0p).add h2q).add h2p using 1
  ext h
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Exact Euler radial derivative of `F_exA p q`. -/
theorem radialDeriv_F_exA {p q : ℝ} (hp : 0 < p) (hpq : p < q) (w : R4) :
    radialDeriv (F_exA p q) w =
      |w 0| ^ (q + 2) + |w 0| ^ (p + 2) + |w 2| ^ (q + 2) + |w 2| ^ (p + 2) := by
  have hq : 0 < q := lt_trans hp hpq
  rw [radialDeriv_def, (hasFDerivAt_F_exA hp hpq w).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change (|w 0| ^ q * w 0 + |w 0| ^ p * w 0) * w 0 +
    (|w 2| ^ q * w 2 + |w 2| ^ p * w 2) * w 2 = _
  have mul_sq : ∀ (r x : ℝ), 0 < r → |x| ^ r * x * x = |x| ^ (r + 2) := fun r x hr ↦ by
    rw [rpow_add_two_of_pos (abs_nonneg x) hr, sq_abs]; ring
  linarith [mul_sq q (w 0) hq, mul_sq p (w 0) hp, mul_sq q (w 2) hq, mul_sq p (w 2) hp]

private lemma hasFDerivAt_fderiv_F_exA {p q : ℝ} (hp : 0 < p) (hpq : p < q) (w : R4) :
    HasFDerivAt (fderiv ℝ (F_exA p q))
      ((((q + 1) * |w 0| ^ q + (p + 1) * |w 0| ^ p) • coordR4 0).smulRight (coordR4 0) +
        (((q + 1) * |w 2| ^ q + (p + 1) * |w 2| ^ p) • coordR4 2).smulRight (coordR4 2)) w := by
  have hq : 0 < q := lt_trans hp hpq
  have heq : fderiv ℝ (F_exA p q) = fun y : R4 ↦
      (|y 0| ^ q * y 0 + |y 0| ^ p * y 0) • coordR4 0 +
      (|y 2| ^ q * y 2 + |y 2| ^ p * y 2) • coordR4 2 :=
    funext fun y ↦ (hasFDerivAt_F_exA hp hpq y).fderiv
  rw [heq]
  have h0q := (hasDerivAt_phiPow' hq (w 0)).comp_hasFDerivAt w (coordR4 0).hasFDerivAt
  have h0p := (hasDerivAt_phiPow' hp (w 0)).comp_hasFDerivAt w (coordR4 0).hasFDerivAt
  have h2q := (hasDerivAt_phiPow' hq (w 2)).comp_hasFDerivAt w (coordR4 2).hasFDerivAt
  have h2p := (hasDerivAt_phiPow' hp (w 2)).comp_hasFDerivAt w (coordR4 2).hasFDerivAt
  convert ((h0q.add h0p).smul_const (coordR4 0)).add ((h2q.add h2p).smul_const (coordR4 2)) using 1
  · ext h₁ h₂
    simp only [Pi.add_apply, add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
    rfl
  · ext h₁ h₂
    simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul]
    ring

/-- `F_exA p q` satisfies assumption (a) with exponent `p`. -/
theorem F_exA_cond_a {p q : ℝ} (hp : 0 < p) (hpq : p < q) (w : R4) :
    (p + 2) * radialDeriv (F_exA p q) w ≤ radialDeriv (radialDeriv (F_exA p q)) w := by
  have hq : 0 < q := lt_trans hp hpq
  rw [radialDeriv_radialDeriv_eq (contDiff_two_F_exA hp hpq) w, radialDeriv_F_exA hp hpq w,
    (hasFDerivAt_fderiv_F_exA hp hpq w).fderiv]
  simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul]
  change (p + 2) * (|w 0| ^ (q + 2) + |w 0| ^ (p + 2) + |w 2| ^ (q + 2) + |w 2| ^ (p + 2)) ≤
    |w 0| ^ (q + 2) + |w 0| ^ (p + 2) + |w 2| ^ (q + 2) + |w 2| ^ (p + 2) +
    (((q + 1) * |w 0| ^ q + (p + 1) * |w 0| ^ p) * w 0 * w 0 +
      ((q + 1) * |w 2| ^ q + (p + 1) * |w 2| ^ p) * w 2 * w 2)
  have hpow : ∀ (r c x : ℝ), 0 < r → (c * |x| ^ r) * x * x = c * |x| ^ (r + 2) := fun r c x hr ↦ by
    rw [mul_assoc, mul_assoc, ← mul_assoc (|x| ^ r), rpow_add_two_of_pos (abs_nonneg x) hr,
      sq_abs]; ring
  have hq0 := hpow q (q + 1) (w 0) hq
  have hp0 := hpow p (p + 1) (w 0) hp
  have hq2 := hpow q (q + 1) (w 2) hq
  have hp2 := hpow p (p + 1) (w 2) hp
  nlinarith [Real.rpow_nonneg (abs_nonneg (w 0)) (q + 2),
    Real.rpow_nonneg (abs_nonneg (w 2)) (q + 2)]

/-- `F_exA p q` satisfies the Hessian bound (b) with `q₁ = p`, `q₂ = q`, and `C = 2 (q + 1)`. -/
theorem F_exA_cond_b {p q : ℝ} (hp : 0 < p) (hpq : p < q) (w : R4) :
    ‖fderiv ℝ (fderiv ℝ (F_exA p q)) w‖ ≤ (2 * (q + 1)) * (‖w‖ ^ p + ‖w‖ ^ q) := by
  have hq : 0 < q := lt_trans hp hpq
  rw [(hasFDerivAt_fderiv_F_exA hp hpq w).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₁ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₂ ↦ ?_
  simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs]
  change |((q + 1) * |w 0| ^ q + (p + 1) * |w 0| ^ p) * h₁ 0 * h₂ 0 +
    ((q + 1) * |w 2| ^ q + (p + 1) * |w 2| ^ p) * h₁ 2 * h₂ 2| ≤ _
  have hc : ∀ (i : Fin 4) (v : R4), |v i| ≤ ‖v‖ := fun i v ↦ by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hbd : ∀ (i : Fin 4),
      |((q + 1) * |w i| ^ q + (p + 1) * |w i| ^ p) * h₁ i * h₂ i| ≤
        (q + 1) * (‖w‖ ^ p + ‖w‖ ^ q) * ‖h₁‖ * ‖h₂‖ := fun i ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    have h1 : (q + 1) * |w i| ^ q + (p + 1) * |w i| ^ p ≤ (q + 1) * (‖w‖ ^ p + ‖w‖ ^ q) := by
      have ha := Real.rpow_le_rpow (abs_nonneg _) (hc i w) hp.le
      have hb := Real.rpow_le_rpow (abs_nonneg _) (hc i w) hq.le
      nlinarith [Real.rpow_nonneg (norm_nonneg w) p, Real.rpow_nonneg (norm_nonneg w) q]
    exact mul_le_mul (mul_le_mul h1 (hc i h₁) (abs_nonneg _) (by positivity))
      (hc i h₂) (abs_nonneg _) (by positivity)
  calc _ ≤ |((q + 1) * |w 0| ^ q + (p + 1) * |w 0| ^ p) * h₁ 0 * h₂ 0| +
          |((q + 1) * |w 2| ^ q + (p + 1) * |w 2| ^ p) * h₁ 2 * h₂ 2| := abs_add_le _ _
    _ ≤ 2 * (q + 1) * (‖w‖ ^ p + ‖w‖ ^ q) * ‖h₁‖ * ‖h₂‖ := by linarith [hbd 0, hbd 2]

/-- `F_exA p q` satisfies the positivity condition (c) on the Gaussian witness `(e^{-x²}, 0)`. -/
theorem F_exA_cond_c {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    ∃ u : EnergySpace, 0 < K (F_exA p q) u := by
  have hq : 0 < q := lt_trans hp hpq
  let u : EnergySpace := energyMk TauCeti.realLineGaussianH2 0
  refine ⟨u, ?_⟩
  have hint := integrable_F_jet1 (contDiff_two_F_exA hp hpq) hp (F_exA_cond_a hp hpq)
    hp hpq.le (by positivity) (F_exA_cond_b hp hpq) (F_exA_zero hp hpq) u
  rw [K_def]
  have hset : ∫ x in Icc (0 : ℝ) 1, F_exA p q (jet1 u x) ≤ ∫ x, F_exA p q (jet1 u x) :=
    setIntegral_le_integral hint (Eventually.of_forall fun x ↦
      show (0 : ℝ) ≤ F_exA p q (jet1 u x) by rw [F_exA_def]; positivity)
  set c₀ := Real.exp (-1) ^ (p + 2) / (p + 2)
  have hc₀ : 0 < c₀ := div_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _) (by linarith)
  have hlow : ∫ _ in Icc (0 : ℝ) 1, c₀ ≤ ∫ x in Icc (0 : ℝ) 1, F_exA p q (jet1 u x) := by
    refine setIntegral_mono_ae_restrict (integrableOn_const (by simp)) hint.integrableOn ?_
    filter_upwards [ae_restrict_of_ae h2ValueL_realLineGaussianH2_ae,
      ae_restrict_mem measurableSet_Icc] with x hx hxI
    rw [F_exA_def, jet1_apply_0, energyMk_fst, hx, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-1) ≤ Real.exp (-x ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hxI.1, hxI.2])
    have hpow : Real.exp (-1) ^ (p + 2) / (p + 2) ≤ Real.exp (-x ^ 2) ^ (p + 2) / (p + 2) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow (Real.exp_pos _).le hexp (by linarith))
        (by linarith)
    have hrest : 0 ≤ Real.exp (-x ^ 2) ^ (q + 2) / (q + 2) +
        |jet1 u x 2| ^ (q + 2) / (q + 2) + |jet1 u x 2| ^ (p + 2) / (p + 2) := by
      positivity
    linarith
  have hvol : ∫ _ in Icc (0 : ℝ) 1, c₀ = c₀ := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
      sub_zero, one_smul]
  linarith

/-- Verification of Example (a) assumptions (a), (b), and (c) (lines 393–394):
for `0 < p < q`, `F_exA p q` satisfies `ContDiff ℝ 2`, `F 0 = 0`, and all structural hypotheses
`(a)`, `(b)`, `(c)` with exponent `p`, `q₁ = p`, `q₂ = q`, and `C = 2 * (q + 1)`. -/
theorem F_exA_satisfies_assumptions {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    ContDiff ℝ 2 (F_exA p q) ∧
      F_exA p q 0 = 0 ∧
      0 < 2 * (q + 1) ∧
      (∀ w : R4, (p + 2) * radialDeriv (F_exA p q) w ≤
        radialDeriv (radialDeriv (F_exA p q)) w) ∧
      (∀ w : R4, ‖fderiv ℝ (fderiv ℝ (F_exA p q)) w‖ ≤
        (2 * (q + 1)) * (‖w‖ ^ p + ‖w‖ ^ q)) ∧
      (∃ u : EnergySpace, 0 < K (F_exA p q) u) :=
  ⟨contDiff_two_F_exA hp hpq, F_exA_zero hp hpq, by linarith,
    F_exA_cond_a hp hpq, F_exA_cond_b hp hpq, F_exA_cond_c hp hpq⟩

end Papers.arxiv_2502_15106
