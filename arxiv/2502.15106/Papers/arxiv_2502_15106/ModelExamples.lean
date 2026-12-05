/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2502_15106.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2502_15106.Nonlinearity
import Papers.arxiv_2502_15106.SobolevTools

/-!
# Higher-Order Boussinesq System: Model Nonlinearities Examples (b) and (c)

Verification that the model nonlinearities (b) and (repaired) (c) in Capistrano-Filho, Muñoz,
and Quintero (`arXiv:2502.15106`, `5-KdV-existence-numerics-R2.tex`, lines 395–402) satisfy
`ContDiff ℝ 2`, `F 0 = 0`, and structural assumptions (a), (b), and (c).

## Main declarations

* `Papers.arxiv_2502_15106.F_exB`, `Papers.arxiv_2502_15106.F_exB_zero`,
  `Papers.arxiv_2502_15106.contDiff_two_F_exB`,
  `Papers.arxiv_2502_15106.F_exB_satisfies_assumptions`: Example (b) power-combination
  nonlinearity `F(u, v) = ∑_{j} a_j |u|^{q_j+2} - ∑_{k} b_k |u|^{p_k+2} + (same in v)`
  (`m ≥ 1`, `a_j, b_k > 0`, `0 < p_k < q_j`).
* `Papers.arxiv_2502_15106.R2`, `Papers.arxiv_2502_15106.F_exC`,
  `Papers.arxiv_2502_15106.F_exC_satisfies_assumptions`: Repaired Example (c) sum of
  `(p + 2)`-homogeneous `F₂` and nonnegative nonzero `(q + 2)`-homogeneous `F₃` on
  `(u, u_x)` and `(v, v_x)`.

## Source correspondence

* `5-KdV-existence-numerics-R2.tex` (`arXiv:2502.15106`,
  lines 395–402): Examples (b) and (c).

## Formalization Notes

* Line 401 of `5-KdV-existence-numerics-R2.tex` prints `(p + 1)`- and `(q + 1)`-homogeneity
  for Example (c) and omits `C²` and nonnegativity/positivity hypotheses on `F₃`;
  `erratum_example_c_deg_one_plus_p` in `Errata.lean` proves that `(p + 1)`/`(q + 1)`
  exponents can violate assumptions (a) and (b), while `F_exC_satisfies_assumptions` verifies
  the repaired `(p + 2)`/`(q + 2)` statement.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2502_15106

private def coordR4 (i : Fin 4) : R4 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma coordR4_apply (i : Fin 4) (v : R4) : coordR4 i v = v i := rfl

private lemma rpow_add_one_of_nonneg {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    x ^ (q + 1) = x ^ q * x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [Real.zero_rpow (by linarith), mul_zero]
  · rw [Real.rpow_add hxpos, Real.rpow_one]

private lemma rpow_add_two_of_nonneg {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    x ^ (q + 2) = x ^ q * x ^ 2 := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [Real.zero_rpow (by linarith), zero_pow (by norm_num), mul_zero]
  · rw [Real.rpow_add hxpos, Real.rpow_two]

private def absPowFun (r x : ℝ) : ℝ := |x| ^ (r + 2)

private lemma hasDerivAt_absPowFun {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (absPowFun r) ((r + 2) * (|x| ^ r * x)) x := by
  have hr2 : (0 : ℝ) < r + 2 := by linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpow : HasDerivAt (fun t : ℝ ↦ (-t) ^ (r + 2))
        ((r + 2) * (-x) ^ (r + 2 - 1) * (-1)) x :=
      (Real.hasDerivAt_rpow_const (p := r + 2) (Or.inl (neg_pos.mpr hx).ne')).comp x
        (hasDerivAt_id' x).neg
    refine (hpow.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hx)
      fun t (ht : t < 0) ↦ by simp only [absPowFun, abs_of_neg ht])).congr_deriv ?_
    rw [abs_of_neg hx, show r + 2 - 1 = r + 1 by ring,
      rpow_add_one_of_nonneg (neg_pos.mpr hx).le hr]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero, abs_zero, mul_zero, mul_zero]
    have heq : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        t⁻¹ • (absPowFun r (0 + t) - absPowFun r 0) = |t| ^ (r + 1) * (|t| / t) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp only [zero_add, absPowFun, abs_zero, Real.zero_rpow hr2.ne', sub_zero, smul_eq_mul]
      rw [show r + 2 = (r + 1) + 1 by ring,
        rpow_add_one_of_nonneg (abs_nonneg t) (by linarith)]
      field_simp [ht]
    refine Filter.Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t| ^ (r + 1)) (Eventually.of_forall fun t ↦ ?_) ?_
    · by_cases ht : t = 0
      · subst ht; simp [Real.zero_rpow (by linarith : r + 1 ≠ 0)]
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
          abs_div, abs_abs, div_self (abs_ne_zero.mpr ht), mul_one]
    · have hc : Continuous (fun t : ℝ ↦ |t| ^ (r + 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      simpa only [abs_zero, Real.zero_rpow (by linarith : r + 1 ≠ 0)] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · refine ((Real.hasDerivAt_rpow_const (p := r + 2) (Or.inl hx.ne')).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx)
        fun t (ht : 0 < t) ↦ by simp only [absPowFun, abs_of_pos ht])).congr_deriv ?_
    rw [abs_of_pos hx, show r + 2 - 1 = r + 1 by ring, rpow_add_one_of_nonneg hx.le hr]

private lemma hasDerivAt_absPowFun' {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ r * t) ((r + 1) * |x| ^ r) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpow := ((Real.hasDerivAt_rpow_const (p := r + 1)
      (Or.inl (neg_pos.mpr hx).ne')).comp x (hasDerivAt_id' x).neg).neg
    refine (hpow.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hx)
      fun t (ht : t < 0) ↦ by
        dsimp only [Function.comp_apply, Pi.neg_apply]
        rw [abs_of_neg ht, rpow_add_one_of_nonneg (neg_pos.mpr ht).le hr]; ring)).congr_deriv ?_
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
        dsimp only; rw [abs_of_pos ht, rpow_add_one_of_nonneg ht.le hr])).congr_deriv ?_
    rw [abs_of_pos hx, show r + 1 - 1 = r by ring]

private lemma contDiff_two_absPowFun {r : ℝ} (hr : 0 < r) : ContDiff ℝ 2 (absPowFun r) := by
  have h2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
  rw [h2, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_absPowFun hr x).differentiableAt, by simp, ?_⟩
  have hd : deriv (absPowFun r) = fun x ↦ (r + 2) * (|x| ^ r * x) :=
    funext fun x ↦ (hasDerivAt_absPowFun hr x).deriv
  have h1 : ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 := rfl
  rw [hd, h1, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ ((hasDerivAt_absPowFun' hr x).const_mul (r + 2)).differentiableAt, by simp, ?_⟩
  have hd2 : deriv (fun x ↦ (r + 2) * (|x| ^ r * x)) =
      fun x ↦ (r + 2) * ((r + 1) * |x| ^ r) :=
    funext fun x ↦ ((hasDerivAt_absPowFun' hr x).const_mul (r + 2)).deriv
  have h0 : ((0 : ℕ) : WithTop ℕ∞) = 0 := rfl
  rw [hd2, h0, contDiff_zero]
  exact continuous_const.mul (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hr.le))

/-! ### Example (b) (lines 395–400): Mixed Positive/Negative Power Sums -/

/-- Scalar potential `F₁(u) = ∑ j, a_c j |u|^{q_e j + 2} - ∑ k, b_c k |u|^{p_e k + 2}`
from Example (b) (line 398). -/
def F1_exB {m n : ℕ} (a_c q_e : Fin m → ℝ) (b_c p_e : Fin n → ℝ) (x : ℝ) : ℝ :=
  (∑ j : Fin m, a_c j * |x| ^ (q_e j + 2)) - ∑ k : Fin n, b_c k * |x| ^ (p_e k + 2)

/-- Example (b) nonlinearity (lines 395–400): `F(w) = F₁(w₀) + F₁(w₂)`. -/
def F_exB {m n : ℕ} (a_c q_e : Fin m → ℝ) (b_c p_e : Fin n → ℝ) (w : R4) : ℝ :=
  F1_exB a_c q_e b_c p_e (w 0) + F1_exB a_c q_e b_c p_e (w 2)

theorem F_exB_def {m n : ℕ} (a_c q_e : Fin m → ℝ) (b_c p_e : Fin n → ℝ) (w : R4) :
    F_exB a_c q_e b_c p_e w =
      ((∑ j : Fin m, a_c j * |w 0| ^ (q_e j + 2)) -
          ∑ k : Fin n, b_c k * |w 0| ^ (p_e k + 2)) +
        ((∑ j : Fin m, a_c j * |w 2| ^ (q_e j + 2)) -
          ∑ k : Fin n, b_c k * |w 2| ^ (p_e k + 2)) := (rfl)

/-- `F_exB` vanishes at `0` when all exponents `q_e, p_e > 0`. -/
theorem F_exB_zero {m n : ℕ} {a_c q_e : Fin m → ℝ} {b_c p_e : Fin n → ℝ}
    (hq : ∀ j, 0 < q_e j) (hp : ∀ k, 0 < p_e k) :
    F_exB a_c q_e b_c p_e 0 = 0 := by
  simp only [F_exB_def, PiLp.zero_apply, abs_zero]
  have hq0 : ∀ j : Fin m, (0 : ℝ) ^ (q_e j + 2) = 0 :=
    fun j ↦ Real.zero_rpow (by linarith [hq j])
  have hp0 : ∀ k : Fin n, (0 : ℝ) ^ (p_e k + 2) = 0 :=
    fun k ↦ Real.zero_rpow (by linarith [hp k])
  simp [hq0, hp0]

private lemma contDiff_two_F1_exB {m n : ℕ} {a_c q_e : Fin m → ℝ} {b_c p_e : Fin n → ℝ}
    (hq : ∀ j, 0 < q_e j) (hp : ∀ k, 0 < p_e k) :
    ContDiff ℝ 2 (F1_exB a_c q_e b_c p_e) := by
  have heq : F1_exB a_c q_e b_c p_e =
      fun x : ℝ ↦ (∑ j : Fin m, a_c j • absPowFun (q_e j) x) -
        ∑ k : Fin n, b_c k • absPowFun (p_e k) x := by
    ext x
    simp [F1_exB, absPowFun, smul_eq_mul]
  rw [heq]
  refine (ContDiff.sum fun j _ ↦ (contDiff_two_absPowFun (hq j)).const_smul (a_c j)).sub
    (ContDiff.sum fun k _ ↦ (contDiff_two_absPowFun (hp k)).const_smul (b_c k))

/-- `F_exB` is `C²` on `ℝ⁴` whenever `q_e j, p_e k > 0`. -/
theorem contDiff_two_F_exB {m n : ℕ} {a_c q_e : Fin m → ℝ} {b_c p_e : Fin n → ℝ}
    (hq : ∀ j, 0 < q_e j) (hp : ∀ k, 0 < p_e k) :
    ContDiff ℝ 2 (F_exB a_c q_e b_c p_e) := by
  have heq : F_exB a_c q_e b_c p_e =
      (F1_exB a_c q_e b_c p_e ∘ coordR4 0) + (F1_exB a_c q_e b_c p_e ∘ coordR4 2) := rfl
  rw [heq]
  exact ((contDiff_two_F1_exB hq hp).comp (coordR4 0).contDiff).add
    ((contDiff_two_F1_exB hq hp).comp (coordR4 2).contDiff)

private def f1DerivExB {m n : ℕ} (a_c q_e : Fin m → ℝ) (b_c p_e : Fin n → ℝ) (x : ℝ) : ℝ :=
  (∑ j : Fin m, a_c j * ((q_e j + 2) * (|x| ^ q_e j * x))) -
    ∑ k : Fin n, b_c k * ((p_e k + 2) * (|x| ^ p_e k * x))

private def f1Deriv2ExB {m n : ℕ} (a_c q_e : Fin m → ℝ) (b_c p_e : Fin n → ℝ) (x : ℝ) : ℝ :=
  (∑ j : Fin m, a_c j * ((q_e j + 2) * ((q_e j + 1) * |x| ^ q_e j))) -
    ∑ k : Fin n, b_c k * ((p_e k + 2) * ((p_e k + 1) * |x| ^ p_e k))

private lemma hasDerivAt_F1_exB {m n : ℕ} {a_c q_e : Fin m → ℝ} {b_c p_e : Fin n → ℝ}
    (hq : ∀ j, 0 < q_e j) (hp : ∀ k, 0 < p_e k) (x : ℝ) :
    HasDerivAt (F1_exB a_c q_e b_c p_e) (f1DerivExB a_c q_e b_c p_e x) x := by
  have hsum1 : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin m, a_c j * absPowFun (q_e j) t)
      (∑ j : Fin m, a_c j * ((q_e j + 2) * (|x| ^ q_e j * x))) x :=
    (HasDerivAt.sum fun j _ ↦
      (hasDerivAt_absPowFun (hq j) x).const_mul (a_c j)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp only [Finset.sum_apply])
  have hsum2 : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin n, b_c k * absPowFun (p_e k) t)
      (∑ k : Fin n, b_c k * ((p_e k + 2) * (|x| ^ p_e k * x))) x :=
    (HasDerivAt.sum fun k _ ↦
      (hasDerivAt_absPowFun (hp k) x).const_mul (b_c k)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp only [Finset.sum_apply])
  exact hsum1.sub hsum2

private lemma hasDerivAt_f1DerivExB {m n : ℕ} {a_c q_e : Fin m → ℝ} {b_c p_e : Fin n → ℝ}
    (hq : ∀ j, 0 < q_e j) (hp : ∀ k, 0 < p_e k) (x : ℝ) :
    HasDerivAt (f1DerivExB a_c q_e b_c p_e) (f1Deriv2ExB a_c q_e b_c p_e x) x := by
  have hsum1 : HasDerivAt
      (fun t : ℝ ↦ ∑ j : Fin m, a_c j * ((q_e j + 2) * (|t| ^ q_e j * t)))
      (∑ j : Fin m, a_c j * ((q_e j + 2) * ((q_e j + 1) * |x| ^ q_e j))) x :=
    (HasDerivAt.sum fun j _ ↦
      ((hasDerivAt_absPowFun' (hq j) x).const_mul (q_e j + 2)).const_mul
        (a_c j)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp only [Finset.sum_apply])
  have hsum2 : HasDerivAt
      (fun t : ℝ ↦ ∑ k : Fin n, b_c k * ((p_e k + 2) * (|t| ^ p_e k * t)))
      (∑ k : Fin n, b_c k * ((p_e k + 2) * ((p_e k + 1) * |x| ^ p_e k))) x :=
    (HasDerivAt.sum fun k _ ↦
      ((hasDerivAt_absPowFun' (hp k) x).const_mul (p_e k + 2)).const_mul
        (b_c k)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp only [Finset.sum_apply])
  exact hsum1.sub hsum2

private lemma hasFDerivAt_F_exB {m n : ℕ} {a_c q_e : Fin m → ℝ} {b_c p_e : Fin n → ℝ}
    (hq : ∀ j, 0 < q_e j) (hp : ∀ k, 0 < p_e k) (w : R4) :
    HasFDerivAt (F_exB a_c q_e b_c p_e)
      (f1DerivExB a_c q_e b_c p_e (w 0) • coordR4 0 +
        f1DerivExB a_c q_e b_c p_e (w 2) • coordR4 2) w := by
  have h0 := (@hasDerivAt_F1_exB m n a_c q_e b_c p_e hq hp (w 0)).comp_hasFDerivAt w
    (coordR4 0).hasFDerivAt
  have h2 := (@hasDerivAt_F1_exB m n a_c q_e b_c p_e hq hp (w 2)).comp_hasFDerivAt w
    (coordR4 2).hasFDerivAt
  exact h0.add h2

private lemma hasFDerivAt_fderiv_F_exB {m n : ℕ} {a_c q_e : Fin m → ℝ} {b_c p_e : Fin n → ℝ}
    (hq : ∀ j, 0 < q_e j) (hp : ∀ k, 0 < p_e k) (w : R4) :
    HasFDerivAt (fderiv ℝ (F_exB a_c q_e b_c p_e))
      ((f1Deriv2ExB a_c q_e b_c p_e (w 0) • coordR4 0).smulRight (coordR4 0) +
        (f1Deriv2ExB a_c q_e b_c p_e (w 2) • coordR4 2).smulRight (coordR4 2)) w := by
  have heq : fderiv ℝ (F_exB a_c q_e b_c p_e) = fun y : R4 ↦
      f1DerivExB a_c q_e b_c p_e (coordR4 0 y) • coordR4 0 +
        f1DerivExB a_c q_e b_c p_e (coordR4 2 y) • coordR4 2 :=
    funext fun y ↦ (hasFDerivAt_F_exB hq hp y).fderiv
  rw [heq]
  have h0 := ((@hasDerivAt_f1DerivExB m n a_c q_e b_c p_e hq hp (w 0)).comp_hasFDerivAt w
    (coordR4 0).hasFDerivAt).smul_const (coordR4 0)
  have h2 := ((@hasDerivAt_f1DerivExB m n a_c q_e b_c p_e hq hp (w 2)).comp_hasFDerivAt w
    (coordR4 2).hasFDerivAt).smul_const (coordR4 2)
  exact h0.add h2

private lemma radialDeriv_F_exB_eq {m n : ℕ} {a_c q_e : Fin m → ℝ} {b_c p_e : Fin n → ℝ}
    (hq : ∀ j, 0 < q_e j) (hp : ∀ k, 0 < p_e k) (w : R4) :
    radialDeriv (F_exB a_c q_e b_c p_e) w =
      f1DerivExB a_c q_e b_c p_e (w 0) * w 0 + f1DerivExB a_c q_e b_c p_e (w 2) * w 2 := by
  rw [radialDeriv_def, (hasFDerivAt_F_exB hq hp w).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, coordR4_apply]

/-- Verification of Example (b) assumptions (a), (b), and (c) (lines 395–400):
for `m ≥ 1`, `a_c j, b_c k > 0`, and `0 < p_e k < q_e j`, `F_exB` satisfies `ContDiff ℝ 2`,
`F 0 = 0`, and all structural hypotheses `(a)`, `(b)`, `(c)`. -/
theorem F_exB_satisfies_assumptions {m n : ℕ} (hm : 0 < m)
    {a_c q_e : Fin m → ℝ} {b_c p_e : Fin n → ℝ}
    (ha : ∀ j, 0 < a_c j) (hb : ∀ k, 0 < b_c k)
    (hq : ∀ j, 0 < q_e j) (hp : ∀ k, 0 < p_e k) (hpq : ∀ k j, p_e k < q_e j) :
    ContDiff ℝ 2 (F_exB a_c q_e b_c p_e) ∧
      F_exB a_c q_e b_c p_e 0 = 0 ∧
      ∃ (p q₁ q₂ C : ℝ), 0 < p ∧ 0 < q₁ ∧ q₁ ≤ q₂ ∧ 0 < C ∧
        (∀ w : R4, (p + 2) * radialDeriv (F_exB a_c q_e b_c p_e) w ≤
          radialDeriv (radialDeriv (F_exB a_c q_e b_c p_e)) w) ∧
        (∀ w : R4, ‖fderiv ℝ (fderiv ℝ (F_exB a_c q_e b_c p_e)) w‖ ≤
          C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂)) ∧
        (∃ u : EnergySpace, 0 < K (F_exB a_c q_e b_c p_e) u) := by
  let j₀ : Fin m := ⟨0, hm⟩
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  set p := Finset.univ.inf' hm_ne q_e
  have hp_pos : 0 < p := (Finset.lt_inf'_iff hm_ne).mpr fun j _ ↦ hq j
  have hp_le_q : ∀ j : Fin m, p ≤ q_e j := fun j ↦ Finset.inf'_le q_e (Finset.mem_univ j)
  have hp_gt_p : ∀ k : Fin n, p_e k < p := fun k ↦
    (Finset.lt_inf'_iff hm_ne).mpr fun j _ ↦ hpq k j
  let S : Finset ℝ := Finset.image q_e Finset.univ ∪ Finset.image p_e Finset.univ
  have hS : S.Nonempty := ⟨q_e j₀, Finset.mem_union_left _ (Finset.mem_image_of_mem _
    (Finset.mem_univ j₀))⟩
  set q₁ := S.min' hS
  set q₂ := S.max' hS
  have hq₁_pos : 0 < q₁ := (Finset.lt_min'_iff S hS).mpr fun r hr ↦ by
    rcases Finset.mem_union.mp hr with hj | hk
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj; exact hq j
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hk; exact hp k
  have hq₁₂ : q₁ ≤ q₂ := Finset.min'_le _ _ (Finset.max'_mem S hS)
  set C := 2 * ((∑ j : Fin m, a_c j * (q_e j + 2) * (q_e j + 1)) +
    ∑ k : Fin n, b_c k * (p_e k + 2) * (p_e k + 1)) + 1
  have hsum_nn : 0 ≤ (∑ j : Fin m, a_c j * (q_e j + 2) * (q_e j + 1)) +
      ∑ k : Fin n, b_c k * (p_e k + 2) * (p_e k + 1) :=
    add_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (ha j).le (by linarith [hq j]))
        (by linarith [hq j]))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hb k).le (by linarith [hp k]))
        (by linarith [hp k]))
  have hC : 0 < C := by linarith
  have hFa : ∀ w : R4, (p + 2) * radialDeriv (F_exB a_c q_e b_c p_e) w ≤
      radialDeriv (radialDeriv (F_exB a_c q_e b_c p_e)) w := by
    intro w
    rw [radialDeriv_radialDeriv_eq (contDiff_two_F_exB hq hp) w,
      radialDeriv_F_exB_eq hq hp w, (hasFDerivAt_fderiv_F_exB hq hp w).fderiv]
    simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, coordR4_apply]
    have h1d : ∀ x : ℝ, (p + 1) * (f1DerivExB a_c q_e b_c p_e x * x) ≤
        f1Deriv2ExB a_c q_e b_c p_e x * x * x := fun x ↦ by
      have hL : (p + 1) * (f1DerivExB a_c q_e b_c p_e x * x) =
          (∑ j : Fin m, a_c j * (q_e j + 2) * (p + 1) * |x| ^ (q_e j + 2)) -
            ∑ k : Fin n, b_c k * (p_e k + 2) * (p + 1) * |x| ^ (p_e k + 2) := by
        simp only [f1DerivExB, Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub]
        congr 1 <;> refine Finset.sum_congr rfl fun idx _ ↦ ?_
        · have hid := rpow_add_two_of_nonneg (abs_nonneg x) (hq idx)
          rw [hid, sq_abs]; ring
        · have hid := rpow_add_two_of_nonneg (abs_nonneg x) (hp idx)
          rw [hid, sq_abs]; ring
      have hR : f1Deriv2ExB a_c q_e b_c p_e x * x * x =
          (∑ j : Fin m, a_c j * (q_e j + 2) * (q_e j + 1) * |x| ^ (q_e j + 2)) -
            ∑ k : Fin n, b_c k * (p_e k + 2) * (p_e k + 1) * |x| ^ (p_e k + 2) := by
        simp only [f1Deriv2ExB, Finset.sum_mul, sub_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun idx _ ↦ ?_
        · have hid := rpow_add_two_of_nonneg (abs_nonneg x) (hq idx)
          rw [hid, sq_abs]; ring
        · have hid := rpow_add_two_of_nonneg (abs_nonneg x) (hp idx)
          rw [hid, sq_abs]; ring
      rw [hL, hR]
      refine sub_le_sub (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_le_sum fun k _ ↦ ?_)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [hp_le_q j])
            (mul_nonneg (ha j).le (by linarith [hq j])))
          (Real.rpow_nonneg (abs_nonneg x) _)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [hp_gt_p k])
            (mul_nonneg (hb k).le (by linarith [hp k])))
          (Real.rpow_nonneg (abs_nonneg x) _)
    have h0 := h1d (w 0)
    have h2 := h1d (w 2)
    linarith
  have hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ (F_exB a_c q_e b_c p_e)) w‖ ≤
      C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂) := by
    intro w
    rw [(hasFDerivAt_fderiv_F_exB hq hp w).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₁ ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₂ ↦ ?_
    simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul,
      coordR4_apply, Real.norm_eq_abs]
    have hc : ∀ (i : Fin 4) (v : R4), |v i| ≤ ‖v‖ := fun i v ↦ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hr_bd : ∀ r ∈ S, ∀ x : ℝ, |x| ≤ ‖w‖ → |x| ^ r ≤ ‖w‖ ^ q₁ + ‖w‖ ^ q₂ := by
      intro r hr x hx
      have hr1 : q₁ ≤ r := Finset.min'_le S r hr
      have hr2 : r ≤ q₂ := Finset.le_max' S r hr
      have hpow : |x| ^ r ≤ ‖w‖ ^ r :=
        Real.rpow_le_rpow (abs_nonneg _) hx (hq₁_pos.le.trans hr1)
      rcases le_or_gt ‖w‖ 1 with hw1 | hw1
      · have hle : ‖w‖ ^ r ≤ ‖w‖ ^ q₁ :=
          Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg w) hw1 hq₁_pos.le hr1
        linarith [Real.rpow_nonneg (norm_nonneg w) q₂]
      · have hle : ‖w‖ ^ r ≤ ‖w‖ ^ q₂ :=
          Real.rpow_le_rpow_of_exponent_le hw1.le hr2
        linarith [Real.rpow_nonneg (norm_nonneg w) q₁]
    have hbd2 : ∀ i : Fin 4,
        |f1Deriv2ExB a_c q_e b_c p_e (w i)| ≤
          ((∑ j : Fin m, a_c j * (q_e j + 2) * (q_e j + 1)) +
            ∑ k : Fin n, b_c k * (p_e k + 2) * (p_e k + 1)) * (‖w‖ ^ q₁ + ‖w‖ ^ q₂) := by
      intro i
      rw [f1Deriv2ExB]
      refine (abs_sub _ _).trans ?_
      have hA : |∑ j : Fin m, a_c j * ((q_e j + 2) * ((q_e j + 1) * |w i| ^ q_e j))| ≤
          (∑ j : Fin m, a_c j * (q_e j + 2) * (q_e j + 1)) * (‖w‖ ^ q₁ + ‖w‖ ^ q₂) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hmem : q_e j ∈ S :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have hpos : 0 ≤ a_c j * (q_e j + 2) * (q_e j + 1) * |w i| ^ q_e j :=
          mul_nonneg (mul_nonneg (mul_nonneg (ha j).le (by linarith [hq j]))
            (by linarith [hq j])) (Real.rpow_nonneg (abs_nonneg _) _)
        rw [show a_c j * ((q_e j + 2) * ((q_e j + 1) * |w i| ^ q_e j)) =
            a_c j * (q_e j + 2) * (q_e j + 1) * |w i| ^ q_e j by ring, abs_of_nonneg hpos]
        exact mul_le_mul_of_nonneg_left (hr_bd _ hmem _ (hc i w))
          (mul_nonneg (mul_nonneg (ha j).le (by linarith [hq j])) (by linarith [hq j]))
      have hB : |∑ k : Fin n, b_c k * ((p_e k + 2) * ((p_e k + 1) * |w i| ^ p_e k))| ≤
          (∑ k : Fin n, b_c k * (p_e k + 2) * (p_e k + 1)) * (‖w‖ ^ q₁ + ‖w‖ ^ q₂) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hmem : p_e k ∈ S :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        have hpos : 0 ≤ b_c k * (p_e k + 2) * (p_e k + 1) * |w i| ^ p_e k :=
          mul_nonneg (mul_nonneg (mul_nonneg (hb k).le (by linarith [hp k]))
            (by linarith [hp k])) (Real.rpow_nonneg (abs_nonneg _) _)
        rw [show b_c k * ((p_e k + 2) * ((p_e k + 1) * |w i| ^ p_e k)) =
            b_c k * (p_e k + 2) * (p_e k + 1) * |w i| ^ p_e k by ring, abs_of_nonneg hpos]
        exact mul_le_mul_of_nonneg_left (hr_bd _ hmem _ (hc i w))
          (mul_nonneg (mul_nonneg (hb k).le (by linarith [hp k])) (by linarith [hp k]))
      linarith
    have hterm : ∀ i : Fin 4,
        |f1Deriv2ExB a_c q_e b_c p_e (w i) * h₁ i * h₂ i| ≤
          ((∑ j : Fin m, a_c j * (q_e j + 2) * (q_e j + 1)) +
            ∑ k : Fin n, b_c k * (p_e k + 2) * (p_e k + 1)) *
            (‖w‖ ^ q₁ + ‖w‖ ^ q₂) * ‖h₁‖ * ‖h₂‖ := fun i ↦ by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hbd2 i) (hc i h₁) (abs_nonneg _) (by positivity))
        (hc i h₂) (abs_nonneg _) (by positivity)
    have htri := abs_add_le
      (f1Deriv2ExB a_c q_e b_c p_e (w 0) * h₁ 0 * h₂ 0)
      (f1Deriv2ExB a_c q_e b_c p_e (w 2) * h₁ 2 * h₂ 2)
    have hnn : 0 ≤ (‖w‖ ^ q₁ + ‖w‖ ^ q₂) * ‖h₁‖ * ‖h₂‖ := by positivity
    linarith [htri, hterm 0, hterm 2]
  have hFc : ∃ u : EnergySpace, 0 < K (F_exB a_c q_e b_c p_e) u := by
    let φ := TauCeti.realLineGaussianH2
    have hφ_int : ∀ r : ℝ, 0 < r →
        Integrable (fun x ↦ |h2ValueL φ x| ^ (r + 2)) volume := fun r hr ↦ by
      have hint := integrable_norm_jet1_rpow hr.le (energyMk φ 0)
      refine hint.mono'
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (h2ValueL φ)))
        (Eventually.of_forall fun x ↦ ?_)
      have hle : |h2ValueL φ x| ≤ ‖jet1 (energyMk φ 0) x‖ := by
        have hsq : |h2ValueL φ x| ^ 2 ≤ ‖jet1 (energyMk φ 0) x‖ ^ 2 := by
          rw [norm_sq_jet1, energyMk_fst, energyMk_snd, sq_abs]
          nlinarith [sq_nonneg (h2DerivL φ x), sq_nonneg (h2ValueL (0 : H2R) x),
            sq_nonneg (h2DerivL (0 : H2R) x)]
        nlinarith [norm_nonneg (jet1 (energyMk φ 0) x), abs_nonneg (h2ValueL φ x)]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) hle (by linarith)
    have hφ_pos : ∀ r : ℝ, 0 < r →
        0 < ∫ x, |h2ValueL φ x| ^ (r + 2) := fun r hr ↦ by
      have hint := hφ_int r hr
      have hset : ∫ x in Icc (0 : ℝ) 1, |h2ValueL φ x| ^ (r + 2) ≤
          ∫ x, |h2ValueL φ x| ^ (r + 2) :=
        setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ by positivity)
      set c₀ := Real.exp (-1) ^ (r + 2)
      have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (Real.exp_pos _) _
      have hlow : ∫ _ in Icc (0 : ℝ) 1, c₀ ≤
          ∫ x in Icc (0 : ℝ) 1, |h2ValueL φ x| ^ (r + 2) := by
        refine setIntegral_mono_ae_restrict (integrableOn_const (by simp)) hint.integrableOn ?_
        filter_upwards [ae_restrict_of_ae h2ValueL_realLineGaussianH2_ae,
          ae_restrict_mem measurableSet_Icc] with x hx hxI
        rw [hx, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-1) ≤ Real.exp (-x ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [hxI.1, hxI.2])
        exact Real.rpow_le_rpow (Real.exp_pos _).le hexp (by linarith)
      have hvol : ∫ _ in Icc (0 : ℝ) 1, c₀ = c₀ := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
          sub_zero, one_smul]
      linarith
    let Iφ : ℝ → ℝ := fun r ↦ ∫ x, |h2ValueL φ x| ^ (r + 2)
    have hK_scale : ∀ t : ℝ, 0 < t →
        K (F_exB a_c q_e b_c p_e) (energyMk (t • φ) 0) =
          (∑ j : Fin m, a_c j * t ^ (q_e j + 2) * Iφ (q_e j)) -
            ∑ k : Fin n, b_c k * t ^ (p_e k + 2) * Iφ (p_e k) := fun t ht ↦ by
      rw [K_def]
      have hae : (fun x ↦ F_exB a_c q_e b_c p_e (jet1 (energyMk (t • φ) 0) x)) =ᵐ[volume]
          fun x ↦ (∑ j : Fin m, a_c j * t ^ (q_e j + 2) * |h2ValueL φ x| ^ (q_e j + 2)) -
            ∑ k : Fin n, b_c k * t ^ (p_e k + 2) * |h2ValueL φ x| ^ (p_e k + 2) := by
        filter_upwards [Lp.coeFn_smul t (h2ValueL φ),
          Lp.coeFn_zero ℝ (2 : ENNReal) (volume : Measure ℝ)] with x htx hz
        rw [F_exB_def, jet1_apply_0, jet1_apply_2, energyMk_fst, energyMk_snd,
          map_zero, hz, Pi.zero_apply, abs_zero, map_smul, htx, Pi.smul_apply, smul_eq_mul,
          abs_mul, abs_of_pos ht]
        have hq0 : ∀ j : Fin m, (0 : ℝ) ^ (q_e j + 2) = 0 :=
          fun j ↦ Real.zero_rpow (by linarith [hq j])
        have hp0 : ∀ k : Fin n, (0 : ℝ) ^ (p_e k + 2) = 0 :=
          fun k ↦ Real.zero_rpow (by linarith [hp k])
        simp only [hq0, hp0, mul_zero, Finset.sum_const_zero, sub_zero, add_zero]
        congr 1 <;> refine Finset.sum_congr rfl fun idx _ ↦ ?_
        · rw [Real.mul_rpow ht.le (abs_nonneg _), mul_assoc]
        · rw [Real.mul_rpow ht.le (abs_nonneg _), mul_assoc]
      rw [integral_congr_ae hae]
      have hint1 : Integrable
          (fun x ↦ ∑ j : Fin m, a_c j * t ^ (q_e j + 2) * |h2ValueL φ x| ^ (q_e j + 2)) volume :=
        integrable_finsetSum Finset.univ fun j _ ↦ (hφ_int (q_e j) (hq j)).const_mul _
      have hint2 : Integrable
          (fun x ↦ ∑ k : Fin n, b_c k * t ^ (p_e k + 2) * |h2ValueL φ x| ^ (p_e k + 2)) volume :=
        integrable_finsetSum Finset.univ fun k _ ↦ (hφ_int (p_e k) (hp k)).const_mul _
      rw [integral_sub hint1 hint2,
        integral_finsetSum Finset.univ fun j _ ↦ (hφ_int (q_e j) (hq j)).const_mul _,
        integral_finsetSum Finset.univ fun k _ ↦ (hφ_int (p_e k) (hp k)).const_mul _]
      congr 1 <;> refine Finset.sum_congr rfl fun idx _ ↦ by rw [integral_const_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨energyMk ((1 : ℝ) • φ) 0, ?_⟩
      rw [hK_scale 1 zero_lt_one]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Real.one_rpow, mul_one]
      exact Finset.sum_pos (fun j _ ↦ mul_pos (ha j) (hφ_pos (q_e j) (hq j))) hm_ne
    · have hn_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      set pMax := Finset.univ.sup' hn_ne p_e
      have hpMax : pMax < q_e j₀ :=
        (Finset.sup'_lt_iff hn_ne).mpr fun k _ ↦ hpq k j₀
      have hp_le_max : ∀ k : Fin n, p_e k ≤ pMax := fun k ↦ Finset.le_sup' p_e (Finset.mem_univ k)
      set δ := q_e j₀ - pMax
      have hδ : 0 < δ := sub_pos.mpr hpMax
      set A₀ := a_c j₀ * Iφ (q_e j₀)
      have hA₀ : 0 < A₀ := mul_pos (ha j₀) (hφ_pos (q_e j₀) (hq j₀))
      set B₀ := ∑ k : Fin n, b_c k * Iφ (p_e k)
      have hB₀ : 0 ≤ B₀ :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hb k).le (hφ_pos (p_e k) (hp k)).le
      set t := max 1 (((B₀ + 1) / A₀) ^ (1 / δ))
      have ht_ge : 1 ≤ t := le_max_left _ _
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge
      have ht_pow : B₀ + 1 ≤ A₀ * t ^ δ := by
        have h1 : (B₀ + 1) / A₀ = (((B₀ + 1) / A₀) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (div_nonneg (by linarith) hA₀.le), one_div_mul_cancel hδ.ne',
            Real.rpow_one]
        have h2 : (B₀ + 1) / A₀ ≤ t ^ δ :=
          h1.symm ▸ Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (by linarith) hA₀.le) _)
            (le_max_right _ _) hδ.le
        exact ((div_le_iff₀ hA₀).mp h2).trans_eq (mul_comm _ _)
      refine ⟨energyMk (t • φ) 0, ?_⟩
      rw [hK_scale t ht_pos]
      have hlow : A₀ * t ^ (q_e j₀ + 2) ≤ ∑ j : Fin m, a_c j * t ^ (q_e j + 2) * Iφ (q_e j) := by
        have h0 := Finset.single_le_sum (f := fun j : Fin m ↦ a_c j * t ^ (q_e j + 2) * Iφ (q_e j))
          (fun j _ ↦ mul_nonneg (mul_nonneg (ha j).le (Real.rpow_nonneg ht_pos.le _))
            (hφ_pos (q_e j) (hq j)).le) (Finset.mem_univ j₀)
        linarith
      have hup : ∑ k : Fin n, b_c k * t ^ (p_e k + 2) * Iφ (p_e k) ≤ B₀ * t ^ (pMax + 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hpow : t ^ (p_e k + 2) ≤ t ^ (pMax + 2) :=
          Real.rpow_le_rpow_of_exponent_le ht_ge (by linarith [hp_le_max k])
        calc b_c k * t ^ (p_e k + 2) * Iφ (p_e k)
            = (b_c k * Iφ (p_e k)) * t ^ (p_e k + 2) := by ring
          _ ≤ (b_c k * Iφ (p_e k)) * t ^ (pMax + 2) :=
              mul_le_mul_of_nonneg_left hpow
                (mul_nonneg (hb k).le (hφ_pos (p_e k) (hp k)).le)
      have hsplit : t ^ (q_e j₀ + 2) = t ^ δ * t ^ (pMax + 2) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      have hstrict : B₀ * t ^ (pMax + 2) < A₀ * t ^ (q_e j₀ + 2) := by
        rw [hsplit]
        have hlt : B₀ < A₀ * t ^ δ := by linarith
        calc B₀ * t ^ (pMax + 2) < (A₀ * t ^ δ) * t ^ (pMax + 2) :=
              mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos ht_pos _)
          _ = A₀ * (t ^ δ * t ^ (pMax + 2)) := by ring
      linarith
  exact ⟨contDiff_two_F_exB hq hp, F_exB_zero hq hp, p, q₁, q₂, C,
    hp_pos, hq₁_pos, hq₁₂, hC, hFa, hFb, hFc⟩

/-! ### Example (c) (line 401, repaired): Sum of Homogeneous `(p + 2)` and `(q + 2)` Potentials -/

/-- Two-dimensional Euclidean plane `ℝ²` carrying `(u, ∂_x u)` and `(v, ∂_x v)`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

private def proj01 : R4 →L[ℝ] R2 :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![coordR4 0, coordR4 1])

private def proj23 : R4 →L[ℝ] R2 :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![coordR4 2, coordR4 3])

private lemma proj01_zero : proj01 0 = 0 := map_zero proj01

private lemma proj23_zero : proj23 0 = 0 := map_zero proj23

private lemma radialDeriv_comp_clm {H : R2 → ℝ} (hH : Differentiable ℝ H) (L : R4 →L[ℝ] R2)
    (w : R4) :
    radialDeriv (H ∘ L) w = fderiv ℝ H (L w) (L w) := by
  rw [radialDeriv_def,
    ((hH (L w)).hasFDerivAt.comp w L.hasFDerivAt).fderiv, comp_apply]

private lemma fderiv_radialDeriv_of_homogeneous {H : R2 → ℝ} (hH : ContDiff ℝ 2 H) {r : ℝ}
    (hhom : ∀ (t : ℝ) (z : R2), 0 < t → H (t • z) = t ^ (r + 2) * H z) (z : R2) :
    fderiv ℝ H z z = (r + 2) * H z := by
  have hL : HasDerivAt (fun t : ℝ ↦ H (t • z)) (fderiv ℝ H z z) 1 := by
    have h1 : DifferentiableAt ℝ H ((1 : ℝ) • z) := by
      rw [one_smul]; exact hH.differentiable (by norm_num) z
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • z) z 1 := by
      simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const z
    have hc := h1.hasFDerivAt.comp_hasDerivAt 1 hsmul
    change HasDerivAt (fun t : ℝ ↦ H (t • z)) (fderiv ℝ H ((1 : ℝ) • z) z) 1 at hc
    simpa only [one_smul] using hc
  have hR : HasDerivAt (fun t : ℝ ↦ t ^ (r + 2) * H z) ((r + 2) * H z) 1 := by
    simpa only [Real.one_rpow, mul_one] using
      (Real.hasDerivAt_rpow_const (p := r + 2) (Or.inl one_ne_zero)).mul_const (H z)
  exact hL.unique (hR.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht ↦ hhom t z ht))

private lemma secondDeriv_homogeneous {H : R2 → ℝ} (hH : ContDiff ℝ 2 H) {r : ℝ}
    (hhom : ∀ (t : ℝ) (z : R2), 0 < t → H (t • z) = t ^ (r + 2) * H z)
    {t : ℝ} (ht : 0 < t) (z : R2) :
    fderiv ℝ (fderiv ℝ H) (t • z) = t ^ r • fderiv ℝ (fderiv ℝ H) z := by
  have hd1 : ∀ y : R2, fderiv ℝ H (t • y) = t ^ (r + 1) • fderiv ℝ H y := by
    intro y
    have hL : HasFDerivAt (fun u : R2 ↦ H (t • u))
        ((fderiv ℝ H (t • y)).comp (t • ContinuousLinearMap.id ℝ R2)) y :=
      (hH.differentiable (by norm_num) (t • y)).hasFDerivAt.comp y
        ((ContinuousLinearMap.id ℝ R2).hasFDerivAt.const_smul t)
    have hR : HasFDerivAt (fun u : R2 ↦ t ^ (r + 2) * H u)
        (t ^ (r + 2) • fderiv ℝ H y) y :=
      (hH.differentiable (by norm_num) y).hasFDerivAt.const_mul (t ^ (r + 2))
    have heq : (fun u : R2 ↦ H (t • u)) = fun u : R2 ↦ t ^ (r + 2) * H u :=
      funext fun u ↦ hhom t u ht
    have hder := (heq ▸ hL).unique hR
    ext h
    have hap := congrArg (fun φ : R2 →L[ℝ] ℝ ↦ φ h) hder
    simp only [comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hap
    have hap' : t * fderiv ℝ H (t • y) h = t ^ (r + 2) * fderiv ℝ H y h := by
      have hlin : fderiv ℝ H (t • y) (t • h) = t * fderiv ℝ H (t • y) h := by
        rw [map_smul, smul_eq_mul]
      linarith
    have hr1 : t ^ (r + 2) = t * t ^ (r + 1) := by
      rw [show r + 2 = 1 + (r + 1) by ring, Real.rpow_add ht, Real.rpow_one]
    rw [hr1] at hap'
    simp only [smul_apply, smul_eq_mul]
    exact mul_left_cancel₀ ht.ne' (by linarith)
  have hL2 : HasFDerivAt (fun u : R2 ↦ fderiv ℝ H (t • u))
      ((fderiv ℝ (fderiv ℝ H) (t • z)).comp (t • ContinuousLinearMap.id ℝ R2)) z :=
    ((hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (t • z)).hasFDerivAt.comp
      z ((ContinuousLinearMap.id ℝ R2).hasFDerivAt.const_smul t)
  have hR2 : HasFDerivAt (fun u : R2 ↦ t ^ (r + 1) • fderiv ℝ H u)
      (t ^ (r + 1) • fderiv ℝ (fderiv ℝ H) z) z :=
    ((hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z).hasFDerivAt.const_smul
      (t ^ (r + 1))
  have heq2 : (fun u : R2 ↦ fderiv ℝ H (t • u)) = fun u : R2 ↦ t ^ (r + 1) • fderiv ℝ H u :=
    funext hd1
  have hder2 := (heq2 ▸ hL2).unique hR2
  ext h₁ h₂
  have hap := congrArg (fun φ : R2 →L[ℝ] R2 →L[ℝ] ℝ ↦ φ h₁ h₂) hder2
  simp only [comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hap
  have hlin : fderiv ℝ (fderiv ℝ H) (t • z) (t • h₁) h₂ =
      t * fderiv ℝ (fderiv ℝ H) (t • z) h₁ h₂ := by
    rw [map_smul, smul_apply, smul_eq_mul]
  have hr2 : t ^ (r + 1) = t * t ^ r := by
    rw [show r + 1 = 1 + r by ring, Real.rpow_add ht, Real.rpow_one]
  rw [hlin, hr2] at hap
  simp only [smul_apply, smul_eq_mul]
  exact mul_left_cancel₀ ht.ne' (by linarith)

private lemma secondDeriv_zero_of_homogeneous {H : R2 → ℝ} (hH : ContDiff ℝ 2 H) {r : ℝ}
    (hr : 0 < r) (hhom : ∀ (t : ℝ) (z : R2), 0 < t → H (t • z) = t ^ (r + 2) * H z) :
    fderiv ℝ (fderiv ℝ H) 0 = 0 := by
  ext h₁ h₂
  have hcont : Continuous (fun z : R2 ↦ fderiv ℝ (fderiv ℝ H) z h₁ h₂) :=
    ((((hH.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuous.clm_apply continuous_const).clm_apply continuous_const)
  have hlim0 : Tendsto (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ H) (t • h₁) h₁ h₂) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ H) 0 h₁ h₂)) := by
    have hsmul : Tendsto (fun t : ℝ ↦ t • h₁) (𝓝[>] 0) (𝓝 (0 : R2)) := by
      have hc : Continuous (fun t : ℝ ↦ t • h₁) := continuous_id.smul continuous_const
      simpa only [zero_smul] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact (hcont.continuousAt (x := (0 : R2))).tendsto.comp hsmul
  have hlim_rhs : Tendsto (fun t : ℝ ↦ t ^ r * fderiv ℝ (fderiv ℝ H) h₁ h₁ h₂) (𝓝[>] 0)
      (𝓝 (0 : ℝ)) := by
    have hc : Continuous (fun t : ℝ ↦ t ^ r * fderiv ℝ (fderiv ℝ H) h₁ h₁ h₂) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hr.le).mul continuous_const
    simpa only [id_eq, Real.zero_rpow hr.ne', zero_mul] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      fderiv ℝ (fderiv ℝ H) (t • h₁) h₁ h₂ = t ^ r * fderiv ℝ (fderiv ℝ H) h₁ h₁ h₂ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [secondDeriv_homogeneous hH hhom ht h₁]
    simp only [smul_apply, smul_eq_mul]
  exact tendsto_nhds_unique (hlim0.congr' hev) hlim_rhs

private lemma norm_secondDeriv_homogeneous_bound {H : R2 → ℝ} (hH : ContDiff ℝ 2 H) {r : ℝ}
    (hr : 0 < r) (hhom : ∀ (t : ℝ) (z : R2), 0 < t → H (t • z) = t ^ (r + 2) * H z) :
    ∃ C > 0, ∀ z : R2, ‖fderiv ℝ (fderiv ℝ H) z‖ ≤ C * ‖z‖ ^ r := by
  have hcont : Continuous (fun z : R2 ↦ ‖fderiv ℝ (fderiv ℝ H) z‖) :=
    ((hH.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous.norm
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : R2) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hcont.continuousOn
  set C := max 1 ‖fderiv ℝ (fderiv ℝ H) z₀‖
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, fun z ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · rw [secondDeriv_zero_of_homogeneous hH hr hhom, ContinuousLinearMap.opNorm_zero, norm_zero,
      Real.zero_rpow hr.ne', mul_zero]
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : R2 := (‖z‖⁻¹) • z
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn),
        inv_mul_cancel₀ hzn.ne']
    have hu_mem : u ∈ Metric.closedBall (0 : R2) 1 := by rw [mem_closedBall_zero_iff, hu]
    have hzu : z = ‖z‖ • u := by
      simp only [u, smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
    have hbd : ‖fderiv ℝ (fderiv ℝ H) u‖ ≤ C := (hz₀ hu_mem).trans (le_max_right _ _)
    have hhom_le : ‖fderiv ℝ (fderiv ℝ H) (‖z‖ • u)‖ ≤
        ‖z‖ ^ r * ‖fderiv ℝ (fderiv ℝ H) u‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₁ ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₂ ↦ ?_
      have hap : fderiv ℝ (fderiv ℝ H) (‖z‖ • u) h₁ h₂ =
          ‖z‖ ^ r * fderiv ℝ (fderiv ℝ H) u h₁ h₂ := by
        rw [secondDeriv_homogeneous hH hhom hzn u]
        simp only [smul_apply, smul_eq_mul]
      rw [hap, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hzn.le _)]
      have h12 := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ H) u h₁) h₂).trans
        (mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ H) u) h₁) (norm_nonneg _))
      calc ‖z‖ ^ r * ‖fderiv ℝ (fderiv ℝ H) u h₁ h₂‖
          ≤ ‖z‖ ^ r * (‖fderiv ℝ (fderiv ℝ H) u‖ * ‖h₁‖ * ‖h₂‖) :=
            mul_le_mul_of_nonneg_left h12 (Real.rpow_nonneg hzn.le _)
        _ = ‖z‖ ^ r * ‖fderiv ℝ (fderiv ℝ H) u‖ * ‖h₁‖ * ‖h₂‖ := by ring
    calc ‖fderiv ℝ (fderiv ℝ H) z‖
        = ‖fderiv ℝ (fderiv ℝ H) (‖z‖ • u)‖ := by rw [← hzu]
      _ ≤ ‖z‖ ^ r * ‖fderiv ℝ (fderiv ℝ H) u‖ := hhom_le
      _ ≤ ‖z‖ ^ r * C := mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hzn.le _)
      _ = C * ‖z‖ ^ r := mul_comm _ _

/-- Repaired Example (c) nonlinearity (line 401):
`F(u, ∂_x u, v, ∂_x v) = (F₂ + F₃)(u, ∂_x u) + (F₂ + F₃)(v, ∂_x v)`. -/
def F_exC (F₂ F₃ : R2 → ℝ) (w : R4) : ℝ :=
  F₂ (proj01 w) + F₃ (proj01 w) + F₂ (proj23 w) + F₃ (proj23 w)

private lemma F_exC_def (F₂ F₃ : R2 → ℝ) (w : R4) :
    F_exC F₂ F₃ w = F₂ (proj01 w) + F₃ (proj01 w) + F₂ (proj23 w) + F₃ (proj23 w) := (rfl)

/-- Coordinate evaluation of `F_exC F₂ F₃` in terms of `(w₀, w₁)` and `(w₂, w₃)`. -/
theorem F_exC_apply (F₂ F₃ : R2 → ℝ) (w : R4) :
    F_exC F₂ F₃ w =
      F₂ (WithLp.toLp 2 ![w 0, w 1]) + F₃ (WithLp.toLp 2 ![w 0, w 1]) +
        F₂ (WithLp.toLp 2 ![w 2, w 3]) + F₃ (WithLp.toLp 2 ![w 2, w 3]) := by
  rw [F_exC_def]
  have h01 : proj01 w = WithLp.toLp 2 ![w 0, w 1] := by
    ext i
    fin_cases i <;> rfl
  have h23 : proj23 w = WithLp.toLp 2 ![w 2, w 3] := by
    ext i
    fin_cases i <;> rfl
  rw [h01, h23]

/-- Verification of Example (c) (line 401, repaired with `(p + 2)`/`(q + 2)` homogeneity,
`ContDiff ℝ 2`, `0 ≤ F₃`, and nontriviality of `F₃` or nonnegative `F₂`) satisfying `F 0 = 0`,
`ContDiff ℝ 2`, and assumptions (a)–(c). -/
theorem F_exC_satisfies_assumptions {F₂ F₃ : R2 → ℝ} {p q : ℝ}
    (hp : 0 < p) (hpq : p < q)
    (hF2 : ContDiff ℝ 2 F₂) (hF3 : ContDiff ℝ 2 F₃)
    (hhom2 : ∀ (t : ℝ) (z : R2), 0 < t → F₂ (t • z) = t ^ (p + 2) * F₂ z)
    (hhom3 : ∀ (t : ℝ) (z : R2), 0 < t → F₃ (t • z) = t ^ (q + 2) * F₃ z)
    (hF3_nonneg : ∀ z : R2, 0 ≤ F₃ z)
    (hpos : (∃ z₀ : R2, 0 < F₃ z₀) ∨ ((∀ z : R2, 0 ≤ F₂ z) ∧ ∃ z₀ : R2, 0 < F₂ z₀)) :
    ContDiff ℝ 2 (F_exC F₂ F₃) ∧
      F_exC F₂ F₃ 0 = 0 ∧
      ∃ C > 0,
        (∀ w : R4, (p + 2) * radialDeriv (F_exC F₂ F₃) w ≤
          radialDeriv (radialDeriv (F_exC F₂ F₃)) w) ∧
        (∀ w : R4, ‖fderiv ℝ (fderiv ℝ (F_exC F₂ F₃)) w‖ ≤ C * (‖w‖ ^ p + ‖w‖ ^ q)) ∧
        (∃ u : EnergySpace, 0 < K (F_exC F₂ F₃) u) := by
  have hq : 0 < q := lt_trans hp hpq
  have hhom_zero : ∀ {H : R2 → ℝ} {r : ℝ}, 0 < r → Continuous H →
      (∀ (t : ℝ) (z : R2), 0 < t → H (t • z) = t ^ (r + 2) * H z) → H 0 = 0 := by
    intro H r hr hHc hhm
    have hlimL : Tendsto (fun t : ℝ ↦ H (t • (0 : R2))) (𝓝[>] 0) (𝓝 (H 0)) := by
      simp only [smul_zero]; exact tendsto_const_nhds
    have hlimR : Tendsto (fun t : ℝ ↦ t ^ (r + 2) * H 0) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ t ^ (r + 2) * H 0) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).mul continuous_const
      simpa only [id_eq, Real.zero_rpow (by linarith : r + 2 ≠ 0), zero_mul] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, H (t • 0) = t ^ (r + 2) * H 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht; exact hhm t 0 ht
    exact tendsto_nhds_unique (hlimL.congr' hev) hlimR
  have hF2_zero : F₂ 0 = 0 := hhom_zero hp hF2.continuous hhom2
  have hF3_zero : F₃ 0 = 0 := hhom_zero hq hF3.continuous hhom3
  have hF0 : F_exC F₂ F₃ 0 = 0 := by
    rw [F_exC_def, proj01_zero, proj23_zero, hF2_zero, hF3_zero]; ring
  have hFC2 : ContDiff ℝ 2 (F_exC F₂ F₃) := by
    have heq : F_exC F₂ F₃ =
        ((F₂ ∘ proj01) + (F₃ ∘ proj01)) + ((F₂ ∘ proj23) + (F₃ ∘ proj23)) := by
      ext w; simp [F_exC_def, add_assoc]
    rw [heq]
    exact (((hF2.comp proj01.contDiff).add (hF3.comp proj01.contDiff)).add
      ((hF2.comp proj23.contDiff).add (hF3.comp proj23.contDiff)))
  have hradial1 : ∀ (H : R2 → ℝ) (hH : ContDiff ℝ 2 H) (r : ℝ)
      (hhm : ∀ (t : ℝ) (z : R2), 0 < t → H (t • z) = t ^ (r + 2) * H z)
      (L : R4 →L[ℝ] R2) (w : R4),
      radialDeriv (H ∘ L) w = (r + 2) * H (L w) ∧
        radialDeriv (radialDeriv (H ∘ L)) w = (r + 2) ^ 2 * H (L w) := by
    intro H hH r hhm L w
    have hD1 : ∀ y : R4, radialDeriv (H ∘ L) y = (r + 2) * H (L y) := fun y ↦ by
      rw [radialDeriv_comp_clm (hH.differentiable (by norm_num)) L y,
        fderiv_radialDeriv_of_homogeneous hH hhm (L y)]
    refine ⟨hD1 w, ?_⟩
    have heq : radialDeriv (H ∘ L) = fun y : R4 ↦ (r + 2) * H (L y) := funext hD1
    rw [radialDeriv_def, heq]
    have hder : HasFDerivAt (fun y : R4 ↦ (r + 2) * H (L y))
        ((r + 2) • ((fderiv ℝ H (L w)).comp L)) w :=
      ((hH.differentiable (by norm_num) (L w)).hasFDerivAt.comp w
        L.hasFDerivAt).const_mul (r + 2)
    rw [hder.fderiv]
    simp only [smul_apply, comp_apply, smul_eq_mul]
    rw [fderiv_radialDeriv_of_homogeneous hH hhm (L w)]
    ring
  have hFa : ∀ w : R4, (p + 2) * radialDeriv (F_exC F₂ F₃) w ≤
      radialDeriv (radialDeriv (F_exC F₂ F₃)) w := fun w ↦ by
    have hrad_sum : ∀ y : R4,
        radialDeriv (F_exC F₂ F₃) y =
          (p + 2) * F₂ (proj01 y) + (q + 2) * F₃ (proj01 y) +
            (p + 2) * F₂ (proj23 y) + (q + 2) * F₃ (proj23 y) := fun y ↦ by
      have d1 := ((hF2.differentiable (by norm_num) (proj01 y)).hasFDerivAt.comp y
        proj01.hasFDerivAt)
      have d2 := ((hF3.differentiable (by norm_num) (proj01 y)).hasFDerivAt.comp y
        proj01.hasFDerivAt)
      have d3 := ((hF2.differentiable (by norm_num) (proj23 y)).hasFDerivAt.comp y
        proj23.hasFDerivAt)
      have d4 := ((hF3.differentiable (by norm_num) (proj23 y)).hasFDerivAt.comp y
        proj23.hasFDerivAt)
      have htot : HasFDerivAt (F_exC F₂ F₃)
          (((fderiv ℝ F₂ (proj01 y)).comp proj01 + (fderiv ℝ F₃ (proj01 y)).comp proj01 +
            (fderiv ℝ F₂ (proj23 y)).comp proj23) + (fderiv ℝ F₃ (proj23 y)).comp proj23) y :=
        ((d1.add d2).add d3).add d4
      rw [radialDeriv_def, htot.fderiv]
      simp only [add_apply, comp_apply]
      rw [fderiv_radialDeriv_of_homogeneous hF2 hhom2,
        fderiv_radialDeriv_of_homogeneous hF3 hhom3,
        fderiv_radialDeriv_of_homogeneous hF2 hhom2,
        fderiv_radialDeriv_of_homogeneous hF3 hhom3]
    have heq : radialDeriv (F_exC F₂ F₃) = fun y : R4 ↦
        (p + 2) * F₂ (proj01 y) + (q + 2) * F₃ (proj01 y) +
          (p + 2) * F₂ (proj23 y) + (q + 2) * F₃ (proj23 y) := funext hrad_sum
    have d1' := ((hF2.differentiable (by norm_num) (proj01 w)).hasFDerivAt.comp w
      proj01.hasFDerivAt).const_mul (p + 2)
    have d2' := ((hF3.differentiable (by norm_num) (proj01 w)).hasFDerivAt.comp w
      proj01.hasFDerivAt).const_mul (q + 2)
    have d3' := ((hF2.differentiable (by norm_num) (proj23 w)).hasFDerivAt.comp w
      proj23.hasFDerivAt).const_mul (p + 2)
    have d4' := ((hF3.differentiable (by norm_num) (proj23 w)).hasFDerivAt.comp w
      proj23.hasFDerivAt).const_mul (q + 2)
    have hder_rad : HasFDerivAt
        (fun y : R4 ↦
          (p + 2) * F₂ (proj01 y) + (q + 2) * F₃ (proj01 y) +
            (p + 2) * F₂ (proj23 y) + (q + 2) * F₃ (proj23 y))
        ((((p + 2) • (fderiv ℝ F₂ (proj01 w)).comp proj01 +
            (q + 2) • (fderiv ℝ F₃ (proj01 w)).comp proj01) +
          (p + 2) • (fderiv ℝ F₂ (proj23 w)).comp proj23) +
          (q + 2) • (fderiv ℝ F₃ (proj23 w)).comp proj23) w :=
      ((d1'.add d2').add d3').add d4'
    have hrad2 : radialDeriv (radialDeriv (F_exC F₂ F₃)) w =
        (p + 2) ^ 2 * F₂ (proj01 w) + (q + 2) ^ 2 * F₃ (proj01 w) +
          (p + 2) ^ 2 * F₂ (proj23 w) + (q + 2) ^ 2 * F₃ (proj23 w) := by
      rw [radialDeriv_def, heq, hder_rad.fderiv]
      simp only [add_apply, smul_apply, comp_apply, smul_eq_mul]
      rw [fderiv_radialDeriv_of_homogeneous hF2 hhom2,
        fderiv_radialDeriv_of_homogeneous hF3 hhom3,
        fderiv_radialDeriv_of_homogeneous hF2 hhom2,
        fderiv_radialDeriv_of_homogeneous hF3 hhom3]
      ring
    rw [hrad2, hrad_sum w]
    have ht1 : (p + 2) * ((q + 2) * F₃ (proj01 w)) ≤ (q + 2) ^ 2 * F₃ (proj01 w) := by
      have hdiff : (q + 2) ^ 2 * F₃ (proj01 w) - (p + 2) * ((q + 2) * F₃ (proj01 w)) =
          (q + 2) * (q - p) * F₃ (proj01 w) := by ring
      have hnn := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ q + 2)
        (by linarith : (0 : ℝ) ≤ q - p)) (hF3_nonneg (proj01 w))
      linarith
    have ht2 : (p + 2) * ((q + 2) * F₃ (proj23 w)) ≤ (q + 2) ^ 2 * F₃ (proj23 w) := by
      have hdiff : (q + 2) ^ 2 * F₃ (proj23 w) - (p + 2) * ((q + 2) * F₃ (proj23 w)) =
          (q + 2) * (q - p) * F₃ (proj23 w) := by ring
      have hnn := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ q + 2)
        (by linarith : (0 : ℝ) ≤ q - p)) (hF3_nonneg (proj23 w))
      linarith
    linarith
  obtain ⟨C₂, hC₂, hbd2⟩ := norm_secondDeriv_homogeneous_bound hF2 hp hhom2
  obtain ⟨C₃, hC₃, hbd3⟩ := norm_secondDeriv_homogeneous_bound hF3 hq hhom3
  have hproj_norm : ∀ (L : R4 →L[ℝ] R2) (w : R4), (L = proj01 ∨ L = proj23) → ‖L w‖ ≤ ‖w‖ := by
    intro L w hL
    have hsq : ‖L w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rcases hL with rfl | rfl
      · have h0 : proj01 w 0 = w 0 := rfl
        have h1 : proj01 w 1 = w 1 := rfl
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_four, h0, h1]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (w 2), sq_nonneg (w 3)]
      · have h2 : proj23 w 0 = w 2 := rfl
        have h3 : proj23 w 1 = w 3 := rfl
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_four, h2, h3]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hproj_op : ∀ L : R4 →L[ℝ] R2, (L = proj01 ∨ L = proj23) → ‖L‖ ≤ 1 := fun L hL ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦
      (hproj_norm L w hL).trans_eq (one_mul _).symm
  set C := 2 * (C₂ + C₃) + 1
  have hC : 0 < C := by positivity
  have hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ (F_exC F₂ F₃)) w‖ ≤ C * (‖w‖ ^ p + ‖w‖ ^ q) := by
    intro w
    have hF'eq : fderiv ℝ (F_exC F₂ F₃) = fun y : R4 ↦
        ((fderiv ℝ F₂ (proj01 y)).comp proj01 + (fderiv ℝ F₃ (proj01 y)).comp proj01 +
          (fderiv ℝ F₂ (proj23 y)).comp proj23) + (fderiv ℝ F₃ (proj23 y)).comp proj23 := by
      ext y h
      have d1 := ((hF2.differentiable (by norm_num) (proj01 y)).hasFDerivAt.comp y
        proj01.hasFDerivAt)
      have d2 := ((hF3.differentiable (by norm_num) (proj01 y)).hasFDerivAt.comp y
        proj01.hasFDerivAt)
      have d3 := ((hF2.differentiable (by norm_num) (proj23 y)).hasFDerivAt.comp y
        proj23.hasFDerivAt)
      have d4 := ((hF3.differentiable (by norm_num) (proj23 y)).hasFDerivAt.comp y
        proj23.hasFDerivAt)
      have htot : HasFDerivAt (F_exC F₂ F₃)
          (((fderiv ℝ F₂ (proj01 y)).comp proj01 + (fderiv ℝ F₃ (proj01 y)).comp proj01 +
            (fderiv ℝ F₂ (proj23 y)).comp proj23) + (fderiv ℝ F₃ (proj23 y)).comp proj23) y :=
        ((d1.add d2).add d3).add d4
      rw [htot.fderiv]
    have hcomp_hess : ∀ (H : R2 → ℝ) (hH : ContDiff ℝ 2 H) (L : R4 →L[ℝ] R2),
        HasFDerivAt (fun y : R4 ↦ (fderiv ℝ H (L y)).comp L)
          (((ContinuousLinearMap.compL ℝ R4 R2 ℝ).flip L).comp
            ((fderiv ℝ (fderiv ℝ H) (L w)).comp L)) w := by
      intro H hH L
      have hf1 : HasFDerivAt (fun y : R4 ↦ fderiv ℝ H (L y))
          ((fderiv ℝ (fderiv ℝ H) (L w)).comp L) w :=
        ((hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
          (L w)).hasFDerivAt.comp w L.hasFDerivAt
      exact ((ContinuousLinearMap.compL ℝ R4 R2 ℝ).flip L).hasFDerivAt.comp w hf1
    have hf2_01 := hcomp_hess F₂ hF2 proj01
    have hf3_01 := hcomp_hess F₃ hF3 proj01
    have hf2_23 := hcomp_hess F₂ hF2 proj23
    have hf3_23 := hcomp_hess F₃ hF3 proj23
    have hD2 : HasFDerivAt
        (fun y : R4 ↦
          ((fderiv ℝ F₂ (proj01 y)).comp proj01 + (fderiv ℝ F₃ (proj01 y)).comp proj01 +
            (fderiv ℝ F₂ (proj23 y)).comp proj23) + (fderiv ℝ F₃ (proj23 y)).comp proj23)
        (((((ContinuousLinearMap.compL ℝ R4 R2 ℝ).flip proj01).comp
              ((fderiv ℝ (fderiv ℝ F₂) (proj01 w)).comp proj01) +
            ((ContinuousLinearMap.compL ℝ R4 R2 ℝ).flip proj01).comp
              ((fderiv ℝ (fderiv ℝ F₃) (proj01 w)).comp proj01)) +
            ((ContinuousLinearMap.compL ℝ R4 R2 ℝ).flip proj23).comp
              ((fderiv ℝ (fderiv ℝ F₂) (proj23 w)).comp proj23)) +
            ((ContinuousLinearMap.compL ℝ R4 R2 ℝ).flip proj23).comp
              ((fderiv ℝ (fderiv ℝ F₃) (proj23 w)).comp proj23)) w :=
      ((hf2_01.add hf3_01).add hf2_23).add hf3_23
    rw [hF'eq]
    rw [hD2.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₁ ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₂ ↦ ?_
    have hterm_bd : ∀ (H : R2 → ℝ) (hH : ContDiff ℝ 2 H) (CH r : ℝ) (hr : 0 < r)
        (hbd : ∀ z : R2, ‖fderiv ℝ (fderiv ℝ H) z‖ ≤ CH * ‖z‖ ^ r) (L : R4 →L[ℝ] R2)
        (hL : L = proj01 ∨ L = proj23),
        ‖((((ContinuousLinearMap.compL ℝ R4 R2 ℝ).flip L).comp
          ((fderiv ℝ (fderiv ℝ H) (L w)).comp L)) h₁) h₂‖ ≤
          CH * ‖w‖ ^ r * ‖h₁‖ * ‖h₂‖ := by
      intro H _ CH r hr hbd L hL
      have hstep1 : ((((ContinuousLinearMap.compL ℝ R4 R2 ℝ).flip L).comp
            ((fderiv ℝ (fderiv ℝ H) (L w)).comp L)) h₁) h₂ =
          fderiv ℝ (fderiv ℝ H) (L w) (L h₁) (L h₂) := rfl
      rw [hstep1]
      have h1 := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ H) (L w) (L h₁)) (L h₂)).trans
        (mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ H) (L w)) (L h₁)) (norm_nonneg _))
      have h2 := hbd (L w)
      have hwL := Real.rpow_le_rpow (norm_nonneg _) (hproj_norm L w hL) hr.le
      have hC_nn : 0 ≤ CH := by
        have := (norm_nonneg (fderiv ℝ (fderiv ℝ H) (L w))).trans h2
        by_contra hlt
        push Not at hlt
        have hz := hbd 0
        rw [norm_zero, Real.zero_rpow hr.ne', mul_zero] at hz
        have h1' := hbd (EuclideanSpace.single 0 (1 : ℝ))
        have hn : ‖(EuclideanSpace.single 0 (1 : ℝ) : R2)‖ = 1 := by simp
        rw [hn, Real.one_rpow, mul_one] at h1'
        linarith [norm_nonneg (fderiv ℝ (fderiv ℝ H) (EuclideanSpace.single 0 (1 : ℝ)))]
      calc ‖fderiv ℝ (fderiv ℝ H) (L w) (L h₁) (L h₂)‖
          ≤ ‖fderiv ℝ (fderiv ℝ H) (L w)‖ * ‖L h₁‖ * ‖L h₂‖ := h1
        _ ≤ (CH * ‖w‖ ^ r) * ‖h₁‖ * ‖h₂‖ := by
            refine mul_le_mul (mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left hwL hC_nn))
              (hproj_norm L h₁ hL) (norm_nonneg _) (by positivity))
              (hproj_norm L h₂ hL) (norm_nonneg _) (by positivity)
    have b1 := hterm_bd F₂ hF2 C₂ p hp hbd2 proj01 (Or.inl rfl)
    have b2 := hterm_bd F₃ hF3 C₃ q hq hbd3 proj01 (Or.inl rfl)
    have b3 := hterm_bd F₂ hF2 C₂ p hp hbd2 proj23 (Or.inr rfl)
    have b4 := hterm_bd F₃ hF3 C₃ q hq hbd3 proj23 (Or.inr rfl)
    have htri : ‖(((((ContinuousLinearMap.compL ℝ R4 R2 ℝ).flip proj01).comp
          ((fderiv ℝ (fderiv ℝ F₂) (proj01 w)).comp proj01) +
        ((ContinuousLinearMap.compL ℝ R4 R2 ℝ).flip proj01).comp
          ((fderiv ℝ (fderiv ℝ F₃) (proj01 w)).comp proj01) +
        ((ContinuousLinearMap.compL ℝ R4 R2 ℝ).flip proj23).comp
          ((fderiv ℝ (fderiv ℝ F₂) (proj23 w)).comp proj23)) +
        ((ContinuousLinearMap.compL ℝ R4 R2 ℝ).flip proj23).comp
          ((fderiv ℝ (fderiv ℝ F₃) (proj23 w)).comp proj23)) h₁) h₂‖ ≤
        ‖((((ContinuousLinearMap.compL ℝ R4 R2 ℝ).flip proj01).comp
          ((fderiv ℝ (fderiv ℝ F₂) (proj01 w)).comp proj01)) h₁) h₂‖ +
        ‖((((ContinuousLinearMap.compL ℝ R4 R2 ℝ).flip proj01).comp
          ((fderiv ℝ (fderiv ℝ F₃) (proj01 w)).comp proj01)) h₁) h₂‖ +
        ‖((((ContinuousLinearMap.compL ℝ R4 R2 ℝ).flip proj23).comp
          ((fderiv ℝ (fderiv ℝ F₂) (proj23 w)).comp proj23)) h₁) h₂‖ +
        ‖((((ContinuousLinearMap.compL ℝ R4 R2 ℝ).flip proj23).comp
          ((fderiv ℝ (fderiv ℝ F₃) (proj23 w)).comp proj23)) h₁) h₂‖ := by
      simp only [add_apply]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    have hsum_le :
        C₂ * ‖w‖ ^ p * ‖h₁‖ * ‖h₂‖ + C₃ * ‖w‖ ^ q * ‖h₁‖ * ‖h₂‖ +
          C₂ * ‖w‖ ^ p * ‖h₁‖ * ‖h₂‖ + C₃ * ‖w‖ ^ q * ‖h₁‖ * ‖h₂‖ ≤
          C * (‖w‖ ^ p + ‖w‖ ^ q) * ‖h₁‖ * ‖h₂‖ := by
      have hwp : 0 ≤ ‖w‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
      have hwq : 0 ≤ ‖w‖ ^ q := Real.rpow_nonneg (norm_nonneg _) _
      have hcoeff : 2 * C₂ * ‖w‖ ^ p + 2 * C₃ * ‖w‖ ^ q ≤ C * (‖w‖ ^ p + ‖w‖ ^ q) := by
        dsimp only [C]
        nlinarith [hC₂.le, hC₃.le]
      calc C₂ * ‖w‖ ^ p * ‖h₁‖ * ‖h₂‖ + C₃ * ‖w‖ ^ q * ‖h₁‖ * ‖h₂‖ +
            C₂ * ‖w‖ ^ p * ‖h₁‖ * ‖h₂‖ + C₃ * ‖w‖ ^ q * ‖h₁‖ * ‖h₂‖
          = (2 * C₂ * ‖w‖ ^ p + 2 * C₃ * ‖w‖ ^ q) * ‖h₁‖ * ‖h₂‖ := by ring
        _ ≤ C * (‖w‖ ^ p + ‖w‖ ^ q) * ‖h₁‖ * ‖h₂‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)) (norm_nonneg _)
    linarith [htri, b1, b2, b3, b4, hsum_le]
  have hFc : ∃ u : EnergySpace, 0 < K (F_exC F₂ F₃) u := by
    have hK_for_z0 : ∀ z₀ : R2,
        ∃ u0 : EnergySpace,
          (∀ t : ℝ, 0 < t →
            K (F_exC F₂ F₃) (t • u0) =
              t ^ (p + 2) * (∫ x, F₂ (proj01 (jet1 u0 x))) +
                t ^ (q + 2) * (∫ x, F₃ (proj01 (jet1 u0 x)))) ∧
          ((∀ z : R2, 0 ≤ F₃ z) → 0 < F₃ z₀ → 0 < ∫ x, F₃ (proj01 (jet1 u0 x))) ∧
          ((∀ z : R2, 0 ≤ F₂ z) → 0 < F₂ z₀ → 0 < ∫ x, F₂ (proj01 (jet1 u0 x))) := by
      intro z₀
      let a₀ : ℝ := z₀ 0
      let b₀ : ℝ := z₀ 1
      let gFun : ℝ → ℝ := fun x ↦ (a₀ + b₀ * x) * Real.exp (-x ^ 2)
      have hd_exp : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2))
          (-2 * x * Real.exp (-x ^ 2)) x := fun x ↦ by
        have h := ((hasDerivAt_pow 2 x).neg).exp
        convert h using 1
        simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
      have hd_g : ∀ x : ℝ, HasDerivAt gFun
          ((b₀ - 2 * a₀ * x - 2 * b₀ * x ^ 2) * Real.exp (-x ^ 2)) x := fun x ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ a₀ + b₀ * t) b₀ x := by
          convert (hasDerivAt_const x a₀).add ((hasDerivAt_id' x).const_mul b₀) using 1
          ring
        convert h1.mul (hd_exp x) using 1
        ring
      have hg'_eq : deriv gFun =
          fun x ↦ (b₀ - 2 * a₀ * x - 2 * b₀ * x ^ 2) * Real.exp (-x ^ 2) :=
        funext fun x ↦ (hd_g x).deriv
      have hd2_g : ∀ x : ℝ, HasDerivAt (deriv gFun)
          ((-2 * a₀ - 4 * b₀ * x - 2 * x * (b₀ - 2 * a₀ * x - 2 * b₀ * x ^ 2)) *
            Real.exp (-x ^ 2)) x := fun x ↦ by
        rw [hg'_eq]
        have h1 : HasDerivAt (fun t : ℝ ↦ b₀ - 2 * a₀ * t - 2 * b₀ * t ^ 2)
            (-2 * a₀ - 4 * b₀ * x) x := by
          have ha1 : HasDerivAt (fun t : ℝ ↦ 2 * a₀ * t) (2 * a₀) x := by
            simpa using (hasDerivAt_id' x).const_mul (2 * a₀)
          have hb1 : HasDerivAt (fun t : ℝ ↦ 2 * b₀ * t ^ 2) (2 * b₀ * (2 * x ^ (2 - 1))) x :=
            (hasDerivAt_pow 2 x).const_mul (2 * b₀)
          convert ((hasDerivAt_const x b₀).sub ha1).sub hb1 using 1
          simp only [Nat.add_one_sub_one, pow_one, zero_sub]; ring
        convert h1.mul (hd_exp x) using 1
        ring
      have hg''_eq : deriv (deriv gFun) =
          fun x ↦ (-2 * a₀ - 4 * b₀ * x - 2 * x * (b₀ - 2 * a₀ * x - 2 * b₀ * x ^ 2)) *
            Real.exp (-x ^ 2) :=
        funext fun x ↦ (hd2_g x).deriv
      have hmem_poly : ∀ (k : ℕ),
          MemLp (fun x : ℝ ↦ x ^ k * Real.exp (-x ^ 2)) 2 volume := fun k ↦ by
        rw [memLp_two_iff_integrable_sq (by fun_prop)]
        have hs : (-1 : ℝ) < ((2 * k : ℕ) : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
        refine (integrable_rpow_mul_exp_neg_mul_sq (b := (2 : ℝ)) (by norm_num) hs).congr
          (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [Real.rpow_natCast, mul_pow, ← pow_mul, mul_comm k 2]
        congr 1; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hg0 : MemLp gFun 2 volume := by
        have hcomb := ((hmem_poly 0).const_mul a₀).add ((hmem_poly 1).const_mul b₀)
        refine hcomb.ae_eq (Eventually.of_forall fun x ↦ ?_)
        simp [gFun]; ring
      have hg1 : MemLp (deriv gFun) 2 volume := by
        rw [hg'_eq]
        have hcomb := (((hmem_poly 0).const_mul b₀).sub ((hmem_poly 1).const_mul (2 * a₀))).sub
          ((hmem_poly 2).const_mul (2 * b₀))
        refine hcomb.ae_eq (Eventually.of_forall fun x ↦ ?_)
        simp only [Pi.sub_apply, pow_zero, one_mul, pow_one]
        ring
      have hg2 : MemLp (deriv (deriv gFun)) 2 volume := by
        rw [hg''_eq]
        have hcomb := ((((hmem_poly 0).const_mul (-2 * a₀)).sub
            ((hmem_poly 1).const_mul (6 * b₀))).add
          ((hmem_poly 2).const_mul (4 * a₀))).add ((hmem_poly 3).const_mul (4 * b₀))
        refine hcomb.ae_eq (Eventually.of_forall fun x ↦ ?_)
        simp only [Pi.add_apply, Pi.sub_apply, pow_zero, one_mul, pow_one]
        ring
      let φg : H2R := h2OfContDiff (by fun_prop) hg0 hg1 hg2
      let u0 : EnergySpace := energyMk φg 0
      have hK_int : ∀ H : R2 → ℝ, ContDiff ℝ 2 H → ∀ r : ℝ, 0 < r →
          (∀ (t : ℝ) (z : R2), 0 < t → H (t • z) = t ^ (r + 2) * H z) →
          Integrable (fun x ↦ H (proj01 (jet1 u0 x))) volume := by
        intro H hH r hr hhm
        obtain ⟨CH, hCH, hHbd⟩ := norm_secondDeriv_homogeneous_bound hH hr hhm
        have hH_zero : H 0 = 0 := hhom_zero hr hH.continuous hhm
        have hH_grad0 : fderiv ℝ H 0 = 0 := by
          ext v
          have hcont : Continuous (fun z : R2 ↦ fderiv ℝ H z v) :=
            ((hH.fderiv_right (m := 1) (by norm_num)).continuous.clm_apply continuous_const)
          have hd1 : ∀ t : ℝ, 0 < t → fderiv ℝ H (t • v) v = t ^ (r + 1) * fderiv ℝ H v v := by
            intro t ht
            have hL : HasDerivAt (fun s : ℝ ↦ H (s • t • v)) (fderiv ℝ H (t • v) (t • v)) 1 := by
              have h1 : DifferentiableAt ℝ H ((1 : ℝ) • t • v) := by
                rw [one_smul]; exact hH.differentiable (by norm_num) (t • v)
              have hsmul : HasDerivAt (fun s : ℝ ↦ s • (t • v)) (t • v) 1 := by
                simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const (t • v)
              have hc := h1.hasFDerivAt.comp_hasDerivAt 1 hsmul
              change HasDerivAt (fun s : ℝ ↦ H (s • t • v))
                (fderiv ℝ H ((1 : ℝ) • t • v) (t • v)) 1 at hc
              simpa only [one_smul] using hc
            have hL' : fderiv ℝ H (t • v) (t • v) = (r + 2) * H (t • v) :=
              fderiv_radialDeriv_of_homogeneous hH hhm (t • v)
            rw [map_smul, smul_eq_mul, hhm t v ht] at hL'
            have hr1 : (r + 2) * (t ^ (r + 2) * H v) = t ^ (r + 2) * fderiv ℝ H v v := by
              rw [fderiv_radialDeriv_of_homogeneous hH hhm v]
              ring
            have hL'' : t * fderiv ℝ H (t • v) v = t ^ (r + 2) * fderiv ℝ H v v := by linarith
            have hr2 : t ^ (r + 2) = t * t ^ (r + 1) := by
              rw [show r + 2 = 1 + (r + 1) by ring, Real.rpow_add ht, Real.rpow_one]
            rw [hr2] at hL''
            exact mul_left_cancel₀ ht.ne' (by linarith)
          have hlim0 : Tendsto (fun t : ℝ ↦ fderiv ℝ H (t • v) v) (𝓝[>] 0)
              (𝓝 (fderiv ℝ H 0 v)) := by
            have hsmul : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] 0) (𝓝 (0 : R2)) := by
              have hc : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
              simpa only [zero_smul] using
                (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
            exact (hcont.continuousAt (x := (0 : R2))).tendsto.comp hsmul
          have hlimR : Tendsto (fun t : ℝ ↦ t ^ (r + 1) * fderiv ℝ H v v) (𝓝[>] 0) (𝓝 0) := by
            have hc : Continuous (fun t : ℝ ↦ t ^ (r + 1) * fderiv ℝ H v v) :=
              (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).mul continuous_const
            simpa only [id_eq, Real.zero_rpow (by linarith : r + 1 ≠ 0), zero_mul] using
              (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          exact tendsto_nhds_unique
            (hlim0.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hd1 t ht))
            hlimR
        have hH_growth : ∀ z : R2, ‖H z‖ ≤ CH * ‖z‖ ^ (r + 2) := by
          intro z
          rcases eq_or_ne z 0 with rfl | hz
          · simp only [hH_zero, norm_zero, Real.zero_rpow (by linarith : r + 2 ≠ 0), mul_zero,
              le_refl]
          · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
            have hu_bd : ‖H (‖z‖⁻¹ • z)‖ ≤ CH := by
              have h1 : ∀ y : R2, ‖fderiv ℝ H y‖ ≤ CH * ‖y‖ ^ (r + 1) := by
                intro y
                have hm := (hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
                have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
                  (fun x _ ↦ hm x)
                  (fun x hx ↦ by
                    have hx_le : ‖x‖ ≤ ‖y‖ := mem_closedBall_zero_iff.mp hx
                    exact (hHbd x).trans (mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow (norm_nonneg _) hx_le hr.le) hCH.le))
                  (convex_closedBall (0 : R2) ‖y‖) (Metric.mem_closedBall_self (norm_nonneg y))
                  (mem_closedBall_zero_iff.mpr le_rfl)
                rw [hH_grad0, sub_zero, sub_zero] at hmv
                refine hmv.trans_eq ?_
                rw [rpow_add_one_of_nonneg (norm_nonneg y) hr]; ring
              have hu_norm : ‖‖z‖⁻¹ • z‖ = 1 := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn),
                  inv_mul_cancel₀ hzn.ne']
              have hmv0 := Convex.norm_image_sub_le_of_norm_fderiv_le
                (fun x _ ↦ hH.differentiable (by norm_num) x)
                (fun x hx ↦ by
                  have hx_le : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
                  exact ((h1 x).trans (mul_le_mul_of_nonneg_left
                    (Real.rpow_le_one (norm_nonneg _) hx_le (by linarith)) hCH.le)).trans_eq
                    (mul_one CH))
                (convex_closedBall (0 : R2) 1) (Metric.mem_closedBall_self zero_le_one)
                (mem_closedBall_zero_iff.mpr hu_norm.le)
              rw [hH_zero, sub_zero, sub_zero, hu_norm, mul_one] at hmv0
              exact hmv0
            have heqz := hhm ‖z‖ (‖z‖⁻¹ • z) hzn
            rw [smul_smul, mul_inv_cancel₀ hzn.ne', one_smul] at heqz
            rw [heqz, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hzn.le _)]
            exact (mul_le_mul_of_nonneg_left hu_bd (Real.rpow_nonneg hzn.le _)).trans_eq
              (mul_comm _ _)
        have hint_norm := integrable_norm_jet1_rpow hr.le u0
        refine hint_norm.const_mul CH |>.mono'
          (hH.continuous.comp_aestronglyMeasurable
            (proj01.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_jet1 u0)))
          (Eventually.of_forall fun x ↦ ?_)
        refine (hH_growth (proj01 (jet1 u0 x))).trans ?_
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hproj_norm proj01 (jet1 u0 x) (Or.inl rfl))
            (by linarith)) hCH.le
      have hint2 : Integrable (fun x ↦ F₂ (proj01 (jet1 u0 x))) volume := hK_int F₂ hF2 p hp hhom2
      have hint3 : Integrable (fun x ↦ F₃ (proj01 (jet1 u0 x))) volume := hK_int F₃ hF3 q hq hhom3
      have hK_eval : ∀ t : ℝ, 0 < t →
          K (F_exC F₂ F₃) (t • u0) =
            t ^ (p + 2) * (∫ x, F₂ (proj01 (jet1 u0 x))) +
              t ^ (q + 2) * (∫ x, F₃ (proj01 (jet1 u0 x))) := fun t ht ↦ by
        rw [K_def]
        have hae : (fun x ↦ F_exC F₂ F₃ (jet1 (t • u0) x)) =ᵐ[volume]
            fun x ↦ t ^ (p + 2) * F₂ (proj01 (jet1 u0 x)) +
              t ^ (q + 2) * F₃ (proj01 (jet1 u0 x)) := by
          filter_upwards [jet1_smul_ae t u0,
            Lp.coeFn_zero ℝ (2 : ENNReal) (volume : Measure ℝ)] with x htx hz
          have hzero : proj23 (jet1 u0 x) = 0 := by
            ext i
            fin_cases i
            · change (jet1 u0 x) 2 = 0
              rw [jet1_apply_2, energyMk_snd, map_zero, hz, Pi.zero_apply]
            · change (jet1 u0 x) 3 = 0
              rw [jet1_apply_3, energyMk_snd, map_zero, hz, Pi.zero_apply]
          rw [htx, F_exC_def, map_smul, map_smul, hzero, smul_zero, hF2_zero, hF3_zero,
            hhom2 t _ ht, hhom3 t _ ht]
          ring
        rw [integral_congr_ae hae, integral_add (hint2.const_mul _) (hint3.const_mul _),
          integral_const_mul, integral_const_mul]
      have hI_pos : ∀ (H : R2 → ℝ), ContDiff ℝ 2 H →
          Integrable (fun x ↦ H (proj01 (jet1 u0 x))) volume →
          (∀ z : R2, 0 ≤ H z) → 0 < H z₀ →
          0 < ∫ x, H (proj01 (jet1 u0 x)) := by
        intro H hH hintH hH_nonneg hHz₀
        have hae_g : (fun x ↦ proj01 (jet1 u0 x)) =ᵐ[volume]
            fun x ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
              ![gFun x, deriv gFun x] := by
          filter_upwards [h2ValueL_h2OfContDiff_ae (by fun_prop) hg0 hg1 hg2,
            h2DerivL_h2OfContDiff_ae (by fun_prop) hg0 hg1 hg2] with x hv hd
          ext i
          fin_cases i
          · change (jet1 u0 x) 0 = gFun x
            rw [jet1_apply_0, energyMk_fst]; exact hv
          · change (jet1 u0 x) 1 = deriv gFun x
            rw [jet1_apply_1, energyMk_fst]; exact hd
        let γg : ℝ → R2 := fun x ↦
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ![gFun x, deriv gFun x]
        have hγg_cont : Continuous γg := by
          have hv_c : Continuous gFun := by fun_prop
          have hd_c : Continuous (deriv gFun) := by rw [hg'_eq]; fun_prop
          exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
            (continuous_pi fun i ↦ by fin_cases i <;> assumption)
        have hγg0 : γg 0 = z₀ := by
          ext i
          fin_cases i
          · change gFun 0 = z₀ 0
            simp [gFun, a₀]
          · change deriv gFun 0 = z₀ 1
            rw [hg'_eq]; simp [b₀]
        have hH_cont : Continuous (fun x ↦ H (γg x)) := hH.continuous.comp hγg_cont
        have hH_at0 : 0 < H (γg 0) := by rwa [hγg0]
        obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp (hH_cont.continuousAt (x := 0))
          (H (γg 0) / 2) (half_pos hH_at0)
        have hint_rhs : Integrable (fun x ↦ H (γg x)) volume :=
          hintH.congr (hae_g.mono fun x hx ↦ congrArg H hx)
        have hle_tot : ∫ x in Ioo (-δ) δ, H (γg x) ≤ ∫ x, H (γg x) :=
          setIntegral_le_integral hint_rhs (Eventually.of_forall fun x ↦ hH_nonneg _)
        have hbox : ∫ _ in Ioo (-δ) δ, H (γg 0) / 2 ≤ ∫ x in Ioo (-δ) δ, H (γg x) := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) hint_rhs.integrableOn
            measurableSet_Ioo fun x hx ↦ ?_
          have hd : dist x 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_lt]
            exact hx
          have hdist := hδ_lt hd
          rw [Real.dist_eq] at hdist
          linarith [(abs_lt.mp hdist).1]
        have hvol : ∫ _ in Ioo (-δ) δ, H (γg 0) / 2 = (2 * δ) * (H (γg 0) / 2) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
          ring
        have hγ_pos : 0 < ∫ x, H (γg x) := by nlinarith
        exact hγ_pos.trans_eq (integral_congr_ae (hae_g.symm.mono fun x hx ↦ congrArg H hx))
      exact ⟨u0, hK_eval, hI_pos F₃ hF3 hint3, hI_pos F₂ hF2 hint2⟩
    rcases hpos with ⟨z₀, hz₀⟩ | ⟨hF2_nonneg, z₀, hz₀⟩
    · obtain ⟨u0, hK_eval, hpos3, _⟩ := hK_for_z0 z₀
      have hI3_pos : 0 < ∫ x, F₃ (proj01 (jet1 u0 x)) := hpos3 hF3_nonneg hz₀
      set A₂ := ∫ x, F₂ (proj01 (jet1 u0 x))
      set A₃ := ∫ x, F₃ (proj01 (jet1 u0 x))
      have hδpq : 0 < q - p := sub_pos.mpr hpq
      set t := max 1 (((|A₂| + 1) / A₃) ^ (1 / (q - p)))
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have ht_pow : |A₂| + 1 ≤ A₃ * t ^ (q - p) := by
        have h1 : (|A₂| + 1) / A₃ = (((|A₂| + 1) / A₃) ^ (1 / (q - p))) ^ (q - p) := by
          rw [← Real.rpow_mul (div_nonneg (by linarith [abs_nonneg A₂]) hI3_pos.le),
            one_div_mul_cancel hδpq.ne', Real.rpow_one]
        have h2 : (|A₂| + 1) / A₃ ≤ t ^ (q - p) :=
          h1.symm ▸ Real.rpow_le_rpow
            (Real.rpow_nonneg (div_nonneg (by linarith [abs_nonneg A₂]) hI3_pos.le) _)
            (le_max_right _ _) hδpq.le
        exact ((div_le_iff₀ hI3_pos).mp h2).trans_eq (mul_comm _ _)
      refine ⟨t • u0, ?_⟩
      rw [hK_eval t ht_pos]
      have hsplit : t ^ (q + 2) = t ^ (q - p) * t ^ (p + 2) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      have hlt_coeff : -A₂ < A₃ * t ^ (q - p) := by linarith [neg_abs_le A₂]
      have hmul : -A₂ * t ^ (p + 2) < (A₃ * t ^ (q - p)) * t ^ (p + 2) :=
        mul_lt_mul_of_pos_right hlt_coeff (Real.rpow_pos_of_pos ht_pos _)
      rw [hsplit]
      linarith [hmul]
    · obtain ⟨u0, hK_eval, _, hpos2⟩ := hK_for_z0 z₀
      have hI2_pos : 0 < ∫ x, F₂ (proj01 (jet1 u0 x)) := hpos2 hF2_nonneg hz₀
      set A₂ := ∫ x, F₂ (proj01 (jet1 u0 x))
      set A₃ := ∫ x, F₃ (proj01 (jet1 u0 x))
      have hδpq : 0 < q - p := sub_pos.mpr hpq
      have hden_pos : 0 < 2 * (|A₃| + 1) := by positivity
      have hrat_pos : 0 < A₂ / (2 * (|A₃| + 1)) := div_pos hI2_pos hden_pos
      set t := min 1 ((A₂ / (2 * (|A₃| + 1))) ^ (1 / (q - p)))
      have ht_pos : 0 < t := lt_min zero_lt_one (Real.rpow_pos_of_pos hrat_pos _)
      have ht_pow : t ^ (q - p) * |A₃| ≤ A₂ / 2 := by
        have h1 : ((A₂ / (2 * (|A₃| + 1))) ^ (1 / (q - p))) ^ (q - p) =
            A₂ / (2 * (|A₃| + 1)) := by
          rw [← Real.rpow_mul hrat_pos.le, one_div_mul_cancel hδpq.ne', Real.rpow_one]
        have h2 : t ^ (q - p) ≤ A₂ / (2 * (|A₃| + 1)) :=
          (Real.rpow_le_rpow ht_pos.le (min_le_right _ _) hδpq.le).trans_eq h1
        have h3 : t ^ (q - p) * |A₃| ≤ (A₂ / (2 * (|A₃| + 1))) * |A₃| :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        have h4 : (A₂ / (2 * (|A₃| + 1))) * |A₃| = (A₂ / 2) * (|A₃| / (|A₃| + 1)) := by
          field_simp
        have h5 : |A₃| / (|A₃| + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have h6 : (A₂ / 2) * (|A₃| / (|A₃| + 1)) ≤ A₂ / 2 :=
          (mul_le_mul_of_nonneg_left h5 (by linarith)).trans_eq (mul_one _)
        linarith
      refine ⟨t • u0, ?_⟩
      rw [hK_eval t ht_pos]
      have hsplit : t ^ (q + 2) = t ^ (p + 2) * t ^ (q - p) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      have hneg_le : -(t ^ (q - p) * |A₃|) ≤ t ^ (q - p) * A₃ := by
        have h := mul_le_mul_of_nonneg_left (neg_abs_le A₃) (Real.rpow_nonneg ht_pos.le (q - p))
        linarith
      have hcoeff_pos : 0 < A₂ + t ^ (q - p) * A₃ := by linarith
      rw [hsplit]
      have hmul : 0 < t ^ (p + 2) * (A₂ + t ^ (q - p) * A₃) :=
        mul_pos (Real.rpow_pos_of_pos ht_pos _) hcoeff_pos
      linarith
  exact ⟨hFC2, hF0, C, hC, hFa, hFb, hFc⟩

/-- Unconditional non-vacuity witness for `F_exC_satisfies_assumptions` (Section 2 Example (c),
line 401): `F₂(z₀, z₁) = -z₀⁴` (`p = 2`) and `F₃(z₀, z₁) = z₀⁶` (`q = 4`) satisfy `ContDiff ℝ 2`,
`F 0 = 0`, and structural assumptions (a), (b), and (c). -/
theorem example_c_nonvacuity_witness :
    let F₂ : R2 → ℝ := fun z ↦ -(z 0 ^ 4)
    let F₃ : R2 → ℝ := fun z ↦ z 0 ^ 6
    ContDiff ℝ 2 (F_exC F₂ F₃) ∧
      F_exC F₂ F₃ 0 = 0 ∧
      ∃ C > 0,
        (∀ w : R4, ((2 : ℝ) + 2) * radialDeriv (F_exC F₂ F₃) w ≤
          radialDeriv (radialDeriv (F_exC F₂ F₃)) w) ∧
        (∀ w : R4, ‖fderiv ℝ (fderiv ℝ (F_exC F₂ F₃)) w‖ ≤
          C * (‖w‖ ^ (2 : ℝ) + ‖w‖ ^ (4 : ℝ))) ∧
        (∃ u : EnergySpace, 0 < K (F_exC F₂ F₃) u) := by
  intro F₂ F₃
  refine F_exC_satisfies_assumptions (p := 2) (q := 4) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    (fun z ↦ by dsimp only [F₃]; positivity)
    (Or.inl ⟨EuclideanSpace.single 0 (1 : ℝ), by simp [F₃]⟩)
  · have heq : F₂ = fun z : R2 ↦ -((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) z) ^ 4) := by
      ext z; rfl
    rw [heq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 4).neg
  · have heq : F₃ = fun z : R2 ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) z) ^ 6 := by
      ext z; rfl
    rw [heq]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 6
  · intro t z _
    rw [show (2 : ℝ) + 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [F₂]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  · intro t z _
    rw [show (4 : ℝ) + 2 = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [F₃]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring

end Papers.arxiv_2502_15106
