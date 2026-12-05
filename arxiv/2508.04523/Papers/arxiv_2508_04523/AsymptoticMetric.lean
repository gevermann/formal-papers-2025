module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Joseph
   Dongho, Thomas Bouetou Bouetou, "Completely Integrable Gradient System on the bivariate beta
   statistical manifold", arXiv:2508.04523, https://arxiv.org/abs/2508.04523v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_04523/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2508_04523.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Asymptotic Stirling Potential, Pseudo-Riemannian Metric, and Inverse

This module proves the Binet–Stirling asymptotic approximation of the three-parameter bivariate
Beta log-partition function on `(1, ∞)³`, the exact gradient and Hessian identities for the
asymptotic potential and its leading-order modification, the Legendre dual potential identity,
the determinant factorization and algebraic degeneracy locus `V ∪ D`, the indefiniteness of the
resulting pseudo-Riemannian metric on `(1, ∞)³ \ (V ∪ D)`, and the explicit closed-form inverse
metric and gradient vector field.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_04523

open Real
open scoped Matrix

/-! ### Binet–Stirling Asymptotic Approximation of the Log-Partition Potential -/

/-- Shifted Binet–Stirling identity for `log Γ(x)` on `(1, ∞)` expressed via `x - 1`. -/
theorem log_Gamma_shift_eq_binetMu {x : ℝ} (hx : 1 < x) :
    Real.log (Real.Gamma x) =
      (x - 1 / 2) * Real.log (x - 1) - (x - 1) +
        Real.log (2 * Real.pi) / 2 + Real.binetMu (x - 1) := by
  have hw : 0 < x - 1 := by linarith
  have hG : Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
    have hsub : x = (x - 1) + 1 := by ring
    conv_lhs => rw [hsub]
    exact Real.Gamma_add_one hw.ne'
  rw [hG, Real.log_mul hw.ne' (Real.Gamma_pos_of_pos hw).ne', Real.log_Gamma_eq_binetMu hw]
  ring

/-- Exact Binet–Stirling decomposition relating `-exactPotential` and `asympPotential` on
`(1, ∞)³`. -/
theorem neg_exactPotential_eq_asympPotential_sub_binet {a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    -exactPotential a b c =
      asympPotential a b c -
        (Real.binetMu (a - 1) + Real.binetMu (b - 1) +
          Real.binetMu (c - 1) - Real.binetMu (a + b + c - 1)) := by
  have habc : 1 < a + b + c := by linarith
  rw [exactPotential_def, asympPotential_def, log_Gamma_shift_eq_binetMu ha,
    log_Gamma_shift_eq_binetMu hb, log_Gamma_shift_eq_binetMu hc,
    log_Gamma_shift_eq_binetMu habc]
  ring

/-- Quantitative Binet error bound between `-exactPotential` and `asympPotential` on `(1, ∞)³`. -/
theorem abs_neg_exactPotential_sub_asympPotential_le {a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    |-exactPotential a b c - asympPotential a b c| ≤
      1 / (12 * (a - 1)) + 1 / (12 * (b - 1)) +
        1 / (12 * (c - 1)) + 1 / (12 * (a + b + c - 1)) := by
  have ha' : 0 < a - 1 := by linarith
  have hb' : 0 < b - 1 := by linarith
  have hc' : 0 < c - 1 := by linarith
  have hs' : 0 < a + b + c - 1 := by linarith
  have hma_pos := Real.binetMu_pos ha'
  have hmb_pos := Real.binetMu_pos hb'
  have hmc_pos := Real.binetMu_pos hc'
  have hms_pos := Real.binetMu_pos hs'
  have hma_lt := Real.binetMu_lt_inv_twelve_mul ha'
  have hmb_lt := Real.binetMu_lt_inv_twelve_mul hb'
  have hmc_lt := Real.binetMu_lt_inv_twelve_mul hc'
  have hms_lt := Real.binetMu_lt_inv_twelve_mul hs'
  rw [neg_exactPotential_eq_asympPotential_sub_binet ha hb hc]
  have hdiff :
      asympPotential a b c -
          (Real.binetMu (a - 1) + Real.binetMu (b - 1) +
            Real.binetMu (c - 1) - Real.binetMu (a + b + c - 1)) -
        asympPotential a b c =
        -(Real.binetMu (a - 1) + Real.binetMu (b - 1) +
          Real.binetMu (c - 1) - Real.binetMu (a + b + c - 1)) := by
    ring
  rw [hdiff, abs_neg, abs_le]
  constructor <;> linarith

/-! ### Exact Partial Derivatives, Dual Coordinates, and Hessian Metric -/

private lemma hasDerivAt_log_add_const {x d : ℝ} (hxd : x + d ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (t + d)) (1 / (x + d)) x := by
  have h := (Real.hasDerivAt_log hxd).comp x ((hasDerivAt_id x).add_const d)
  exact h.congr_deriv (by simp [one_div])

private lemma hasDerivAt_log_sub_one {x : ℝ} (hx : x - 1 ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (t - 1)) (1 / (x - 1)) x := by
  have h := (Real.hasDerivAt_log hx).comp x ((hasDerivAt_id x).sub_const 1)
  exact h.congr_deriv (by simp [one_div])

private lemma hasDerivAt_shift_half_mul_log {x d : ℝ} (hxd : x + d ≠ 0) :
    HasDerivAt (fun t ↦ (t + d + 1 / 2) * Real.log (t + d))
      (Real.log (x + d) + 1 + 1 / (2 * (x + d))) x := by
  have h1 : HasDerivAt (fun t ↦ t + d + 1 / 2) 1 x :=
    ((hasDerivAt_id x).add_const d).add_const (1 / 2)
  have h2 := hasDerivAt_log_add_const hxd
  exact (h1.mul h2).congr_deriv (by field_simp; ring)

private lemma hasDerivAt_shift_mul_log {x d : ℝ} (hxd : x + d ≠ 0) :
    HasDerivAt (fun t ↦ (t + d) * Real.log (t + d)) (Real.log (x + d) + 1) x := by
  have h1 : HasDerivAt (fun t ↦ t + d) 1 x := (hasDerivAt_id x).add_const d
  have h2 := hasDerivAt_log_add_const hxd
  exact (h1.mul h2).congr_deriv (by field_simp)

private lemma hasDerivAt_half_sub_mul_log_sub_one {x : ℝ} (hx : x - 1 ≠ 0) :
    HasDerivAt (fun t ↦ (1 / 2 - t) * Real.log (t - 1))
      (-Real.log (x - 1) - 1 - (1 / 2) / (x - 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) - t) (-1) x :=
    ((hasDerivAt_const x (1 / 2 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have h2 := hasDerivAt_log_sub_one hx
  exact (h1.mul h2).congr_deriv (by field_simp; ring)

private lemma hasDerivAt_neg_log_sub_half_div {x : ℝ} (hx : x - 1 ≠ 0) :
    HasDerivAt (fun t ↦ -Real.log (t - 1) - (1 / 2) / (t - 1))
      (-((x - 3 / 2) / (x - 1) ^ 2)) x := by
  have hlog := hasDerivAt_log_sub_one hx
  have hinv : HasDerivAt (fun t : ℝ ↦ (t - 1)⁻¹) (-(1 / (x - 1) ^ 2)) x :=
    (((hasDerivAt_id x).sub_const 1).inv hx).congr_deriv (by simp only [id]; ring)
  have hdiv : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) / (t - 1))
      ((1 / 2) * -(1 / (x - 1) ^ 2)) x := by
    have h := hinv.const_mul (1 / 2 : ℝ)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)
  exact (hlog.neg.sub hdiv).congr_deriv (by field_simp; ring)

/-- Partial derivative of `asympPotential` with respect to `a` on `(1, ∞)³`. -/
theorem hasDerivAt_asympPotential_a {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    HasDerivAt (fun x ↦ asympPotential x b c)
      (asympDualCoord a b c 0 + 1 / (2 * (a + b + c - 1))) a := by
  have ha' : a - 1 ≠ 0 := by linarith
  have hs' : a + (b + c - 1) ≠ 0 := by linarith
  have h1 := hasDerivAt_shift_half_mul_log (x := a) (d := b + c - 1) hs'
  have h2 := hasDerivAt_half_sub_mul_log_sub_one ha'
  have hsum := ((h1.add h2).add_const ((1 / 2 - b) * Real.log (b - 1) +
    (1 / 2 - c) * Real.log (c - 1) - Real.log (2 * Real.pi) - 2))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, asympPotential_def]
    have harg : x + b + c - 1 = x + (b + c - 1) := by ring
    rw [harg]
    ring
  · rw [asympDualCoord_zero]
    have harg : a + (b + c - 1) = a + b + c - 1 := by ring
    rw [harg]
    ring

/-- Partial derivative of `asympPotential` with respect to `b` on `(1, ∞)³`. -/
theorem hasDerivAt_asympPotential_b {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    HasDerivAt (fun y ↦ asympPotential a y c)
      (asympDualCoord a b c 1 + 1 / (2 * (a + b + c - 1))) b := by
  have hb' : b - 1 ≠ 0 := by linarith
  have hs' : b + (a + c - 1) ≠ 0 := by linarith
  have h1 := hasDerivAt_shift_half_mul_log (x := b) (d := a + c - 1) hs'
  have h2 := hasDerivAt_half_sub_mul_log_sub_one hb'
  have hsum := ((h1.add h2).add_const ((1 / 2 - a) * Real.log (a - 1) +
    (1 / 2 - c) * Real.log (c - 1) - Real.log (2 * Real.pi) - 2))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, asympPotential_def]
    have harg : a + y + c - 1 = y + (a + c - 1) := by ring
    rw [harg]
    ring
  · rw [asympDualCoord_one]
    have harg : b + (a + c - 1) = a + b + c - 1 := by ring
    rw [harg]
    ring

/-- Partial derivative of `asympPotential` with respect to `c` on `(1, ∞)³`. -/
theorem hasDerivAt_asympPotential_c {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    HasDerivAt (fun z ↦ asympPotential a b z)
      (asympDualCoord a b c 2 + 1 / (2 * (a + b + c - 1))) c := by
  have hc' : c - 1 ≠ 0 := by linarith
  have hs' : c + (a + b - 1) ≠ 0 := by linarith
  have h1 := hasDerivAt_shift_half_mul_log (x := c) (d := a + b - 1) hs'
  have h2 := hasDerivAt_half_sub_mul_log_sub_one hc'
  have hsum := ((h1.add h2).add_const ((1 / 2 - a) * Real.log (a - 1) +
    (1 / 2 - b) * Real.log (b - 1) - Real.log (2 * Real.pi) - 2))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, asympPotential_def]
    have harg : a + b + z - 1 = z + (a + b - 1) := by ring
    rw [harg]
    ring
  · rw [asympDualCoord_two]
    have harg : c + (a + b - 1) = a + b + c - 1 := by ring
    rw [harg]
    ring

/-- Exact partial derivative of `asympModPotential` with respect to `a` equals
`asympDualCoord a b c 0`. -/
theorem hasDerivAt_asympModPotential_a {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    HasDerivAt (fun x ↦ asympModPotential x b c) (asympDualCoord a b c 0) a := by
  have ha' : a - 1 ≠ 0 := by linarith
  have hs' : a + (b + c - 1) ≠ 0 := by linarith
  have h1 := hasDerivAt_shift_mul_log (x := a) (d := b + c - 1) hs'
  have h2 := hasDerivAt_half_sub_mul_log_sub_one ha'
  have hsum := ((h1.add h2).add_const ((1 / 2 - b) * Real.log (b - 1) +
    (1 / 2 - c) * Real.log (c - 1) - Real.log (2 * Real.pi) - 2))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, asympModPotential_def]
    have harg : x + b + c - 1 = x + (b + c - 1) := by ring
    rw [harg]
    ring
  · rw [asympDualCoord_zero]
    have harg : a + (b + c - 1) = a + b + c - 1 := by ring
    rw [harg]
    ring

/-- Exact partial derivative of `asympModPotential` with respect to `b` equals
`asympDualCoord a b c 1`. -/
theorem hasDerivAt_asympModPotential_b {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    HasDerivAt (fun y ↦ asympModPotential a y c) (asympDualCoord a b c 1) b := by
  have hb' : b - 1 ≠ 0 := by linarith
  have hs' : b + (a + c - 1) ≠ 0 := by linarith
  have h1 := hasDerivAt_shift_mul_log (x := b) (d := a + c - 1) hs'
  have h2 := hasDerivAt_half_sub_mul_log_sub_one hb'
  have hsum := ((h1.add h2).add_const ((1 / 2 - a) * Real.log (a - 1) +
    (1 / 2 - c) * Real.log (c - 1) - Real.log (2 * Real.pi) - 2))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, asympModPotential_def]
    have harg : a + y + c - 1 = y + (a + c - 1) := by ring
    rw [harg]
    ring
  · rw [asympDualCoord_one]
    have harg : b + (a + c - 1) = a + b + c - 1 := by ring
    rw [harg]
    ring

/-- Exact partial derivative of `asympModPotential` with respect to `c` equals
`asympDualCoord a b c 2`. -/
theorem hasDerivAt_asympModPotential_c {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    HasDerivAt (fun z ↦ asympModPotential a b z) (asympDualCoord a b c 2) c := by
  have hc' : c - 1 ≠ 0 := by linarith
  have hs' : c + (a + b - 1) ≠ 0 := by linarith
  have h1 := hasDerivAt_shift_mul_log (x := c) (d := a + b - 1) hs'
  have h2 := hasDerivAt_half_sub_mul_log_sub_one hc'
  have hsum := ((h1.add h2).add_const ((1 / 2 - a) * Real.log (a - 1) +
    (1 / 2 - b) * Real.log (b - 1) - Real.log (2 * Real.pi) - 2))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, asympModPotential_def]
    have harg : a + b + z - 1 = z + (a + b - 1) := by ring
    rw [harg]
    ring
  · rw [asympDualCoord_two]
    have harg : c + (a + b - 1) = a + b + c - 1 := by ring
    rw [harg]
    ring

/-- Partial derivatives of `asympDualCoord` with respect to `a` equal the first column of
`asympMetric`. -/
theorem hasDerivAt_asympDualCoord_a {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (i : Fin 3) :
    HasDerivAt (fun x ↦ asympDualCoord x b c i) (asympMetric a b c i 0) a := by
  have ha' : a - 1 ≠ 0 := by linarith
  have hs' : a + (b + c - 1) ≠ 0 := by linarith
  have hlog := hasDerivAt_log_add_const (x := a) (d := b + c - 1) hs'
  fin_cases i
  · have h := hlog.add (hasDerivAt_neg_log_sub_half_div ha')
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · change asympDualCoord x b c 0 = _
      simp only [Pi.add_apply, asympDualCoord_zero]
      have harg : x + b + c - 1 = x + (b + c - 1) := by ring
      rw [harg]
      ring
    · change _ = asympMetric a b c 0 0
      simp only [asympMetric_def, Matrix.of_apply, Matrix.cons_val_zero]
      have harg : a + (b + c - 1) = a + b + c - 1 := by ring
      rw [harg]
      ring
  · have h := hlog.sub_const (Real.log (b - 1) + (1 / 2) / (b - 1))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · change asympDualCoord x b c 1 = _
      rw [asympDualCoord_one]
      have harg : x + b + c - 1 = x + (b + c - 1) := by ring
      rw [harg]
      ring
    · change _ = asympMetric a b c 1 0
      simp only [asympMetric_def, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      have harg : a + (b + c - 1) = a + b + c - 1 := by ring
      rw [harg]
  · have h := hlog.sub_const (Real.log (c - 1) + (1 / 2) / (c - 1))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · change asympDualCoord x b c 2 = _
      rw [asympDualCoord_two]
      have harg : x + b + c - 1 = x + (b + c - 1) := by ring
      rw [harg]
      ring
    · change _ = asympMetric a b c 2 0
      simp only [asympMetric_def, Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.tail_cons, Matrix.head_cons]
      have harg : a + (b + c - 1) = a + b + c - 1 := by ring
      rw [harg]

/-- Partial derivatives of `asympDualCoord` with respect to `b` equal the second column of
`asympMetric`. -/
theorem hasDerivAt_asympDualCoord_b {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (i : Fin 3) :
    HasDerivAt (fun y ↦ asympDualCoord a y c i) (asympMetric a b c i 1) b := by
  have hb' : b - 1 ≠ 0 := by linarith
  have hs' : b + (a + c - 1) ≠ 0 := by linarith
  have hlog := hasDerivAt_log_add_const (x := b) (d := a + c - 1) hs'
  fin_cases i
  · have h := hlog.sub_const (Real.log (a - 1) + (1 / 2) / (a - 1))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · change asympDualCoord a y c 0 = _
      rw [asympDualCoord_zero]
      have harg : a + y + c - 1 = y + (a + c - 1) := by ring
      rw [harg]
      ring
    · change _ = asympMetric a b c 0 1
      simp only [asympMetric_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have harg : b + (a + c - 1) = a + b + c - 1 := by ring
      rw [harg]
  · have h := hlog.add (hasDerivAt_neg_log_sub_half_div hb')
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · change asympDualCoord a y c 1 = _
      simp only [Pi.add_apply, asympDualCoord_one]
      have harg : a + y + c - 1 = y + (a + c - 1) := by ring
      rw [harg]
      ring
    · change _ = asympMetric a b c 1 1
      simp only [asympMetric_def]
      change _ = 1 / (a + b + c - 1) - (b - 3 / 2) / (b - 1) ^ 2
      have harg : b + (a + c - 1) = a + b + c - 1 := by ring
      rw [harg]
      ring
  · have h := hlog.sub_const (Real.log (c - 1) + (1 / 2) / (c - 1))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · change asympDualCoord a y c 2 = _
      rw [asympDualCoord_two]
      have harg : a + y + c - 1 = y + (a + c - 1) := by ring
      rw [harg]
      ring
    · change _ = asympMetric a b c 2 1
      simp only [asympMetric_def]
      change _ = 1 / (a + b + c - 1)
      have harg : b + (a + c - 1) = a + b + c - 1 := by ring
      rw [harg]

/-- Partial derivatives of `asympDualCoord` with respect to `c` equal the third column of
`asympMetric`. -/
theorem hasDerivAt_asympDualCoord_c {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (i : Fin 3) :
    HasDerivAt (fun z ↦ asympDualCoord a b z i) (asympMetric a b c i 2) c := by
  have hc' : c - 1 ≠ 0 := by linarith
  have hs' : c + (a + b - 1) ≠ 0 := by linarith
  have hlog := hasDerivAt_log_add_const (x := c) (d := a + b - 1) hs'
  fin_cases i
  · have h := hlog.sub_const (Real.log (a - 1) + (1 / 2) / (a - 1))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
    · change asympDualCoord a b z 0 = _
      rw [asympDualCoord_zero]
      have harg : a + b + z - 1 = z + (a + b - 1) := by ring
      rw [harg]
      ring
    · change _ = asympMetric a b c 0 2
      simp only [asympMetric_def]
      change _ = 1 / (a + b + c - 1)
      have harg : c + (a + b - 1) = a + b + c - 1 := by ring
      rw [harg]
  · have h := hlog.sub_const (Real.log (b - 1) + (1 / 2) / (b - 1))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
    · change asympDualCoord a b z 1 = _
      rw [asympDualCoord_one]
      have harg : a + b + z - 1 = z + (a + b - 1) := by ring
      rw [harg]
      ring
    · change _ = asympMetric a b c 1 2
      simp only [asympMetric_def]
      change _ = 1 / (a + b + c - 1)
      have harg : c + (a + b - 1) = a + b + c - 1 := by ring
      rw [harg]
  · have h := hlog.add (hasDerivAt_neg_log_sub_half_div hc')
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
    · change asympDualCoord a b z 2 = _
      simp only [Pi.add_apply, asympDualCoord_two]
      have harg : a + b + z - 1 = z + (a + b - 1) := by ring
      rw [harg]
      ring
    · change _ = asympMetric a b c 2 2
      simp only [asympMetric_def]
      change _ = 1 / (a + b + c - 1) - (c - 3 / 2) / (c - 1) ^ 2
      have harg : c + (a + b - 1) = a + b + c - 1 := by ring
      rw [harg]
      ring

/-- Exact relation between the modified leading-order potential `asympModPotential` and the
asymptotic log-partition potential `asympPotential`: `Φ_mod =
  Φ_asymp - (1/2) log(a + b + c - 1)`. -/
theorem asympModPotential_eq_asympPotential_sub_half_log (a b c : ℝ) :
    asympModPotential a b c = asympPotential a b c - (1 / 2) * Real.log (a + b + c - 1) := by
  rw [asympModPotential_def, asympPotential_def]
  ring

private lemma deriv_asympModPotential_eq_asympDualCoord {ψ : Fin 3 → ℝ} (hψ : ψ ∈ asympDomain)
    (i : Fin 3) :
    deriv
        (fun u ↦ asympModPotential (Function.update ψ i u 0) (Function.update ψ i u 1)
          (Function.update ψ i u 2))
        (ψ i) =
      asympDualCoord (ψ 0) (ψ 1) (ψ 2) i := by
  rcases mem_asympDomain_iff.mp hψ with ⟨ha, hb, hc⟩
  fin_cases i
  · simpa [Function.update_self] using (hasDerivAt_asympModPotential_a ha hb hc).deriv
  · simpa [Function.update_self] using (hasDerivAt_asympModPotential_b ha hb hc).deriv
  · simpa [Function.update_self] using (hasDerivAt_asympModPotential_c ha hb hc).deriv

/-- Unified 9-entry partial derivative formula (eq. `e19`) for `asympDualCoord` on
`asympDomain`: `∂(η_i)/∂θ_j = G_{ij}(θ)` for all `i, j : Fin 3`. -/
theorem hasDerivAt_asympDualCoord {θ : Fin 3 → ℝ} (hθ : θ ∈ asympDomain) (i j : Fin 3) :
    HasDerivAt
      (fun t ↦ asympDualCoord (Function.update θ j t 0) (Function.update θ j t 1)
        (Function.update θ j t 2) i)
      (asympMetric (θ 0) (θ 1) (θ 2) i j) (θ j) := by
  rcases mem_asympDomain_iff.mp hθ with ⟨ha, hb, hc⟩
  fin_cases j
  · simpa [Function.update_self] using hasDerivAt_asympDualCoord_a ha hb hc i
  · simpa [Function.update_self] using hasDerivAt_asympDualCoord_b ha hb hc i
  · simpa [Function.update_self] using hasDerivAt_asympDualCoord_c ha hb hc i

/-- Unified second-order mixed partial derivative formula (eq. `e19`) for `asympModPotential` on
`asympDomain`: `∂/∂θ_j (∂Φ_mod/∂θ_i)(θ) = G_{ij}(θ)` for all `i, j : Fin 3`. -/
theorem hasDerivAt_deriv_asympModPotential {θ : Fin 3 → ℝ} (hθ : θ ∈ asympDomain) (i j : Fin 3) :
    HasDerivAt
      (fun t ↦ deriv
        (fun u ↦ asympModPotential
          (Function.update (Function.update θ j t) i u 0)
          (Function.update (Function.update θ j t) i u 1)
          (Function.update (Function.update θ j t) i u 2))
        (Function.update θ j t i))
      (asympMetric (θ 0) (θ 1) (θ 2) i j) (θ j) := by
  have hθj : 1 < θ j := by
    rcases mem_asympDomain_iff.mp hθ with ⟨ha, hb, hc⟩
    fin_cases j <;> assumption
  refine (hasDerivAt_asympDualCoord hθ i j).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hθj] with t ht
  have hupd : Function.update θ j t ∈ asympDomain := by
    rcases mem_asympDomain_iff.mp hθ with ⟨ha, hb, hc⟩
    rw [mem_asympDomain_iff]
    fin_cases j <;> simp [Function.update_self, Set.mem_Ioi.mp ht, ha, hb, hc]
  exact deriv_asympModPotential_eq_asympDualCoord hupd i

/-- The asymptotic metric matrix `asympMetric a b c` is symmetric. -/
theorem asympMetric_isSymm (a b c : ℝ) : (asympMetric a b c).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [asympMetric_def]

/-- The explicit inverse matrix `asympMetricInv a b c` is symmetric. -/
theorem asympMetricInv_isSymm (a b c : ℝ) : (asympMetricInv a b c).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [asympMetricInv_def]

/-! ### Asymptotic Legendre Dual Potential -/

/-- Legendre-transform expression for `asympDualPotential` in terms of `asympPotential` and
`asympDualCoord` on `(1, ∞)³`. -/
theorem asympDualPotential_eq_legendre {k a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    a * asympDualCoord a b c 0 + b * asympDualCoord a b c 1 + c * asympDualCoord a b c 2 -
        (asympPotential a b c + Real.log (2 * Real.pi) + 2 + k) =
      asympDualPotential k a b c := by
  have ha' : a - 1 ≠ 0 := by linarith
  have hb' : b - 1 ≠ 0 := by linarith
  have hc' : c - 1 ≠ 0 := by linarith
  rw [asympDualCoord_zero, asympDualCoord_one, asympDualCoord_two, asympPotential_def,
    asympDualPotential_def]
  field_simp [ha', hb', hc']
  ring

/-- Exact Legendre dual identity for the modified leading-order potential `asympModPotential` on
`(1, ∞)³`. -/
theorem asympModPotential_eq_legendre {k a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    a * asympDualCoord a b c 0 + b * asympDualCoord a b c 1 + c * asympDualCoord a b c 2 -
        (asympModPotential a b c + Real.log (2 * Real.pi) + 2 + k) =
      asympDualPotential k a b c + (1 / 2) * Real.log (a + b + c - 1) := by
  have ha' : a - 1 ≠ 0 := by linarith
  have hb' : b - 1 ≠ 0 := by linarith
  have hc' : c - 1 ≠ 0 := by linarith
  rw [asympDualCoord_zero, asympDualCoord_one, asympDualCoord_two, asympModPotential_def,
    asympDualPotential_def]
  field_simp [ha', hb', hc']
  ring

/-! ### Determinant, Degenerate Locus, and Pseudo-Riemannian Signature -/

/-- Closed-form determinant of `asympMetric a b c` on `(1, ∞)³`. -/
theorem det_asympMetric_eq {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    (asympMetric a b c).det =
      -(1 / 8) * asympDetPoly a b c /
        ((a - 1) ^ 2 * (b - 1) ^ 2 * (c - 1) ^ 2 * (a + b + c - 1)) := by
  have ha' : a - 1 ≠ 0 := by linarith
  have hb' : b - 1 ≠ 0 := by linarith
  have hc' : c - 1 ≠ 0 := by linarith
  have hs' : a + b + c - 1 ≠ 0 := by linarith
  rw [Matrix.det_fin_three, asympMetric_def, asympDetPoly_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [ha', hb', hc', hs']
  ring

/-- The cubic determinant polynomial `asympDetPoly a b c` vanishes if and only if
`(a, b, c)` lies on the algebraic degeneracy locus `asympSurfaceV ∪ asympLineD`. -/
theorem asympDetPoly_eq_zero_iff {a b c : ℝ} :
    asympDetPoly a b c = 0 ↔ ![a, b, c] ∈ asympSurfaceV ∪ asympLineD := by
  set P : ℝ := 4 * c * b - 8 * b - 8 * c + 15 with hP_def
  set Q : ℝ := 8 * b * c - 15 * b - 15 * c + 27 with hQ_def
  have hpoly : asympDetPoly a b c = P * a - Q := by
    rw [asympDetPoly_def]
    ring
  rw [Set.mem_union, mem_asympSurfaceV_iff, mem_asympLineD_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [hpoly]
  by_cases hP : P = 0
  · rw [hP, zero_mul, zero_sub, neg_eq_zero]
    constructor
    · intro hQ
      right
      have hbc : b + c = 3 := by linarith
      have hsq : (2 * b - 3) ^ 2 = 0 := by
        have hc_eq : c = 3 - b := by linarith
        have hP' : 4 * c * b - 8 * b - 8 * c + 15 = 0 := hP_def ▸ hP
        rw [hc_eq] at hP'
        linarith
      have hb_eq : b = 3 / 2 := by
        have h0 : 2 * b - 3 = 0 := sq_eq_zero_iff.mp hsq
        linarith
      exact ⟨hb_eq, by linarith⟩
    · rintro (⟨hPne, _⟩ | ⟨hb_eq, hc_eq⟩)
      · exact absurd hP hPne
      · simp only [Q, hb_eq, hc_eq]
        norm_num
  · constructor
    · intro hPaQ
      left
      refine ⟨hP, ?_⟩
      rw [eq_div_iff hP]
      linarith
    · rintro (⟨_, ha_eq⟩ | ⟨hb_eq, hc_eq⟩)
      · rw [ha_eq, ← hQ_def, ← hP_def, mul_div_cancel₀ Q hP, sub_self]
      · exfalso
        apply hP
        simp only [P, hb_eq, hc_eq]
        norm_num

/-- On `(1, ∞)³`, the determinant of `asympMetric` vanishes precisely on
`asympSurfaceV ∪ asympLineD`. -/
theorem det_asympMetric_eq_zero_iff {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    (asympMetric a b c).det = 0 ↔ ![a, b, c] ∈ asympSurfaceV ∪ asympLineD := by
  have ha' : a - 1 ≠ 0 := by linarith
  have hb' : b - 1 ≠ 0 := by linarith
  have hc' : c - 1 ≠ 0 := by linarith
  have hs' : a + b + c - 1 ≠ 0 := by linarith
  have hden : (a - 1) ^ 2 * (b - 1) ^ 2 * (c - 1) ^ 2 * (a + b + c - 1) ≠ 0 := by
    positivity
  rw [det_asympMetric_eq ha hb hc, div_eq_zero_iff, mul_eq_zero, asympDetPoly_eq_zero_iff]
  simp [hden]

/-- On the regular domain `asympRegDomain`, the cubic determinant polynomial is nonzero. -/
theorem asympDetPoly_ne_zero_of_mem_asympRegDomain {a b c : ℝ}
    (h : ![a, b, c] ∈ asympRegDomain) : asympDetPoly a b c ≠ 0 := by
  rw [mem_asympRegDomain_iff] at h
  intro hzero
  rw [asympDetPoly_eq_zero_iff, Set.mem_union] at hzero
  rcases hzero with hV | hD
  · exact h.2.1 hV
  · exact h.2.2 hD

/-- On `asympRegDomain`, the determinant of `asympMetric` is nonzero. -/
theorem det_asympMetric_ne_zero {a b c : ℝ} (h : ![a, b, c] ∈ asympRegDomain) :
    (asympMetric a b c).det ≠ 0 := by
  rw [mem_asympRegDomain_iff, mem_asympDomain_iff] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h
  rw [ne_eq, det_asympMetric_eq_zero_iff h.1.1 h.1.2.1 h.1.2.2, Set.mem_union]
  rintro (hV | hD)
  · exact h.2.1 hV
  · exact h.2.2 hD

/-- On `asympRegDomain`, `asympMetric a b c` is an invertible matrix. -/
theorem isUnit_asympMetric {a b c : ℝ} (h : ![a, b, c] ∈ asympRegDomain) :
    IsUnit (asympMetric a b c) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_asympMetric_ne_zero h

/-- The point `(2, 2, 2)` lies in `asympRegDomain`, where `asympMetric 2 2 2` is genuinely
indefinite (taking both positive and negative quadratic values). -/
theorem asympMetric_indefinite_at_two :
    ![(2 : ℝ), 2, 2] ∈ asympRegDomain ∧
      (∃ u : Fin 3 → ℝ, 0 < dotProduct u (asympMetric 2 2 2 *ᵥ u)) ∧
      (∃ v : Fin 3 → ℝ, dotProduct v (asympMetric 2 2 2 *ᵥ v) < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_asympRegDomain_iff, mem_asympDomain_iff]
    refine ⟨by norm_num, ?_, ?_⟩
    · intro hV
      have h0 : asympDetPoly 2 2 2 = 0 :=
        asympDetPoly_eq_zero_iff.mpr (Set.mem_union_left _ hV)
      rw [asympDetPoly_def] at h0
      norm_num at h0
    · intro hD
      have h0 : asympDetPoly 2 2 2 = 0 :=
        asympDetPoly_eq_zero_iff.mpr (Set.mem_union_right _ hD)
      rw [asympDetPoly_def] at h0
      norm_num at h0
  · refine ⟨![1, 1, 1], ?_⟩
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, asympMetric_def]
    norm_num
  · refine ⟨![1, -1, 0], ?_⟩
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, asympMetric_def]
    norm_num

/-- The bilinear form associated with `asympMetric a b c` is symmetric. -/
theorem asympMetricBilin_isSymm (a b c : ℝ) :
    (Matrix.toBilin' (asympMetric a b c)).IsSymm :=
  Matrix.isSymm_toBilin'_iff_isSymm.mpr (asympMetric_isSymm a b c)

/-- On `asympRegDomain`, the bilinear form associated with `asympMetric a b c` is
nondegenerate. -/
theorem asympMetricBilin_nondegenerate {a b c : ℝ} (h : ![a, b, c] ∈ asympRegDomain) :
    (Matrix.toBilin' (asympMetric a b c)).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr (det_asympMetric_ne_zero h)

/-- On the degeneracy locus `asympSurfaceV ∪ asympLineD` inside `(1, ∞)³`, the bilinear form
associated with `asympMetric a b c` is degenerate. -/
theorem not_asympMetricBilin_nondegenerate {a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hdeg : ![a, b, c] ∈ asympSurfaceV ∪ asympLineD) :
    ¬ (Matrix.toBilin' (asympMetric a b c)).Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero, not_not]
  exact (det_asympMetric_eq_zero_iff ha hb hc).mpr hdeg

/-! ### Explicit Inverse Metric and Approximated Gradient System -/

/-- Right-inverse verification `asympMetric a b c * asympMetricInv a b c = 1` on
`asympRegDomain`. -/
theorem asympMetric_mul_inv {a b c : ℝ} (h : ![a, b, c] ∈ asympRegDomain) :
    asympMetric a b c * asympMetricInv a b c = 1 := by
  have hd : asympDetPoly a b c ≠ 0 := asympDetPoly_ne_zero_of_mem_asympRegDomain h
  rw [mem_asympRegDomain_iff, mem_asympDomain_iff] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h
  have ha' : a - 1 ≠ 0 := by linarith [h.1.1]
  have hb' : b - 1 ≠ 0 := by linarith [h.1.2.1]
  have hc' : c - 1 ≠ 0 := by linarith [h.1.2.2]
  have hs' : a + b + c - 1 ≠ 0 := by linarith [h.1.1, h.1.2.1, h.1.2.2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_three, asympMetric_def, asympMetricInv_def]
      field_simp [ha', hb', hc', hs', hd]
      rw [asympDetPoly_def]
      ring

/-- Left-inverse verification `asympMetricInv a b c * asympMetric a b c = 1` on
`asympRegDomain`. -/
theorem asympMetricInv_mul {a b c : ℝ} (h : ![a, b, c] ∈ asympRegDomain) :
    asympMetricInv a b c * asympMetric a b c = 1 := by
  have hT := congrArg Matrix.transpose (asympMetric_mul_inv h)
  rw [Matrix.transpose_mul, (asympMetricInv_isSymm a b c).eq, (asympMetric_isSymm a b c).eq,
    Matrix.transpose_one] at hT
  exact hT

/-- Algebraic identity identifying `-(asympMetricInv a b c *ᵥ asympDualCoord a b c)` with
`asympGradField a b c`. -/
theorem neg_asympMetricInv_mulVec_dualCoord {a b c : ℝ} :
    -(asympMetricInv a b c *ᵥ asympDualCoord a b c) = asympGradField a b c := by
  ext i
  fin_cases i <;>
    · simp [dotProduct, Fin.sum_univ_three, asympMetricInv_def, asympGradField_def]
      ring

/-- On `asympRegDomain`, the explicit asymptotic gradient vector field satisfies
`asympMetric a b c *ᵥ asympGradField a b c = -asympDualCoord a b c`. -/
theorem asympMetric_mulVec_asympGradField {a b c : ℝ} (h : ![a, b, c] ∈ asympRegDomain) :
    asympMetric a b c *ᵥ asympGradField a b c = -(asympDualCoord a b c) := by
  rw [← neg_asympMetricInv_mulVec_dualCoord, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    asympMetric_mul_inv h, Matrix.one_mulVec]

end Papers.arxiv_2508_04523
