
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Hnizdo, G. Vaman, "Novel distributional
   Laplacians and a Coulomb-gauge problem", arXiv:2509.00282, https://arxiv.org/abs/2509.00282v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00282.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Epsilon-Regularized Radial Integrals and Distributional Limits

This module formalizes the radial `ε`-regularized Laplacian decomposition and its `ε → 0⁺`
asymptotic limits from Section 2 Eq. (19) and Appendix Eqs. `(A5)`–`(A12)` of V. Hnizdo and
G. Vaman, `arXiv:2509.00282v1`, verified under standard Lean axioms.

## Main declarations

* `radialRegB`, `radialRegC`: radial regularizing remainder kernels `B` and `C` as functions of
  `A = a(z - b)`, `ε`, and cylindrical radius `s`.
* `radialLaplacianLogReg`: radial expression for
  `Δ ln[a(z - b) + √(s² + a²(z - b)² + ε²)]`.
* `tendsto_eps_sq_integral_radialRegB_zero`, `tendsto_eps_sq_integral_radialRegB_succ`:
  Appendix Eqs. `(A5)`–`(A9)` showing `ε² ∫₀^S s^{n+1} B ds → 2(1 - sgn A) δ_{n0}` as `ε → 0⁺`.
* `tendsto_eps_sq_integral_radialRegC_zero`, `tendsto_eps_sq_integral_radialRegC_succ`:
  Appendix Eq. `(A10)` showing `ε² ∫₀^S s^{n+1} C ds → -(1 - sgn A) δ_{n0}` as `ε → 0⁺`.
* `tendsto_radial_integral_laplacian_logArsinhKernelReg`: Section 2 Eq. (19)
  and Appendix Eq. `(A12)`, proving that the radial integral against any compactly supported
  `C¹` test function converges to the classical source integral plus `[1 - sgn(a(z - b))] f(0)`.

## Source correspondence

* `DistributionalLaplacians.tex`: Section 2 Eq. (19) and Appendix Eqs. `(A2)`–`(A12)`
  (`\label{DeltaLnEps}`–`\label{limitC}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00282

open Filter MeasureTheory Set Topology
open scoped Interval

/-- Radial regularizing remainder kernel `B` from Appendix Eq. `(A3)`. -/
def radialRegB (A ε s : ℝ) : ℝ :=
  2 / ((s ^ 2 + A ^ 2 + ε ^ 2) * (A + Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)) ^ 2)

/-- Defining formula for `radialRegB`. -/
lemma radialRegB_def (A ε s : ℝ) :
    radialRegB A ε s =
      2 / ((s ^ 2 + A ^ 2 + ε ^ 2) * (A + Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)) ^ 2) := by
  rw [radialRegB]

/-- Radial regularizing remainder kernel `C` from Appendix Eq. `(A4)`. -/
def radialRegC (A ε s : ℝ) : ℝ :=
  A / ((s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) * (A + Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)) ^ 2)

/-- Defining formula for `radialRegC`. -/
lemma radialRegC_def (A ε s : ℝ) :
    radialRegC A ε s =
      A / ((s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) *
        (A + Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)) ^ 2) := by
  rw [radialRegC]

/-- Radial Laplacian `Δ ln[a(z - b) + √(s² + a²(z - b)² + ε²)]` from Appendix Eq. `(A2)`. -/
def radialLaplacianLogReg (a b ε z s : ℝ) : ℝ :=
  let A := a * (z - b)
  (1 - a ^ 2) * A / (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) +
    ε ^ 2 * (radialRegB A ε s + radialRegC A ε s)

/-- Defining formula for `radialLaplacianLogReg`. -/
lemma radialLaplacianLogReg_def (a b ε z s : ℝ) :
    radialLaplacianLogReg a b ε z s =
      let A := a * (z - b)
      (1 - a ^ 2) * A / (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) +
        ε ^ 2 * (radialRegB A ε s + radialRegC A ε s) := by
  rw [radialLaplacianLogReg]

/-- Consistency between `radialRegB` and `regRemainderB` in cylindrical coordinates. -/
lemma radialRegB_cylRadius (a b ε : ℝ) (r : Euclid3) :
    radialRegB (a * (r 2 - b)) ε (cylRadius r) = regRemainderB a b ε r := by
  rw [radialRegB_def, regRemainderB_def]

/-- Consistency between `radialRegC` and `regRemainderC` in cylindrical coordinates. -/
lemma radialRegC_cylRadius (a b ε : ℝ) (r : Euclid3) :
    radialRegC (a * (r 2 - b)) ε (cylRadius r) = regRemainderC a b ε r := by
  rw [radialRegC_def, regRemainderC_def]

/-! ### Basic algebraic and analytic properties of `u(s) = √(s² + A² + ε²)` -/

private lemma rad_pos {A ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    0 < s ^ 2 + A ^ 2 + ε ^ 2 := by
  have h1 : 0 ≤ s ^ 2 := sq_nonneg s
  have h2 : 0 ≤ A ^ 2 := sq_nonneg A
  have h3 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  linarith

private lemma sqrt_rad_pos {A ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    0 < Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.mpr (rad_pos hε s)

private lemma abs_lt_sqrt_rad {A ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    |A| < Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2) := by
  have h1 : |A| ^ 2 < s ^ 2 + A ^ 2 + ε ^ 2 := by
    rw [sq_abs]
    have hs : 0 ≤ s ^ 2 := sq_nonneg s
    have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
    linarith
  have h2 : |A| < Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq (abs_nonneg A)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  exact h2

private lemma add_sqrt_rad_pos {A ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    0 < A + Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2) := by
  have h1 : -|A| ≤ A := neg_abs_le A
  have h2 : |A| < Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2) := abs_lt_sqrt_rad hε s
  linarith

private lemma rpow_three_halves_eq_sqrt_cube {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = (Real.sqrt x) ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma radialRegB_nonneg {A ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    0 ≤ radialRegB A ε s := by
  rw [radialRegB_def]
  have h1 : 0 < s ^ 2 + A ^ 2 + ε ^ 2 := rad_pos hε s
  have h2 : 0 < (A + Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)) ^ 2 :=
    sq_pos_of_pos (add_sqrt_rad_pos hε s)
  positivity

private lemma abs_radialRegC_le_half_radialRegB {A ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    |radialRegC A ε s| ≤ (1 / 2) * radialRegB A ε s := by
  rw [radialRegC_def, radialRegB_def, abs_div]
  set u := Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)
  have hu : 0 < u := sqrt_rad_pos hε s
  have hu2 : s ^ 2 + A ^ 2 + ε ^ 2 = u ^ 2 :=
    (Real.sq_sqrt (rad_pos (A := A) hε s).le).symm
  have hpow : (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) = u ^ 3 :=
    rpow_three_halves_eq_sqrt_cube (rad_pos (A := A) hε s).le
  have hAu : |A| ≤ u := (abs_lt_sqrt_rad hε s).le
  have hden : 0 < (A + u) ^ 2 := sq_pos_of_pos (add_sqrt_rad_pos hε s)
  have hden_pos : 0 < (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) * (A + u) ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos (rad_pos hε s) _) hden
  rw [abs_of_pos hden_pos, hpow, hu2]
  have hle : |A| / (u ^ 3 * (A + u) ^ 2) ≤ u / (u ^ 3 * (A + u) ^ 2) :=
    div_le_div_of_nonneg_right hAu (by positivity)
  have heq : u / (u ^ 3 * (A + u) ^ 2) = (1 / 2) * (2 / (u ^ 2 * (A + u) ^ 2)) := by
    field_simp
  linarith

private lemma continuous_radialRegB {A ε : ℝ} (hε : ε ≠ 0) :
    Continuous (radialRegB A ε) := by
  unfold radialRegB
  refine continuous_const.div (Continuous.mul ?_ ?_) (fun s ↦ ?_)
  · fun_prop
  · refine (continuous_const.add ?_).pow 2
    exact (by fun_prop : Continuous fun s ↦ s ^ 2 + A ^ 2 + ε ^ 2).sqrt
  · exact mul_ne_zero (rad_pos hε s).ne' (sq_pos_of_pos (add_sqrt_rad_pos hε s)).ne'

private lemma continuous_radialRegC {A ε : ℝ} (hε : ε ≠ 0) :
    Continuous (radialRegC A ε) := by
  unfold radialRegC
  refine continuous_const.div (Continuous.mul ?_ ?_) (fun s ↦ ?_)
  · exact ((by fun_prop : Continuous fun s ↦ s ^ 2 + A ^ 2 + ε ^ 2).rpow_const
      (fun s ↦ Or.inl (rad_pos hε s).ne'))
  · refine (continuous_const.add ?_).pow 2
    exact (by fun_prop : Continuous fun s ↦ s ^ 2 + A ^ 2 + ε ^ 2).sqrt
  · exact mul_ne_zero (Real.rpow_pos_of_pos (rad_pos hε s) _).ne'
      (sq_pos_of_pos (add_sqrt_rad_pos hε s)).ne'

private lemma hasDerivAt_sqrt_rad {A ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    HasDerivAt (fun x ↦ Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2))
      (s / Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + A ^ 2 + ε ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_pow 2 s).add_const (A ^ 2)).add_const (ε ^ 2)
  have h2 := h1.sqrt (rad_pos hε s).ne'
  have hu : Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2) ≠ 0 := (sqrt_rad_pos hε s).ne'
  convert h2 using 1
  field_simp

/-! ### Antiderivatives and `n = 0` limits for `radialRegB` and `radialRegC` -/

private def antiderivB (A ε s : ℝ) : ℝ :=
  let u := Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2);
  (2 / A ^ 2) * Real.log (u / (u + A)) + 2 / (A * (u + A))

private lemma hasDerivAt_antiderivB {A ε : ℝ} (hA : A ≠ 0) (hε : ε ≠ 0) (s : ℝ) :
    HasDerivAt (antiderivB A ε) (s * radialRegB A ε s) s := by
  set u := Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)
  have hu_deriv : HasDerivAt (fun x ↦ Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2)) (s / u) s :=
    hasDerivAt_sqrt_rad hε s
  have hu_pos : 0 < u := sqrt_rad_pos hε s
  have huA_pos : 0 < A + u := add_sqrt_rad_pos hε s
  have huA_ne : u + A ≠ 0 := by linarith
  have hquot : HasDerivAt (fun x ↦ Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2) /
      (Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2) + A))
      (((s / u) * (u + A) - u * (s / u)) / (u + A) ^ 2) s :=
    hu_deriv.div (hu_deriv.add_const A) huA_ne
  have hquot_ne : u / (u + A) ≠ 0 := div_ne_zero hu_pos.ne' huA_ne
  have hlog : HasDerivAt (fun x ↦ Real.log (Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2) /
      (Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2) + A)))
      ((((s / u) * (u + A) - u * (s / u)) / (u + A) ^ 2) / (u / (u + A))) s :=
    hquot.log hquot_ne
  have hinv : HasDerivAt (fun x ↦ 2 / (A * (Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2) + A)))
      ((0 * (A * (u + A)) - 2 * (A * (s / u))) / (A * (u + A)) ^ 2) s :=
    (hasDerivAt_const s (2 : ℝ)).div ((hu_deriv.add_const A).const_mul A)
      (mul_ne_zero hA huA_ne)
  have hsum := (hlog.const_mul (2 / A ^ 2)).add hinv
  have hderiv_eq : (2 / A ^ 2) *
      ((((s / u) * (u + A) - u * (s / u)) / (u + A) ^ 2) / (u / (u + A))) +
      (0 * (A * (u + A)) - 2 * (A * (s / u))) / (A * (u + A)) ^ 2 =
      s * radialRegB A ε s := by
    rw [radialRegB_def]
    have hu2 : s ^ 2 + A ^ 2 + ε ^ 2 = u ^ 2 :=
      (Real.sq_sqrt (rad_pos (A := A) hε s).le).symm
    rw [hu2, Real.sqrt_sq hu_pos.le]
    have hu_ne : u ≠ 0 := hu_pos.ne'
    field_simp
    ring
  rw [← hderiv_eq]
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [antiderivB])

private def antiderivC (A ε s : ℝ) : ℝ :=
  let u := Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2);
  -(1 / A) * (1 / u + 1 / (u + A)) - (2 / A ^ 2) * Real.log (u / (u + A))

private lemma hasDerivAt_antiderivC {A ε : ℝ} (hA : A ≠ 0) (hε : ε ≠ 0) (s : ℝ) :
    HasDerivAt (antiderivC A ε) (s * radialRegC A ε s) s := by
  set u := Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)
  have hu_deriv : HasDerivAt (fun x ↦ Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2)) (s / u) s :=
    hasDerivAt_sqrt_rad hε s
  have hu_pos : 0 < u := sqrt_rad_pos hε s
  have huA_pos : 0 < A + u := add_sqrt_rad_pos hε s
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have huA_ne : u + A ≠ 0 := by linarith
  have h1u : HasDerivAt (fun x ↦ 1 / Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2))
      ((0 * u - 1 * (s / u)) / u ^ 2) s :=
    (hasDerivAt_const s (1 : ℝ)).div hu_deriv hu_ne
  have h1uA : HasDerivAt (fun x ↦ 1 / (Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2) + A))
      ((0 * (u + A) - 1 * (s / u)) / (u + A) ^ 2) s :=
    (hasDerivAt_const s (1 : ℝ)).div (hu_deriv.add_const A) huA_ne
  have hquot : HasDerivAt (fun x ↦ Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2) /
      (Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2) + A))
      (((s / u) * (u + A) - u * (s / u)) / (u + A) ^ 2) s :=
    hu_deriv.div (hu_deriv.add_const A) huA_ne
  have hlog : HasDerivAt (fun x ↦ Real.log (Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2) /
      (Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2) + A)))
      ((((s / u) * (u + A) - u * (s / u)) / (u + A) ^ 2) / (u / (u + A))) s :=
    hquot.log (div_ne_zero hu_ne huA_ne)
  have hdiff := ((h1u.add h1uA).const_mul (-(1 / A))).sub (hlog.const_mul (2 / A ^ 2))
  have hderiv_eq : -(1 / A) * ((0 * u - 1 * (s / u)) / u ^ 2 +
      (0 * (u + A) - 1 * (s / u)) / (u + A) ^ 2) -
      2 / A ^ 2 * ((((s / u) * (u + A) - u * (s / u)) / (u + A) ^ 2) / (u / (u + A))) =
      s * radialRegC A ε s := by
    rw [radialRegC_def, rpow_three_halves_eq_sqrt_cube (rad_pos (A := A) hε s).le]
    change -(1 / A) * ((0 * u - 1 * (s / u)) / u ^ 2 +
      (0 * (u + A) - 1 * (s / u)) / (u + A) ^ 2) -
      2 / A ^ 2 * ((((s / u) * (u + A) - u * (s / u)) / (u + A) ^ 2) / (u / (u + A))) =
      s * (A / (u ^ 3 * (A + u) ^ 2))
    field_simp
    ring
  rw [← hderiv_eq]
  exact hdiff.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [antiderivC])

private lemma tendsto_sqrt_at_zero (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ Real.sqrt (c ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 |c|) := by
  have h1 : Tendsto (fun ε : ℝ ↦ Real.sqrt (c ^ 2 + ε ^ 2)) (𝓝 0)
      (𝓝 (Real.sqrt (c ^ 2 + 0 ^ 2))) :=
    ((continuous_const.add (continuous_pow 2)).sqrt).continuousAt
  have h0 : Real.sqrt (c ^ 2 + 0 ^ 2) = |c| := by simp [Real.sqrt_sq_eq_abs]
  rw [h0] at h1
  exact h1.mono_left nhdsWithin_le_nhds

private lemma tendsto_eps_sq_mul_log_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ ε ^ 2 * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero (show (0 : ℝ) < 2 by norm_num)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Real.rpow_two, mul_comm]

private lemma tendsto_eps_sq_mul_log_u0_div_u0_add {A : ℝ} (hA : A ≠ 0) :
    Tendsto (fun ε : ℝ ↦
        ε ^ 2 * Real.log (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) /
          (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A)))
      (𝓝[>] 0) (𝓝 0) := by
  rcases lt_or_gt_of_ne hA with hAneg | hApos
  · have hu0 : Tendsto (fun ε : ℝ ↦ Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 (-A)) := by
      simpa [abs_of_neg hAneg] using tendsto_sqrt_at_zero A
    have hsub : Tendsto (fun ε : ℝ ↦ Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) - A)
        (𝓝[>] 0) (𝓝 (-2 * A)) := by
      convert hu0.sub tendsto_const_nhds using 1
      ring
    have hlog1 : Tendsto (fun ε : ℝ ↦ ε ^ 2 * Real.log (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)))
        (𝓝[>] 0) (𝓝 0) := by
      have hp : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_nhdsWithin_of_tendsto_nhds
          ((continuous_pow 2).continuousAt (x := (0 : ℝ)))
      have hl := (Real.continuousAt_log (by linarith : -A ≠ 0)).tendsto.comp hu0
      simpa using hp.mul hl
    have hlog2 : Tendsto (fun ε : ℝ ↦ ε ^ 2 * Real.log (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) - A))
        (𝓝[>] 0) (𝓝 0) := by
      have hp : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_nhdsWithin_of_tendsto_nhds
          ((continuous_pow 2).continuousAt (x := (0 : ℝ)))
      have hl := (Real.continuousAt_log (by linarith : -2 * A ≠ 0)).tendsto.comp hsub
      simpa using hp.mul hl
    have hcomb : Tendsto (fun ε : ℝ ↦
        ε ^ 2 * Real.log (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)) -
        2 * (ε ^ 2 * Real.log ε) +
        ε ^ 2 * Real.log (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) - A))
        (𝓝[>] 0) (𝓝 (0 - 2 * 0 + 0)) :=
      (hlog1.sub (tendsto_eps_sq_mul_log_nhdsGT_zero.const_mul 2)).add hlog2
    rw [show (0 : ℝ) - 2 * 0 + 0 = 0 by ring] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    set u0 := Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)
    have hu0_pos : 0 < u0 := sqrt_rad_pos hε.ne' 0
    have hu0A_pos : 0 < u0 + A := by linarith [add_sqrt_rad_pos (A := A) hε.ne' 0]
    have hu0_sub_pos : 0 < u0 - A := by linarith
    have hu0_sq : u0 ^ 2 = A ^ 2 + ε ^ 2 := by
      have := Real.sq_sqrt (rad_pos (A := A) hε.ne' 0).le
      linarith
    have hprod : (u0 + A) * (u0 - A) = ε ^ 2 := by
      linarith [show (u0 + A) * (u0 - A) = u0 ^ 2 - A ^ 2 by ring]
    have hquot_eq : u0 + A = ε ^ 2 / (u0 - A) := eq_div_of_mul_eq hu0_sub_pos.ne' hprod
    rw [Real.log_div hu0_pos.ne' hu0A_pos.ne', hquot_eq,
      Real.log_div (sq_pos_of_pos hε).ne' hu0_sub_pos.ne', Real.log_pow]
    push_cast
    ring
  · have hu0 : Tendsto (fun ε : ℝ ↦ Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 A) := by
      simpa [abs_of_pos hApos] using tendsto_sqrt_at_zero A
    have hsum : Tendsto (fun ε : ℝ ↦ Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A)
        (𝓝[>] 0) (𝓝 (2 * A)) := by
      convert hu0.add tendsto_const_nhds using 1
      ring
    have hquot : Tendsto (fun ε : ℝ ↦
        Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) / (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A))
        (𝓝[>] 0) (𝓝 (A / (2 * A))) :=
      hu0.div hsum (by linarith)
    have hq_ne : A / (2 * A) ≠ 0 := div_ne_zero hApos.ne' (by linarith)
    have hlog : Tendsto (fun ε : ℝ ↦
        Real.log (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) / (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A)))
        (𝓝[>] 0) (𝓝 (Real.log (A / (2 * A)))) :=
      (Real.continuousAt_log hq_ne).tendsto.comp hquot
    have hp : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_pow 2).continuousAt (x := (0 : ℝ)))
    simpa using hp.mul hlog

private lemma tendsto_eps_sq_mul_antiderivB_upper {A S : ℝ} (hA : A ≠ 0) (hS : 0 < S) :
    Tendsto (fun ε : ℝ ↦ ε ^ 2 * antiderivB A ε S) (𝓝[>] 0) (𝓝 0) := by
  set R := Real.sqrt (S ^ 2 + A ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRA_pos : 0 < R + A := by
    have h1 : |A| < R := by
      rw [← Real.sqrt_sq (abs_nonneg A)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [sq_abs]; nlinarith)
    linarith [neg_abs_le A]
  have huS : Tendsto (fun ε : ℝ ↦ Real.sqrt (S ^ 2 + A ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 R) := by
    have h1 : Tendsto (fun ε : ℝ ↦ Real.sqrt (S ^ 2 + A ^ 2 + ε ^ 2)) (𝓝 0)
        (𝓝 (Real.sqrt (S ^ 2 + A ^ 2 + 0 ^ 2))) :=
      ((continuous_const.add (continuous_pow 2)).sqrt).continuousAt
    simpa [R] using h1.mono_left nhdsWithin_le_nhds
  have huSA : Tendsto (fun ε : ℝ ↦ Real.sqrt (S ^ 2 + A ^ 2 + ε ^ 2) + A)
      (𝓝[>] 0) (𝓝 (R + A)) := huS.add tendsto_const_nhds
  have hcont : Tendsto (fun ε : ℝ ↦ antiderivB A ε S) (𝓝[>] 0)
      (𝓝 ((2 / A ^ 2) * Real.log (R / (R + A)) + 2 / (A * (R + A)))) := by
    unfold antiderivB
    refine ((tendsto_const_nhds.mul ((Real.continuousAt_log
      (div_ne_zero hR_pos.ne' hRA_pos.ne')).tendsto.comp
      (huS.div huSA hRA_pos.ne')))).add ?_
    exact tendsto_const_nhds.div (tendsto_const_nhds.mul huSA) (mul_ne_zero hA hRA_pos.ne')
  have hp : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_pow 2).continuousAt (x := (0 : ℝ)))
  simpa using hp.mul hcont

private lemma tendsto_eps_sq_mul_antiderivC_upper {A S : ℝ} (hA : A ≠ 0) (hS : 0 < S) :
    Tendsto (fun ε : ℝ ↦ ε ^ 2 * antiderivC A ε S) (𝓝[>] 0) (𝓝 0) := by
  set R := Real.sqrt (S ^ 2 + A ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRA_pos : 0 < R + A := by
    have h1 : |A| < R := by
      rw [← Real.sqrt_sq (abs_nonneg A)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [sq_abs]; nlinarith)
    linarith [neg_abs_le A]
  have huS : Tendsto (fun ε : ℝ ↦ Real.sqrt (S ^ 2 + A ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 R) := by
    have h1 : Tendsto (fun ε : ℝ ↦ Real.sqrt (S ^ 2 + A ^ 2 + ε ^ 2)) (𝓝 0)
        (𝓝 (Real.sqrt (S ^ 2 + A ^ 2 + 0 ^ 2))) :=
      ((continuous_const.add (continuous_pow 2)).sqrt).continuousAt
    simpa [R] using h1.mono_left nhdsWithin_le_nhds
  have huSA : Tendsto (fun ε : ℝ ↦ Real.sqrt (S ^ 2 + A ^ 2 + ε ^ 2) + A)
      (𝓝[>] 0) (𝓝 (R + A)) := huS.add tendsto_const_nhds
  have hcont : Tendsto (fun ε : ℝ ↦ antiderivC A ε S) (𝓝[>] 0)
      (𝓝 (-(1 / A) * (1 / R + 1 / (R + A)) - (2 / A ^ 2) * Real.log (R / (R + A)))) := by
    unfold antiderivC
    refine ((tendsto_const_nhds.mul ((tendsto_const_nhds.div huS hR_pos.ne').add
      (tendsto_const_nhds.div huSA hRA_pos.ne')))).sub ?_
    exact tendsto_const_nhds.mul ((Real.continuousAt_log
      (div_ne_zero hR_pos.ne' hRA_pos.ne')).tendsto.comp (huS.div huSA hRA_pos.ne'))
  have hp : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_pow 2).continuousAt (x := (0 : ℝ)))
  simpa using hp.mul hcont

/-- Appendix Eqs. `(A5)`–`(A9)` for `n = 0`. -/
theorem tendsto_eps_sq_integral_radialRegB_zero {A S : ℝ} (hA : A ≠ 0) (hS : 0 < S) :
    Tendsto (fun ε : ℝ ↦ ε ^ 2 * ∫ s in (0 : ℝ)..S, s * radialRegB A ε s)
      (𝓝[>] 0) (𝓝 (2 * (1 - Real.sign A))) := by
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε ^ 2 * ∫ s in (0 : ℝ)..S, s * radialRegB A ε s =
        ε ^ 2 * antiderivB A ε S -
          (2 / A ^ 2) * (ε ^ 2 * Real.log (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) /
            (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A))) -
          2 * ε ^ 2 / (A * (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hint : IntervalIntegrable (fun s ↦ s * radialRegB A ε s) volume 0 S :=
      (continuous_id.mul (continuous_radialRegB hε.ne')).intervalIntegrable 0 S
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_antiderivB hA hε.ne' s) hint]
    unfold antiderivB
    ring
  rw [tendsto_congr' heq]
  have hlog := (tendsto_eps_sq_mul_log_u0_div_u0_add hA).const_mul (2 / A ^ 2)
  rw [mul_zero] at hlog
  rcases lt_or_gt_of_ne hA with hAneg | hApos
  · have hsign : 2 * (1 - Real.sign A) = 4 := by
      rw [Real.sign_of_neg hAneg]
      norm_num
    rw [hsign]
    have hu0 : Tendsto (fun ε : ℝ ↦ Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 (-A)) := by
      simpa [abs_of_neg hAneg] using tendsto_sqrt_at_zero A
    have hlast : Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2 / (A * (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A)))
        (𝓝[>] 0) (𝓝 (-4)) := by
      have hlim : Tendsto (fun ε : ℝ ↦ 2 * (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) - A) / A)
          (𝓝[>] 0) (𝓝 (-4)) := by
        have h1 : Tendsto (fun ε : ℝ ↦ 2 * (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) - A) / A)
            (𝓝[>] 0) (𝓝 (2 * (-A - A) / A)) :=
          ((hu0.sub tendsto_const_nhds).const_mul 2).div_const A
        convert h1 using 2
        field_simp
        ring
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      set u0 := Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)
      have hu0_sub : u0 - A ≠ 0 := by
        have := sqrt_rad_pos (A := A) hε.ne' 0
        linarith
      have hu0A : u0 + A ≠ 0 := by linarith [add_sqrt_rad_pos (A := A) hε.ne' 0]
      have hu0_sq : u0 ^ 2 = A ^ 2 + ε ^ 2 := by
        have := Real.sq_sqrt (rad_pos (A := A) hε.ne' 0).le
        linarith
      have hprod : (u0 + A) * (u0 - A) = ε ^ 2 := by
        linarith [show (u0 + A) * (u0 - A) = u0 ^ 2 - A ^ 2 by ring]
      rw [← hprod]
      field_simp
    convert ((tendsto_eps_sq_mul_antiderivB_upper hA hS).sub hlog).sub hlast using 1
    norm_num
  · have hsign : 2 * (1 - Real.sign A) = 0 := by
      rw [Real.sign_of_pos hApos]
      norm_num
    rw [hsign]
    have hu0 : Tendsto (fun ε : ℝ ↦ Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 A) := by
      simpa [abs_of_pos hApos] using tendsto_sqrt_at_zero A
    have hlast : Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2 / (A * (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A)))
        (𝓝[>] 0) (𝓝 0) := by
      have hden : Tendsto (fun ε : ℝ ↦ A * (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A))
          (𝓝[>] 0) (𝓝 (A * (A + A))) :=
        (hu0.add (tendsto_const_nhds (x := A))).const_mul A
      have hnum : Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          ((continuous_pow 2).continuousAt (x := (0 : ℝ)))).const_mul 2
      have hdiv := hnum.div hden (mul_ne_zero hA (by linarith))
      rwa [zero_div] at hdiv
    convert ((tendsto_eps_sq_mul_antiderivB_upper hA hS).sub hlog).sub hlast using 1
    norm_num

/-- Appendix Eq. `(A10)` for `n = 0`. -/
theorem tendsto_eps_sq_integral_radialRegC_zero {A S : ℝ} (hA : A ≠ 0) (hS : 0 < S) :
    Tendsto (fun ε : ℝ ↦ ε ^ 2 * ∫ s in (0 : ℝ)..S, s * radialRegC A ε s)
      (𝓝[>] 0) (𝓝 (-(1 - Real.sign A))) := by
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε ^ 2 * ∫ s in (0 : ℝ)..S, s * radialRegC A ε s =
        ε ^ 2 * antiderivC A ε S +
          ε ^ 2 / (A * Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)) +
          ε ^ 2 / (A * (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A)) +
          (2 / A ^ 2) * (ε ^ 2 * Real.log (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) /
            (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A))) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hint : IntervalIntegrable (fun s ↦ s * radialRegC A ε s) volume 0 S :=
      (continuous_id.mul (continuous_radialRegC hε.ne')).intervalIntegrable 0 S
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_antiderivC hA hε.ne' s) hint]
    unfold antiderivC
    dsimp only
    have hu0 : Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) ≠ 0 := (sqrt_rad_pos (A := A) hε.ne' 0).ne'
    have hu0A : Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A ≠ 0 := by
      linarith [add_sqrt_rad_pos (A := A) hε.ne' 0]
    field_simp
    ring
  rw [tendsto_congr' heq]
  have hlog := (tendsto_eps_sq_mul_log_u0_div_u0_add hA).const_mul (2 / A ^ 2)
  rw [mul_zero] at hlog
  have hnum : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_pow 2).continuousAt (x := (0 : ℝ)))
  rcases lt_or_gt_of_ne hA with hAneg | hApos
  · have hsign : -(1 - Real.sign A) = -2 := by
      rw [Real.sign_of_neg hAneg]
      norm_num
    rw [hsign]
    have hu0 : Tendsto (fun ε : ℝ ↦ Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 (-A)) := by
      simpa [abs_of_neg hAneg] using tendsto_sqrt_at_zero A
    have hterm1 : Tendsto (fun ε : ℝ ↦ ε ^ 2 / (A * Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)))
        (𝓝[>] 0) (𝓝 0) := by
      have hdiv := hnum.div (hu0.const_mul A) (mul_ne_zero hA (by linarith))
      rwa [zero_div] at hdiv
    have hterm2 : Tendsto (fun ε : ℝ ↦ ε ^ 2 / (A * (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A)))
        (𝓝[>] 0) (𝓝 (-2)) := by
      have hlim : Tendsto (fun ε : ℝ ↦ (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) - A) / A)
          (𝓝[>] 0) (𝓝 (-2)) := by
        have h1 : Tendsto (fun ε : ℝ ↦ (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) - A) / A)
            (𝓝[>] 0) (𝓝 ((-A - A) / A)) :=
          (hu0.sub tendsto_const_nhds).div_const A
        convert h1 using 2
        field_simp
        ring
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      set u0 := Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)
      have hu0_sub : u0 - A ≠ 0 := by
        have := sqrt_rad_pos (A := A) hε.ne' 0
        linarith
      have hu0A : u0 + A ≠ 0 := by linarith [add_sqrt_rad_pos (A := A) hε.ne' 0]
      have hu0_sq : u0 ^ 2 = A ^ 2 + ε ^ 2 := by
        have := Real.sq_sqrt (rad_pos (A := A) hε.ne' 0).le
        linarith
      have hprod : (u0 + A) * (u0 - A) = ε ^ 2 := by
        linarith [show (u0 + A) * (u0 - A) = u0 ^ 2 - A ^ 2 by ring]
      rw [← hprod]
      field_simp
    convert (((tendsto_eps_sq_mul_antiderivC_upper hA hS).add hterm1).add hterm2).add hlog using 1
    norm_num
  · have hsign : -(1 - Real.sign A) = 0 := by
      rw [Real.sign_of_pos hApos]
      norm_num
    rw [hsign]
    have hu0 : Tendsto (fun ε : ℝ ↦ Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 A) := by
      simpa [abs_of_pos hApos] using tendsto_sqrt_at_zero A
    have hterm1 : Tendsto (fun ε : ℝ ↦ ε ^ 2 / (A * Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)))
        (𝓝[>] 0) (𝓝 0) := by
      have hdiv := hnum.div (hu0.const_mul A) (mul_ne_zero hA hApos.ne')
      rwa [zero_div] at hdiv
    have hterm2 : Tendsto (fun ε : ℝ ↦ ε ^ 2 / (A * (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A)))
        (𝓝[>] 0) (𝓝 0) := by
      have hdiv := hnum.div ((hu0.add (tendsto_const_nhds (x := A))).const_mul A)
        (mul_ne_zero hA (by linarith))
      rwa [zero_div] at hdiv
    convert (((tendsto_eps_sq_mul_antiderivC_upper hA hS).add hterm1).add hterm2).add hlog using 1
    norm_num

/-! ### Higher-moment `n ≥ 1` vanishing limits for `radialRegB` and `radialRegC` -/

private def majorantAntiderivB (A ε s : ℝ) : ℝ :=
  -(4 * Real.sqrt (2 / |A|)) / Real.sqrt (Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2) + A)

private lemma hasDerivAt_majorantAntiderivB {A ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    HasDerivAt (majorantAntiderivB A ε)
      ((2 * Real.sqrt (2 / |A|)) * s /
        (Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2) *
          (Real.sqrt (Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2) + A)) ^ 3)) s := by
  set u := Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)
  have hu_deriv : HasDerivAt (fun x ↦ Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2)) (s / u) s :=
    hasDerivAt_sqrt_rad hε s
  have huA_pos : 0 < u + A := by linarith [add_sqrt_rad_pos (A := A) hε s]
  have hsqrt : HasDerivAt (fun x ↦ Real.sqrt (Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2) + A))
      ((s / u) / (2 * Real.sqrt (u + A))) s :=
    (hu_deriv.add_const A).sqrt huA_pos.ne'
  have hinv : HasDerivAt (fun x ↦ -(4 * Real.sqrt (2 / |A|)) /
        Real.sqrt (Real.sqrt (x ^ 2 + A ^ 2 + ε ^ 2) + A))
      ((0 * Real.sqrt (u + A) -
          (-(4 * Real.sqrt (2 / |A|))) * ((s / u) / (2 * Real.sqrt (u + A)))) /
        (Real.sqrt (u + A)) ^ 2) s :=
    (hasDerivAt_const s (-(4 * Real.sqrt (2 / |A|)))).div hsqrt
      (Real.sqrt_pos.mpr huA_pos).ne'
  have hderiv_eq : ((0 * Real.sqrt (u + A) -
      (-(4 * Real.sqrt (2 / |A|))) * ((s / u) / (2 * Real.sqrt (u + A)))) /
      (Real.sqrt (u + A)) ^ 2) =
      (2 * Real.sqrt (2 / |A|)) * s / (u * (Real.sqrt (u + A)) ^ 3) := by
    have hu_ne : u ≠ 0 := (sqrt_rad_pos (A := A) hε s).ne'
    have hsq_ne : Real.sqrt (u + A) ≠ 0 := (Real.sqrt_pos.mpr huA_pos).ne'
    field_simp
    ring
  rw [← hderiv_eq]
  exact hinv.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [majorantAntiderivB])

private lemma s_sq_mul_radialRegB_le_majorant {A ε : ℝ} (hA : A ≠ 0) (hε : ε ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) :
    s ^ 2 * radialRegB A ε s ≤
      (2 * Real.sqrt (2 / |A|)) * s /
        (Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2) *
          (Real.sqrt (Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2) + A)) ^ 3) := by
  set u := Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)
  have hu_pos : 0 < u := sqrt_rad_pos hε s
  have huA_pos : 0 < u + A := by linarith [add_sqrt_rad_pos (A := A) hε s]
  have hu2 : s ^ 2 + A ^ 2 + ε ^ 2 = u ^ 2 :=
    (Real.sq_sqrt (rad_pos (A := A) hε s).le).symm
  have hAbs : 0 < |A| := abs_pos.mpr hA
  have hAu : |A| ≤ u := (abs_lt_sqrt_rad hε s).le
  have hs_sq_le : s ^ 2 ≤ (2 / |A|) * u ^ 2 * (u + A) := by
    have h1 : s ^ 2 ≤ u ^ 2 - A ^ 2 := by linarith [sq_pos_of_ne_zero hε]
    have h2 : u ^ 2 - A ^ 2 = (u - A) * (u + A) := by ring
    have h3 : u - A ≤ 2 * u := by linarith [neg_abs_le A]
    have h4 : 2 * u ≤ (2 / |A|) * u ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hAbs]
      nlinarith
    nlinarith
  have hs_le : s ≤ Real.sqrt (2 / |A|) * u * Real.sqrt (u + A) := by
    rw [← Real.sqrt_sq hs]
    have hrhs : Real.sqrt (2 / |A|) * u * Real.sqrt (u + A) =
        Real.sqrt ((2 / |A|) * u ^ 2 * (u + A)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hu_pos.le]
    rw [hrhs]
    exact Real.sqrt_le_sqrt hs_sq_le
  rw [radialRegB_def, hu2, Real.sqrt_sq hu_pos.le]
  have hsq_pos : 0 < Real.sqrt (u + A) := Real.sqrt_pos.mpr huA_pos
  have hsq_sq : Real.sqrt (u + A) ^ 2 = u + A := Real.sq_sqrt huA_pos.le
  have hden1 : 0 < u ^ 2 * (A + u) ^ 2 :=
    mul_pos (sq_pos_of_pos hu_pos) (sq_pos_of_pos (by linarith))
  have hnum_le : s ^ 2 * 2 ≤
      (Real.sqrt (2 / |A|) * u * Real.sqrt (u + A)) * s * 2 := by
    nlinarith
  calc s ^ 2 * (2 / (u ^ 2 * (A + u) ^ 2))
      = (s ^ 2 * 2) / (u ^ 2 * (A + u) ^ 2) := by ring
    _ ≤ ((Real.sqrt (2 / |A|) * u * Real.sqrt (u + A)) * s * 2) / (u ^ 2 * (A + u) ^ 2) :=
        div_le_div_of_nonneg_right hnum_le hden1.le
    _ = (2 * Real.sqrt (2 / |A|)) * s / (u * (Real.sqrt (u + A)) ^ 3) := by
        have hAu_eq : A + u = Real.sqrt (u + A) ^ 2 := by linarith
        rw [hAu_eq]
        have hu_ne : u ≠ 0 := hu_pos.ne'
        have hsq_ne : Real.sqrt (u + A) ≠ 0 := hsq_pos.ne'
        field_simp

private lemma tendsto_eps_sq_integral_radialRegB_one {A S : ℝ} (hA : A ≠ 0) (hS : 0 < S) :
    Tendsto (fun ε : ℝ ↦ ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s)
      (𝓝[>] 0) (𝓝 0) := by
  set C := 4 * Real.sqrt (2 / |A|)
  have hC_nonneg : 0 ≤ C := by positivity
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s ∧
      ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s ≤
        C * (ε ^ 2 / Real.sqrt (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h_int1 : IntervalIntegrable (fun s ↦ s ^ 2 * radialRegB A ε s) volume 0 S :=
      ((continuous_pow 2).mul (continuous_radialRegB hε.ne')).intervalIntegrable 0 S
    have h_int2 : IntervalIntegrable
        (fun s ↦ (2 * Real.sqrt (2 / |A|)) * s /
          (Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2) *
            (Real.sqrt (Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2) + A)) ^ 3)) volume 0 S := by
      refine Continuous.intervalIntegrable ?_ 0 S
      refine (continuous_const.mul continuous_id).div (Continuous.mul ?_ ?_) (fun s ↦ ?_)
      · exact (by fun_prop : Continuous fun s ↦ s ^ 2 + A ^ 2 + ε ^ 2).sqrt
      · exact (((by fun_prop : Continuous fun s ↦ s ^ 2 + A ^ 2 + ε ^ 2).sqrt.add
          continuous_const).sqrt).pow 3
      · exact mul_ne_zero (sqrt_rad_pos hε.ne' s).ne'
          (pow_ne_zero 3 (Real.sqrt_pos.mpr
            (by linarith [add_sqrt_rad_pos (A := A) hε.ne' s])).ne')
    refine ⟨mul_nonneg (sq_nonneg ε) (intervalIntegral.integral_nonneg hS.le
      (fun s _ ↦ mul_nonneg (sq_nonneg s) (radialRegB_nonneg hε.ne' s))), ?_⟩
    have hmono := intervalIntegral.integral_mono_on hS.le h_int1 h_int2
      (fun s hs ↦ s_sq_mul_radialRegB_le_majorant hA hε.ne' hs.1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_majorantAntiderivB hε.ne' s) h_int2] at hmono
    unfold majorantAntiderivB at hmono
    have hS_term : 0 ≤ C / Real.sqrt (Real.sqrt (S ^ 2 + A ^ 2 + ε ^ 2) + A) :=
      div_nonneg hC_nonneg (Real.sqrt_nonneg _)
    have hle2 : ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s ≤
        C / Real.sqrt (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A) := by
      have hsub_eq : -(4 * Real.sqrt (2 / |A|)) /
            Real.sqrt (Real.sqrt (S ^ 2 + A ^ 2 + ε ^ 2) + A) -
          -(4 * Real.sqrt (2 / |A|)) /
            Real.sqrt (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A) =
          C / Real.sqrt (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A) -
          C / Real.sqrt (Real.sqrt (S ^ 2 + A ^ 2 + ε ^ 2) + A) := by
        simp only [C]
        ring
      linarith
    calc ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s
        ≤ ε ^ 2 * (C / Real.sqrt (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A)) :=
          mul_le_mul_of_nonneg_left hle2 (sq_nonneg ε)
      _ = C * (ε ^ 2 / Real.sqrt (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A)) := by ring
  have hupper : Tendsto (fun ε : ℝ ↦
      C * (ε ^ 2 / Real.sqrt (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A))) (𝓝[>] 0) (𝓝 0) := by
    suffices h : Tendsto (fun ε : ℝ ↦
        ε ^ 2 / Real.sqrt (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A)) (𝓝[>] 0) (𝓝 0) by
      simpa using h.const_mul C
    rcases lt_or_gt_of_ne hA with hAneg | hApos
    · have hu0 : Tendsto (fun ε : ℝ ↦ Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 (-A)) := by
        simpa [abs_of_neg hAneg] using tendsto_sqrt_at_zero A
      have hsub : Tendsto (fun ε : ℝ ↦ Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) - A)
          (𝓝[>] 0) (𝓝 (-2 * A)) := by
        convert hu0.sub tendsto_const_nhds using 1
        ring
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have hprod_lim : Tendsto (fun ε : ℝ ↦
          ε * Real.sqrt (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) - A)) (𝓝[>] 0) (𝓝 0) := by
        simpa using hid.mul (hsub.sqrt)
      refine hprod_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      set u0 := Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)
      have hu0_sub_pos : 0 < u0 - A := by
        have := sqrt_rad_pos (A := A) hε.ne' 0
        linarith
      have hu0_sq : u0 ^ 2 = A ^ 2 + ε ^ 2 := by
        have := Real.sq_sqrt (rad_pos (A := A) hε.ne' 0).le
        linarith
      have hprod : (u0 + A) * (u0 - A) = ε ^ 2 := by
        linarith [show (u0 + A) * (u0 - A) = u0 ^ 2 - A ^ 2 by ring]
      have hquot : u0 + A = ε ^ 2 / (u0 - A) := eq_div_of_mul_eq hu0_sub_pos.ne' hprod
      rw [hquot, Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε.le]
      have hsq_ne : Real.sqrt (u0 - A) ≠ 0 := (Real.sqrt_pos.mpr hu0_sub_pos).ne'
      field_simp
    · have hu0 : Tendsto (fun ε : ℝ ↦ Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 A) := by
        simpa [abs_of_pos hApos] using tendsto_sqrt_at_zero A
      have hden : Tendsto (fun ε : ℝ ↦ Real.sqrt (Real.sqrt (0 ^ 2 + A ^ 2 + ε ^ 2) + A))
          (𝓝[>] 0) (𝓝 (Real.sqrt (A + A))) :=
        (hu0.add (tendsto_const_nhds (x := A))).sqrt
      have hnum : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_nhdsWithin_of_tendsto_nhds
          ((continuous_pow 2).continuousAt (x := (0 : ℝ)))
      have hdiv := hnum.div hden (Real.sqrt_pos.mpr (by linarith)).ne'
      rwa [zero_div] at hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Appendix Eqs. `(A5)`–`(A9)` for `1 ≤ n`. -/
theorem tendsto_eps_sq_integral_radialRegB_succ {A S : ℝ} (hA : A ≠ 0) (hS : 0 < S)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun ε : ℝ ↦ ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ (n + 1) * radialRegB A ε s)
      (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ (n + 1) * radialRegB A ε s ∧
      ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ (n + 1) * radialRegB A ε s ≤
        S ^ (n - 1) * (ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h_int1 : IntervalIntegrable (fun s ↦ s ^ (n + 1) * radialRegB A ε s) volume 0 S :=
      ((continuous_pow (n + 1)).mul (continuous_radialRegB hε.ne')).intervalIntegrable 0 S
    have h_int2 : IntervalIntegrable
        (fun s ↦ S ^ (n - 1) * (s ^ 2 * radialRegB A ε s)) volume 0 S :=
      (continuous_const.mul ((continuous_pow 2).mul
        (continuous_radialRegB hε.ne'))).intervalIntegrable 0 S
    refine ⟨mul_nonneg (sq_nonneg ε) (intervalIntegral.integral_nonneg hS.le
      (fun s hs ↦ mul_nonneg (pow_nonneg hs.1 _) (radialRegB_nonneg hε.ne' s))), ?_⟩
    have hmono := intervalIntegral.integral_mono_on hS.le h_int1 h_int2 (fun s hs ↦ ?_)
    · rw [intervalIntegral.integral_const_mul] at hmono
      calc ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ (n + 1) * radialRegB A ε s
          ≤ ε ^ 2 * (S ^ (n - 1) * ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s) :=
            mul_le_mul_of_nonneg_left hmono (sq_nonneg ε)
        _ = S ^ (n - 1) * (ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s) := by ring
    · have hexp : n + 1 = 2 + (n - 1) := by omega
      have hpow : s ^ (n + 1) ≤ S ^ (n - 1) * s ^ 2 := by
        rw [hexp, pow_add, mul_comm (S ^ (n - 1))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 _) (sq_nonneg s)
      calc s ^ (n + 1) * radialRegB A ε s
          ≤ (S ^ (n - 1) * s ^ 2) * radialRegB A ε s :=
            mul_le_mul_of_nonneg_right hpow (radialRegB_nonneg hε.ne' s)
        _ = S ^ (n - 1) * (s ^ 2 * radialRegB A ε s) := by ring
  have hupper : Tendsto (fun ε : ℝ ↦
      S ^ (n - 1) * (ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_eps_sq_integral_radialRegB_one hA hS).const_mul (S ^ (n - 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Appendix Eq. `(A10)` for `1 ≤ n`. -/
theorem tendsto_eps_sq_integral_radialRegC_succ {A S : ℝ} (hA : A ≠ 0) (hS : 0 < S)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun ε : ℝ ↦ ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ (n + 1) * radialRegC A ε s)
      (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ ‖ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ (n + 1) * radialRegC A ε s‖ ∧
      ‖ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ (n + 1) * radialRegC A ε s‖ ≤
        (1 / 2) * (ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ (n + 1) * radialRegB A ε s) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ⟨norm_nonneg _, ?_⟩
    have h_int : IntervalIntegrable
        (fun s ↦ (1 / 2) * (s ^ (n + 1) * radialRegB A ε s)) volume 0 S :=
      (continuous_const.mul ((continuous_pow (n + 1)).mul
        (continuous_radialRegB hε.ne'))).intervalIntegrable 0 S
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun s ↦ s ^ (n + 1) * radialRegC A ε s) hS.le
      (ae_of_all volume fun s hs ↦ ?_) h_int
    · rw [intervalIntegral.integral_const_mul] at hnorm
      rw [norm_mul, Real.norm_eq_abs, abs_sq]
      calc ε ^ 2 * ‖∫ s in (0 : ℝ)..S, s ^ (n + 1) * radialRegC A ε s‖
          ≤ ε ^ 2 * ((1 / 2) * ∫ s in (0 : ℝ)..S, s ^ (n + 1) * radialRegB A ε s) :=
            mul_le_mul_of_nonneg_left hnorm (sq_nonneg ε)
        _ = (1 / 2) * (ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ (n + 1) * radialRegB A ε s) := by ring
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs.1.le _)]
      calc s ^ (n + 1) * |radialRegC A ε s|
          ≤ s ^ (n + 1) * ((1 / 2) * radialRegB A ε s) :=
            mul_le_mul_of_nonneg_left (abs_radialRegC_le_half_radialRegB hε.ne' s)
              (pow_nonneg hs.1.le _)
        _ = (1 / 2) * (s ^ (n + 1) * radialRegB A ε s) := by ring
  have hupper : Tendsto (fun ε : ℝ ↦
      (1 / 2 : ℝ) * (ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ (n + 1) * radialRegB A ε s))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_eps_sq_integral_radialRegB_succ hA hS hn).const_mul (1 / 2 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-! ### Section 2 Eq. (19) and Appendix Eq. `(A12)` -/

private lemma integral_Ioi_eq_intervalIntegral_of_continuous {g : ℝ → ℝ} (hg : Continuous g)
    {S : ℝ} (hS : 0 < S) (hzero : ∀ s, S < s → g s = 0) :
    ∫ s in Ioi (0 : ℝ), g s = ∫ s in (0 : ℝ)..S, g s := by
  have hIoc : IntegrableOn g (Ioc 0 S) volume := hg.integrableOn_Ioc
  have hIoi : IntegrableOn g (Ioi S) volume :=
    integrableOn_zero.congr_fun (fun s hs ↦ (hzero s hs).symm) measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi hS.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc hIoi,
    intervalIntegral.integral_of_le hS.le]
  have h0 : ∫ s in Ioi S, g s = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun s hs ↦ hzero s hs)
  linarith

private lemma tendsto_classical_source_intervalIntegral {a b z S : ℝ} (hA : a * (z - b) ≠ 0)
    (hS : 0 < S) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun ε : ℝ ↦
        ∫ s in (0 : ℝ)..S,
          (1 - a ^ 2) * (a * (z - b)) * s * f s /
            (s ^ 2 + (a * (z - b)) ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2))
      (𝓝[>] 0)
      (𝓝 (a * (1 - a ^ 2) * (z - b) *
        ∫ s in (0 : ℝ)..S, s * f s / (s ^ 2 + a ^ 2 * (z - b) ^ 2) ^ ((3 : ℝ) / 2))) := by
  set A := a * (z - b)
  have hA2_pos : 0 < A ^ 2 := sq_pos_of_ne_zero hA
  let bound : ℝ → ℝ := fun s ↦ |(1 - a ^ 2) * A * s * f s| / (s ^ 2 + A ^ 2) ^ ((3 : ℝ) / 2)
  have hbound_cont : Continuous bound := by
    refine ((continuous_const.mul continuous_id).mul hf).abs.div ?_ (fun s ↦ ?_)
    · exact ((by fun_prop : Continuous fun s ↦ s ^ 2 + A ^ 2).rpow_const
        (fun s ↦ Or.inl (by positivity))).congr (fun s ↦ rfl)
    · exact (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hdom : Tendsto (fun ε : ℝ ↦
      ∫ s in Ioc 0 S,
        (1 - a ^ 2) * A * s * f s / (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2))
      (𝓝[>] 0)
      (𝓝 (∫ s in Ioc 0 S, (1 - a ^ 2) * A * s * f s / (s ^ 2 + A ^ 2) ^ ((3 : ℝ) / 2))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
      hbound_cont.integrableOn_Ioc ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine Continuous.aestronglyMeasurable ?_
      refine ((continuous_const.mul continuous_id).mul hf).div ?_ (fun s ↦ ?_)
      · exact ((by fun_prop : Continuous fun s ↦ s ^ 2 + A ^ 2 + ε ^ 2).rpow_const
          (fun s ↦ Or.inl (rad_pos hε.ne' s).ne')).congr (fun s ↦ rfl)
      · exact (Real.rpow_pos_of_pos (rad_pos hε.ne' s) _).ne'
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine ae_of_all _ fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos (rad_pos hε.ne' s) _)]
      refine div_le_div_of_nonneg_left (abs_nonneg _)
        (Real.rpow_pos_of_pos (by positivity) _) ?_
      exact Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg ε]) (by norm_num)
    · refine ae_of_all _ fun s ↦ ?_
      have hcont_eps : Continuous fun ε : ℝ ↦
          (1 - a ^ 2) * A * s * f s / (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := by
        refine continuous_const.div ?_ (fun ε ↦ ?_)
        · exact ((by fun_prop : Continuous fun ε : ℝ ↦ s ^ 2 + A ^ 2 + ε ^ 2).rpow_const
            (fun ε ↦ Or.inl (by positivity))).congr (fun ε ↦ rfl)
        · exact (Real.rpow_pos_of_pos (by positivity) _).ne'
      have h0 := hcont_eps.continuousAt (x := (0 : ℝ))
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_eq : (∫ s in Ioc 0 S,
        (1 - a ^ 2) * A * s * f s / (s ^ 2 + A ^ 2) ^ ((3 : ℝ) / 2)) =
      a * (1 - a ^ 2) * (z - b) *
        ∫ s in (0 : ℝ)..S, s * f s / (s ^ 2 + a ^ 2 * (z - b) ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [← intervalIntegral.integral_of_le hS.le, ← intervalIntegral.integral_const_mul]
    congr 1 with s
    have hAsq : A ^ 2 = a ^ 2 * (z - b) ^ 2 := by simp [A]; ring
    rw [hAsq]
    simp only [A]
    ring
  rw [← hlim_eq]
  refine hdom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  rw [intervalIntegral.integral_of_le hS.le]

/-- Section 2 Eq. (19) and Appendix Eq. `(A12)`: for any `C¹` compactly
supported function `f : ℝ → ℝ` and `a * (z - b) ≠ 0`,
`lim_{ε → 0⁺} ∫₀^∞ s f(s) Δ ln[a(z - b) + √(s² + a²(z - b)² + ε²)] ds` equals
`a(1 - a²)(z - b) ∫₀^∞ s f(s) / [s² + a²(z - b)²]^{3/2} ds + [1 - sgn(a(z - b))] f(0)`. -/
theorem tendsto_radial_integral_laplacian_logArsinhKernelReg
    {a b z : ℝ} (hA : a * (z - b) ≠ 0) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) :
    Tendsto (fun ε : ℝ ↦ ∫ s in Ioi (0 : ℝ), s * f s * radialLaplacianLogReg a b ε z s)
      (𝓝[>] 0)
      (𝓝 ((a * (1 - a ^ 2) * (z - b) *
            ∫ s in Ioi (0 : ℝ), s * f s / (s ^ 2 + a ^ 2 * (z - b) ^ 2) ^ ((3 : ℝ) / 2)) +
          (1 - Real.sign (a * (z - b))) * f 0)) := by
  set A := a * (z - b)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hsupp.isCompact.isBounded
  set S := max R 1
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hf_zero : ∀ s : ℝ, S < s → f s = 0 := by
    intro s hs
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hnorm := hR s hmem
    rw [Real.norm_eq_abs, abs_of_pos (lt_trans hS hs)] at hnorm
    linarith [le_max_left R 1]
  have hf_cont : Continuous f := hf.continuous
  have h_rhs_int : ∫ s in Ioi (0 : ℝ), s * f s / (s ^ 2 + a ^ 2 * (z - b) ^ 2) ^ ((3 : ℝ) / 2) =
      ∫ s in (0 : ℝ)..S, s * f s / (s ^ 2 + a ^ 2 * (z - b) ^ 2) ^ ((3 : ℝ) / 2) := by
    refine integral_Ioi_eq_intervalIntegral_of_continuous ?_ hS (fun s hs ↦ by simp [hf_zero s hs])
    refine (continuous_id.mul hf_cont).div ?_ (fun s ↦ ?_)
    · have hA2 : 0 < a ^ 2 * (z - b) ^ 2 := by
        have : 0 < A ^ 2 := sq_pos_of_ne_zero hA
        linarith [show A ^ 2 = a ^ 2 * (z - b) ^ 2 by simp [A]; ring]
      exact ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 + a ^ 2 * (z - b) ^ 2).rpow_const
        (fun s ↦ Or.inl (by positivity))).congr (fun s ↦ rfl)
    · have hA2 : 0 < a ^ 2 * (z - b) ^ 2 := by
        have : 0 < A ^ 2 := sq_pos_of_ne_zero hA
        linarith [show A ^ 2 = a ^ 2 * (z - b) ^ 2 by simp [A]; ring]
      exact (Real.rpow_pos_of_pos (by positivity) _).ne'
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  set M := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hMVT : ∀ s ∈ Icc (0 : ℝ) S, |f s - f 0| ≤ M * s := by
    intro s hs
    have hdiff : ∀ x ∈ Icc (0 : ℝ) S, DifferentiableAt ℝ f x :=
      fun x _ ↦ hf.differentiable one_ne_zero x
    have hbound_d : ∀ x ∈ Icc (0 : ℝ) S, ‖deriv f x‖ ≤ M :=
      fun x hx ↦ (hM₀ x hx).trans (le_max_left M₀ 0)
    have h1 := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_deriv_le hdiff hbound_d
      (left_mem_Icc.mpr hS.le) hs
    rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1] at h1
    exact h1
  have hremB : Tendsto (fun ε : ℝ ↦ ε ^ 2 * ∫ s in (0 : ℝ)..S, s * (f s - f 0) * radialRegB A ε s)
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        0 ≤ ‖ε ^ 2 * ∫ s in (0 : ℝ)..S, s * (f s - f 0) * radialRegB A ε s‖ ∧
        ‖ε ^ 2 * ∫ s in (0 : ℝ)..S, s * (f s - f 0) * radialRegB A ε s‖ ≤
          M * (ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine ⟨norm_nonneg _, ?_⟩
      have h_int : IntervalIntegrable (fun s ↦ M * (s ^ 2 * radialRegB A ε s)) volume 0 S :=
        (continuous_const.mul ((continuous_pow 2).mul
          (continuous_radialRegB hε.ne'))).intervalIntegrable 0 S
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
        (f := fun s ↦ s * (f s - f 0) * radialRegB A ε s) hS.le
        (ae_of_all volume fun s hs ↦ ?_) h_int
      · rw [intervalIntegral.integral_const_mul] at hnorm
        rw [norm_mul, Real.norm_eq_abs, abs_sq]
        calc ε ^ 2 * ‖∫ s in (0 : ℝ)..S, s * (f s - f 0) * radialRegB A ε s‖
            ≤ ε ^ 2 * (M * ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s) :=
              mul_le_mul_of_nonneg_left hnorm (sq_nonneg ε)
          _ = M * (ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s) := by ring
      · have hs_icc : s ∈ Icc (0 : ℝ) S := Ioc_subset_Icc_self hs
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs_icc.1,
          abs_of_nonneg (radialRegB_nonneg hε.ne' s)]
        calc s * |f s - f 0| * radialRegB A ε s
            ≤ s * (M * s) * radialRegB A ε s :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hMVT s hs_icc) hs_icc.1)
                (radialRegB_nonneg hε.ne' s)
          _ = M * (s ^ 2 * radialRegB A ε s) := by ring
    have hupper : Tendsto (fun ε : ℝ ↦
        M * (ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_eps_sq_integral_radialRegB_one hA hS).const_mul M
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  have hremC : Tendsto (fun ε : ℝ ↦ ε ^ 2 * ∫ s in (0 : ℝ)..S, s * (f s - f 0) * radialRegC A ε s)
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        0 ≤ ‖ε ^ 2 * ∫ s in (0 : ℝ)..S, s * (f s - f 0) * radialRegC A ε s‖ ∧
        ‖ε ^ 2 * ∫ s in (0 : ℝ)..S, s * (f s - f 0) * radialRegC A ε s‖ ≤
          (M / 2) * (ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine ⟨norm_nonneg _, ?_⟩
      have h_int : IntervalIntegrable
          (fun s ↦ (M / 2) * (s ^ 2 * radialRegB A ε s)) volume 0 S :=
        (continuous_const.mul ((continuous_pow 2).mul
          (continuous_radialRegB hε.ne'))).intervalIntegrable 0 S
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
        (f := fun s ↦ s * (f s - f 0) * radialRegC A ε s) hS.le
        (ae_of_all volume fun s hs ↦ ?_) h_int
      · rw [intervalIntegral.integral_const_mul] at hnorm
        rw [norm_mul, Real.norm_eq_abs, abs_sq]
        calc ε ^ 2 * ‖∫ s in (0 : ℝ)..S, s * (f s - f 0) * radialRegC A ε s‖
            ≤ ε ^ 2 * ((M / 2) * ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s) :=
              mul_le_mul_of_nonneg_left hnorm (sq_nonneg ε)
          _ = (M / 2) * (ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s) := by ring
      · have hs_icc : s ∈ Icc (0 : ℝ) S := Ioc_subset_Icc_self hs
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs_icc.1]
        calc s * |f s - f 0| * |radialRegC A ε s|
            ≤ s * (M * s) * ((1 / 2) * radialRegB A ε s) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (hMVT s hs_icc) hs_icc.1)
                (abs_radialRegC_le_half_radialRegB hε.ne' s)
                (abs_nonneg _)
                (mul_nonneg hs_icc.1 (mul_nonneg hM_nonneg hs_icc.1))
          _ = (M / 2) * (s ^ 2 * radialRegB A ε s) := by ring
    have hupper : Tendsto (fun ε : ℝ ↦
        (M / 2) * (ε ^ 2 * ∫ s in (0 : ℝ)..S, s ^ 2 * radialRegB A ε s)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_eps_sq_integral_radialRegB_one hA hS).const_mul (M / 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  have hsplit : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∫ s in Ioi (0 : ℝ), s * f s * radialLaplacianLogReg a b ε z s =
        (∫ s in (0 : ℝ)..S,
          (1 - a ^ 2) * A * s * f s / (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)) +
        (f 0 * (ε ^ 2 * ∫ s in (0 : ℝ)..S, s * radialRegB A ε s) +
         f 0 * (ε ^ 2 * ∫ s in (0 : ℝ)..S, s * radialRegC A ε s)) +
        ((ε ^ 2 * ∫ s in (0 : ℝ)..S, s * (f s - f 0) * radialRegB A ε s) +
         (ε ^ 2 * ∫ s in (0 : ℝ)..S, s * (f s - f 0) * radialRegC A ε s)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hlap_cont : Continuous (radialLaplacianLogReg a b ε z) := by
      unfold radialLaplacianLogReg
      dsimp only
      refine Continuous.add ?_ (continuous_const.mul
        ((continuous_radialRegB hε.ne').add (continuous_radialRegC hε.ne')))
      refine continuous_const.div ?_ (fun s ↦ ?_)
      · exact ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 + A ^ 2 + ε ^ 2).rpow_const
          (fun s ↦ Or.inl (rad_pos hε.ne' s).ne')).congr (fun s ↦ rfl)
      · exact (Real.rpow_pos_of_pos (rad_pos hε.ne' s) _).ne'
    have hprod_cont : Continuous fun s : ℝ ↦ s * f s * radialLaplacianLogReg a b ε z s :=
      (continuous_id.mul hf_cont).mul hlap_cont
    rw [integral_Ioi_eq_intervalIntegral_of_continuous hprod_cont hS
      (fun s hs ↦ by simp [hf_zero s hs])]
    have hpt : ∀ s : ℝ, s * f s * radialLaplacianLogReg a b ε z s =
        ((1 - a ^ 2) * A * s * f s / (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) +
          (f 0 * (ε ^ 2 * (s * radialRegB A ε s)) + f 0 * (ε ^ 2 * (s * radialRegC A ε s)))) +
        (ε ^ 2 * (s * (f s - f 0) * radialRegB A ε s) +
          ε ^ 2 * (s * (f s - f 0) * radialRegC A ε s)) := by
      intro s
      rw [radialLaplacianLogReg_def]
      dsimp only [A]
      ring
    simp_rw [hpt]
    have hi1 : IntervalIntegrable
        (fun s ↦ (1 - a ^ 2) * A * s * f s / (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2))
        volume 0 S := by
      refine Continuous.intervalIntegrable ?_ 0 S
      refine ((continuous_const.mul continuous_id).mul hf_cont).div ?_ (fun s ↦ ?_)
      · exact ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 + A ^ 2 + ε ^ 2).rpow_const
          (fun s ↦ Or.inl (rad_pos hε.ne' s).ne')).congr (fun s ↦ rfl)
      · exact (Real.rpow_pos_of_pos (rad_pos hε.ne' s) _).ne'
    have hi2 : IntervalIntegrable
        (fun s ↦ f 0 * (ε ^ 2 * (s * radialRegB A ε s))) volume 0 S :=
      (continuous_const.mul (continuous_const.mul
        (continuous_id.mul (continuous_radialRegB hε.ne')))).intervalIntegrable 0 S
    have hi3 : IntervalIntegrable
        (fun s ↦ f 0 * (ε ^ 2 * (s * radialRegC A ε s))) volume 0 S :=
      (continuous_const.mul (continuous_const.mul
        (continuous_id.mul (continuous_radialRegC hε.ne')))).intervalIntegrable 0 S
    have hi4 : IntervalIntegrable
        (fun s ↦ ε ^ 2 * (s * (f s - f 0) * radialRegB A ε s)) volume 0 S :=
      (continuous_const.mul ((continuous_id.mul (hf_cont.sub continuous_const)).mul
        (continuous_radialRegB hε.ne'))).intervalIntegrable 0 S
    have hi5 : IntervalIntegrable
        (fun s ↦ ε ^ 2 * (s * (f s - f 0) * radialRegC A ε s)) volume 0 S :=
      (continuous_const.mul ((continuous_id.mul (hf_cont.sub continuous_const)).mul
        (continuous_radialRegC hε.ne'))).intervalIntegrable 0 S
    rw [intervalIntegral.integral_add ((hi1.add (hi2.add hi3))) (hi4.add hi5),
      intervalIntegral.integral_add hi1 (hi2.add hi3),
      intervalIntegral.integral_add hi2 hi3,
      intervalIntegral.integral_add hi4 hi5,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [tendsto_congr' hsplit]
  have hB0 := (tendsto_eps_sq_integral_radialRegB_zero hA hS).const_mul (f 0)
  have hC0 := (tendsto_eps_sq_integral_radialRegC_zero hA hS).const_mul (f 0)
  have hlim := ((tendsto_classical_source_intervalIntegral hA hS hf_cont).add
    (hB0.add hC0)).add (hremB.add hremC)
  convert hlim using 2
  rw [h_rhs_int]
  ring

end Papers.arxiv_2509_00282

end
