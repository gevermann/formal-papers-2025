module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Kattel, Abay Zhakenov, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of a one-dimensional
   superconductor", arXiv:2508.19330 (v1), https://arxiv.org/abs/2508.19330. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19330.TBAEquations

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Constant TBA Limits, Regularized Charge Free Energy, and Fredholm Operators

This module formalizes three remaining analytical components of `arXiv:2508.19330`:

1. **Asymptotic constant TBA solutions (`main.tex:166--194, 1035`)**: the high-temperature
   (`etasTinfty`) and zero-temperature (`etasT0`) finite-field constant solutions, their TBA
   recurrence identities, their repaired `x = μ h / (2 T)` boundary condition, and their
   zero-field limits `h → 0` (`etasTinftyZeroField`).
2. **Regularized charge free energy (`main.tex:658--668`)**: divergence of the raw logarithmic
   charge integral together with the exact Casimir / zero-point regularized free energy
   `-(π / 12) * L * T ^ 2` proved from the alternating Dirichlet eta value `π ^ 2 / 12`.
3. **Fredholm fluctuation operators `Q^±` and partition-ratio cancellation
   (`main.tex:198, 745--771`)**: parity reduction of the full-line string-string convolution
   kernel onto even (`Q^+`) and odd (`Q^-`) sectors on `(0, ∞)`, cancellation of the
   impurity-independent Fredholm determinant ratio in `Z / Z₀`, and the boundary-degeneracy
   entropy identity `S_imp = ln g_imp + T ∂_T ln g_imp`.

## Source correspondence

- `main.tex`, Eqs. (5)--(6), lines 166--198, and Sections S.2--S.3
  (`lines 658--668, 745--771, 1035`).
-/

public section

noncomputable section

open Complex Real MeasureTheory Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2508_19330

/-! ### 1. Asymptotic Constant TBA Solutions (`T → ∞`, `T → 0`, and `h → 0`) -/

/-- High-temperature constant TBA solution (`main.tex:186`):
`η_0 = 0`, `η_n = sinh((n + 1) x)^2 / sinh(x)^2 - 1` for `n ≥ 1`. -/
def etasTinfty (x : ℝ) (n : ℕ) (_ : ℝ) : ℝ :=
  if n = 0 then 0 else Real.sinh ((n + 1 : ℝ) * x) ^ 2 / Real.sinh x ^ 2 - 1

theorem etasTinfty_def (x : ℝ) (n : ℕ) (lam : ℝ) :
    etasTinfty x n lam =
      if n = 0 then 0 else Real.sinh ((n + 1 : ℝ) * x) ^ 2 / Real.sinh x ^ 2 - 1 := by
  rfl

@[simp]
theorem etasTinfty_zero (x lam : ℝ) : etasTinfty x 0 lam = 0 := by
  simp [etasTinfty_def]

theorem etasTinfty_apply_ne {x : ℝ} {n : ℕ} (hn : n ≠ 0) (lam : ℝ) :
    etasTinfty x n lam = Real.sinh ((n + 1 : ℝ) * x) ^ 2 / Real.sinh x ^ 2 - 1 := by
  simp [etasTinfty_def, hn]

/-- Zero-temperature constant TBA solution (`main.tex:191`):
`η_0 = 0`, `η_n = sinh(n x)^2 / sinh(x)^2 - 1` for `n ≥ 1`. -/
def etasT0 (x : ℝ) (n : ℕ) (_ : ℝ) : ℝ :=
  if n = 0 then 0 else Real.sinh ((n : ℝ) * x) ^ 2 / Real.sinh x ^ 2 - 1

theorem etasT0_def (x : ℝ) (n : ℕ) (lam : ℝ) :
    etasT0 x n lam =
      if n = 0 then 0 else Real.sinh ((n : ℝ) * x) ^ 2 / Real.sinh x ^ 2 - 1 := by
  rfl

@[simp]
theorem etasT0_zero (x lam : ℝ) : etasT0 x 0 lam = 0 := by
  simp [etasT0_def]

@[simp]
theorem etasT0_one {x : ℝ} (hx : x ≠ 0) (lam : ℝ) : etasT0 x 1 lam = 0 := by
  have hsx : Real.sinh x ≠ 0 := Iff.mpr Real.sinh_ne_zero hx
  simp [etasT0_def, hsx]

theorem etasT0_apply_ne {x : ℝ} {n : ℕ} (hn : n ≠ 0) (lam : ℝ) :
    etasT0 x n lam = Real.sinh ((n : ℝ) * x) ^ 2 / Real.sinh x ^ 2 - 1 := by
  simp [etasT0_def, hn]

/-- Zero-field high-temperature constant TBA solution `η_n = (n + 1)^2 - 1` (`main.tex:1035`). -/
def etasTinftyZeroField (n : ℕ) (_ : ℝ) : ℝ :=
  ((n : ℝ) + 1) ^ 2 - 1

theorem etasTinftyZeroField_def (n : ℕ) (lam : ℝ) :
    etasTinftyZeroField n lam = ((n : ℝ) + 1) ^ 2 - 1 := by
  rfl

/-- Difference of squared hyperbolic sines: `sinh(a)^2 - sinh(b)^2 = sinh(a - b) * sinh(a + b)`. -/
theorem sinh_sq_sub_sq (a b : ℝ) :
    Real.sinh a ^ 2 - Real.sinh b ^ 2 = Real.sinh (a - b) * Real.sinh (a + b) := by
  rw [Real.sinh_sub, Real.sinh_add]
  have ha : Real.cosh a ^ 2 = 1 + Real.sinh a ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq a]
  have hb : Real.cosh b ^ 2 = 1 + Real.sinh b ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq b]
  nlinarith

theorem one_add_etasTinfty {x : ℝ} (hx : x ≠ 0) (n : ℕ) (lam : ℝ) :
    1 + etasTinfty x n lam = Real.sinh ((n + 1 : ℝ) * x) ^ 2 / Real.sinh x ^ 2 := by
  have hsx : Real.sinh x ≠ 0 := Iff.mpr Real.sinh_ne_zero hx
  by_cases hn : n = 0
  · subst hn; simp [hsx]
  · simp [etasTinfty_def, hn]

theorem one_add_etasT0 {x : ℝ} {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) :
    1 + etasT0 x n lam = Real.sinh ((n : ℝ) * x) ^ 2 / Real.sinh x ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  simp [etasT0_def, hn0]

private lemma sinh_mul_sinh_pos_of_pos_factors {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x : ℝ} (hx : x ≠ 0) : 0 < Real.sinh (a * x) * Real.sinh (b * x) := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · have h1 : Real.sinh (a * x) < 0 := Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg ha hx_neg)
    have h2 : Real.sinh (b * x) < 0 := Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg hb hx_neg)
    exact mul_pos_of_neg_of_neg h1 h2
  · exact mul_pos (Real.sinh_pos_iff.mpr (mul_pos ha hx_pos))
      (Real.sinh_pos_iff.mpr (mul_pos hb hx_pos))

/-- Positivity of `etasTinfty x n lam` for `1 ≤ n` and `x ≠ 0`. -/
theorem etasTinfty_pos {x : ℝ} (hx : x ≠ 0) {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) :
    0 < etasTinfty x n lam := by
  have hn0 : n ≠ 0 := by omega
  have hsx : Real.sinh x ≠ 0 := Iff.mpr Real.sinh_ne_zero hx
  have heq : etasTinfty x n lam =
      Real.sinh ((n : ℝ) * x) * Real.sinh (((n : ℝ) + 2) * x) / Real.sinh x ^ 2 := by
    rw [etasTinfty_apply_ne hn0, div_sub_one (pow_ne_zero 2 hsx), sinh_sq_sub_sq]
    congr 1
    rw [show (n + 1 : ℝ) * x - x = (n : ℝ) * x by ring,
      show (n + 1 : ℝ) * x + x = ((n : ℝ) + 2) * x by ring]
  rw [heq]
  have hnum : 0 < Real.sinh ((n : ℝ) * x) * Real.sinh (((n : ℝ) + 2) * x) :=
    sinh_mul_sinh_pos_of_pos_factors (Nat.cast_pos.mpr hn) (by positivity) hx
  exact div_pos hnum (sq_pos_of_ne_zero hsx)

/-- The `T → ∞` constant profile `etasTinfty x` satisfies `SatisfiesTBA 0 T` for any `x ≠ 0`. -/
theorem etasTinfty_satisfiesTBA_zero {x : ℝ} (hx : x ≠ 0) (T : ℝ) :
    SatisfiesTBA 0 T (etasTinfty x) := by
  rw [satisfiesTBA_iff]
  refine ⟨fun lam ↦ etasTinfty_zero x lam, fun n hn lam ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hsx : Real.sinh x ≠ 0 := Iff.mpr Real.sinh_ne_zero hx
  have hc1 : takahashiOp (fun y ↦ Real.log (1 + etasTinfty x (n - 1) y)) lam =
      Real.log (Real.sinh ((n : ℝ) * x) ^ 2 / Real.sinh x ^ 2) / 2 := by
    rw [show (fun y ↦ Real.log (1 + etasTinfty x (n - 1) y)) =
        fun _ ↦ Real.log (Real.sinh ((n : ℝ) * x) ^ 2 / Real.sinh x ^ 2) from funext fun y ↦ by
      rw [one_add_etasTinfty hx (n - 1) y, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel],
      takahashiOp_const]
  have hc2 : takahashiOp (fun y ↦ Real.log (1 + etasTinfty x (n + 1) y)) lam =
      Real.log (Real.sinh (((n : ℝ) + 2) * x) ^ 2 / Real.sinh x ^ 2) / 2 := by
    rw [show (fun y ↦ Real.log (1 + etasTinfty x (n + 1) y)) =
        fun _ ↦ Real.log (Real.sinh (((n : ℝ) + 2) * x) ^ 2 / Real.sinh x ^ 2) from
      funext fun y ↦ by
        rw [one_add_etasTinfty hx (n + 1) y,
          show (↑(n + 1) + 1 : ℝ) * x = ((n : ℝ) + 2) * x by push_cast; ring],
      takahashiOp_const]
  have hsn : Real.sinh ((n : ℝ) * x) ≠ 0 :=
    Iff.mpr Real.sinh_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn0) hx)
  have hsp : Real.sinh (((n : ℝ) + 2) * x) ≠ 0 :=
    Iff.mpr Real.sinh_ne_zero (mul_ne_zero (by positivity) hx)
  have hmul : (Real.sinh ((n : ℝ) * x) ^ 2 / Real.sinh x ^ 2) *
      (Real.sinh (((n : ℝ) + 2) * x) ^ 2 / Real.sinh x ^ 2) =
      etasTinfty x n lam ^ 2 := by
    rw [etasTinfty_apply_ne hn0, div_sub_one (pow_ne_zero 2 hsx), sinh_sq_sub_sq,
      show (n + 1 : ℝ) * x - x = (n : ℝ) * x by ring,
      show (n + 1 : ℝ) * x + x = ((n : ℝ) + 2) * x by ring]
    field_simp [hsx]
  have hdrv : (if n = 1 then -(0 / T) * Real.cosh (Real.pi * lam) else 0) = 0 := by
    split_ifs <;> simp
  rw [hdrv, zero_add, hc1, hc2, ← add_div,
    ← Real.log_mul (div_ne_zero (pow_ne_zero 2 hsn) (pow_ne_zero 2 hsx))
      (div_ne_zero (pow_ne_zero 2 hsp) (pow_ne_zero 2 hsx)),
    hmul, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]

/-- Positivity of `etasT0 x n lam` for `2 ≤ n` and `x ≠ 0`. -/
theorem etasT0_pos {x : ℝ} (hx : x ≠ 0) {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) :
    0 < etasT0 x n lam := by
  have hn0 : n ≠ 0 := by omega
  have hsx : Real.sinh x ≠ 0 := Iff.mpr Real.sinh_ne_zero hx
  have heq : etasT0 x n lam =
      Real.sinh (((n : ℝ) - 1) * x) * Real.sinh (((n : ℝ) + 1) * x) / Real.sinh x ^ 2 := by
    rw [etasT0_apply_ne hn0, div_sub_one (pow_ne_zero 2 hsx), sinh_sq_sub_sq]
    congr 1
    rw [show (n : ℝ) * x - x = ((n : ℝ) - 1) * x by ring,
      show (n : ℝ) * x + x = ((n : ℝ) + 1) * x by ring]
  rw [heq]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hnum : 0 < Real.sinh (((n : ℝ) - 1) * x) * Real.sinh (((n : ℝ) + 1) * x) :=
    sinh_mul_sinh_pos_of_pos_factors (by linarith) (by positivity) hx
  exact div_pos hnum (sq_pos_of_ne_zero hsx)

/-- For `2 ≤ n` and `x ≠ 0`, `etasT0 x` satisfies the homogeneous TBA recurrence (`main.tex:191`).
-/
theorem etasT0_tba_rec {x : ℝ} (hx : x ≠ 0) {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) :
    Real.log (etasT0 x n lam) =
      takahashiOp (fun y ↦ Real.log (1 + etasT0 x (n - 1) y)) lam +
        takahashiOp (fun y ↦ Real.log (1 + etasT0 x (n + 1) y)) lam := by
  have hn0 : n ≠ 0 := by omega
  have hsx : Real.sinh x ≠ 0 := Iff.mpr Real.sinh_ne_zero hx
  have hc1 : takahashiOp (fun y ↦ Real.log (1 + etasT0 x (n - 1) y)) lam =
      Real.log (Real.sinh (((n : ℝ) - 1) * x) ^ 2 / Real.sinh x ^ 2) / 2 := by
    rw [show (fun y ↦ Real.log (1 + etasT0 x (n - 1) y)) =
        fun _ ↦ Real.log (Real.sinh (((n : ℝ) - 1) * x) ^ 2 / Real.sinh x ^ 2) from
      funext fun y ↦ by rw [one_add_etasT0 (by omega : 1 ≤ n - 1) y,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one], takahashiOp_const]
  have hc2 : takahashiOp (fun y ↦ Real.log (1 + etasT0 x (n + 1) y)) lam =
      Real.log (Real.sinh (((n : ℝ) + 1) * x) ^ 2 / Real.sinh x ^ 2) / 2 := by
    rw [show (fun y ↦ Real.log (1 + etasT0 x (n + 1) y)) =
        fun _ ↦ Real.log (Real.sinh (((n : ℝ) + 1) * x) ^ 2 / Real.sinh x ^ 2) from
      funext fun y ↦ by rw [one_add_etasT0 (by omega : 1 ≤ n + 1) y,
        Nat.cast_add, Nat.cast_one], takahashiOp_const]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hsm : Real.sinh (((n : ℝ) - 1) * x) ≠ 0 :=
    Iff.mpr Real.sinh_ne_zero (mul_ne_zero (by linarith) hx)
  have hsp : Real.sinh (((n : ℝ) + 1) * x) ≠ 0 :=
    Iff.mpr Real.sinh_ne_zero (mul_ne_zero (by positivity) hx)
  have hmul : (Real.sinh (((n : ℝ) - 1) * x) ^ 2 / Real.sinh x ^ 2) *
      (Real.sinh (((n : ℝ) + 1) * x) ^ 2 / Real.sinh x ^ 2) =
      etasT0 x n lam ^ 2 := by
    rw [etasT0_apply_ne hn0, div_sub_one (pow_ne_zero 2 hsx), sinh_sq_sub_sq,
      show (n : ℝ) * x - x = ((n : ℝ) - 1) * x by ring,
      show (n : ℝ) * x + x = ((n : ℝ) + 1) * x by ring]
    field_simp [hsx]
  rw [hc1, hc2, ← add_div,
    ← Real.log_mul (div_ne_zero (pow_ne_zero 2 hsm) (pow_ne_zero 2 hsx))
      (div_ne_zero (pow_ne_zero 2 hsp) (pow_ne_zero 2 hsx)),
    hmul, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]

private lemma bracketOp_const_local {α : ℝ} (hα : 0 < α) (c lam : ℝ) :
    bracketOp α (fun _ ↦ c) lam = c := by
  rw [bracketOp_def, MeasureTheory.integral_mul_const,
    integral_sub_left_eq_self (cauchyKernel α) volume lam, integral_cauchyKernel hα, one_mul]

private lemma tendsto_log_sinh_sq_ratio_local {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦
      Real.log (Real.sinh ((n + 1 : ℝ) * x) ^ 2 / Real.sinh x ^ 2) -
        Real.log (Real.sinh ((n + 2 : ℝ) * x) ^ 2 / Real.sinh x ^ 2)) atTop (𝓝 (-2 * x)) := by
  have hsx : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have heq :
      (fun n : ℕ ↦ Real.log (Real.sinh ((n + 1 : ℝ) * x) ^ 2 / Real.sinh x ^ 2) -
        Real.log (Real.sinh ((n + 2 : ℝ) * x) ^ 2 / Real.sinh x ^ 2)) =
      fun n : ℕ ↦ 2 * Real.log (Real.exp (-x) * ((1 - Real.exp (-2 * ((n + 1 : ℝ) * x))) /
        (1 - Real.exp (-2 * ((n + 2 : ℝ) * x))))) := by
    ext n
    have h1p := Real.sinh_pos_iff.mpr (by positivity : 0 < (n + 1 : ℝ) * x)
    have h2p := Real.sinh_pos_iff.mpr (by positivity : 0 < (n + 2 : ℝ) * x)
    have hfac (k : ℝ) :
        Real.sinh (k * x) = Real.exp (k * x) * (1 - Real.exp (-2 * (k * x))) / 2 := by
      rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add,
        show k * x + -2 * (k * x) = -(k * x) by ring]
    rw [← Real.log_div (by positivity) (by positivity),
      show (Real.sinh ((n + 1 : ℝ) * x) ^ 2 / Real.sinh x ^ 2) /
          (Real.sinh ((n + 2 : ℝ) * x) ^ 2 / Real.sinh x ^ 2) =
        (Real.sinh ((n + 1 : ℝ) * x) / Real.sinh ((n + 2 : ℝ) * x)) ^ 2 by field_simp [hsx.ne'],
      hfac (n + 1 : ℝ), hfac (n + 2 : ℝ), div_div_div_cancel_right₀ two_ne_zero,
      mul_div_mul_comm, ← Real.exp_sub, show (n + 1 : ℝ) * x - (n + 2 : ℝ) * x = -x by ring,
      Real.log_pow, Nat.cast_ofNat]
  rw [heq]
  have hzero (c : ℝ) : Tendsto (fun n : ℕ ↦ Real.exp (-2 * ((n + c : ℝ) * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| (tendsto_neg_atTop_atBot.comp <|
      ((tendsto_atTop_add_const_right atTop c tendsto_natCast_atTop_atTop).atTop_mul_const
        hx).const_mul_atTop two_pos).congr fun n ↦ by dsimp; ring
  have harg : Tendsto (fun n : ℕ ↦ Real.exp (-x) * ((1 - Real.exp (-2 * ((n + 1 : ℝ) * x))) /
      (1 - Real.exp (-2 * ((n + 2 : ℝ) * x))))) atTop (𝓝 (Real.exp (-x))) := by
    simpa only [Pi.div_apply, sub_zero, div_one, mul_one] using
      (tendsto_const_nhds (x := Real.exp (-x))).mul (((tendsto_const_nhds (x := (1 : ℝ))).sub
        (hzero 1)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub (hzero 2)) (by norm_num))
  simpa only [Function.comp_def, Real.log_exp, mul_neg, neg_mul] using
    ((Real.continuousAt_log (Real.exp_pos (-x)).ne').tendsto.comp harg).const_mul (2 : ℝ)

/-- With `x = μ * h / (2 * T)`, `etasTinfty x` satisfies `SatisfiesTBABoundaryCond μ h T`. -/
theorem etasTinfty_satisfiesTBABoundaryCond {μ h T : ℝ} (hpos : 0 < μ * h / T) :
    SatisfiesTBABoundaryCond μ h T (etasTinfty (μ * h / (2 * T))) := by
  rw [satisfiesTBABoundaryCond_iff]
  intro lam
  let x : ℝ := μ * h / (2 * T)
  have hx : 0 < x := by dsimp [x]; rw [show μ * h / (2 * T) = (μ * h / T) / 2 by ring]; linarith
  have hlim : -2 * x = -(μ * h / T) := by dsimp [x]; ring
  rw [← hlim]
  refine (tendsto_log_sinh_sq_ratio_local hx).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h1 : bracketOp (n + 1 : ℝ) (fun y ↦ Real.log (1 + etasTinfty x n y)) lam =
      Real.log (Real.sinh ((n + 1 : ℝ) * x) ^ 2 / Real.sinh x ^ 2) := by
    rw [show (fun y ↦ Real.log (1 + etasTinfty x n y)) =
        fun _ ↦ Real.log (Real.sinh ((n + 1 : ℝ) * x) ^ 2 / Real.sinh x ^ 2) from
      funext fun y ↦ by rw [one_add_etasTinfty hx.ne' n y],
      bracketOp_const_local (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have h2 : bracketOp (n : ℝ) (fun y ↦ Real.log (1 + etasTinfty x (n + 1) y)) lam =
      Real.log (Real.sinh ((n + 2 : ℝ) * x) ^ 2 / Real.sinh x ^ 2) := by
    rw [show (fun y ↦ Real.log (1 + etasTinfty x (n + 1) y)) =
        fun _ ↦ Real.log (Real.sinh ((n + 2 : ℝ) * x) ^ 2 / Real.sinh x ^ 2) from
      funext fun y ↦ by rw [one_add_etasTinfty hx.ne' (n + 1) y, Nat.cast_add, Nat.cast_one,
        show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring],
      bracketOp_const_local (Nat.cast_pos.mpr hn)]
  rw [h1, h2]

/-- With `x = μ * h / (2 * T)`, `etasT0 x` satisfies `SatisfiesTBABoundaryCond μ h T`. -/
theorem etasT0_satisfiesTBABoundaryCond {μ h T : ℝ} (hpos : 0 < μ * h / T) :
    SatisfiesTBABoundaryCond μ h T (etasT0 (μ * h / (2 * T))) := by
  rw [satisfiesTBABoundaryCond_iff]
  intro lam
  let x : ℝ := μ * h / (2 * T)
  have hx : 0 < x := by dsimp [x]; rw [show μ * h / (2 * T) = (μ * h / T) / 2 by ring]; linarith
  have hlim : -2 * x = -(μ * h / T) := by dsimp [x]; ring
  rw [← hlim]
  refine (tendsto_add_atTop_iff_nat 1).mp ((tendsto_log_sinh_sq_ratio_local hx).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℕ)] with n _
  have h1 : bracketOp ((n + 1 : ℕ) + 1 : ℝ) (fun y ↦ Real.log (1 + etasT0 x (n + 1) y)) lam =
      Real.log (Real.sinh ((n + 1 : ℝ) * x) ^ 2 / Real.sinh x ^ 2) := by
    rw [show (fun y ↦ Real.log (1 + etasT0 x (n + 1) y)) =
        fun _ ↦ Real.log (Real.sinh ((n + 1 : ℝ) * x) ^ 2 / Real.sinh x ^ 2) from
      funext fun y ↦ by rw [one_add_etasT0 (by omega : 1 ≤ n + 1) y,
        Nat.cast_add, Nat.cast_one],
      bracketOp_const_local (by positivity)]
  have h2 : bracketOp (n + 1 : ℕ) (fun y ↦ Real.log (1 + etasT0 x (n + 1 + 1) y)) lam =
      Real.log (Real.sinh ((n + 2 : ℝ) * x) ^ 2 / Real.sinh x ^ 2) := by
    rw [show (fun y ↦ Real.log (1 + etasT0 x (n + 1 + 1) y)) =
        fun _ ↦ Real.log (Real.sinh ((n + 2 : ℝ) * x) ^ 2 / Real.sinh x ^ 2) from
      funext fun y ↦ by rw [one_add_etasT0 (by omega : 1 ≤ n + 1 + 1) y,
        Nat.cast_add, Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring],
      bracketOp_const_local (by positivity)]
  simp only [Nat.cast_add, Nat.cast_one] at h1 h2 ⊢
  rw [h1, h2]

private lemma tendsto_sinh_div_self_nhdsNE :
    Tendsto (fun x : ℝ ↦ Real.sinh x / x) (𝓝[≠] 0) (𝓝 1) := by
  have hderiv : HasDerivAt Real.sinh 1 0 := by
    simpa [Real.cosh_zero] using Real.hasDerivAt_sinh 0
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  refine hslope.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
  simp [slope_def_field, Real.sinh_zero, sub_zero]

private lemma tendsto_sinh_mul_div_sinh_nhdsNE (c : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.sinh (c * x) / Real.sinh x) (𝓝[≠] 0) (𝓝 c) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hcont : ContinuousAt (fun x : ℝ ↦ c * x) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    have h0 : Tendsto (fun x : ℝ ↦ c * x) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [mul_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun x : ℝ ↦ c * x) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨h0, eventually_nhdsWithin_of_forall fun x (hx : x ≠ 0) ↦ mul_ne_zero hc hx⟩
    have hnum : Tendsto (fun x : ℝ ↦ Real.sinh (c * x) / (c * x)) (𝓝[≠] 0) (𝓝 1) :=
      tendsto_sinh_div_self_nhdsNE.comp hmul
    have hq := (hnum.div tendsto_sinh_div_self_nhdsNE one_ne_zero).const_mul c
    rw [div_one, mul_one] at hq
    refine hq.congr' (eventually_nhdsWithin_of_forall fun x (hx : x ≠ 0) ↦ ?_)
    have hsx : Real.sinh x ≠ 0 := Iff.mpr Real.sinh_ne_zero hx
    simp only [Pi.div_apply]
    field_simp [hc, hx, hsx]

/-- Zero-field limit `x → 0` (`x ≠ 0`) of `etasTinfty x n lam` equals `(n + 1)^2 - 1`. -/
theorem tendsto_etasTinfty_zero (n : ℕ) (lam : ℝ) :
    Tendsto (fun x : ℝ ↦ etasTinfty x n lam) (𝓝[≠] 0) (𝓝 (etasTinftyZeroField n lam)) := by
  by_cases hn : n = 0
  · subst hn; simp [etasTinftyZeroField_def]
  · simp only [etasTinfty_apply_ne hn, etasTinftyZeroField_def]
    have hq := (tendsto_sinh_mul_div_sinh_nhdsNE (n + 1 : ℝ)).pow 2 |>.sub_const (1 : ℝ)
    refine hq.congr fun x ↦ ?_
    rw [div_pow]

/-- Zero-field limit `x → 0` (`x ≠ 0`) of `etasT0 x n lam` equals `n^2 - 1` for `1 ≤ n`. -/
theorem tendsto_etasT0_zero {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) :
    Tendsto (fun x : ℝ ↦ etasT0 x n lam) (𝓝[≠] 0) (𝓝 ((n : ℝ) ^ 2 - 1)) := by
  have hn0 : n ≠ 0 := by omega
  simp only [etasT0_apply_ne hn0]
  have hq := (tendsto_sinh_mul_div_sinh_nhdsNE (n : ℝ)).pow 2 |>.sub_const (1 : ℝ)
  refine hq.congr fun x ↦ ?_
  rw [div_pow]

/-- Positivity of `etasTinftyZeroField n lam` for `1 ≤ n`. -/
theorem etasTinftyZeroField_pos {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) :
    0 < etasTinftyZeroField n lam := by
  rw [etasTinftyZeroField_def]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  nlinarith

/-- The zero-field solution `etasTinftyZeroField` satisfies `SatisfiesTBA 0 T`. -/
theorem etasTinftyZeroField_satisfiesTBA (T : ℝ) :
    SatisfiesTBA 0 T etasTinftyZeroField := by
  rw [satisfiesTBA_iff]
  refine ⟨fun _ ↦ by norm_num [etasTinftyZeroField_def], fun n hn lam ↦ ?_⟩
  have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hc1 : takahashiOp (fun y ↦ Real.log (1 + etasTinftyZeroField (n - 1) y)) lam =
      Real.log ((n : ℝ) ^ 2) / 2 := by
    rw [show (fun y ↦ Real.log (1 + etasTinftyZeroField (n - 1) y)) =
        fun _ ↦ Real.log ((n : ℝ) ^ 2) from funext fun _ ↦ by
      rw [etasTinftyZeroField_def, Nat.cast_sub hn, Nat.cast_one]; ring_nf, takahashiOp_const]
  have hc2 : takahashiOp (fun y ↦ Real.log (1 + etasTinftyZeroField (n + 1) y)) lam =
      Real.log (((n : ℝ) + 2) ^ 2) / 2 := by
    rw [show (fun y ↦ Real.log (1 + etasTinftyZeroField (n + 1) y)) =
        fun _ ↦ Real.log (((n : ℝ) + 2) ^ 2) from funext fun _ ↦ by
      rw [etasTinftyZeroField_def, Nat.cast_add, Nat.cast_one]; ring_nf, takahashiOp_const]
  have hdrv : (if n = 1 then -(0 / T) * Real.cosh (Real.pi * lam) else 0) = 0 := by
    split_ifs <;> simp
  have hmul : (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 = etasTinftyZeroField n lam ^ 2 := by
    rw [etasTinftyZeroField_def]; ring
  rw [hdrv, zero_add, hc1, hc2, ← add_div,
    ← Real.log_mul (by positivity) (by positivity), hmul, Real.log_pow, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- The zero-field solution `etasTinftyZeroField` satisfies `SatisfiesTBABoundaryCond μ 0 T`. -/
theorem etasTinftyZeroField_satisfiesTBABoundaryCond (μ T : ℝ) :
    SatisfiesTBABoundaryCond μ 0 T etasTinftyZeroField := by
  rw [satisfiesTBABoundaryCond_iff]
  intro lam
  rw [mul_zero, zero_div, neg_zero]
  have hev : ∀ᶠ n : ℕ in atTop,
      bracketOp (n + 1 : ℝ) (fun x ↦ Real.log (1 + etasTinftyZeroField n x)) lam -
        bracketOp (n : ℝ) (fun x ↦ Real.log (1 + etasTinftyZeroField (n + 1) x)) lam =
      2 * Real.log (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : bracketOp (n + 1 : ℝ) (fun x ↦ Real.log (1 + etasTinftyZeroField n x)) lam =
        2 * Real.log ((n : ℝ) + 1) := by
      rw [show (fun x ↦ Real.log (1 + etasTinftyZeroField n x)) =
          fun _ ↦ 2 * Real.log ((n : ℝ) + 1) from funext fun _ ↦ by
          rw [etasTinftyZeroField_def, add_sub_cancel, Real.log_pow, Nat.cast_ofNat],
        bracketOp_const_local (by positivity)]
    have h2 : bracketOp (n : ℝ) (fun x ↦ Real.log (1 + etasTinftyZeroField (n + 1) x)) lam =
        2 * Real.log ((n : ℝ) + 2) := by
      rw [show (fun x ↦ Real.log (1 + etasTinftyZeroField (n + 1) x)) =
          fun _ ↦ 2 * Real.log ((n : ℝ) + 2) from funext fun _ ↦ by
          rw [etasTinftyZeroField_def, Nat.cast_add, Nat.cast_one,
            show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, add_sub_cancel, Real.log_pow,
            Nat.cast_ofNat], bracketOp_const_local hn0]
    rw [h1, h2, Real.log_div (by positivity) (by positivity)]
    ring
  refine Tendsto.congr' (hev.mono fun n hn ↦ hn.symm) ?_
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    have hev2 : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) + 1) / ((n : ℝ) + 2) = (1 + 1 / (n : ℝ)) / (1 + 2 / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    refine Tendsto.congr' (hev2.mono fun n hn ↦ hn.symm) ?_
    have hinv1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hinv2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hnum := (tendsto_const_nhds (x := (1 : ℝ))).add hinv1
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).add hinv2
    have hdiv : Tendsto (fun n : ℕ ↦ (1 + 1 / (n : ℝ)) / (1 + 2 / (n : ℝ)))
        atTop (𝓝 ((1 + 0) / (1 + 0))) := hnum.div hden (by norm_num)
    simpa only [add_zero, div_one] using hdiv
  simpa [Real.log_one] using
    ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).const_mul (2 : ℝ)

/-! ### 2. Regularized Charge Free Energy (Eq. (S.27), `main.tex:666`) -/

/-- The unregularized charge free-energy integrand `ln(1 + exp(-k / T))` is not integrable on
`ℝ` when `0 < T` because it grows like `-k / T` as `k → -∞` (the `{infinite constant}` in
Eq. (S.27)). -/
theorem not_integrable_log_one_add_exp_neg {T : ℝ} (hT : 0 < T) :
    ¬ Integrable (fun k : ℝ ↦ Real.log (1 + Real.exp (-k / T))) := by
  intro hint
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Iic (-T)) volume := by
    refine hint.integrableOn.mono' measurable_const.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with k hk
    have hk_le : k ≤ -T := hk
    have hge1 : 1 ≤ -k / T := (one_le_div hT).mpr (by linarith)
    have hlog : -k / T ≤ Real.log (1 + Real.exp (-k / T)) :=
      calc -k / T = Real.log (Real.exp (-k / T)) := (Real.log_exp _).symm
        _ ≤ Real.log (1 + Real.exp (-k / T)) := Real.log_le_log (Real.exp_pos _) (by linarith)
    rw [Real.norm_of_nonneg zero_le_one]
    linarith
  rw [MeasureTheory.integrableOn_const_iff] at hconst_int
  rcases hconst_int with hzero | hlt
  · simp at hzero
  · rw [Real.volume_Iic] at hlt
    exact (lt_irrefl (⊤ : ENNReal)) hlt

/-- Alternating inverse-square series (Dirichlet eta value `η(2) = π ^ 2 / 12`). -/
theorem hasSum_alternating_inv_sq :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 12) := by
  have hcos := hasSum_one_div_nat_pow_mul_cos one_ne_zero
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have hbern :
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval (1 / 2 : ℝ) = -1 / 12 := by
    have hb2 : bernoulli 2 = (1 / 6 : ℚ) := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
    rw [Polynomial.bernoulli_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat]
    norm_num [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_map, bernoulli_zero, bernoulli_one, hb2]
  rw [mul_one, Nat.factorial_two, hbern] at hcos
  have hval : (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ 2 / 2 / (2 : ℕ) * (-1 / 12) =
      -(Real.pi ^ 2 / 12) := by
    norm_num; ring
  rw [hval] at hcos
  have hshift := (hasSum_nat_add_iff' 1).mpr hcos
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, zero_mul, sub_zero] at hshift
  have hneg := hshift.neg
  rw [neg_neg] at hneg
  refine hneg.congr_fun fun n ↦ ?_
  have hpi : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2) = ((n + 1 : ℕ) : ℝ) * Real.pi := by ring
  rw [hpi, Real.cos_nat_mul_pi]
  push_cast
  rw [pow_succ]
  ring

/-- Exact improper integral `∫ u in Ioi 0, ln(1 + exp(-u)) = π ^ 2 / 12`. -/
theorem integral_Ioi_log_one_add_exp_neg :
    ∫ u in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-u)) = Real.pi ^ 2 / 12 := by
  let g : ℕ → ℝ → ℝ := fun n u ↦
    ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) * Real.exp (-(((n : ℝ) + 1) * u))
  have hg_int : ∀ n : ℕ, Integrable (g n) (volume.restrict (Set.Ioi (0 : ℝ))) := fun n ↦ by
    have hlt : -((n : ℝ) + 1) < 0 := neg_lt_zero.mpr (by positivity)
    refine ((integrableOn_exp_mul_Ioi hlt (0 : ℝ)).const_mul
      ((-1 : ℝ) ^ n / ((n : ℝ) + 1))).congr (.of_forall fun u ↦ ?_)
    dsimp [g]; rw [neg_mul]
  have hg_norm : ∀ n : ℕ,
      ∫ u in Set.Ioi (0 : ℝ), ‖g n u‖ = 1 / ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    have hnorm : (fun u : ℝ ↦ ‖g n u‖) = fun u : ℝ ↦
        (1 / ((n : ℝ) + 1)) * Real.exp (-((n : ℝ) + 1) * u) := funext fun u ↦ by
      rw [Real.norm_eq_abs]
      dsimp [g]
      rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
        abs_of_pos (Real.exp_pos _), neg_mul]
    have hlt : -((n : ℝ) + 1) < 0 := neg_lt_zero.mpr (by positivity)
    rw [hnorm, integral_const_mul, integral_exp_mul_Ioi hlt 0, mul_zero, Real.exp_zero]
    field_simp
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ u in Set.Ioi (0 : ℝ), ‖g n u‖) := by
    simp_rw [hg_norm]
    have hz := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    refine hz.summable.congr fun n ↦ ?_
    push_cast; ring
  have hg_val : ∀ n : ℕ, ∫ u in Set.Ioi (0 : ℝ), g n u = (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2 :=
    fun n ↦ by
    have hlt : -((n : ℝ) + 1) < 0 := neg_lt_zero.mpr (by positivity)
    rw [show g n = fun u : ℝ ↦ ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) *
        Real.exp (-((n : ℝ) + 1) * u) from funext fun u ↦ by dsimp [g]; rw [neg_mul],
      integral_const_mul, integral_exp_mul_Ioi hlt 0, mul_zero, Real.exp_zero]
    field_simp
  have htsum_pt : ∀ u ∈ Set.Ioi (0 : ℝ), ∑' n : ℕ, g n u = Real.log (1 + Real.exp (-u)) :=
    fun u (hu : 0 < u) ↦ by
    have hab : |-Real.exp (-u)| < 1 := by
      rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr hu
    have hpow := (Real.hasSum_pow_div_log_of_abs_lt_one hab).neg
    rw [sub_neg_eq_add, neg_neg] at hpow
    have hcongr : (fun n : ℕ ↦ -((-Real.exp (-u)) ^ (n + 1) / ((n : ℝ) + 1))) =
        fun n : ℕ ↦ g n u := funext fun n ↦ by
      dsimp [g]
      rw [show (-Real.exp (-u)) = (-1 : ℝ) * Real.exp (-u) by ring,
        mul_pow, pow_succ (-1 : ℝ), ← Real.exp_nat_mul]
      have hmul : (((n : ℕ) + 1 : ℕ) : ℝ) * (-u) = -(((n : ℝ) + 1) * u) := by push_cast; ring
      rw [hmul]
      ring
    rw [hcongr] at hpow
    exact hpow.tsum_eq
  have hswap := (MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hsum_norm).symm
  rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono htsum_pt)] at hswap
  rw [hswap]
  simp_rw [hg_val]
  exact hasSum_alternating_inv_sq.tsum_eq

/-- Regularized charge free energy Eq. (S.27) (`main.tex:666`), obtained by subtracting the
divergent zero-point linear term `max (-k / T) 0` from `ln(1 + exp(-k / T))`. -/
def regularizedChargeFreeEnergy (L T : ℝ) : ℝ :=
  -(L * T / (2 * Real.pi)) * ∫ k : ℝ, (Real.log (1 + Real.exp (-k / T)) - max (-k / T) 0)

theorem regularizedChargeFreeEnergy_def (L T : ℝ) :
    regularizedChargeFreeEnergy L T =
      -(L * T / (2 * Real.pi)) * ∫ k : ℝ, (Real.log (1 + Real.exp (-k / T)) - max (-k / T) 0) :=
  by rfl

/-- Pointwise regularization identity: subtracting the zero-temperature part `max (-k / T) 0`
symmetrizes the integrand into `ln(1 + exp(-|k| / T))`. -/
theorem log_one_add_exp_neg_sub_max {T : ℝ} (hT : 0 < T) (k : ℝ) :
    Real.log (1 + Real.exp (-k / T)) - max (-k / T) 0 = Real.log (1 + Real.exp (-|k| / T)) := by
  rcases le_total 0 k with hk | hk
  · have hle : -k / T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hT.le
    rw [max_eq_right hle, abs_of_nonneg hk, sub_zero]
  · have hge : 0 ≤ -k / T := div_nonneg (neg_nonneg.mpr hk) hT.le
    rw [max_eq_left hge, abs_of_nonpos hk, neg_neg]
    have hexp : Real.exp (k / T) * Real.exp (-k / T) = 1 := by
      rw [← Real.exp_add, show k / T + -k / T = 0 by ring, Real.exp_zero]
    have hdiv : (1 + Real.exp (-k / T)) / Real.exp (-k / T) = 1 + Real.exp (k / T) := by
      rw [div_eq_iff (Real.exp_pos _).ne', add_mul, one_mul, hexp, add_comm]
    calc Real.log (1 + Real.exp (-k / T)) - (-k / T)
        = Real.log (1 + Real.exp (-k / T)) - Real.log (Real.exp (-k / T)) := by
            rw [Real.log_exp]
      _ = Real.log ((1 + Real.exp (-k / T)) / Real.exp (-k / T)) :=
            (Real.log_div (by positivity) (Real.exp_pos _).ne').symm
      _ = Real.log (1 + Real.exp (k / T)) := by rw [hdiv]

/-- Integrability of the zero-point regularized charge integrand when `0 < T`. -/
theorem integrable_log_one_add_exp_neg_sub_max {T : ℝ} (hT : 0 < T) :
    Integrable (fun k : ℝ ↦ Real.log (1 + Real.exp (-k / T)) - max (-k / T) 0) := by
  simp_rw [log_one_add_exp_neg_sub_max hT]
  have hexp_int : Integrable (fun k : ℝ ↦ Real.exp (-((1 / T) * |k|))) :=
    TauCeti.integrable_exp_neg_mul_abs (one_div_pos.mpr hT)
  refine hexp_int.mono' ?_ (.of_forall fun k ↦ ?_)
  · exact (Continuous.log (continuous_const.add
      (Real.continuous_exp.comp (continuous_abs.neg.div_const T)))
      fun k ↦ (add_pos one_pos (Real.exp_pos _)).ne').aestronglyMeasurable
  · have hnn : 0 ≤ Real.log (1 + Real.exp (-|k| / T)) :=
      Real.log_nonneg (by linarith [Real.exp_pos (-|k| / T)])
    have hle : Real.log (1 + Real.exp (-|k| / T)) ≤ Real.exp (-|k| / T) := by
      linarith [Real.log_le_sub_one_of_pos (add_pos one_pos (Real.exp_pos (-|k| / T)))]
    rw [Real.norm_of_nonneg hnn]
    simpa [div_eq_mul_inv, mul_comm, neg_mul] using hle

/-- Exact evaluation of the regularized charge free energy Eq. (S.27) (`main.tex:666`):
`regularizedChargeFreeEnergy L T = -(π / 12) * L * T ^ 2` for `0 < T`. -/
theorem regularizedChargeFreeEnergy_eq {L T : ℝ} (hT : 0 < T) :
    regularizedChargeFreeEnergy L T = -(Real.pi / 12) * L * T ^ 2 := by
  rw [regularizedChargeFreeEnergy_def]
  let f : ℝ → ℝ := fun k ↦ Real.log (1 + Real.exp (-|k| / T))
  have hf_int : Integrable f := by
    have h := integrable_log_one_add_exp_neg_sub_max hT
    simpa only [log_one_add_exp_neg_sub_max hT] using h
  have hsplit : ∫ k : ℝ, f k = (∫ k in Set.Iic 0, f k) + ∫ k in Set.Ioi 0, f k := by
    have h := MeasureTheory.integral_add_compl
      (measurableSet_Iic : MeasurableSet (Set.Iic (0 : ℝ))) hf_int
    rw [Set.compl_Iic] at h
    exact h.symm
  have hneg_pre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext x; simp
  have hiic : ∫ k in Set.Iic (0 : ℝ), f k = ∫ k in Set.Ioi (0 : ℝ), f k := by
    rw [MeasureTheory.integral_Iic_eq_integral_Iio, ← hneg_pre,
      ← (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding f (Set.Ioi 0)]
    refine setIntegral_congr_fun (by rw [hneg_pre]; exact measurableSet_Iio) fun k _ ↦ ?_
    dsimp [f]; rw [abs_neg]
  have hIoi : ∫ k in Set.Ioi (0 : ℝ), f k = T * (Real.pi ^ 2 / 12) := by
    have hcongr : ∫ k in Set.Ioi (0 : ℝ), f k =
        ∫ k in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-(T⁻¹ * k))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun k (hk : 0 < k) ↦ ?_
      dsimp [f]; rw [abs_of_pos hk]; congr 3; field_simp [hT.ne']
    rw [hcongr, show (fun k : ℝ ↦ Real.log (1 + Real.exp (-(T⁻¹ * k)))) =
        fun k : ℝ ↦ (fun u : ℝ ↦ Real.log (1 + Real.exp (-u))) (T⁻¹ * k) from rfl,
      MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.log (1 + Real.exp (-u)))
        0 (inv_pos.mpr hT),
      mul_zero, smul_eq_mul, inv_inv, integral_Ioi_log_one_add_exp_neg]
  rw [show (fun k : ℝ ↦ Real.log (1 + Real.exp (-k / T)) - max (-k / T) 0) = f from
      funext (log_one_add_exp_neg_sub_max hT),
    hsplit, hiic, hIoi]
  field_simp [Real.pi_ne_zero]
  ring

/-! ### 3. Fredholm Operators `Q^±`, Parity Reduction, and Partition-Ratio Cancellation -/

/-- Sign-indexed Fredholm kernel `a_{nm}(λ - μ) + s * a_{nm}(λ + μ)` (`main.tex:759`). -/
def fredholmKernelQ (s : ℝ) (n m : ℕ) (lam μ : ℝ) : ℝ :=
  stringStringKernel n m (lam - μ) + s * stringStringKernel n m (lam + μ)

theorem fredholmKernelQ_def (s : ℝ) (n m : ℕ) (lam μ : ℝ) :
    fredholmKernelQ s n m lam μ =
      stringStringKernel n m (lam - μ) + s * stringStringKernel n m (lam + μ) := by
  rfl

/-- Half-line Fredholm integral operator `(Q_s f)_n(λ)` acting on `(0, ∞)` (`main.tex:758--760`).
-/
def fredholmOpQ (s : ℝ) (η f : ℕ → ℝ → ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  ∑' m : ℕ, if m = 0 then 0 else
    (1 / (2 * Real.pi)) *
      ∫ μ in Set.Ioi (0 : ℝ), (fredholmKernelQ s n m lam μ / (1 + η m μ)) * f m μ

theorem fredholmOpQ_def (s : ℝ) (η f : ℕ → ℝ → ℝ) (n : ℕ) (lam : ℝ) :
    fredholmOpQ s η f n lam =
      ∑' m : ℕ, if m = 0 then 0 else
        (1 / (2 * Real.pi)) *
          ∫ μ in Set.Ioi (0 : ℝ), (fredholmKernelQ s n m lam μ / (1 + η m μ)) * f m μ := by
  rfl

/-- Even-sector Fredholm operator `Q^+` (`main.tex:758`). -/
def fredholmOpQPlus (η f : ℕ → ℝ → ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  fredholmOpQ 1 η f n lam

theorem fredholmOpQPlus_def (η f : ℕ → ℝ → ℝ) (n : ℕ) (lam : ℝ) :
    fredholmOpQPlus η f n lam = fredholmOpQ 1 η f n lam := by
  rfl

/-- Odd-sector Fredholm operator `Q^-` (`main.tex:758`). -/
def fredholmOpQMinus (η f : ℕ → ℝ → ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  fredholmOpQ (-1) η f n lam

theorem fredholmOpQMinus_def (η f : ℕ → ℝ → ℝ) (n : ℕ) (lam : ℝ) :
    fredholmOpQMinus η f n lam = fredholmOpQ (-1) η f n lam := by
  rfl

/-- Evenness of the string-string kernel `a_{nm}(-x) = a_{nm}(x)`. -/
theorem stringStringKernel_neg (n m : ℕ) (x : ℝ) :
    stringStringKernel n m (-x) = stringStringKernel n m x := by
  simp only [stringStringKernel_def, takahashiOpAKernel_neg]

private lemma cauchyKernel_nat_abs_le_local {k : ℕ} (hk : 1 ≤ k) (μ : ℝ) :
    |cauchyKernel (k : ℝ) μ| ≤ 2 / Real.pi := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (cauchyKernel_abs_le hk0 μ).trans ?_
  rw [abs_of_pos (by positivity : (0 : ℝ) < k)]
  exact div_le_div_of_nonneg_left zero_le_two Real.pi_pos
    (by simpa using mul_le_mul_of_nonneg_left (by exact_mod_cast hk : (1 : ℝ) ≤ k) Real.pi_pos.le)

private lemma stringStringKernel_abs_le (n m : ℕ) (μ : ℝ) :
    |stringStringKernel n m μ| ≤ (2 * (min n m : ℝ) + 2) * (2 / Real.pi) := by
  have hC : 0 ≤ 2 / Real.pi := by positivity
  have hico : ∀ (f : ℕ → ℝ) (s : ℕ), 1 ≤ s → (∀ j ∈ Finset.Ico 1 s, |f j| ≤ 2 / Real.pi) →
      |∑ j ∈ Finset.Ico 1 s, f j| ≤ ((s : ℝ) - 1) * (2 / Real.pi) := fun f s hs hf ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hf).trans_eq
      (by simp [Nat.card_Ico, Nat.cast_sub hs]))
  rw [stringStringKernel_def, abs_neg, takahashiOpAKernel_def]
  split_ifs with hn0 hnm
  · simp only [abs_zero]; positivity
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (not_or.mp hn0).1
    have h1 := hico (fun j ↦ cauchyKernel ((2 * j : ℕ) : ℝ) μ) n hn1 fun j hj ↦
      cauchyKernel_nat_abs_le_local (by have := (Finset.mem_Ico.mp hj).1; omega) μ
    have h2 := cauchyKernel_nat_abs_le_local (by omega : 1 ≤ 2 * n) μ
    have hab : |2 * ∑ j ∈ Finset.Ico 1 n, cauchyKernel ((2 * j : ℕ) : ℝ) μ +
        cauchyKernel ((2 * n : ℕ) : ℝ) μ| ≤
        2 * |∑ j ∈ Finset.Ico 1 n, cauchyKernel ((2 * j : ℕ) : ℝ) μ| +
          |cauchyKernel ((2 * n : ℕ) : ℝ) μ| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_two])
    subst hnm; simp only [min_self]; nlinarith
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (not_or.mp hn0).1
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (not_or.mp hn0).2
    have ha1 : 1 ≤ Int.natAbs ((n : ℤ) - (m : ℤ)) :=
      Int.natAbs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hnm))
    have h1 := hico (fun j ↦ cauchyKernel ((Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * j : ℕ) : ℝ) μ)
      (min n m) (le_min hn1 hm1) fun j hj ↦
        cauchyKernel_nat_abs_le_local (by have := (Finset.mem_Ico.mp hj).1; omega) μ
    rw [Nat.cast_min] at h1
    have h0 := cauchyKernel_nat_abs_le_local ha1 μ
    have h2 := cauchyKernel_nat_abs_le_local (by omega : 1 ≤ n + m) μ
    have hab : |cauchyKernel (Int.natAbs ((n : ℤ) - (m : ℤ)) : ℝ) μ +
          2 * ∑ j ∈ Finset.Ico 1 (min n m),
            cauchyKernel ((Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * j : ℕ) : ℝ) μ +
          cauchyKernel ((n + m : ℕ) : ℝ) μ| ≤
        |cauchyKernel (Int.natAbs ((n : ℤ) - (m : ℤ)) : ℝ) μ| +
          2 * |∑ j ∈ Finset.Ico 1 (min n m),
            cauchyKernel ((Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * j : ℕ) : ℝ) μ| +
          |cauchyKernel ((n + m : ℕ) : ℝ) μ| :=
      (abs_add_le _ _).trans (by gcongr; exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_two]))
    dsimp only at hab ⊢; nlinarith

/-- Uniform pointwise bound on `fredholmKernelQ s n m lam μ`. -/
theorem fredholmKernelQ_abs_le (s : ℝ) (n m : ℕ) (lam μ : ℝ) :
    |fredholmKernelQ s n m lam μ| ≤
      (1 + |s|) * ((2 * (min n m : ℝ) + 2) * (2 / Real.pi)) := by
  rw [fredholmKernelQ_def]
  have h1 := stringStringKernel_abs_le n m (lam - μ)
  have h2 := stringStringKernel_abs_le n m (lam + μ)
  calc |stringStringKernel n m (lam - μ) + s * stringStringKernel n m (lam + μ)|
      ≤ |stringStringKernel n m (lam - μ)| + |s * stringStringKernel n m (lam + μ)| :=
        abs_add_le _ _
    _ = |stringStringKernel n m (lam - μ)| + |s| * |stringStringKernel n m (lam + μ)| := by
        rw [abs_mul]
    _ ≤ (2 * (min n m : ℝ) + 2) * (2 / Real.pi) +
        |s| * ((2 * (min n m : ℝ) + 2) * (2 / Real.pi)) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg s))
    _ = _ := by ring

/-- `fredholmOpQPlus` produces even functions of rapidity `λ`. -/
theorem fredholmOpQPlus_even (η f : ℕ → ℝ → ℝ) (n : ℕ) (lam : ℝ) :
    fredholmOpQPlus η f n (-lam) = fredholmOpQPlus η f n lam := by
  simp only [fredholmOpQPlus_def, fredholmOpQ_def]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun μ _ ↦ ?_
    rw [fredholmKernelQ_def, fredholmKernelQ_def,
      show -lam - μ = -(lam + μ) by ring, show -lam + μ = -(lam - μ) by ring,
      stringStringKernel_neg, stringStringKernel_neg, one_mul, one_mul, add_comm]

/-- `fredholmOpQMinus` produces odd functions of rapidity `λ`. -/
theorem fredholmOpQMinus_odd (η f : ℕ → ℝ → ℝ) (n : ℕ) (lam : ℝ) :
    fredholmOpQMinus η f n (-lam) = -fredholmOpQMinus η f n lam := by
  simp only [fredholmOpQMinus_def, fredholmOpQ_def]
  rw [← tsum_neg]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    rw [← mul_neg, ← integral_neg]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun μ _ ↦ ?_
    rw [fredholmKernelQ_def, fredholmKernelQ_def,
      show -lam - μ = -(lam + μ) by ring, show -lam + μ = -(lam - μ) by ring,
      stringStringKernel_neg, stringStringKernel_neg]
    ring

private lemma fredholmOpQ_eq_fullLine_parity (s : ℝ) (hs : s = 1 ∨ s = -1)
    {η f : ℕ → ℝ → ℝ}
    (hη_even : ∀ m, 1 ≤ m → ∀ μ, η m (-μ) = η m μ)
    (hf_par : ∀ m, 1 ≤ m → ∀ μ, f m (-μ) = s * f m μ)
    (hint : ∀ m, 1 ≤ m → Integrable (fun μ : ℝ ↦ f m μ / (1 + η m μ)))
    (n : ℕ) (lam : ℝ) :
    fredholmOpQ s η f n lam =
      ∑' m : ℕ, if m = 0 then 0 else
        (1 / (2 * Real.pi)) *
          ∫ μ : ℝ, (stringStringKernel n m (lam - μ) / (1 + η m μ)) * f m μ := by
  rw [fredholmOpQ_def]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    congr 1
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    let g : ℝ → ℝ := fun μ ↦ f m μ / (1 + η m μ)
    have hg_int : Integrable g := hint m hm1
    have hK_cont : Continuous (fun μ : ℝ ↦ stringStringKernel n m μ) := by
      rw [show (fun μ : ℝ ↦ stringStringKernel n m μ) = fun μ ↦ -takahashiOpAKernel n m μ from
        funext (stringStringKernel_def n m)]
      exact (continuous_takahashiOpAKernel n m).neg
    let C : ℝ := (2 * (min n m : ℝ) + 2) * (2 / Real.pi)
    have hK_sub_int : Integrable (fun μ : ℝ ↦ stringStringKernel n m (lam - μ) * g μ) :=
      hg_int.bdd_mul (c := C)
        (hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (.of_forall fun μ ↦ by simpa [Real.norm_eq_abs] using stringStringKernel_abs_le n m _)
    have hK_add_int : Integrable (fun μ : ℝ ↦ (s * stringStringKernel n m (lam + μ)) * g μ) :=
      hg_int.bdd_mul (c := |s| * C)
        ((continuous_const.mul
          (hK_cont.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
        (.of_forall fun μ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (stringStringKernel_abs_le n m _) (abs_nonneg s))
    have hsplit : (∫ μ : ℝ, stringStringKernel n m (lam - μ) * g μ) =
        (∫ μ in Set.Iic (0 : ℝ), stringStringKernel n m (lam - μ) * g μ) +
          ∫ μ in Set.Ioi (0 : ℝ), stringStringKernel n m (lam - μ) * g μ := by
      have h := MeasureTheory.integral_add_compl
        (measurableSet_Iic : MeasurableSet (Set.Iic (0 : ℝ))) hK_sub_int
      rw [Set.compl_Iic] at h
      exact h.symm
    have hneg_pre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x; simp
    have hiic : (∫ μ in Set.Iic (0 : ℝ), stringStringKernel n m (lam - μ) * g μ) =
        ∫ μ in Set.Ioi (0 : ℝ), (s * stringStringKernel n m (lam + μ)) * g μ := by
      rw [MeasureTheory.integral_Iic_eq_integral_Iio, ← hneg_pre,
        ← (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun μ ↦ (s * stringStringKernel n m (lam + μ)) * g μ) (Set.Ioi 0)]
      refine setIntegral_congr_fun (by rw [hneg_pre]; exact measurableSet_Iio) fun μ _ ↦ ?_
      dsimp only [g]
      rw [← sub_eq_add_neg lam μ, hf_par m hm1 μ, hη_even m hm1 μ]
      rcases hs with rfl | rfl <;> ring
    rw [show (fun μ : ℝ ↦ (stringStringKernel n m (lam - μ) / (1 + η m μ)) * f m μ) =
        fun μ : ℝ ↦ stringStringKernel n m (lam - μ) * g μ from funext fun μ ↦ by
        dsimp [g]; ring,
      hsplit, hiic, add_comm, ← integral_add hK_sub_int.integrableOn hK_add_int.integrableOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ _ ↦ ?_
    dsimp only [g]; rw [fredholmKernelQ_def]; ring

/-- On even functions `f`, the full-line string-string convolution operator equals `fredholmOpQPlus`
(`main.tex:758--760`). -/
theorem fredholmOpQPlus_eq_fullLine {η f : ℕ → ℝ → ℝ}
    (hη_even : ∀ m, 1 ≤ m → ∀ μ, η m (-μ) = η m μ)
    (hf_even : ∀ m, 1 ≤ m → ∀ μ, f m (-μ) = f m μ)
    (hint : ∀ m, 1 ≤ m → Integrable (fun μ : ℝ ↦ f m μ / (1 + η m μ)))
    (n : ℕ) (lam : ℝ) :
    fredholmOpQPlus η f n lam =
      ∑' m : ℕ, if m = 0 then 0 else
        (1 / (2 * Real.pi)) *
          ∫ μ : ℝ, (stringStringKernel n m (lam - μ) / (1 + η m μ)) * f m μ :=
  fredholmOpQ_eq_fullLine_parity 1 (Or.inl rfl) hη_even
    (fun m hm μ ↦ by simpa using hf_even m hm μ) hint n lam

/-- On odd functions `f`, the full-line string-string convolution operator equals `fredholmOpQMinus`
(`main.tex:758--760`). -/
theorem fredholmOpQMinus_eq_fullLine {η f : ℕ → ℝ → ℝ}
    (hη_even : ∀ m, 1 ≤ m → ∀ μ, η m (-μ) = η m μ)
    (hf_odd : ∀ m, 1 ≤ m → ∀ μ, f m (-μ) = -f m μ)
    (hint : ∀ m, 1 ≤ m → Integrable (fun μ : ℝ ↦ f m μ / (1 + η m μ)))
    (n : ℕ) (lam : ℝ) :
    fredholmOpQMinus η f n lam =
      ∑' m : ℕ, if m = 0 then 0 else
        (1 / (2 * Real.pi)) *
          ∫ μ : ℝ, (stringStringKernel n m (lam - μ) / (1 + η m μ)) * f m μ :=
  fredholmOpQ_eq_fullLine_parity (-1) (Or.inr rfl) hη_even
    (fun m hm μ ↦ by simpa using hf_odd m hm μ) hint n lam

/-- Spin partition function Eq. (S.41) (`main.tex:745`):
`Z^(s) = exp(-F_saddle / T) * (d_- / d_+)` where `d_± = det(1 - Q^±)`. -/
def spinPartition (T F_saddle dMinus dPlus : ℝ) : ℝ :=
  Real.exp (-F_saddle / T) * (dMinus / dPlus)

theorem spinPartition_def (T F_saddle dMinus dPlus : ℝ) :
    spinPartition T F_saddle dMinus dPlus = Real.exp (-F_saddle / T) * (dMinus / dPlus) := by
  rfl

/-- Spin total free energy Eq. (S.42) (`main.tex:750`):
`F^(s) = F_saddle - T * (ln d_- - ln d_+)`. -/
def spinTotalFreeEnergy (T F_saddle dMinus dPlus : ℝ) : ℝ :=
  F_saddle - T * (Real.log dMinus - Real.log dPlus)

theorem spinTotalFreeEnergy_def (T F_saddle dMinus dPlus : ℝ) :
    spinTotalFreeEnergy T F_saddle dMinus dPlus =
      F_saddle - T * (Real.log dMinus - Real.log dPlus) := by
  rfl

/-- Equivalence between `spinPartition` and `spinTotalFreeEnergy` for `T ≠ 0` and positive
Fredholm determinants `0 < dMinus`, `0 < dPlus`. -/
theorem spinPartition_freeEnergy_eq {T F_saddle dMinus dPlus : ℝ} (hT : T ≠ 0)
    (hdM : 0 < dMinus) (hdP : 0 < dPlus) :
    -T * Real.log (spinPartition T F_saddle dMinus dPlus) =
        spinTotalFreeEnergy T F_saddle dMinus dPlus ∧
      Real.exp (-spinTotalFreeEnergy T F_saddle dMinus dPlus / T) =
        spinPartition T F_saddle dMinus dPlus := by
  rw [spinPartition_def, spinTotalFreeEnergy_def]
  have h1 : -T * Real.log (Real.exp (-F_saddle / T) * (dMinus / dPlus)) =
      F_saddle - T * (Real.log dMinus - Real.log dPlus) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (div_pos hdM hdP).ne', Real.log_exp,
      Real.log_div hdM.ne' hdP.ne']
    field_simp [hT]
    ring
  have h2 : Real.exp (-(F_saddle - T * (Real.log dMinus - Real.log dPlus)) / T) =
      Real.exp (-F_saddle / T) * (dMinus / dPlus) := by
    rw [show -(F_saddle - T * (Real.log dMinus - Real.log dPlus)) / T =
        -F_saddle / T + (Real.log dMinus - Real.log dPlus) by field_simp [hT]; ring,
      Real.exp_add, Real.exp_sub, Real.exp_log hdM, Real.exp_log hdP]
  exact ⟨h1, h2⟩

/-- Partition-ratio cancellation (`main.tex:767--771`): when the Fredholm determinant factors
`dMinus`, `dPlus` (`≠ 0`) are independent of the impurity, taking `Z / Z₀` cancels `d_- / d_+`
and isolates `F_imp`. -/
theorem spinPartition_ratio_cancellation {T F_bulk F_imp dMinus dPlus : ℝ}
    (hT : T ≠ 0) (hdM : dMinus ≠ 0) (hdP : dPlus ≠ 0) :
    spinPartition T (F_bulk + F_imp) dMinus dPlus / spinPartition T F_bulk dMinus dPlus =
        Real.exp (-F_imp / T) ∧
      -T * Real.log (spinPartition T (F_bulk + F_imp) dMinus dPlus /
          spinPartition T F_bulk dMinus dPlus) = F_imp := by
  rw [spinPartition_def, spinPartition_def]
  have hrat : dMinus / dPlus ≠ 0 := div_ne_zero hdM hdP
  have hdiv : Real.exp (-(F_bulk + F_imp) / T) * (dMinus / dPlus) /
      (Real.exp (-F_bulk / T) * (dMinus / dPlus)) = Real.exp (-F_imp / T) := by
    rw [mul_div_mul_right _ _ hrat, ← Real.exp_sub]
    congr 1; ring
  refine ⟨hdiv, ?_⟩
  rw [hdiv, Real.log_exp]
  field_simp [hT]

/-- Boundary-degeneracy / Affleck–Ludwig entropy identity (`main.tex:198`): writing
`F_imp(T) = -T ln g_imp(T)` gives `S_imp(T) = ln g_imp(T) + T ∂_T ln g_imp(T)`, collapsing to
`ln g_imp(T)` at any stationary point where `deriv g_imp T = 0`. -/
theorem boundaryDegeneracy_entropy_eq {g_imp : ℝ → ℝ} {T : ℝ}
    (hg_pos : 0 < g_imp T) (hg_diff : DifferentiableAt ℝ g_imp T) :
    impurityEntropy (fun t ↦ -t * Real.log (g_imp t)) T =
        Real.log (g_imp T) + T * deriv (fun t ↦ Real.log (g_imp t)) T ∧
      (deriv g_imp T = 0 →
        impurityEntropy (fun t ↦ -t * Real.log (g_imp t)) T = Real.log (g_imp T)) := by
  have hlog : HasDerivAt (fun t ↦ Real.log (g_imp t)) (deriv g_imp T / g_imp T) T :=
    hg_diff.hasDerivAt.log hg_pos.ne'
  have hF : HasDerivAt (fun t ↦ -t * Real.log (g_imp t))
      ((-1) * Real.log (g_imp T) + (-T) * deriv (fun t ↦ Real.log (g_imp t)) T) T := by
    simpa only [hlog.deriv] using (hasDerivAt_neg T).fun_mul hlog
  have hS : impurityEntropy (fun t ↦ -t * Real.log (g_imp t)) T =
      Real.log (g_imp T) + T * deriv (fun t ↦ Real.log (g_imp t)) T := by
    rw [impurityEntropy_def, hF.deriv]; ring
  refine ⟨hS, fun hstat ↦ ?_⟩
  rw [hS, hlog.deriv, hstat, zero_div, mul_zero, add_zero]

end Papers.arxiv_2508_19330

end

end
