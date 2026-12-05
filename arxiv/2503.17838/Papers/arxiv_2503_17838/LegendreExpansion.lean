module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haozhe Shu, Mingpei Lin, "Analysis of
   pitchfork bifurcations and symmetry breaking in the elliptic restricted three-body problem",
   arXiv:2503.17838, https://arxiv.org/abs/2503.17838. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17838.Model
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Recurrent Legendre Polynomial Expansion of the ERTBP

This module formalizes the recurrent homogeneous Legendre polynomial expansion of the spatial
elliptic restricted three-body problem near the collinear libration points `L_1, L_2, L_3` in
Section 2 (`\label{sec2}`, `main.tex:123–153`) of Haozhe Shu and Mingpei Lin,
*Analysis of pitchfork bifurcations and symmetry breaking in the elliptic restricted three-body
problem* (`arXiv:2503.17838`). All proofs hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_17838.legendreT` and `Papers.arxiv_2503_17838.legendreR`: three-variable
  recurrent homogeneous polynomial sequences `T_n(x, y, z)` and `R_n(x, y, z)`.
* `Papers.arxiv_2503_17838.legendreT_eq_rho_pow_aeval_legendre` and
  `Papers.arxiv_2503_17838.legendreR_eq_neg_rho_pow_aeval_derivative_legendre`: radial-angular
  identities connecting `T_n` and `R_n` to `Polynomial.legendre` and its derivative.
* `Papers.arxiv_2503_17838.hasDerivAt_legendreT_x`, `hasDerivAt_legendreT_y`,
  `hasDerivAt_legendreT_z`, and `transverse_mul_legendreR`: exact partial-derivative and
  transverse algebraic identities valid for all `(x, y, z) \in \mathbb{R}^3`.
* `Papers.arxiv_2503_17838.hasSum_keplerFactor`, `hasSum_legendreT`, `hasSum_succ_mul_legendreT`,
  and `hasSum_legendreR`: convergent Keplerian and multipole generating series.
* `Papers.arxiv_2503_17838.localConvRadius`, `IsExpandedERTBPSolution`, and
  `isLocalERTBPSolution_iff_isExpandedERTBPSolution`: equivalence between the centered differential
  system and its infinite-series expansion.

## Source correspondence

* Recurrent polynomial sequences `T_n, R_n` (`main.tex:135–146`): `legendreT`, `legendreR`,
  `legendreT_rec`, `legendreR_rec`, `legendreT_two`, `legendreT_three`, `legendreR_two`.
* Generating expansions and recurrent ERTBP system (`main.tex:124–133`):
  `hasSum_keplerFactor`, `keplerFactor_sub_one_eq_tsum`, `hasSum_legendreT`,
  `hasSum_succ_mul_legendreT`, `hasSum_legendreR`, `localConvRadius`,
  `IsExpandedERTBPSolution`, `isLocalERTBPSolution_iff_isExpandedERTBPSolution`.

## Formalization Notes

In `main.tex:130`, the first right-hand side series of the `z`-equation writes
`-c_2 z (-e)^i \cos^i f`, inherited from the omitted `+ z` term in `main.tex:118`. Transforming
`z'' + z = (1 / \gamma_i^2) \partial \Omega / \partial z` yields
`(1 - c_2) z (-e)^i \cos^i f`, matching the paper's own linearized `z`-equation in
`main.tex:165`. `IsExpandedERTBPSolution` uses `(1 - c_2) z`; see
`README.md#formalization-notes` and `Errata.lean`.
-/

public section

namespace Papers.arxiv_2503_17838

open Set PaperLib

/-! ### Recurrent homogeneous polynomials `T_n` and `R_n` -/

/-- Recurrent homogeneous polynomial `T_n(x, y, z)` of degree `n` in the multipole expansion of
the inverse distance `(1 - 2 x + x^2 + y^2 + z^2)^{-1/2}`. -/
noncomputable def legendreT : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, x, _, _ => x
  | n + 2, x, y, z =>
      ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) * x * legendreT (n + 1) x y z -
        (((n : ℝ) + 1) / ((n : ℝ) + 2)) * (x ^ 2 + y ^ 2 + z ^ 2) * legendreT n x y z

/-- Recurrent homogeneous polynomial `R_n(x, y, z)` of degree `n` governing the transverse
partial derivatives of `T_{n+2}(x, y, z)`. -/
noncomputable def legendreR : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => -1
  | 1, x, _, _ => -3 * x
  | n + 2, x, y, z =>
      ((2 * (n : ℝ) + 7) / ((n : ℝ) + 4)) * x * legendreR (n + 1) x y z -
        ((2 * (n : ℝ) + 6) / ((n : ℝ) + 4)) * legendreT (n + 2) x y z -
        (((n : ℝ) + 3) / ((n : ℝ) + 4)) * (x ^ 2 + y ^ 2 + z ^ 2) * legendreR n x y z

@[simp] theorem legendreT_zero (x y z : ℝ) : legendreT 0 x y z = 1 := by rfl
@[simp] theorem legendreT_one (x y z : ℝ) : legendreT 1 x y z = x := by rfl

@[simp]
theorem legendreT_add_two (n : ℕ) (x y z : ℝ) :
    legendreT (n + 2) x y z =
      ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) * x * legendreT (n + 1) x y z -
        (((n : ℝ) + 1) / ((n : ℝ) + 2)) * (x ^ 2 + y ^ 2 + z ^ 2) * legendreT n x y z := by rfl

@[simp] theorem legendreR_zero (x y z : ℝ) : legendreR 0 x y z = -1 := by rfl
@[simp] theorem legendreR_one (x y z : ℝ) : legendreR 1 x y z = -3 * x := by rfl

@[simp]
theorem legendreR_add_two (n : ℕ) (x y z : ℝ) :
    legendreR (n + 2) x y z =
      ((2 * (n : ℝ) + 7) / ((n : ℝ) + 4)) * x * legendreR (n + 1) x y z -
        ((2 * (n : ℝ) + 6) / ((n : ℝ) + 4)) * legendreT (n + 2) x y z -
        (((n : ℝ) + 3) / ((n : ℝ) + 4)) * (x ^ 2 + y ^ 2 + z ^ 2) * legendreR n x y z := by rfl

/-- Three-term recurrence relation for `legendreT` indexed by `n \ge 2`. -/
theorem legendreT_rec {n : ℕ} (hn : 2 ≤ n) (x y z : ℝ) :
    legendreT n x y z =
      ((2 * (n : ℝ) - 1) / (n : ℝ)) * x * legendreT (n - 1) x y z -
        (((n : ℝ) - 1) / (n : ℝ)) * (x ^ 2 + y ^ 2 + z ^ 2) * legendreT (n - 2) x y z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [legendreT_add_two, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
  push_cast; ring

/-- Three-term recurrence relation for `legendreR` indexed by `n \ge 2`. -/
theorem legendreR_rec {n : ℕ} (hn : 2 ≤ n) (x y z : ℝ) :
    legendreR n x y z =
      ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) * x * legendreR (n - 1) x y z -
        ((2 * (n : ℝ) + 2) / ((n : ℝ) + 2)) * legendreT n x y z -
        (((n : ℝ) + 1) / ((n : ℝ) + 2)) * (x ^ 2 + y ^ 2 + z ^ 2) * legendreR (n - 2) x y z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [legendreR_add_two, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
  push_cast; ring

/-- Explicit quadratic closed form `T_2(x, y, z) = x^2 - \frac{1}{2}(y^2 + z^2)`. -/
theorem legendreT_two (x y z : ℝ) :
    legendreT 2 x y z = x ^ 2 - (1 / 2) * (y ^ 2 + z ^ 2) := by
  rw [legendreT_add_two 0, legendreT_one, legendreT_zero]; norm_num; ring

/-- Explicit cubic closed form `T_3(x, y, z) = x^3 - \frac{3}{2} x (y^2 + z^2)`. -/
theorem legendreT_three (x y z : ℝ) :
    legendreT 3 x y z = x ^ 3 - (3 / 2) * x * (y ^ 2 + z ^ 2) := by
  rw [legendreT_add_two 1, legendreT_two, legendreT_one]; norm_num; ring

/-- Explicit quadratic closed form `R_2(x, y, z) = -6 x^2 + \frac{3}{2}(y^2 + z^2)`. -/
theorem legendreR_two (x y z : ℝ) :
    legendreR 2 x y z = -6 * x ^ 2 + (3 / 2) * (y ^ 2 + z ^ 2) := by
  rw [legendreR_add_two 0, legendreR_one, legendreR_zero, legendreT_two]; norm_num; ring

/-! ### Homogeneity, parity, Legendre polynomial bridge, and partial derivatives -/

private lemma nat_two_step_induction {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (hstep : ∀ n, P n → P (n + 1) → P (n + 2)) : ∀ n, P n := by
  have hpair : ∀ n, P n ∧ P (n + 1) := fun n ↦ by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ k ih => exact ⟨ih.2, hstep k ih.1 ih.2⟩
  exact fun n ↦ (hpair n).1

/-- `legendreT n` is homogeneous of degree `n`. -/
theorem legendreT_smul (n : ℕ) (t x y z : ℝ) :
    legendreT n (t * x) (t * y) (t * z) = t ^ n * legendreT n x y z := by
  induction n using nat_two_step_induction with
  | h0 => simp
  | h1 => simp
  | hstep k ih0 ih1 => simp only [legendreT_add_two, ih0, ih1]; ring

/-- `legendreR n` is homogeneous of degree `n`. -/
theorem legendreR_smul (n : ℕ) (t x y z : ℝ) :
    legendreR n (t * x) (t * y) (t * z) = t ^ n * legendreR n x y z := by
  induction n using nat_two_step_induction with
  | h0 => simp
  | h1 => simp; ring
  | hstep k ih0 ih1 => simp only [legendreR_add_two, ih0, ih1, legendreT_smul]; ring

@[simp]
theorem legendreT_neg_y (n : ℕ) (x y z : ℝ) : legendreT n x (-y) z = legendreT n x y z := by
  induction n using nat_two_step_induction <;> simp_all [legendreT_add_two]

@[simp]
theorem legendreT_neg_z (n : ℕ) (x y z : ℝ) : legendreT n x y (-z) = legendreT n x y z := by
  induction n using nat_two_step_induction <;> simp_all [legendreT_add_two]

@[simp]
theorem legendreR_neg_y (n : ℕ) (x y z : ℝ) : legendreR n x (-y) z = legendreR n x y z := by
  induction n using nat_two_step_induction <;> simp_all [legendreR_add_two]

@[simp]
theorem legendreR_neg_z (n : ℕ) (x y z : ℝ) : legendreR n x y (-z) = legendreR n x y z := by
  induction n using nat_two_step_induction <;> simp_all [legendreR_add_two]

theorem legendreT_neg_x (n : ℕ) (x y z : ℝ) :
    legendreT n (-x) y z = (-1 : ℝ) ^ n * legendreT n x y z := by
  simpa using legendreT_smul n (-1) x y z

theorem legendreR_neg_x (n : ℕ) (x y z : ℝ) :
    legendreR n (-x) y z = (-1 : ℝ) ^ n * legendreR n x y z := by
  simpa using legendreR_smul n (-1) x y z

theorem legendreT_swap_yz (n : ℕ) (x y z : ℝ) : legendreT n x z y = legendreT n x y z := by
  induction n using nat_two_step_induction with
  | h0 => simp
  | h1 => simp
  | hstep k ih0 ih1 => simp only [legendreT_add_two, ih0, ih1]; ring

theorem legendreR_swap_yz (n : ℕ) (x y z : ℝ) : legendreR n x z y = legendreR n x y z := by
  induction n using nat_two_step_induction with
  | h0 => simp
  | h1 => simp
  | hstep k ih0 ih1 => simp only [legendreR_add_two, ih0, ih1, legendreT_swap_yz]; ring

/-- Radial-angular representation `T_n(x, y, z) = \rho^n P_n(x / \rho)` in terms of the canonical
Legendre polynomial `Polynomial.legendre` for `\rho = \sqrt{x^2 + y^2 + z^2} > 0`. -/
theorem legendreT_eq_rho_pow_aeval_legendre (n : ℕ) {x y z : ℝ}
    (hpos : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    legendreT n x y z =
      (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) ^ n *
        Polynomial.aeval (x / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) (Polynomial.legendre n) := by
  set ρ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
  have hρne : ρ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hρsq : ρ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hpos.le
  induction n using nat_two_step_induction with
  | h0 => simp [Polynomial.legendre_zero]
  | h1 =>
    simp only [legendreT_one, pow_one, Polynomial.legendre_one, Polynomial.aeval_X]
    field_simp [hρne]
  | hstep k ih0 ih1 =>
    rw [legendreT_add_two, ih0, ih1, Polynomial.aeval_legendre_add_two_div, ← hρsq]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hρne, hk2]; ring

private lemma derivative_legendre_rec_add_three (n : ℕ) :
    Polynomial.C ((n : ℚ) + 4) * Polynomial.derivative (Polynomial.legendre (n + 3)) =
      Polynomial.C (2 * (n : ℚ) + 7) * Polynomial.X *
          Polynomial.derivative (Polynomial.legendre (n + 2)) +
        Polynomial.C (2 * (n : ℚ) + 6) * Polynomial.legendre (n + 2) -
        Polynomial.C ((n : ℚ) + 3) * Polynomial.derivative (Polynomial.legendre (n + 1)) := by
  have h1 := congr_arg Polynomial.derivative (Polynomial.legendre_mul_add_two (n + 1))
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X, mul_one, Nat.cast_add, Nat.cast_one] at h1
  have h2 := Polynomial.derivative_legendre_succ (n + 2)
  have h3 := Polynomial.derivative_legendre_add_two_sub_derivative_legendre (n + 1)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_mul, map_ofNat,
    map_one] at h1 h2 h3 ⊢
  linear_combination h1 + 2 * h2 - h3

/-- Radial-angular representation `R_n(x, y, z) = -\rho^n P'_{n+1}(x / \rho)` in terms of the
derivative of `Polynomial.legendre` for `\rho = \sqrt{x^2 + y^2 + z^2} > 0`. -/
theorem legendreR_eq_neg_rho_pow_aeval_derivative_legendre (n : ℕ) {x y z : ℝ}
    (hpos : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    legendreR n x y z =
      -(Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) ^ n *
        Polynomial.aeval (x / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))
          (Polynomial.derivative (Polynomial.legendre (n + 1))) := by
  set ρ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) with hρ_def
  have hρne : ρ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hρsq : ρ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hpos.le
  induction n using nat_two_step_induction with
  | h0 => simp [Polynomial.legendre_one]
  | h1 =>
    rw [legendreR_one, pow_one, show (1 + 1 : ℕ) = 2 from rfl, Polynomial.legendre_two,
      Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      zero_add, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
    simp only [Nat.reduceSub, pow_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
    push_cast; field_simp [hρne]
  | hstep k ih0 ih1 =>
    have hrec := congr_arg (Polynomial.aeval (x / ρ)) (derivative_legendre_rec_add_three k)
    simp only [map_mul, map_add, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_ratCast] at hrec
    push_cast at hrec
    have hk4 : (k : ℝ) + 4 ≠ 0 := by positivity
    have hdiv : Polynomial.aeval (x / ρ) (Polynomial.derivative (Polynomial.legendre (k + 3))) =
        ((2 * (k : ℝ) + 7) * (x / ρ) *
            Polynomial.aeval (x / ρ) (Polynomial.derivative (Polynomial.legendre (k + 2))) +
          (2 * (k : ℝ) + 6) * Polynomial.aeval (x / ρ) (Polynomial.legendre (k + 2)) -
          ((k : ℝ) + 3) *
            Polynomial.aeval (x / ρ) (Polynomial.derivative (Polynomial.legendre (k + 1)))) /
          ((k : ℝ) + 4) := by rw [eq_div_iff hk4, mul_comm, hrec]
    have hT := legendreT_eq_rho_pow_aeval_legendre (k + 2) hpos
    rw [← hρ_def] at hT
    rw [legendreR_add_two, ih0, ih1, hT, ← hρsq]
    change _ = -ρ ^ (k + 2) *
      Polynomial.aeval (x / ρ) (Polynomial.derivative (Polynomial.legendre (k + 3)))
    rw [hdiv]; field_simp [hρne, hk4]; ring

/-- Exact partial derivative `\partial_x T_{n+1}(x, y, z) = (n + 1) T_n(x, y, z)` for all
`(x, y, z) \in \mathbb{R}^3`. -/
theorem hasDerivAt_legendreT_x (n : ℕ) (x y z : ℝ) :
    HasDerivAt (fun u ↦ legendreT (n + 1) u y z) (((n : ℝ) + 1) * legendreT n x y z) x := by
  induction n using nat_two_step_induction generalizing x with
  | h0 => exact (hasDerivAt_id' x).congr_deriv (by simp)
  | h1 =>
    have hfun : (fun u ↦ legendreT 2 u y z) = fun u ↦ u ^ 2 - (1 / 2) * (y ^ 2 + z ^ 2) := by
      ext u; exact legendreT_two u y z
    rw [hfun]
    exact ((hasDerivAt_pow 2 x).sub_const _).congr_deriv (by norm_num)
  | hstep k ih0 ih1 =>
    have hd1 : HasDerivAt (fun u ↦ u * legendreT (k + 2) u y z)
        (1 * legendreT (k + 2) x y z + x * (((k : ℝ) + 2) * legendreT (k + 1) x y z)) x :=
      (hasDerivAt_id' x).mul ((ih1 x).congr_deriv (by push_cast; ring))
    have hr2 : HasDerivAt (fun u ↦ u ^ 2 + y ^ 2 + z ^ 2) (2 * x) x :=
      (((hasDerivAt_pow 2 x).add_const (y ^ 2)).add_const (z ^ 2)).congr_deriv (by norm_num)
    have hd2 := hr2.mul (ih0 x)
    have htot := (hd1.const_mul ((2 * ((k : ℝ) + 1) + 3) / (((k : ℝ) + 1) + 2))).sub
      (hd2.const_mul ((((k : ℝ) + 1) + 1) / (((k : ℝ) + 1) + 2)))
    have hfun : (fun u ↦ legendreT (k + 3) u y z) =
        fun u ↦ ((2 * ((k : ℝ) + 1) + 3) / (((k : ℝ) + 1) + 2)) * (u * legendreT (k + 2) u y z) -
          ((((k : ℝ) + 1) + 1) / (((k : ℝ) + 1) + 2)) *
            ((u ^ 2 + y ^ 2 + z ^ 2) * legendreT (k + 1) u y z) := by
      ext u
      simp only [show k + 3 = (k + 1) + 2 from rfl, legendreT_add_two, Nat.cast_add, Nat.cast_one,
        mul_assoc]
    rw [hfun]
    refine htot.congr_deriv ?_
    rw [legendreT_add_two]
    have hk3 : (k : ℝ) + 1 + 2 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp [hk3, hk2]; ring

/-- Exact partial derivative `\partial_y T_{n+2}(x, y, z) = y R_n(x, y, z)` for all
`(x, y, z) \in \mathbb{R}^3`. -/
theorem hasDerivAt_legendreT_y (n : ℕ) (x y z : ℝ) :
    HasDerivAt (fun v ↦ legendreT (n + 2) x v z) (y * legendreR n x y z) y := by
  induction n using nat_two_step_induction generalizing y with
  | h0 =>
    have hfun : (fun v ↦ legendreT 2 x v z) = fun v ↦ x ^ 2 - (1 / 2 : ℝ) * (v ^ 2 + z ^ 2) := by
      ext v; exact legendreT_two x v z
    rw [hfun]
    have hv : HasDerivAt (fun v ↦ v ^ 2 + z ^ 2) (2 * y) y :=
      ((hasDerivAt_pow 2 y).add_const (z ^ 2)).congr_deriv (by norm_num)
    exact ((hasDerivAt_const y (x ^ 2)).sub (hv.const_mul (1 / 2 : ℝ))).congr_deriv (by simp)
  | h1 =>
    have hfun : (fun v ↦ legendreT 3 x v z) =
        fun v ↦ x ^ 3 - (3 / 2 : ℝ) * x * (v ^ 2 + z ^ 2) := by
      ext v; exact legendreT_three x v z
    rw [hfun]
    have hv : HasDerivAt (fun v ↦ v ^ 2 + z ^ 2) (2 * y) y :=
      ((hasDerivAt_pow 2 y).add_const (z ^ 2)).congr_deriv (by norm_num)
    exact ((hasDerivAt_const y (x ^ 3)).sub (hv.const_mul ((3 / 2 : ℝ) * x))).congr_deriv
      (by simp; ring)
  | hstep k ih0 ih1 =>
    have hr2 : HasDerivAt (fun v ↦ x ^ 2 + v ^ 2 + z ^ 2) (2 * y) y :=
      (((hasDerivAt_pow 2 y).const_add (x ^ 2)).add_const (z ^ 2)).congr_deriv (by norm_num)
    have hd1 := (ih1 y).const_mul (((2 * ((k : ℝ) + 2) + 3) / (((k : ℝ) + 2) + 2)) * x)
    have hd2 := (hr2.mul (ih0 y)).const_mul ((((k : ℝ) + 2) + 1) / (((k : ℝ) + 2) + 2))
    have hfun : (fun v ↦ legendreT (k + 4) x v z) =
        fun v ↦ (((2 * ((k : ℝ) + 2) + 3) / (((k : ℝ) + 2) + 2)) * x) * legendreT (k + 3) x v z -
          ((((k : ℝ) + 2) + 1) / (((k : ℝ) + 2) + 2)) *
            ((x ^ 2 + v ^ 2 + z ^ 2) * legendreT (k + 2) x v z) := by
      ext v
      simp only [show k + 4 = (k + 2) + 2 from rfl, legendreT_add_two, Nat.cast_add,
        Nat.cast_ofNat, mul_assoc]
    rw [hfun]
    refine (hd1.sub hd2).congr_deriv ?_
    rw [legendreR_add_two]
    have hk4 : (k : ℝ) + 4 ≠ 0 := by positivity
    have hk4' : (k : ℝ) + 2 + 2 ≠ 0 := by positivity
    field_simp [hk4, hk4']; ring

/-- Exact partial derivative `\partial_z T_{n+2}(x, y, z) = z R_n(x, y, z)` for all
`(x, y, z) \in \mathbb{R}^3`. -/
theorem hasDerivAt_legendreT_z (n : ℕ) (x y z : ℝ) :
    HasDerivAt (fun w ↦ legendreT (n + 2) x y w) (z * legendreR n x y z) z := by
  have hfun : (fun w ↦ legendreT (n + 2) x y w) = fun w ↦ legendreT (n + 2) x w y := by
    ext w; exact (legendreT_swap_yz (n + 2) x y w).symm
  rw [hfun, ← legendreR_swap_yz n x y z]
  exact hasDerivAt_legendreT_y n x z y

/-- Algebraic identity expressing `(y^2 + z^2) R_n(x, y, z)` purely in terms of `T_{n+1}` and `T_n`
for all `(x, y, z) \in \mathbb{R}^3`. -/
theorem transverse_mul_legendreR (n : ℕ) (x y z : ℝ) :
    (y ^ 2 + z ^ 2) * legendreR n x y z =
      ((n : ℝ) + 1) *
        (x * legendreT (n + 1) x y z - (x ^ 2 + y ^ 2 + z ^ 2) * legendreT n x y z) := by
  induction n using nat_two_step_induction with
  | h0 => simp; ring
  | h1 => simp; ring
  | hstep k ih0 ih1 =>
    have h1 : (y ^ 2 + z ^ 2) * legendreR (k + 2) x y z =
        ((2 * (k : ℝ) + 7) / ((k : ℝ) + 4)) * x * ((y ^ 2 + z ^ 2) * legendreR (k + 1) x y z) -
          ((2 * (k : ℝ) + 6) / ((k : ℝ) + 4)) * (y ^ 2 + z ^ 2) * legendreT (k + 2) x y z -
          (((k : ℝ) + 3) / ((k : ℝ) + 4)) * (x ^ 2 + y ^ 2 + z ^ 2) *
            ((y ^ 2 + z ^ 2) * legendreR k x y z) := by rw [legendreR_add_two]; ring
    rw [h1, ih0, ih1]
    simp only [show k + 2 + 1 = (k + 1) + 2 from rfl, legendreT_add_two (k + 1),
      legendreT_add_two k, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hk3 : (k : ℝ) + 1 + 2 ≠ 0 := by positivity
    have hk4 : (k : ℝ) + 4 ≠ 0 := by positivity
    field_simp [hk2, hk3, hk4]; ring

/-! ### Keplerian and Legendre infinite-series expansions -/

/-- Geometric series expansion `(1 + e \cos f)^{-1} = \sum_{i \ge 0} (-e)^i \cos^i f` for
`|e| < 1`. -/
theorem hasSum_keplerFactor {e : ℝ} (he : |e| < 1) (f : ℝ) :
    HasSum (fun i : ℕ ↦ (-e) ^ i * (Real.cos f) ^ i) ((1 + e * Real.cos f)⁻¹) := by
  have hr : |(-e) * Real.cos f| < 1 := by
    calc |(-e) * Real.cos f| = |e| * |Real.cos f| := by rw [abs_mul, abs_neg]
      _ ≤ |e| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one f) (abs_nonneg e)
      _ < 1 := by linarith
  have hgeom := hasSum_geometric_of_abs_lt_one hr
  have hfun : (fun i : ℕ ↦ ((-e) * Real.cos f) ^ i) = fun i : ℕ ↦ (-e) ^ i * (Real.cos f) ^ i :=
    funext fun i ↦ mul_pow (-e) (Real.cos f) i
  have hrhs : (1 - (-e) * Real.cos f)⁻¹ = (1 + e * Real.cos f)⁻¹ := by ring_nf
  rwa [hfun, hrhs] at hgeom

/-- Shifted Keplerian series `(1 + e \cos f)^{-1} - 1 = \sum_{i \ge 1} (-e)^i \cos^i f` for
`|e| < 1`. -/
theorem keplerFactor_sub_one_eq_tsum {e : ℝ} (he : |e| < 1) (f : ℝ) :
    (1 + e * Real.cos f)⁻¹ - 1 = ∑' i : ℕ, (-e) ^ (i + 1) * (Real.cos f) ^ (i + 1) := by
  have hs := hasSum_keplerFactor he f
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add]; simp

private lemma abs_aeval_legendre_le_three_pow (n : ℕ) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    |Polynomial.aeval u (Polynomial.legendre n)| ≤ 3 ^ n := by
  have habs : |u| ≤ 1 := abs_le.mpr hu
  induction n using nat_two_step_induction with
  | h0 => simp [Polynomial.legendre_zero]
  | h1 => simp [Polynomial.legendre_one]; linarith
  | hstep k ih0 ih1 =>
    rw [Polynomial.aeval_legendre_add_two_div]
    have hc1_pos : 0 ≤ (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) := by positivity
    have hc1_le : (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hc2_pos : 0 ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
    have hc2_le : ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc |((2 * (k : ℝ) + 3) / ((k : ℝ) + 2)) * u *
            Polynomial.aeval u (Polynomial.legendre (k + 1)) -
          (((k : ℝ) + 1) / ((k : ℝ) + 2)) * Polynomial.aeval u (Polynomial.legendre k)|
        ≤ |((2 * (k : ℝ) + 3) / ((k : ℝ) + 2)) * u *
            Polynomial.aeval u (Polynomial.legendre (k + 1))| +
          |(((k : ℝ) + 1) / ((k : ℝ) + 2)) * Polynomial.aeval u (Polynomial.legendre k)| :=
            abs_sub _ _
      _ = ((2 * (k : ℝ) + 3) / ((k : ℝ) + 2)) * |u| *
            |Polynomial.aeval u (Polynomial.legendre (k + 1))| +
          (((k : ℝ) + 1) / ((k : ℝ) + 2)) * |Polynomial.aeval u (Polynomial.legendre k)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc1_pos, abs_of_nonneg hc2_pos]
      _ ≤ 2 * 1 * (3 : ℝ) ^ (k + 1) + 1 * (3 : ℝ) ^ k := by gcongr
      _ ≤ (3 : ℝ) ^ (k + 2) := by
            have : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := pow_succ' 3 k
            have : (3 : ℝ) ^ (k + 2) = 9 * (3 : ℝ) ^ k := by ring
            have : 0 ≤ (3 : ℝ) ^ k := by positivity
            linarith

private lemma summable_linear_mul_legendre_shift {u t : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (ht : |t| < 1 / 3) (a b : ℝ) (k : ℕ) :
    Summable (fun n : ℕ ↦
      (a * (n : ℝ) + b) * Polynomial.aeval u (Polynomial.legendre (n + k)) * t ^ n) := by
  have hr : ‖(3 * |t| : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  set C := (|a| + |b|) * (3 : ℝ) ^ k
  have hbase : Summable (fun n : ℕ ↦ C * (((n + 1).choose 1 : ℝ) * (3 * |t|) ^ n)) :=
    (summable_choose_mul_geometric_of_norm_lt_one 1 hr).mul_left C
  refine Summable.of_norm_bounded hbase (fun n ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.choose_one_right, Nat.cast_add,
    Nat.cast_one]
  have hlin : |a * (n : ℝ) + b| ≤ (|a| + |b|) * ((n : ℝ) + 1) := by
    have h1 : |a * (n : ℝ) + b| ≤ |a| * (n : ℝ) + |b| := by
      calc |a * (n : ℝ) + b| ≤ |a * (n : ℝ)| + |b| := abs_add_le _ _
        _ = |a| * (n : ℝ) + |b| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    nlinarith [abs_nonneg a, abs_nonneg b, Nat.cast_nonneg (α := ℝ) n]
  have hb := abs_aeval_legendre_le_three_pow (n + k) hu
  calc |a * (n : ℝ) + b| * |Polynomial.aeval u (Polynomial.legendre (n + k))| * |t| ^ n
      ≤ ((|a| + |b|) * ((n : ℝ) + 1)) * (3 : ℝ) ^ (n + k) * |t| ^ n := by gcongr
    _ = C * (((n : ℝ) + 1) * (3 * |t|) ^ n) := by dsimp [C]; rw [pow_add, mul_pow]; ring

private lemma summable_aeval_legendre_mul_pow {u t : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (ht : |t| < 1 / 3) :
    Summable (fun n : ℕ ↦ Polynomial.aeval u (Polynomial.legendre n) * t ^ n) :=
  (summable_linear_mul_legendre_shift hu ht 0 1 0).congr (fun n ↦ by simp)

private lemma summable_succ_mul_aeval_legendre_succ_mul_pow {u t : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (ht : |t| < 1 / 3) :
    Summable (fun n : ℕ ↦
      ((n : ℝ) + 1) * Polynomial.aeval u (Polynomial.legendre (n + 1)) * t ^ n) :=
  (summable_linear_mul_legendre_shift hu ht 1 1 1).congr (fun n ↦ by simp)

private lemma hasDerivAt_legendreGenFun {u t : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Ioo (-1 / 3 : ℝ) (1 / 3)) :
    HasDerivAt (fun z ↦ ∑' n : ℕ, Polynomial.aeval u (Polynomial.legendre n) * z ^ n)
      (∑' n : ℕ, ((n : ℝ) + 1) * Polynomial.aeval u (Polynomial.legendre (n + 1)) * t ^ n) t := by
  have ht_abs : |t| < 1 / 3 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
  set r : ℝ := (|t| + 1 / 3) / 2 with hr_def
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 / 3 := by linarith [hr_def]
  have h3r : ‖(3 * r : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  have ht_mem : t ∈ Ioo (-r) r := abs_lt.mp (by linarith [hr_def])
  have h0_mem : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr_pos⟩
  have hmaj : Summable (fun n : ℕ ↦ (3 : ℝ) * (((n + 1).choose 1 : ℝ) * (3 * r) ^ n)) :=
    (summable_choose_mul_geometric_of_norm_lt_one 1 h3r).mul_left 3
  have hshift := hasDerivAt_tsum_of_isPreconnected (t := Ioo (-r) r)
    (g := fun n z ↦ Polynomial.aeval u (Polynomial.legendre (n + 1)) * z ^ (n + 1))
    (g' := fun n z ↦ ((n : ℝ) + 1) * Polynomial.aeval u (Polynomial.legendre (n + 1)) * z ^ n)
    hmaj isOpen_Ioo isPreconnected_Ioo
    (fun n z _ ↦ ((hasDerivAt_pow (n + 1) z).const_mul _).congr_deriv (by push_cast; ring))
    (fun n z hz ↦ by
      have hz_abs : |z| ≤ r := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1),
        Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
      have hb := abs_aeval_legendre_le_three_pow (n + 1) hu
      calc ((n : ℝ) + 1) * |Polynomial.aeval u (Polynomial.legendre (n + 1))| * |z| ^ n
          ≤ ((n : ℝ) + 1) * (3 : ℝ) ^ (n + 1) * r ^ n := by gcongr
        _ = (3 : ℝ) * (((n : ℝ) + 1) * (3 * r) ^ n) := by rw [pow_succ', mul_pow]; ring)
    h0_mem (by simp) ht_mem
  refine (hshift.const_add (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with z hz
  have hz_abs : |z| < 1 / 3 := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rw [(summable_aeval_legendre_mul_pow hu hz_abs).tsum_eq_zero_add]
  simp [Polynomial.legendre_zero]

private lemma legendreGenFun_ode {u t : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (ht : |t| < 1 / 3) :
    (1 - 2 * u * t + t ^ 2) *
        (∑' n : ℕ, ((n : ℝ) + 1) * Polynomial.aeval u (Polynomial.legendre (n + 1)) * t ^ n) +
      (t - u) * (∑' n : ℕ, Polynomial.aeval u (Polynomial.legendre n) * t ^ n) = 0 := by
  set P : ℕ → ℝ := fun n ↦ Polynomial.aeval u (Polynomial.legendre n)
  have hP0 : P 0 = 1 := by simp [P, Polynomial.legendre_zero]
  have hP1 : P 1 = u := by simp [P, Polynomial.legendre_one]
  have hs0 : Summable (fun n : ℕ ↦ P n * t ^ n) := summable_aeval_legendre_mul_pow hu ht
  have hs1 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * P (n + 1) * t ^ n) :=
    summable_succ_mul_aeval_legendre_succ_mul_pow hu ht
  have hs_shift0 : Summable (fun n : ℕ ↦ P (n + 1) * t ^ n) :=
    (summable_linear_mul_legendre_shift hu ht 0 1 1).congr (fun n ↦ by simp [P])
  have hs_shift1 : Summable (fun n : ℕ ↦ ((n : ℝ) + 2) * P (n + 2) * t ^ n) :=
    (summable_linear_mul_legendre_shift hu ht 1 2 2).congr (fun n ↦ by simp [P])
  have hs_n : Summable (fun n : ℕ ↦ (n : ℝ) * P n * t ^ n) :=
    (summable_linear_mul_legendre_shift hu ht 1 0 0).congr (fun n ↦ by simp [P])
  have hg_peel : (∑' n : ℕ, P n * t ^ n) = 1 + t * ∑' n : ℕ, P (n + 1) * t ^ n := by
    rw [hs0.tsum_eq_zero_add, hP0, pow_zero, mul_one, ← tsum_mul_left]
    exact congr_arg _ (tsum_congr fun n ↦ by ring)
  have hgp_peel : (∑' n : ℕ, ((n : ℝ) + 1) * P (n + 1) * t ^ n) =
      u + t * ∑' n : ℕ, ((n : ℝ) + 2) * P (n + 2) * t ^ n := by
    rw [hs1.tsum_eq_zero_add, Nat.cast_zero, zero_add, one_mul, hP1, pow_zero, mul_one,
      ← tsum_mul_left]
    exact congr_arg _ (tsum_congr fun n ↦ by push_cast; ring)
  have htgp : t * (∑' n : ℕ, ((n : ℝ) + 1) * P (n + 1) * t ^ n) =
      ∑' n : ℕ, (n : ℝ) * P n * t ^ n := by
    rw [hs_n.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_mul, zero_add, ← tsum_mul_left]
    exact (tsum_congr fun n ↦ by push_cast; ring).symm
  have hcomb : (1 - 2 * u * t + t ^ 2) * (∑' n : ℕ, ((n : ℝ) + 1) * P (n + 1) * t ^ n) +
        (t - u) * (∑' n : ℕ, P n * t ^ n) =
      t * ((∑' n : ℕ, ((n : ℝ) + 2) * P (n + 2) * t ^ n) +
        ((-2 * u) * ∑' n : ℕ, ((n : ℝ) + 1) * P (n + 1) * t ^ n) +
        (∑' n : ℕ, (n : ℝ) * P n * t ^ n) + (∑' n : ℕ, P n * t ^ n) +
        ((-u) * ∑' n : ℕ, P (n + 1) * t ^ n)) := by
    linear_combination hgp_peel + t * htgp - u * hg_peel
  rw [hcomb, ← tsum_mul_left, ← tsum_mul_left]
  have hs_a := hs_shift1.add (hs1.mul_left (-2 * u))
  have hs_b := hs_a.add hs_n
  have hs_c := hs_b.add hs0
  rw [← hs_shift1.tsum_add (hs1.mul_left (-2 * u)), ← hs_a.tsum_add hs_n,
    ← hs_b.tsum_add hs0, ← hs_c.tsum_add (hs_shift0.mul_left (-u))]
  have hzero : ∀ n : ℕ, (((n : ℝ) + 2) * P (n + 2) * t ^ n +
      (-2 * u) * (((n : ℝ) + 1) * P (n + 1) * t ^ n) +
      (n : ℝ) * P n * t ^ n + P n * t ^ n + (-u) * (P (n + 1) * t ^ n)) = 0 := fun n ↦ by
    have hrec := Polynomial.aeval_legendre_mul_add_two n u
    dsimp [P]; linear_combination t ^ n * hrec
  rw [tsum_congr hzero, tsum_zero, mul_zero]

private lemma legendre_quad_pos {u z : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (hz : |z| < 1 / 3) :
    0 < 1 - 2 * u * z + z ^ 2 := by
  have huz : u * z ≤ 1 / 3 := by
    calc u * z ≤ |u * z| := le_abs_self _
      _ = |u| * |z| := abs_mul u z
      _ ≤ 1 * (1 / 3) := mul_le_mul (abs_le.mpr hu) hz.le (abs_nonneg z) zero_le_one
      _ = 1 / 3 := one_mul _
  nlinarith [sq_nonneg z]

private lemma sqrt_pow_three {q : ℝ} (hq : 0 ≤ q) :
    (Real.sqrt q) ^ 3 = q * Real.sqrt q := by
  calc (Real.sqrt q) ^ 3 = (Real.sqrt q) ^ 2 * Real.sqrt q := by ring
    _ = q * Real.sqrt q := by rw [Real.sq_sqrt hq]

/-- Generating function `∑' n, P_n(u) t^n = (1 - 2 u t + t^2)^{-1/2}` for `u ∈ [-1, 1]` and
`|t| < 1 / 3`. -/
theorem hasSum_aeval_legendre_mul_pow {u t : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (ht : |t| < 1 / 3) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval u (Polynomial.legendre n) * t ^ n)
      ((Real.sqrt (1 - 2 * u * t + t ^ 2))⁻¹) := by
  let g : ℝ → ℝ := fun z ↦ ∑' n : ℕ, Polynomial.aeval u (Polynomial.legendre n) * z ^ n
  let H : ℝ → ℝ := fun z ↦ Real.sqrt (1 - 2 * u * z + z ^ 2) * g z
  have hH_deriv : ∀ z ∈ Ioo (-1 / 3 : ℝ) (1 / 3), HasDerivAt H 0 z := fun z hz ↦ by
    have hz_abs : |z| < 1 / 3 := abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩
    have hq_pos : 0 < 1 - 2 * u * z + z ^ 2 := legendre_quad_pos hu hz_abs
    have hsqrt_pos : 0 < Real.sqrt (1 - 2 * u * z + z ^ 2) := Real.sqrt_pos.mpr hq_pos
    have hq_d : HasDerivAt (fun w ↦ 1 - 2 * u * w + w ^ 2) (2 * z - 2 * u) z :=
      (((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id' z).const_mul (2 * u))).add
        (hasDerivAt_pow 2 z)).congr_deriv (by norm_num; ring)
    have hsqrt_d : HasDerivAt (fun w ↦ Real.sqrt (1 - 2 * u * w + w ^ 2))
        ((z - u) / Real.sqrt (1 - 2 * u * z + z ^ 2)) z :=
      (hq_d.sqrt hq_pos.ne').congr_deriv (by field_simp [hsqrt_pos.ne'])
    refine (hsqrt_d.mul (hasDerivAt_legendreGenFun hu hz)).congr_deriv ?_
    have hode := legendreGenFun_ode hu hz_abs
    apply mul_left_cancel₀ hsqrt_pos.ne'
    calc Real.sqrt (1 - 2 * u * z + z ^ 2) *
          ((z - u) / Real.sqrt (1 - 2 * u * z + z ^ 2) * g z +
            Real.sqrt (1 - 2 * u * z + z ^ 2) *
              (∑' n : ℕ, ((n : ℝ) + 1) *
                Polynomial.aeval u (Polynomial.legendre (n + 1)) * z ^ n))
        = (1 - 2 * u * z + z ^ 2) *
            (∑' n : ℕ, ((n : ℝ) + 1) *
              Polynomial.aeval u (Polynomial.legendre (n + 1)) * z ^ n) +
          (z - u) * g z := by
            field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt hq_pos.le]; ring
      _ = Real.sqrt (1 - 2 * u * z + z ^ 2) * 0 := by rw [hode, mul_zero]
  have hdiff : DifferentiableOn ℝ H (Ioo (-1 / 3 : ℝ) (1 / 3)) :=
    fun z hz ↦ (hH_deriv z hz).differentiableAt.differentiableWithinAt
  have ht_mem : t ∈ Ioo (-1 / 3 : ℝ) (1 / 3) := ⟨by linarith [(abs_lt.mp ht).1], (abs_lt.mp ht).2⟩
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff
    (fun z hz ↦ (hH_deriv z hz).deriv) ht_mem (by norm_num : (0 : ℝ) ∈ Ioo (-1 / 3) (1 / 3))
  have hH0 : H 0 = 1 := by
    dsimp [H, g]
    rw [(summable_aeval_legendre_mul_pow hu (by norm_num)).tsum_eq_zero_add]
    simp [Polynomial.legendre_zero]
  rw [← eq_inv_of_mul_eq_one_right (hconst.trans hH0)]
  exact (summable_aeval_legendre_mul_pow hu ht).hasSum

/-- Differentiated Legendre generating function
`∑' n, (n + 1) P_{n+1}(u) t^n = (u - t) / (1 - 2 u t + t^2)^{3/2}` for `u ∈ [-1, 1]` and
`|t| < 1 / 3`. -/
theorem hasSum_succ_mul_aeval_legendre_succ_mul_pow {u t : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (ht : |t| < 1 / 3) :
    HasSum (fun n : ℕ ↦
      ((n : ℝ) + 1) * Polynomial.aeval u (Polynomial.legendre (n + 1)) * t ^ n)
      ((u - t) / (Real.sqrt (1 - 2 * u * t + t ^ 2)) ^ 3) := by
  have hs := summable_succ_mul_aeval_legendre_succ_mul_pow hu ht
  have hode := legendreGenFun_ode hu ht
  rw [(hasSum_aeval_legendre_mul_pow hu ht).tsum_eq] at hode
  have hq_pos : 0 < 1 - 2 * u * t + t ^ 2 := legendre_quad_pos hu ht
  have hsqrt_ne : Real.sqrt (1 - 2 * u * t + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  have hval : (∑' n : ℕ,
      ((n : ℝ) + 1) * Polynomial.aeval u (Polynomial.legendre (n + 1)) * t ^ n) =
      (u - t) / (Real.sqrt (1 - 2 * u * t + t ^ 2)) ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hsqrt_ne), sqrt_pow_three hq_pos.le]
    have h1 : (1 - 2 * u * t + t ^ 2) *
        (∑' n : ℕ, ((n : ℝ) + 1) * Polynomial.aeval u (Polynomial.legendre (n + 1)) * t ^ n) =
        (u - t) * (Real.sqrt (1 - 2 * u * t + t ^ 2))⁻¹ := by linarith
    calc (∑' n : ℕ, ((n : ℝ) + 1) * Polynomial.aeval u (Polynomial.legendre (n + 1)) * t ^ n) *
          ((1 - 2 * u * t + t ^ 2) * Real.sqrt (1 - 2 * u * t + t ^ 2))
        = ((1 - 2 * u * t + t ^ 2) *
            (∑' n : ℕ, ((n : ℝ) + 1) *
              Polynomial.aeval u (Polynomial.legendre (n + 1)) * t ^ n)) *
          Real.sqrt (1 - 2 * u * t + t ^ 2) := by ring
      _ = (u - t) *
          ((Real.sqrt (1 - 2 * u * t + t ^ 2))⁻¹ * Real.sqrt (1 - 2 * u * t + t ^ 2)) := by
          rw [h1]; ring
      _ = u - t := by rw [inv_mul_cancel₀ hsqrt_ne, mul_one]
  rw [← hval]
  exact hs.hasSum

private lemma spherical_ball_props {x y z : ℝ} (hr : x ^ 2 + y ^ 2 + z ^ 2 < (1 / 3) ^ 2)
    (hpos : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    let ρ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
    0 < ρ ∧ ρ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧ |ρ| < 1 / 3 ∧ x / ρ ∈ Icc (-1 : ℝ) 1 ∧
      1 - 2 * (x / ρ) * ρ + ρ ^ 2 = (1 - x) ^ 2 + y ^ 2 + z ^ 2 := by
  set ρ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hpos
  have hρ_sq : ρ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hpos.le
  have hρ_lt : |ρ| < 1 / 3 := by rw [abs_of_pos hρ_pos]; nlinarith [sq_nonneg (1 / 3 - ρ)]
  have hu : x / ρ ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, le_div_iff₀ hρ_pos, div_le_iff₀ hρ_pos]
    have : x ^ 2 ≤ ρ ^ 2 := by rw [hρ_sq]; nlinarith [sq_nonneg y, sq_nonneg z]
    exact ⟨by nlinarith [sq_nonneg (x + ρ)], by nlinarith [sq_nonneg (ρ - x)]⟩
  have hq : 1 - 2 * (x / ρ) * ρ + ρ ^ 2 = (1 - x) ^ 2 + y ^ 2 + z ^ 2 := by
    field_simp [hρ_pos.ne']; rw [hρ_sq]; ring
  exact ⟨hρ_pos, hρ_sq, hρ_lt, hu, hq⟩

private lemma one_sub_sq_pos_of_lt_third_sq {x y z : ℝ}
    (hr : x ^ 2 + y ^ 2 + z ^ 2 < (1 / 3) ^ 2) :
    0 < (1 - x) ^ 2 + y ^ 2 + z ^ 2 := by
  have hx : 0 < 1 - x := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  positivity

/-- Multipole expansion `∑' n, T_n(x, y, z) = ((1 - x)^2 + y^2 + z^2)^{-1/2}` for
`x^2 + y^2 + z^2 < (1 / 3)^2`. -/
theorem hasSum_legendreT {x y z : ℝ} (hr : x ^ 2 + y ^ 2 + z ^ 2 < (1 / 3) ^ 2) :
    HasSum (fun n : ℕ ↦ legendreT n x y z) ((Real.sqrt ((1 - x) ^ 2 + y ^ 2 + z ^ 2))⁻¹) := by
  by_cases h0 : x ^ 2 + y ^ 2 + z ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    subst hx hy hz
    have hfun : (fun n : ℕ ↦ legendreT n 0 0 0) = fun n : ℕ ↦ if n = 0 then 1 else 0 := by
      ext n; rcases n with _ | m
      · simp
      · have h := legendreT_smul (m + 1) 0 0 0 0
        rw [mul_zero, zero_pow (Nat.succ_ne_zero m), zero_mul] at h; simp [h]
    rw [hfun]; simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  · have hpos : 0 < x ^ 2 + y ^ 2 + z ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    obtain ⟨_, _, hρ_lt, hu, hq⟩ := spherical_ball_props hr hpos
    have hgen := hasSum_aeval_legendre_mul_pow hu hρ_lt
    rw [hq] at hgen
    exact hgen.congr_fun fun n ↦ by rw [legendreT_eq_rho_pow_aeval_legendre n hpos, mul_comm]

private lemma hasSum_succ_mul_legendreT_succ {x y z : ℝ}
    (hr : x ^ 2 + y ^ 2 + z ^ 2 < (1 / 3) ^ 2) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * legendreT (n + 1) x y z)
      ((x - (x ^ 2 + y ^ 2 + z ^ 2)) / (Real.sqrt ((1 - x) ^ 2 + y ^ 2 + z ^ 2)) ^ 3) := by
  by_cases h0 : x ^ 2 + y ^ 2 + z ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    subst hx hy hz
    have hfun : (fun n : ℕ ↦ ((n : ℝ) + 1) * legendreT (n + 1) 0 0 0) = fun _ ↦ 0 := by
      ext n; have h := legendreT_smul (n + 1) 0 0 0 0
      rw [mul_zero, zero_pow (Nat.succ_ne_zero n), zero_mul] at h; rw [h, mul_zero]
    rw [hfun, show ((0 : ℝ) - (0 ^ 2 + 0 ^ 2 + 0 ^ 2)) /
      (Real.sqrt ((1 - 0) ^ 2 + 0 ^ 2 + 0 ^ 2)) ^ 3 = 0 by norm_num]
    exact hasSum_zero
  · have hpos : 0 < x ^ 2 + y ^ 2 + z ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    set ρ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) with hρ_def
    obtain ⟨hρ_pos, hρ_sq, hρ_lt, hu, hq⟩ := spherical_ball_props hr hpos
    have hgen := (hasSum_succ_mul_aeval_legendre_succ_mul_pow hu hρ_lt).mul_left ρ
    have hrhs : ρ * ((x / ρ - ρ) / (Real.sqrt ((1 - x) ^ 2 + y ^ 2 + z ^ 2)) ^ 3) =
        (x - (x ^ 2 + y ^ 2 + z ^ 2)) / (Real.sqrt ((1 - x) ^ 2 + y ^ 2 + z ^ 2)) ^ 3 := by
      rw [← mul_div_assoc, mul_sub, mul_div_cancel₀ x hρ_pos.ne', ← sq, hρ_sq]
    rw [hq, hrhs] at hgen
    refine hgen.congr_fun fun n ↦ ?_
    have hT := legendreT_eq_rho_pow_aeval_legendre (n + 1) hpos
    rw [← hρ_def] at hT; rw [hT]; ring

/-- Axial force multipole expansion
`∑' n, (n + 1) T_n(x, y, z) = (1 - x) / ((1 - x)^2 + y^2 + z^2)^{3/2}` for
`x^2 + y^2 + z^2 < (1 / 3)^2`. -/
theorem hasSum_succ_mul_legendreT {x y z : ℝ} (hr : x ^ 2 + y ^ 2 + z ^ 2 < (1 / 3) ^ 2) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * legendreT n x y z)
      ((1 - x) / (Real.sqrt ((1 - x) ^ 2 + y ^ 2 + z ^ 2)) ^ 3) := by
  have h2shifted : HasSum (fun n : ℕ ↦ (n : ℝ) * legendreT n x y z)
      ((x - (x ^ 2 + y ^ 2 + z ^ 2)) / (Real.sqrt ((1 - x) ^ 2 + y ^ 2 + z ^ 2)) ^ 3) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    exact (hasSum_succ_mul_legendreT_succ hr).congr_fun fun n ↦ by push_cast; ring
  have hsum := (hasSum_legendreT hr).add h2shifted
  have hq_pos := one_sub_sq_pos_of_lt_third_sq hr
  have hsqrt_ne : Real.sqrt ((1 - x) ^ 2 + y ^ 2 + z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  have hrhs : (Real.sqrt ((1 - x) ^ 2 + y ^ 2 + z ^ 2))⁻¹ +
        (x - (x ^ 2 + y ^ 2 + z ^ 2)) / (Real.sqrt ((1 - x) ^ 2 + y ^ 2 + z ^ 2)) ^ 3 =
      (1 - x) / (Real.sqrt ((1 - x) ^ 2 + y ^ 2 + z ^ 2)) ^ 3 := by
    rw [sqrt_pow_three hq_pos.le]; field_simp [hsqrt_ne, hq_pos.ne']; ring
  rw [hrhs] at hsum
  exact hsum.congr_fun fun n ↦ by ring

private lemma legendreT_axis (n : ℕ) (x : ℝ) : legendreT n x 0 0 = x ^ n := by
  induction n using nat_two_step_induction with
  | h0 => simp
  | h1 => simp
  | hstep k ih0 ih1 =>
    rw [legendreT_add_two, ih0, ih1]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hk2]; ring

private lemma choose_add_two_two (n : ℕ) :
    ((n + 2).choose 2 : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.cast_add, ih]
    push_cast; ring

private lemma legendreR_axis (n : ℕ) (x : ℝ) :
    legendreR n x 0 0 = -(((n + 2).choose 2 : ℝ) * x ^ n) := by
  induction n using nat_two_step_induction with
  | h0 => norm_num
  | h1 => norm_num
  | hstep k ih0 ih1 =>
    rw [legendreR_add_two, ih0, ih1, legendreT_axis (k + 2) x, choose_add_two_two (k + 2),
      choose_add_two_two (k + 1), choose_add_two_two k]
    have hk4 : (k : ℝ) + 4 ≠ 0 := by positivity
    push_cast; field_simp [hk4]; ring

/-- Transverse force multipole expansion
`∑' n, R_n(x, y, z) = -1 / ((1 - x)^2 + y^2 + z^2)^{3/2}` for `x^2 + y^2 + z^2 < (1 / 3)^2`. -/
theorem hasSum_legendreR {x y z : ℝ} (hr : x ^ 2 + y ^ 2 + z ^ 2 < (1 / 3) ^ 2) :
    HasSum (fun n : ℕ ↦ legendreR n x y z)
      (-1 / (Real.sqrt ((1 - x) ^ 2 + y ^ 2 + z ^ 2)) ^ 3) := by
  by_cases htr : y ^ 2 + z ^ 2 = 0
  · have hy : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    subst hy hz
    have hx_abs : ‖x‖ < 1 := by rw [Real.norm_eq_abs]; nlinarith [sq_abs x, abs_nonneg x]
    have h1mx : 0 < 1 - x := by rw [Real.norm_eq_abs] at hx_abs; linarith [(abs_lt.mp hx_abs).2]
    have hch := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hx_abs).neg
    rw [show Real.sqrt ((1 - x) ^ 2 + 0 ^ 2 + 0 ^ 2) = 1 - x by simp [Real.sqrt_sq h1mx.le]]
    exact (hch.congr_fun fun n ↦ legendreR_axis n x).trans_eq (by ring)
  · have htr_pos : 0 < y ^ 2 + z ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm htr)
    have hcomb := (((hasSum_succ_mul_legendreT_succ hr).mul_left x).sub
      ((hasSum_succ_mul_legendreT hr).mul_left (x ^ 2 + y ^ 2 + z ^ 2))).mul_left (y ^ 2 + z ^ 2)⁻¹
    have hrhs : (y ^ 2 + z ^ 2)⁻¹ *
          (x * ((x - (x ^ 2 + y ^ 2 + z ^ 2)) /
              (Real.sqrt ((1 - x) ^ 2 + y ^ 2 + z ^ 2)) ^ 3) -
            (x ^ 2 + y ^ 2 + z ^ 2) *
              ((1 - x) / (Real.sqrt ((1 - x) ^ 2 + y ^ 2 + z ^ 2)) ^ 3)) =
        -1 / (Real.sqrt ((1 - x) ^ 2 + y ^ 2 + z ^ 2)) ^ 3 := by field_simp [htr_pos.ne']; ring
    rw [hrhs] at hcomb
    refine hcomb.congr_fun fun n ↦ mul_left_cancel₀ htr_pos.ne' ?_
    rw [transverse_mul_legendreR n x y z]; field_simp [htr_pos.ne']

/-- Transverse `y`-component series identity for `x^2 + y^2 + z^2 < (1 / 3)^2`. -/
theorem mul_tsum_legendreR_y {x y z : ℝ} (hr : x ^ 2 + y ^ 2 + z ^ 2 < (1 / 3) ^ 2) :
    y * (∑' n : ℕ, legendreR n x y z) =
      -y / (Real.sqrt ((1 - x) ^ 2 + y ^ 2 + z ^ 2)) ^ 3 := by
  rw [(hasSum_legendreR hr).tsum_eq]; ring

/-- Transverse `z`-component series identity for `x^2 + y^2 + z^2 < (1 / 3)^2`. -/
theorem mul_tsum_legendreR_z {x y z : ℝ} (hr : x ^ 2 + y ^ 2 + z ^ 2 < (1 / 3) ^ 2) :
    z * (∑' n : ℕ, legendreR n x y z) =
      -z / (Real.sqrt ((1 - x) ^ 2 + y ^ 2 + z ^ 2)) ^ 3 := by
  rw [(hasSum_legendreR hr).tsum_eq]; ring

/-! ### Local convergence radius and equivalence with `\label{ERTBP3}` -/

/-- Upper bound `\gamma_2(\mu) < 1` for the exterior collinear libration point `L_2`. -/
theorem librationDist_L2_lt_one {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    librationDist .L2 μ < 1 := by
  rcases hμ with ⟨hμ0, hμ1⟩
  by_contra hge
  have hγ1 : 1 ≤ librationDist .L2 μ := not_lt.mp hge
  have hpos : 0 < eulerQuintic .L2 μ (librationDist .L2 μ) := by
    set γ := librationDist .L2 μ
    have hid : eulerQuintic .L2 μ γ =
        (γ - 1) * (γ ^ 4 + (4 - μ) * γ ^ 3 + (7 - 3 * μ) * γ ^ 2 + (7 - 4 * μ) * γ +
          (7 - 6 * μ)) + 7 * (1 - μ) := by simp only [eulerQuintic_L2]; ring
    rw [hid]
    have hfac : 0 ≤ γ ^ 4 + (4 - μ) * γ ^ 3 + (7 - 3 * μ) * γ ^ 2 + (7 - 4 * μ) * γ +
        (7 - 6 * μ) := by
      have : 0 ≤ 4 - μ ∧ 0 ≤ 7 - 3 * μ ∧ 0 ≤ 7 - 4 * μ ∧ 0 ≤ 7 - 6 * μ ∧ 0 ≤ γ :=
        ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      rcases this with ⟨_, _, _, _, _⟩; positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hγ1) hfac]
  rw [eulerQuintic_librationDist .L2 ⟨hμ0, hμ1⟩] at hpos
  exact lt_irrefl 0 hpos

/-- Guaranteed multipole convergence radius around collinear libration point `L_i` in normalized
local coordinates `(x, y, z)`. -/
noncomputable def localConvRadius (idx : LibrationIndex) (μ : ℝ) : ℝ :=
  match idx with
  | .L1 => min (librationDist .L1 μ) (1 - librationDist .L1 μ) / 3
  | .L2 => librationDist .L2 μ / 3
  | .L3 => librationDist .L3 μ / 3

theorem localConvRadius_def (idx : LibrationIndex) (μ : ℝ) :
    localConvRadius idx μ =
      match idx with
      | .L1 => min (librationDist .L1 μ) (1 - librationDist .L1 μ) / 3
      | .L2 => librationDist .L2 μ / 3
      | .L3 => librationDist .L3 μ / 3 := by rfl

@[simp]
theorem localConvRadius_L1 (μ : ℝ) :
    localConvRadius .L1 μ = min (librationDist .L1 μ) (1 - librationDist .L1 μ) / 3 := by rfl

@[simp]
theorem localConvRadius_L2 (μ : ℝ) : localConvRadius .L2 μ = librationDist .L2 μ / 3 := by rfl

@[simp]
theorem localConvRadius_L3 (μ : ℝ) : localConvRadius .L3 μ = librationDist .L3 μ / 3 := by rfl

/-- For every `\mu \in (0, 1)`, the local multipole convergence radius `localConvRadius idx μ`
is strictly positive. -/
theorem localConvRadius_pos (idx : LibrationIndex) {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    0 < localConvRadius idx μ := by
  have hγ : 0 < librationDist idx μ := librationDist_pos idx hμ
  cases idx with
  | L1 =>
    simp only [localConvRadius_L1]
    have hmin : 0 < min (librationDist .L1 μ) (1 - librationDist .L1 μ) :=
      lt_min hγ (sub_pos.mpr (librationDist_L1_lt_one hμ))
    linarith
  | L2 => simp only [localConvRadius_L2]; linarith
  | L3 => simp only [localConvRadius_L3]; linarith

/-- Recurrent infinite-series governing system of the spatial ERTBP near `L_i`, with the exact
transformed linear forcing coefficient `(1 - c_2) z` in the third equation. -/
structure IsExpandedERTBPSolution (idx : LibrationIndex) (μ e : ℝ) (x y z : ℝ → ℝ) : Prop where
  /-- Coordinate `x` is differentiable on `\mathbb{R}`. -/
  diff_x : Differentiable ℝ x
  /-- Coordinate `y` is differentiable on `\mathbb{R}`. -/
  diff_y : Differentiable ℝ y
  /-- Coordinate `z` is differentiable on `\mathbb{R}`. -/
  diff_z : Differentiable ℝ z
  /-- First derivative `x'` is differentiable on `\mathbb{R}`. -/
  diff_deriv_x : Differentiable ℝ (deriv x)
  /-- First derivative `y'` is differentiable on `\mathbb{R}`. -/
  diff_deriv_y : Differentiable ℝ (deriv y)
  /-- First derivative `z'` is differentiable on `\mathbb{R}`. -/
  diff_deriv_z : Differentiable ℝ (deriv z)
  /-- Expanded axial equation in terms of `T_n` and `c_{n+1}`. -/
  eq_x : ∀ f, deriv (deriv x) f - 2 * deriv y f - (1 + 2 * collinearCoeff idx μ 2) * x f =
    (∑' i : ℕ, (1 + 2 * collinearCoeff idx μ 2) * x f *
      (-e) ^ (i + 1) * (Real.cos f) ^ (i + 1)) +
    (∑' i : ℕ, (-e) ^ i * (Real.cos f) ^ i *
      (∑' n : ℕ, collinearCoeff idx μ (n + 3) * ((n : ℝ) + 3) *
        legendreT (n + 2) (x f) (y f) (z f)))
  /-- Expanded planar transverse equation in terms of `R_{n-1}` and `c_{n+1}`. -/
  eq_y : ∀ f, deriv (deriv y) f + 2 * deriv x f + (collinearCoeff idx μ 2 - 1) * y f =
    (∑' i : ℕ, (1 - collinearCoeff idx μ 2) * y f *
      (-e) ^ (i + 1) * (Real.cos f) ^ (i + 1)) +
    (∑' i : ℕ, (-e) ^ i * (Real.cos f) ^ i *
      (y f * ∑' n : ℕ, collinearCoeff idx μ (n + 3) *
        legendreR (n + 1) (x f) (y f) (z f)))
  /-- Expanded out-of-plane equation in terms of `R_{n-1}` and `c_{n+1}`. -/
  eq_z : ∀ f, deriv (deriv z) f + collinearCoeff idx μ 2 * z f =
    (∑' i : ℕ, (1 - collinearCoeff idx μ 2) * z f *
      (-e) ^ (i + 1) * (Real.cos f) ^ (i + 1)) +
    (∑' i : ℕ, (-e) ^ i * (Real.cos f) ^ i *
      (z f * ∑' n : ℕ, collinearCoeff idx μ (n + 3) *
        legendreR (n + 1) (x f) (y f) (z f)))

private noncomputable def synodicSign : LibrationIndex → ℝ
  | .L1 | .L2 => -1
  | .L3 => 1

private noncomputable def primScale1 (idx : LibrationIndex) (μ : ℝ) : ℝ :=
  match idx with
  | .L1 => -librationDist .L1 μ / (1 - librationDist .L1 μ)
  | .L2 => -librationDist .L2 μ / (1 + librationDist .L2 μ)
  | .L3 => -1

private noncomputable def primBase1 (idx : LibrationIndex) (μ : ℝ) : ℝ :=
  match idx with
  | .L1 => 1 - librationDist .L1 μ
  | .L2 => 1 + librationDist .L2 μ
  | .L3 => librationDist .L3 μ

private noncomputable def primScale2 (idx : LibrationIndex) (μ : ℝ) : ℝ :=
  match idx with
  | .L1 => 1
  | .L2 => -1
  | .L3 => -librationDist .L3 μ / (1 + librationDist .L3 μ)

private noncomputable def primBase2 (idx : LibrationIndex) (μ : ℝ) : ℝ :=
  match idx with
  | .L1 | .L2 => librationDist idx μ
  | .L3 => 1 + librationDist .L3 μ

private lemma primBase_pos (idx : LibrationIndex) {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    0 < primBase1 idx μ ∧ 0 < primBase2 idx μ := by
  have hγ : 0 < librationDist idx μ := librationDist_pos idx hμ
  cases idx with
  | L1 => exact ⟨sub_pos.mpr (librationDist_L1_lt_one hμ), hγ⟩
  | L2 => exact ⟨by dsimp [primBase1]; linarith, hγ⟩
  | L3 => exact ⟨hγ, by dsimp [primBase2]; linarith⟩

private lemma primScale_ne_zero (idx : LibrationIndex) {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    primScale1 idx μ ≠ 0 ∧ primScale2 idx μ ≠ 0 := by
  have hγ : 0 < librationDist idx μ := librationDist_pos idx hμ
  obtain ⟨hb1, hb2⟩ := primBase_pos idx hμ
  cases idx with
  | L1 => exact ⟨div_ne_zero (neg_ne_zero.mpr hγ.ne') hb1.ne', one_ne_zero⟩
  | L2 => exact ⟨div_ne_zero (neg_ne_zero.mpr hγ.ne') hb1.ne', by dsimp [primScale2]; norm_num⟩
  | L3 => exact ⟨by dsimp [primScale1]; norm_num, div_ne_zero (neg_ne_zero.mpr hγ.ne') hb2.ne'⟩

private lemma scaled_sq_lt_third_sq {t x y z R : ℝ} (hR : 0 ≤ R)
    (hxy : x ^ 2 + y ^ 2 + z ^ 2 < R ^ 2) (htR : |t| * R ≤ 1 / 3) :
    (t * x) ^ 2 + (t * y) ^ 2 + (t * z) ^ 2 < (1 / 3) ^ 2 := by
  rw [show (t * x) ^ 2 + (t * y) ^ 2 + (t * z) ^ 2 = t ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) by ring]
  by_cases ht0 : t = 0
  · subst ht0; norm_num
  · have hlt1 : t ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) < (|t| * R) ^ 2 := by
      calc t ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) < t ^ 2 * R ^ 2 :=
            mul_lt_mul_of_pos_left hxy (sq_pos_of_ne_zero ht0)
        _ = (|t| * R) ^ 2 := by rw [mul_pow, sq_abs]
    exact lt_of_lt_of_le hlt1 (pow_le_pow_left₀ (mul_nonneg (abs_nonneg t) hR) htR 2)

private lemma primScale_radii_lt (idx : LibrationIndex) {μ x y z : ℝ} (hμ : μ ∈ Ioo 0 1)
    (hrad : x ^ 2 + y ^ 2 + z ^ 2 < (localConvRadius idx μ) ^ 2) :
    ((primScale1 idx μ * x) ^ 2 + (primScale1 idx μ * y) ^ 2 + (primScale1 idx μ * z) ^ 2 <
        (1 / 3) ^ 2) ∧
      ((primScale2 idx μ * x) ^ 2 + (primScale2 idx μ * y) ^ 2 + (primScale2 idx μ * z) ^ 2 <
        (1 / 3) ^ 2) := by
  have hR : 0 ≤ localConvRadius idx μ := (localConvRadius_pos idx hμ).le
  have hγ : 0 < librationDist idx μ := librationDist_pos idx hμ
  cases idx with
  | L1 =>
    have hlt : librationDist .L1 μ < 1 := librationDist_L1_lt_one hμ
    have h1pos : 0 < 1 - librationDist .L1 μ := sub_pos.mpr hlt
    refine ⟨scaled_sq_lt_third_sq hR hrad ?_, scaled_sq_lt_third_sq hR hrad ?_⟩
    · dsimp [primScale1]
      rw [localConvRadius_L1, abs_div, abs_neg, abs_of_pos hγ, abs_of_pos h1pos]
      calc librationDist .L1 μ / (1 - librationDist .L1 μ) *
            (min (librationDist .L1 μ) (1 - librationDist .L1 μ) / 3)
          ≤ librationDist .L1 μ / (1 - librationDist .L1 μ) *
            ((1 - librationDist .L1 μ) / 3) := by gcongr; exact min_le_right _ _
        _ = librationDist .L1 μ / 3 := by field_simp [h1pos.ne']
        _ ≤ 1 / 3 := by linarith
    · dsimp [primScale2]; rw [abs_one, one_mul, localConvRadius_L1]
      linarith [min_le_left (librationDist .L1 μ) (1 - librationDist .L1 μ)]
  | L2 =>
    have hlt : librationDist .L2 μ < 1 := librationDist_L2_lt_one hμ
    have h1pos : 0 < 1 + librationDist .L2 μ := by linarith
    refine ⟨scaled_sq_lt_third_sq hR hrad ?_, scaled_sq_lt_third_sq hR hrad ?_⟩
    · dsimp [primScale1]
      rw [localConvRadius_L2, abs_div, abs_neg, abs_of_pos hγ, abs_of_pos h1pos]
      have : librationDist .L2 μ / (1 + librationDist .L2 μ) ≤ 1 :=
        (div_le_iff₀ h1pos).mpr (by linarith)
      nlinarith
    · dsimp [primScale2]; rw [abs_neg, abs_one, one_mul, localConvRadius_L2]; linarith
  | L3 =>
    have hlt : librationDist .L3 μ < 1 := librationDist_L3_lt_one hμ
    have h1pos : 0 < 1 + librationDist .L3 μ := by linarith
    refine ⟨scaled_sq_lt_third_sq hR hrad ?_, scaled_sq_lt_third_sq hR hrad ?_⟩
    · dsimp [primScale1]; rw [abs_neg, abs_one, one_mul, localConvRadius_L3]; linarith
    · dsimp [primScale2]
      rw [localConvRadius_L3, abs_div, abs_neg, abs_of_pos hγ, abs_of_pos h1pos]
      have : librationDist .L3 μ / (1 + librationDist .L3 μ) ≤ 1 :=
        (div_le_iff₀ h1pos).mpr (by linarith)
      nlinarith

private lemma distPrimarySq_synodic_eq (idx : LibrationIndex) {μ : ℝ} (hμ : μ ∈ Ioo 0 1)
    (x y z : ℝ) :
    distPrimary1Sq μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z) =
        (primBase1 idx μ) ^ 2 *
          ((1 - primScale1 idx μ * x) ^ 2 + (primScale1 idx μ * y) ^ 2 +
            (primScale1 idx μ * z) ^ 2) ∧
      distPrimary2Sq μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z) =
        (primBase2 idx μ) ^ 2 *
          ((1 - primScale2 idx μ * x) ^ 2 + (primScale2 idx μ * y) ^ 2 +
            (primScale2 idx μ * z) ^ 2) := by
  obtain ⟨hb1, hb2⟩ := primBase_pos idx hμ
  cases idx <;>
  · dsimp [primScale1, primScale2, primBase1, primBase2] at hb1 hb2 ⊢
    simp only [distPrimary1Sq_apply, distPrimary2Sq_apply, synodicX_L1, synodicX_L2, synodicX_L3,
      synodicY_L1, synodicY_L2, synodicY_L3, synodicZ_apply]
    constructor <;> (field_simp [hb1.ne', hb2.ne']; ring)

private lemma distPrimary_synodic_eq (idx : LibrationIndex) {μ : ℝ} (hμ : μ ∈ Ioo 0 1)
    (x y z : ℝ) :
    distPrimary1 μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z) =
        primBase1 idx μ *
          Real.sqrt ((1 - primScale1 idx μ * x) ^ 2 + (primScale1 idx μ * y) ^ 2 +
            (primScale1 idx μ * z) ^ 2) ∧
      distPrimary2 μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z) =
        primBase2 idx μ *
          Real.sqrt ((1 - primScale2 idx μ * x) ^ 2 + (primScale2 idx μ * y) ^ 2 +
            (primScale2 idx μ * z) ^ 2) := by
  obtain ⟨hb1, hb2⟩ := primBase_pos idx hμ
  obtain ⟨hsq1, hsq2⟩ := distPrimarySq_synodic_eq idx hμ x y z
  rw [distPrimary1_def, ← distPrimary1Sq_apply, hsq1, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hb1.le, distPrimary2_def, ← distPrimary2Sq_apply, hsq2,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb2.le]
  exact ⟨rfl, rfl⟩

private lemma synodic_axial_shift_eq (idx : LibrationIndex) {μ : ℝ} (hμ : μ ∈ Ioo 0 1) (x : ℝ) :
    (-(synodicSign idx / librationDist idx μ) * (synodicX idx μ x - μ) =
        (1 - primScale1 idx μ * x) / primScale1 idx μ) ∧
      (-(synodicSign idx / librationDist idx μ) * (synodicX idx μ x + 1 - μ) =
        (1 - primScale2 idx μ * x) / primScale2 idx μ) := by
  have hγ : 0 < librationDist idx μ := librationDist_pos idx hμ
  obtain ⟨hb1, hb2⟩ := primBase_pos idx hμ
  obtain ⟨ht1, ht2⟩ := primScale_ne_zero idx hμ
  cases idx <;>
  · dsimp [synodicSign, primScale1, primScale2, primBase1, primBase2] at hb1 hb2 ht1 ht2 ⊢
    simp only [synodicX_L1, synodicX_L2, synodicX_L3]
    constructor <;> (field_simp [hγ.ne', hb1.ne', hb2.ne', ht1, ht2]; ring)

private lemma collinearCoeff_succ_decomp (idx : LibrationIndex) {μ : ℝ} (hμ : μ ∈ Ioo 0 1)
    (n : ℕ) :
    collinearCoeff idx μ (n + 1) =
      ((1 - μ) / ((primBase1 idx μ) ^ 3 * primScale1 idx μ)) * (primScale1 idx μ) ^ n +
        (μ / ((primBase2 idx μ) ^ 3 * primScale2 idx μ)) * (primScale2 idx μ) ^ n := by
  have hγ : 0 < librationDist idx μ := librationDist_pos idx hμ
  obtain ⟨hb1, hb2⟩ := primBase_pos idx hμ
  have hp : ∀ a b : ℝ, (-a / b) ^ n = (-1 : ℝ) ^ n * a ^ n / b ^ n := fun a b ↦ by
    rw [div_pow, neg_eq_neg_one_mul, mul_pow]
  cases idx with
  | L1 =>
    dsimp [primScale1, primScale2, primBase1, primBase2] at hb1 ⊢
    rw [collinearCoeff_L1, hp, pow_succ (-1 : ℝ) n, pow_add _ n 2, pow_add _ n 2]
    have h1n : (1 - librationDist .L1 μ) ^ n ≠ 0 := pow_ne_zero n hb1.ne'
    field_simp [hγ.ne', hb1.ne', h1n]; ring
  | L2 =>
    dsimp [primScale1, primScale2, primBase1, primBase2] at hb1 ⊢
    rw [collinearCoeff_L2, hp, pow_succ (-1 : ℝ) n, pow_add _ n 2, pow_add _ n 2]
    have h1n : (1 + librationDist .L2 μ) ^ n ≠ 0 := pow_ne_zero n hb1.ne'
    field_simp [hγ.ne', hb1.ne', h1n]; ring
  | L3 =>
    dsimp [primScale1, primScale2, primBase1, primBase2] at hb2 ⊢
    rw [collinearCoeff_L3, hp, pow_succ (-1 : ℝ) n, pow_add _ n 2, pow_add _ n 2]
    have h1n : (1 + librationDist .L3 μ) ^ n ≠ 0 := pow_ne_zero n hb2.ne'
    field_simp [hγ.ne', hb2.ne', h1n]; ring

private lemma collinearCoeff_add_two_decomp (idx : LibrationIndex) {μ : ℝ} (hμ : μ ∈ Ioo 0 1)
    (n : ℕ) :
    collinearCoeff idx μ (n + 2) =
      ((1 - μ) / (primBase1 idx μ) ^ 3) * (primScale1 idx μ) ^ n +
        (μ / (primBase2 idx μ) ^ 3) * (primScale2 idx μ) ^ n := by
  rw [show n + 2 = (n + 1) + 1 from rfl, collinearCoeff_succ_decomp idx hμ (n + 1), pow_succ,
    pow_succ]
  obtain ⟨hb1, hb2⟩ := primBase_pos idx hμ
  obtain ⟨ht1, ht2⟩ := primScale_ne_zero idx hμ
  field_simp [hb1.ne', hb2.ne', ht1, ht2]; ring

/-- Every point inside the local convergence ball around `L_i` avoids both primaries. -/
theorem avoidsPrimaries_of_sq_lt_localConvRadius_sq (idx : LibrationIndex) {μ x y z : ℝ}
    (hμ : μ ∈ Ioo 0 1) (hrad : x ^ 2 + y ^ 2 + z ^ 2 < (localConvRadius idx μ) ^ 2) :
    AvoidsPrimaries μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z) := by
  obtain ⟨hr1, hr2⟩ := primScale_radii_lt idx hμ hrad
  obtain ⟨hb1, hb2⟩ := primBase_pos idx hμ
  obtain ⟨hsq1, hsq2⟩ := distPrimarySq_synodic_eq idx hμ x y z
  rw [avoidsPrimaries_iff, ← distPrimary1Sq_apply, ← distPrimary2Sq_apply, hsq1, hsq2]
  have hq1 := one_sub_sq_pos_of_lt_third_sq hr1
  have hq2 := one_sub_sq_pos_of_lt_third_sq hr2
  exact ⟨by positivity, by positivity⟩

private lemma axial_term_rewrite {c b t x q sγ d : ℝ} (hb : b ≠ 0) (ht : t ≠ 0) (hq : q ≠ 0)
    (hsh : -(sγ) * d = (1 - t * x) / t) :
    c / (b ^ 3 * t) * ((1 - t * x) / q ^ 3) = sγ * (-c * d / (b * q) ^ 3) := by
  calc c / (b ^ 3 * t) * ((1 - t * x) / q ^ 3)
      = c * ((1 - t * x) / t) / (b * q) ^ 3 := by field_simp [hb, ht, hq]
    _ = c * (-sγ * d) / (b * q) ^ 3 := by rw [← hsh]
    _ = sγ * (-c * d / (b * q) ^ 3) := by ring

private lemma hasSum_collinearCoeff_legendreT (idx : LibrationIndex) {μ x y z : ℝ}
    (hμ : μ ∈ Ioo 0 1) (hrad : x ^ 2 + y ^ 2 + z ^ 2 < (localConvRadius idx μ) ^ 2) :
    HasSum (fun n : ℕ ↦ collinearCoeff idx μ (n + 1) * ((n : ℝ) + 1) * legendreT n x y z)
      ((synodicSign idx / librationDist idx μ) *
        (-(1 - μ) * (synodicX idx μ x - μ) /
            (distPrimary1 μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z)) ^ 3 -
          μ * (synodicX idx μ x + 1 - μ) /
            (distPrimary2 μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z)) ^ 3)) := by
  obtain ⟨hr1, hr2⟩ := primScale_radii_lt idx hμ hrad
  obtain ⟨hb1, hb2⟩ := primBase_pos idx hμ
  obtain ⟨ht1, ht2⟩ := primScale_ne_zero idx hμ
  obtain ⟨hd1, hd2⟩ := distPrimary_synodic_eq idx hμ x y z
  obtain ⟨hsh1, hsh2⟩ := synodic_axial_shift_eq idx hμ x
  have hs1 := (hasSum_succ_mul_legendreT hr1).mul_left
    ((1 - μ) / ((primBase1 idx μ) ^ 3 * primScale1 idx μ))
  have hs2 := (hasSum_succ_mul_legendreT hr2).mul_left
    (μ / ((primBase2 idx μ) ^ 3 * primScale2 idx μ))
  refine ((hs1.add hs2).congr_fun ?_).trans_eq ?_
  · intro n
    rw [collinearCoeff_succ_decomp idx hμ n, legendreT_smul n (primScale1 idx μ) x y z,
      legendreT_smul n (primScale2 idx μ) x y z]
    ring
  · have hav := avoidsPrimaries_of_sq_lt_localConvRadius_sq idx hμ hrad
    have hr1_ne := hav.distPrimary1_pos.ne'
    have hr2_ne := hav.distPrimary2_pos.ne'
    rw [hd1] at hr1_ne ⊢
    rw [hd2] at hr2_ne ⊢
    rw [axial_term_rewrite hb1.ne' ht1 (right_ne_zero_of_mul hr1_ne) hsh1,
      axial_term_rewrite hb2.ne' ht2 (right_ne_zero_of_mul hr2_ne) hsh2]
    ring

private lemma hasSum_collinearCoeff_legendreR (idx : LibrationIndex) {μ x y z : ℝ}
    (hμ : μ ∈ Ioo 0 1) (hrad : x ^ 2 + y ^ 2 + z ^ 2 < (localConvRadius idx μ) ^ 2) :
    HasSum (fun n : ℕ ↦ collinearCoeff idx μ (n + 2) * legendreR n x y z)
      (-(1 - μ) / (distPrimary1 μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z)) ^ 3 -
        μ / (distPrimary2 μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z)) ^ 3) := by
  obtain ⟨hr1, hr2⟩ := primScale_radii_lt idx hμ hrad
  obtain ⟨hb1, hb2⟩ := primBase_pos idx hμ
  obtain ⟨hd1, hd2⟩ := distPrimary_synodic_eq idx hμ x y z
  have hs1 := (hasSum_legendreR hr1).mul_left ((1 - μ) / (primBase1 idx μ) ^ 3)
  have hs2 := (hasSum_legendreR hr2).mul_left (μ / (primBase2 idx μ) ^ 3)
  refine ((hs1.add hs2).congr_fun ?_).trans_eq ?_
  · intro n
    rw [collinearCoeff_add_two_decomp idx hμ n, legendreR_smul n (primScale1 idx μ) x y z,
      legendreR_smul n (primScale2 idx μ) x y z]
    ring
  · have hav := avoidsPrimaries_of_sq_lt_localConvRadius_sq idx hμ hrad
    have hr1_ne := hav.distPrimary1_pos.ne'
    have hr2_ne := hav.distPrimary2_pos.ne'
    rw [hd1] at hr1_ne ⊢
    rw [hd2] at hr2_ne ⊢
    have hq1_ne := right_ne_zero_of_mul hr1_ne
    have hq2_ne := right_ne_zero_of_mul hr2_ne
    field_simp [hb1.ne', hb2.ne', hq1_ne, hq2_ne]; ring

private lemma deriv_localPotential_scaled (idx : LibrationIndex) {μ e x y z f : ℝ}
    (hμ : μ ∈ Ioo 0 1)
    (hav : AvoidsPrimaries μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z)) :
    let γ := librationDist idx μ
    let X := synodicX idx μ x
    let Y := synodicY idx μ y
    let Z := synodicZ idx μ z
    let κ := 1 / (1 + e * Real.cos f)
    ((1 / γ ^ 2) * deriv (fun u ↦ localPotential idx μ e u y z f) x =
        κ * ((synodicSign idx / γ) *
          (X - (1 - μ) * (X - μ) / (distPrimary1 μ X Y Z) ^ 3 -
            μ * (X + 1 - μ) / (distPrimary2 μ X Y Z) ^ 3))) ∧
      ((1 / γ ^ 2) * deriv (fun v ↦ localPotential idx μ e x v z f) y =
        κ * (y * (1 - (1 - μ) / (distPrimary1 μ X Y Z) ^ 3 -
          μ / (distPrimary2 μ X Y Z) ^ 3))) ∧
      ((1 / γ ^ 2) * deriv (fun w ↦ localPotential idx μ e x y w f) z =
        κ * (z * (1 - (1 - μ) / (distPrimary1 μ X Y Z) ^ 3 -
          μ / (distPrimary2 μ X Y Z) ^ 3))) := by
  have hγ : 0 < librationDist idx μ := librationDist_pos idx hμ
  have hXeq : synodicX idx μ =
      fun u ↦ synodicSign idx * librationDist idx μ * u + synodicX idx μ 0 := by
    ext u; cases idx <;> (simp only [synodicX_L1, synodicX_L2, synodicX_L3, synodicSign]; ring)
  have hYeq : synodicY idx μ = fun v ↦ synodicSign idx * librationDist idx μ * v := by
    ext v; cases idx <;> simp [synodicY_L1, synodicY_L2, synodicY_L3, synodicSign]
  have hdx : HasDerivAt (synodicX idx μ) (synodicSign idx * librationDist idx μ) x := by
    rw [hXeq]
    exact (((hasDerivAt_id' x).const_mul _).add_const _).congr_deriv (by ring)
  have hdy : HasDerivAt (synodicY idx μ) (synodicSign idx * librationDist idx μ) y := by
    rw [hYeq]; exact ((hasDerivAt_id' y).const_mul _).congr_deriv (by ring)
  have hdz : HasDerivAt (synodicZ idx μ) (librationDist idx μ) z := by
    have hfun : synodicZ idx μ = fun w ↦ librationDist idx μ * w := by ext w; simp
    rw [hfun]; exact ((hasDerivAt_id' z).const_mul _).congr_deriv (by ring)
  have hssq : (synodicSign idx) ^ 2 = 1 := by cases idx <;> simp [synodicSign]
  refine ⟨?_, ?_, ?_⟩
  · have hcomp := (hasDerivAt_ertbpPotential_X (e := e) (f := f) hav).comp x hdx
    have hfun : (fun u ↦ localPotential idx μ e u y z f) =
        ((fun U ↦ ertbpPotential μ e U (synodicY idx μ y) (synodicZ idx μ z) f) ∘
          synodicX idx μ) := funext fun u ↦ localPotential_def idx μ e u y z f
    rw [hfun, hcomp.deriv]; field_simp [hγ.ne']
  · have hcomp := (hasDerivAt_ertbpPotential_Y (e := e) (f := f) hav).comp y hdy
    have hfun : (fun v ↦ localPotential idx μ e x v z f) =
        ((fun V ↦ ertbpPotential μ e (synodicX idx μ x) V (synodicZ idx μ z) f) ∘
          synodicY idx μ) := funext fun v ↦ localPotential_def idx μ e x v z f
    rw [hfun, hcomp.deriv]
    set r1 := distPrimary1 μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z)
    set r2 := distPrimary2 μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z)
    rw [congr_fun hYeq y]
    have hcalc : (1 / (librationDist idx μ) ^ 2) *
          ((1 / (1 + e * Real.cos f) *
            (synodicSign idx * librationDist idx μ * y -
              (1 - μ) * (synodicSign idx * librationDist idx μ * y) / r1 ^ 3 -
              μ * (synodicSign idx * librationDist idx μ * y) / r2 ^ 3)) *
            (synodicSign idx * librationDist idx μ)) =
        (synodicSign idx) ^ 2 *
          ((1 / (1 + e * Real.cos f)) * (y * (1 - (1 - μ) / r1 ^ 3 - μ / r2 ^ 3))) := by
      field_simp [hγ.ne']
    rw [hcalc, hssq, one_mul]
  · have hcomp := (hasDerivAt_ertbpPotential_Z (e := e) (f := f) hav).comp z hdz
    have hfun : (fun w ↦ localPotential idx μ e x y w f) =
        ((fun W ↦ ertbpPotential μ e (synodicX idx μ x) (synodicY idx μ y) W f) ∘
          synodicZ idx μ) := funext fun w ↦ localPotential_def idx μ e x y w f
    rw [hfun, hcomp.deriv]
    set r1 := distPrimary1 μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z)
    set r2 := distPrimary2 μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z)
    rw [synodicZ_apply]; field_simp [hγ.ne']

private lemma kepler_linear_nonlinear_split {e : ℝ} (he : |e| < 1) (f A B : ℝ) :
    (1 / (1 + e * Real.cos f)) * (A + B) - A =
      (∑' i : ℕ, A * (-e) ^ (i + 1) * (Real.cos f) ^ (i + 1)) +
        (∑' i : ℕ, (-e) ^ i * (Real.cos f) ^ i * B) := by
  have hk := (hasSum_keplerFactor he f).tsum_eq
  have hk1 := keplerFactor_sub_one_eq_tsum he f
  rw [show (1 / (1 + e * Real.cos f)) * (A + B) - A =
      A * ((1 + e * Real.cos f)⁻¹ - 1) + (1 + e * Real.cos f)⁻¹ * B by ring,
    hk1, ← hk, ← tsum_mul_left, ← tsum_mul_right]
  exact congr_arg₂ (· + ·) (tsum_congr fun _ ↦ by ring) rfl

/-- Inside the local convergence ball `x^2 + y^2 + z^2 < (\mathrm{localConvRadius})^2` for
`\mu \in (0, 1)` and `|e| < 1`, a trajectory solves the centered ERTBP system
`IsLocalERTBPSolution` if and only if it solves the recurrent Legendre-expanded system
`IsExpandedERTBPSolution`. -/
theorem isLocalERTBPSolution_iff_isExpandedERTBPSolution (idx : LibrationIndex) {μ e : ℝ}
    (hμ : μ ∈ Ioo 0 1) (he : |e| < 1) {x y z : ℝ → ℝ}
    (hrad : ∀ f, (x f) ^ 2 + (y f) ^ 2 + (z f) ^ 2 < (localConvRadius idx μ) ^ 2) :
    IsLocalERTBPSolution idx μ e x y z ↔ IsExpandedERTBPSolution idx μ e x y z := by
  have hγ : 0 < librationDist idx μ := librationDist_pos idx hμ
  have hav_all : ∀ f, AvoidsPrimaries μ
      (synodicX idx μ (x f)) (synodicY idx μ (y f)) (synodicZ idx μ (z f)) :=
    fun f ↦ avoidsPrimaries_of_sq_lt_localConvRadius_sq idx hμ (hrad f)
  have hforce : ∀ f,
      ((1 / (librationDist idx μ) ^ 2) *
          deriv (fun u ↦ localPotential idx μ e u (y f) (z f) f) (x f) -
          (1 + 2 * collinearCoeff idx μ 2) * x f =
        (∑' i : ℕ, (1 + 2 * collinearCoeff idx μ 2) * x f *
          (-e) ^ (i + 1) * (Real.cos f) ^ (i + 1)) +
        (∑' i : ℕ, (-e) ^ i * (Real.cos f) ^ i *
          (∑' n : ℕ, collinearCoeff idx μ (n + 3) * ((n : ℝ) + 3) *
            legendreT (n + 2) (x f) (y f) (z f)))) ∧
      ((1 / (librationDist idx μ) ^ 2) *
          deriv (fun v ↦ localPotential idx μ e (x f) v (z f) f) (y f) -
          (1 - collinearCoeff idx μ 2) * y f =
        (∑' i : ℕ, (1 - collinearCoeff idx μ 2) * y f *
          (-e) ^ (i + 1) * (Real.cos f) ^ (i + 1)) +
        (∑' i : ℕ, (-e) ^ i * (Real.cos f) ^ i *
          (y f * ∑' n : ℕ, collinearCoeff idx μ (n + 3) *
            legendreR (n + 1) (x f) (y f) (z f)))) ∧
      ((1 / (librationDist idx μ) ^ 2) *
          deriv (fun w ↦ localPotential idx μ e (x f) (y f) w f) (z f) -
          (1 - collinearCoeff idx μ 2) * z f =
        (∑' i : ℕ, (1 - collinearCoeff idx μ 2) * z f *
          (-e) ^ (i + 1) * (Real.cos f) ^ (i + 1)) +
        (∑' i : ℕ, (-e) ^ i * (Real.cos f) ^ i *
          (z f * ∑' n : ℕ, collinearCoeff idx μ (n + 3) *
            legendreR (n + 1) (x f) (y f) (z f)))) := fun f ↦ by
    obtain ⟨hdx, hdy, hdz⟩ := deriv_localPotential_scaled idx (e := e) (f := f) hμ (hav_all f)
    have hsT := hasSum_collinearCoeff_legendreT idx hμ (hrad f)
    have hsR := hasSum_collinearCoeff_legendreR idx hμ (hrad f)
    have hsT_shift1 : Summable (fun n : ℕ ↦
        collinearCoeff idx μ (n + 2) * ((n : ℝ) + 2) * legendreT (n + 1) (x f) (y f) (z f)) :=
      ((summable_nat_add_iff 1).mpr hsT.summable).congr fun n ↦ by push_cast; ring
    have hpeelT : (∑' n : ℕ, collinearCoeff idx μ (n + 1) * ((n : ℝ) + 1) *
          legendreT n (x f) (y f) (z f)) =
        collinearCoeff idx μ 1 + 2 * collinearCoeff idx μ 2 * x f +
          ∑' n : ℕ, collinearCoeff idx μ (n + 3) * ((n : ℝ) + 3) *
            legendreT (n + 2) (x f) (y f) (z f) := by
      rw [hsT.summable.tsum_eq_zero_add]
      have hsub : (∑' i : ℕ, collinearCoeff idx μ (i + 1 + 1) * ((↑(i + 1) : ℝ) + 1) *
            legendreT (i + 1) (x f) (y f) (z f)) =
          (∑' i : ℕ, collinearCoeff idx μ (i + 2) * ((i : ℝ) + 2) *
            legendreT (i + 1) (x f) (y f) (z f)) := tsum_congr fun i ↦ by push_cast; ring
      rw [hsub, hsT_shift1.tsum_eq_zero_add]
      have hsub2 : (∑' i : ℕ, collinearCoeff idx μ (i + 1 + 2) * ((↑(i + 1) : ℝ) + 2) *
            legendreT (i + 1 + 1) (x f) (y f) (z f)) =
          (∑' n : ℕ, collinearCoeff idx μ (n + 3) * ((n : ℝ) + 3) *
            legendreT (n + 2) (x f) (y f) (z f)) := tsum_congr fun n ↦ by push_cast; ring
      rw [hsub2]; simp only [Nat.cast_zero, zero_add, legendreT_zero, legendreT_one]; ring
    have hpeelR : (∑' n : ℕ, collinearCoeff idx μ (n + 2) * legendreR n (x f) (y f) (z f)) =
        -collinearCoeff idx μ 2 +
          ∑' n : ℕ, collinearCoeff idx μ (n + 3) * legendreR (n + 1) (x f) (y f) (z f) := by
      rw [hsR.summable.tsum_eq_zero_add]; simp only [zero_add, legendreR_zero]; ring
    have hXshift : (synodicSign idx / librationDist idx μ) * synodicX idx μ (x f) =
        synodicSign idx * (synodicX idx μ 0 / librationDist idx μ) + x f := by
      cases idx <;>
      · simp only [synodicX_L1, synodicX_L2, synodicX_L3, synodicSign]
        field_simp [hγ.ne']; ring
    have hc1_eq : collinearCoeff idx μ 1 +
        synodicSign idx * (synodicX idx μ 0 / librationDist idx μ) = 0 := by
      have hc := collinearCoeff_one_cancel idx hμ
      cases idx <;> simpa [synodicSign] using hc
    have hAx : (synodicSign idx / librationDist idx μ) *
          (synodicX idx μ (x f) -
            (1 - μ) * (synodicX idx μ (x f) - μ) /
              (distPrimary1 μ (synodicX idx μ (x f))
                (synodicY idx μ (y f)) (synodicZ idx μ (z f))) ^ 3 -
            μ * (synodicX idx μ (x f) + 1 - μ) /
              (distPrimary2 μ (synodicX idx μ (x f))
                (synodicY idx μ (y f)) (synodicZ idx μ (z f))) ^ 3) =
        (1 + 2 * collinearCoeff idx μ 2) * x f +
          ∑' n : ℕ, collinearCoeff idx μ (n + 3) * ((n : ℝ) + 3) *
            legendreT (n + 2) (x f) (y f) (z f) := by
      have htsumT := hsT.tsum_eq; rw [hpeelT] at htsumT
      linear_combination hXshift - htsumT + hc1_eq
    have hTr : 1 -
          (1 - μ) / (distPrimary1 μ (synodicX idx μ (x f))
            (synodicY idx μ (y f)) (synodicZ idx μ (z f))) ^ 3 -
          μ / (distPrimary2 μ (synodicX idx μ (x f))
            (synodicY idx μ (y f)) (synodicZ idx μ (z f))) ^ 3 =
        (1 - collinearCoeff idx μ 2) +
          ∑' n : ℕ, collinearCoeff idx μ (n + 3) * legendreR (n + 1) (x f) (y f) (z f) := by
      have htsumR := hsR.tsum_eq; rw [hpeelR] at htsumR; linear_combination -htsumR
    refine ⟨?_, ?_, ?_⟩
    · rw [hdx, hAx]
      exact kepler_linear_nonlinear_split he f ((1 + 2 * collinearCoeff idx μ 2) * x f) _
    · rw [hdy, hTr, mul_add, show y f * (1 - collinearCoeff idx μ 2) =
        (1 - collinearCoeff idx μ 2) * y f by ring]
      exact kepler_linear_nonlinear_split he f ((1 - collinearCoeff idx μ 2) * y f) _
    · rw [hdz, hTr, mul_add, show z f * (1 - collinearCoeff idx μ 2) =
        (1 - collinearCoeff idx μ 2) * z f by ring]
      exact kepler_linear_nonlinear_split he f ((1 - collinearCoeff idx μ 2) * z f) _
  exact ⟨fun h ↦
    { diff_x := h.diff_x, diff_y := h.diff_y, diff_z := h.diff_z
      diff_deriv_x := h.diff_deriv_x, diff_deriv_y := h.diff_deriv_y, diff_deriv_z := h.diff_deriv_z
      eq_x := fun f ↦ by linarith [h.eq_x f, (hforce f).1]
      eq_y := fun f ↦ by linarith [h.eq_y f, (hforce f).2.1]
      eq_z := fun f ↦ by linarith [h.eq_z f, (hforce f).2.2] },
    fun h ↦
    { avoids := hav_all, diff_x := h.diff_x, diff_y := h.diff_y, diff_z := h.diff_z
      diff_deriv_x := h.diff_deriv_x, diff_deriv_y := h.diff_deriv_y, diff_deriv_z := h.diff_deriv_z
      eq_x := fun f ↦ by linarith [h.eq_x f, (hforce f).1]
      eq_y := fun f ↦ by linarith [h.eq_y f, (hforce f).2.1]
      eq_z := fun f ↦ by linarith [h.eq_z f, (hforce f).2.2] }⟩

end Papers.arxiv_2503_17838
