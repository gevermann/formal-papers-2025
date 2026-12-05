module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2501_18721.FellerReduction
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Kepinski--Feller Fundamental Solution of Feller's Equation

Formalization of the Kepinski--Feller fundamental solution `\eqref{E}`, its forward and backward
Feller PDE verification, and its boundary/large-time asymptotics as $y \to 0^+$, $y \to +\infty$,
and $t \to +\infty$ from Section 2 of Ekaterina A. Ladykova and Olga S. Rozanova,
*On non-uniqueness in the option valuation problem* (`arXiv:2501.18721v1`).

## Main declarations

- **Modified Bessel bounds**:
  - `Papers.arxiv_2501_18721.besselI_le_rpow_mul_exp_sq`,
    `Papers.arxiv_2501_18721.besselI_le_rpow_mul_exp`: global power-series upper bounds on
    `Real.besselI ν z` for $\nu \ge 0$ and $z \ge 0$.
- **Feller fundamental solution `\eqref{E}` and PDE verification**:
  - `Papers.arxiv_2501_18721.fellerFundSol`, `Papers.arxiv_2501_18721.fellerFundSol_pos`,
    `Papers.arxiv_2501_18721.fellerFundSol_swap`,
    `Papers.arxiv_2501_18721.fellerFundSol_solvesFellerEqOn`,
    `Papers.arxiv_2501_18721.fellerFundSol_swap_solvesFellerEqOn`,
    `Papers.arxiv_2501_18721.not_solvesFellerEqOn_fellerFundSol_backward`.
- **Boundary and large-time asymptotics**:
  - `Papers.arxiv_2501_18721.tendsto_fellerFundSol_nhdsGT_zero_of_lt_one`,
    `Papers.arxiv_2501_18721.tendsto_fellerFundSol_div_rpow_nhdsGT_zero_of_one_lt`,
    `Papers.arxiv_2501_18721.tendsto_fellerFundSol_nhdsGT_zero_of_one_lt`,
    `Papers.arxiv_2501_18721.fellerFundSol_le_exp`,
    `Papers.arxiv_2501_18721.tendsto_fellerFundSol_atTop_y`,
    `Papers.arxiv_2501_18721.tendsto_fellerFundSol_atTop_time`.

## Source correspondence

- **Feller fundamental solution and properties** (`\eqref{E}`, Section 2,
  `main.tex` lines 199--225, 239):
  `Papers.arxiv_2501_18721.fellerFundSol`, `Papers.arxiv_2501_18721.fellerFundSol_pos`,
  `Papers.arxiv_2501_18721.fellerFundSol_swap`,
  `Papers.arxiv_2501_18721.fellerFundSol_solvesFellerEqOn`,
  `Papers.arxiv_2501_18721.fellerFundSol_swap_solvesFellerEqOn`,
  `Papers.arxiv_2501_18721.not_solvesFellerEqOn_fellerFundSol_backward`,
  `Papers.arxiv_2501_18721.tendsto_fellerFundSol_nhdsGT_zero_of_lt_one`,
  `Papers.arxiv_2501_18721.tendsto_fellerFundSol_div_rpow_nhdsGT_zero_of_one_lt`,
  `Papers.arxiv_2501_18721.tendsto_fellerFundSol_nhdsGT_zero_of_one_lt`,
  `Papers.arxiv_2501_18721.fellerFundSol_le_exp`,
  `Papers.arxiv_2501_18721.tendsto_fellerFundSol_atTop_y`,
  `Papers.arxiv_2501_18721.tendsto_fellerFundSol_atTop_time`.

## Formalization Notes

- **Section 2, lines 187 and 199--204 of `arXiv:2501.18721v1` (forward vs. backward drift in
  `\eqref{E}`)**: `\eqref{E}` solves the forward Fokker--Planck equation with
  $c_{\mathrm{fwd}} = (1 - 2\alpha)/(1 - \alpha)$ (`fellerFundSol_solvesFellerEqOn`) and does
  not solve the backward equation with $c_{\mathrm{back}} = (3 - 2\alpha)/(1 - \alpha)$
  (`not_solvesFellerEqOn_fellerFundSol_backward`), whereas the transposed kernel
  $\mathcal{E}_\alpha(t, \xi; y) = (\xi/y)^\nu \mathcal{E}_\alpha(t, y; \xi)$ solves the
  backward equation (`fellerFundSol_swap_solvesFellerEqOn`).
- **Section 2, lines 222--224 of `arXiv:2501.18721v1` (large-$y$ cosine factor)**: Line 223 prints
  $\cos(c_3\sqrt{y} - (|\nu|+1/2)\pi/2)$ (confusing $I_{|\nu|}$ with $J_{|\nu|}$); in fact
  $\mathcal{E}_\alpha > 0$ (`fellerFundSol_pos`) and decays exponentially (`fellerFundSol_le_exp`).
-/

public section

open scoped Topology
namespace Papers.arxiv_2501_18721
open Filter Set

/-! ### 1. Power-Series Upper Bounds for `Real.besselI` -/

private lemma gamma_mul_factorial_le_gamma_add {ν : ℝ} (hν : 0 ≤ ν) (j : ℕ) :
    Real.Gamma (ν + 1) * (j.factorial : ℝ) ≤ Real.Gamma ((j : ℝ) + ν + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpos : 0 < (j : ℝ) + ν + 1 := by positivity
    have hgam : Real.Gamma ((j + 1 : ℕ) + ν + 1) =
        ((j : ℝ) + ν + 1) * Real.Gamma ((j : ℝ) + ν + 1) := by
      rw [Nat.cast_add, Nat.cast_one,
        show (j : ℝ) + 1 + ν + 1 = ((j : ℝ) + ν + 1) + 1 by ring,
        Real.Gamma_add_one hpos.ne']
    rw [hgam, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      show Real.Gamma (ν + 1) * ((j + 1 : ℝ) * (j.factorial : ℝ)) =
        (j + 1 : ℝ) * (Real.Gamma (ν + 1) * (j.factorial : ℝ)) by ring]
    exact mul_le_mul (by linarith) ih (by positivity) (by positivity)

private lemma two_mul_factorial_le_four_pow_mul_sq (j : ℕ) :
    ((2 * j).factorial : ℝ) ≤ 4 ^ j * (j.factorial : ℝ) ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hfac : ((2 * (j + 1)).factorial : ℝ) =
        (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      push_cast; ring
    have hquad : (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) ≤ 4 * ((j : ℝ) + 1) ^ 2 := by
      nlinarith [j.cast_nonneg (α := ℝ)]
    rw [hfac, pow_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ)
        ≤ (4 * ((j : ℝ) + 1) ^ 2) * (4 ^ j * (j.factorial : ℝ) ^ 2) :=
          mul_le_mul hquad ih (by positivity) (by positivity)
      _ = 4 * 4 ^ j * (((j : ℝ) + 1) * (j.factorial : ℝ)) ^ 2 := by ring

/-- Quadratic-exponential upper bound $I_\nu(z) \le \frac{(z/2)^\nu}{\Gamma(\nu+1)} e^{z^2/4}$
for $\nu \ge 0$ and $z \ge 0$. -/
theorem besselI_le_rpow_mul_exp_sq {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) :
    Real.besselI ν z ≤ (z / 2) ^ ν * Real.exp (z ^ 2 / 4) / Real.Gamma (ν + 1) := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [Real.besselI_zero]; split_ifs with h0
    · subst h0; simp
    · positivity
  have hgam_pos : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hexp0 : HasSum (fun j : ℕ ↦ (z ^ 2 / 4) ^ j / (j.factorial : ℝ)) (Real.exp (z ^ 2 / 4)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial (z ^ 2 / 4)).hasSum
  have hexp : HasSum (fun j : ℕ ↦
      ((z / 2) ^ ν / Real.Gamma (ν + 1)) * ((z ^ 2 / 4) ^ j / (j.factorial : ℝ)))
      ((z / 2) ^ ν * Real.exp (z ^ 2 / 4) / Real.Gamma (ν + 1)) := by
    convert hexp0.mul_left ((z / 2) ^ ν / Real.Gamma (ν + 1)) using 1; ring
  refine hasSum_le (fun j ↦ ?_) (Real.hasSum_besselI ν z) hexp
  have hnum : (z / 2) ^ (2 * (j : ℝ) + ν) = (z / 2) ^ ν * (z ^ 2 / 4) ^ j := by
    rw [add_comm, Real.rpow_add (by positivity),
      show 2 * (j : ℝ) = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul,
      show (z / 2) ^ 2 = z ^ 2 / 4 by ring]
  rw [hnum,
    show ((z / 2) ^ ν / Real.Gamma (ν + 1)) * ((z ^ 2 / 4) ^ j / (j.factorial : ℝ)) =
      ((z / 2) ^ ν * (z ^ 2 / 4) ^ j) / (Real.Gamma (ν + 1) * (j.factorial : ℝ)) by ring]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  calc
    Real.Gamma (ν + 1) * (j.factorial : ℝ)
      ≤ Real.Gamma ((j : ℝ) + ν + 1) := gamma_mul_factorial_le_gamma_add hν j
    _ = 1 * Real.Gamma ((j : ℝ) + ν + 1) := by ring
    _ ≤ (j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_pos j)
          (Real.Gamma_pos_of_pos (by positivity)).le

/-- Linear-exponential upper bound $I_\nu(z) \le \frac{(z/2)^\nu}{\Gamma(\nu+1)} e^z$ for
$\nu \ge 0$ and $z \ge 0$. -/
theorem besselI_le_rpow_mul_exp {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) :
    Real.besselI ν z ≤ (z / 2) ^ ν * Real.exp z / Real.Gamma (ν + 1) := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [Real.besselI_zero]; split_ifs with h0
    · subst h0; simp
    · positivity
  have hgam_pos : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hinj : Function.Injective (fun j : ℕ ↦ 2 * j) := fun a b (h : 2 * a = 2 * b) ↦ by omega
  have hsum_even : Summable (fun j : ℕ ↦ z ^ (2 * j) / ((2 * j).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial z).comp_injective hinj
  have hexp : HasSum (fun j : ℕ ↦
      ((z / 2) ^ ν / Real.Gamma (ν + 1)) * (z ^ (2 * j) / ((2 * j).factorial : ℝ)))
      (((z / 2) ^ ν / Real.Gamma (ν + 1)) *
        ∑' j : ℕ, z ^ (2 * j) / ((2 * j).factorial : ℝ)) :=
    hsum_even.hasSum.mul_left _
  have hsub : ∑' j : ℕ, z ^ (2 * j) / ((2 * j).factorial : ℝ) ≤ Real.exp z := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact hsum_even.tsum_le_tsum_of_inj (fun j : ℕ ↦ 2 * j) hinj
      (fun n _ ↦ by positivity) (fun _ ↦ le_rfl) (Real.summable_pow_div_factorial z)
  refine (hasSum_le (fun j ↦ ?_) (Real.hasSum_besselI ν z) hexp).trans ?_
  · have hnum : (z / 2) ^ (2 * (j : ℝ) + ν) = (z / 2) ^ ν * (z ^ (2 * j) / 4 ^ j) := by
      rw [add_comm, Real.rpow_add (by positivity),
        show 2 * (j : ℝ) = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        div_pow, show (2 : ℝ) ^ (2 * j) = 4 ^ j by rw [pow_mul]; norm_num]
    have hgam_j : 0 < Real.Gamma ((j : ℝ) + ν + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hterm :
        (z / 2) ^ ν * (z ^ (2 * j) / 4 ^ j) /
            ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1)) =
          ((z / 2) ^ ν / Real.Gamma (ν + 1)) *
            (z ^ (2 * j) / (4 ^ j * (j.factorial : ℝ) *
              (Real.Gamma ((j : ℝ) + ν + 1) / Real.Gamma (ν + 1)))) := by
      field_simp [hgam_pos.ne', hgam_j.ne']
    rw [hnum, hterm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    calc
      ((2 * j).factorial : ℝ)
        ≤ 4 ^ j * (j.factorial : ℝ) ^ 2 := two_mul_factorial_le_four_pow_mul_sq j
      _ = 4 ^ j * (j.factorial : ℝ) * (j.factorial : ℝ) := by ring
      _ ≤ 4 ^ j * (j.factorial : ℝ) * (Real.Gamma ((j : ℝ) + ν + 1) / Real.Gamma (ν + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [le_div_iff₀ hgam_pos]; linarith [gamma_mul_factorial_le_gamma_add hν j]
  · calc
      ((z / 2) ^ ν / Real.Gamma (ν + 1)) * ∑' j : ℕ, z ^ (2 * j) / ((2 * j).factorial : ℝ)
        ≤ ((z / 2) ^ ν / Real.Gamma (ν + 1)) * Real.exp z :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = (z / 2) ^ ν * Real.exp z / Real.Gamma (ν + 1) := by ring

/-! ### 2. Kepinski--Feller Fundamental Solution `\eqref{E}` and PDE Verification -/

/-- Kepinski--Feller fundamental solution
$\mathcal{E}_\alpha(t, y; \xi) = \frac{1}{2t} (y/\xi)^{\nu/2} \exp(-(y+\xi)/(2t))
I_{|\nu|}(\sqrt{y\xi}/t)$ of Feller's equation `\eqref{E}` for $b = 0$. -/
noncomputable def fellerFundSol (α t y ξ : ℝ) : ℝ :=
  (1 / (2 * t)) * (y / ξ) ^ (fellerNu α / 2) * Real.exp (-(y + ξ) / (2 * t)) *
    Real.besselI |fellerNu α| (Real.sqrt (y * ξ) / t)

/-- Unfolding formula for `fellerFundSol`. -/
theorem fellerFundSol_def (α t y ξ : ℝ) :
    fellerFundSol α t y ξ =
      (1 / (2 * t)) * (y / ξ) ^ (fellerNu α / 2) * Real.exp (-(y + ξ) / (2 * t)) *
        Real.besselI |fellerNu α| (Real.sqrt (y * ξ) / t) := by rfl

@[simp, grind =]
theorem fellerFundSol_apply (α t y ξ : ℝ) :
    fellerFundSol α t y ξ =
      (1 / (2 * t)) * (y / ξ) ^ (fellerNu α / 2) * Real.exp (-(y + ξ) / (2 * t)) *
        Real.besselI |fellerNu α| (Real.sqrt (y * ξ) / t) := by rfl

/-- Strict positivity of `fellerFundSol α t y ξ` on $(0, \infty)^3$. -/
theorem fellerFundSol_pos {α t y ξ : ℝ} (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ) :
    0 < fellerFundSol α t y ξ := by
  have hm : -1 < |fellerNu α| := by linarith [abs_nonneg (fellerNu α)]
  have hz : 0 < Real.sqrt (y * ξ) / t := div_pos (Real.sqrt_pos.mpr (mul_pos hy hξ)) ht
  have hb : 0 < Real.besselI |fellerNu α| (Real.sqrt (y * ξ) / t) := Real.besselI_pos hm hz
  have hr : 0 < (y / ξ) ^ (fellerNu α / 2) := Real.rpow_pos_of_pos (div_pos hy hξ) _
  rw [fellerFundSol_def]; positivity

/-- Symmetry-scaling relation
$\mathcal{E}_\alpha(t, \xi; y) = (\xi / y)^\nu \mathcal{E}_\alpha(t, y; \xi)$ for $y, \xi > 0$. -/
theorem fellerFundSol_swap {α t y ξ : ℝ} (hy : 0 < y) (hξ : 0 < ξ) :
    fellerFundSol α t ξ y = (ξ / y) ^ (fellerNu α) * fellerFundSol α t y ξ := by
  rw [fellerFundSol_def, fellerFundSol_def, add_comm ξ y, mul_comm ξ y]
  have hpow : (ξ / y) ^ (fellerNu α / 2) = (ξ / y) ^ (fellerNu α) * (y / ξ) ^ (fellerNu α / 2) := by
    rw [show y / ξ = (ξ / y)⁻¹ from (inv_div ξ y).symm, Real.inv_rpow (div_nonneg hξ.le hy.le),
      ← Real.rpow_neg (div_nonneg hξ.le hy.le), ← Real.rpow_add (div_pos hξ hy)]
    congr 1; ring
  rw [hpow]; ring

private noncomputable def normBesselI (m z : ℝ) : ℝ := (z / 2) ^ (-m) * Real.besselI m z

private lemma hasDerivAt_normBesselI {m z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (normBesselI m) ((z / 2) ^ (-m) * Real.besselI (m + 1) z) z :=
  Real.hasDerivAt_rpow_neg_mul_besselI m hz

private lemma hasDerivAt_deriv_normBesselI {m z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (deriv (normBesselI m))
      (normBesselI m z - (2 * m + 1) / z * deriv (normBesselI m) z) z := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  refine ((((hasDerivAt_id' z).div_const 2).rpow_const (p := -m) (Or.inl hz2)).mul
    (Real.hasDerivAt_besselI (m + 1) hz)).congr_deriv ?_ |>.congr_of_eventuallyEq
      (by filter_upwards [eventually_ne_nhds hz] with w hw using (hasDerivAt_normBesselI hw).deriv)
  rw [Real.rpow_sub_one hz2, (hasDerivAt_normBesselI hz).deriv, normBesselI]
  have hrec := Real.besselI_sub_besselI (m + 1) hz
  rw [show m + 1 - 1 = m by ring] at hrec
  rw [show Real.besselI (m + 1 + 1) z = Real.besselI m z - 2 * (m + 1) / z * Real.besselI (m + 1) z
    by linarith]
  field_simp [hz, hz2]; ring

private lemma fellerFundSol_eq_normBesselI {α t y ξ : ℝ} (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ) :
    fellerFundSol α t y ξ =
      (ξ ^ ((|fellerNu α| - fellerNu α) / 2) / 2 ^ (|fellerNu α| + 1)) *
        (t ^ (-(|fellerNu α| + 1)) * y ^ ((fellerNu α + |fellerNu α|) / 2) *
          Real.exp (-(y + ξ) / (2 * t)) * normBesselI |fellerNu α| (Real.sqrt (y * ξ) / t)) := by
  set ν := fellerNu α; set m := |ν|
  have hb : Real.besselI m (Real.sqrt (y * ξ) / t) =
      (Real.sqrt (y * ξ) / (2 * t)) ^ m * normBesselI m (Real.sqrt (y * ξ) / t) := by
    rw [normBesselI, div_div, mul_comm t 2, ← mul_assoc, ← Real.rpow_add (by positivity),
      add_neg_cancel, Real.rpow_zero, one_mul]
  have hsq : (Real.sqrt (y * ξ) / (2 * t)) ^ m =
      y ^ (m / 2) * ξ ^ (m / 2) * 2 ^ (-m) * t ^ (-m) := by
    rw [Real.div_rpow (Real.sqrt_nonneg _) (by positivity), Real.mul_rpow zero_le_two ht.le,
      Real.sqrt_eq_rpow, Real.mul_rpow hy.le hξ.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hy.le, ← Real.rpow_mul hξ.le, show (1 / 2 : ℝ) * m = m / 2 by ring,
      div_eq_mul_inv, mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_neg ht.le]; ring
  rw [fellerFundSol_def, hb, hsq, Real.div_rpow hy.le hξ.le,
    show y ^ (ν / 2) / ξ ^ (ν / 2) = y ^ (ν / 2) * ξ ^ (-ν / 2) by
      rw [div_eq_mul_inv, ← Real.rpow_neg hξ.le]; ring]
  have hy_pow : y ^ (ν / 2) * y ^ (m / 2) = y ^ ((ν + m) / 2) := by
    rw [← Real.rpow_add hy]; congr 1; ring
  have hξ_pow : ξ ^ (-ν / 2) * ξ ^ (m / 2) = ξ ^ ((m - ν) / 2) := by
    rw [← Real.rpow_add hξ]; congr 1; ring
  have ht_pow : (1 / (2 * t)) * (2 ^ (-m) * t ^ (-m)) =
      (1 / 2 ^ (m + 1)) * t ^ (-(m + 1)) := by
    rw [show 1 / (2 * t) = (2 : ℝ) ^ (-1 : ℝ) * t ^ (-1 : ℝ) by
        rw [Real.rpow_neg zero_le_two, Real.rpow_neg ht.le, Real.rpow_one, Real.rpow_one]; ring,
      show (2 : ℝ) ^ (-1 : ℝ) * t ^ (-1 : ℝ) * (2 ^ (-m) * t ^ (-m)) =
        (2 ^ (-1 : ℝ) * 2 ^ (-m)) * (t ^ (-1 : ℝ) * t ^ (-m)) by ring,
      ← Real.rpow_add zero_lt_two, ← Real.rpow_add ht,
      show (-1 : ℝ) + -m = -(m + 1) by ring, Real.rpow_neg zero_le_two, div_eq_mul_inv]; ring
  calc (1 / (2 * t)) * (y ^ (ν / 2) * ξ ^ (-ν / 2)) * Real.exp (-(y + ξ) / (2 * t)) *
        (y ^ (m / 2) * ξ ^ (m / 2) * 2 ^ (-m) * t ^ (-m) * normBesselI m (Real.sqrt (y * ξ) / t))
      = ((1 / (2 * t)) * (2 ^ (-m) * t ^ (-m))) *
          ((y ^ (ν / 2) * y ^ (m / 2)) * (ξ ^ (-ν / 2) * ξ ^ (m / 2))) *
          Real.exp (-(y + ξ) / (2 * t)) * normBesselI m (Real.sqrt (y * ξ) / t) := by ring
    _ = ((1 / 2 ^ (m + 1)) * t ^ (-(m + 1))) * (y ^ ((ν + m) / 2) * ξ ^ ((m - ν) / 2)) *
          Real.exp (-(y + ξ) / (2 * t)) * normBesselI m (Real.sqrt (y * ξ) / t) := by
        rw [ht_pow, hy_pow, hξ_pow]
    _ = _ := by ring

private lemma hasDerivAt_sqrt_mul_div {y ξ t : ℝ} (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ) :
    HasDerivAt (fun u : ℝ ↦ Real.sqrt (u * ξ) / t) (Real.sqrt (y * ξ) / (2 * t * y)) y := by
  have hsq_ne : Real.sqrt (y * ξ) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hy hξ)).ne'
  refine (((Real.hasDerivAt_sqrt (mul_ne_zero hy.ne' hξ.ne')).comp y
    (((hasDerivAt_id' y).mul_const ξ).congr_deriv (by ring))).div_const t).congr_deriv ?_
  calc 1 / (2 * Real.sqrt (y * ξ)) * ξ / t
      = (Real.sqrt (y * ξ) ^ 2) / (2 * Real.sqrt (y * ξ) * t * y) := by
        rw [Real.sq_sqrt (mul_pos hy hξ).le]; field_simp [hy.ne', ht.ne', hsq_ne]
    _ = Real.sqrt (y * ξ) / (2 * t * y) := by field_simp [hy.ne', ht.ne', hsq_ne]

private lemma hasDerivAt_fellerFundSol_time {α t y ξ : ℝ} (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ) :
    HasDerivAt (fun s ↦ fellerFundSol α s y ξ)
      ((ξ ^ ((|fellerNu α| - fellerNu α) / 2) / 2 ^ (|fellerNu α| + 1)) *
        (t ^ (-(|fellerNu α| + 1)) * y ^ ((fellerNu α + |fellerNu α|) / 2) *
          Real.exp (-(y + ξ) / (2 * t))) *
        ((-(|fellerNu α| + 1) / t + (y + ξ) / (2 * t ^ 2)) *
            normBesselI |fellerNu α| (Real.sqrt (y * ξ) / t) -
          (Real.sqrt (y * ξ) / t ^ 2) *
            deriv (normBesselI |fellerNu α|) (Real.sqrt (y * ξ) / t))) t := by
  set m := |fellerNu α|; set p := (fellerNu α + m) / 2
  set C₀ := ξ ^ ((m - fellerNu α) / 2) / 2 ^ (m + 1)
  have hEq : (fun s ↦ fellerFundSol α s y ξ) =ᶠ[𝓝 t] fun s ↦
      C₀ * y ^ p * (s ^ (-(m + 1)) * Real.exp (-(y + ξ) / (2 * s)) *
        normBesselI m (Real.sqrt (y * ξ) / s)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [fellerFundSol_eq_normBesselI hs hy hξ]; dsimp only [C₀, m, p]; ring
  have hd_arg : HasDerivAt (fun s : ℝ ↦ -(y + ξ) / (2 * s)) ((y + ξ) / (2 * t ^ 2)) t := by
    refine (((hasDerivAt_inv ht.ne').const_mul (-(y + ξ) / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by ring)).congr_deriv ?_
    field_simp [ht.ne']
  have hz : Real.sqrt (y * ξ) / t ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.mpr (mul_pos hy hξ)).ne' ht.ne'
  have hd_z : HasDerivAt (fun s : ℝ ↦ Real.sqrt (y * ξ) / s) (-Real.sqrt (y * ξ) / t ^ 2) t := by
    refine (((hasDerivAt_inv ht.ne').const_mul (Real.sqrt (y * ξ))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by ring)).congr_deriv ?_
    field_simp [ht.ne']
  have hd_g : HasDerivAt (fun s : ℝ ↦ normBesselI m (Real.sqrt (y * ξ) / s))
      (deriv (normBesselI m) (Real.sqrt (y * ξ) / t) * (-Real.sqrt (y * ξ) / t ^ 2)) t := by
    rw [(hasDerivAt_normBesselI hz).deriv]
    exact HasDerivAt.comp (h₂ := normBesselI m) t (hasDerivAt_normBesselI hz) hd_z
  refine ((((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).mul
    ((Real.hasDerivAt_exp _).comp t hd_arg)).mul hd_g).const_mul (C₀ * y ^ p)).congr_deriv ?_
    |>.congr_of_eventuallyEq hEq
  dsimp only [Pi.mul_apply, Function.comp_def, C₀]
  rw [Real.rpow_sub_one ht.ne']; field_simp [ht.ne']; ring

private lemma hasDerivAt_fellerFundSol_space {α t y ξ : ℝ} (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ) :
    HasDerivAt (fun u ↦ fellerFundSol α t u ξ)
      ((ξ ^ ((|fellerNu α| - fellerNu α) / 2) / 2 ^ (|fellerNu α| + 1)) *
        (t ^ (-(|fellerNu α| + 1)) * y ^ ((fellerNu α + |fellerNu α|) / 2) *
          Real.exp (-(y + ξ) / (2 * t))) *
        ((((fellerNu α + |fellerNu α|) / 2) / y - 1 / (2 * t)) *
            normBesselI |fellerNu α| (Real.sqrt (y * ξ) / t) +
          (Real.sqrt (y * ξ) / (2 * t * y)) *
            deriv (normBesselI |fellerNu α|) (Real.sqrt (y * ξ) / t))) y := by
  set m := |fellerNu α|; set p := (fellerNu α + m) / 2
  set C₁ := (ξ ^ ((m - fellerNu α) / 2) / 2 ^ (m + 1)) * t ^ (-(m + 1))
  have hEq : (fun u ↦ fellerFundSol α t u ξ) =ᶠ[𝓝 y] fun u ↦
      C₁ * (u ^ p * Real.exp (-(u + ξ) / (2 * t)) * normBesselI m (Real.sqrt (u * ξ) / t)) := by
    filter_upwards [Ioi_mem_nhds hy] with u hu
    rw [fellerFundSol_eq_normBesselI ht hu hξ]; dsimp only [C₁, m, p]; ring
  have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u + ξ) / (2 * t)))
      (Real.exp (-(y + ξ) / (2 * t)) * (-1 / (2 * t))) y :=
    (Real.hasDerivAt_exp _).comp y
      ((((hasDerivAt_id' y).add_const ξ).neg.div_const (2 * t)).congr_deriv (by ring))
  have hz : Real.sqrt (y * ξ) / t ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.mpr (mul_pos hy hξ)).ne' ht.ne'
  have hd_g : HasDerivAt (fun u : ℝ ↦ normBesselI m (Real.sqrt (u * ξ) / t))
      (deriv (normBesselI m) (Real.sqrt (y * ξ) / t) * (Real.sqrt (y * ξ) / (2 * t * y))) y := by
    rw [(hasDerivAt_normBesselI hz).deriv]
    exact HasDerivAt.comp (h₂ := normBesselI m) y
      (hasDerivAt_normBesselI hz) (hasDerivAt_sqrt_mul_div ht hy hξ)
  refine ((((Real.hasDerivAt_rpow_const (Or.inl hy.ne')).mul hd_exp).mul
    hd_g).const_mul C₁).congr_deriv ?_ |>.congr_of_eventuallyEq hEq
  dsimp only [Pi.mul_apply, C₁]
  rw [Real.rpow_sub_one hy.ne']; field_simp [hy.ne', ht.ne']; ring

private lemma hasDerivAt_deriv_fellerFundSol_space {α t y ξ : ℝ}
    (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ) :
    HasDerivAt (deriv (fun u ↦ fellerFundSol α t u ξ))
      ((ξ ^ ((|fellerNu α| - fellerNu α) / 2) / 2 ^ (|fellerNu α| + 1)) *
        (t ^ (-(|fellerNu α| + 1)) * y ^ ((fellerNu α + |fellerNu α|) / 2) *
          Real.exp (-(y + ξ) / (2 * t))) *
        ((((((fellerNu α + |fellerNu α|) / 2) * ((fellerNu α + |fellerNu α|) / 2 - 1)) / y ^ 2 -
            ((fellerNu α + |fellerNu α|) / 2) / (y * t) + 1 / (4 * t ^ 2) +
            ξ / (4 * y * t ^ 2)) *
            normBesselI |fellerNu α| (Real.sqrt (y * ξ) / t)) +
          ((((fellerNu α + |fellerNu α|) / 2) / y ^ 2 - 1 / (2 * y * t) -
            (2 * |fellerNu α| + 2) / (4 * y ^ 2)) * (Real.sqrt (y * ξ) / t) *
            deriv (normBesselI |fellerNu α|) (Real.sqrt (y * ξ) / t)))) y := by
  set m := |fellerNu α|; set p := (fellerNu α + m) / 2
  set C₁ := (ξ ^ ((m - fellerNu α) / 2) / 2 ^ (m + 1)) * t ^ (-(m + 1))
  have hEq : deriv (fun u ↦ fellerFundSol α t u ξ) =ᶠ[𝓝 y] fun u ↦
      C₁ * (u ^ p * Real.exp (-(u + ξ) / (2 * t))) *
        ((p / u - 1 / (2 * t)) * normBesselI m (Real.sqrt (u * ξ) / t) +
          (Real.sqrt (u * ξ) / (2 * t * u)) *
            deriv (normBesselI m) (Real.sqrt (u * ξ) / t)) := by
    filter_upwards [Ioi_mem_nhds hy] with u hu
    rw [(hasDerivAt_fellerFundSol_space ht hu hξ).deriv]; dsimp only [C₁, m, p]; ring
  have hd_pref : HasDerivAt (fun u : ℝ ↦ C₁ * (u ^ p * Real.exp (-(u + ξ) / (2 * t))))
      (C₁ * (y ^ p * Real.exp (-(y + ξ) / (2 * t))) * (p / y - 1 / (2 * t))) y := by
    have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u + ξ) / (2 * t)))
        (Real.exp (-(y + ξ) / (2 * t)) * (-1 / (2 * t))) y :=
      (Real.hasDerivAt_exp _).comp y
        ((((hasDerivAt_id' y).add_const ξ).neg.div_const (2 * t)).congr_deriv (by ring))
    refine (((Real.hasDerivAt_rpow_const (Or.inl hy.ne')).mul hd_exp).const_mul C₁).congr_deriv ?_
    rw [Real.rpow_sub_one hy.ne']; field_simp [hy.ne', ht.ne']; ring
  have hd_c1 : HasDerivAt (fun u : ℝ ↦ p / u - 1 / (2 * t)) (-p / y ^ 2) y := by
    refine (((hasDerivAt_inv hy.ne').const_mul p |>.sub_const (1 / (2 * t))).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by ring)).congr_deriv ?_
    field_simp [hy.ne']
  have hz : Real.sqrt (y * ξ) / t ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.mpr (mul_pos hy hξ)).ne' ht.ne'
  have hd_z := hasDerivAt_sqrt_mul_div ht hy hξ
  have hd_g : HasDerivAt (fun u : ℝ ↦ normBesselI m (Real.sqrt (u * ξ) / t))
      (deriv (normBesselI m) (Real.sqrt (y * ξ) / t) * (Real.sqrt (y * ξ) / (2 * t * y))) y := by
    rw [(hasDerivAt_normBesselI hz).deriv]
    exact HasDerivAt.comp (h₂ := normBesselI m) y (hasDerivAt_normBesselI hz) hd_z
  have hd_c2 : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u * ξ) / (2 * t * u))
      (-Real.sqrt (y * ξ) / (4 * t * y ^ 2)) y := by
    have hd_inv : HasDerivAt (fun u : ℝ ↦ 1 / (2 * u)) (-1 / (2 * y ^ 2)) y := by
      refine (((hasDerivAt_inv hy.ne').const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by ring)).congr_deriv ?_
      field_simp [hy.ne']
    refine ((hd_z.mul hd_inv).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by dsimp only [Pi.mul_apply]; ring)).congr_deriv ?_
    field_simp [hy.ne', ht.ne']; ring
  have hd_dg : HasDerivAt (fun u : ℝ ↦ deriv (normBesselI m) (Real.sqrt (u * ξ) / t))
      ((normBesselI m (Real.sqrt (y * ξ) / t) -
          (2 * m + 1) / (Real.sqrt (y * ξ) / t) *
            deriv (normBesselI m) (Real.sqrt (y * ξ) / t)) *
        (Real.sqrt (y * ξ) / (2 * t * y))) y :=
    HasDerivAt.comp (h₂ := deriv (normBesselI m)) y (hasDerivAt_deriv_normBesselI hz) hd_z
  refine ((hd_pref.mul ((hd_c1.mul hd_g).add (hd_c2.mul hd_dg))).congr_deriv ?_)
    |>.congr_of_eventuallyEq hEq
  dsimp only [Pi.mul_apply, Pi.add_apply, C₁]
  field_simp [hy.ne', ht.ne', hz]
  calc
    (2 * t * p - y) * ((2 * t * p - y) * normBesselI m (Real.sqrt (y * ξ) / t) +
        Real.sqrt (y * ξ) * deriv (normBesselI m) (Real.sqrt (y * ξ) / t)) * 4 +
      ((-(2 ^ 2 * t ^ 2 * p * normBesselI m (Real.sqrt (y * ξ) / t)) +
          (2 * t * p - y) * Real.sqrt (y * ξ) * deriv (normBesselI m) (Real.sqrt (y * ξ) / t)) * 4 +
        Real.sqrt (y * ξ) * (-(2 ^ 2 * t * deriv (normBesselI m) (Real.sqrt (y * ξ) / t)) +
          4 * (Real.sqrt (y * ξ) * normBesselI m (Real.sqrt (y * ξ) / t) -
            t * deriv (normBesselI m) (Real.sqrt (y * ξ) / t) * (m * 2 + 1))))
      = 2 * (2 * normBesselI m (Real.sqrt (y * ξ) / t) *
            (t * p * 4 * (t * (p - 1) - y) + y ^ 2 + Real.sqrt (y * ξ) * Real.sqrt (y * ξ)) +
          Real.sqrt (y * ξ) * deriv (normBesselI m) (Real.sqrt (y * ξ) / t) *
            ((2 * t * p - y) * 4 - 2 ^ 2 * (m + 1) * t)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (mul_pos hy hξ).le]

/-- For $\alpha \ne 1$ and $\xi > 0$, $(t, y) \mapsto \mathcal{E}_\alpha(t, y; \xi)$ solves
Feller's forward Fokker--Planck equation $u_t = (2 y u)_{yy} - (c_{\mathrm{fwd}} u)_y$ on
$(0, \infty) \times (0, \infty)$ with $c_{\mathrm{fwd}} = (1 - 2\alpha)/(1 - \alpha)$. -/
theorem fellerFundSol_solvesFellerEqOn {α ξ : ℝ} (hα : α ≠ 1) (hξ : 0 < ξ) :
    SolvesFellerEqOn 2 0 (fellerForwardC α) (Set.Ioi 0) (fun t y ↦ fellerFundSol α t y ξ) := by
  rw [solvesFellerEqOn_zero_drift_iff_expanded]
  intro t ht y hy
  have hdt := hasDerivAt_fellerFundSol_time (α := α) ht hy hξ
  have hdy := hasDerivAt_fellerFundSol_space (α := α) ht hy hξ
  have hdyy := hasDerivAt_deriv_fellerFundSol_space (α := α) ht hy hξ
  refine ⟨hdt.differentiableAt, hdy.differentiableAt, hdyy.differentiableAt, ?_⟩
  rw [hdt.deriv, hdy.deriv, hdyy.deriv, fellerForwardC_eq_two_mul hα]
  set ν := fellerNu α; set m := |ν|; set p := (ν + m) / 2
  have hp_quad : p * (p - ν) = 0 := by
    rcases le_total 0 ν with hν | hν <;> simp [p, m, abs_of_nonneg, abs_of_nonpos, hν]
  have hp_lin : 2 * p - ν = m := by
    rcases le_total 0 ν with hν | hν <;> simp [p, m, abs_of_nonneg, abs_of_nonpos, hν]; ring
  have hp_shift : 2 * p + 1 - ν = m + 1 := by linarith
  set g := normBesselI m (Real.sqrt (y * ξ) / t)
  set dg := deriv (normBesselI m) (Real.sqrt (y * ξ) / t)
  set z := Real.sqrt (y * ξ) / t
  rw [show Real.sqrt (y * ξ) / (2 * t * y) = z / (2 * y) by simp [z]; ring,
    show Real.sqrt (y * ξ) / t ^ 2 = z / t by simp [z]; ring, ← hp_shift]
  have h1 : (-(2 * p + 1 - ν)) / t + (y + ξ) / (2 * t ^ 2) =
      2 * y * ((p * (p - 1)) / y ^ 2 - p / (y * t) + 1 / (4 * t ^ 2) + ξ / (4 * y * t ^ 2)) +
        (2 * 2 - 2 * (1 + ν)) * (p / y - 1 / (2 * t)) := by
    have h0 : 2 * p * (p - ν) / y = 0 := by
      rw [show 2 * p * (p - ν) / y = 2 * (p * (p - ν)) / y by ring, hp_quad]; ring
    calc (-(2 * p + 1 - ν)) / t + (y + ξ) / (2 * t ^ 2)
        = 2 * p * (p - ν) / y + (-(2 * p + 1 - ν)) / t + (y + ξ) / (2 * t ^ 2) := by rw [h0]; ring
      _ = _ := by field_simp [hy.ne', ht.ne']; ring
  have h2 : -(z / t) =
      2 * y * ((p / y ^ 2 - 1 / (2 * y * t) - (2 * m + 2) / (4 * y ^ 2)) * z) +
        (2 * 2 - 2 * (1 + ν)) * (z / (2 * y)) := by
    have h0 : ((2 * p - ν) - m) * z / y = 0 := by rw [hp_lin]; ring
    calc -(z / t) = ((2 * p - ν) - m) * z / y - z / t := by rw [h0]; ring
      _ = _ := by field_simp [hy.ne', ht.ne']; ring
  rw [show ((-(2 * p + 1 - ν)) / t + (y + ξ) / (2 * t ^ 2)) * g - z / t * dg =
    ((-(2 * p + 1 - ν)) / t + (y + ξ) / (2 * t ^ 2)) * g + (-(z / t)) * dg by ring, h1, h2]; ring

/-- For $\alpha \ne 1$ and $\xi > 0$, the transposed kernel
$(t, y) \mapsto \mathcal{E}_\alpha(t, \xi; y) = (\xi/y)^\nu \mathcal{E}_\alpha(t, y; \xi)$ solves
Feller's backward equation $u_t = (2 y u)_{yy} - (c_{\mathrm{back}} u)_y$ on
$(0, \infty) \times (0, \infty)$ with $c_{\mathrm{back}} = (3 - 2\alpha)/(1 - \alpha)$. -/
theorem fellerFundSol_swap_solvesFellerEqOn {α ξ : ℝ} (hα : α ≠ 1) (hξ : 0 < ξ) :
    SolvesFellerEqOn 2 0 (fellerBackwardC α) (Set.Ioi 0) (fun t y ↦ fellerFundSol α t ξ y) := by
  rw [solvesFellerEqOn_zero_drift_iff_expanded]
  intro t ht y hy
  set ν := fellerNu α
  have hfwd := solvesFellerEqOn_zero_drift_iff_expanded.mp (fellerFundSol_solvesFellerEqOn hα hξ)
  have hscale {u : ℝ} (hu : 0 < u) :
      HasDerivAt (fun w ↦ fellerFundSol α t ξ w)
        ((-ν * ξ ^ ν * u ^ (-ν - 1)) * fellerFundSol α t u ξ +
          (ξ ^ ν * u ^ (-ν)) * deriv (fun w ↦ fellerFundSol α t w ξ) u) u := by
    have hu_eq : (fun w ↦ fellerFundSol α t ξ w) =ᶠ[𝓝 u]
        fun w ↦ ξ ^ ν * w ^ (-ν) * fellerFundSol α t w ξ := by
      filter_upwards [Ioi_mem_nhds hu] with w hw
      rw [fellerFundSol_swap hw hξ, Real.div_rpow hξ.le hw.le, div_eq_mul_inv, Real.rpow_neg hw.le]
    have hd_u : HasDerivAt (fun w : ℝ ↦ ξ ^ ν * w ^ (-ν)) (-ν * ξ ^ ν * u ^ (-ν - 1)) u :=
      ((Real.hasDerivAt_rpow_const (p := -ν) (Or.inl hu.ne')).const_mul (ξ ^ ν)).congr_deriv
        (by ring)
    exact (hd_u.mul (hfwd t ht u hu).2.1.hasDerivAt).congr_of_eventuallyEq hu_eq
  obtain ⟨hv_t, hv_y, hv_yy, hpde_fwd⟩ := hfwd t ht y hy
  have hd1 := hscale hy
  have hEq_d1 : deriv (fun u ↦ fellerFundSol α t ξ u) =ᶠ[𝓝 y] fun u ↦
      (-ν * ξ ^ ν) * (u ^ (-ν - 1) * fellerFundSol α t u ξ) +
        ξ ^ ν * (u ^ (-ν) * deriv (fun w ↦ fellerFundSol α t w ξ) u) := by
    filter_upwards [Ioi_mem_nhds hy] with u hu; rw [(hscale hu).deriv]; ring
  have hd2 : HasDerivAt (deriv (fun u ↦ fellerFundSol α t ξ u))
      ((-ν * ξ ^ ν) * (((-ν - 1) * y ^ (-ν - 2)) * fellerFundSol α t y ξ +
          y ^ (-ν - 1) * deriv (fun w ↦ fellerFundSol α t w ξ) y) +
        ξ ^ ν * ((-ν * y ^ (-ν - 1)) * deriv (fun w ↦ fellerFundSol α t w ξ) y +
          y ^ (-ν) * deriv (deriv (fun w ↦ fellerFundSol α t w ξ)) y)) y :=
    ((((Real.hasDerivAt_rpow_const (p := -ν - 1) (Or.inl hy.ne')).congr_deriv
      (by ring)).mul hv_y.hasDerivAt).const_mul (-ν * ξ ^ ν) |>.add
      (((Real.hasDerivAt_rpow_const (p := -ν) (Or.inl hy.ne')).mul hv_yy.hasDerivAt).const_mul
        (ξ ^ ν))).congr_of_eventuallyEq hEq_d1
  have hEq_t : (fun s ↦ fellerFundSol α s ξ y) = fun s ↦ (ξ / y) ^ ν * fellerFundSol α s y ξ :=
    funext fun s ↦ fellerFundSol_swap hy hξ
  have hyν : y ^ ν * y ^ (-ν) = 1 := by rw [← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero]
  refine ⟨?_, hd1.differentiableAt, hd2.differentiableAt, ?_⟩
  · rw [hEq_t]; exact hv_t.const_mul _
  · rw [hEq_t, deriv_const_mul_field ((ξ / y) ^ ν), hpde_fwd, hd1.deriv, hd2.deriv,
      fellerForwardC_eq_two_mul hα, fellerBackwardC_eq_two_mul hα,
      Real.div_rpow hξ.le hy.le, div_eq_mul_inv, Real.rpow_neg hy.le,
      Real.rpow_sub_one hy.ne',
      show -ν - 2 = (-ν - 1) - 1 by ring, Real.rpow_sub_one hy.ne', Real.rpow_sub_one hy.ne']
    field_simp [hy.ne']
    linear_combination (2 * y * ν * deriv (fun w ↦ fellerFundSol α t w ξ) y) * hyν

/-! ### 3. Boundary Asymptotics (`y → 0⁺`, `y → ∞`) and Large-Time Decay (`t → ∞`) -/

private lemma tendsto_normBesselI_nhdsGT_zero {m t ξ : ℝ} (ht : 0 < t) (hξ : 0 < ξ) :
    Tendsto (fun y : ℝ ↦ normBesselI m (Real.sqrt (y * ξ) / t))
      (𝓝[>] 0) (𝓝 (Real.Gamma (m + 1))⁻¹) := by
  refine (Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero m).comp
    (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have hcont : Continuous (fun y : ℝ ↦ Real.sqrt (y * ξ) / t) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto 0)
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact div_pos (Real.sqrt_pos.mpr (mul_pos hy hξ)) ht

private lemma tendsto_exp_neg_add_nhdsGT_zero (t ξ : ℝ) :
    Tendsto (fun y : ℝ ↦ Real.exp (-(y + ξ) / (2 * t))) (𝓝[>] 0)
      (𝓝 (Real.exp (-ξ / (2 * t)))) := by
  have hcont : Continuous (fun y : ℝ ↦ Real.exp (-(y + ξ) / (2 * t))) := by fun_prop
  exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto 0)

/-- For $\alpha < 1$ (in particular $0 < \alpha < 1$, where $\nu < 0$),
$\mathcal{E}_\alpha(t, y; \xi)$ converges as $y \to 0^+$ to the strictly positive boundary value
$(2t)^{-1} (\xi / (2t))^{-\nu} e^{-\xi/(2t)} / \Gamma(1 - \nu)$. -/
theorem tendsto_fellerFundSol_nhdsGT_zero_of_lt_one {α t ξ : ℝ}
    (hα : α < 1) (ht : 0 < t) (hξ : 0 < ξ) :
    Tendsto (fun y ↦ fellerFundSol α t y ξ) (𝓝[>] 0)
      (𝓝 ((1 / (2 * t)) * (ξ / (2 * t)) ^ (-fellerNu α) * Real.exp (-ξ / (2 * t)) /
        Real.Gamma (1 - fellerNu α))) := by
  have hm : |fellerNu α| = -fellerNu α := abs_of_neg (fellerNu_neg hα)
  have hlim := ((tendsto_const_nhds (x :=
      (ξ ^ ((-fellerNu α - fellerNu α) / 2) / 2 ^ (-fellerNu α + 1)) *
        t ^ (-(-fellerNu α + 1)))).mul (tendsto_exp_neg_add_nhdsGT_zero t ξ)).mul
    (tendsto_normBesselI_nhdsGT_zero (m := -fellerNu α) ht hξ)
  have htν : t ^ (-fellerNu α) * t ^ fellerNu α = 1 := by
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  have hval : (ξ ^ ((-fellerNu α - fellerNu α) / 2) / 2 ^ (-fellerNu α + 1)) *
      t ^ (-(-fellerNu α + 1)) * Real.exp (-ξ / (2 * t)) * (Real.Gamma (-fellerNu α + 1))⁻¹ =
      (1 / (2 * t)) * (ξ / (2 * t)) ^ (-fellerNu α) * Real.exp (-ξ / (2 * t)) /
        Real.Gamma (1 - fellerNu α) := by
    rw [show (-fellerNu α - fellerNu α) / 2 = -fellerNu α by ring,
      show -(-fellerNu α + 1) = -1 + fellerNu α by ring,
      Real.div_rpow hξ.le (by positivity), Real.mul_rpow zero_le_two ht.le,
      Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_add ht, Real.rpow_neg_one,
      show -fellerNu α + 1 = 1 - fellerNu α by ring, div_eq_mul_inv]
    field_simp [ht.ne']; linear_combination (Real.Gamma (1 - fellerNu α))⁻¹ * htν
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [fellerFundSol_eq_normBesselI ht hy hξ, hm,
    show (fellerNu α + -fellerNu α) / 2 = (0 : ℝ) by ring, Real.rpow_zero]; ring

/-- For $\alpha > 1$ ($\nu > 0$), $\mathcal{E}_\alpha(t, y; \xi) / y^\nu$ converges as $y \to 0^+$
to $(2t)^{-1} (2t)^{-\nu} e^{-\xi/(2t)} / \Gamma(\nu + 1) > 0$. -/
theorem tendsto_fellerFundSol_div_rpow_nhdsGT_zero_of_one_lt {α t ξ : ℝ}
    (hα : 1 < α) (ht : 0 < t) (hξ : 0 < ξ) :
    Tendsto (fun y ↦ fellerFundSol α t y ξ / y ^ fellerNu α) (𝓝[>] 0)
      (𝓝 ((1 / (2 * t)) * (2 * t) ^ (-fellerNu α) * Real.exp (-ξ / (2 * t)) /
        Real.Gamma (fellerNu α + 1))) := by
  have hm : |fellerNu α| = fellerNu α := abs_of_pos (fellerNu_pos hα)
  have hlim := ((tendsto_const_nhds (x :=
      (1 / 2 ^ (fellerNu α + 1)) * t ^ (-(fellerNu α + 1)))).mul
      (tendsto_exp_neg_add_nhdsGT_zero t ξ)).mul
    (tendsto_normBesselI_nhdsGT_zero (m := fellerNu α) ht hξ)
  have htν : t ^ fellerNu α * t ^ (-fellerNu α) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  have hval : (1 / 2 ^ (fellerNu α + 1)) * t ^ (-(fellerNu α + 1)) * Real.exp (-ξ / (2 * t)) *
      (Real.Gamma (fellerNu α + 1))⁻¹ =
      (1 / (2 * t)) * (2 * t) ^ (-fellerNu α) * Real.exp (-ξ / (2 * t)) /
        Real.Gamma (fellerNu α + 1) := by
    rw [Real.mul_rpow zero_le_two ht.le, Real.rpow_neg zero_le_two, Real.rpow_neg ht.le,
      Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_add ht, Real.rpow_one, div_eq_mul_inv]
    field_simp [ht.ne']; rw [htν]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hy_ne : y ^ fellerNu α ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  rw [fellerFundSol_eq_normBesselI ht hy hξ, hm, sub_self, zero_div, Real.rpow_zero,
    show (fellerNu α + fellerNu α) / 2 = fellerNu α by ring]
  field_simp [hy_ne]

/-- For $\alpha > 1$, $\mathcal{E}_\alpha(t, y; \xi) \to 0$ as $y \to 0^+$. -/
theorem tendsto_fellerFundSol_nhdsGT_zero_of_one_lt {α t ξ : ℝ}
    (hα : 1 < α) (ht : 0 < t) (hξ : 0 < ξ) :
    Tendsto (fun y ↦ fellerFundSol α t y ξ) (𝓝[>] 0) (𝓝 0) := by
  have hν : 0 < fellerNu α := fellerNu_pos hα
  have hy_pow : Tendsto (fun y : ℝ ↦ y ^ fellerNu α) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun y : ℝ ↦ y ^ fellerNu α) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hν.le
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    convert hcont.tendsto 0; exact (Real.zero_rpow hν.ne').symm
  have hprod := (tendsto_fellerFundSol_div_rpow_nhdsGT_zero_of_one_lt hα ht hξ).mul hy_pow
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy _).ne'

private lemma normBesselI_le_exp_div_gamma {m z : ℝ} (hm : 0 ≤ m) (hz : 0 < z) :
    normBesselI m z ≤ Real.exp z / Real.Gamma (m + 1) := by
  have hgam_pos : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [normBesselI, show Real.exp z / Real.Gamma (m + 1) =
    (z / 2) ^ (-m) * ((z / 2) ^ m * Real.exp z / Real.Gamma (m + 1)) by
      rw [← mul_div_assoc, ← mul_assoc, ← Real.rpow_add (by positivity),
        neg_add_cancel, Real.rpow_zero, one_mul]]
  exact mul_le_mul_of_nonneg_left (besselI_le_rpow_mul_exp hm hz.le) (by positivity)

/-- **Source Erratum 2a**: For all $\alpha \ne 1$, $t > 0$, $\xi > 0$, and $y \ge 16\xi$,
$\mathcal{E}_\alpha(t, y; \xi)$ satisfies the monotone exponential upper bound
$C y^{(\nu + |\nu|)/2} e^{-y/(4t)}$ (and is strictly positive everywhere on $(0, \infty)^3$),
refuting the cosine oscillation in line 223 of `arXiv:2501.18721v1`. -/
theorem fellerFundSol_le_exp {α t y ξ : ℝ} (ht : 0 < t) (hξ : 0 < ξ) (hy : 16 * ξ ≤ y) :
    fellerFundSol α t y ξ ≤
      ((ξ ^ ((|fellerNu α| - fellerNu α) / 2) / 2 ^ (|fellerNu α| + 1)) *
        t ^ (-(|fellerNu α| + 1)) / Real.Gamma (|fellerNu α| + 1)) *
      y ^ ((fellerNu α + |fellerNu α|) / 2) * Real.exp (-y / (4 * t)) := by
  have hy_pos : 0 < y := by linarith
  set ν := fellerNu α; set m := |ν|
  have hm : 0 ≤ m := abs_nonneg ν
  have hgam_pos : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hb := normBesselI_le_exp_div_gamma hm (div_pos (Real.sqrt_pos.mpr (mul_pos hy_pos hξ)) ht)
  have hsqrt_le : Real.sqrt (y * ξ) ≤ y / 4 := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  have hexp_le : Real.exp (-(y + ξ) / (2 * t)) * Real.exp (Real.sqrt (y * ξ) / t) ≤
      Real.exp (-y / (4 * t)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    calc -(y + ξ) / (2 * t) + Real.sqrt (y * ξ) / t
        ≤ -(y + ξ) / (2 * t) + (y / 4) / t :=
          add_le_add_right (div_le_div_of_nonneg_right hsqrt_le ht.le) _
      _ = -y / (4 * t) - ξ / (2 * t) := by ring
      _ ≤ -y / (4 * t) := sub_le_self _ (by positivity)
  rw [fellerFundSol_eq_normBesselI ht hy_pos hξ]
  have h1 : (ξ ^ ((m - ν) / 2) / 2 ^ (m + 1)) * (t ^ (-(m + 1)) * y ^ ((ν + m) / 2) *
      Real.exp (-(y + ξ) / (2 * t)) * normBesselI m (Real.sqrt (y * ξ) / t)) ≤
    (ξ ^ ((m - ν) / 2) / 2 ^ (m + 1)) * (t ^ (-(m + 1)) * y ^ ((ν + m) / 2) *
      Real.exp (-(y + ξ) / (2 * t)) * (Real.exp (Real.sqrt (y * ξ) / t) / Real.Gamma (m + 1))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (a := ((ξ ^ ((m - ν) / 2) / 2 ^ (m + 1)) *
    t ^ (-(m + 1)) / Real.Gamma (m + 1)) * y ^ ((ν + m) / 2)) hexp_le (by positivity)
  linarith [show (ξ ^ ((m - ν) / 2) / 2 ^ (m + 1)) * (t ^ (-(m + 1)) * y ^ ((ν + m) / 2) *
      Real.exp (-(y + ξ) / (2 * t)) * (Real.exp (Real.sqrt (y * ξ) / t) / Real.Gamma (m + 1))) =
    ((ξ ^ ((m - ν) / 2) / 2 ^ (m + 1)) * t ^ (-(m + 1)) / Real.Gamma (m + 1)) *
      y ^ ((ν + m) / 2) *
      (Real.exp (-(y + ξ) / (2 * t)) * Real.exp (Real.sqrt (y * ξ) / t)) by ring]

/-- Spatial decay $\mathcal{E}_\alpha(t, y; \xi) \to 0$ as $y \to +\infty$ for all
$\alpha \in \mathbb{R}$, $t > 0$, and $\xi > 0$. -/
theorem tendsto_fellerFundSol_atTop_y {α t ξ : ℝ} (ht : 0 < t) (hξ : 0 < ξ) :
    Tendsto (fun y ↦ fellerFundSol α t y ξ) atTop (𝓝 0) := by
  set ν := fellerNu α; set m := |ν|
  set C := (ξ ^ ((m - ν) / 2) / 2 ^ (m + 1)) * t ^ (-(m + 1)) / Real.Gamma (m + 1)
  obtain ⟨n, hn⟩ := exists_nat_ge ((ν + m) / 2)
  have hdom : Tendsto (fun y : ℝ ↦ C * (4 * t) ^ ((ν + m) / 2) *
      ((y / (4 * t)) ^ n * Real.exp (-(y / (4 * t))))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (tendsto_id.atTop_div_const (by positivity))).const_mul (C * (4 * t) ^ ((ν + m) / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (fellerFundSol_pos ht hy hξ).le
  · filter_upwards [eventually_ge_atTop (16 * ξ), eventually_ge_atTop (4 * t)] with y hy16 hy4
    have hy_pos : 0 < y := by linarith
    have hgam : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by linarith [abs_nonneg ν])
    have hpow : (y / (4 * t)) ^ ((ν + m) / 2) ≤ (y / (4 * t)) ^ n := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ((one_le_div (by positivity)).mpr hy4) hn
    refine (fellerFundSol_le_exp ht hξ hy16).trans ?_
    rw [show y ^ ((ν + m) / 2) = (4 * t) ^ ((ν + m) / 2) * (y / (4 * t)) ^ ((ν + m) / 2) by
        rw [← Real.mul_rpow (by positivity) (by positivity), mul_div_cancel₀ _ (by positivity)],
      show -y / (4 * t) = -(y / (4 * t)) by ring,
      show C * ((4 * t) ^ ((ν + m) / 2) * (y / (4 * t)) ^ ((ν + m) / 2)) *
        Real.exp (-(y / (4 * t))) = C * (4 * t) ^ ((ν + m) / 2) *
        ((y / (4 * t)) ^ ((ν + m) / 2) * Real.exp (-(y / (4 * t)))) by ring]
    gcongr

/-- Large-time decay $\mathcal{E}_\alpha(t, y; \xi) \to 0$ as $t \to +\infty$ for every fixed
$y > 0$ and $\xi > 0$ (`main.tex` line 239). -/
theorem tendsto_fellerFundSol_atTop_time {α y ξ : ℝ} (hy : 0 < y) (hξ : 0 < ξ) :
    Tendsto (fun t ↦ fellerFundSol α t y ξ) atTop (𝓝 0) := by
  set ν := fellerNu α; set m := |ν|
  have hm : 0 ≤ m := abs_nonneg ν; have hm1 : 0 < m + 1 := by linarith
  have hgam_pos : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos hm1
  set K := (ξ ^ ((m - ν) / 2) / 2 ^ (m + 1)) * y ^ ((ν + m) / 2) / Real.Gamma (m + 1)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (Real.sqrt (y * ξ) / t)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)
  have hdom : Tendsto (fun t : ℝ ↦ K * (t ^ (-(m + 1)) * Real.exp (Real.sqrt (y * ξ) / t)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hm1).mul hexp).const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (fellerFundSol_pos ht hy hξ).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hz_pos : 0 < Real.sqrt (y * ξ) / t := div_pos (Real.sqrt_pos.mpr (mul_pos hy hξ)) ht
    have h1 : t ^ (-(m + 1)) * y ^ ((ν + m) / 2) * Real.exp (-(y + ξ) / (2 * t)) ≤
        t ^ (-(m + 1)) * y ^ ((ν + m) / 2) * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))) (by positivity)
    rw [fellerFundSol_eq_normBesselI ht hy hξ, show K * (t ^ (-(m + 1)) *
      Real.exp (Real.sqrt (y * ξ) / t)) = (ξ ^ ((m - ν) / 2) / 2 ^ (m + 1)) *
      (t ^ (-(m + 1)) * y ^ ((ν + m) / 2) * 1 *
        (Real.exp (Real.sqrt (y * ξ) / t) / Real.Gamma (m + 1))) by dsimp only [K]; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 (normBesselI_le_exp_div_gamma hm hz_pos)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.besselI_pos (by linarith) hz_pos).le)
      (by positivity)) (by positivity)

/-- **Source Erratum 2a (backward vs. forward drift in `\eqref{E}`)**: For all $\alpha \ne 1$ and
$\xi > 0$, $(t, y) \mapsto \mathcal{E}_\alpha(t, y; \xi)$ does not solve Feller's equation with
the backward drift $c_{\mathrm{back}}(\alpha) = (3 - 2\alpha)/(1 - \alpha)$ printed on line 187
of `arXiv:2501.18721v1`. -/
theorem not_solvesFellerEqOn_fellerFundSol_backward {α ξ : ℝ} (hα : α ≠ 1) (hξ : 0 < ξ) :
    ¬ SolvesFellerEqOn 2 0 (fellerBackwardC α) (Set.Ioi 0)
        (fun t y ↦ fellerFundSol α t y ξ) := by
  intro hback
  have h1_pos : 0 < fellerFundSol α 1 1 ξ := fellerFundSol_pos one_pos one_pos hξ
  have hlim_zero : Tendsto (fun y ↦ fellerFundSol α 1 y ξ) atTop (𝓝 0) :=
    tendsto_fellerFundSol_atTop_y one_pos hξ
  obtain ⟨y₂, hlt, hy₂⟩ :=
    ((hlim_zero.eventually (eventually_lt_nhds h1_pos)).and (eventually_gt_atTop (1 : ℝ))).exists
  have hcont : ContinuousOn (fun z ↦ fellerFundSol α 1 z ξ) (Set.Icc 1 y₂) := fun z hz ↦
    (hasDerivAt_fellerFundSol_space (α := α) one_pos
      (zero_lt_one.trans_le hz.1) hξ).continuousAt.continuousWithinAt
  have hderiv : ∀ z ∈ Set.Ioo 1 y₂, HasDerivAt (fun u ↦ fellerFundSol α 1 u ξ)
      (deriv (fun u ↦ fellerFundSol α 1 u ξ) z) z := fun z hz ↦
    (hasDerivAt_fellerFundSol_space (α := α) one_pos
      (zero_lt_one.trans hz.1) hξ).differentiableAt.hasDerivAt
  obtain ⟨y, hy_mem, hy_slope⟩ :=
    exists_hasDerivAt_eq_slope (fun z ↦ fellerFundSol α 1 z ξ)
      (deriv (fun u ↦ fellerFundSol α 1 u ξ)) hy₂ hcont hderiv
  have hy_pos : 0 < y := zero_lt_one.trans hy_mem.1
  have hy_ne : deriv (fun u ↦ fellerFundSol α 1 u ξ) y ≠ 0 := by
    rw [hy_slope]; exact div_ne_zero (sub_ne_zero.mpr hlt.ne) (sub_ne_zero.mpr hy₂.ne')
  have hfwd := (solvesFellerEqOn_zero_drift_iff_expanded.mp
    (fellerFundSol_solvesFellerEqOn hα hξ)) 1 one_pos y hy_pos
  have hbk := (solvesFellerEqOn_zero_drift_iff_expanded.mp hback) 1 one_pos y hy_pos
  have hdiff_c : fellerForwardC α ≠ fellerBackwardC α := by
    have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
    rw [fellerForwardC_def, fellerBackwardC_def]
    intro heq
    have hmul : (1 - 2 * α) = (3 - 2 * α) := (div_left_inj₀ h1).mp heq
    linarith
  have hprod : (fellerForwardC α - fellerBackwardC α) *
      deriv (fun u ↦ fellerFundSol α 1 u ξ) y = 0 := by
    linarith [hfwd.2.2.2, hbk.2.2.2]
  rcases mul_eq_zero.mp hprod with hc | hd
  · exact hdiff_c (sub_eq_zero.mp hc)
  · exact hy_ne hd

end Papers.arxiv_2501_18721
