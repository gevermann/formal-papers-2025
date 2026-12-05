module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Abhinav, Partha Guha, Indranil
   Mukherjee, "Quasi-integrability from PT-symmetry", arXiv:2510.05065 (v1),
   https://arxiv.org/abs/2510.05065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05065.IntroConservation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quasi-KdV Anomalous Charge Variations and Asymptotic Conservation (Subsection 2.1)

Formalizes the anomalous charge variations (`Eq9`), their $\mathcal{PT}$-oddness, the
third-charge coefficient discrepancy counterexample, and end-to-end asymptotic charge
conservation (`NEq10`) for the quasi-KdV system in Subsection 2.1 of `arXiv:2510.05065v1`.

## Main declarations

- `deriv_t_kdvCharge1_density`, `deriv_t_kdvCharge2_density`, `deriv_t_kdvCharge3_density`,
  `deriv_t_kdvCharge3_half_density`, `deriv_t_kdvCharge4_density`: flux-divergence identities for
  the first four quasi-KdV charge densities (`Eq9`).
- `eq9_third_charge_half_coeff_counterexample`: smooth $\mathcal{PT}$-even polynomial counterexample
  witnessing the coefficient discrepancy in `Eq9` line 3.
- `isPTOddScalar_kdvAnomaly1`, `isPTOddScalar_kdvAnomaly2`, `isPTOddScalar_kdvAnomaly3`,
  `isPTOddScalar_kdvAnomaly3_half`, `isPTOddScalar_kdvAnomaly4`: $\mathcal{PT}$-oddness of the
  first four quasi-KdV anomalous integrands (`Eq9`).
- `asymptotic_conservation_kdvCharge1`, `asymptotic_conservation_kdvCharge2`,
  `asymptotic_conservation_kdvCharge3`, `asymptotic_conservation_kdvCharge4`: end-to-end asymptotic
  charge conservation $Q_d^k(T) = Q_d^k(-T)$ (`Eq9`, `NEq10`).

## Source correspondence

- `MS_arxiv_Final.tex` (`arXiv:2510.05065v1`), Subsection 2.1
  (`\label{Se2}`, lines 230–238, equations `Eq9`, `NEq10`).

## Formalization notes

- `Eq9` line 3 writes $(u_d^2 / 2 + u_{d,xx})\mathcal{Y}$ for the third charge density
  $u_d^3 / 3 - u_{d,x}^2 / 2$, whereas $u_t = u u_x + u_{xxx}$ requires $u_d^3 / 3 - u_{d,x}^2$
  (giving $(u_d^2 + 2 u_{d,xx})\mathcal{Y}$); see `eq9_third_charge_half_coeff_counterexample`.
-/

namespace Papers.arxiv_2510_05065

open Complex MeasureTheory intervalIntegral
open scoped ContDiff

public section

/-! ### Private regularity, reality, and conservation helpers -/

private lemma hasDerivAt_fun_pow {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) (n : ℕ) :
    HasDerivAt (fun y ↦ f y ^ n) ((n : ℂ) * f x ^ (n - 1) * f') x := hf.pow n

private lemma hasDerivAt_iteratedDeriv_x {u : ℝ → ℝ → ℂ} {n k : ℕ} {x t : ℝ}
    (hu : ContDiffAt ℝ n (fun y ↦ u y t) x) (hkn : k < n) :
    HasDerivAt (iteratedDeriv k (fun y ↦ u y t))
      (iteratedDeriv (k + 1) (fun y ↦ u y t) x) x := by
  rw [iteratedDeriv_succ]; exact (differentiableAt_iteratedDeriv_x hu hkn).hasDerivAt

private lemma contDiffAt_slice_x {u : ℝ → ℝ → ℂ} {n : ℕ}
    (hu : ContDiff ℝ n (fun p : ℝ × ℝ ↦ u p.1 p.2)) (x t : ℝ) :
    ContDiffAt ℝ n (fun y ↦ u y t) x :=
  (hu.comp (contDiff_id.prodMk contDiff_const)).contDiffAt

private lemma diffAt_iterX {u : ℝ → ℝ → ℂ} {n k : ℕ}
    (hu : ContDiff ℝ n (fun p : ℝ × ℝ ↦ u p.1 p.2)) (hkn : k < n) (x t : ℝ) :
    DifferentiableAt ℝ (iteratedDeriv k (fun y ↦ u y t)) x :=
  differentiableAt_iteratedDeriv_x (contDiffAt_slice_x hu x t) hkn

private lemma contDiff_iteratedDeriv_x {u : ℝ → ℝ → ℂ} {n m : ℕ}
    (hu : ContDiff ℝ (n + m) (fun p : ℝ × ℝ ↦ u p.1 p.2)) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ iteratedDeriv m (fun y ↦ u y p.2) p.1) := by
  induction m generalizing u n with
  | zero => simpa using hu
  | succ m ih =>
    have hu' : ContDiff ℝ ((n + 1 : ℕ) + m) (fun p : ℝ × ℝ ↦ u p.1 p.2) := by
      have hc : (((n + 1 : ℕ) : WithTop ℕ∞) + (m : WithTop ℕ∞)) =
          ((n + (m + 1) : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (show (n + 1) + m = n + (m + 1) by omega)
      rwa [hc]
    have hih : ContDiff ℝ ((n : WithTop ℕ∞) + 1)
        (fun p : ℝ × ℝ ↦ iteratedDeriv m (fun y ↦ u y p.2) p.1) := by
      have h1 := ih hu'; exact_mod_cast h1
    have hstep := contDiff_partial_x (w := fun y s ↦ iteratedDeriv m (fun z ↦ u z s) y)
      (n := n) hih
    rwa [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ iteratedDeriv m (fun z ↦ u z p.2) y) p.1) =
      fun p : ℝ × ℝ ↦ iteratedDeriv (m + 1) (fun y ↦ u y p.2) p.1 from
      funext fun p ↦ congrFun (iteratedDeriv_succ (n := m) (f := fun y ↦ u y p.2)).symm p.1]
      at hstep

private lemma mul_im_eq_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z * w).im = 0 := by
  simp [Complex.mul_im, hz, hw]

private lemma add_im_eq_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z + w).im = 0 := by
  simp [hz, hw]

private lemma pow_im_eq_zero {z : ℂ} (hz : z.im = 0) (n : ℕ) : (z ^ n).im = 0 := by
  induction n with | zero => simp | succ n ih => rw [pow_succ]; exact mul_im_eq_zero ih hz

private lemma iteratedDeriv_x_im_eq_zero {u : ℝ → ℝ → ℂ} (hu : ∀ x t : ℝ, (u x t).im = 0)
    (m : ℕ) (x t : ℝ) : (iteratedDeriv m (fun y ↦ u y t) x).im = 0 := by
  have hst := iteratedDeriv_star_uncond m (fun y ↦ u y t) x
  rw [show (fun y : ℝ ↦ star (u y t)) = fun y : ℝ ↦ u y t from
    funext fun y ↦ Complex.conj_eq_iff_im.mpr (hu y t)] at hst
  exact Complex.conj_eq_iff_im.mp hst.symm

private lemma deriv_x_im_eq_zero {u : ℝ → ℝ → ℂ} (hu : ∀ x t : ℝ, (u x t).im = 0) (x t : ℝ) :
    (deriv (fun y ↦ u y t) x).im = 0 := by
  rw [← iteratedDeriv_one]; exact iteratedDeriv_x_im_eq_zero hu 1 x t

private lemma asymptotic_conservation_of_flux_divergence {rho flux A : ℝ → ℝ → ℂ} {L : ℝ}
    (hrho : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ rho p.1 p.2))
    (hvar : ∀ x t : ℝ, deriv (fun s ↦ rho x s) t = deriv (fun y ↦ flux y t) x + A x t)
    (hflux_diff : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ flux y t) x)
    (hA_cont : Continuous (fun p : ℝ × ℝ ↦ A p.1 p.2))
    (hA_real : ∀ x t : ℝ, (A x t).im = 0) (hA_odd : IsPTOddScalar A)
    (hflux_bdry : ∀ t : ℝ, flux L t = flux (-L) t) :
    ∀ T : ℝ, (∫ x in (-L)..L, rho x T) = ∫ x in (-L)..L, rho x (-T) := by
  have hj_deriv : ∀ x t : ℝ,
      deriv (fun y ↦ -flux y t) x = -deriv (fun y ↦ flux y t) x := fun x t ↦ by
    rw [show (fun y ↦ -flux y t) = fun y ↦ (-1 : ℂ) * flux y t from funext fun _ ↦ by ring,
      deriv_const_mul_field]; ring
  exact (asymptotic_conservation_of_anomalous_continuity hrho
    (fun x t ↦ (hflux_diff x t).neg) hA_cont hA_real hA_odd
    (fun x t ↦ by linear_combination hvar x t + hj_deriv x t)
    (fun t ↦ congrArg Neg.neg (hflux_bdry t))).1

/-! ### Quasi-KdV anomalous charge variations (`Eq9` and coefficient repair) -/

/-- First quasi-KdV charge variation (`Eq9` line 1). -/
theorem deriv_t_kdvCharge1_density {u Y : ℝ → ℝ → ℂ} {x t : ℝ}
    (hres : quasiKdVResidual u Y x t = 0)
    (hu_x : ContDiffAt ℝ 3 (fun y ↦ u y t) x) :
    deriv (fun s ↦ u x s) t =
      deriv (fun y ↦ (1 / 2 : ℂ) * u y t ^ 2 + iteratedDeriv 2 (fun z ↦ u z t) y) x + Y x t := by
  have h0 := hasDerivAt_iteratedDeriv_x hu_x (by decide : 0 < 3)
  have h2 := hasDerivAt_iteratedDeriv_x hu_x (by decide : 2 < 3)
  simp only [iteratedDeriv_zero] at h0
  rw [(((hasDerivAt_fun_pow h0 2).const_mul (1 / 2 : ℂ)).fun_add h2).deriv,
    quasiKdVResidual_def] at *
  norm_num at *; linear_combination hres

/-- Second quasi-KdV charge variation (`Eq9` line 2). -/
theorem deriv_t_kdvCharge2_density {u Y : ℝ → ℝ → ℂ} {x t : ℝ}
    (hres : quasiKdVResidual u Y x t = 0)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hu_x : ContDiffAt ℝ 3 (fun y ↦ u y t) x) :
    deriv (fun s ↦ (1 / 2 : ℂ) * u x s ^ 2) t =
      deriv (fun y ↦
        (1 / 3 : ℂ) * u y t ^ 3 + u y t * iteratedDeriv 2 (fun z ↦ u z t) y -
          (1 / 2 : ℂ) * deriv (fun z ↦ u z t) y ^ 2) x +
        u x t * Y x t := by
  have h0 := hasDerivAt_iteratedDeriv_x hu_x (by decide : 0 < 3)
  have h1 := hasDerivAt_iteratedDeriv_x hu_x (by decide : 1 < 3)
  have h2 := hasDerivAt_iteratedDeriv_x hu_x (by decide : 2 < 3)
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at h0 h1
  rw [((hasDerivAt_fun_pow hu_t.hasDerivAt 2).const_mul (1 / 2 : ℂ)).deriv,
    ((((hasDerivAt_fun_pow h0 3).const_mul (1 / 3 : ℂ)).fun_add (h0.fun_mul h2)).fun_sub
      ((hasDerivAt_fun_pow h1 2).const_mul (1 / 2 : ℂ))).deriv]
  have h0res := hres; rw [quasiKdVResidual_def] at h0res
  norm_num; linear_combination u x t * h0res

/-- Third quasi-KdV charge variation for the true KdV-conserved third density
$u_d^3 / 3 - u_{d,x}^2$ (repairing the relative coefficient in `Eq7`/`Eq9`). -/
theorem deriv_t_kdvCharge3_density {u Y : ℝ → ℝ → ℂ} {x t : ℝ}
    (hres : ∀ y : ℝ, quasiKdVResidual u Y y t = 0)
    (hu : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hY : DifferentiableAt ℝ (fun y ↦ Y y t) x) :
    deriv (fun s ↦ (1 / 3 : ℂ) * u x s ^ 3 - deriv (fun y ↦ u y s) x ^ 2) t =
      deriv (fun y ↦
        (1 / 4 : ℂ) * u y t ^ 4 + u y t ^ 2 * iteratedDeriv 2 (fun z ↦ u z t) y -
          2 * u y t * deriv (fun z ↦ u z t) y ^ 2 -
          2 * deriv (fun z ↦ u z t) y * iteratedDeriv 3 (fun z ↦ u z t) y +
          iteratedDeriv 2 (fun z ↦ u z t) y ^ 2 -
          2 * deriv (fun z ↦ u z t) y * Y y t) x +
        (u x t ^ 2 + 2 * iteratedDeriv 2 (fun y ↦ u y t) x) * Y x t := by
  have hu2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ u p.1 p.2) := hu.of_le (by decide)
  have hu_t := (differentiableAt_eval_t hu (by decide : (4 : ℕ) ≠ 0) x t).hasDerivAt
  have hux_t := (differentiableAt_eval_t (w := fun y s ↦ deriv (fun z ↦ u z s) y)
    (contDiff_partial_x (n := 3) hu) (by decide : (3 : ℕ) ≠ 0) x t).hasDerivAt
  have hu_x := contDiffAt_slice_x hu x t
  have h0 := hasDerivAt_iteratedDeriv_x hu_x (by decide : 0 < 4)
  have h1 := hasDerivAt_iteratedDeriv_x hu_x (by decide : 1 < 4)
  have h2 := hasDerivAt_iteratedDeriv_x hu_x (by decide : 2 < 4)
  have h3 := hasDerivAt_iteratedDeriv_x hu_x (by decide : 3 < 4)
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at h0 h1
  have hxt : deriv (fun s ↦ deriv (fun y ↦ u y s) x) t =
      deriv (fun y ↦ u y t * deriv (fun z ↦ u z t) y +
        iteratedDeriv 3 (fun z ↦ u z t) y + Y y t) x := by
    rw [deriv_t_deriv_x_eq hu2 x t]
    exact congrArg (deriv · x) (funext fun y ↦ by
      have hy := hres y; rw [quasiKdVResidual_def] at hy; linear_combination hy)
  have hx := (((((((hasDerivAt_fun_pow h0 4).const_mul (1 / 4 : ℂ)).fun_add
    ((hasDerivAt_fun_pow h0 2).fun_mul h2)).fun_sub
    ((h0.const_mul (2 : ℂ)).fun_mul (hasDerivAt_fun_pow h1 2))).fun_sub
    ((h1.const_mul (2 : ℂ)).fun_mul h3)).fun_add
    (hasDerivAt_fun_pow h2 2)).fun_sub ((h1.const_mul (2 : ℂ)).fun_mul hY.hasDerivAt)).deriv
  rw [(((hasDerivAt_fun_pow hu_t 3).const_mul (1 / 3 : ℂ)).fun_sub
      (hasDerivAt_fun_pow hux_t 2)).deriv, hxt,
    (((h0.fun_mul h1).fun_add h3).fun_add hY.hasDerivAt).deriv, hx]
  have h0res := hres x; rw [quasiKdVResidual_def] at h0res
  norm_num; linear_combination u x t ^ 2 * h0res

/-- Third quasi-KdV charge variation for $u_d^3 / 6 - u_{d,x}^2 / 2$, which produces the
anomalous multiplier $(u_d^2 / 2 + u_{d,xx})\mathcal{Y}$ written in `Eq9` line 3. -/
theorem deriv_t_kdvCharge3_half_density {u Y : ℝ → ℝ → ℂ} {x t : ℝ}
    (hres : ∀ y : ℝ, quasiKdVResidual u Y y t = 0)
    (hu : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hY : DifferentiableAt ℝ (fun y ↦ Y y t) x) :
    deriv (fun s ↦
      (1 / 6 : ℂ) * u x s ^ 3 - (1 / 2 : ℂ) * deriv (fun y ↦ u y s) x ^ 2) t =
      deriv (fun y ↦
        (1 / 8 : ℂ) * u y t ^ 4 +
          (1 / 2 : ℂ) * u y t ^ 2 * iteratedDeriv 2 (fun z ↦ u z t) y -
          u y t * deriv (fun z ↦ u z t) y ^ 2 -
          deriv (fun z ↦ u z t) y * iteratedDeriv 3 (fun z ↦ u z t) y +
          (1 / 2 : ℂ) * iteratedDeriv 2 (fun z ↦ u z t) y ^ 2 -
          deriv (fun z ↦ u z t) y * Y y t) x +
        ((1 / 2 : ℂ) * u x t ^ 2 + iteratedDeriv 2 (fun y ↦ u y t) x) * Y x t := by
  have hmain := deriv_t_kdvCharge3_density hres hu hY
  rw [show (fun s ↦ (1 / 6 : ℂ) * u x s ^ 3 - (1 / 2 : ℂ) * deriv (fun y ↦ u y s) x ^ 2) =
      fun s ↦ (1 / 2 : ℂ) * ((1 / 3 : ℂ) * u x s ^ 3 - deriv (fun y ↦ u y s) x ^ 2) from
      funext fun _ ↦ by ring,
    show (fun y ↦ (1 / 8 : ℂ) * u y t ^ 4 +
        (1 / 2 : ℂ) * u y t ^ 2 * iteratedDeriv 2 (fun z ↦ u z t) y -
        u y t * deriv (fun z ↦ u z t) y ^ 2 -
        deriv (fun z ↦ u z t) y * iteratedDeriv 3 (fun z ↦ u z t) y +
        (1 / 2 : ℂ) * iteratedDeriv 2 (fun z ↦ u z t) y ^ 2 -
        deriv (fun z ↦ u z t) y * Y y t) =
      fun y ↦ (1 / 2 : ℂ) * ((1 / 4 : ℂ) * u y t ^ 4 +
        u y t ^ 2 * iteratedDeriv 2 (fun z ↦ u z t) y -
        2 * u y t * deriv (fun z ↦ u z t) y ^ 2 -
        2 * deriv (fun z ↦ u z t) y * iteratedDeriv 3 (fun z ↦ u z t) y +
        iteratedDeriv 2 (fun z ↦ u z t) y ^ 2 - 2 * deriv (fun z ↦ u z t) y * Y y t) from
      funext fun _ ↦ by ring,
    deriv_const_mul_field, deriv_const_mul_field, hmain]
  ring

private noncomputable def eq9CounterU (x t : ℝ) : ℂ := ((t ^ 2 * (1 - x ^ 2) ^ 2 : ℝ) : ℂ)

private noncomputable def eq9CounterY (x t : ℝ) : ℂ :=
  deriv (fun s ↦ eq9CounterU x s) t - eq9CounterU x t * deriv (fun y ↦ eq9CounterU y t) x -
    iteratedDeriv 3 (fun y ↦ eq9CounterU y t) x

private lemma eq9CounterU_dx (x t : ℝ) :
    deriv (fun y ↦ eq9CounterU y t) x = ((t ^ 2 * (-4 * x * (1 - x ^ 2)) : ℝ) : ℂ) := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)
  exact (((h1.pow 2).const_mul (t ^ 2)).congr_deriv (by ring)).ofReal_comp.deriv

private lemma eq9CounterU_dxx (x t : ℝ) :
    iteratedDeriv 2 (fun y ↦ eq9CounterU y t) x = ((t ^ 2 * (-4 + 12 * x ^ 2) : ℝ) : ℂ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun y ↦ eq9CounterU y t) =
      fun y ↦ ((t ^ 2 * (-4 * y * (1 - y ^ 2)) : ℝ) : ℂ) from funext fun y ↦ eq9CounterU_dx y t]
  have ha : HasDerivAt (fun y : ℝ ↦ -4 * y) (-4) x := by
    simpa using (hasDerivAt_id x).const_mul (-4 : ℝ)
  have hb : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)
  exact (((ha.fun_mul hb).const_mul (t ^ 2)).congr_deriv (by ring)).ofReal_comp.deriv

private lemma eq9CounterY_eq (x t : ℝ) :
    eq9CounterY x t =
      ((2 * t * (1 - x ^ 2) ^ 2 - t ^ 4 * (-4 * x * (1 - x ^ 2) ^ 3) -
        t ^ 2 * (24 * x) : ℝ) : ℂ) := by
  have hdt : deriv (fun s ↦ eq9CounterU x s) t = ((2 * t * (1 - x ^ 2) ^ 2 : ℝ) : ℂ) := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact (hsq.mul_const ((1 - x ^ 2) ^ 2)).ofReal_comp.deriv
  have hdxxx : iteratedDeriv 3 (fun y ↦ eq9CounterU y t) x = ((t ^ 2 * (24 * x) : ℝ) : ℂ) := by
    rw [iteratedDeriv_succ,
      show iteratedDeriv 2 (fun y ↦ eq9CounterU y t) =
        fun y ↦ ((t ^ 2 * (-4 + 12 * y ^ 2) : ℝ) : ℂ) from funext fun y ↦ eq9CounterU_dxx y t]
    have hdxxx_real : HasDerivAt (fun y : ℝ ↦ t ^ 2 * (-4 + 12 * y ^ 2)) (t ^ 2 * (24 * x)) x :=
      (((hasDerivAt_const x (-4 : ℝ)).fun_add ((hasDerivAt_pow 2 x).const_mul (12 : ℝ))).const_mul
        (t ^ 2)).congr_deriv (by simp only [Nat.cast_ofNat, zero_add]; ring)
    exact hdxxx_real.ofReal_comp.deriv
  rw [eq9CounterY, hdt, eq9CounterU_dx, hdxxx]; simp only [eq9CounterU]; push_cast; ring

/-- Smooth $\mathcal{PT}$-even counterexample demonstrating the coefficient discrepancy in `Eq9`
line 3: for $u(x, t) = t^2 (1 - x^2)^2$ and its $\mathcal{PT}$-odd quasi-KdV anomaly $\mathcal{Y}$,
$u(\pm 1, 1) = u_x(\pm 1, 1) = 0$ so all boundary fluxes on $[-1, 1]$ vanish, yet the true
variational charge integral $\int_{-1}^1 (u^2 + 2 u_{xx})\mathcal{Y}\,dx = -41984 / 5005$ differs
from `Eq9` line 3's $\int_{-1}^1 (\frac{1}{2} u^2 + u_{xx})\mathcal{Y}\,dx = -20992 / 5005$. -/
theorem eq9_third_charge_half_coeff_counterexample :
    ∃ u Y : ℝ → ℝ → ℂ,
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Y p.1 p.2) ∧
      IsPTEvenScalar u ∧ IsPTOddScalar Y ∧
      (∀ x t : ℝ, quasiKdVResidual u Y x t = 0) ∧
      u 1 1 = 0 ∧ u (-1) 1 = 0 ∧
      deriv (fun y ↦ u y 1) 1 = 0 ∧ deriv (fun y ↦ u y 1) (-1) = 0 ∧
      (∫ x in (-1 : ℝ)..1,
        (u x 1 ^ 2 + 2 * iteratedDeriv 2 (fun y ↦ u y 1) x) * Y x 1) ≠
        ∫ x in (-1 : ℝ)..1,
          ((1 / 2 : ℂ) * u x 1 ^ 2 + iteratedDeriv 2 (fun y ↦ u y 1) x) * Y x 1 := by
  refine ⟨eq9CounterU, eq9CounterY, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp
      ((contDiff_snd.pow 2).mul ((contDiff_const.sub (contDiff_fst.pow 2)).pow 2))
  · rw [show (fun p : ℝ × ℝ ↦ eq9CounterY p.1 p.2) = fun p : ℝ × ℝ ↦
        Complex.ofRealCLM (2 * p.2 * (1 - p.1 ^ 2) ^ 2 -
          p.2 ^ 4 * (-4 * p.1 * (1 - p.1 ^ 2) ^ 3) - p.2 ^ 2 * (24 * p.1)) from
      funext fun p ↦ eq9CounterY_eq p.1 p.2]
    have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ 2 * p.2 * (1 - p.1 ^ 2) ^ 2) :=
      (contDiff_const.mul contDiff_snd).mul ((contDiff_const.sub (contDiff_fst.pow 2)).pow 2)
    have h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2 ^ 4 * (-4 * p.1 * (1 - p.1 ^ 2) ^ 3)) :=
      (contDiff_snd.pow 4).mul
        ((contDiff_const.mul contDiff_fst).mul ((contDiff_const.sub (contDiff_fst.pow 2)).pow 3))
    have h3 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2 ^ 2 * (24 * p.1)) :=
      (contDiff_snd.pow 2).mul (contDiff_const.mul contDiff_fst)
    exact Complex.ofRealCLM.contDiff.comp ((h1.sub h2).sub h3)
  · intro x t; simp [ptScalar_apply, eq9CounterU]
  · intro x t; simp only [ptScalar_apply, eq9CounterY_eq, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_neg]; congr 1; ring
  · intro x t; simp [quasiKdVResidual_def, eq9CounterY]
  · simp [eq9CounterU]
  · simp [eq9CounterU]
  · simp [eq9CounterU_dx]
  · simp [eq9CounterU_dx]
  · set J : ℂ := ∫ x in (-1 : ℝ)..1,
      ((1 / 2 : ℂ) * eq9CounterU x 1 ^ 2 +
        iteratedDeriv 2 (fun y ↦ eq9CounterU y 1) x) * eq9CounterY x 1
    rw [show (∫ x in (-1 : ℝ)..1,
        (eq9CounterU x 1 ^ 2 + 2 * iteratedDeriv 2 (fun y ↦ eq9CounterU y 1) x) *
          eq9CounterY x 1) = 2 * J by
      rw [show (fun x : ℝ ↦
            (eq9CounterU x 1 ^ 2 + 2 * iteratedDeriv 2 (fun y ↦ eq9CounterU y 1) x) *
              eq9CounterY x 1) =
          fun x : ℝ ↦ (2 : ℂ) * (((1 / 2 : ℂ) * eq9CounterU x 1 ^ 2 +
            iteratedDeriv 2 (fun y ↦ eq9CounterU y 1) x) * eq9CounterY x 1) from
        funext fun _ ↦ by ring, intervalIntegral.integral_const_mul]]
    intro hJeq; have hJ0 : J = 0 := by linear_combination hJeq
    let pe : ℝ → ℝ := fun x ↦
      -7 + 34 * x ^ 2 - 41 * x ^ 4 + 4 * x ^ 6 + 15 * x ^ 8 - 6 * x ^ 10 + x ^ 12
    let po : ℝ → ℝ := fun x ↦
      ((1 / 2 : ℝ) * ((1 - x ^ 2) ^ 2) ^ 2 + (-4 + 12 * x ^ 2)) *
        (4 * x * (1 - x ^ 2) ^ 3 - 24 * x)
    have hpt : (fun x : ℝ ↦ ((1 / 2 : ℂ) * eq9CounterU x 1 ^ 2 +
          iteratedDeriv 2 (fun y ↦ eq9CounterU y 1) x) * eq9CounterY x 1) =
        fun x : ℝ ↦ ((pe x + po x : ℝ) : ℂ) := by
      ext x; rw [eq9CounterU_dxx, eq9CounterY_eq]; simp only [eq9CounterU, pe, po]; push_cast; ring
    have hpo_zero : (∫ x in (-1 : ℝ)..1, po x) = 0 := by
      have hcomp := intervalIntegral.integral_comp_neg (f := po) (a := (-1 : ℝ)) (b := 1)
      simp only [neg_neg] at hcomp
      rw [show (fun x : ℝ ↦ po (-x)) = fun x : ℝ ↦ -po x from
        funext fun x ↦ by dsimp only [po]; ring, intervalIntegral.integral_neg] at hcomp
      linarith
    have hpe_val : (∫ x in (-1 : ℝ)..1, pe x) = -20992 / 5005 := by
      let F : ℝ → ℝ := fun x ↦ -7 * x + (34 / 3) * x ^ 3 - (41 / 5) * x ^ 5 +
        (4 / 7) * x ^ 7 + (15 / 9) * x ^ 9 - (6 / 11) * x ^ 11 + (1 / 13) * x ^ 13
      have hF : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (pe x) x := fun x _ ↦
        ((((((((hasDerivAt_id x).const_mul (-7 : ℝ)).fun_add
          ((hasDerivAt_pow 3 x).const_mul (34 / 3 : ℝ))).fun_sub
          ((hasDerivAt_pow 5 x).const_mul (41 / 5 : ℝ))).fun_add
          ((hasDerivAt_pow 7 x).const_mul (4 / 7 : ℝ))).fun_add
          ((hasDerivAt_pow 9 x).const_mul (15 / 9 : ℝ))).fun_sub
          ((hasDerivAt_pow 11 x).const_mul (6 / 11 : ℝ))).fun_add
          ((hasDerivAt_pow 13 x).const_mul (1 / 13 : ℝ))).congr_deriv (by dsimp [pe]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((by dsimp [pe]; fun_prop : Continuous pe).intervalIntegrable (-1) 1)]
      dsimp [F]; norm_num
    dsimp only [J] at hJ0
    rw [hpt, intervalIntegral.integral_ofReal, intervalIntegral.integral_add
      ((by dsimp [pe]; fun_prop : Continuous pe).intervalIntegrable (-1) 1)
      ((by dsimp [po]; fun_prop : Continuous po).intervalIntegrable (-1) 1),
      hpo_zero, hpe_val, add_zero] at hJ0
    have hre := Complex.ofReal_eq_zero.mp hJ0; norm_num at hre

/-- Fourth quasi-KdV charge variation (`Eq9` line 4). -/
theorem deriv_t_kdvCharge4_density {u Y : ℝ → ℝ → ℂ} {x t : ℝ}
    (hres : ∀ y : ℝ, quasiKdVResidual u Y y t = 0)
    (hu : ContDiff ℝ 5 (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hY : ContDiffAt ℝ 2 (fun y ↦ Y y t) x) :
    deriv (fun s ↦
      (1 / 6 : ℂ) * ((5 / 12 : ℂ) * u x s ^ 4 -
        5 * u x s * deriv (fun y ↦ u y s) x ^ 2 +
        3 * iteratedDeriv 2 (fun y ↦ u y s) x ^ 2)) t =
      deriv (fun y ↦
        (1 / 6 : ℂ) * ((1 / 3 : ℂ) * u y t ^ 5 +
          (5 / 3 : ℂ) * u y t ^ 3 * iteratedDeriv 2 (fun z ↦ u z t) y -
          (15 / 2 : ℂ) * u y t ^ 2 * deriv (fun z ↦ u z t) y ^ 2 -
          10 * u y t * deriv (fun z ↦ u z t) y * iteratedDeriv 3 (fun z ↦ u z t) y +
          8 * u y t * iteratedDeriv 2 (fun z ↦ u z t) y ^ 2 +
          5 * deriv (fun z ↦ u z t) y ^ 2 * iteratedDeriv 2 (fun z ↦ u z t) y +
          6 * iteratedDeriv 2 (fun z ↦ u z t) y * iteratedDeriv 4 (fun z ↦ u z t) y -
          3 * iteratedDeriv 3 (fun z ↦ u z t) y ^ 2 -
          10 * u y t * deriv (fun z ↦ u z t) y * Y y t -
          6 * iteratedDeriv 3 (fun z ↦ u z t) y * Y y t +
          6 * iteratedDeriv 2 (fun z ↦ u z t) y * deriv (fun z ↦ Y z t) y)) x +
        (1 / 6 : ℂ) * ((5 / 3 : ℂ) * u x t ^ 3 + 5 * deriv (fun y ↦ u y t) x ^ 2 +
          10 * u x t * iteratedDeriv 2 (fun y ↦ u y t) x +
          6 * iteratedDeriv 4 (fun y ↦ u y t) x) * Y x t := by
  have hu2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ u p.1 p.2) := hu.of_le (by decide)
  have hu_t := (differentiableAt_eval_t hu (by decide : (5 : ℕ) ≠ 0) x t).hasDerivAt
  have hux_t := (differentiableAt_eval_t (w := fun y s ↦ deriv (fun z ↦ u z s) y)
    (contDiff_partial_x (n := 4) hu) (by decide : (4 : ℕ) ≠ 0) x t).hasDerivAt
  have huxx_t := (differentiableAt_eval_t (w := fun y s ↦ iteratedDeriv 2 (fun z ↦ u z s) y)
    (contDiff_iteratedDeriv_x (n := 3) (m := 2) hu) (by decide : (3 : ℕ) ≠ 0) x t).hasDerivAt
  have hu_x := contDiffAt_slice_x hu x t
  have h0 := hasDerivAt_iteratedDeriv_x hu_x (by decide : 0 < 5)
  have h1 := hasDerivAt_iteratedDeriv_x hu_x (by decide : 1 < 5)
  have h2 := hasDerivAt_iteratedDeriv_x hu_x (by decide : 2 < 5)
  have h3 := hasDerivAt_iteratedDeriv_x hu_x (by decide : 3 < 5)
  have h4 := hasDerivAt_iteratedDeriv_x hu_x (by decide : 4 < 5)
  have hY0 := hasDerivAt_iteratedDeriv_x hY (by decide : 0 < 2)
  have hY1 := hasDerivAt_iteratedDeriv_x hY (by decide : 1 < 2)
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at h0 h1 hY0 hY1
  have hut_eq : (fun y ↦ deriv (fun s ↦ u y s) t) =
      fun y ↦ u y t * deriv (fun z ↦ u z t) y + iteratedDeriv 3 (fun z ↦ u z t) y + Y y t :=
    funext fun y ↦ by have hy := hres y; rw [quasiKdVResidual_def] at hy; linear_combination hy
  have hxt : deriv (fun s ↦ deriv (fun y ↦ u y s) x) t =
      deriv (fun y ↦ u y t * deriv (fun z ↦ u z t) y +
        iteratedDeriv 3 (fun z ↦ u z t) y + Y y t) x := by
    rw [deriv_t_deriv_x_eq hu2 x t, hut_eq]
  have hxxt : deriv (fun s ↦ iteratedDeriv 2 (fun y ↦ u y s) x) t =
      deriv (fun y ↦ deriv (fun z ↦
        u z t * deriv (fun w ↦ u w t) z + iteratedDeriv 3 (fun w ↦ u w t) z + Y z t) y) x := by
    rw [show (fun s ↦ iteratedDeriv 2 (fun y ↦ u y s) x) =
      fun s ↦ deriv (fun y ↦ deriv (fun z ↦ u z s) y) x from
      funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one],
      deriv_t_deriv_x_eq ((contDiff_partial_x (n := 4) hu).of_le (by decide)) x t]
    exact congrArg (deriv · x) (funext fun y ↦ by rw [deriv_t_deriv_x_eq hu2 y t, hut_eq])
  have ht := (((((hasDerivAt_fun_pow hu_t 4).const_mul (5 / 12 : ℂ)).fun_sub
    ((hu_t.const_mul (5 : ℂ)).fun_mul (hasDerivAt_fun_pow hux_t 2))).fun_add
    ((hasDerivAt_fun_pow huxx_t 2).const_mul (3 : ℂ))).const_mul (1 / 6 : ℂ)).deriv
  have g1 := ((hasDerivAt_fun_pow h0 5).const_mul (1 / 3 : ℂ)).fun_add
    (((hasDerivAt_fun_pow h0 3).const_mul (5 / 3 : ℂ)).fun_mul h2)
  have g2 := (g1.fun_sub
    (((hasDerivAt_fun_pow h0 2).const_mul (15 / 2 : ℂ)).fun_mul (hasDerivAt_fun_pow h1 2))).fun_sub
    (((h0.const_mul (10 : ℂ)).fun_mul h1).fun_mul h3)
  have g3 := (g2.fun_add ((h0.const_mul (8 : ℂ)).fun_mul (hasDerivAt_fun_pow h2 2))).fun_add
    (((hasDerivAt_fun_pow h1 2).const_mul (5 : ℂ)).fun_mul h2)
  have g4 := (g3.fun_add ((h2.const_mul (6 : ℂ)).fun_mul h4)).fun_sub
    ((hasDerivAt_fun_pow h3 2).const_mul (3 : ℂ))
  have g5 := (g4.fun_sub (((h0.const_mul (10 : ℂ)).fun_mul h1).fun_mul hY0)).fun_sub
    ((h3.const_mul (6 : ℂ)).fun_mul hY0)
  have hx := ((g5.fun_add ((h2.const_mul (6 : ℂ)).fun_mul hY1)).const_mul (1 / 6 : ℂ)).deriv
  have hinner_eq : deriv (fun y ↦ deriv (fun z ↦
      u z t * deriv (fun w ↦ u w t) z + iteratedDeriv 3 (fun w ↦ u w t) z + Y z t) y) x =
      deriv (fun y ↦ u y t * iteratedDeriv 2 (fun z ↦ u z t) y +
        deriv (fun z ↦ u z t) y ^ 2 + iteratedDeriv 4 (fun z ↦ u z t) y +
        deriv (fun z ↦ Y z t) y) x := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hu_x.eventually (by decide), hY.eventually (by decide)] with y hyu hyY
    have hy0 := hasDerivAt_iteratedDeriv_x hyu (by decide : 0 < 5)
    have hy1 := hasDerivAt_iteratedDeriv_x hyu (by decide : 1 < 5)
    have hy3 := hasDerivAt_iteratedDeriv_x hyu (by decide : 3 < 5)
    have hyY0 := hasDerivAt_iteratedDeriv_x hyY (by decide : 0 < 2)
    simp only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] at hy0 hy1 hyY0
    rw [(((hy0.fun_mul hy1).fun_add hy3).fun_add hyY0).deriv]; ring
  rw [ht, hxt, hxxt, (((h0.fun_mul h1).fun_add h3).fun_add hY0).deriv, hinner_eq,
    ((((h0.fun_mul h2).fun_add (hasDerivAt_fun_pow h1 2)).fun_add h4).fun_add hY1).deriv, hx,
    show deriv (u x) t =
      u x t * deriv (fun y ↦ u y t) x + iteratedDeriv 3 (fun y ↦ u y t) x + Y x t by
      have h0res := hres x; rw [quasiKdVResidual_def] at h0res; linear_combination h0res]
  norm_num; ring

/-! ### $\mathcal{PT}$-oddness of quasi-KdV anomalous integrands (`Eq9`) -/

private lemma isPTOddScalar_mul_ptEven {f Y : ℝ → ℝ → ℂ}
    (hf : IsPTEvenScalar f) (hY : IsPTOddScalar Y) :
    IsPTOddScalar (fun x t ↦ f x t * Y x t) := by
  intro x t; simp only [ptScalar_apply, star_mul]
  rw [← ptScalar_apply f x t, ← ptScalar_apply Y x t, hf x t, hY x t]; ring

/-- The first quasi-KdV anomalous integrand $\mathcal{Y}$ is $\mathcal{PT}$-odd (`Eq9`). -/
theorem isPTOddScalar_kdvAnomaly1 {Y : ℝ → ℝ → ℂ} (hY : IsPTOddScalar Y) :
    IsPTOddScalar Y := hY

/-- The second quasi-KdV anomalous integrand $u_d \mathcal{Y}$ is $\mathcal{PT}$-odd (`Eq9`). -/
theorem isPTOddScalar_kdvAnomaly2 {u Y : ℝ → ℝ → ℂ}
    (hu : IsPTEvenScalar u) (hY : IsPTOddScalar Y) :
    IsPTOddScalar (fun x t ↦ u x t * Y x t) :=
  isPTOddScalar_mul_ptEven hu hY

/-- The third quasi-KdV anomalous integrand $(u_d^2 + 2 u_{d,xx})\mathcal{Y}$ is
$\mathcal{PT}$-odd (`Eq9`). -/
theorem isPTOddScalar_kdvAnomaly3 {u Y : ℝ → ℝ → ℂ}
    (hu : IsPTEvenScalar u) (hY : IsPTOddScalar Y) :
    IsPTOddScalar (fun x t ↦ (u x t ^ 2 + 2 * iteratedDeriv 2 (fun y ↦ u y t) x) * Y x t) := by
  refine isPTOddScalar_mul_ptEven (fun x t ↦ ?_) hY
  have h2 := isPTEvenScalar_iteratedDeriv_even hu 2 ⟨1, rfl⟩ x t
  simp only [ptScalar_apply, star_add, star_pow, star_mul, star_ofNat] at h2 ⊢
  rw [← ptScalar_apply u x t, hu x t, h2]; ring

/-- The third quasi-KdV anomalous integrand $(\frac{1}{2} u_d^2 + u_{d,xx})\mathcal{Y}$ is
$\mathcal{PT}$-odd (`Eq9`). -/
theorem isPTOddScalar_kdvAnomaly3_half {u Y : ℝ → ℝ → ℂ}
    (hu : IsPTEvenScalar u) (hY : IsPTOddScalar Y) :
    IsPTOddScalar
      (fun x t ↦ ((1 / 2 : ℂ) * u x t ^ 2 + iteratedDeriv 2 (fun y ↦ u y t) x) * Y x t) := by
  refine isPTOddScalar_mul_ptEven (fun x t ↦ ?_) hY
  have h2 := isPTEvenScalar_iteratedDeriv_even hu 2 ⟨1, rfl⟩ x t
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  simp only [ptScalar_apply, star_add, star_mul, star_pow, hhalf] at h2 ⊢
  rw [← ptScalar_apply u x t, hu x t, h2]; ring

/-- The fourth quasi-KdV anomalous integrand
$\frac{1}{6}(\frac{5}{3} u_d^3 + 5 u_{d,x}^2 + 10 u_d u_{d,xx} + 6 u_{d,xxxx})\mathcal{Y}$
is $\mathcal{PT}$-odd (`Eq9`). -/
theorem isPTOddScalar_kdvAnomaly4 {u Y : ℝ → ℝ → ℂ}
    (hu : IsPTEvenScalar u) (hY : IsPTOddScalar Y) :
    IsPTOddScalar (fun x t ↦
      (1 / 6 : ℂ) * ((5 / 3 : ℂ) * u x t ^ 3 + 5 * deriv (fun y ↦ u y t) x ^ 2 +
        10 * u x t * iteratedDeriv 2 (fun y ↦ u y t) x +
        6 * iteratedDeriv 4 (fun y ↦ u y t) x) * Y x t) := by
  refine isPTOddScalar_mul_ptEven (fun x t ↦ ?_) hY
  have h1 := isPTOddScalar_deriv_x hu x t
  have h2 := isPTEvenScalar_iteratedDeriv_even hu 2 ⟨1, rfl⟩ x t
  have h4 := isPTEvenScalar_iteratedDeriv_even hu 4 ⟨2, rfl⟩ x t
  have hc1 : star (1 / 6 : ℂ) = 1 / 6 := by norm_num
  have hc2 : star (5 / 3 : ℂ) = 5 / 3 := by norm_num
  simp only [ptScalar_apply, star_mul, star_add, star_pow, star_ofNat, hc1, hc2] at h1 h2 h4 ⊢
  rw [← ptScalar_apply u x t, hu x t, h1, h2, h4]; ring

/-! ### End-to-end asymptotic conservation for the first four quasi-KdV charges (`NEq10`) -/

/-- Asymptotic conservation $Q_d^1(T) = Q_d^1(-T)$ for the first quasi-KdV charge
$Q_d^1(t) = \int_{-L}^L u_d(x, t)\,dx$ (`Eq9` line 1, `NEq10`). -/
theorem asymptotic_conservation_kdvCharge1 {u Y : ℝ → ℝ → ℂ} {L : ℝ}
    (hres : ∀ x t : ℝ, quasiKdVResidual u Y x t = 0)
    (hu : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hY_cont : Continuous (fun p : ℝ × ℝ ↦ Y p.1 p.2))
    (hY_real : ∀ x t : ℝ, (Y x t).im = 0) (hY_odd : IsPTOddScalar Y)
    (hflux : ∀ t : ℝ,
      (1 / 2 : ℂ) * u L t ^ 2 + iteratedDeriv 2 (fun y ↦ u y t) L =
        (1 / 2 : ℂ) * u (-L) t ^ 2 + iteratedDeriv 2 (fun y ↦ u y t) (-L)) :
    ∀ T : ℝ, (∫ x in (-L)..L, u x T) = ∫ x in (-L)..L, u x (-T) :=
  asymptotic_conservation_of_flux_divergence (hu.of_le (by decide))
    (fun x t ↦ deriv_t_kdvCharge1_density (hres x t) (contDiffAt_slice_x hu x t))
    (fun x t ↦ (((differentiableAt_eval_x hu (by decide : (3 : ℕ) ≠ 0) x t).pow 2).const_mul
      (1 / 2 : ℂ)).add (diffAt_iterX hu (by decide : 2 < 3) x t))
    hY_cont hY_real hY_odd hflux

/-- Asymptotic conservation $Q_d^2(T) = Q_d^2(-T)$ for the second quasi-KdV charge
$Q_d^2(t) = \int_{-L}^L \frac{1}{2} u_d(x, t)^2\,dx$ (`Eq9` line 2, `NEq10`). -/
theorem asymptotic_conservation_kdvCharge2 {u Y : ℝ → ℝ → ℂ} {L : ℝ}
    (hres : ∀ x t : ℝ, quasiKdVResidual u Y x t = 0)
    (hu : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hY_cont : Continuous (fun p : ℝ × ℝ ↦ Y p.1 p.2))
    (hu_real : ∀ x t : ℝ, (u x t).im = 0) (hY_real : ∀ x t : ℝ, (Y x t).im = 0)
    (hu_even : IsPTEvenScalar u) (hY_odd : IsPTOddScalar Y)
    (hflux : ∀ t : ℝ,
      (1 / 3 : ℂ) * u L t ^ 3 + u L t * iteratedDeriv 2 (fun y ↦ u y t) L -
          (1 / 2 : ℂ) * deriv (fun y ↦ u y t) L ^ 2 =
        (1 / 3 : ℂ) * u (-L) t ^ 3 + u (-L) t * iteratedDeriv 2 (fun y ↦ u y t) (-L) -
          (1 / 2 : ℂ) * deriv (fun y ↦ u y t) (-L) ^ 2) :
    ∀ T : ℝ,
      (∫ x in (-L)..L, (1 / 2 : ℂ) * u x T ^ 2) =
        ∫ x in (-L)..L, (1 / 2 : ℂ) * u x (-T) ^ 2 := by
  refine asymptotic_conservation_of_flux_divergence
    (contDiff_const.mul ((hu.of_le (by decide)).pow 2))
    (fun x t ↦ deriv_t_kdvCharge2_density (hres x t)
      (differentiableAt_eval_t hu (by decide : (3 : ℕ) ≠ 0) x t) (contDiffAt_slice_x hu x t))
    ?_ (hu.continuous.mul hY_cont)
    (fun x t ↦ mul_im_eq_zero (hu_real x t) (hY_real x t))
    (isPTOddScalar_kdvAnomaly2 hu_even hY_odd) hflux
  intro x t
  have h0 := differentiableAt_eval_x hu (by decide : (3 : ℕ) ≠ 0) x t
  have h1 := diffAt_iterX hu (by decide : 1 < 3) x t
  have h2 := diffAt_iterX hu (by decide : 2 < 3) x t
  rw [iteratedDeriv_one] at h1
  exact (((h0.pow 3).const_mul (1 / 3 : ℂ)).add (h0.mul h2)).sub
    ((h1.pow 2).const_mul (1 / 2 : ℂ))

/-- Asymptotic conservation $Q_d^3(T) = Q_d^3(-T)$ for the third quasi-KdV charge
$Q_d^3(t) = \int_{-L}^L (\frac{1}{3} u_d(x, t)^3 - u_{d,x}(x, t)^2)\,dx$ (`Eq9` line 3,
`NEq10`). -/
theorem asymptotic_conservation_kdvCharge3 {u Y : ℝ → ℝ → ℂ} {L : ℝ}
    (hres : ∀ x t : ℝ, quasiKdVResidual u Y x t = 0)
    (hu : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hY : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Y p.1 p.2))
    (hu_real : ∀ x t : ℝ, (u x t).im = 0) (hY_real : ∀ x t : ℝ, (Y x t).im = 0)
    (hu_even : IsPTEvenScalar u) (hY_odd : IsPTOddScalar Y)
    (hflux : ∀ t : ℝ,
      (1 / 4 : ℂ) * u L t ^ 4 + u L t ^ 2 * iteratedDeriv 2 (fun y ↦ u y t) L -
          2 * u L t * deriv (fun y ↦ u y t) L ^ 2 -
          2 * deriv (fun y ↦ u y t) L * iteratedDeriv 3 (fun y ↦ u y t) L +
          iteratedDeriv 2 (fun y ↦ u y t) L ^ 2 - 2 * deriv (fun y ↦ u y t) L * Y L t =
        (1 / 4 : ℂ) * u (-L) t ^ 4 + u (-L) t ^ 2 * iteratedDeriv 2 (fun y ↦ u y t) (-L) -
          2 * u (-L) t * deriv (fun y ↦ u y t) (-L) ^ 2 -
          2 * deriv (fun y ↦ u y t) (-L) * iteratedDeriv 3 (fun y ↦ u y t) (-L) +
          iteratedDeriv 2 (fun y ↦ u y t) (-L) ^ 2 - 2 * deriv (fun y ↦ u y t) (-L) * Y (-L) t) :
    ∀ T : ℝ,
      (∫ x in (-L)..L, (1 / 3 : ℂ) * u x T ^ 3 - deriv (fun y ↦ u y T) x ^ 2) =
        ∫ x in (-L)..L, (1 / 3 : ℂ) * u x (-T) ^ 3 - deriv (fun y ↦ u y (-T)) x ^ 2 := by
  refine asymptotic_conservation_of_flux_divergence
    ((contDiff_const.mul ((hu.of_le (by decide)).pow 3)).sub
      (((contDiff_partial_x (n := 3) hu).of_le (by decide)).pow 2))
    (fun x t ↦ deriv_t_kdvCharge3_density (fun y ↦ hres y t) hu
      (differentiableAt_eval_x hY (by decide : (1 : ℕ) ≠ 0) x t))
    ?_ (((hu.continuous.pow 2).add
      (continuous_const.mul (contDiff_iteratedDeriv_x (n := 2) (m := 2) hu).continuous)).mul
      hY.continuous)
    (fun x t ↦ mul_im_eq_zero (add_im_eq_zero (pow_im_eq_zero (hu_real x t) 2)
      (mul_im_eq_zero (by norm_num : (2 : ℂ).im = 0) (iteratedDeriv_x_im_eq_zero hu_real 2 x t)))
      (hY_real x t))
    (isPTOddScalar_kdvAnomaly3 hu_even hY_odd) hflux
  intro x t
  have h0 := differentiableAt_eval_x hu (by decide : (4 : ℕ) ≠ 0) x t
  have h1 := diffAt_iterX hu (by decide : 1 < 4) x t
  have h2 := diffAt_iterX hu (by decide : 2 < 4) x t
  have h3 := diffAt_iterX hu (by decide : 3 < 4) x t
  have hY0 := differentiableAt_eval_x hY (by decide : (1 : ℕ) ≠ 0) x t
  rw [iteratedDeriv_one] at h1
  exact ((((((h0.pow 4).const_mul (1 / 4 : ℂ)).add ((h0.pow 2).mul h2)).sub
    ((h0.const_mul (2 : ℂ)).mul (h1.pow 2))).sub ((h1.const_mul (2 : ℂ)).mul h3)).add
    (h2.pow 2)).sub ((h1.const_mul (2 : ℂ)).mul hY0)

/-- Asymptotic conservation $Q_d^4(T) = Q_d^4(-T)$ for the fourth quasi-KdV charge
$Q_d^4(t) = \frac{1}{6}\int_{-L}^L (\frac{5}{12} u_d^4 - 5 u_d u_{d,x}^2 + 3 u_{d,xx}^2)\,dx$
(`Eq9` line 4, `NEq10`). -/
theorem asymptotic_conservation_kdvCharge4 {u Y : ℝ → ℝ → ℂ} {L : ℝ}
    (hres : ∀ x t : ℝ, quasiKdVResidual u Y x t = 0)
    (hu : ContDiff ℝ 5 (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hY : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Y p.1 p.2))
    (hu_real : ∀ x t : ℝ, (u x t).im = 0) (hY_real : ∀ x t : ℝ, (Y x t).im = 0)
    (hu_even : IsPTEvenScalar u) (hY_odd : IsPTOddScalar Y)
    (hflux : ∀ t : ℝ,
      (1 / 6 : ℂ) * ((1 / 3 : ℂ) * u L t ^ 5 +
          (5 / 3 : ℂ) * u L t ^ 3 * iteratedDeriv 2 (fun y ↦ u y t) L -
          (15 / 2 : ℂ) * u L t ^ 2 * deriv (fun y ↦ u y t) L ^ 2 -
          10 * u L t * deriv (fun y ↦ u y t) L * iteratedDeriv 3 (fun y ↦ u y t) L +
          8 * u L t * iteratedDeriv 2 (fun y ↦ u y t) L ^ 2 +
          5 * deriv (fun y ↦ u y t) L ^ 2 * iteratedDeriv 2 (fun y ↦ u y t) L +
          6 * iteratedDeriv 2 (fun y ↦ u y t) L * iteratedDeriv 4 (fun y ↦ u y t) L -
          3 * iteratedDeriv 3 (fun y ↦ u y t) L ^ 2 - 10 * u L t * deriv (fun y ↦ u y t) L * Y L t -
          6 * iteratedDeriv 3 (fun y ↦ u y t) L * Y L t +
          6 * iteratedDeriv 2 (fun y ↦ u y t) L * deriv (fun y ↦ Y y t) L) =
        (1 / 6 : ℂ) * ((1 / 3 : ℂ) * u (-L) t ^ 5 +
          (5 / 3 : ℂ) * u (-L) t ^ 3 * iteratedDeriv 2 (fun y ↦ u y t) (-L) -
          (15 / 2 : ℂ) * u (-L) t ^ 2 * deriv (fun y ↦ u y t) (-L) ^ 2 -
          10 * u (-L) t * deriv (fun y ↦ u y t) (-L) * iteratedDeriv 3 (fun y ↦ u y t) (-L) +
          8 * u (-L) t * iteratedDeriv 2 (fun y ↦ u y t) (-L) ^ 2 +
          5 * deriv (fun y ↦ u y t) (-L) ^ 2 * iteratedDeriv 2 (fun y ↦ u y t) (-L) +
          6 * iteratedDeriv 2 (fun y ↦ u y t) (-L) * iteratedDeriv 4 (fun y ↦ u y t) (-L) -
          3 * iteratedDeriv 3 (fun y ↦ u y t) (-L) ^ 2 -
          10 * u (-L) t * deriv (fun y ↦ u y t) (-L) * Y (-L) t -
          6 * iteratedDeriv 3 (fun y ↦ u y t) (-L) * Y (-L) t +
          6 * iteratedDeriv 2 (fun y ↦ u y t) (-L) * deriv (fun y ↦ Y y t) (-L))) :
    ∀ T : ℝ,
      (∫ x in (-L)..L, (1 / 6 : ℂ) * ((5 / 12 : ℂ) * u x T ^ 4 -
        5 * u x T * deriv (fun y ↦ u y T) x ^ 2 + 3 * iteratedDeriv 2 (fun y ↦ u y T) x ^ 2)) =
      ∫ x in (-L)..L, (1 / 6 : ℂ) * ((5 / 12 : ℂ) * u x (-T) ^ 4 -
        5 * u x (-T) * deriv (fun y ↦ u y (-T)) x ^ 2 +
        3 * iteratedDeriv 2 (fun y ↦ u y (-T)) x ^ 2) := by
  have hu1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2) := hu.of_le (by decide)
  have hux1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) :=
    (contDiff_partial_x (n := 4) hu).of_le (by decide)
  have huxx1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun y ↦ u y p.2) p.1) :=
    (contDiff_iteratedDeriv_x (n := 3) (m := 2) hu).of_le (by decide)
  have hux4c := (contDiff_iteratedDeriv_x (n := 1) (m := 4) hu).continuous
  refine asymptotic_conservation_of_flux_divergence
    (contDiff_const.mul
      (((contDiff_const.mul (hu1.pow 4)).sub
        ((contDiff_const.mul hu1).mul (hux1.pow 2))).add (contDiff_const.mul (huxx1.pow 2))))
    (fun x t ↦ deriv_t_kdvCharge4_density (fun y ↦ hres y t) hu (contDiffAt_slice_x hY x t))
    ?_ ((continuous_const.mul
      ((((continuous_const.mul (hu.continuous.pow 3)).add
        (continuous_const.mul (hux1.continuous.pow 2))).add
        ((continuous_const.mul hu.continuous).mul huxx1.continuous)).add
        (continuous_const.mul hux4c))).mul hY.continuous)
    (fun x t ↦ mul_im_eq_zero (mul_im_eq_zero (by norm_num : (1 / 6 : ℂ).im = 0)
      (add_im_eq_zero (add_im_eq_zero (add_im_eq_zero
        (mul_im_eq_zero (by norm_num : (5 / 3 : ℂ).im = 0) (pow_im_eq_zero (hu_real x t) 3))
        (mul_im_eq_zero (by norm_num : (5 : ℂ).im = 0)
          (pow_im_eq_zero (deriv_x_im_eq_zero hu_real x t) 2)))
        (mul_im_eq_zero (mul_im_eq_zero (by norm_num : (10 : ℂ).im = 0) (hu_real x t))
          (iteratedDeriv_x_im_eq_zero hu_real 2 x t)))
        (mul_im_eq_zero (by norm_num : (6 : ℂ).im = 0)
          (iteratedDeriv_x_im_eq_zero hu_real 4 x t)))) (hY_real x t))
    (isPTOddScalar_kdvAnomaly4 hu_even hY_odd) hflux
  intro x t
  have h0 := differentiableAt_eval_x hu (by decide : (5 : ℕ) ≠ 0) x t
  have h1 := diffAt_iterX hu (by decide : 1 < 5) x t
  have h2 := diffAt_iterX hu (by decide : 2 < 5) x t
  have h3 := diffAt_iterX hu (by decide : 3 < 5) x t
  have h4 := diffAt_iterX hu (by decide : 4 < 5) x t
  have hY0 := differentiableAt_eval_x hY (by decide : (2 : ℕ) ≠ 0) x t
  have hY1 := diffAt_iterX hY (by decide : 1 < 2) x t
  rw [iteratedDeriv_one] at h1 hY1
  have g1 := ((h0.pow 5).const_mul (1 / 3 : ℂ)).add (((h0.pow 3).const_mul (5 / 3 : ℂ)).mul h2)
  have g2 := (g1.sub (((h0.pow 2).const_mul (15 / 2 : ℂ)).mul (h1.pow 2))).sub
    (((h0.const_mul (10 : ℂ)).mul h1).mul h3)
  have g3 := (g2.add ((h0.const_mul (8 : ℂ)).mul (h2.pow 2))).add
    (((h1.pow 2).const_mul (5 : ℂ)).mul h2)
  have g4 := (g3.add ((h2.const_mul (6 : ℂ)).mul h4)).sub ((h3.pow 2).const_mul (3 : ℂ))
  have g5 := (g4.sub (((h0.const_mul (10 : ℂ)).mul h1).mul hY0)).sub
    ((h3.const_mul (6 : ℂ)).mul hY0)
  exact (g5.add ((h2.const_mul (6 : ℂ)).mul hY1)).const_mul (1 / 6 : ℂ)

end

end Papers.arxiv_2510_05065
