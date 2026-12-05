module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Some Novel
   Aspects of the Plane Pendulum in Classical Mechanics", arXiv:2512.12169 (v1),
   https://arxiv.org/abs/2512.12169v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12169.Equations
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Elliptic Pendulum and Second Anharmonic Approximation

Formalizes Section IV (`Eqs. (2.1)–(2.11)`) and Appendix A (`Eqs. (A1)–(A11)`) of Avinash Khare
and Avadh Saxena, *Some Novel Aspects of the Plane Pendulum in Classical Mechanics*
(`arXiv:2512.12169v1`).

Section IV studies the elliptic pendulum `θ_{tt} = -a sn(θ, m) / dn(θ, m)` (`Eq. (2.1)`), its
`m = 0` and `m → 1⁻` limits (`Eq. (2.2)`), `O(θ^5)` small-`θ` expansions (`Eqs. (2.3)–(2.4)`),
harmonic and `m = 1/2` isochronism (`Eqs. (2.5)–(2.6)`), and amplitude-transfer theorems for
`m < 1/2` (`Eqs. (2.7)–(2.10)`) and `m > 1/2` (`Eq. (2.11)`).

Appendix A studies the second anharmonic (quintic Duffing) approximation `Eqs. (A1)–(A3)` and
Solutions I and II (`Eqs. (A4)–(A11)`), providing exact ODE proofs, repaired algebraic
relations, existence/non-existence theorems, and explicit errata counterexamples.

## Main declarations

* `isEllipticPendulumSol_zero_iff`, `tendsto_ellipticPendulum_rhs_nhdsLT_one` — `Eq. (2.2)`
* `jacSn_taylor_order_five`, `jacDn_taylor_order_five`,
  `ellipticPendulum_rhs_taylor_order_five` — `Eqs. (2.3)–(2.4)`
* `ellipticHarmonicSol`, `ellipticHarmonicSol_ode`, `ellipticHarmonicSol_periodic`,
  `ellipticPendulum_cubic_coeff_half`, `ellipticHarmonicSol_m_half_ode` — `Eqs. (2.5)–(2.6)`
* `isCubicDuffingSol_elliptic_of_plane`, `ellipticAnharmonicSolI_ode`,
  `ellipticAnharmonicSolI_periodic` — `Eqs. (2.7)–(2.10)`
* `isDefocusingCubicSol_elliptic_of_hyperbolic`, `ellipticHyperbolicSolI_ode` — `Eq. (2.11)`
* `quinticPendulum_coeff_relations`, `quinticPendulum_coeffs_pos` — `Eqs. (A1)–(A3)`
* `secondAnharmonicSolI`, `secondAnharmonicSolI_ode`, `secondAnharmonicSolI_no_pendulum_constraint`,
  `secondAnharmonicSolI_paper_eqA5_erratum` — Solution I (`Eqs. (A4)–(A7)`)
* `secondAnharmonicSolII`, `secondAnharmonicSolII_ode`, `secondAnharmonicSolII_pendulum_witness`,
  `secondAnharmonicSolII_no_root_of_D_le_three`, `secondAnharmonicSolII_paper_eqA9_erratum` —
  Solution II (`Eqs. (A8)–(A11)`)

## Source correspondence

Compiled source `pendulum4.tex` (`arXiv:2512.12169v1`), Section IV
(`Eqs. (2.1)–(2.11)`) and Appendix A (`Eqs. (A1)–(A11)`).

## Formalization Notes

Appendix A contains algebraic typos in `Eqs. (A5)–(A7)` and `Eqs. (A9)–(A11)` (missing factor `4`
in `a`, `(D - 1)` vs `(D + 1)` in `Eq. (A5)`, `+ (1 - n)` vs `- (1 - n)` in `Eqs. (A5)–(A6)`
which rules out any real pendulum Solution I, factor `6` vs `24` in `Eqs. (A7), (A11)`,
`(4 + n) D` vs `(4 n + 1) D` in `Eq. (A11)`, the `D^2` coefficient in `Eq. (A10)`, and both
`D = 2` illustrations). Repaired theorems and explicit counterexamples are formalized below.
-/

public section

namespace Papers.arxiv_2512_12169

open Real Filter Set Asymptotics
open scoped Topology

/-! ### Private calculus, Jacobi, and ODE helpers -/

private theorem hasDerivAt_mul_const_left (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * s) c t := by
  simpa using (hasDerivAt_id t).const_mul c

private theorem jacSn_zero_eval (m : ℝ) : jacSn 0 m = 0 := TauCeti.Real.jacobiSn_zero (√m)
private theorem jacCn_zero_eval (m : ℝ) : jacCn 0 m = 1 := TauCeti.Real.jacobiCn_zero (√m)
private theorem jacDn_zero_eval (m : ℝ) : jacDn 0 m = 1 := TauCeti.Real.jacobiDn_zero (√m)

private theorem jacCn_ellipticKM_eval {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) :
    jacCn (ellipticKM n) n = 0 :=
  TauCeti.Real.jacobiCn_legendreK (sqrt_sq_lt_one_of_mem_Ico hn0 hn1)

private theorem jacDn_ellipticKM_eval {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) :
    jacDn (ellipticKM n) n = √(1 - n) := by
  have h := TauCeti.Real.jacobiDn_legendreK (sqrt_sq_lt_one_of_mem_Ico hn0 hn1)
  simpa [jacDn_apply, ellipticKM_apply, Real.sq_sqrt hn0] using h

private theorem continuous_jacSn (m : ℝ) : Continuous (fun u ↦ jacSn u m) :=
  TauCeti.Real.continuous_jacobiSn (√m)

private theorem continuous_jacCn (m : ℝ) : Continuous (fun u ↦ jacCn u m) :=
  TauCeti.Real.continuous_jacobiCn (√m)

private theorem continuous_jacDn (m : ℝ) : Continuous (fun u ↦ jacDn u m) :=
  TauCeti.Real.continuous_jacobiDn (√m)

private theorem jacDn_le_one (u m : ℝ) : jacDn u m ≤ 1 :=
  TauCeti.Real.jacobiDn_le_one (√m) u

private theorem jacCn_le_one (u m : ℝ) : jacCn u m ≤ 1 := by
  have hsq : jacCn u m ^ 2 ≤ 1 := by linarith [jacSn_sq_add_jacCn_sq u m, sq_nonneg (jacSn u m)]
  nlinarith [sq_nonneg (jacCn u m)]

private theorem neg_one_le_jacCn (u m : ℝ) : -1 ≤ jacCn u m := by
  have hsq : jacCn u m ^ 2 ≤ 1 := by linarith [jacSn_sq_add_jacCn_sq u m, sq_nonneg (jacSn u m)]
  nlinarith [sq_nonneg (jacCn u m)]

private theorem hasSecondDerivAt_jacSn_scaled {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacSn (β * s) n) (β * jacCn (β * t) n * jacDn (β * t) n) t ∧
      HasDerivAt (fun s ↦ β * jacCn (β * s) n * jacDn (β * s) n)
        (β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3)) t := by
  have hlin := hasDerivAt_mul_const_left β t
  have h1 : HasDerivAt (fun s ↦ jacSn (β * s) n) (jacCn (β * t) n * jacDn (β * t) n * β) t :=
    (hasDerivAt_jacSn hn0 hn1 (β * t)).comp t hlin
  have hcn : HasDerivAt (fun s ↦ jacCn (β * s) n) (-jacSn (β * t) n * jacDn (β * t) n * β) t :=
    (hasDerivAt_jacCn hn0 hn1 (β * t)).comp t hlin
  have hdn : HasDerivAt (fun s ↦ jacDn (β * s) n) (-n * jacSn (β * t) n * jacCn (β * t) n * β) t :=
    (hasDerivAt_jacDn hn0 hn1 (β * t)).comp t hlin
  refine ⟨by convert h1 using 1; ring, ?_⟩
  convert (hcn.const_mul β).mul hdn using 1
  have hcn2 : jacCn (β * t) n ^ 2 = 1 - jacSn (β * t) n ^ 2 := by
    linarith [jacSn_sq_add_jacCn_sq (β * t) n]
  have hdn2 := jacDn_sq hn0 hn1.le (β * t)
  calc β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3)
      = β ^ 2 * jacSn (β * t) n * (-jacDn (β * t) n ^ 2 - n * jacCn (β * t) n ^ 2) := by
          rw [hdn2, hcn2]; ring
    _ = β * (-jacSn (β * t) n * jacDn (β * t) n * β) * jacDn (β * t) n +
          β * jacCn (β * t) n * (-n * jacSn (β * t) n * jacCn (β * t) n * β) := by ring

private theorem hasSecondDerivAt_jacCn_scaled {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacCn (β * s) n) (-β * jacSn (β * t) n * jacDn (β * t) n) t ∧
      HasDerivAt (fun s ↦ -β * jacSn (β * s) n * jacDn (β * s) n)
        (β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3)) t := by
  have hlin := hasDerivAt_mul_const_left β t
  have h1 : HasDerivAt (fun s ↦ jacCn (β * s) n) (-jacSn (β * t) n * jacDn (β * t) n * β) t :=
    (hasDerivAt_jacCn hn0 hn1 (β * t)).comp t hlin
  have hsn : HasDerivAt (fun s ↦ jacSn (β * s) n) (jacCn (β * t) n * jacDn (β * t) n * β) t :=
    (hasDerivAt_jacSn hn0 hn1 (β * t)).comp t hlin
  have hdn : HasDerivAt (fun s ↦ jacDn (β * s) n) (-n * jacSn (β * t) n * jacCn (β * t) n * β) t :=
    (hasDerivAt_jacDn hn0 hn1 (β * t)).comp t hlin
  refine ⟨by convert h1 using 1; ring, ?_⟩
  convert (hsn.const_mul (-β)).mul hdn using 1
  have hsn2 : jacSn (β * t) n ^ 2 = 1 - jacCn (β * t) n ^ 2 := by
    linarith [jacSn_sq_add_jacCn_sq (β * t) n]
  have hdn2 := jacDn_sq hn0 hn1.le (β * t)
  calc β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3)
      = β ^ 2 * jacCn (β * t) n * (-jacDn (β * t) n ^ 2 + n * jacSn (β * t) n ^ 2) := by
          rw [hdn2, hsn2]; ring
    _ = -β * (jacCn (β * t) n * jacDn (β * t) n * β) * jacDn (β * t) n +
          -β * jacSn (β * t) n * (-n * jacSn (β * t) n * jacCn (β * t) n * β) := by ring

private theorem hasSecondDerivAt_jacDn_scaled {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacDn (β * s) n) (-n * β * jacSn (β * t) n * jacCn (β * t) n) t ∧
      HasDerivAt (fun s ↦ -n * β * jacSn (β * s) n * jacCn (β * s) n)
        (β ^ 2 * ((2 - n) * jacDn (β * t) n - 2 * jacDn (β * t) n ^ 3)) t := by
  have hlin := hasDerivAt_mul_const_left β t
  have h1 : HasDerivAt (fun s ↦ jacDn (β * s) n) (-n * jacSn (β * t) n * jacCn (β * t) n * β) t :=
    (hasDerivAt_jacDn hn0 hn1 (β * t)).comp t hlin
  have hsn : HasDerivAt (fun s ↦ jacSn (β * s) n) (jacCn (β * t) n * jacDn (β * t) n * β) t :=
    (hasDerivAt_jacSn hn0 hn1 (β * t)).comp t hlin
  have hcn : HasDerivAt (fun s ↦ jacCn (β * s) n) (-jacSn (β * t) n * jacDn (β * t) n * β) t :=
    (hasDerivAt_jacCn hn0 hn1 (β * t)).comp t hlin
  refine ⟨by convert h1 using 1; ring, ?_⟩
  convert (hsn.const_mul (-n * β)).mul hcn using 1
  have hcn2 : jacCn (β * t) n ^ 2 = 1 - jacSn (β * t) n ^ 2 := by
    linarith [jacSn_sq_add_jacCn_sq (β * t) n]
  have hdn2 := jacDn_sq hn0 hn1.le (β * t)
  have hdn3 : jacDn (β * t) n ^ 3 = (1 - n * jacSn (β * t) n ^ 2) * jacDn (β * t) n := by
    calc jacDn (β * t) n ^ 3 = jacDn (β * t) n ^ 2 * jacDn (β * t) n := by ring
      _ = (1 - n * jacSn (β * t) n ^ 2) * jacDn (β * t) n := by rw [hdn2]
  rw [hdn3]
  calc β ^ 2 * ((2 - n) * jacDn (β * t) n - 2 * ((1 - n * jacSn (β * t) n ^ 2) * jacDn (β * t) n))
      = β ^ 2 * jacDn (β * t) n * (n * (jacSn (β * t) n ^ 2 - jacCn (β * t) n ^ 2)) := by
          rw [hcn2]; ring
    _ = -n * β * (jacCn (β * t) n * jacDn (β * t) n * β) * jacCn (β * t) n +
          -n * β * jacSn (β * t) n * (-jacSn (β * t) n * jacDn (β * t) n * β) := by ring

private theorem contDiff_jacobi_triple {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    ∀ k : ℕ, ContDiff ℝ k (fun u ↦ jacSn u m) ∧
      ContDiff ℝ k (fun u ↦ jacCn u m) ∧ ContDiff ℝ k (fun u ↦ jacDn u m)
  | 0 => by
    simp only [Nat.cast_zero, contDiff_zero]
    exact ⟨continuous_jacSn m, continuous_jacCn m, continuous_jacDn m⟩
  | k + 1 => by
    obtain ⟨hs, hc, hd⟩ := contDiff_jacobi_triple hm0 hm1 k
    have hds : deriv (fun u ↦ jacSn u m) = fun u ↦ jacCn u m * jacDn u m :=
      funext fun u ↦ (hasDerivAt_jacSn hm0 hm1 u).deriv
    have hdc : deriv (fun u ↦ jacCn u m) = fun u ↦ -jacSn u m * jacDn u m :=
      funext fun u ↦ (hasDerivAt_jacCn hm0 hm1 u).deriv
    have hdd : deriv (fun u ↦ jacDn u m) = fun u ↦ -m * jacSn u m * jacCn u m :=
      funext fun u ↦ (hasDerivAt_jacDn hm0 hm1 u).deriv
    rw [Nat.cast_add, Nat.cast_one]
    refine ⟨contDiff_succ_iff_deriv.2 ⟨fun u ↦ (hasDerivAt_jacSn hm0 hm1 u).differentiableAt,
        by simp, hds ▸ ContDiff.mul hc hd⟩,
      contDiff_succ_iff_deriv.2 ⟨fun u ↦ (hasDerivAt_jacCn hm0 hm1 u).differentiableAt,
        by simp, hdc ▸ ContDiff.mul (ContDiff.neg hs) hd⟩,
      contDiff_succ_iff_deriv.2 ⟨fun u ↦ (hasDerivAt_jacDn hm0 hm1 u).differentiableAt,
        by simp, hdd ▸ ContDiff.mul (contDiff_const.mul hs) hc⟩⟩

private theorem iteratedDeriv_jacSn_zero_to_five {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    iteratedDeriv 0 (fun u ↦ jacSn u m) 0 = 0 ∧
      iteratedDeriv 1 (fun u ↦ jacSn u m) 0 = 1 ∧
      iteratedDeriv 2 (fun u ↦ jacSn u m) 0 = 0 ∧
      iteratedDeriv 3 (fun u ↦ jacSn u m) 0 = -(1 + m) ∧
      iteratedDeriv 4 (fun u ↦ jacSn u m) 0 = 0 ∧
      iteratedDeriv 5 (fun u ↦ jacSn u m) 0 = 1 + 14 * m + m ^ 2 := by
  have hd0 : iteratedDeriv 0 (fun u ↦ jacSn u m) = fun u ↦ jacSn u m := rfl
  have hd1 : iteratedDeriv 1 (fun u ↦ jacSn u m) = fun u ↦ jacCn u m * jacDn u m := by
    ext u; rw [iteratedDeriv_succ, hd0]; exact (hasDerivAt_jacSn hm0 hm1 u).deriv
  have hd2 : iteratedDeriv 2 (fun u ↦ jacSn u m) =
      fun u ↦ -(1 + m) * jacSn u m + 2 * m * jacSn u m ^ 3 := by
    ext u; rw [iteratedDeriv_succ, hd1]
    simpa using (hasSecondDerivAt_jacSn_scaled hm0 hm1 1 u).2.deriv
  have hd3 : iteratedDeriv 3 (fun u ↦ jacSn u m) =
      fun u ↦ (-(1 + m) + 6 * m * jacSn u m ^ 2) * (jacCn u m * jacDn u m) := by
    ext u; rw [iteratedDeriv_succ, hd2]
    have hsn := hasDerivAt_jacSn hm0 hm1 u
    have hd : HasDerivAt (fun s ↦ -(1 + m) * jacSn s m + 2 * m * jacSn s m ^ 3)
        (-(1 + m) * (jacCn u m * jacDn u m) +
          2 * m * (3 * jacSn u m ^ 2 * (jacCn u m * jacDn u m))) u :=
      (hsn.const_mul (-(1 + m))).add ((hsn.pow 3).const_mul (2 * m))
    convert hd.deriv using 1; ring
  have hd4 : iteratedDeriv 4 (fun u ↦ jacSn u m) =
      fun u ↦ (1 + 14 * m + m ^ 2) * jacSn u m -
        20 * m * (1 + m) * jacSn u m ^ 3 + 24 * m ^ 2 * jacSn u m ^ 5 := by
    ext u; rw [iteratedDeriv_succ, hd3]
    have hsn := hasDerivAt_jacSn hm0 hm1 u
    have hcd' : HasDerivAt (fun s ↦ jacCn s m * jacDn s m)
        (-(1 + m) * jacSn u m + 2 * m * jacSn u m ^ 3) u := by
      simpa using (hasSecondDerivAt_jacSn_scaled hm0 hm1 1 u).2
    have hpoly : HasDerivAt (fun s ↦ -(1 + m) + 6 * m * jacSn s m ^ 2)
        (6 * m * (2 * jacSn u m ^ 1 * (jacCn u m * jacDn u m))) u :=
      ((hsn.pow 2).const_mul (6 * m)).const_add (-(1 + m))
    have hmul : HasDerivAt
        (fun s ↦ (-(1 + m) + 6 * m * jacSn s m ^ 2) * (jacCn s m * jacDn s m))
        (6 * m * (2 * jacSn u m ^ 1 * (jacCn u m * jacDn u m)) * (jacCn u m * jacDn u m) +
          (-(1 + m) + 6 * m * jacSn u m ^ 2) *
            (-(1 + m) * jacSn u m + 2 * m * jacSn u m ^ 3)) u := hpoly.mul hcd'
    rw [hmul.deriv]
    have hcn2 : jacCn u m ^ 2 = 1 - jacSn u m ^ 2 := by linarith [jacSn_sq_add_jacCn_sq u m]
    have hdn2 := jacDn_sq hm0 hm1.le u
    calc 6 * m * (2 * jacSn u m ^ 1 * (jacCn u m * jacDn u m)) * (jacCn u m * jacDn u m) +
          (-(1 + m) + 6 * m * jacSn u m ^ 2) * (-(1 + m) * jacSn u m + 2 * m * jacSn u m ^ 3)
        = 12 * m * jacSn u m * ((1 - jacSn u m ^ 2) * (1 - m * jacSn u m ^ 2)) +
            (-(1 + m) + 6 * m * jacSn u m ^ 2) *
              (-(1 + m) * jacSn u m + 2 * m * jacSn u m ^ 3) := by rw [← hcn2, ← hdn2]; ring
      _ = (1 + 14 * m + m ^ 2) * jacSn u m -
            20 * m * (1 + m) * jacSn u m ^ 3 + 24 * m ^ 2 * jacSn u m ^ 5 := by ring
  have hd5 : iteratedDeriv 5 (fun u ↦ jacSn u m) =
      fun u ↦ ((1 + 14 * m + m ^ 2) - 60 * m * (1 + m) * jacSn u m ^ 2 +
        120 * m ^ 2 * jacSn u m ^ 4) * (jacCn u m * jacDn u m) := by
    ext u; rw [iteratedDeriv_succ, hd4]
    have hsn := hasDerivAt_jacSn hm0 hm1 u
    have hmul : HasDerivAt (fun s ↦ (1 + 14 * m + m ^ 2) * jacSn s m -
        20 * m * (1 + m) * jacSn s m ^ 3 + 24 * m ^ 2 * jacSn s m ^ 5)
        ((1 + 14 * m + m ^ 2) * (jacCn u m * jacDn u m) -
          20 * m * (1 + m) * (3 * jacSn u m ^ 2 * (jacCn u m * jacDn u m)) +
          24 * m ^ 2 * (5 * jacSn u m ^ 4 * (jacCn u m * jacDn u m))) u :=
      ((hsn.const_mul _).sub ((hsn.pow 3).const_mul _)).add ((hsn.pow 5).const_mul _)
    rw [hmul.deriv]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd0]; exact jacSn_zero_eval m
  · rw [hd1]; simp only [jacCn_zero_eval, jacDn_zero_eval, mul_one]
  · rw [hd2]; simp only [jacSn_zero_eval]; ring
  · rw [hd3]; simp only [jacSn_zero_eval, jacCn_zero_eval, jacDn_zero_eval]; ring
  · rw [hd4]; simp only [jacSn_zero_eval]; ring
  · rw [hd5]; simp only [jacSn_zero_eval, jacCn_zero_eval, jacDn_zero_eval]; ring

private theorem iteratedDeriv_jacDn_zero_to_five {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    iteratedDeriv 0 (fun u ↦ jacDn u m) 0 = 1 ∧
      iteratedDeriv 1 (fun u ↦ jacDn u m) 0 = 0 ∧
      iteratedDeriv 2 (fun u ↦ jacDn u m) 0 = -m ∧
      iteratedDeriv 3 (fun u ↦ jacDn u m) 0 = 0 ∧
      iteratedDeriv 4 (fun u ↦ jacDn u m) 0 = m * (4 + m) ∧
      iteratedDeriv 5 (fun u ↦ jacDn u m) 0 = 0 := by
  have hd0 : iteratedDeriv 0 (fun u ↦ jacDn u m) = fun u ↦ jacDn u m := rfl
  have hd1 : iteratedDeriv 1 (fun u ↦ jacDn u m) = fun u ↦ -m * jacSn u m * jacCn u m := by
    ext u; rw [iteratedDeriv_succ, hd0]; exact (hasDerivAt_jacDn hm0 hm1 u).deriv
  have hd2 : iteratedDeriv 2 (fun u ↦ jacDn u m) =
      fun u ↦ (2 - m) * jacDn u m - 2 * jacDn u m ^ 3 := by
    ext u; rw [iteratedDeriv_succ, hd1]
    simpa using (hasSecondDerivAt_jacDn_scaled hm0 hm1 1 u).2.deriv
  have hd3 : iteratedDeriv 3 (fun u ↦ jacDn u m) =
      fun u ↦ ((2 - m) - 6 * jacDn u m ^ 2) * (-m * jacSn u m * jacCn u m) := by
    ext u; rw [iteratedDeriv_succ, hd2]
    have hdn := hasDerivAt_jacDn hm0 hm1 u
    have hd : HasDerivAt (fun s ↦ (2 - m) * jacDn s m - 2 * jacDn s m ^ 3)
        ((2 - m) * (-m * jacSn u m * jacCn u m) -
          2 * (3 * jacDn u m ^ 2 * (-m * jacSn u m * jacCn u m))) u :=
      (hdn.const_mul (2 - m)).sub ((hdn.pow 3).const_mul 2)
    convert hd.deriv using 1; ring
  have hd4 : iteratedDeriv 4 (fun u ↦ jacDn u m) =
      fun u ↦ (16 - 16 * m + m ^ 2) * jacDn u m +
        (-40 + 20 * m) * jacDn u m ^ 3 + 24 * jacDn u m ^ 5 := by
    ext u; rw [iteratedDeriv_succ, hd3]
    have hdn := hasDerivAt_jacDn hm0 hm1 u
    have hsc' : HasDerivAt (fun s ↦ -m * jacSn s m * jacCn s m)
        ((2 - m) * jacDn u m - 2 * jacDn u m ^ 3) u := by
      simpa using (hasSecondDerivAt_jacDn_scaled hm0 hm1 1 u).2
    have hpoly : HasDerivAt (fun s ↦ (2 - m) - 6 * jacDn s m ^ 2)
        (-(6 * (2 * jacDn u m ^ 1 * (-m * jacSn u m * jacCn u m)))) u :=
      ((hdn.pow 2).const_mul 6).const_sub (2 - m)
    have hmul : HasDerivAt
        (fun s ↦ ((2 - m) - 6 * jacDn s m ^ 2) * (-m * jacSn s m * jacCn s m))
        (-(6 * (2 * jacDn u m ^ 1 * (-m * jacSn u m * jacCn u m))) *
            (-m * jacSn u m * jacCn u m) +
          ((2 - m) - 6 * jacDn u m ^ 2) * ((2 - m) * jacDn u m - 2 * jacDn u m ^ 3)) u :=
      hpoly.mul hsc'
    rw [hmul.deriv]
    have hms2 : m * jacSn u m ^ 2 = 1 - jacDn u m ^ 2 := by linarith [jacDn_sq hm0 hm1.le u]
    have hmc2 : m * jacCn u m ^ 2 = jacDn u m ^ 2 - (1 - m) := by
      have hsc2 := jacSn_sq_add_jacCn_sq u m
      have : m * (jacSn u m ^ 2 + jacCn u m ^ 2) = m := by rw [hsc2, mul_one]
      linarith
    have hmsc2 : (m * jacSn u m * jacCn u m) ^ 2 =
        (1 - jacDn u m ^ 2) * (jacDn u m ^ 2 - (1 - m)) := by
      calc (m * jacSn u m * jacCn u m) ^ 2
          = (m * jacSn u m ^ 2) * (m * jacCn u m ^ 2) := by ring
        _ = (1 - jacDn u m ^ 2) * (jacDn u m ^ 2 - (1 - m)) := by rw [hms2, hmc2]
    calc -(6 * (2 * jacDn u m ^ 1 * (-m * jacSn u m * jacCn u m))) *
            (-m * jacSn u m * jacCn u m) +
          ((2 - m) - 6 * jacDn u m ^ 2) * ((2 - m) * jacDn u m - 2 * jacDn u m ^ 3)
        = -12 * jacDn u m * ((1 - jacDn u m ^ 2) * (jacDn u m ^ 2 - (1 - m))) +
            ((2 - m) - 6 * jacDn u m ^ 2) * ((2 - m) * jacDn u m - 2 * jacDn u m ^ 3) := by
          rw [← hmsc2]; ring
      _ = (16 - 16 * m + m ^ 2) * jacDn u m +
            (-40 + 20 * m) * jacDn u m ^ 3 + 24 * jacDn u m ^ 5 := by ring
  have hd5 : iteratedDeriv 5 (fun u ↦ jacDn u m) =
      fun u ↦ ((16 - 16 * m + m ^ 2) + 3 * (-40 + 20 * m) * jacDn u m ^ 2 +
        120 * jacDn u m ^ 4) * (-m * jacSn u m * jacCn u m) := by
    ext u; rw [iteratedDeriv_succ, hd4]
    have hdn := hasDerivAt_jacDn hm0 hm1 u
    have hmul : HasDerivAt (fun s ↦ (16 - 16 * m + m ^ 2) * jacDn s m +
        (-40 + 20 * m) * jacDn s m ^ 3 + 24 * jacDn s m ^ 5)
        ((16 - 16 * m + m ^ 2) * (-m * jacSn u m * jacCn u m) +
          (-40 + 20 * m) * (3 * jacDn u m ^ 2 * (-m * jacSn u m * jacCn u m)) +
          24 * (5 * jacDn u m ^ 4 * (-m * jacSn u m * jacCn u m))) u :=
      ((hdn.const_mul _).add ((hdn.pow 3).const_mul _)).add ((hdn.pow 5).const_mul _)
    rw [hmul.deriv]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd0]; exact jacDn_zero_eval m
  · rw [hd1]; simp only [jacSn_zero_eval]; ring
  · rw [hd2]; simp only [jacDn_zero_eval]; ring
  · rw [hd3]; simp only [jacSn_zero_eval]; ring
  · rw [hd4]; simp only [jacDn_zero_eval]; ring
  · rw [hd5]; simp only [jacSn_zero_eval]; ring

private theorem taylor_five_eval (f : ℝ → ℝ) (x : ℝ) :
    taylorWithinEval f 5 univ 0 x =
      iteratedDeriv 0 f 0 + iteratedDeriv 1 f 0 * x + (2 : ℝ)⁻¹ * x ^ 2 * iteratedDeriv 2 f 0 +
        (6 : ℝ)⁻¹ * x ^ 3 * iteratedDeriv 3 f 0 + (24 : ℝ)⁻¹ * x ^ 4 * iteratedDeriv 4 f 0 +
        (120 : ℝ)⁻¹ * x ^ 5 * iteratedDeriv 5 f 0 := by
  simp only [taylor_within_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, sub_zero, iteratedDerivWithin_univ, smul_eq_mul]
  norm_num [Nat.factorial]; ring

private theorem hasSecondDerivAt_one_sub_div_add (x x' x'' : ℝ → ℝ) {D t : ℝ}
    (hx1 : HasDerivAt x (x' t) t) (hx2 : HasDerivAt x' (x'' t) t) (hQ : D + x t ≠ 0) :
    HasDerivAt (fun s ↦ (1 - x s) / (D + x s)) (-(D + 1) * x' t / (D + x t) ^ 2) t ∧
      HasDerivAt (fun s ↦ -(D + 1) * x' s / (D + x s) ^ 2)
        (-(D + 1) * (x'' t * (D + x t) - 2 * x' t ^ 2) / (D + x t) ^ 3) t := by
  have hP1 : HasDerivAt (fun s ↦ 1 - x s) (-x' t) t := hx1.const_sub 1
  have hQ1 : HasDerivAt (fun s ↦ D + x s) (x' t) t := hx1.const_add D
  refine ⟨by convert hP1.div hQ1 hQ using 1; field_simp [hQ]; ring, ?_⟩
  have hnum : HasDerivAt (fun s ↦ -(D + 1) * x' s) (-(D + 1) * x'' t) t :=
    hx2.const_mul (-(D + 1))
  have hden : HasDerivAt (fun s ↦ (D + x s) ^ 2) (2 * (D + x t) ^ (2 - 1) * x' t) t :=
    hQ1.pow 2
  convert hnum.div hden (pow_ne_zero 2 hQ) using 1
  field_simp [hQ]; ring

private theorem hasSecondDerivAt_sqrt_one_sub_div_add (x x' x'' : ℝ → ℝ) {A D t : ℝ}
    (hx1 : HasDerivAt x (x' t) t) (hx2 : HasDerivAt x' (x'' t) t)
    (hlt : x t < 1) (hQ : 0 < D + x t) :
    let u : ℝ → ℝ := fun s ↦ (1 - x s) / (D + x s)
    let w : ℝ → ℝ := fun s ↦ A * √(u s)
    let w' : ℝ → ℝ := fun s ↦ A * ((-(D + 1) * x' s / (D + x s) ^ 2) / (2 * √(u s)))
    HasDerivAt w (w' t) t ∧
      HasDerivAt w'
        (w t * ((D + 1) * (-2 * (1 - x t) * (D + x t) * x'' t +
          (3 - D - 4 * x t) * x' t ^ 2)) / (4 * (1 - x t) ^ 2 * (D + x t) ^ 2)) t := by
  intro u w w'
  have hPpos : 0 < 1 - x t := sub_pos.mpr hlt
  have hu_pos : 0 < u t := div_pos hPpos hQ
  have hsqrt_ne : √(u t) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
  obtain ⟨hu1, hu2⟩ := hasSecondDerivAt_one_sub_div_add x x' x'' hx1 hx2 hQ.ne'
  have hsq : HasDerivAt (fun s ↦ √(u s))
      ((-(D + 1) * x' t / (D + x t) ^ 2) / (2 * √(u t))) t :=
    HasDerivAt.sqrt hu1 hu_pos.ne'
  refine ⟨hsq.const_mul A, ?_⟩
  have hw2 := (hu2.div (hsq.const_mul 2) (mul_ne_zero two_ne_zero hsqrt_ne)).const_mul A
  convert hw2 using 1
  dsimp only [w]
  set u't := -(D + 1) * x' t / (D + x t) ^ 2
  set u''t := -(D + 1) * (x'' t * (D + x t) - 2 * x' t ^ 2) / (D + x t) ^ 3
  have hstep1 : A * √(u t) * (2 * u t * u''t - u't ^ 2) / (4 * u t ^ 2) =
      A * ((u''t * (2 * √(u t)) - u't * (2 * (u't / (2 * √(u t))))) / (2 * √(u t)) ^ 2) := by
    have hsq2 : √(u t) ^ 2 = u t := Real.sq_sqrt hu_pos.le
    have hu_ne : u t ≠ 0 := hu_pos.ne'
    field_simp [hsqrt_ne, hu_ne]
    rw [show √(u t) ^ 4 = (√(u t) ^ 2) ^ 2 by ring, hsq2]
    ring
  have hstep2 : (2 * u t * u''t - u't ^ 2) / (4 * u t ^ 2) =
      ((D + 1) * (-2 * (1 - x t) * (D + x t) * x'' t + (3 - D - 4 * x t) * x' t ^ 2)) /
        (4 * (1 - x t) ^ 2 * (D + x t) ^ 2) := by
    dsimp only [u, u't, u''t]
    field_simp [hPpos.ne', hQ.ne']
    ring
  rw [← hstep1, show A * √(u t) * ((D + 1) * (-2 * (1 - x t) * (D + x t) * x'' t +
      (3 - D - 4 * x t) * x' t ^ 2)) / (4 * (1 - x t) ^ 2 * (D + x t) ^ 2) =
      A * √(u t) * (((D + 1) * (-2 * (1 - x t) * (D + x t) * x'' t +
      (3 - D - 4 * x t) * x' t ^ 2)) / (4 * (1 - x t) ^ 2 * (D + x t) ^ 2)) by ring,
    ← hstep2]
  ring

private theorem quintic_duffing_cancel_sqrt {A P Q num a b d : ℝ}
    (hPpos : 0 < P) (hQpos : 0 < Q)
    (h_poly : num = 4 * P ^ 2 * (-a * Q ^ 2 + b * A ^ 2 * P * Q - d * A ^ 4 * P ^ 2)) :
    (A * √(P / Q)) * num / (4 * P ^ 2 * Q ^ 2) =
      -a * (A * √(P / Q)) + b * (A * √(P / Q)) ^ 3 - d * (A * √(P / Q)) ^ 5 := by
  have hsq : √(P / Q) ^ 2 = P / Q := Real.sq_sqrt (div_pos hPpos hQpos).le
  have h3 : (A * √(P / Q)) ^ 3 = (A * √(P / Q)) * (A ^ 2 * (P / Q)) := by
    calc (A * √(P / Q)) ^ 3 = (A * √(P / Q)) * (A ^ 2 * √(P / Q) ^ 2) := by ring
      _ = (A * √(P / Q)) * (A ^ 2 * (P / Q)) := by rw [hsq]
  have h5 : (A * √(P / Q)) ^ 5 = (A * √(P / Q)) * (A ^ 4 * (P / Q) ^ 2) := by
    calc (A * √(P / Q)) ^ 5 = (A * √(P / Q)) * (A ^ 4 * (√(P / Q) ^ 2) ^ 2) := by ring
      _ = (A * √(P / Q)) * (A ^ 4 * (P / Q) ^ 2) := by rw [hsq]
  rw [h_poly, h3, h5]
  field_simp [hPpos.ne', hQpos.ne']

private theorem quartic_ratio_eq {D A a b d lhs_a lhs_b lhs_d : ℝ} (hD1 : D + 1 ≠ 0)
    (hA : A ≠ 0) (ha0 : a ≠ 0) (hd0 : d ≠ 0) (ha : 4 * (D + 1) * a = lhs_a)
    (hb : (D + 1) * b * A ^ 2 = lhs_b) (hd : (D + 1) * d * A ^ 4 = lhs_d) :
    b ^ 2 / (a * d) = 10 / 3 ↔ 3 * lhs_b ^ 2 = 10 * (lhs_a / 4) * lhs_d := by
  have hA4 : A ^ 4 ≠ 0 := pow_ne_zero 4 hA
  rw [← ha, ← hb, ← hd, div_eq_div_iff (mul_ne_zero ha0 hd0) (by norm_num)]
  constructor <;> intro h
  · calc 3 * ((D + 1) * b * A ^ 2) ^ 2 = (D + 1) ^ 2 * A ^ 4 * (b ^ 2 * 3) := by ring
      _ = (D + 1) ^ 2 * A ^ 4 * (10 * (a * d)) := by rw [h]
      _ = 10 * (4 * (D + 1) * a / 4) * ((D + 1) * d * A ^ 4) := by ring
  · have hfac : (D + 1) ^ 2 * A ^ 4 * (b ^ 2 * 3) =
        (D + 1) ^ 2 * A ^ 4 * (10 * (a * d)) := by
      calc (D + 1) ^ 2 * A ^ 4 * (b ^ 2 * 3) = 3 * ((D + 1) * b * A ^ 2) ^ 2 := by ring
        _ = 10 * (4 * (D + 1) * a / 4) * ((D + 1) * d * A ^ 4) := h
        _ = (D + 1) ^ 2 * A ^ 4 * (10 * (a * d)) := by ring
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hD1) hA4) hfac

private theorem amplitude_repaired_aux {A D β a b num den : ℝ} (hβ : β ≠ 0) (hden : den ≠ 0)
    (hba : b = a / 6) (ha : 4 * (D + 1) * a = den * β ^ 2)
    (hb : (D + 1) * b * A ^ 2 = num * β ^ 2) : A ^ 2 = 24 * num / den := by
  have h1 : 4 * (D + 1) * a * A ^ 2 = 24 * num * β ^ 2 := by rw [hba] at hb; linarith
  have h2 : den * β ^ 2 * A ^ 2 = 24 * num * β ^ 2 := by rw [← ha]; exact h1
  rw [eq_div_iff hden]
  exact mul_right_cancel₀ (pow_ne_zero 2 hβ) (by linarith)

private theorem not_isQuinticDuffingSol_of_open {a₁ b₁ d₁ a₂ b₂ d₂ : ℝ} {θ : ℝ → ℝ}
    {S : Set ℝ} (hopen : IsOpen S) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    (h1 : IsQuinticDuffingSol a₁ b₁ d₁ θ S) (h2 : IsQuinticDuffingSol a₂ b₂ d₂ θ S)
    (hne : (-a₁ + a₂) * θ t₀ + (b₁ - b₂) * θ t₀ ^ 3 - (d₁ - d₂) * θ t₀ ^ 5 ≠ 0) :
    False := by
  obtain ⟨f₁', hf₁⟩ := h1
  obtain ⟨f₂', hf₂⟩ := h2
  have heq : ∀ᶠ t in 𝓝 t₀, f₁' t = f₂' t := by
    filter_upwards [hopen.mem_nhds ht₀] with t ht
    exact (hf₁ t ht).1.unique (hf₂ t ht).1
  have hval := (hf₁ t₀ ht₀).2.unique ((hf₂ t₀ ht₀).2.congr_of_eventuallyEq heq)
  apply hne; linarith

private theorem pow_le_sq_of_le_one {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    z ^ k ≤ z ^ 2 :=
  pow_le_pow_of_le_one hz0 hz1 hk

/-! ### 1. Section IV: Elliptic Pendulum Limits (`Eqs. (2.1)–(2.2)`) -/

/-- At `m = 0`, the elliptic pendulum equation `Eq. (2.1)` coincides with `Eq. (1)`. -/
theorem isEllipticPendulumSol_zero_iff (a : ℝ) (θ : ℝ → ℝ) (S : Set ℝ := univ) :
    IsEllipticPendulumSol a 0 θ S ↔ IsPlanePendulumSol a θ S := by
  rw [isEllipticPendulumSol_iff, isPlanePendulumSol_iff]
  simp only [jacSn_zero_param, jacDn_zero_param, div_one]

/-- Algebraic hyperbolic limit identity `tanh(θ) / sech(θ) = sinh(θ)` (`Eq. (2.2)`). -/
theorem tanh_div_sechR (θ : ℝ) : Real.tanh θ / sechR θ = Real.sinh θ := by
  rw [sechR_apply, Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos θ).ne']

/-- As `m → 1⁻`, the elliptic pendulum force `-a sn(θ, m) / dn(θ, m)` converges to `-a sinh(θ)`
(`Eqs. (2.1), (2.2), (20)`). -/
theorem tendsto_ellipticPendulum_rhs_nhdsLT_one (a θ : ℝ) :
    Tendsto (fun m ↦ -a * (jacSn θ m / jacDn θ m)) (𝓝[<] 1) (𝓝 (-a * Real.sinh θ)) := by
  have hsech : sechR θ ≠ 0 := by rw [sechR_apply]; exact inv_ne_zero (Real.cosh_pos θ).ne'
  have hdiv := (tendsto_jacSn_nhdsLT_one θ).div (tendsto_jacDn_nhdsLT_one θ) hsech
  rw [tanh_div_sechR] at hdiv
  exact tendsto_const_nhds.mul hdiv

/-- Pointwise convergence of the RHS of `Eq. (2.1)` along any trajectory `θ` as `m → 1⁻`. -/
theorem tendsto_ellipticPendulum_rhs_fn_nhdsLT_one (a : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    Tendsto (fun m ↦ -a * (jacSn (θ t) m / jacDn (θ t) m)) (𝓝[<] 1)
      (𝓝 (-a * Real.sinh (θ t))) :=
  tendsto_ellipticPendulum_rhs_nhdsLT_one a (θ t)

/-! ### 2. Small-`θ` Expansions (`Eqs. (2.3)–(2.4)`) -/

/-- Smoothness (`C^k` for every `k : ℕ`) of `u ↦ jacSn u m` for `0 ≤ m < 1`. -/
theorem contDiff_jacSn {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (k : ℕ) :
    ContDiff ℝ k (fun u ↦ jacSn u m) := (contDiff_jacobi_triple hm0 hm1 k).1

/-- Smoothness (`C^k` for every `k : ℕ`) of `u ↦ jacCn u m` for `0 ≤ m < 1`. -/
theorem contDiff_jacCn {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (k : ℕ) :
    ContDiff ℝ k (fun u ↦ jacCn u m) := (contDiff_jacobi_triple hm0 hm1 k).2.1

/-- Smoothness (`C^k` for every `k : ℕ`) of `u ↦ jacDn u m` for `0 ≤ m < 1`. -/
theorem contDiff_jacDn {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (k : ℕ) :
    ContDiff ℝ k (fun u ↦ jacDn u m) := (contDiff_jacobi_triple hm0 hm1 k).2.2

/-- Small-`θ` Taylor expansion of `sn(θ, m)` to `O(θ^5)` (`Eq. (2.3)`). -/
theorem jacSn_taylor_order_five {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    (fun θ ↦ jacSn θ m -
      (θ - (1 + m) / 6 * θ ^ 3 + (1 + 14 * m + m ^ 2) / 120 * θ ^ 5)) =o[𝓝 0]
      (fun θ ↦ θ ^ 5) := by
  have htay := taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := 5) (contDiff_jacSn hm0 hm1 5)
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := iteratedDeriv_jacSn_zero_to_five hm0 hm1
  refine htay.congr' (Eventually.of_forall fun θ ↦ ?_) (Eventually.of_forall fun θ ↦ by simp)
  dsimp only; rw [taylor_five_eval, h0, h1, h2, h3, h4, h5]; ring

/-- Small-`θ` Taylor expansion of `dn(θ, m)` to `o(θ^5)` (`Eq. (2.3)`). -/
theorem jacDn_taylor_order_five {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    (fun θ ↦ jacDn θ m - (1 - m / 2 * θ ^ 2 + m * (4 + m) / 24 * θ ^ 4)) =o[𝓝 0]
      (fun θ ↦ θ ^ 5) := by
  have htay := taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := 5) (contDiff_jacDn hm0 hm1 5)
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := iteratedDeriv_jacDn_zero_to_five hm0 hm1
  refine htay.congr' (Eventually.of_forall fun θ ↦ ?_) (Eventually.of_forall fun θ ↦ by simp)
  dsimp only; rw [taylor_five_eval, h0, h1, h2, h3, h4, h5]; ring

/-- Small-`θ` Taylor expansion of `dn(θ, m)` with `O(θ^6)` remainder (`Eq. (2.3)`). -/
theorem jacDn_taylor_order_six_isBigO {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    (fun θ ↦ jacDn θ m - (1 - m / 2 * θ ^ 2 + m * (4 + m) / 24 * θ ^ 4)) =O[𝓝 0]
      (fun θ ↦ θ ^ 6) := by
  have htay := (taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := 6) (contDiff_jacDn hm0 hm1 6)).isBigO
  have htay' : (fun θ ↦ jacDn θ m - taylorWithinEval (fun u ↦ jacDn u m) 6 univ 0 θ) =O[𝓝 0]
      (fun θ ↦ θ ^ 6) := htay.congr_right fun θ ↦ by simp
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := iteratedDeriv_jacDn_zero_to_five hm0 hm1
  have hpoly : ∀ θ : ℝ, taylorWithinEval (fun u ↦ jacDn u m) 6 univ 0 θ =
      (1 - m / 2 * θ ^ 2 + m * (4 + m) / 24 * θ ^ 4) +
        ((Nat.factorial 6 : ℝ)⁻¹ * iteratedDeriv 6 (fun u ↦ jacDn u m) 0) * θ ^ 6 := by
    intro θ; rw [taylorWithinEval_succ, taylor_five_eval, h0, h1, h2, h3, h4, h5]
    simp only [sub_zero, iteratedDerivWithin_univ, smul_eq_mul, Nat.reduceAdd]
    norm_num [Nat.factorial]; ring
  have hrem6 : (fun θ : ℝ ↦
      ((Nat.factorial 6 : ℝ)⁻¹ * iteratedDeriv 6 (fun u ↦ jacDn u m) 0) * θ ^ 6) =O[𝓝 0]
      (fun θ ↦ θ ^ 6) := (isBigO_refl (fun θ : ℝ ↦ θ ^ 6) (𝓝 0)).const_mul_left _
  exact (htay'.add hrem6).congr_left fun θ ↦ by rw [hpoly θ]; ring

/-- Small-`θ` Taylor expansion of `-a sn(θ, m) / dn(θ, m)` to `O(θ^5)` (`Eq. (2.4)`). -/
theorem ellipticPendulum_rhs_taylor_order_five (a : ℝ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    (fun θ ↦ -a * (jacSn θ m / jacDn θ m) -
      (-a * θ + a * (1 - 2 * m) / 6 * θ ^ 3 - (1 - 16 * m + 16 * m ^ 2) * a / 120 * θ ^ 5))
      =o[𝓝 0] (fun θ ↦ θ ^ 5) := by
  let P : ℝ → ℝ := fun θ ↦ θ - (1 + m) / 6 * θ ^ 3 + (1 + 14 * m + m ^ 2) / 120 * θ ^ 5
  let Q : ℝ → ℝ := fun θ ↦ 1 - m / 2 * θ ^ 2 + m * (4 + m) / 24 * θ ^ 4
  let R : ℝ → ℝ := fun θ ↦
    θ - (1 - 2 * m) / 6 * θ ^ 3 + (1 - 16 * m + 16 * m ^ 2) / 120 * θ ^ 5
  have hR_bigO : R =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := (by fun_prop : ContinuousAt R 0).isBigO
  have hRdn : (fun θ ↦ R θ * (jacDn θ m - Q θ)) =o[𝓝 0] (fun θ ↦ θ ^ 5) := by
    simpa using hR_bigO.mul_isLittleO (jacDn_taylor_order_five hm0 hm1)
  have h79 : (fun θ : ℝ ↦
      ((1 - 2 * m) / 6 * (m * (4 + m) / 24) + (1 - 16 * m + 16 * m ^ 2) / 120 * (m / 2)) * θ ^ 7 -
      ((1 - 16 * m + 16 * m ^ 2) / 120 * (m * (4 + m) / 24)) * θ ^ 9) =o[𝓝 0] (fun θ ↦ θ ^ 5) :=
    ((isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 5 < 7)).const_mul_left _).sub
      ((isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 5 < 9)).const_mul_left _)
  have hPRQ : (fun θ ↦ P θ - R θ * Q θ) =o[𝓝 0] (fun θ ↦ θ ^ 5) :=
    h79.congr_left fun θ ↦ by dsimp only [P, Q, R]; ring
  have hnum : (fun θ ↦ jacSn θ m - R θ * jacDn θ m) =o[𝓝 0] (fun θ ↦ θ ^ 5) :=
    (((jacSn_taylor_order_five hm0 hm1).sub hRdn).add hPRQ).congr_left fun θ ↦ by ring
  have hdn_tendsto : Tendsto (fun θ ↦ jacDn θ m) (𝓝 0) (𝓝 1) := by
    simpa only [jacDn_zero_eval] using (continuous_jacDn m).tendsto 0
  have hinv_bigO : (fun θ ↦ (jacDn θ m)⁻¹) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (hdn_tendsto.inv₀ one_ne_zero).isBigO_one ℝ
  have hmul : (fun θ ↦ (jacDn θ m)⁻¹ * (jacSn θ m - R θ * jacDn θ m)) =o[𝓝 0]
      (fun θ ↦ (1 : ℝ) * θ ^ 5) := hinv_bigO.mul_isLittleO hnum
  have hmul' : (fun θ ↦ (jacDn θ m)⁻¹ * (jacSn θ m - R θ * jacDn θ m)) =o[𝓝 0]
      (fun θ ↦ θ ^ 5) := by simpa only [one_mul] using hmul
  have hquot : (fun θ ↦ jacSn θ m / jacDn θ m - R θ) =o[𝓝 0] (fun θ ↦ θ ^ 5) := by
    refine hmul'.congr_left fun θ ↦ ?_
    have hne : jacDn θ m ≠ 0 := (jacDn_pos hm0 hm1 θ).ne'
    field_simp [hne]
  exact (hquot.const_mul_left (-a)).congr_left fun θ ↦ by dsimp only [R]; ring

/-- Consistency of `Eq. (2.4)` at `m = 1`:
`-a sinh(θ) = -a θ - a θ^3 / 6 - a θ^5 / 120 + o(θ^5)`. -/
theorem neg_mul_sinh_taylor_order_five (a : ℝ) :
    (fun θ ↦ -a * Real.sinh θ - (-a * θ - a / 6 * θ ^ 3 - a / 120 * θ ^ 5)) =o[𝓝 0]
      (fun θ ↦ θ ^ 5) := by
  have hexp1 := Real.exp_sub_sum_range_succ_isLittleO_pow 5
  have ht : Tendsto (fun θ : ℝ ↦ -θ) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0 : ℝ)
  have hpow : (fun θ : ℝ ↦ (-θ) ^ 5) =O[𝓝 0] (fun θ : ℝ ↦ θ ^ 5) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun θ ↦ by simp)
  have hexp2 : (fun θ ↦
      Real.exp (-θ) - ∑ i ∈ Finset.range 6, (-θ) ^ i / (Nat.factorial i : ℝ)) =o[𝓝 0]
      (fun θ ↦ θ ^ 5) := (hexp1.comp_tendsto ht).trans_isBigO hpow
  refine ((hexp1.sub hexp2).const_mul_left (-(a / 2))).congr_left fun θ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial]; rw [Real.sinh_eq]; ring

/-! ### 3. Harmonic Approximation and `m = 1/2` Isochronism (`Eqs. (2.5)–(2.6)`) -/

/-- Harmonic elliptic pendulum trajectory `θ(t) = A sin(√a (t + t₀))` (`Eq. (2.5)`). -/
@[expose] noncomputable def ellipticHarmonicSol (A a t₀ t : ℝ) : ℝ :=
  A * Real.sin (√a * (t + t₀))

@[simp]
theorem ellipticHarmonicSol_apply (A a t₀ t : ℝ) :
    ellipticHarmonicSol A a t₀ t = A * Real.sin (√a * (t + t₀)) := rfl

/-- `ellipticHarmonicSol A a t₀` satisfies `θ_{tt} = -a θ` for `0 ≤ a` (`Eq. (2.5)`). -/
theorem ellipticHarmonicSol_ode (A t₀ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    HasSecondDerivOn (ellipticHarmonicSol A a t₀)
      (fun t ↦ -a * ellipticHarmonicSol A a t₀ t) univ := by
  rw [hasSecondDerivOn_iff]
  refine ⟨fun t ↦ A * √a * Real.cos (√a * (t + t₀)), fun t _ ↦ ?_⟩
  have harg : HasDerivAt (fun s : ℝ ↦ √a * (s + t₀)) (√a) t := by
    simpa using ((hasDerivAt_id t).add_const t₀).const_mul (√a)
  have hsin := (Real.hasDerivAt_sin (√a * (t + t₀))).comp t harg
  have hcos := (Real.hasDerivAt_cos (√a * (t + t₀))).comp t harg
  have h1 : HasDerivAt (ellipticHarmonicSol A a t₀) (A * √a * Real.cos (√a * (t + t₀))) t := by
    change HasDerivAt (fun y ↦ A * (Real.sin ∘ fun s ↦ √a * (s + t₀)) y) _ t
    exact (hsin.const_mul A).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ A * √a * Real.cos (√a * (s + t₀)))
      (-a * ellipticHarmonicSol A a t₀ t) t := by
    change HasDerivAt (fun y ↦ A * √a * (Real.cos ∘ fun s ↦ √a * (s + t₀)) y) _ t
    refine (hcos.const_mul (A * √a)).congr_deriv ?_
    calc A * √a * (-Real.sin (√a * (t + t₀)) * √a)
        = -(√a ^ 2 * (A * Real.sin (√a * (t + t₀)))) := by ring
      _ = -a * ellipticHarmonicSol A a t₀ t := by
        rw [Real.sq_sqrt ha, ellipticHarmonicSol_apply]; ring
  exact ⟨h1, h2⟩

/-- Amplitude-independent period `T = 2 π / √a` of `ellipticHarmonicSol A a t₀` (`Eq. (2.6)`). -/
theorem ellipticHarmonicSol_periodic (A t₀ : ℝ) {a : ℝ} (ha : 0 < a) :
    Function.Periodic (ellipticHarmonicSol A a t₀) (2 * Real.pi / √a) := by
  intro t
  have hsq : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  simp only [ellipticHarmonicSol_apply]
  rw [show √a * (t + 2 * Real.pi / √a + t₀) = √a * (t + t₀) + 2 * Real.pi by
    field_simp [hsq]; ring, Real.sin_add_two_pi]

/-- At `m = 1/2`, the cubic anharmonicity coefficient `a (1 - 2m) / 6` vanishes identically. -/
theorem ellipticPendulum_cubic_coeff_half (a : ℝ) : a * (1 - 2 * (1 / 2 : ℝ)) / 6 = 0 := by ring

/-- At `m = 1/2`, the first anharmonic elliptic pendulum ODE reduces to `θ_{tt} = -a θ`. -/
theorem isCubicDuffingSol_m_half_iff (a : ℝ) (θ : ℝ → ℝ) (S : Set ℝ := univ) :
    IsCubicDuffingSol a (a * (1 - 2 * (1 / 2 : ℝ)) / 6) θ S ↔
      HasSecondDerivOn θ (fun t ↦ -a * θ t) S := by
  rw [isCubicDuffingSol_iff]
  simp only [ellipticPendulum_cubic_coeff_half, zero_mul, add_zero]

/-- For `m = 1/2`, `θ(t) = A sin(√a (t + t₀))` solves the first anharmonic elliptic pendulum
equation with amplitude-independent period `2 π / √a` (isochronous to `O(θ^3)`). -/
theorem ellipticHarmonicSol_m_half_ode (A t₀ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    IsCubicDuffingSol a (a * (1 - 2 * (1 / 2 : ℝ)) / 6) (ellipticHarmonicSol A a t₀) univ :=
  (isCubicDuffingSol_m_half_iff a _ univ).2 (ellipticHarmonicSol_ode A t₀ ha)

/-- At `m = 1/2`, the `θ^3` term in `Eq. (2.4)` vanishes
(`-a sn/dn = -a θ + a θ^5 / 40 + o(θ^5)`). -/
theorem ellipticPendulum_rhs_taylor_m_half (a : ℝ) :
    (fun θ ↦ -a * (jacSn θ (1 / 2) / jacDn θ (1 / 2)) - (-a * θ + a / 40 * θ ^ 5))
      =o[𝓝 0] (fun θ ↦ θ ^ 5) :=
  (ellipticPendulum_rhs_taylor_order_five a (m := 1 / 2) (by norm_num) (by norm_num)).congr_left
    fun θ ↦ by ring

/-- At `m = 1/2`, the elliptic pendulum force agrees with `-a θ` up to `o(θ^3)`. -/
theorem ellipticPendulum_rhs_taylor_m_half_cubic (a : ℝ) :
    (fun θ ↦ -a * (jacSn θ (1 / 2) / jacDn θ (1 / 2)) - (-a * θ)) =o[𝓝 0]
      (fun θ ↦ θ ^ 3) := by
  have h35 : (fun θ : ℝ ↦ θ ^ 5) =o[𝓝 0] (fun θ : ℝ ↦ θ ^ 3) := isLittleO_pow_pow (by norm_num)
  have hsum := ((ellipticPendulum_rhs_taylor_m_half a).trans h35).add
    (h35.const_mul_left (a / 40))
  refine hsum.congr_left fun θ ↦ by ring

/-! ### 4. First Anharmonic Regimes: `m < 1/2` (`Eqs. (2.7)–(2.10)`) and `m > 1/2` (`Eq. (2.11)`) -/

/-- Amplitude scaling for `Eq. (1.5)`: dividing a solution of `θ'' = -a θ + b θ^3` by `√c`
(`c > 0`) gives a solution of `θ'' = -a θ + (b c) θ^3`. -/
theorem isCubicDuffingSol_rescale_amp {a b c : ℝ} (hc : 0 < c) {θ₁ : ℝ → ℝ} {S : Set ℝ}
    (hθ₁ : IsCubicDuffingSol a b θ₁ S) :
    IsCubicDuffingSol a (b * c) (fun t ↦ θ₁ t / √c) S := by
  obtain ⟨f', hf'⟩ := hθ₁
  refine ⟨fun t ↦ f' t / √c, fun t ht ↦ ⟨(hf' t ht).1.div_const (√c), ?_⟩⟩
  convert (hf' t ht).2.div_const (√c) using 1
  field_simp [(Real.sqrt_pos.mpr hc).ne']; rw [Real.sq_sqrt hc.le]; ring

/-- Amplitude transfer from `Eq. (1.3)` to the `m < 1/2` elliptic pendulum `Eq. (2.7)`:
replacing `A` by `√(1 - 2m) A`. -/
theorem isCubicDuffingSol_elliptic_of_plane {a m : ℝ} (hm : m < 1 / 2) {θ₁ : ℝ → ℝ}
    {S : Set ℝ} (hθ₁ : IsCubicDuffingSol a (a / 6) θ₁ S) :
    IsCubicDuffingSol a (a * (1 - 2 * m) / 6) (fun t ↦ θ₁ t / √(1 - 2 * m)) S := by
  convert isCubicDuffingSol_rescale_amp (by linarith : 0 < 1 - 2 * m) hθ₁ using 2; ring

/-- Complex amplitude transfer from `Eq. (1.3)` to `Eq. (2.7)` for `m < 1/2`. -/
theorem isComplexCubicDuffingSol_elliptic_of_plane {a m : ℝ} (hm : m < 1 / 2) {θ₁ : ℝ → ℂ}
    {S : Set ℝ} (hθ₁ : IsComplexCubicDuffingSol a (a / 6) θ₁ S) :
    IsComplexCubicDuffingSol a (a * (1 - 2 * m) / 6) (fun t ↦ θ₁ t / (√(1 - 2 * m) : ℂ)) S := by
  obtain ⟨f', hf'⟩ := hθ₁
  have hc : 0 < 1 - 2 * m := by linarith
  have hsq : (√(1 - 2 * m) : ℂ) ^ 2 = ((1 - 2 * m : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hc.le
  have hne : (√(1 - 2 * m) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  refine ⟨fun t ↦ f' t / (√(1 - 2 * m) : ℂ), fun t ht ↦ ⟨(hf' t ht).1.div_const _, ?_⟩⟩
  convert (hf' t ht).2.div_const _ using 1
  field_simp [hne]; rw [hsq]; push_cast; ring

/-- Periodic kink solution `θ(t) = A √n sn(β t, n)` for `Eq. (2.7)` (`Eq. (2.8)`). -/
@[expose] noncomputable def ellipticAnharmonicSolI (A β n t : ℝ) : ℝ :=
  A * √n * jacSn (β * t) n

@[simp]
theorem ellipticAnharmonicSolI_apply (A β n t : ℝ) :
    ellipticAnharmonicSolI A β n t = A * √n * jacSn (β * t) n := rfl

/-- `ellipticAnharmonicSolI A β n` solves `Eq. (2.7)` (`m < 1/2`) when `a = (1 + n) β^2` and
`(1 - 2 m) A^2 = 12 / (1 + n)` (`Eqs. (2.8)–(2.9)`). -/
theorem ellipticAnharmonicSolI_ode {A β n a m : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (ha : a = (1 + n) * β ^ 2) (hA : (1 - 2 * m) * A ^ 2 = 12 / (1 + n)) :
    IsCubicDuffingSol a (a * (1 - 2 * m) / 6) (ellipticAnharmonicSolI A β n) univ := by
  rw [isCubicDuffingSol_iff, hasSecondDerivOn_iff]
  refine ⟨fun t ↦ A * √n * (β * jacCn (β * t) n * jacDn (β * t) n), fun t _ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hasSecondDerivAt_jacSn_scaled hn0 hn1 β t
  refine ⟨h1.const_mul (A * √n), ?_⟩
  convert h2.const_mul (A * √n) using 1
  have hsqrt : √n ^ 3 = n * √n := by rw [show √n ^ 3 = √n ^ 2 * √n by ring, Real.sq_sqrt hn0]
  have hcoeff : a * (1 - 2 * m) / 6 * A ^ 2 = 2 * β ^ 2 := by
    calc a * (1 - 2 * m) / 6 * A ^ 2 = (1 + n) * ((1 - 2 * m) * A ^ 2) * β ^ 2 / 6 := by
          rw [ha]; ring
      _ = 12 * β ^ 2 / 6 := by rw [hA]; field_simp [(by linarith : (1 + n : ℝ) ≠ 0)]
      _ = 2 * β ^ 2 := by ring
  simp only [ellipticAnharmonicSolI_apply]
  calc -a * (A * √n * jacSn (β * t) n) +
        a * (1 - 2 * m) / 6 * (A * √n * jacSn (β * t) n) ^ 3
      = -(1 + n) * β ^ 2 * A * √n * jacSn (β * t) n +
          (a * (1 - 2 * m) / 6 * A ^ 2) * A * √n ^ 3 * jacSn (β * t) n ^ 3 := by rw [ha]; ring
    _ = A * √n * (β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3)) := by
          rw [hcoeff, hsqrt]; ring

/-- `Eq. (2.9)` in unsquared form `A √(1 - 2m) = 2 √3 / √(1 + n)`. -/
theorem ellipticAnharmonicSolI_ode_eq29 {A β n a m : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (hm : m < 1 / 2) (ha : a = (1 + n) * β ^ 2)
    (hA : A * √(1 - 2 * m) = 2 * √3 / √(1 + n)) :
    IsCubicDuffingSol a (a * (1 - 2 * m) / 6) (ellipticAnharmonicSolI A β n) univ := by
  have hsq : (1 - 2 * m) * A ^ 2 = 12 / (1 + n) := by
    calc (1 - 2 * m) * A ^ 2 = (A * √(1 - 2 * m)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      _ = 4 * √3 ^ 2 / √(1 + n) ^ 2 := by rw [hA]; ring
      _ = 12 / (1 + n) := by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]; ring
  exact ellipticAnharmonicSolI_ode hn0 hn1 ha hsq

/-- Time period `T(n) = 4 K(n) √(12 / (a (1 - 2 m) A^2))` of `ellipticAnharmonicSolI`
(`Eq. (2.10)`). -/
theorem ellipticAnharmonicSolI_periodic {A β n a m : ℝ} (hβ0 : 0 < β) (hn0 : 0 ≤ n) (hn1 : n < 1)
    (ha : a = (1 + n) * β ^ 2) (hA : (1 - 2 * m) * A ^ 2 = 12 / (1 + n)) :
    Function.Periodic (ellipticAnharmonicSolI A β n)
      (4 * ellipticKM n * √(12 / (a * (1 - 2 * m) * A ^ 2))) := by
  have hrel : a * (1 - 2 * m) * A ^ 2 = 12 * β ^ 2 := by
    calc a * (1 - 2 * m) * A ^ 2 = (1 + n) * ((1 - 2 * m) * A ^ 2) * β ^ 2 := by rw [ha]; ring
      _ = 12 * β ^ 2 := by rw [hA]; field_simp [(by linarith : (1 + n : ℝ) ≠ 0)]
  have hβT : β * (4 * ellipticKM n * √(12 / (a * (1 - 2 * m) * A ^ 2))) = 4 * ellipticKM n := by
    rw [hrel, show 12 / (12 * β ^ 2) = (1 / β) ^ 2 by field_simp [hβ0.ne'],
      Real.sqrt_sq (by positivity)]
    field_simp [hβ0.ne']
  intro t; simp only [ellipticAnharmonicSolI_apply]; rw [mul_add, hβT]
  exact congrArg (A * √n * ·) (jacSn_periodic hn0 hn1 (β * t))

/-- Amplitude scaling for `Eq. (B2)`: dividing a solution of `θ'' = -a θ - b θ^3` by `√c`
(`c > 0`) gives a solution of `θ'' = -a θ - (b c) θ^3`. -/
theorem isDefocusingCubicSol_rescale_amp {a b c : ℝ} (hc : 0 < c) {θ₁ : ℝ → ℝ} {S : Set ℝ}
    (hθ₁ : IsDefocusingCubicSol a b θ₁ S) :
    IsDefocusingCubicSol a (b * c) (fun t ↦ θ₁ t / √c) S := by
  obtain ⟨f', hf'⟩ := hθ₁
  refine ⟨fun t ↦ f' t / √c, fun t ht ↦ ⟨(hf' t ht).1.div_const (√c), ?_⟩⟩
  convert (hf' t ht).2.div_const (√c) using 1
  field_simp [(Real.sqrt_pos.mpr hc).ne']; rw [Real.sq_sqrt hc.le]; ring

/-- Amplitude transfer from `Eq. (B1)` to the `m > 1/2` elliptic pendulum `Eq. (2.11)`:
replacing `A` by `√(2m - 1) A`. -/
theorem isDefocusingCubicSol_elliptic_of_hyperbolic {a m : ℝ} (hm : 1 / 2 < m) {θ₁ : ℝ → ℝ}
    {S : Set ℝ} (hθ₁ : IsDefocusingCubicSol a (a / 6) θ₁ S) :
    IsDefocusingCubicSol a (a * (2 * m - 1) / 6) (fun t ↦ θ₁ t / √(2 * m - 1)) S := by
  convert isDefocusingCubicSol_rescale_amp (by linarith : 0 < 2 * m - 1) hθ₁ using 2; ring

/-- Complex amplitude transfer from `Eq. (B1)` to `Eq. (2.11)` for `m > 1/2`. -/
theorem isComplexDefocusingCubicSol_elliptic_of_hyperbolic {a m : ℝ} (hm : 1 / 2 < m)
    {θ₁ : ℝ → ℂ} {S : Set ℝ} (hθ₁ : IsComplexDefocusingCubicSol a (a / 6) θ₁ S) :
    IsComplexDefocusingCubicSol a (a * (2 * m - 1) / 6)
      (fun t ↦ θ₁ t / (√(2 * m - 1) : ℂ)) S := by
  obtain ⟨f', hf'⟩ := hθ₁
  have hc : 0 < 2 * m - 1 := by linarith
  have hsq : (√(2 * m - 1) : ℂ) ^ 2 = ((2 * m - 1 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hc.le
  have hne : (√(2 * m - 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  refine ⟨fun t ↦ f' t / (√(2 * m - 1) : ℂ), fun t ht ↦ ⟨(hf' t ht).1.div_const _, ?_⟩⟩
  convert (hf' t ht).2.div_const _ using 1
  field_simp [hne]; rw [hsq]; push_cast; ring

/-- Periodic `cn` pulse solution `θ(t) = A √n cn(β t, n)` for `Eq. (2.11)` (`m > 1/2`),
transferred from Appendix B Solution I (`Eq. (B3)`). -/
@[expose] noncomputable def ellipticHyperbolicSolI (A β n t : ℝ) : ℝ :=
  A * √n * jacCn (β * t) n

@[simp]
theorem ellipticHyperbolicSolI_apply (A β n t : ℝ) :
    ellipticHyperbolicSolI A β n t = A * √n * jacCn (β * t) n := rfl

/-- `ellipticHyperbolicSolI A β n` solves `Eq. (2.11)` (`m > 1/2`) when `0 ≤ n < 1/2`,
`a = (1 - 2 n) β^2`, and `(2 m - 1) A^2 = 12 / (1 - 2 n)`. -/
theorem ellipticHyperbolicSolI_ode {A β n a m : ℝ} (hn0 : 0 ≤ n) (hn2 : n < 1 / 2)
    (ha : a = (1 - 2 * n) * β ^ 2) (hA : (2 * m - 1) * A ^ 2 = 12 / (1 - 2 * n)) :
    IsDefocusingCubicSol a (a * (2 * m - 1) / 6) (ellipticHyperbolicSolI A β n) univ := by
  rw [isDefocusingCubicSol_iff, hasSecondDerivOn_iff]
  refine ⟨fun t ↦ A * √n * (-β * jacSn (β * t) n * jacDn (β * t) n), fun t _ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hasSecondDerivAt_jacCn_scaled hn0 (by linarith : n < 1) β t
  refine ⟨h1.const_mul (A * √n), ?_⟩
  convert h2.const_mul (A * √n) using 1
  have hsqrt : √n ^ 3 = n * √n := by rw [show √n ^ 3 = √n ^ 2 * √n by ring, Real.sq_sqrt hn0]
  have hcoeff : a * (2 * m - 1) / 6 * A ^ 2 = 2 * β ^ 2 := by
    calc a * (2 * m - 1) / 6 * A ^ 2 = (1 - 2 * n) * ((2 * m - 1) * A ^ 2) * β ^ 2 / 6 := by
          rw [ha]; ring
      _ = 12 * β ^ 2 / 6 := by rw [hA]; field_simp [(by linarith : (1 - 2 * n : ℝ) ≠ 0)]
      _ = 2 * β ^ 2 := by ring
  simp only [ellipticHyperbolicSolI_apply]
  calc -a * (A * √n * jacCn (β * t) n) -
        a * (2 * m - 1) / 6 * (A * √n * jacCn (β * t) n) ^ 3
      = (2 * n - 1) * β ^ 2 * A * √n * jacCn (β * t) n -
          (a * (2 * m - 1) / 6 * A ^ 2) * A * √n ^ 3 * jacCn (β * t) n ^ 3 := by rw [ha]; ring
    _ = A * √n * (β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3)) := by
          rw [hcoeff, hsqrt]; ring

/-- Time period `T(n) = 4 K(n) √(12 / (a (2 m - 1) A^2))` of `ellipticHyperbolicSolI`. -/
theorem ellipticHyperbolicSolI_periodic {A β n a m : ℝ} (hβ0 : 0 < β) (hn0 : 0 ≤ n)
    (hn2 : n < 1 / 2) (ha : a = (1 - 2 * n) * β ^ 2)
    (hA : (2 * m - 1) * A ^ 2 = 12 / (1 - 2 * n)) :
    Function.Periodic (ellipticHyperbolicSolI A β n)
      (4 * ellipticKM n * √(12 / (a * (2 * m - 1) * A ^ 2))) := by
  have hrel : a * (2 * m - 1) * A ^ 2 = 12 * β ^ 2 := by
    calc a * (2 * m - 1) * A ^ 2 = (1 - 2 * n) * ((2 * m - 1) * A ^ 2) * β ^ 2 := by rw [ha]; ring
      _ = 12 * β ^ 2 := by rw [hA]; field_simp [(by linarith : (1 - 2 * n : ℝ) ≠ 0)]
  have hβT : β * (4 * ellipticKM n * √(12 / (a * (2 * m - 1) * A ^ 2))) = 4 * ellipticKM n := by
    rw [hrel, show 12 / (12 * β ^ 2) = (1 / β) ^ 2 by field_simp [hβ0.ne'],
      Real.sqrt_sq (by positivity)]
    field_simp [hβ0.ne']
  intro t; simp only [ellipticHyperbolicSolI_apply]; rw [mul_add, hβT]
  exact congrArg (A * √n * ·) (jacCn_periodic hn0 (by linarith) (β * t))

/-! ### 5. Appendix A: Quintic Consistency and Solution I (`Eqs. (A1)–(A7)`) -/

/-- Small-`θ` Taylor expansion of `-a sin(θ)` to `O(θ^5)` (`Eq. (A1)`). -/
theorem neg_mul_sin_taylor_order_five (a : ℝ) :
    (fun θ ↦ -a * Real.sin θ - (-a * θ + a / 6 * θ ^ 3 - a / 120 * θ ^ 5)) =o[𝓝 0]
      (fun θ ↦ θ ^ 5) :=
  (ellipticPendulum_rhs_taylor_order_five a (m := 0) le_rfl zero_lt_one).congr_left fun θ ↦ by
    rw [jacSn_zero_param, jacDn_zero_param, div_one]; ring

/-- Consistency `Eq. (A3)`: `b = a / 6` and `d = a / 120` imply `b^2 / (a d) = 10 / 3`. -/
theorem quinticPendulum_coeff_relations {a b d : ℝ} (ha : a ≠ 0) (hb : b = a / 6)
    (hd : d = a / 120) : b ^ 2 / (a * d) = 10 / 3 := by
  rw [hb, hd]; field_simp [ha]; norm_num

/-- Positivity of `b` and `d` in `Eq. (A2)` when `0 < a`, `b = a / 6`, and `d = a / 120`. -/
theorem quinticPendulum_coeffs_pos {a b d : ℝ} (ha : 0 < a) (hb : b = a / 6) (hd : d = a / 120) :
    0 < b ∧ 0 < d := by rw [hb, hd]; exact ⟨by linarith, by linarith⟩

/-- Appendix A Solution I: `θ(t) = A √((1 - dn(β t, n)) / (D + dn(β t, n)))` (`Eq. (A4)`). -/
@[expose] noncomputable def secondAnharmonicSolI (A D β n t : ℝ) : ℝ :=
  A * √((1 - jacDn (β * t) n) / (D + jacDn (β * t) n))

@[simp]
theorem secondAnharmonicSolI_apply (A D β n t : ℝ) :
    secondAnharmonicSolI A D β n t =
      A * √((1 - jacDn (β * t) n) / (D + jacDn (β * t) n)) := rfl

/-- Squared formula `θ(t)^2 = A^2 (1 - dn(β t, n)) / (D + dn(β t, n))` for Solution I. -/
theorem secondAnharmonicSolI_sq {A D β n : ℝ} (hD : 0 < D) (hn0 : 0 ≤ n) (hn1 : n < 1) (t : ℝ) :
    secondAnharmonicSolI A D β n t ^ 2 =
      A ^ 2 * ((1 - jacDn (β * t) n) / (D + jacDn (β * t) n)) := by
  have hnonneg : 0 ≤ (1 - jacDn (β * t) n) / (D + jacDn (β * t) n) :=
    div_nonneg (sub_nonneg.mpr (jacDn_le_one (β * t) n)) (by linarith [jacDn_pos hn0 hn1 (β * t)])
  simp only [secondAnharmonicSolI_apply, mul_pow, Real.sq_sqrt hnonneg]

/-- Openness of `{t | jacDn (β * t) n < 1}` for `secondAnharmonicSolI`. -/
theorem secondAnharmonicSolI_locus_isOpen (β n : ℝ) :
    IsOpen {t : ℝ | jacDn (β * t) n < 1} :=
  isOpen_lt ((continuous_jacDn n).comp (continuous_const.mul continuous_id)) continuous_const

/-- Nonemptiness of `{t | jacDn (β * t) n < 1}` for `0 < n < 1` and `β ≠ 0`. -/
theorem secondAnharmonicSolI_locus_nonempty {β n : ℝ} (hβ : β ≠ 0) (hn0 : 0 < n) (hn1 : n < 1) :
    (ellipticKM n / β) ∈ {t : ℝ | jacDn (β * t) n < 1} := by
  change jacDn (β * (ellipticKM n / β)) n < 1
  rw [mul_div_cancel₀ _ hβ, jacDn_ellipticKM_eval hn0.le hn1]
  exact Real.sqrt_lt' (by norm_num) |>.2 (by linarith)

private theorem secondAnharmonicSolI_hpoly {A D β n a b d : ℝ} (hD : 0 < D) (hn0 : 0 ≤ n)
    (hn1 : n < 1) (ha : 4 * (D + 1) * a = ((4 + n) * D + 4 - 5 * n) * β ^ 2)
    (hb : (D + 1) * b * A ^ 2 = (D * (2 * D - n) - 2 * (1 - n)) * β ^ 2)
    (hd : (D + 1) * d * A ^ 4 = (3 / 4) * (D - 1) * (D ^ 2 - (1 - n)) * β ^ 2) (t : ℝ) :
    let x := jacDn (β * t) n; let P := 1 - x; let Q := D + x
    (D + 1) * (-2 * P * Q * (β ^ 2 * ((2 - n) * x - 2 * x ^ 3)) +
        (3 - D - 4 * x) * (-n * β * jacSn (β * t) n * jacCn (β * t) n) ^ 2) =
      4 * P ^ 2 * (-a * Q ^ 2 + b * A ^ 2 * P * Q - d * A ^ 4 * P ^ 2) := by
  intro x P Q
  have hmsc : (n * jacSn (β * t) n * jacCn (β * t) n) ^ 2 = (1 - x ^ 2) * (x ^ 2 - (1 - n)) := by
    have hns2 : n * jacSn (β * t) n ^ 2 = 1 - x ^ 2 := by linarith [jacDn_sq hn0 hn1.le (β * t)]
    have hnc2 : n * jacCn (β * t) n ^ 2 = x ^ 2 - (1 - n) := by
      have : n * (jacSn (β * t) n ^ 2 + jacCn (β * t) n ^ 2) = n := by
        rw [jacSn_sq_add_jacCn_sq (β * t) n, mul_one]
      linarith
    calc (n * jacSn (β * t) n * jacCn (β * t) n) ^ 2
        = (n * jacSn (β * t) n ^ 2) * (n * jacCn (β * t) n ^ 2) := by ring
      _ = (1 - x ^ 2) * (x ^ 2 - (1 - n)) := by rw [hns2, hnc2]
  rw [show (-n * β * jacSn (β * t) n * jacCn (β * t) n) ^ 2 =
      β ^ 2 * (n * jacSn (β * t) n * jacCn (β * t) n) ^ 2 by ring, hmsc]
  have ha' : a * (D + 1) = ((4 + n) * D + 4 - 5 * n) * β ^ 2 / 4 := by linarith
  have hb' : b * A ^ 2 * (D + 1) = (D * (2 * D - n) - 2 * (1 - n)) * β ^ 2 := by linarith
  have hd' : d * A ^ 4 * (D + 1) = (3 / 4) * (D - 1) * (D ^ 2 - (1 - n)) * β ^ 2 := by linarith
  apply mul_left_cancel₀ (by linarith : D + 1 ≠ 0)
  calc (D + 1) * ((D + 1) * (-2 * P * Q * (β ^ 2 * ((2 - n) * x - 2 * x ^ 3)) +
        (3 - D - 4 * x) * (β ^ 2 * ((1 - x ^ 2) * (x ^ 2 - (1 - n))))))
      = 4 * P ^ 2 * (-(a * (D + 1)) * Q ^ 2 + (b * A ^ 2 * (D + 1)) * P * Q -
          (d * A ^ 4 * (D + 1)) * P ^ 2) := by rw [ha', hb', hd']; dsimp only [P, Q]; ring
    _ = (D + 1) * (4 * P ^ 2 * (-a * Q ^ 2 + b * A ^ 2 * P * Q - d * A ^ 4 * P ^ 2)) := by ring

/-- Global (`univ`) differential identity for `u(t) = (1 - dn(β t, n)) / (D + dn(β t, n))`:
`2 u u'' - (u')^2 = 4 u^2 (-a + b A^2 u - d A^4 u^2)` under the exact Solution I relations. -/
theorem secondAnharmonicSolI_squared_ode {A D β n a b d : ℝ} (hD : 0 < D) (hn0 : 0 ≤ n)
    (hn1 : n < 1) (ha : 4 * (D + 1) * a = ((4 + n) * D + 4 - 5 * n) * β ^ 2)
    (hb : (D + 1) * b * A ^ 2 = (D * (2 * D - n) - 2 * (1 - n)) * β ^ 2)
    (hd : (D + 1) * d * A ^ 4 = (3 / 4) * (D - 1) * (D ^ 2 - (1 - n)) * β ^ 2) :
    let u : ℝ → ℝ := fun t ↦ (1 - jacDn (β * t) n) / (D + jacDn (β * t) n)
    ∃ u' u'' : ℝ → ℝ, ∀ t : ℝ, HasDerivAt u (u' t) t ∧ HasDerivAt u' (u'' t) t ∧
      2 * u t * u'' t - u' t ^ 2 = 4 * u t ^ 2 * (-a + b * A ^ 2 * u t - d * A ^ 4 * u t ^ 2) := by
  intro u
  refine ⟨fun t ↦ -(D + 1) * (-n * β * jacSn (β * t) n * jacCn (β * t) n) /
      (D + jacDn (β * t) n) ^ 2,
    fun t ↦ -(D + 1) * (β ^ 2 * ((2 - n) * jacDn (β * t) n - 2 * jacDn (β * t) n ^ 3) *
      (D + jacDn (β * t) n) - 2 * (-n * β * jacSn (β * t) n * jacCn (β * t) n) ^ 2) /
      (D + jacDn (β * t) n) ^ 3, fun t ↦ ?_⟩
  have hQpos : 0 < D + jacDn (β * t) n := by linarith [jacDn_pos hn0 hn1 (β * t)]
  obtain ⟨hx1, hx2⟩ := hasSecondDerivAt_jacDn_scaled hn0 hn1 β t
  obtain ⟨hu1, hu2⟩ := hasSecondDerivAt_one_sub_div_add
    (fun s ↦ jacDn (β * s) n) (fun s ↦ -n * β * jacSn (β * s) n * jacCn (β * s) n)
    (fun s ↦ β ^ 2 * ((2 - n) * jacDn (β * s) n - 2 * jacDn (β * s) n ^ 3)) hx1 hx2 hQpos.ne'
  refine ⟨hu1, hu2, ?_⟩
  have hpoly := secondAnharmonicSolI_hpoly hD hn0 hn1 ha hb hd t
  have hQne : D + jacDn (β * t) n ≠ 0 := hQpos.ne'
  dsimp only [u]; field_simp [hQne]; linear_combination hpoly

/-- Sharp repaired `Eq. (A5)` ODE theorem for Solution I (`Eq. (A4)`) on
`{t | jacDn (β * t) n < 1}`. -/
theorem secondAnharmonicSolI_ode {A D β n a b d : ℝ} (hD : 0 < D) (hn0 : 0 ≤ n) (hn1 : n < 1)
    (ha : 4 * (D + 1) * a = ((4 + n) * D + 4 - 5 * n) * β ^ 2)
    (hb : (D + 1) * b * A ^ 2 = (D * (2 * D - n) - 2 * (1 - n)) * β ^ 2)
    (hd : (D + 1) * d * A ^ 4 = (3 / 4) * (D - 1) * (D ^ 2 - (1 - n)) * β ^ 2) :
    IsQuinticDuffingSol a b d (secondAnharmonicSolI A D β n) {t | jacDn (β * t) n < 1} := by
  rw [isQuinticDuffingSol_iff, hasSecondDerivOn_iff]
  refine ⟨fun t ↦ A * ((-(D + 1) * (-n * β * jacSn (β * t) n * jacCn (β * t) n) /
      (D + jacDn (β * t) n) ^ 2) / (2 * √((1 - jacDn (β * t) n) / (D + jacDn (β * t) n)))),
    fun t ht ↦ ?_⟩
  have hQpos : 0 < D + jacDn (β * t) n := by linarith [jacDn_pos hn0 hn1 (β * t)]
  obtain ⟨hx1, hx2⟩ := hasSecondDerivAt_jacDn_scaled hn0 hn1 β t
  obtain ⟨hw1, hw2⟩ := hasSecondDerivAt_sqrt_one_sub_div_add
    (fun s ↦ jacDn (β * s) n) (fun s ↦ -n * β * jacSn (β * s) n * jacCn (β * s) n)
    (fun s ↦ β ^ 2 * ((2 - n) * jacDn (β * s) n - 2 * jacDn (β * s) n ^ 3)) hx1 hx2 ht hQpos
  refine ⟨hw1, ?_⟩
  convert hw2 using 1
  exact (quintic_duffing_cancel_sqrt (sub_pos.mpr ht) hQpos
    (secondAnharmonicSolI_hpoly hD hn0 hn1 ha hb hd t)).symm

/-- Periodicity of `secondAnharmonicSolI`: `T = 2 K(n) / β` for `β > 0` and `0 ≤ n < 1`. -/
theorem secondAnharmonicSolI_periodic {A D β n : ℝ} (hβ0 : 0 < β) (hn0 : 0 ≤ n) (hn1 : n < 1) :
    Function.Periodic (secondAnharmonicSolI A D β n) (2 * ellipticKM n / β) := by
  intro t; simp only [secondAnharmonicSolI_apply]; rw [mul_add, mul_div_cancel₀ _ hβ0.ne']
  exact congrArg (fun z ↦ A * √((1 - z) / (D + z))) (jacDn_periodic hn0 hn1 (β * t))

/-- Under the repaired Solution I relations, `b^2 / (a d) = 10 / 3` is equivalent to
`8 (2 D^2 - D n - 2 (1 - n))^2 = 5 ((4 + n) D + 4 - 5 n) (D - 1) (D^2 - (1 - n))`. -/
theorem secondAnharmonicSolI_quartic_iff {A D β n a b d : ℝ} (hD : -1 < D) (hA : A ≠ 0)
    (hβ : β ≠ 0) (ha0 : a ≠ 0) (hd0 : d ≠ 0)
    (ha : 4 * (D + 1) * a = ((4 + n) * D + 4 - 5 * n) * β ^ 2)
    (hb : (D + 1) * b * A ^ 2 = (D * (2 * D - n) - 2 * (1 - n)) * β ^ 2)
    (hd : (D + 1) * d * A ^ 4 = (3 / 4) * (D - 1) * (D ^ 2 - (1 - n)) * β ^ 2) :
    b ^ 2 / (a * d) = 10 / 3 ↔
      8 * (2 * D ^ 2 - D * n - 2 * (1 - n)) ^ 2 =
        5 * ((4 + n) * D + 4 - 5 * n) * (D - 1) * (D ^ 2 - (1 - n)) := by
  rw [quartic_ratio_eq (by linarith) hA ha0 hd0 ha hb hd]
  have hfac : (3 / 8 : ℝ) * (β ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (pow_ne_zero 2 hβ))
  have hidL : 3 * ((D * (2 * D - n) - 2 * (1 - n)) * β ^ 2) ^ 2 =
      (3 / 8) * (β ^ 2) ^ 2 * (8 * (2 * D ^ 2 - D * n - 2 * (1 - n)) ^ 2) := by ring
  have hidR : 10 * (((4 + n) * D + 4 - 5 * n) * β ^ 2 / 4) *
      ((3 / 4) * (D - 1) * (D ^ 2 - (1 - n)) * β ^ 2) =
      (3 / 8) * (β ^ 2) ^ 2 * (5 * ((4 + n) * D + 4 - 5 * n) * (D - 1) * (D ^ 2 - (1 - n))) := by
    ring
  rw [hidL, hidR]; exact (mul_right_injective₀ hfac).eq_iff

/-- For every `D > 1` and `0 ≤ n ≤ 1`, the repaired Solution I quartic is strictly positive. -/
theorem secondAnharmonicSolI_quartic_pos {D n : ℝ} (hD : 1 < D) (hn0 : 0 ≤ n) (hn1 : n ≤ 1) :
    5 * ((4 + n) * D + 4 - 5 * n) * (D - 1) * (D ^ 2 - (1 - n)) <
      8 * (2 * D ^ 2 - D * n - 2 * (1 - n)) ^ 2 := by
  set x := D - 1; have hx : 0 < x := sub_pos.mpr hD
  have hid : 8 * (2 * D ^ 2 - D * n - 2 * (1 - n)) ^ 2 -
      5 * ((4 + n) * D + 4 - 5 * n) * (D - 1) * (D ^ 2 - (1 - n)) =
      8 * n ^ 2 + (24 * n + 4 * n ^ 2) * x + (48 - 12 * n + 3 * n ^ 2) * x ^ 2 +
        (48 - 22 * n) * x ^ 3 + (12 - 5 * n) * x ^ 4 := by rw [show D = 1 + x by ring]; ring
  have h2 : 0 < (48 - 12 * n + 3 * n ^ 2) * x ^ 2 :=
    mul_pos (by nlinarith [sq_nonneg n]) (pow_pos hx 2)
  have h01 : 0 ≤ 8 * n ^ 2 + (24 * n + 4 * n ^ 2) * x := by positivity
  have h3 : 0 ≤ (48 - 22 * n) * x ^ 3 := mul_nonneg (by linarith) (pow_nonneg hx.le 3)
  have h4 : 0 ≤ (12 - 5 * n) * x ^ 4 := mul_nonneg (by linarith) (pow_nonneg hx.le 4)
  linarith

/-- Non-existence of Solution I for `Eq. (A1)`: for all `D > 0`, `0 < n < 1`, `β ≠ 0`, `A ≠ 0`,
no `a, b, d > 0` satisfy both the exact Solution I ODE relations and `b^2 / (a d) = 10 / 3`. -/
theorem secondAnharmonicSolI_no_pendulum_constraint {A D β n a b d : ℝ}
    (hD : 0 < D) (hn0 : 0 < n) (hn1 : n < 1) (hA : A ≠ 0) (hβ : β ≠ 0)
    (ha0 : 0 < a) (hb0 : 0 < b) (hd0 : 0 < d)
    (ha : 4 * (D + 1) * a = ((4 + n) * D + 4 - 5 * n) * β ^ 2)
    (hb : (D + 1) * b * A ^ 2 = (D * (2 * D - n) - 2 * (1 - n)) * β ^ 2)
    (hd : (D + 1) * d * A ^ 4 = (3 / 4) * (D - 1) * (D ^ 2 - (1 - n)) * β ^ 2)
    (hcons : b ^ 2 / (a * d) = 10 / 3) : False := by
  have hD1 : 1 < D := by
    by_contra hle; have hDle : D ≤ 1 := le_of_not_gt hle
    have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
    have hb_pos : 0 < (D + 1) * b * A ^ 2 := by positivity
    have hb_rhs : 0 < D * (2 * D - n) - 2 * (1 - n) := by nlinarith
    have hDn : 0 < D * n := mul_pos hD hn0
    have hD2_pos : 0 < D ^ 2 - (1 - n) := by linarith
    have hd_pos : 0 < (D + 1) * d * A ^ 4 := by positivity
    have hd_rhs : 0 < (3 / 4 : ℝ) * (D - 1) * (D ^ 2 - (1 - n)) := by nlinarith
    have hD1_nonpos : (3 / 4 : ℝ) * (D - 1) * (D ^ 2 - (1 - n)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith))
        hD2_pos.le
    linarith
  have hq := (secondAnharmonicSolI_quartic_iff (by linarith) hA hβ ha0.ne' hd0.ne' ha hb hd).1 hcons
  have hpos := secondAnharmonicSolI_quartic_pos hD1 hn0.le hn1.le
  linarith

/-- Sharp repaired `Eq. (A7)` for Solution I (`factor 24`, not `6`). -/
theorem secondAnharmonicSolI_amplitude_repaired {A D β n a b : ℝ} (hβ : β ≠ 0)
    (hden : (4 + n) * D + 4 - 5 * n ≠ 0) (hba : b = a / 6)
    (ha : 4 * (D + 1) * a = ((4 + n) * D + 4 - 5 * n) * β ^ 2)
    (hb : (D + 1) * b * A ^ 2 = (D * (2 * D - n) - 2 * (1 - n)) * β ^ 2) :
    A ^ 2 = 24 * (2 * D ^ 2 - D * n - 2 * (1 - n)) / ((4 + n) * D + 4 - 5 * n) :=
  amplitude_repaired_aux hβ hden hba ha (by convert hb using 1; ring)

/-- Erratum counterexample for `Eq. (A5)`: at `D = 2`, `n = 3 / 4`, `β = 1`, `A = 1`, the paper's
parameters satisfy `Eq. (A5)` yet fail `IsQuinticDuffingSol` on `{t | jacDn t (3/4) < 1}`. -/
theorem secondAnharmonicSolI_paper_eqA5_erratum :
    let D : ℝ := 2; let n : ℝ := 3 / 4; let β : ℝ := 1; let A : ℝ := 1
    let a : ℝ := 39 / 4; let b : ℝ := 6; let d : ℝ := 51 / 16
    (D - 1) * a = ((4 + n) * D + 4 - 5 * n) * β ^ 2 ∧
      (D - 1) * b * A ^ 2 = (D * (2 * D - n) - 2 * (1 - n)) * β ^ 2 ∧
      (D - 1) * d * A ^ 4 = (3 / 4) * (D - 1) * (D ^ 2 + (1 - n)) * β ^ 2 ∧
      0 < a ∧ 0 < b ∧ 0 < d ∧
      ¬ IsQuinticDuffingSol a b d (secondAnharmonicSolI A D β n) {t | jacDn (β * t) n < 1} := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro hbad
  have htrue : IsQuinticDuffingSol (13 / 16) 2 (15 / 16) (secondAnharmonicSolI 1 2 1 (3 / 4))
      {t | jacDn (1 * t) (3 / 4) < 1} :=
    secondAnharmonicSolI_ode (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  set t₀ : ℝ := ellipticKM (3 / 4)
  have ht₀ : t₀ ∈ {t : ℝ | jacDn (1 * t) (3 / 4) < 1} := by
    simpa [t₀] using secondAnharmonicSolI_locus_nonempty (n := 3 / 4) one_ne_zero
      (by norm_num) (by norm_num)
  have hdn : jacDn (1 * t₀) (3 / 4) = 1 / 2 := by
    rw [one_mul, jacDn_ellipticKM_eval (by norm_num) (by norm_num),
      show (1 - (3 / 4 : ℝ)) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hθ2 : secondAnharmonicSolI 1 2 1 (3 / 4) t₀ ^ 2 = 1 / 5 := by
    rw [secondAnharmonicSolI_sq (by norm_num) (by norm_num) (by norm_num) t₀, hdn]; norm_num
  have hθpos : secondAnharmonicSolI 1 2 1 (3 / 4) t₀ ≠ 0 := by
    intro h0; rw [h0] at hθ2; norm_num at hθ2
  apply not_isQuinticDuffingSol_of_open (secondAnharmonicSolI_locus_isOpen 1 (3 / 4)) ht₀ hbad htrue
  rw [show (-(39 / 4 : ℝ) + 13 / 16) * secondAnharmonicSolI 1 2 1 (3 / 4) t₀ +
        ((6 : ℝ) - 2) * secondAnharmonicSolI 1 2 1 (3 / 4) t₀ ^ 3 -
        ((51 / 16 : ℝ) - 15 / 16) * secondAnharmonicSolI 1 2 1 (3 / 4) t₀ ^ 5 =
      secondAnharmonicSolI 1 2 1 (3 / 4) t₀ *
        (-(143 / 16 : ℝ) + 4 * secondAnharmonicSolI 1 2 1 (3 / 4) t₀ ^ 2 -
          (9 / 4 : ℝ) * (secondAnharmonicSolI 1 2 1 (3 / 4) t₀ ^ 2) ^ 2) by ring, hθ2]
  exact mul_ne_zero hθpos (by norm_num)

/-- Erratum counterexample for `Eq. (A6)` at `D = 2`, `n = (27 - √681) / 6` (yields `8 ≠ 0`). -/
theorem paper_eqA6_D2_erratum :
    let D : ℝ := 2; let n : ℝ := (27 - √681) / 6
    (12 - 5 * n) * D ^ 4 - 2 * n * D ^ 3 + (13 * n ^ 2 + 54 * n - 64) * D ^ 2 +
      62 * n * (1 - n) * D + (52 - 57 * n) * (1 - n) = 8 := by
  dsimp only
  have hquad : 3 * ((27 - √(681 : ℝ)) / 6) ^ 2 - 27 * ((27 - √(681 : ℝ)) / 6) + 4 = 0 := by
    calc 3 * ((27 - √(681 : ℝ)) / 6) ^ 2 - 27 * ((27 - √(681 : ℝ)) / 6) + 4
        = (√(681 : ℝ) ^ 2 - 681) / 12 := by ring
      _ = 0 := by rw [Real.sq_sqrt (by norm_num)]; ring
  linear_combination -5 * hquad

/-- Erratum counterexample for `Eq. (A7)` (`D = 2`, `n = 1 / 2`, `β = 1` violates `b = a / 6`). -/
theorem secondAnharmonicSolI_paper_eqA7_erratum :
    let D : ℝ := 2; let n : ℝ := 1 / 2; let β : ℝ := 1
    let A2 : ℝ := 6 * (2 * D ^ 2 - D * n - 2 * (1 - n)) / ((4 + n) * D + 4 - 5 * n)
    let a : ℝ := ((4 + n) * D + 4 - 5 * n) * β ^ 2 / (4 * (D + 1))
    let b : ℝ := (D * (2 * D - n) - 2 * (1 - n)) * β ^ 2 / ((D + 1) * A2)
    b ≠ a / 6 := by norm_num

/-! ### 6. Appendix A: Solution II (`Eqs. (A8)–(A11)`) -/

/-- Appendix A Solution II: `θ(t) = A √((1 - cn(β t, n)) / (D + cn(β t, n)))` (`Eq. (A8)`). -/
@[expose] noncomputable def secondAnharmonicSolII (A D β n t : ℝ) : ℝ :=
  A * √((1 - jacCn (β * t) n) / (D + jacCn (β * t) n))

@[simp]
theorem secondAnharmonicSolII_apply (A D β n t : ℝ) :
    secondAnharmonicSolII A D β n t =
      A * √((1 - jacCn (β * t) n) / (D + jacCn (β * t) n)) := rfl

/-- Squared formula `θ(t)^2 = A^2 (1 - cn(β t, n)) / (D + cn(β t, n))` for Solution II. -/
theorem secondAnharmonicSolII_sq {A D β n : ℝ} (hD : 1 < D) (t : ℝ) :
    secondAnharmonicSolII A D β n t ^ 2 =
      A ^ 2 * ((1 - jacCn (β * t) n) / (D + jacCn (β * t) n)) := by
  have hnonneg : 0 ≤ (1 - jacCn (β * t) n) / (D + jacCn (β * t) n) :=
    div_nonneg (sub_nonneg.mpr (jacCn_le_one (β * t) n)) (by linarith [neg_one_le_jacCn (β * t) n])
  simp only [secondAnharmonicSolII_apply, mul_pow, Real.sq_sqrt hnonneg]

/-- Openness of `{t | jacCn (β * t) n < 1}` for `secondAnharmonicSolII`. -/
theorem secondAnharmonicSolII_locus_isOpen (β n : ℝ) :
    IsOpen {t : ℝ | jacCn (β * t) n < 1} :=
  isOpen_lt ((continuous_jacCn n).comp (continuous_const.mul continuous_id)) continuous_const

/-- Nonemptiness of `{t | jacCn (β * t) n < 1}` for `0 ≤ n < 1` and `β ≠ 0`. -/
theorem secondAnharmonicSolII_locus_nonempty {β n : ℝ} (hβ : β ≠ 0) (hn0 : 0 ≤ n) (hn1 : n < 1) :
    (ellipticKM n / β) ∈ {t : ℝ | jacCn (β * t) n < 1} := by
  change jacCn (β * (ellipticKM n / β)) n < 1
  rw [mul_div_cancel₀ _ hβ, jacCn_ellipticKM_eval hn0 hn1]; norm_num

private theorem secondAnharmonicSolII_hpoly {A D β n a b d : ℝ} (hD : 1 < D) (hn0 : 0 ≤ n)
    (hn1 : n < 1) (ha : 4 * (D + 1) * a = ((4 * n + 1) * D + 4 * n - 5) * β ^ 2)
    (hb : (D + 1) * b * A ^ 2 = (D * (2 * n * D - 1) + 2 * (1 - n)) * β ^ 2)
    (hd : (D + 1) * d * A ^ 4 = (3 / 4) * (D - 1) * (n * D ^ 2 + (1 - n)) * β ^ 2) (t : ℝ) :
    let x := jacCn (β * t) n; let P := 1 - x; let Q := D + x
    (D + 1) * (-2 * P * Q * (β ^ 2 * ((2 * n - 1) * x - 2 * n * x ^ 3)) +
        (3 - D - 4 * x) * (-β * jacSn (β * t) n * jacDn (β * t) n) ^ 2) =
      4 * P ^ 2 * (-a * Q ^ 2 + b * A ^ 2 * P * Q - d * A ^ 4 * P ^ 2) := by
  intro x P Q
  have hsd2 : (jacSn (β * t) n * jacDn (β * t) n) ^ 2 = (1 - x ^ 2) * (1 - n + n * x ^ 2) := by
    have hs2 : jacSn (β * t) n ^ 2 = 1 - x ^ 2 := by linarith [jacSn_sq_add_jacCn_sq (β * t) n]
    have hd2 : jacDn (β * t) n ^ 2 = 1 - n + n * x ^ 2 := by
      rw [jacDn_sq hn0 hn1.le (β * t), hs2]; ring
    calc (jacSn (β * t) n * jacDn (β * t) n) ^ 2
        = jacSn (β * t) n ^ 2 * jacDn (β * t) n ^ 2 := by ring
      _ = (1 - x ^ 2) * (1 - n + n * x ^ 2) := by rw [hs2, hd2]
  rw [show (-β * jacSn (β * t) n * jacDn (β * t) n) ^ 2 =
      β ^ 2 * (jacSn (β * t) n * jacDn (β * t) n) ^ 2 by ring, hsd2]
  have ha' : a * (D + 1) = ((4 * n + 1) * D + 4 * n - 5) * β ^ 2 / 4 := by linarith
  have hb' : b * A ^ 2 * (D + 1) = (D * (2 * n * D - 1) + 2 * (1 - n)) * β ^ 2 := by linarith
  have hd' : d * A ^ 4 * (D + 1) = (3 / 4) * (D - 1) * (n * D ^ 2 + (1 - n)) * β ^ 2 := by linarith
  apply mul_left_cancel₀ (by linarith : D + 1 ≠ 0)
  calc (D + 1) * ((D + 1) * (-2 * P * Q * (β ^ 2 * ((2 * n - 1) * x - 2 * n * x ^ 3)) +
        (3 - D - 4 * x) * (β ^ 2 * ((1 - x ^ 2) * (1 - n + n * x ^ 2)))))
      = 4 * P ^ 2 * (-(a * (D + 1)) * Q ^ 2 + (b * A ^ 2 * (D + 1)) * P * Q -
          (d * A ^ 4 * (D + 1)) * P ^ 2) := by rw [ha', hb', hd']; dsimp only [P, Q]; ring
    _ = (D + 1) * (4 * P ^ 2 * (-a * Q ^ 2 + b * A ^ 2 * P * Q - d * A ^ 4 * P ^ 2)) := by ring

/-- Global (`univ`) differential identity for `u(t) = (1 - cn(β t, n)) / (D + cn(β t, n))`:
`2 u u'' - (u')^2 = 4 u^2 (-a + b A^2 u - d A^4 u^2)` under the exact Solution II relations. -/
theorem secondAnharmonicSolII_squared_ode {A D β n a b d : ℝ} (hD : 1 < D) (hn0 : 0 ≤ n)
    (hn1 : n < 1) (ha : 4 * (D + 1) * a = ((4 * n + 1) * D + 4 * n - 5) * β ^ 2)
    (hb : (D + 1) * b * A ^ 2 = (D * (2 * n * D - 1) + 2 * (1 - n)) * β ^ 2)
    (hd : (D + 1) * d * A ^ 4 = (3 / 4) * (D - 1) * (n * D ^ 2 + (1 - n)) * β ^ 2) :
    let u : ℝ → ℝ := fun t ↦ (1 - jacCn (β * t) n) / (D + jacCn (β * t) n)
    ∃ u' u'' : ℝ → ℝ, ∀ t : ℝ, HasDerivAt u (u' t) t ∧ HasDerivAt u' (u'' t) t ∧
      2 * u t * u'' t - u' t ^ 2 = 4 * u t ^ 2 * (-a + b * A ^ 2 * u t - d * A ^ 4 * u t ^ 2) := by
  intro u
  refine ⟨fun t ↦ -(D + 1) * (-β * jacSn (β * t) n * jacDn (β * t) n) /
      (D + jacCn (β * t) n) ^ 2,
    fun t ↦ -(D + 1) * (β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3) *
      (D + jacCn (β * t) n) - 2 * (-β * jacSn (β * t) n * jacDn (β * t) n) ^ 2) /
      (D + jacCn (β * t) n) ^ 3, fun t ↦ ?_⟩
  have hQpos : 0 < D + jacCn (β * t) n := by linarith [neg_one_le_jacCn (β * t) n]
  obtain ⟨hx1, hx2⟩ := hasSecondDerivAt_jacCn_scaled hn0 hn1 β t
  obtain ⟨hu1, hu2⟩ := hasSecondDerivAt_one_sub_div_add
    (fun s ↦ jacCn (β * s) n) (fun s ↦ -β * jacSn (β * s) n * jacDn (β * s) n)
    (fun s ↦ β ^ 2 * ((2 * n - 1) * jacCn (β * s) n - 2 * n * jacCn (β * s) n ^ 3))
    hx1 hx2 hQpos.ne'
  refine ⟨hu1, hu2, ?_⟩
  have hpoly := secondAnharmonicSolII_hpoly hD hn0 hn1 ha hb hd t
  have hQne : D + jacCn (β * t) n ≠ 0 := hQpos.ne'
  dsimp only [u]; field_simp [hQne]; linear_combination hpoly

/-- Sharp repaired `Eq. (A9)` ODE theorem for Solution II (`Eq. (A8)`) on
`{t | jacCn (β * t) n < 1}`. -/
theorem secondAnharmonicSolII_ode {A D β n a b d : ℝ} (hD : 1 < D) (hn0 : 0 ≤ n) (hn1 : n < 1)
    (ha : 4 * (D + 1) * a = ((4 * n + 1) * D + 4 * n - 5) * β ^ 2)
    (hb : (D + 1) * b * A ^ 2 = (D * (2 * n * D - 1) + 2 * (1 - n)) * β ^ 2)
    (hd : (D + 1) * d * A ^ 4 = (3 / 4) * (D - 1) * (n * D ^ 2 + (1 - n)) * β ^ 2) :
    IsQuinticDuffingSol a b d (secondAnharmonicSolII A D β n) {t | jacCn (β * t) n < 1} := by
  rw [isQuinticDuffingSol_iff, hasSecondDerivOn_iff]
  refine ⟨fun t ↦ A * ((-(D + 1) * (-β * jacSn (β * t) n * jacDn (β * t) n) /
      (D + jacCn (β * t) n) ^ 2) / (2 * √((1 - jacCn (β * t) n) / (D + jacCn (β * t) n)))),
    fun t ht ↦ ?_⟩
  have hQpos : 0 < D + jacCn (β * t) n := by linarith [neg_one_le_jacCn (β * t) n]
  obtain ⟨hx1, hx2⟩ := hasSecondDerivAt_jacCn_scaled hn0 hn1 β t
  obtain ⟨hw1, hw2⟩ := hasSecondDerivAt_sqrt_one_sub_div_add
    (fun s ↦ jacCn (β * s) n) (fun s ↦ -β * jacSn (β * s) n * jacDn (β * s) n)
    (fun s ↦ β ^ 2 * ((2 * n - 1) * jacCn (β * s) n - 2 * n * jacCn (β * s) n ^ 3))
    hx1 hx2 ht hQpos
  refine ⟨hw1, ?_⟩
  convert hw2 using 1
  exact (quintic_duffing_cancel_sqrt (sub_pos.mpr ht) hQpos
    (secondAnharmonicSolII_hpoly hD hn0 hn1 ha hb hd t)).symm

/-- Periodicity of `secondAnharmonicSolII`: `T = 4 K(n) / β` for `β > 0` and `0 ≤ n < 1`. -/
theorem secondAnharmonicSolII_periodic {A D β n : ℝ} (hβ0 : 0 < β) (hn0 : 0 ≤ n) (hn1 : n < 1) :
    Function.Periodic (secondAnharmonicSolII A D β n) (4 * ellipticKM n / β) := by
  intro t; simp only [secondAnharmonicSolII_apply]; rw [mul_add, mul_div_cancel₀ _ hβ0.ne']
  exact congrArg (fun z ↦ A * √((1 - z) / (D + z))) (jacCn_periodic hn0 hn1 (β * t))

/-- Sharp repaired `Eq. (A10)` quartic equivalence for Solution II (`(3 + 24 n - 24 n^2) D^2`). -/
theorem secondAnharmonicSolII_quartic_iff {A D β n a b d : ℝ} (hD : -1 < D) (hA : A ≠ 0)
    (hβ : β ≠ 0) (ha0 : a ≠ 0) (hd0 : d ≠ 0)
    (ha : 4 * (D + 1) * a = ((4 * n + 1) * D + 4 * n - 5) * β ^ 2)
    (hb : (D + 1) * b * A ^ 2 = (D * (2 * n * D - 1) + 2 * (1 - n)) * β ^ 2)
    (hd : (D + 1) * d * A ^ 4 = (3 / 4) * (D - 1) * (n * D ^ 2 + (1 - n)) * β ^ 2) :
    b ^ 2 / (a * d) = 10 / 3 ↔
      (12 * n ^ 2 - 5 * n) * D ^ 4 - 2 * n * D ^ 3 + (3 + 24 * n - 24 * n ^ 2) * D ^ 2 -
        2 * (1 - n) * D + (7 - 12 * n) * (1 - n) = 0 := by
  rw [quartic_ratio_eq (by linarith) hA ha0 hd0 ha hb hd]
  have hid : 3 * ((D * (2 * n * D - 1) + 2 * (1 - n)) * β ^ 2) ^ 2 -
      10 * (((4 * n + 1) * D + 4 * n - 5) * β ^ 2 / 4) *
        ((3 / 4) * (D - 1) * (n * D ^ 2 + (1 - n)) * β ^ 2) =
      (3 / 8) * (β ^ 2) ^ 2 *
        ((12 * n ^ 2 - 5 * n) * D ^ 4 - 2 * n * D ^ 3 + (3 + 24 * n - 24 * n ^ 2) * D ^ 2 -
          2 * (1 - n) * D + (7 - 12 * n) * (1 - n)) := by ring
  have hfac : (3 / 8 : ℝ) * (β ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (pow_ne_zero 2 hβ))
  rw [← sub_eq_zero, hid, mul_eq_zero]; simp [hfac]

/-- Sharp repaired `Eq. (A11)` for Solution II (`24` in numerator, `(4 n + 1) D` in denominator). -/
theorem secondAnharmonicSolII_amplitude_repaired {A D β n a b : ℝ} (hβ : β ≠ 0)
    (hden : (4 * n + 1) * D + 4 * n - 5 ≠ 0) (hba : b = a / 6)
    (ha : 4 * (D + 1) * a = ((4 * n + 1) * D + 4 * n - 5) * β ^ 2)
    (hb : (D + 1) * b * A ^ 2 = (D * (2 * n * D - 1) + 2 * (1 - n)) * β ^ 2) :
    A ^ 2 = 24 * (2 * n * D ^ 2 - D + 2 * (1 - n)) / ((4 * n + 1) * D + 4 * n - 5) :=
  amplitude_repaired_aux hβ hden hba ha (by convert hb using 1; ring)

/-- Rigorous non-existence of Solution II for `1 < D ≤ 3`: the repaired `Eq. (A10)` quartic
is strictly positive for every `1 < D ≤ 3` and every `n : ℝ`. -/
theorem secondAnharmonicSolII_no_root_of_D_le_three {D : ℝ} (hD1 : 1 < D) (hD3 : D ≤ 3)
    (n : ℝ) :
    0 < (12 * n ^ 2 - 5 * n) * D ^ 4 - 2 * n * D ^ 3 + (3 + 24 * n - 24 * n ^ 2) * D ^ 2 -
      2 * (1 - n) * D + (7 - 12 * n) * (1 - n) := by
  set x := D - 1; have hx0 : 0 < x := sub_pos.mpr hD1
  let A : ℝ := 12 * (D ^ 2 - 1) ^ 2
  let B : ℝ := -5 * D ^ 4 - 2 * D ^ 3 + 24 * D ^ 2 + 2 * D - 19
  let C : ℝ := 3 * D ^ 2 - 2 * D + 7
  have hApos : 0 < A := mul_pos (by norm_num) (pow_pos (by nlinarith) 2)
  have hquad : (12 * n ^ 2 - 5 * n) * D ^ 4 - 2 * n * D ^ 3 +
      (3 + 24 * n - 24 * n ^ 2) * D ^ 2 - 2 * (1 - n) * D + (7 - 12 * n) * (1 - n) =
      A * n ^ 2 + B * n + C := by dsimp only [A, B, C]; ring
  have hdisc_eq : 4 * A * C - B ^ 2 = x ^ 2 *
      (960 + 2880 * x + 2640 * x ^ 2 + 480 * x ^ 3 -
        460 * x ^ 4 - 220 * x ^ 5 - 25 * x ^ 6) := by
    dsimp only [A, B, C]; rw [show D = 1 + x by ring]; ring
  have hqpos : 0 < 960 + 2880 * x + 2640 * x ^ 2 + 480 * x ^ 3 -
      460 * x ^ 4 - 220 * x ^ 5 - 25 * x ^ 6 := by
    rcases le_or_gt x 1 with hx1 | hx1
    · have h4 := pow_le_sq_of_le_one hx0.le hx1 (by norm_num : 2 ≤ 4)
      have h5 := pow_le_sq_of_le_one hx0.le hx1 (by norm_num : 2 ≤ 5)
      have h6 := pow_le_sq_of_le_one hx0.le hx1 (by norm_num : 2 ≤ 6)
      nlinarith
    · set t := x - 1; have ht0 : 0 < t := sub_pos.mpr hx1; have ht1 : t ≤ 1 := by linarith
      have hexp : 960 + 2880 * x + 2640 * x ^ 2 + 480 * x ^ 3 -
          460 * x ^ 4 - 220 * x ^ 5 - 25 * x ^ 6 =
          6255 + 6510 * t - 1255 * t ^ 2 - 4060 * t ^ 3 -
            1935 * t ^ 4 - 370 * t ^ 5 - 25 * t ^ 6 := by rw [show x = 1 + t by ring]; ring
      have ht2 : t ^ 2 ≤ t := by nlinarith
      have ht3 := pow_le_sq_of_le_one ht0.le ht1 (by norm_num : 2 ≤ 3)
      have ht4 := pow_le_sq_of_le_one ht0.le ht1 (by norm_num : 2 ≤ 4)
      have ht5 := pow_le_sq_of_le_one ht0.le ht1 (by norm_num : 2 ≤ 5)
      have ht6 := pow_le_sq_of_le_one ht0.le ht1 (by norm_num : 2 ≤ 6)
      linarith
  have hdisc_pos : 0 < 4 * A * C - B ^ 2 := hdisc_eq ▸ mul_pos (pow_pos hx0 2) hqpos
  have hprod : 0 < 4 * A * (A * n ^ 2 + B * n + C) := by
    rw [show 4 * A * (A * n ^ 2 + B * n + C) = (2 * A * n + B) ^ 2 + (4 * A * C - B ^ 2) by ring]
    linarith [sq_nonneg (2 * A * n + B)]
  rw [hquad]; nlinarith

/-- Exact rational-parameter Solution II witness for `Eq. (A1)`: at `D = 5`, `n = 3 / 8`,
`A = 2 √10`, and `β = √(8 a / 3)` (`a > 0`), `secondAnharmonicSolII` solves
`IsQuinticDuffingSol a (a / 6) (a / 120)` on `{t | jacCn (β * t) (3 / 8) < 1}`. -/
theorem secondAnharmonicSolII_pendulum_witness {a : ℝ} (ha0 : 0 < a) :
    let β : ℝ := √(8 * a / 3)
    let θ := secondAnharmonicSolII (2 * √10) 5 β (3 / 8)
    IsQuinticDuffingSol a (a / 6) (a / 120) θ {t | jacCn (β * t) (3 / 8) < 1} ∧
      Function.Periodic θ (4 * ellipticKM (3 / 8) / β) ∧
      (a / 6) ^ 2 / (a * (a / 120)) = 10 / 3 := by
  intro β θ
  have hβpos : 0 < β := Real.sqrt_pos.mpr (by positivity)
  have hβsq : β ^ 2 = 8 * a / 3 := Real.sq_sqrt (by positivity)
  have hA2 : (2 * √10) ^ 2 = (40 : ℝ) := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hA4 : (2 * √10) ^ 4 = (1600 : ℝ) := by
    calc (2 * √10) ^ 4 = ((2 * √10) ^ 2) ^ 2 := by ring
      _ = 1600 := by rw [hA2]; norm_num
  refine ⟨secondAnharmonicSolII_ode (by norm_num) (by norm_num) (by norm_num)
      (by rw [hβsq]; ring) (by rw [hA2, hβsq]; ring) (by rw [hA4, hβsq]; ring),
    secondAnharmonicSolII_periodic hβpos (by norm_num) (by norm_num),
    quinticPendulum_coeff_relations ha0.ne' rfl rfl⟩

/-- Non-sharpness of `D ≥ 4` for Solution II: at `D = 7 / 2 < 4`, `n = (197 + √10585) / 1080`
satisfies the repaired `Eq. (A10)` quartic with positive `a, b, d`. -/
theorem secondAnharmonicSolII_D_seven_halves_exists :
    let D : ℝ := 7 / 2; let n : ℝ := (197 + √10585) / 1080
    0 < n ∧ n < 1 ∧
      (12 * n ^ 2 - 5 * n) * D ^ 4 - 2 * n * D ^ 3 + (3 + 24 * n - 24 * n ^ 2) * D ^ 2 -
        2 * (1 - n) * D + (7 - 12 * n) * (1 - n) = 0 ∧
      0 < (4 * n + 1) * D + 4 * n - 5 ∧ 0 < D * (2 * n * D - 1) + 2 * (1 - n) ∧
      0 < (D - 1) * (n * D ^ 2 + (1 - n)) := by
  dsimp only
  have hsq_lt : √(10585 : ℝ) < 103 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  have hsq_gt : 102 < √(10585 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 102)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : √(10585 : ℝ) ^ 2 = 10585 := Real.sq_sqrt (by norm_num)
  refine ⟨by linarith, by linarith, ?_, by linarith, by linarith, by nlinarith⟩
  calc (12 * ((197 + √(10585 : ℝ)) / 1080) ^ 2 - 5 * ((197 + √(10585 : ℝ)) / 1080)) *
        (7 / 2 : ℝ) ^ 4 - 2 * ((197 + √(10585 : ℝ)) / 1080) * (7 / 2 : ℝ) ^ 3 +
      (3 + 24 * ((197 + √(10585 : ℝ)) / 1080) - 24 * ((197 + √(10585 : ℝ)) / 1080) ^ 2) *
        (7 / 2 : ℝ) ^ 2 - 2 * (1 - (197 + √(10585 : ℝ)) / 1080) * (7 / 2 : ℝ) +
      (7 - 12 * ((197 + √(10585 : ℝ)) / 1080)) * (1 - (197 + √(10585 : ℝ)) / 1080)
      = (√(10585 : ℝ) ^ 2 - 10585) / 768 := by ring
    _ = 0 := by rw [hsq]; ring

/-- Erratum counterexample for `Eq. (A9)`: at `D = 5`, `n = 3 / 8`, `β = 1`, `A = 2 √10`, the
paper's parameters satisfy `Eq. (A9)` yet fail `IsQuinticDuffingSol` on `{t | jacCn t (3/8) < 1}`.
-/
theorem secondAnharmonicSolII_paper_eqA9_erratum :
    let D : ℝ := 5; let n : ℝ := 3 / 8; let β : ℝ := 1; let A : ℝ := 2 * √10
    let a : ℝ := 3 / 2; let b : ℝ := 1 / 16; let d : ℝ := 1 / 320
    (D + 1) * a = ((4 * n + 1) * D + 4 * n - 5) * β ^ 2 ∧
      (D + 1) * b * A ^ 2 = (D * (2 * n * D - 1) + 2 * (1 - n)) * β ^ 2 ∧
      (D + 1) * d * A ^ 4 = (3 / 4) * (D - 1) * (n * D ^ 2 + (1 - n)) * β ^ 2 ∧
      0 < a ∧ 0 < b ∧ 0 < d ∧
      ¬ IsQuinticDuffingSol a b d (secondAnharmonicSolII A D β n) {t | jacCn (β * t) n < 1} := by
  dsimp only
  have hA2 : (2 * √10) ^ 2 = (40 : ℝ) := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hA4 : (2 * √10) ^ 4 = (1600 : ℝ) := by
    calc (2 * √10) ^ 4 = ((2 * √10) ^ 2) ^ 2 := by ring
      _ = 1600 := by rw [hA2]; norm_num
  refine ⟨by norm_num, by rw [hA2]; norm_num, by rw [hA4]; norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  intro hbad
  have htrue : IsQuinticDuffingSol (3 / 8) (1 / 16) (1 / 320)
      (secondAnharmonicSolII (2 * √10) 5 1 (3 / 8)) {t | jacCn (1 * t) (3 / 8) < 1} :=
    secondAnharmonicSolII_ode (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hA2]; norm_num) (by rw [hA4]; norm_num)
  set t₀ : ℝ := ellipticKM (3 / 8)
  have ht₀ : t₀ ∈ {t : ℝ | jacCn (1 * t) (3 / 8) < 1} := by
    simpa [t₀] using secondAnharmonicSolII_locus_nonempty (n := 3 / 8) one_ne_zero
      (by norm_num) (by norm_num)
  have hcn : jacCn (1 * t₀) (3 / 8) = 0 := by
    rw [one_mul, jacCn_ellipticKM_eval (by norm_num) (by norm_num)]
  have hθ2 : secondAnharmonicSolII (2 * √10) 5 1 (3 / 8) t₀ ^ 2 = 8 := by
    rw [secondAnharmonicSolII_sq (by norm_num) t₀, hcn, hA2]; norm_num
  have hθpos : secondAnharmonicSolII (2 * √10) 5 1 (3 / 8) t₀ ≠ 0 := by
    intro h0; rw [h0] at hθ2; norm_num at hθ2
  apply not_isQuinticDuffingSol_of_open (secondAnharmonicSolII_locus_isOpen 1 (3 / 8)) ht₀
    hbad htrue
  rw [show (-(3 / 2 : ℝ) + 3 / 8) * secondAnharmonicSolII (2 * √10) 5 1 (3 / 8) t₀ +
        ((1 / 16 : ℝ) - 1 / 16) * secondAnharmonicSolII (2 * √10) 5 1 (3 / 8) t₀ ^ 3 -
        ((1 / 320 : ℝ) - 1 / 320) * secondAnharmonicSolII (2 * √10) 5 1 (3 / 8) t₀ ^ 5 =
      -(9 / 8 : ℝ) * secondAnharmonicSolII (2 * √10) 5 1 (3 / 8) t₀ by ring]
  exact mul_ne_zero (by norm_num) hθpos

/-- Erratum counterexample for `Eq. (A10)`: at `D = 5`, `n = 3 / 8`, `Eq. (A10)` yields
`-125 / 2 ≠ 0`. -/
theorem secondAnharmonicSolII_paper_eqA10_erratum :
    let D : ℝ := 5; let n : ℝ := 3 / 8
    (12 * n ^ 2 - 5 * n) * D ^ 4 - 2 * n * D ^ 3 + (8 + 4 * n - 24 * n ^ 2) * D ^ 2 -
      2 * (1 - n) * D + (7 - 12 * n) * (1 - n) = -(125 / 2) := by norm_num

/-- Erratum counterexample for the `D = 2` illustration of `Eq. (A10)`
(`108 n^2 - 95 n + 35 > 0`). -/
theorem paper_eqA10_D2_erratum (n : ℝ) :
    let D : ℝ := 2
    0 < (12 * n ^ 2 - 5 * n) * D ^ 4 - 2 * n * D ^ 3 + (8 + 4 * n - 24 * n ^ 2) * D ^ 2 -
      2 * (1 - n) * D + (7 - 12 * n) * (1 - n) := by
  dsimp only
  rw [show (12 * n ^ 2 - 5 * n) * (2 : ℝ) ^ 4 - 2 * n * (2 : ℝ) ^ 3 +
      (8 + 4 * n - 24 * n ^ 2) * (2 : ℝ) ^ 2 - 2 * (1 - n) * 2 + (7 - 12 * n) * (1 - n) =
      108 * (n - 95 / 216) ^ 2 + 6095 / 432 by ring]
  linarith [sq_nonneg (n - 95 / 216)]

/-- Erratum counterexample for `Eq. (A11)` (`D = 5`, `n = 3 / 8` gives `240 / 49 ≠ 40`,
`b ≠ a / 6`). -/
theorem secondAnharmonicSolII_paper_eqA11_erratum :
    let D : ℝ := 5; let n : ℝ := 3 / 8; let β : ℝ := 1
    let A2 : ℝ := 6 * (2 * n * D ^ 2 - D + 2 * (1 - n)) / ((4 + n) * D + 4 * n - 5)
    let a : ℝ := ((4 * n + 1) * D + 4 * n - 5) * β ^ 2 / (4 * (D + 1))
    let b : ℝ := (D * (2 * n * D - 1) + 2 * (1 - n)) * β ^ 2 / ((D + 1) * A2)
    A2 = 240 / 49 ∧ b ≠ a / 6 := by norm_num

end Papers.arxiv_2512_12169
