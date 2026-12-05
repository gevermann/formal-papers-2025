module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Inês Aniceto,
   Panayotis G. Kevrekidis, "Borel-Padé exponential asymptotics for the discrete nonlinear
   Schrödinger model with next-to-nearest neighbour interactions", arXiv:2506.21120 (v1),
   https://arxiv.org/abs/2506.21120v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Coeff
public import Papers.arxiv_2506_21120.Model
public import Papers.arxiv_2506_21120.SolitonExpansion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Order Soliton Correction and Outer Recurrence Balance

This module formalizes the first-order asymptotic correction `q₁(z)` to the leading-order
solitary wave, its local Laurent expansion near `z_s`, the `O(ε²)` outer recurrence balance,
and the general `O(ε^{2j})` polynomial cubic coefficient extraction from Section 3 of Lustri,
Aniceto, and Kevrekidis (`arXiv:2506.21120v1`).

## Main declarations

- `q1R`, `q1C`, `q1R_solves_ode`: exact first-order correction `q₁(z)` solving the linearized
  inhomogeneous ODE `β² q₁'' + (1 + 16 μ) / 12 * q₀^{(4)} + (3 q₀² - 1) q₁ = 0`.
- `q1C_laurent_near_singularity`: local Laurent behavior
  `q₁(z_s + Δ) = i √2 (1 + 16 μ) / (3 β Δ³) + π (1 + 16 μ) / (24 β² √2 Δ²) + O(Δ⁻¹)`
  as `Δ → 0` (`\eqref{e:q1nearzs}`, line 235).
- `q1RPrinted`, `q1R_printed_unscaled_not_solves_ode`: counterexample at `μ = 3 / 4`, `z0 = 0`,
  `z = 0` showing that omitting the `1 / β` scaling in the printed formula (`\eqref{e:q1nearzs}`,
  line 234) fails the `q₁` ODE.
- `outerSeriesNonlinearCoeff1`, `outerSeries_twoTerm_balance`,
  `outerSeries_soliton_twoTerm_isBigO`, `outerSeriesRec_printed_abs_ne`: `O(ε²)` balance of the
  outer expansion `q₀ + ε² q₁`, verifying `(3 q₀² - 1) q₁` in line 229 and disproving the
  printed `2 q₀² |q_j|` term in `\eqref{e:recur}` (line 225) at `μ = -1 / 8`, `z0 = 0`, `z = 0`.
- `outerTruncPoly`, `outerTruncPoly_cube_sub_coeff`, `outerSeriesRec_printed_abs_ne_of_neg`:
  general `O(ε^{2j})` cubic coefficient extraction for `∑_{k=0}^N q_k ε^{2k}` and refutation
  of the printed `2 q₀² |q_j|` term for every order `j ≥ 1` with `q_j < 0`.

## Source correspondence

- `Main_ArXiv.tex`, Section 3 (`\eqref{e:recur}`–
  `\eqref{e:q1nearzs}`, lines 207–237).

## Formalization notes

- In `Main_ArXiv.tex` `\eqref{e:q1nearzs}` (line 234), `q₁(z̃)` is printed with unscaled
  hyperbolic arguments `cosh(2 z̃)`, `sinh(2 z̃)`, `cosh³(z̃)` rather than `z̃ / β`.
- In `Main_ArXiv.tex` `\eqref{e:recur}` (line 225), the linearized cubic term is printed as
  `2 q₀² |q_j| + (q₀² - 1) q_j` rather than `(3 q₀² - 1) q_j` for real `q_j`.
-/

namespace Papers.arxiv_2506_21120

open Filter Topology

public section

/-- Exact first-order asymptotic correction `q₁(z)` on `ℝ` (`\eqref{e:q1nearzs}`, with `1 / β`
scaling in the hyperbolic arguments). -/
noncomputable def q1R (μ z0 z : ℝ) : ℝ :=
  let b := beta μ
  let w := (z - z0) / b
  ((1 + 16 * μ) * (9 * b - 7 * b * Real.cosh (2 * w) + (z - z0) * Real.sinh (2 * w))) /
    (24 * b ^ 5 * Real.sqrt 2 * (Real.cosh w) ^ 3)

/-- Complex analytic continuation of the first-order correction `q₁(z)` (`\eqref{e:q1nearzs}`). -/
noncomputable def q1C (μ z0 : ℝ) (z : ℂ) : ℂ :=
  let b : ℂ := (beta μ : ℂ)
  let zt : ℂ := z - (z0 : ℂ)
  let w : ℂ := zt / b
  ((1 + 16 * (μ : ℂ)) * (9 * b - 7 * b * Complex.cosh (2 * w) + zt * Complex.sinh (2 * w))) /
    (24 * b ^ 5 * (Real.sqrt 2 : ℂ) * (Complex.cosh w) ^ 3)

/-- Printed unscaled formula for `q₁(z)` omitting `1 / β` inside `cosh` and `sinh`
(`\eqref{e:q1nearzs}`, line 234). -/
noncomputable def q1RPrinted (μ z0 z : ℝ) : ℝ :=
  let b := beta μ
  let zt := z - z0
  ((1 + 16 * μ) * (9 * b - 7 * b * Real.cosh (2 * zt) + zt * Real.sinh (2 * zt))) /
    (24 * b ^ 5 * Real.sqrt 2 * (Real.cosh zt) ^ 3)

/-- Truncated even outer expansion `∑_{k=0}^N q_k ε^{2k}` as a polynomial in `ε`
(`\eqref{e:series}`, line 209). -/
noncomputable def outerTruncPoly (q : ℕ → ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.C (q k) * Polynomial.X ^ (2 * k)

theorem q1R_def (μ z0 z : ℝ) :
    q1R μ z0 z =
      ((1 + 16 * μ) * (9 * beta μ - 7 * beta μ * Real.cosh (2 * ((z - z0) / beta μ)) +
        (z - z0) * Real.sinh (2 * ((z - z0) / beta μ)))) /
        (24 * (beta μ) ^ 5 * Real.sqrt 2 * (Real.cosh ((z - z0) / beta μ)) ^ 3) := by
  rfl

theorem q1C_def (μ z0 : ℝ) (z : ℂ) :
    q1C μ z0 z =
      ((1 + 16 * (μ : ℂ)) *
        (9 * (beta μ : ℂ) -
          7 * (beta μ : ℂ) * Complex.cosh (2 * ((z - (z0 : ℂ)) / (beta μ : ℂ))) +
          (z - (z0 : ℂ)) * Complex.sinh (2 * ((z - (z0 : ℂ)) / (beta μ : ℂ))))) /
        (24 * (beta μ : ℂ) ^ 5 * (Real.sqrt 2 : ℂ) *
          (Complex.cosh ((z - (z0 : ℂ)) / (beta μ : ℂ))) ^ 3) := by
  rfl

theorem q1RPrinted_def (μ z0 z : ℝ) :
    q1RPrinted μ z0 z =
      ((1 + 16 * μ) * (9 * beta μ - 7 * beta μ * Real.cosh (2 * (z - z0)) +
        (z - z0) * Real.sinh (2 * (z - z0)))) /
        (24 * (beta μ) ^ 5 * Real.sqrt 2 * (Real.cosh (z - z0)) ^ 3) := by
  rfl

theorem outerTruncPoly_def (q : ℕ → ℝ) (N : ℕ) :
    outerTruncPoly q N =
      ∑ k ∈ Finset.range (N + 1), Polynomial.C (q k) * Polynomial.X ^ (2 * k) := by
  rfl

private lemma hasDerivAt_scaled_arg (z0 b z : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - z0) / b) b⁻¹ z := by
  simpa [div_eq_mul_inv] using ((hasDerivAt_id z).sub_const z0).mul_const b⁻¹

private noncomputable def q1Profile (w : ℝ) : ℝ :=
  (9 - 7 * Real.cosh (2 * w) + w * Real.sinh (2 * w)) / (24 * (Real.cosh w) ^ 3)

private lemma q1Profile_eq_sech_tanh (w : ℝ) :
    q1Profile w =
      (2 / 3 : ℝ) * (Real.sech w) ^ 3 - (7 / 12 : ℝ) * Real.sech w +
        (1 / 12 : ℝ) * (w * (Real.sech w * Real.tanh w)) := by
  rw [q1Profile, Real.sech_def, Real.tanh_eq_sinh_div_cosh]
  have hcosh2 : Real.cosh (2 * w) = 2 * (Real.cosh w) ^ 2 - 1 := by
    rw [two_mul, Real.cosh_add, ← sq, ← sq]; linarith [Real.cosh_sq_sub_sinh_sq w]
  have hsinh2 : Real.sinh (2 * w) = 2 * Real.sinh w * Real.cosh w := by
    rw [two_mul, Real.sinh_add]; ring
  have hc : Real.cosh w ≠ 0 := (Real.cosh_pos w).ne'
  rw [hcosh2, hsinh2]; field_simp; ring

private lemma hasDerivAt_sech_pow_three (w : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.sech s) ^ 3)
      (-3 * (Real.sech w) ^ 3 * Real.tanh w) w := by
  convert (Real.hasDerivAt_sech w).pow 3 using 1; ring

private lemma hasDerivAt_sech_pow_three_mul_tanh (w : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.sech s) ^ 3 * Real.tanh s)
      (4 * (Real.sech w) ^ 5 - 3 * (Real.sech w) ^ 3) w := by
  have h1 := hasDerivAt_sech_pow_three w
  have h2 : HasDerivAt Real.tanh (Real.sech w ^ 2) w := by
    convert Real.hasDerivAt_tanh w using 1; rw [Real.sech_def, one_div, inv_pow]
  convert h1.mul h2 using 1
  linear_combination -3 * Real.sech w ^ 3 * Real.one_sub_tanh_sq_eq_sech_sq w

private lemma hasDerivAt_id_mul_sech_tanh (w : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * (Real.sech s * Real.tanh s))
      (Real.sech w * Real.tanh w + w * (2 * (Real.sech w) ^ 3 - Real.sech w)) w := by
  have h := (hasDerivAt_id w).mul (hasDerivAt_sech_mul_tanh w)
  exact h.congr_deriv (by simp only [id_eq]; ring)

private lemma hasDerivAt_q1Profile (w : ℝ) :
    HasDerivAt q1Profile
      (-2 * (Real.sech w) ^ 3 * Real.tanh w + (2 / 3 : ℝ) * Real.sech w * Real.tanh w +
        (1 / 12 : ℝ) * w * (2 * (Real.sech w) ^ 3 - Real.sech w)) w := by
  have hfun : q1Profile = fun s ↦
      (2 / 3 : ℝ) * (Real.sech s) ^ 3 - (7 / 12 : ℝ) * Real.sech s +
        (1 / 12 : ℝ) * (s * (Real.sech s * Real.tanh s)) := funext q1Profile_eq_sech_tanh
  rw [hfun]
  have hd := (((hasDerivAt_sech_pow_three w).const_mul (2 / 3 : ℝ)).sub
    ((Real.hasDerivAt_sech w).const_mul (7 / 12 : ℝ))).add
    ((hasDerivAt_id_mul_sech_tanh w).const_mul (1 / 12 : ℝ))
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_deriv_q1Profile (w : ℝ) :
    HasDerivAt (deriv q1Profile)
      (-8 * (Real.sech w) ^ 5 + (15 / 2 : ℝ) * (Real.sech w) ^ 3 - (3 / 4 : ℝ) * Real.sech w +
        (1 / 12 : ℝ) * w *
          (-6 * (Real.sech w) ^ 3 * Real.tanh w + Real.sech w * Real.tanh w)) w := by
  have hfun : deriv q1Profile = fun s ↦
      (-2 : ℝ) * ((Real.sech s) ^ 3 * Real.tanh s) +
        (2 / 3 : ℝ) * (Real.sech s * Real.tanh s) +
        (1 / 6 : ℝ) * (s * (Real.sech s) ^ 3) - (1 / 12 : ℝ) * (s * Real.sech s) := by
    ext s; rw [(hasDerivAt_q1Profile s).deriv]; ring
  rw [hfun]
  have hd3 : HasDerivAt (fun s : ℝ ↦ s * (Real.sech s) ^ 3) _ w :=
    (hasDerivAt_id w).mul (hasDerivAt_sech_pow_three w)
  have hd1 : HasDerivAt (fun s : ℝ ↦ s * Real.sech s) _ w :=
    (hasDerivAt_id w).mul (Real.hasDerivAt_sech w)
  have hd := ((((hasDerivAt_sech_pow_three_mul_tanh w).const_mul (-2 : ℝ)).add
    ((hasDerivAt_sech_mul_tanh w).const_mul (2 / 3 : ℝ))).add
    (hd3.const_mul (1 / 6 : ℝ))).sub (hd1.const_mul (1 / 12 : ℝ))
  exact (hd.congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp only [Pi.add_apply, Pi.sub_apply])

private lemma q1Profile_ode_identity (w : ℝ) :
    deriv (deriv q1Profile) w + (6 * (Real.sech w) ^ 2 - 1) * q1Profile w +
      (1 / 6 : ℝ) * (Real.sech w - 20 * (Real.sech w) ^ 3 + 24 * (Real.sech w) ^ 5) = 0 := by
  rw [(hasDerivAt_deriv_q1Profile w).deriv, q1Profile_eq_sech_tanh]; ring

private lemma fourth_deriv_sech (w : ℝ) :
    iteratedDeriv 4 Real.sech w =
      Real.sech w - 20 * (Real.sech w) ^ 3 + 24 * (Real.sech w) ^ 5 := by
  have hd2 : iteratedDeriv 2 Real.sech = fun u ↦ Real.sech u - 2 * (Real.sech u) ^ 3 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact funext Real.deriv_deriv_sech
  have hd3 : iteratedDeriv 3 Real.sech =
      fun s ↦ 6 * ((Real.sech s) ^ 3 * Real.tanh s) - (Real.sech s * Real.tanh s) := by
    rw [iteratedDeriv_succ, hd2]; ext s
    have hd := (Real.hasDerivAt_sech s).sub ((hasDerivAt_sech_pow_three s).const_mul 2)
    rw [show (fun u ↦ Real.sech u - 2 * (Real.sech u) ^ 3) =
        Real.sech - fun y ↦ 2 * Real.sech y ^ 3 from rfl, hd.deriv]; ring
  rw [iteratedDeriv_succ, hd3]
  have hd4 := ((hasDerivAt_sech_pow_three_mul_tanh w).const_mul 6).sub
    (hasDerivAt_sech_mul_tanh w)
  rw [show ((fun y ↦ 6 * (Real.sech y ^ 3 * Real.tanh y)) - fun s ↦ Real.sech s * Real.tanh s) =
      fun s ↦ 6 * ((Real.sech s) ^ 3 * Real.tanh s) - (Real.sech s * Real.tanh s) from rfl] at hd4
  rw [hd4.deriv]; ring

private lemma iteratedDeriv_comp_sub_div (f : ℝ → ℝ) (z0 b : ℝ) :
    ∀ (k : ℕ), (∀ m < k, Differentiable ℝ (iteratedDeriv m f)) →
      ∀ (z : ℝ),
        iteratedDeriv k (fun u ↦ f ((u - z0) / b)) z = b⁻¹ ^ k * iteratedDeriv k f ((z - z0) / b)
  | 0, _, z => by simp
  | k + 1, hf, z => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hfun : deriv (fun u ↦ f ((u - z0) / b)) =
        fun x ↦ b⁻¹ * (deriv f) ((x - z0) / b) := by
      ext x
      have hf0 : Differentiable ℝ f := by simpa using hf 0 (by omega)
      exact ((hf0 ((x - z0) / b)).hasDerivAt.comp x
        (hasDerivAt_scaled_arg z0 b x)).deriv.trans (mul_comm _ _)
    have hderiv_smooth : ∀ m < k, Differentiable ℝ (iteratedDeriv m (deriv f)) := fun m hm ↦ by
      rw [← iteratedDeriv_succ' (f := f) (n := m)]; exact hf (m + 1) (by omega)
    rw [hfun, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_sub_div (deriv f) z0 b k hderiv_smooth z]; ring

private lemma sech_iteratedDeriv_diff :
    ∀ m < 4, Differentiable ℝ (iteratedDeriv m Real.sech) := fun m hm ↦
  (Real.contDiff_sech (n := 4)).differentiable_iteratedDeriv m (by exact_mod_cast hm)

/-- Exact first-order asymptotic correction `q₁(z)` solves the linearized inhomogeneous ODE
`β² q₁''(z) + (1 + 16 μ) (1 / 12) q₀^{(4)}(z) + (3 q₀(z)² - 1) q₁(z) = 0` (`\eqref{e:q1nearzs}`)
for all `μ > -1 / 4`. -/
theorem q1R_solves_ode {μ : ℝ} (hμ : -1 / 4 < μ) (z0 z : ℝ) :
    (beta μ) ^ 2 * deriv (deriv (q1R μ z0)) z +
      (1 + 16 * μ) * (1 / 12 : ℝ) * iteratedDeriv 4 (q0R μ z0) z +
      (3 * (q0R μ z0 z) ^ 2 - 1) * q1R μ z0 z = 0 := by
  have hb : beta μ ≠ 0 := (beta_pos hμ).ne'
  let c : ℝ := (1 + 16 * μ) / ((beta μ) ^ 4 * Real.sqrt 2)
  have hq1_eq : q1R μ z0 = fun s ↦ c * q1Profile ((s - z0) / beta μ) := by
    ext s; simp only [q1R_def, q1Profile, c]
    have hcosh : Real.cosh ((s - z0) / beta μ) ≠ 0 := (Real.cosh_pos _).ne'
    have hrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
  have hq1_d1 : deriv (q1R μ z0) =
      fun s ↦ (c * (beta μ)⁻¹) * deriv q1Profile ((s - z0) / beta μ) := by
    rw [hq1_eq]; ext s
    have hd := ((hasDerivAt_q1Profile ((s - z0) / beta μ)).comp s
      (hasDerivAt_scaled_arg z0 (beta μ) s)).const_mul c
    rw [← (hasDerivAt_q1Profile ((s - z0) / beta μ)).deriv] at hd
    exact hd.deriv.trans (by ring)
  have hq1_d2 : deriv (deriv (q1R μ z0)) z =
      (c * (beta μ)⁻¹ * (beta μ)⁻¹) * deriv (deriv q1Profile) ((z - z0) / beta μ) := by
    rw [hq1_d1]
    have hd := ((hasDerivAt_deriv_q1Profile ((z - z0) / beta μ)).comp z
      (hasDerivAt_scaled_arg z0 (beta μ) z)).const_mul (c * (beta μ)⁻¹)
    rw [← (hasDerivAt_deriv_q1Profile ((z - z0) / beta μ)).deriv] at hd
    exact hd.deriv.trans (by ring)
  have hq0_eq : q0R μ z0 = fun s ↦ Real.sqrt 2 * (fun u ↦ Real.sech ((u - z0) / beta μ)) s := by
    ext s; rw [q0R_def]
  have hq0_d4 : iteratedDeriv 4 (q0R μ z0) z =
      Real.sqrt 2 * ((beta μ)⁻¹ ^ 4 * iteratedDeriv 4 Real.sech ((z - z0) / beta μ)) := by
    rw [hq0_eq, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_sub_div Real.sech z0 (beta μ) 4 sech_iteratedDeriv_diff z]
  rw [hq1_d2, hq1_eq, hq0_d4, fourth_deriv_sech, q0R_def]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  set w : ℝ := (z - z0) / beta μ
  have h1 : (beta μ) ^ 2 * (c * (beta μ)⁻¹ * (beta μ)⁻¹ * deriv (deriv q1Profile) w) =
      c * deriv (deriv q1Profile) w := by field_simp
  have h2 : (1 + 16 * μ) * (1 / 12 : ℝ) * (Real.sqrt 2 * ((beta μ)⁻¹ ^ 4 *
        (Real.sech w - 20 * Real.sech w ^ 3 + 24 * Real.sech w ^ 5))) =
      c * ((1 / 6 : ℝ) * (Real.sech w - 20 * Real.sech w ^ 3 + 24 * Real.sech w ^ 5)) := by
    dsimp [c]; field_simp; rw [hsq2]; ring
  have h3 : (3 * (Real.sqrt 2 * Real.sech w) ^ 2 - 1) * (c * q1Profile w) =
      c * ((6 * (Real.sech w) ^ 2 - 1) * q1Profile w) := by rw [mul_pow, hsq2]; ring
  rw [h1, h2, h3]; linear_combination c * q1Profile_ode_identity w

private lemma norm_exp_pair_bound (n : ℕ) (hn : 0 < n) {δ : ℂ} (hδ : ‖δ‖ ≤ 1) :
    (1 / 2 : ℝ) * ‖(Complex.exp δ - ∑ m ∈ Finset.range n, δ ^ m / (m.factorial : ℂ)) +
        (Complex.exp (-δ) - ∑ m ∈ Finset.range n, (-δ) ^ m / (m.factorial : ℂ))‖ ≤
      ‖δ‖ ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) ∧
    (1 / 2 : ℝ) * ‖(Complex.exp δ - ∑ m ∈ Finset.range n, δ ^ m / (m.factorial : ℂ)) -
        (Complex.exp (-δ) - ∑ m ∈ Finset.range n, (-δ) ^ m / (m.factorial : ℂ))‖ ≤
      ‖δ‖ ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) := by
  have hb1 : ‖Complex.exp δ - ∑ m ∈ Finset.range n, δ ^ m / (m.factorial : ℂ)‖ ≤
      ‖δ‖ ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) := by
    simpa [div_eq_mul_inv, Nat.cast_succ] using Complex.exp_bound hδ (n := n) hn
  have hb2 : ‖Complex.exp (-δ) - ∑ m ∈ Finset.range n, (-δ) ^ m / (m.factorial : ℂ)‖ ≤
      ‖δ‖ ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) := by
    simpa [div_eq_mul_inv, Nat.cast_succ] using
      Complex.exp_bound (x := -δ) (by simpa using hδ) (n := n) hn
  refine ⟨?_, ?_⟩
  · have htri := norm_add_le
      (Complex.exp δ - ∑ m ∈ Finset.range n, δ ^ m / (m.factorial : ℂ))
      (Complex.exp (-δ) - ∑ m ∈ Finset.range n, (-δ) ^ m / (m.factorial : ℂ))
    linarith
  · have htri := norm_sub_le
      (Complex.exp δ - ∑ m ∈ Finset.range n, δ ^ m / (m.factorial : ℂ))
      (Complex.exp (-δ) - ∑ m ∈ Finset.range n, (-δ) ^ m / (m.factorial : ℂ))
    linarith

private lemma norm_complex_sinh_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.sinh z‖ ≤ 2 * ‖z‖ := by
  have hsplit : Complex.sinh z = (1 / 2 : ℂ) *
      ((Complex.exp z - ∑ m ∈ Finset.range 1, z ^ m / (m.factorial : ℂ)) -
        (Complex.exp (-z) - ∑ m ∈ Finset.range 1, (-z) ^ m / (m.factorial : ℂ))) := by
    rw [Complex.sinh]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one]
    ring
  rw [hsplit, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hb := (norm_exp_pair_bound 1 (by norm_num) hz).2
  norm_num [Nat.factorial] at hb ⊢; linarith

private lemma norm_complex_cosh_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.cosh z - 1‖ ≤ (3 / 4 : ℝ) * ‖z‖ ^ 2 := by
  have hsplit : Complex.cosh z - 1 = (1 / 2 : ℂ) *
      ((Complex.exp z - ∑ m ∈ Finset.range 2, z ^ m / (m.factorial : ℂ)) +
        (Complex.exp (-z) - ∑ m ∈ Finset.range 2, (-z) ^ m / (m.factorial : ℂ))) := by
    rw [Complex.cosh]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul]
    ring
  rw [hsplit, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hb := (norm_exp_pair_bound 2 (by norm_num) hz).1
  norm_num [Nat.factorial] at hb ⊢; linarith

private lemma norm_complex_sinh_sub_self_cube_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.sinh z - z‖ ≤ (2 / 9 : ℝ) * ‖z‖ ^ 3 := by
  have hsplit : Complex.sinh z - z = (1 / 2 : ℂ) *
      ((Complex.exp z - ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)) -
        (Complex.exp (-z) - ∑ m ∈ Finset.range 3, (-z) ^ m / (m.factorial : ℂ))) := by
    rw [Complex.sinh]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul]
    ring
  rw [hsplit, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hb := (norm_exp_pair_bound 3 (by norm_num) hz).2
  norm_num [Nat.factorial] at hb ⊢; linarith

private lemma norm_complex_sinh_sub_self_sq_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.sinh z - z‖ ≤ (3 / 4 : ℝ) * ‖z‖ ^ 2 := by
  have hc := norm_complex_sinh_sub_self_cube_le hz
  nlinarith [norm_nonneg z, sq_nonneg ‖z‖]

private lemma q1C_at_singularity_add {μ : ℝ} (hμ : -1 / 4 < μ) (z0 : ℝ) (Δ : ℂ) :
    let b : ℂ := (beta μ : ℂ)
    let δ : ℂ := Δ / b
    q1C μ z0 (singularityPoint μ z0 true 0 + Δ) =
      Complex.I * (1 + 16 * (μ : ℂ)) *
        (9 + 7 * Complex.cosh (2 * δ) - δ * Complex.sinh (2 * δ) -
          ((Real.pi : ℂ) * Complex.I / 2) * Complex.sinh (2 * δ)) /
        (24 * b ^ 4 * (Real.sqrt 2 : ℂ) * (Complex.sinh δ) ^ 3) := by
  intro b δ
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  rw [q1C_def, singularityPoint_def]
  simp only [↓reduceIte, one_mul, Int.cast_zero, zero_mul, add_zero]
  have hzt : (z0 : ℂ) + (beta μ : ℂ) * ((Real.pi : ℂ) * Complex.I / 2) + Δ - (z0 : ℂ) =
      b * ((Real.pi : ℂ) * Complex.I / 2 + δ) := by dsimp [b, δ]; field_simp; ring
  have hw : b * ((Real.pi : ℂ) * Complex.I / 2 + δ) / (beta μ : ℂ) =
      (Real.pi : ℂ) * Complex.I / 2 + δ := mul_div_cancel_left₀ _ hb
  have hcosh_pi : Complex.cosh ((Real.pi : ℂ) * Complex.I) = -1 := by
    rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi]; simp
  have hsinh_pi : Complex.sinh ((Real.pi : ℂ) * Complex.I) = 0 := by
    rw [Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi]; simp
  have hcosh_2w : Complex.cosh (2 * ((Real.pi : ℂ) * Complex.I / 2 + δ)) =
      -Complex.cosh (2 * δ) := by
    rw [show 2 * ((Real.pi : ℂ) * Complex.I / 2 + δ) = (Real.pi : ℂ) * Complex.I + 2 * δ by ring,
      Complex.cosh_add, hcosh_pi, hsinh_pi]; ring
  have hsinh_2w : Complex.sinh (2 * ((Real.pi : ℂ) * Complex.I / 2 + δ)) =
      -Complex.sinh (2 * δ) := by
    rw [show 2 * ((Real.pi : ℂ) * Complex.I / 2 + δ) = (Real.pi : ℂ) * Complex.I + 2 * δ by ring,
      Complex.sinh_add, hcosh_pi, hsinh_pi]; ring
  have hcosh_w : Complex.cosh ((Real.pi : ℂ) * Complex.I / 2 + δ) = Complex.I * Complex.sinh δ := by
    rw [show (Real.pi : ℂ) * Complex.I / 2 + δ = δ + Complex.I * (Real.pi : ℂ) / 2 by ring,
      Complex.cosh_add_I_mul_pi_div_two]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hzt, hw, hcosh_2w, hsinh_2w, hcosh_w, mul_pow, hI3]; dsimp [b]
  by_cases hs : Complex.sinh δ = 0
  · simp [hs]
  · have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    field_simp; rw [Complex.I_sq]; ring

/-- Local Laurent expansion of `q₁(z)` near `z_s = z₀ + i β π / 2` (`\eqref{e:q1nearzs}`, line
235): `q₁(z_s + Δ) = i √2 (1 + 16 μ) / (3 β Δ³) + π (1 + 16 μ) / (24 β² √2 Δ²) + O(Δ⁻¹)` as
`Δ → 0`. -/
theorem q1C_laurent_near_singularity {μ : ℝ} (hμ : -1 / 4 < μ) (z0 : ℝ) :
    (fun Δ : ℂ ↦ q1C μ z0 (singularityPoint μ z0 true 0 + Δ) -
      (Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) /
          (3 * (beta μ : ℂ) * Δ ^ 3) +
        (Real.pi : ℂ) * (1 + 16 * (μ : ℂ)) /
          (24 * (beta μ : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) * Δ ^ 2))) =O[nhds 0]
      fun Δ : ℂ ↦ Δ⁻¹ := by
  let b : ℂ := (beta μ : ℂ)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  have hb' : (beta μ : ℂ) ≠ 0 := hb
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hsmall : ∀ᶠ Δ in nhds (0 : ℂ), ‖Δ / b‖ ≤ 1 / 2 := by
    have hcont : Continuous (fun Δ : ℂ ↦ ‖Δ / b‖) := (continuous_id.div_const b).norm
    filter_upwards [(hcont.tendsto 0).eventually
      (gt_mem_nhds (show ‖(0 : ℂ) / b‖ < 1 / 2 by simp))] with Δ hΔ
    exact hΔ.le
  let C_num : ℝ := (25 + (3 / 2 : ℝ) * Real.pi) + (16 + Real.pi / 2) * (14 / 9 : ℝ)
  let C : ℝ := (‖1 + 16 * (μ : ℂ)‖ / (24 * ‖b‖ ^ 4 * ‖(Real.sqrt 2 : ℂ)‖)) * (8 * C_num * ‖b‖)
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [hsmall] with Δ hδ_le
  by_cases hΔ0 : Δ = 0
  · rw [hΔ0, q1C_at_singularity_add hμ]; simp
  · set δ : ℂ := Δ / b
    have hδ0 : δ ≠ 0 := div_ne_zero hΔ0 hb
    have h2δ_le : ‖2 * δ‖ ≤ 1 := by rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
    have hδ_le1 : ‖δ‖ ≤ 1 := by linarith
    have hsinh_low : (1 / 2 : ℝ) * ‖δ‖ ≤ ‖Complex.sinh δ‖ := by
      have hnn : 0 ≤ ‖δ‖ := norm_nonneg δ
      have htri : ‖δ‖ - ‖Complex.sinh δ‖ ≤ ‖Complex.sinh δ - δ‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le δ (Complex.sinh δ)
      have herr := norm_complex_sinh_sub_self_cube_le hδ_le1
      have hsq : ‖δ‖ ^ 3 ≤ (1 / 4 : ℝ) * ‖δ‖ := by
        have : ‖δ‖ ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith
      linarith
    have hsinh_up : ‖Complex.sinh δ‖ ≤ 2 * ‖δ‖ := norm_complex_sinh_le hδ_le1
    have hsinh_ne' : Complex.sinh (Δ / (beta μ : ℂ)) ≠ 0 := by
      intro hs0; change Complex.sinh δ = 0 at hs0; rw [hs0, norm_zero] at hsinh_low
      have : 0 < ‖δ‖ := norm_pos_iff.mpr hδ0; linarith
    let N : ℂ := 9 + 7 * Complex.cosh (2 * δ) - δ * Complex.sinh (2 * δ) -
      ((Real.pi : ℂ) * Complex.I / 2) * Complex.sinh (2 * δ)
    let P : ℂ := 16 - (Real.pi : ℂ) * Complex.I * δ
    have hident : q1C μ z0 (singularityPoint μ z0 true 0 + Δ) -
        (Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) / (3 * b * Δ ^ 3) +
          (Real.pi : ℂ) * (1 + 16 * (μ : ℂ)) / (24 * b ^ 2 * (Real.sqrt 2 : ℂ) * Δ ^ 2)) =
        (Complex.I * (1 + 16 * (μ : ℂ)) / (24 * b ^ 4 * (Real.sqrt 2 : ℂ))) *
          ((δ ^ 3 * (N - P) - P * ((Complex.sinh δ) ^ 3 - δ ^ 3)) /
            (δ ^ 3 * (Complex.sinh δ) ^ 3)) := by
      rw [q1C_at_singularity_add hμ]; dsimp [N, P, δ, b]
      field_simp; rw [hrt2_sq]; ring_nf; simp only [Complex.I_sq]; ring
    have hN_err : ‖N - P‖ ≤ (25 + (3 / 2 : ℝ) * Real.pi) * ‖δ‖ ^ 2 := by
      have hNP : N - P = 7 * (Complex.cosh (2 * δ) - 1) - δ * Complex.sinh (2 * δ) -
          ((Real.pi : ℂ) * Complex.I / 2) * (Complex.sinh (2 * δ) - 2 * δ) := by dsimp [N, P]; ring
      have h2δn : ‖2 * δ‖ = 2 * ‖δ‖ := by rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hc2 := norm_complex_cosh_sub_one_le h2δ_le
      have hs2 := norm_complex_sinh_le h2δ_le
      have hss2 := norm_complex_sinh_sub_self_sq_le h2δ_le
      rw [h2δn] at hc2 hs2 hss2
      have hpi : ‖(Real.pi : ℂ) * Complex.I / 2‖ = Real.pi / 2 := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have h1 := norm_sub_le (7 * (Complex.cosh (2 * δ) - 1) - δ * Complex.sinh (2 * δ))
        (((Real.pi : ℂ) * Complex.I / 2) * (Complex.sinh (2 * δ) - 2 * δ))
      have h2 := norm_sub_le (7 * (Complex.cosh (2 * δ) - 1)) (δ * Complex.sinh (2 * δ))
      rw [norm_mul, norm_mul, show ‖(7 : ℂ)‖ = 7 by norm_num] at h2
      rw [norm_mul, hpi] at h1; rw [hNP]; nlinarith [Real.pi_pos]
    have hP_le : ‖P‖ ≤ 16 + Real.pi / 2 := by
      have hpi : ‖(Real.pi : ℂ) * Complex.I * δ‖ ≤ Real.pi / 2 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one]; nlinarith [Real.pi_pos]
      exact (norm_sub_le _ _).trans (by rw [show ‖(16 : ℂ)‖ = 16 by norm_num]; linarith)
    have hS3_err : ‖(Complex.sinh δ) ^ 3 - δ ^ 3‖ ≤ (14 / 9 : ℝ) * ‖δ‖ ^ 5 := by
      have hfac : (Complex.sinh δ) ^ 3 - δ ^ 3 =
          (Complex.sinh δ - δ) * ((Complex.sinh δ) ^ 2 + Complex.sinh δ * δ + δ ^ 2) := by ring
      have hquad : ‖(Complex.sinh δ) ^ 2 + Complex.sinh δ * δ + δ ^ 2‖ ≤ 7 * ‖δ‖ ^ 2 := by
        have h1 := norm_add_le ((Complex.sinh δ) ^ 2 + Complex.sinh δ * δ) (δ ^ 2)
        have h2 := norm_add_le ((Complex.sinh δ) ^ 2) (Complex.sinh δ * δ)
        rw [norm_pow] at h1; rw [norm_pow, norm_mul] at h2
        have h3 : ‖Complex.sinh δ‖ ^ 2 + ‖Complex.sinh δ‖ * ‖δ‖ + ‖δ‖ ^ 2 ≤
            (2 * ‖δ‖) ^ 2 + (2 * ‖δ‖) * ‖δ‖ + ‖δ‖ ^ 2 := by gcongr
        linarith
      rw [hfac, norm_mul]
      exact (mul_le_mul (norm_complex_sinh_sub_self_cube_le hδ_le1) hquad (by positivity)
        (by positivity)).trans_eq (by ring)
    have hnum_le : ‖δ ^ 3 * (N - P) - P * ((Complex.sinh δ) ^ 3 - δ ^ 3)‖ ≤ C_num * ‖δ‖ ^ 5 := by
      have h1 := norm_sub_le (δ ^ 3 * (N - P)) (P * ((Complex.sinh δ) ^ 3 - δ ^ 3))
      rw [norm_mul, norm_mul, norm_pow] at h1
      have h2 : ‖δ‖ ^ 3 * ‖N - P‖ + ‖P‖ * ‖(Complex.sinh δ) ^ 3 - δ ^ 3‖ ≤
          ‖δ‖ ^ 3 * ((25 + (3 / 2 : ℝ) * Real.pi) * ‖δ‖ ^ 2) +
            (16 + Real.pi / 2) * ((14 / 9 : ℝ) * ‖δ‖ ^ 5) := by gcongr
      exact h1.trans (h2.trans_eq (by dsimp [C_num]; ring))
    have hden_ge : (1 / 8 : ℝ) * ‖δ‖ ^ 6 ≤ ‖δ ^ 3 * (Complex.sinh δ) ^ 3‖ := by
      rw [norm_mul, norm_pow, norm_pow]
      exact (by ring : (1 / 8 : ℝ) * ‖δ‖ ^ 6 = ‖δ‖ ^ 3 * ((1 / 2 : ℝ) * ‖δ‖) ^ 3).trans_le
        (by gcongr)
    have hden_pos : (0 : ℝ) < (1 / 8 : ℝ) * ‖δ‖ ^ 6 := by
      have : 0 < ‖δ‖ := norm_pos_iff.mpr hδ0; positivity
    have hratio_le : ‖(δ ^ 3 * (N - P) - P * ((Complex.sinh δ) ^ 3 - δ ^ 3)) /
        (δ ^ 3 * (Complex.sinh δ) ^ 3)‖ ≤ (8 * C_num * ‖b‖) * ‖Δ⁻¹‖ := by
      rw [norm_div]
      refine (div_le_div₀ (by positivity) hnum_le hden_pos hden_ge).trans_eq ?_
      have : ‖δ‖ ≠ 0 := norm_ne_zero_iff.mpr hδ0
      calc (C_num * ‖δ‖ ^ 5) / ((1 / 8 : ℝ) * ‖δ‖ ^ 6) = (8 * C_num) * ‖δ‖⁻¹ := by field_simp
        _ = (8 * C_num * ‖b‖) * ‖Δ⁻¹‖ := by
            dsimp [δ]; rw [norm_div, inv_div, norm_inv]; ring
    have hpref_norm : ‖Complex.I * (1 + 16 * (μ : ℂ)) / (24 * b ^ 4 * (Real.sqrt 2 : ℂ))‖ =
        ‖1 + 16 * (μ : ℂ)‖ / (24 * ‖b‖ ^ 4 * ‖(Real.sqrt 2 : ℂ)‖) := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul, norm_pow,
        show ‖(24 : ℂ)‖ = 24 by norm_num]
    rw [hident, norm_mul, hpref_norm]
    exact (mul_le_mul_of_nonneg_left hratio_le (by positivity)).trans_eq (by dsimp [C]; ring)

/-- The printed unscaled formula `q1RPrinted` (`\eqref{e:q1nearzs}`, line 234, omitting `1 / β`
in the hyperbolic arguments) fails the `q₁` ODE at `μ = 3 / 4`, `z0 = 0`, `z = 0`. -/
theorem q1R_printed_unscaled_not_solves_ode :
    (beta (3 / 4)) ^ 2 * deriv (deriv (q1RPrinted (3 / 4) 0)) 0 +
      (1 + 16 * (3 / 4 : ℝ)) * (1 / 12 : ℝ) * iteratedDeriv 4 (q0R (3 / 4) 0) 0 +
      (3 * (q0R (3 / 4) 0 0) ^ 2 - 1) * q1RPrinted (3 / 4) 0 0 ≠ 0 := by
  have hb : beta (3 / 4) = 2 := by
    rw [beta_def, show (1 + 4 * (3 / 4 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let c : ℝ := 13 / (768 * Real.sqrt 2)
  have hq1p_eq : q1RPrinted (3 / 4) 0 = fun z ↦
      c * (32 * (Real.sech z) ^ 3 - 28 * Real.sech z + 2 * z * (Real.sech z * Real.tanh z)) := by
    ext z; rw [q1RPrinted_def, hb, Real.sech_def, Real.tanh_eq_sinh_div_cosh]
    have hcosh2 : Real.cosh (2 * z) = 2 * (Real.cosh z) ^ 2 - 1 := by
      rw [two_mul, Real.cosh_add, ← sq, ← sq]; linarith [Real.cosh_sq_sub_sinh_sq z]
    have hsinh2 : Real.sinh (2 * z) = 2 * Real.sinh z * Real.cosh z := by
      rw [two_mul, Real.sinh_add]; ring
    have hc : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    dsimp [c]; rw [sub_zero, hcosh2, hsinh2]; field_simp; ring
  have hq1p_d1 : deriv (q1RPrinted (3 / 4) 0) = fun z ↦
      c * (-96 * ((Real.sech z) ^ 3 * Real.tanh z) + 30 * (Real.sech z * Real.tanh z) +
        4 * (z * (Real.sech z) ^ 3) - 2 * (z * Real.sech z)) := by
    rw [hq1p_eq]; ext z
    have h := ((((hasDerivAt_sech_pow_three z).const_mul 32).sub
      ((Real.hasDerivAt_sech z).const_mul 28)).add
      ((hasDerivAt_id_mul_sech_tanh z).const_mul 2)).const_mul c
    exact ((h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]; ring)).deriv
  have hq1p_d2 : deriv (deriv (q1RPrinted (3 / 4) 0)) 0 = c * (-64) := by
    rw [hq1p_d1]
    have hd3 : HasDerivAt (fun s : ℝ ↦ s * (Real.sech s) ^ 3) _ 0 :=
      (hasDerivAt_id 0).mul (hasDerivAt_sech_pow_three 0)
    have hd1 : HasDerivAt (fun s : ℝ ↦ s * Real.sech s) _ 0 :=
      (hasDerivAt_id 0).mul (Real.hasDerivAt_sech 0)
    have h := (((((hasDerivAt_sech_pow_three_mul_tanh 0).const_mul (-96)).add
      ((hasDerivAt_sech_mul_tanh 0).const_mul 30)).add
      (hd3.const_mul 4)).sub (hd1.const_mul 2)).const_mul c
    exact ((h.congr_deriv
      (by simp only [Real.sech_zero, Real.tanh_zero]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp only [Pi.add_apply, Pi.sub_apply])).deriv
  have hq0_eq : q0R (3 / 4) 0 = fun z ↦ Real.sqrt 2 * (fun u ↦ Real.sech ((u - 0) / 2)) z := by
    ext z; rw [q0R_def, hb]
  have hq0_d4 : iteratedDeriv 4 (q0R (3 / 4) 0) 0 = 5 * Real.sqrt 2 / 16 := by
    rw [hq0_eq, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_sub_div Real.sech 0 2 4 sech_iteratedDeriv_diff 0,
      show ((0 : ℝ) - 0) / 2 = 0 by ring, fourth_deriv_sech, Real.sech_zero]; ring
  have hq0_0 : q0R (3 / 4) 0 0 = Real.sqrt 2 := by rw [q0R_def, hb]; simp
  have hq1p_0 : q1RPrinted (3 / 4) 0 0 = 13 / (192 * Real.sqrt 2) := by
    rw [q1RPrinted_def, hb]; norm_num; field_simp; ring
  rw [hb, hq1p_d2, hq0_d4, hq0_0, hq1p_0]; dsimp [c]
  have hval : (2 : ℝ) ^ 2 * (13 / (768 * Real.sqrt 2) * -64) +
      (1 + 16 * (3 / 4 : ℝ)) * (1 / 12 : ℝ) * (5 * Real.sqrt 2 / 16) +
      (3 * (Real.sqrt 2) ^ 2 - 1) * (13 / (192 * Real.sqrt 2)) =
      -637 / (192 * Real.sqrt 2) := by
    have hmid : (1 + 16 * (3 / 4 : ℝ)) * (1 / 12 : ℝ) * (5 * Real.sqrt 2 / 16) =
        65 / (96 * Real.sqrt 2) := by field_simp; rw [hsq2]; ring
    rw [hmid, hsq2]; field_simp; ring
  rw [hval]; positivity

/-- Polynomial `O(ε²)` balance of the real cubic nonlinearity `((q₀ + ε² q₁)² - 1)(q₀ + ε² q₁)`
yielding `(3 q₀² - 1) q₁` at `O(ε²)` (`\eqref{e:recur}`, line 229). -/
theorem outerSeriesNonlinearCoeff1 (q0 q1 ε : ℝ) :
    ((q0 + ε ^ 2 * q1) ^ 2 - 1) * (q0 + ε ^ 2 * q1) =
      (q0 ^ 2 - 1) * q0 + ε ^ 2 * ((3 * q0 ^ 2 - 1) * q1) +
        ε ^ 4 * (3 * q0 * q1 ^ 2 + ε ^ 2 * q1 ^ 3) := by ring

/-- Full `O(ε²)` balance of the truncated NNN operator `taylorEvenSum μ ε 2` plus the real
nonlinear term `(|q|² - 1) q` for a smooth two-term ansatz `q(z) = q₀(z) + ε² q₁(z)`
(lines 205–230). -/
theorem outerSeries_twoTerm_balance {μ : ℝ} (hμ : -1 / 4 ≤ μ) {q0 q1 : ℝ → ℝ}
    (hq0 : ContDiff ℝ 4 q0) (hq1 : ContDiff ℝ 4 q1) (z ε : ℝ) :
    taylorEvenSum μ ε 2 (fun s ↦ q0 s + ε ^ 2 * q1 s) z +
      ((‖((q0 z + ε ^ 2 * q1 z : ℝ) : ℂ)‖) ^ 2 - 1) * (q0 z + ε ^ 2 * q1 z) =
      ((beta μ) ^ 2 * iteratedDeriv 2 q0 z + ((q0 z) ^ 2 - 1) * q0 z) +
        ε ^ 2 * ((beta μ) ^ 2 * iteratedDeriv 2 q1 z +
          (1 + 16 * μ) * (1 / 12 : ℝ) * iteratedDeriv 4 q0 z +
          (3 * (q0 z) ^ 2 - 1) * q1 z) +
        ε ^ 4 * ((1 + 16 * μ) * (1 / 12 : ℝ) * iteratedDeriv 4 q1 z +
          3 * q0 z * (q1 z) ^ 2 + ε ^ 2 * (q1 z) ^ 3) := by
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have hd2 : iteratedDeriv 2 (fun s ↦ q0 s + ε ^ 2 * q1 s) z =
      iteratedDeriv 2 q0 z + ε ^ 2 * iteratedDeriv 2 q1 z := by
    have hfun : (fun s ↦ q0 s + ε ^ 2 * q1 s) = q0 + fun s ↦ ε ^ 2 * q1 s := rfl
    rw [hfun, iteratedDeriv_add (hq0.of_le (by norm_num)).contDiffAt
      (contDiffAt_const.mul (hq1.of_le (by norm_num)).contDiffAt),
      iteratedDeriv_const_mul_field]
  have hd4 : iteratedDeriv 4 (fun s ↦ q0 s + ε ^ 2 * q1 s) z =
      iteratedDeriv 4 q0 z + ε ^ 2 * iteratedDeriv 4 q1 z := by
    have hfun : (fun s ↦ q0 s + ε ^ 2 * q1 s) = q0 + fun s ↦ ε ^ 2 * q1 s := rfl
    rw [hfun, iteratedDeriv_add hq0.contDiffAt (contDiffAt_const.mul hq1.contDiffAt),
      iteratedDeriv_const_mul_field]
  have hnorm : (‖((q0 z + ε ^ 2 * q1 z : ℝ) : ℂ)‖) ^ 2 = (q0 z + ε ^ 2 * q1 z) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [taylorEvenSum_def, hIcc, Finset.sum_pair (by decide), hd2, hd4, hnorm,
    outerSeriesNonlinearCoeff1]
  norm_num [Nat.factorial]; rw [← beta_sq hμ]; ring

private lemma contDiff_q0R (μ z0 : ℝ) : ContDiff ℝ 4 (q0R μ z0) := by
  rw [show q0R μ z0 = fun s ↦ Real.sqrt 2 * Real.sech ((s - z0) / beta μ)
      from funext (q0R_def μ z0)]
  exact contDiff_const.mul
    (Real.contDiff_sech.comp ((contDiff_id.sub contDiff_const).div_const _))

private lemma contDiff_q1R (μ z0 : ℝ) : ContDiff ℝ 4 (q1R μ z0) := by
  have hfun : q1R μ z0 = fun s ↦
      ((1 + 16 * μ) * (9 * beta μ - 7 * beta μ * Real.cosh (2 * ((s - z0) / beta μ)) +
        (s - z0) * Real.sinh (2 * ((s - z0) / beta μ)))) *
        (Real.sech ((s - z0) / beta μ)) ^ 3 / (24 * (beta μ) ^ 5 * Real.sqrt 2) := by
    ext s; rw [q1R_def, Real.sech_def]; ring
  rw [hfun]
  have harg : ContDiff ℝ 4 (fun s : ℝ ↦ (s - z0) / beta μ) :=
    (contDiff_id.sub contDiff_const).div_const _
  have h2arg : ContDiff ℝ 4 (fun s : ℝ ↦ 2 * ((s - z0) / beta μ)) := contDiff_const.mul harg
  have hnum : ContDiff ℝ 4 (fun s : ℝ ↦
      (1 + 16 * μ) * (9 * beta μ - 7 * beta μ * Real.cosh (2 * ((s - z0) / beta μ)) +
        (s - z0) * Real.sinh (2 * ((s - z0) / beta μ)))) :=
    contDiff_const.mul
      ((contDiff_const.sub (contDiff_const.mul (Real.contDiff_cosh.comp h2arg))).add
        ((contDiff_id.sub contDiff_const).mul (Real.contDiff_sinh.comp h2arg)))
  exact (hnum.mul ((Real.contDiff_sech.comp harg).pow 3)).div_const _

/-- For `-1 / 4 < μ`, substituting the two-term outer soliton ansatz `q₀(z) + ε² q₁(z)` into the
truncated NNN equation leaves an `O(ε⁴)` residual as `ε → 0`. -/
theorem outerSeries_soliton_twoTerm_isBigO {μ : ℝ} (hμ : -1 / 4 < μ) (z0 z : ℝ) :
    (fun ε : ℝ ↦
      taylorEvenSum μ ε 2 (fun s ↦ q0R μ z0 s + ε ^ 2 * q1R μ z0 s) z +
        ((‖((q0R μ z0 z + ε ^ 2 * q1R μ z0 z : ℝ) : ℂ)‖) ^ 2 - 1) *
          (q0R μ z0 z + ε ^ 2 * q1R μ z0 z)) =O[nhds 0]
      fun ε : ℝ ↦ ε ^ 4 := by
  have hident : ∀ ε : ℝ,
      taylorEvenSum μ ε 2 (fun s ↦ q0R μ z0 s + ε ^ 2 * q1R μ z0 s) z +
        ((‖((q0R μ z0 z + ε ^ 2 * q1R μ z0 z : ℝ) : ℂ)‖) ^ 2 - 1) *
          (q0R μ z0 z + ε ^ 2 * q1R μ z0 z) =
        ε ^ 4 * ((1 + 16 * μ) * (1 / 12 : ℝ) * iteratedDeriv 4 (q1R μ z0) z +
          3 * q0R μ z0 z * (q1R μ z0 z) ^ 2 + ε ^ 2 * (q1R μ z0 z) ^ 3) := by
    intro ε
    rw [outerSeries_twoTerm_balance hμ.le (contDiff_q0R μ z0) (contDiff_q1R μ z0) z ε]
    have hd0 : iteratedDeriv 2 (q0R μ z0) z = deriv (deriv (q0R μ z0)) z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : iteratedDeriv 2 (q1R μ z0) z = deriv (deriv (q1R μ z0)) z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hd0, hd1, q0R_solves_leading_ode hμ z0 z, q1R_solves_ode hμ z0 z]; ring
  simp_rw [hident]
  let a : ℝ := (1 + 16 * μ) * (1 / 12 : ℝ) * iteratedDeriv 4 (q1R μ z0) z +
    3 * q0R μ z0 z * (q1R μ z0 z) ^ 2
  let b : ℝ := (q1R μ z0 z) ^ 3
  have htend : Tendsto (fun ε : ℝ ↦ a + ε ^ 2 * b) (nhds 0) (nhds (a + 0 ^ 2 * b)) :=
    (by fun_prop : Continuous (fun ε : ℝ ↦ a + ε ^ 2 * b)).tendsto 0
  simpa [a, b] using (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 4) (nhds 0)).mul
    (htend.isBigO_one ℝ)

/-- Disproof of the printed `2 q₀² |q_j| + (q₀² - 1) q_j` term in `\eqref{e:recur}` (line 225):
at `μ = -1 / 8`, `z0 = 0`, `z = 0`, `q₁(0) < 0`, so the printed `|q₁|` coefficient differs from
`(3 q₀² - 1) q₁` and violates the `j = 1` ODE. -/
theorem outerSeriesRec_printed_abs_ne :
    q1R (-1 / 8) 0 0 < 0 ∧
      2 * (q0R (-1 / 8) 0 0) ^ 2 * |q1R (-1 / 8) 0 0| +
          ((q0R (-1 / 8) 0 0) ^ 2 - 1) * q1R (-1 / 8) 0 0 ≠
        (3 * (q0R (-1 / 8) 0 0) ^ 2 - 1) * q1R (-1 / 8) 0 0 ∧
      (beta (-1 / 8)) ^ 2 * deriv (deriv (q1R (-1 / 8) 0)) 0 +
          (1 + 16 * (-1 / 8 : ℝ)) * (1 / 12 : ℝ) * iteratedDeriv 4 (q0R (-1 / 8) 0) 0 +
          (2 * (q0R (-1 / 8) 0 0) ^ 2 * |q1R (-1 / 8) 0 0| +
            ((q0R (-1 / 8) 0 0) ^ 2 - 1) * q1R (-1 / 8) 0 0) ≠ 0 := by
  have hμ : (-1 / 4 : ℝ) < -1 / 8 := by norm_num
  have hq0 : q0R (-1 / 8) 0 0 = Real.sqrt 2 := by rw [q0R_def]; simp
  have hq0_sq : (q0R (-1 / 8) 0 0) ^ 2 = 2 := by rw [hq0]; exact Real.sq_sqrt (by norm_num)
  have hq1_neg : q1R (-1 / 8) 0 0 < 0 := by
    have hb_pos : 0 < beta (-1 / 8) := beta_pos hμ
    have hq1_eq : q1R (-1 / 8) 0 0 = -beta (-1 / 8) / (12 * (beta (-1 / 8)) ^ 5 * Real.sqrt 2) := by
      rw [q1R_def]; norm_num; ring
    rw [hq1_eq]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hb_pos) (by positivity)
  have hdiff :
      (2 * (q0R (-1 / 8) 0 0) ^ 2 * |q1R (-1 / 8) 0 0| +
          ((q0R (-1 / 8) 0 0) ^ 2 - 1) * q1R (-1 / 8) 0 0) -
        (3 * (q0R (-1 / 8) 0 0) ^ 2 - 1) * q1R (-1 / 8) 0 0 = -8 * q1R (-1 / 8) 0 0 := by
    rw [abs_of_neg hq1_neg, hq0_sq]; ring
  have hdiff_ne : -8 * q1R (-1 / 8) 0 0 ≠ 0 := by linarith
  refine ⟨hq1_neg, sub_ne_zero.mp (by rw [hdiff]; exact hdiff_ne), ?_⟩
  have hode := q1R_solves_ode hμ 0 0
  intro h; apply hdiff_ne; linarith

private lemma outerTruncPoly_coeff_two_mul (q : ℕ → ℝ) {j N : ℕ} (hjN : j ≤ N) :
    (outerTruncPoly q N).coeff (2 * j) = q j := by
  rw [outerTruncPoly_def, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp [Polynomial.coeff_X_pow]
  · intro k _ hkj; simp [Polynomial.coeff_X_pow, show 2 * j ≠ 2 * k by omega]
  · intro hjmem; exact False.elim (hjmem (Finset.mem_range.mpr (by omega)))

/-- General `O(ε^{2j})` cubic coefficient extraction for the truncated outer asymptotic series
`q(ε) = ∑_{k=0}^N q_k ε^{2k}`: for every `1 ≤ j ≤ N`, the `ε^{2j}` coefficient of `q³ - q`
equals `(3 q₀² - 1) q_j` plus the lower-order cubic convolution sum over `k₁ + k₂ + k₃ = j` with
`k₁, k₂, k₃ < j` (`\eqref{e:recur}`, line 229). -/
theorem outerTruncPoly_cube_sub_coeff (q : ℕ → ℝ) {j N : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    ((outerTruncPoly q N) ^ 3 - outerTruncPoly q N).coeff (2 * j) =
      (3 * (q 0) ^ 2 - 1) * q j +
        ∑ x ∈ (Finset.range j ×ˢ Finset.range j ×ˢ Finset.range j).filter
          (fun x ↦ x.1 + x.2.1 + x.2.2 = j), q x.1 * q x.2.1 * q x.2.2 := by
  have hpow3 : (outerTruncPoly q N) ^ 3 =
      ∑ k1 ∈ Finset.range (N + 1), ∑ k2 ∈ Finset.range (N + 1), ∑ k3 ∈ Finset.range (N + 1),
        Polynomial.C (q k1 * q k2 * q k3) * Polynomial.X ^ (2 * (k1 + k2 + k3)) := by
    rw [show (outerTruncPoly q N) ^ 3 =
        outerTruncPoly q N * (outerTruncPoly q N * outerTruncPoly q N) by ring,
      outerTruncPoly_def]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k1 _ ↦ Finset.sum_congr rfl fun k2 _ ↦
      Finset.sum_congr rfl fun k3 _ ↦ ?_
    rw [Polynomial.C.map_mul, Polynomial.C.map_mul, mul_add, mul_add, pow_add, pow_add]; ring
  let SN := (Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
    (fun x ↦ x.1 + x.2.1 + x.2.2 = j)
  let Sj := (Finset.range j ×ˢ Finset.range j ×ˢ Finset.range j).filter
    (fun x ↦ x.1 + x.2.1 + x.2.2 = j)
  let B : Finset (ℕ × ℕ × ℕ) := {(j, 0, 0), (0, j, 0), (0, 0, j)}
  have hcoeff3 : ((outerTruncPoly q N) ^ 3).coeff (2 * j) =
      ∑ x ∈ SN, q x.1 * q x.2.1 * q x.2.2 := by
    rw [hpow3]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    dsimp [SN]; rw [Finset.sum_filter]; simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k1 _ ↦ Finset.sum_congr rfl fun k2 _ ↦
      Finset.sum_congr rfl fun k3 _ ↦ ?_
    split_ifs with h1 h2 h2 <;> [ring; omega; omega; simp]
  have hSN_eq : SN = B ∪ Sj := by
    ext ⟨k1, k2, k3⟩
    simp only [SN, Sj, B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hk1, hk2, hk3⟩, hsum⟩
      by_cases h1 : k1 = j
      · left; left; exact ⟨h1, by omega, by omega⟩
      · by_cases h2 : k2 = j
        · left; right; left; exact ⟨by omega, h2, by omega⟩
        · by_cases h3 : k3 = j
          · left; right; right; exact ⟨by omega, by omega, h3⟩
          · right; exact ⟨⟨by omega, by omega, by omega⟩, hsum⟩
    · rintro ((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨⟨hk1, hk2, hk3⟩, hsum⟩) <;>
        exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint B Sj := by
    rw [Finset.disjoint_left]; intro x hxB hxSj
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
    simp only [Sj, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxSj
    rcases hxB with rfl | rfl | rfl <;> dsimp at hxSj <;> omega
  have hB_sum : ∑ x ∈ B, q x.1 * q x.2.1 * q x.2.2 = 3 * (q 0) ^ 2 * q j := by
    dsimp [B]
    have h12 : ((j, 0, 0) : ℕ × ℕ × ℕ) ∉ ({(0, j, 0), (0, 0, j)} : Finset (ℕ × ℕ × ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    have h23 : ((0, j, 0) : ℕ × ℕ × ℕ) ≠ (0, 0, j) := by
      simp only [ne_eq, Prod.mk.injEq]; omega
    rw [Finset.sum_insert h12, Finset.sum_pair h23]; ring
  rw [Polynomial.coeff_sub, hcoeff3, outerTruncPoly_coeff_two_mul q hjN, hSN_eq,
    Finset.sum_union hdisj, hB_sum]
  dsimp [Sj]; ring

/-- For any nonzero leading profile value `q₀ ≠ 0` and any order `j ≥ 1` with `q_j < 0`, the
printed `2 q₀² |q_j| + (q₀² - 1) q_j` coefficient in `\eqref{e:recur}` (line 225) differs from the
true real linearization `(3 q₀² - 1) q_j`. -/
theorem outerSeriesRec_printed_abs_ne_of_neg {q0 qj : ℝ} (hq0 : q0 ≠ 0) (hqj : qj < 0) :
    2 * q0 ^ 2 * |qj| + (q0 ^ 2 - 1) * qj ≠ (3 * q0 ^ 2 - 1) * qj := by
  rw [abs_of_neg hqj]
  have hsq : 0 < q0 ^ 2 := sq_pos_of_ne_zero hq0
  intro h; nlinarith

end

end Papers.arxiv_2506_21120
