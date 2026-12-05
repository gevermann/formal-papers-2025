module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Poggioni, Didier Clamond, Yves
   D'Angelo, "A new class of finite difference methods: The zigzag schemes", arXiv:2505.17969
   (v1), https://arxiv.org/abs/2505.17969v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import Papers.arxiv_2505_17969.ClassicalSchemes
public import Papers.arxiv_2505_17969.ZigzagSigma

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Von Neumann Stability Analysis: Explicit Euler and Classical RK2 Schemes

Formalization of Sections 5.1 and 5.2.1–5.2.3 of Poggioni,
Clamond, and D'Angelo (`arXiv:2505.17969v1`), establishing the exact traveling-wave solution and
semi-discrete Fourier-mode reduction for the linear advection equation $u_t + c u_x = 0$, together
with exact von Neumann stability intervals and unconditional instability results under explicit
Euler and second-order Runge–Kutta (RK2) time integration coupled with centred, forward, and
second-order zigzag spatial discretizations (with zigzag RK2 orders $N = 2, 3, 4$ in
`Papers.arxiv_2505_17969.ZigzagRK2Stability`).

## Main declarations

* `Papers.arxiv_2505_17969.advection_travelingWave_pde`,
  `Papers.arxiv_2505_17969.semiDiscrete_fourier_ansatz`: exact traveling-wave solution
  $u(t, x) = u_0(x - c t)$ of $u_t + c u_x = 0$ and semi-discrete Fourier-mode reduction
  $u(t, x) = U(t) e^{i k x}$ to $U'(t) + i k c \sigma(k) U(t) = 0$ (Equations (34)–(35)
  `\eqref{T}` and `\eqref{sdT}`).
* `Papers.arxiv_2505_17969.cflNumber`, `Papers.arxiv_2505_17969.scaledWavenumber`,
  `Papers.arxiv_2505_17969.semiDiscreteRate`, `Papers.arxiv_2505_17969.vonNeumannArg`:
  CFL-like stability number $\lambda = c \Delta t / \Delta x$, scaled wavenumber
  $\kappa = k / k_{\max}$, semi-discrete growth rate $A = -i k c \sigma(k)$, and dimensionless
  Runge–Kutta stability argument $\Lambda = -i \pi \lambda \kappa \sigma(\kappa)$ (Equations
  (35)–(48) `\eqref{sdT}`–`\eqref{VonN2}`).
* `Papers.arxiv_2505_17969.eulerAmplification`, `Papers.arxiv_2505_17969.IsEulerStable`,
  `Papers.arxiv_2505_17969.rk2MidpointTableau`,
  `Papers.arxiv_2505_17969.rk2MidpointTableau_stabilityFunction`,
  `Papers.arxiv_2505_17969.rk2Amplification`, `Papers.arxiv_2505_17969.IsRK2Stable`:
  explicit Euler and RK2 amplification factors connected to `forwardEulerTableau.stabilityFunction`
  and `heunTableau.stabilityFunction` (Figures 4–5 `\label{figeul1}`, and
  Table 2 `\label{ButcherTab}`).
* `Papers.arxiv_2505_17969.forwardSigma_one_eq`, `Papers.arxiv_2505_17969.forwardSigma_two_eq`,
  `Papers.arxiv_2505_17969.forwardSigma_three_eq`: explicit complex-exponential formulas for the
  first-, second-, and third-order forward $\sigma$-factors (Equations (40) `\eqref{FD1}`, (42)
  `\eqref{FD2}`, and (55) `\eqref{2}`).
* `Papers.arxiv_2505_17969.centred_euler_unstable`,
  `Papers.arxiv_2505_17969.forward1_euler_stable_iff`,
  `Papers.arxiv_2505_17969.forward2_euler_unstable`,
  `Papers.arxiv_2505_17969.zigzag2_euler_unstable`: Section 5.1 explicit Euler stability
  characterizations ($\lambda = 0$ for centred, forward 2, and zigzag 2; $\lambda \in [-1, 0]$ for
  forward 1).
* `Papers.arxiv_2505_17969.centred_rk2_unstable`,
  `Papers.arxiv_2505_17969.forward1_rk2_stable_iff`,
  `Papers.arxiv_2505_17969.forward2_rk2_stable_iff`,
  `Papers.arxiv_2505_17969.forward3_rk2_unstable`: Sections 5.2.1–5.2.3 RK2 stability
  intervals ($\lambda = 0$ for centred and forward 3; $[-1, 0]$ for forward 1; $[-1/2, 0]$ for
  forward 2).

## Source correspondence

`zigzag.tex` (`arXiv:2505.17969v1`):
* Section 5 preamble (`\label{S4}`, Equations (34)–(35) `\eqref{T}` and
  `\eqref{sdT}`): `advection_travelingWave_pde`, `semiDiscrete_fourier_ansatz`, `semiDiscreteRate`,
  `cflNumber`, `scaledWavenumber`, `vonNeumannArg`, `dt_mul_semiDiscreteRate_eq`.
* Section 5.1 (Figure 4 `\label{figeul1}`, Equations (36)–(45) including
  `\eqref{E1}`–`\eqref{cond2}`, `\eqref{FD1}`, `\eqref{FD2}`, and Figure 6 `\label{EulerStabTab}`):
  `eulerAmplification`, `IsEulerStable`, `normSq_eulerAmplification_of_real`,
  `centred_euler_unstable`, `forwardSigma_one_eq`, `forward1_euler_stable_iff`,
  `forwardSigma_two_eq`, `forward2_euler_unstable`, `zigzag2_euler_unstable`.
* Sections 5.2.1–5.2.3 (Table 2 `\label{ButcherTab}`, Figure 5 `\label{figRK2stab}`, Equations
  (46)–(56) including `\eqref{RK2_1}`–`\eqref{VonN2}`, `\eqref{condFD2RK2}`, `\eqref{2}`, and
  Figure 7 `\label{RK2StabTab}`): `rk2MidpointTableau`, `rk2MidpointTableau_stabilityFunction`,
  `rk2Amplification`, `IsRK2Stable`, `normSq_rk2Amplification_of_real`, `centred_rk2_unstable`,
  `forward1_rk2_stable_iff`, `forward2_rk2_stable_iff`, `forwardSigma_three_eq`,
  `forward3_rk2_unstable`.

## Formalization Notes

None in Sections 5.1 and 5.2.1–5.2.3.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2505_17969

/-! ### Dimensionless Parameters, Advection Reduction, and Amplification Factors -/

/-- The CFL-like stability number `\lambda = c \Delta t / \Delta x`. -/
noncomputable def cflNumber (c dt dx : ℝ) : ℝ :=
  c * dt / dx

/-- Definitional unfolding of `cflNumber`. -/
lemma cflNumber_def (c dt dx : ℝ) : cflNumber c dt dx = c * dt / dx := rfl

/-- The scaled wavenumber `\kappa = k / k_{\max}` with `k_{\max} = \pi / \Delta x`. -/
noncomputable def scaledWavenumber (k dx : ℝ) : ℝ :=
  k / nyquistWavenumber dx

/-- Definitional unfolding of `scaledWavenumber`. -/
lemma scaledWavenumber_def (k dx : ℝ) :
    scaledWavenumber k dx = k / nyquistWavenumber dx := rfl

/-- The semi-discrete Fourier growth rate `A = -i k c \sigma(k)` in `U_t = A U`. -/
def semiDiscreteRate (c k : ℝ) (σ : ℂ) : ℂ :=
  -Complex.I * (k : ℂ) * (c : ℂ) * σ

/-- Definitional unfolding of `semiDiscreteRate`. -/
lemma semiDiscreteRate_def (c k : ℝ) (σ : ℂ) :
    semiDiscreteRate c k σ = -Complex.I * (k : ℂ) * (c : ℂ) * σ := rfl

/-- Exact traveling-wave solution `u(t, x) = u₀(x - c t)` of the one-dimensional linear advection
equation `u_t + c u_x = 0` with initial datum `u(0, x) = u₀(x)`. -/
theorem advection_travelingWave_pde {u₀ : ℝ → ℂ} (hu₀ : Differentiable ℝ u₀) (c t x : ℝ) :
    (fun s y ↦ u₀ (y - c * s)) 0 x = u₀ x ∧
      deriv (fun s ↦ u₀ (x - c * s)) t + (c : ℂ) * deriv (fun y ↦ u₀ (y - c * t)) x = 0 := by
  refine ⟨by simp, ?_⟩
  have hdt : HasDerivAt (fun s ↦ u₀ (x - c * s))
      ((0 - c * 1 : ℝ) • deriv u₀ (x - c * t)) t :=
    (hu₀ (x - c * t)).hasDerivAt.scomp t
      ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c))
  have hdx_deriv : HasDerivAt (fun y ↦ u₀ (y - c * t))
      ((1 : ℝ) • deriv u₀ (x - c * t)) x :=
    (hu₀ (x - c * t)).hasDerivAt.scomp x ((hasDerivAt_id x).sub_const (c * t))
  rw [hdt.deriv, hdx_deriv.deriv, Complex.real_smul, one_smul]
  push_cast
  ring

/-- Semi-discrete Fourier-mode reduction: for any `ℂ`-linear spatial derivative approximation `D`
acting on pure Fourier modes `z ↦ exp(i k z)` with spectral transfer factor `σ`, substituting
`u(t, x) = U(t) exp(i k x)` into `u_t + c D(u) = 0` yields
`(U'(t) - semiDiscreteRate c k σ * U(t)) exp(i k x)`. -/
theorem semiDiscrete_fourier_ansatz {D : (ℝ → ℂ) → ℝ → ℂ} {k : ℝ} {σ : ℂ}
    (hlin : ∀ (a : ℂ) (f : ℝ → ℂ) (y : ℝ), D (fun z ↦ a * f z) y = a * D f y)
    (hmode : ∀ y : ℝ,
      D (fun z ↦ Complex.exp (Complex.I * (k : ℂ) * (z : ℂ))) y =
        Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * σ)
    {U : ℝ → ℂ} {t : ℝ} (hU : DifferentiableAt ℝ U t) (c x : ℝ) :
    deriv (fun s ↦ U s * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) t +
        (c : ℂ) * D (fun y ↦ U t * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) x =
      (deriv U t - semiDiscreteRate c k σ * U t) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  have hdt :
      deriv (fun s ↦ U s * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) t =
        deriv U t * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) :=
    (hU.hasDerivAt.mul_const _).deriv
  rw [hdt, hlin, hmode, semiDiscreteRate_def]
  ring

/-- The dimensionless stability argument `\Lambda = -i \pi \lambda \kappa \sigma(\kappa)`. -/
noncomputable def vonNeumannArg (lam kappa : ℝ) (σ : ℂ) : ℂ :=
  -Complex.I * Real.pi * (lam : ℂ) * (kappa : ℂ) * σ

/-- Definitional unfolding of `vonNeumannArg`. -/
lemma vonNeumannArg_def (lam kappa : ℝ) (σ : ℂ) :
    vonNeumannArg lam kappa σ = -Complex.I * Real.pi * (lam : ℂ) * (kappa : ℂ) * σ := rfl

/-- Linking identity `\Delta t \cdot A = -i \pi \lambda \kappa \sigma` for `\Delta x ≠ 0`. -/
lemma dt_mul_semiDiscreteRate_eq {c dt dx k : ℝ} (hdx : dx ≠ 0) (σ : ℂ) :
    (dt : ℂ) * semiDiscreteRate c k σ =
      vonNeumannArg (cflNumber c dt dx) (scaledWavenumber k dx) σ := by
  simp only [semiDiscreteRate, vonNeumannArg, cflNumber, scaledWavenumber, nyquistWavenumber_def]
  have hdxc : (dx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdx
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hdxc, hpic]

private lemma forwardEulerTableau_stabilityFunction (z : ℂ) :
    forwardEulerTableau.stabilityFunction z = 1 + z := by
  have hpencil : forwardEulerTableau.stabilityPencil z = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [forwardEulerTableau_def]
  rw [forwardEulerTableau.stabilityFunction_of_det_ne_zero (by simp [hpencil]), hpencil, inv_one]
  simp [dotProduct, Matrix.mulVec, forwardEulerTableau_def]

/-- Explicit Euler amplification factor `G(\lambda, \kappa) = R_{\mathrm{FE}}(\Lambda)` evaluated
via `forwardEulerTableau.stabilityFunction`. -/
noncomputable def eulerAmplification (lam kappa : ℝ) (σ : ℂ) : ℂ :=
  forwardEulerTableau.stabilityFunction (vonNeumannArg lam kappa σ)

/-- Definitional unfolding of `eulerAmplification`. -/
lemma eulerAmplification_def (lam kappa : ℝ) (σ : ℂ) :
    eulerAmplification lam kappa σ =
      forwardEulerTableau.stabilityFunction (vonNeumannArg lam kappa σ) := rfl

/-- Closed-form expression `G(\lambda, \kappa) = 1 - i \pi \lambda \kappa \sigma` for the
explicit Euler amplification factor. -/
theorem eulerAmplification_eq (lam kappa : ℝ) (σ : ℂ) :
    eulerAmplification lam kappa σ =
      1 - Complex.I * Real.pi * (lam : ℂ) * (kappa : ℂ) * σ := by
  rw [eulerAmplification, forwardEulerTableau_stabilityFunction, vonNeumannArg]
  ring

/-- Von Neumann stability predicate for explicit Euler: `|G(\lambda, \kappa)| \le 1` for all
scaled wavenumbers `|\kappa| \le 1`. -/
def IsEulerStable (lam : ℝ) (σ : ℝ → ℂ) : Prop :=
  ∀ kappa : ℝ, |kappa| ≤ 1 → ‖eulerAmplification lam kappa (σ kappa)‖ ≤ 1

/-- Explicit Euler von Neumann stability holds if and only if `‖G(\lambda, \kappa)‖ \le 1` for all
`|\kappa| \le 1`. -/
@[simp] theorem isEulerStable_iff (lam : ℝ) (σ : ℝ → ℂ) :
    IsEulerStable lam σ ↔
      ∀ kappa : ℝ, |kappa| ≤ 1 → ‖eulerAmplification lam kappa (σ kappa)‖ ≤ 1 := Iff.rfl

/-- Two-stage explicit midpoint Runge–Kutta Butcher tableau with nodes `[0, 1/2]`, matrix
`[[0, 0], [1/2, 0]]`, and weights `[0, 1]`. -/
noncomputable def rk2MidpointTableau : ButcherTableau 2 where
  nodes := ![0, 1 / 2]
  matrix := ![![0, 0], ![1 / 2, 0]]
  weights := ![0, 1]

/-- The two-stage explicit midpoint tableau has the universal second-order Runge–Kutta stability
polynomial `R(z) = 1 + z + z^2 / 2`, coinciding with `heunTableau.stabilityFunction`. -/
theorem rk2MidpointTableau_stabilityFunction (z : ℂ) :
    rk2MidpointTableau.stabilityFunction z = 1 + z + z ^ 2 / 2 := by
  have hpencil : rk2MidpointTableau.stabilityPencil z =
      Matrix.of ![![(1 : ℂ), 0], ![-z * (1 / 2 : ℂ), 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rk2MidpointTableau]
  have hdet : (rk2MidpointTableau.stabilityPencil z).det = 1 := by
    rw [hpencil, Matrix.det_fin_two]
    simp
  have hinv : (rk2MidpointTableau.stabilityPencil z)⁻¹ =
      Matrix.of ![![(1 : ℂ), 0], ![z * (1 / 2 : ℂ), 1]] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hpencil]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [rk2MidpointTableau.stabilityFunction_of_det_ne_zero (by simp [hdet]), hinv]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, rk2MidpointTableau]
  ring

/-- Second-order Runge–Kutta (RK2) amplification factor
`G(\lambda, \kappa) = R_{\mathrm{RK2}}(\Lambda)` evaluated via `heunTableau.stabilityFunction`. -/
noncomputable def rk2Amplification (lam kappa : ℝ) (σ : ℂ) : ℂ :=
  heunTableau.stabilityFunction (vonNeumannArg lam kappa σ)

/-- Definitional unfolding of `rk2Amplification`. -/
lemma rk2Amplification_def (lam kappa : ℝ) (σ : ℂ) :
    rk2Amplification lam kappa σ =
      heunTableau.stabilityFunction (vonNeumannArg lam kappa σ) := rfl

/-- Closed-form expression
`G(\lambda, \kappa) = 1 - i \pi \lambda \kappa \sigma - \frac{1}{2} (\pi \lambda \kappa \sigma)^2`
for the RK2 amplification factor. -/
theorem rk2Amplification_eq (lam kappa : ℝ) (σ : ℂ) :
    rk2Amplification lam kappa σ =
      1 - Complex.I * Real.pi * (lam : ℂ) * (kappa : ℂ) * σ -
        (1 / 2 : ℂ) * ((Real.pi : ℂ) * (kappa : ℂ) * (lam : ℂ) * σ) ^ 2 := by
  rw [rk2Amplification, heunTableau_stabilityFunction, vonNeumannArg]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hI2]
  ring

/-- Von Neumann stability predicate for RK2: `|G(\lambda, \kappa)| \le 1` for all scaled
wavenumbers `|\kappa| \le 1`. -/
def IsRK2Stable (lam : ℝ) (σ : ℝ → ℂ) : Prop :=
  ∀ kappa : ℝ, |kappa| ≤ 1 → ‖rk2Amplification lam kappa (σ kappa)‖ ≤ 1

/-- RK2 von Neumann stability holds if and only if `‖G(\lambda, \kappa)‖ \le 1` for all
`|\kappa| \le 1`. -/
@[simp] theorem isRK2Stable_iff (lam : ℝ) (σ : ℝ → ℂ) :
    IsRK2Stable lam σ ↔
      ∀ kappa : ℝ, |kappa| ≤ 1 → ‖rk2Amplification lam kappa (σ kappa)‖ ≤ 1 := Iff.rfl

/-! ### Universal Norm-Squared Identities and Exponential $\sigma$-Factor Helpers -/

private lemma norm_le_one_iff_normSq_le_one (z : ℂ) :
    ‖z‖ ≤ 1 ↔ Complex.normSq z ≤ 1 := by
  rw [← Complex.sq_norm]
  constructor
  · intro h
    nlinarith [norm_nonneg z]
  · intro h
    nlinarith [norm_nonneg z]

private lemma normSq_euler_sub_one (w : ℂ) :
    Complex.normSq (1 + w) - 1 = 2 * w.re + Complex.normSq w := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
    zero_add]
  ring

private lemma normSq_rk2_sub_one (w : ℂ) :
    Complex.normSq (1 + w + w ^ 2 / 2) - 1 =
      2 * w.re + 2 * w.re ^ 2 + w.re * Complex.normSq w +
        (1 / 4) * Complex.normSq w ^ 2 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
    zero_add, sq, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

private lemma sin_pow_even_of_sq_add_sq_eq_one {s c : ℝ} (h : s ^ 2 + c ^ 2 = 1) :
    s ^ 2 = 1 - c ^ 2 ∧ s ^ 4 = (1 - c ^ 2) ^ 2 ∧ s ^ 6 = (1 - c ^ 2) ^ 3 := by
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linear_combination h
  have hs4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by
    calc
      s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (1 - c ^ 2) ^ 2 := by rw [hs2]
  have hs6 : s ^ 6 = (1 - c ^ 2) ^ 3 := by
    calc
      s ^ 6 = (s ^ 2) ^ 3 := by ring
      _ = (1 - c ^ 2) ^ 3 := by rw [hs2]
  exact ⟨hs2, hs4, hs6⟩

private lemma exp_I_pi_mul_eq (kappa : ℝ) :
    Complex.exp (Complex.I * Real.pi * (kappa : ℂ)) =
      Complex.exp (((Real.pi * kappa : ℝ) : ℂ) * Complex.I) := by
  congr 1; push_cast; ring

private lemma exp_two_I_pi_mul_eq (kappa : ℝ) :
    Complex.exp (2 * Complex.I * Real.pi * (kappa : ℂ)) =
      Complex.exp (((Real.pi * kappa : ℝ) : ℂ) * Complex.I) ^ 2 := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma exists_cos_eq_one_sub {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∃ kappa : ℝ, |kappa| ≤ 1 ∧ kappa ≠ 0 ∧ Real.cos (Real.pi * kappa) = 1 - u := by
  let θ := Real.arccos (1 - u)
  have hlo : -1 ≤ 1 - u := by linarith
  have hhi : 1 - u ≤ 1 := by linarith
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr (by linarith)
  have hθ_le : θ ≤ Real.pi := Real.arccos_le_pi _
  refine ⟨θ / Real.pi, ?_, ?_, ?_⟩
  · rw [abs_of_pos (div_pos hθ_pos Real.pi_pos), div_le_one Real.pi_pos]
    exact hθ_le
  · exact div_ne_zero hθ_pos.ne' Real.pi_ne_zero
  · rw [mul_div_cancel₀ _ Real.pi_ne_zero]
    exact Real.cos_arccos hlo hhi

private lemma forwardBackwardSigma_one_term_exp_I (kmax k : ℝ) {j : ℕ} (hj : 1 ≤ j)
    (hkmax : kmax ≠ 0) (hk : k ≠ 0) :
    ((Real.sinc ((j : ℝ) * Real.pi * k / kmax) : ℂ) +
      ((1 : ℝ) : ℂ) * Complex.I *
        (((1 - Real.cos ((j : ℝ) * Real.pi * k / kmax)) /
          ((j : ℝ) * Real.pi * k / kmax) : ℝ) : ℂ)) =
      (Complex.exp ((j : ℂ) * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) - 1) /
        ((j : ℂ) * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) := by
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg_ne : (j : ℝ) * Real.pi * k / kmax ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hj_ne Real.pi_ne_zero) hk) hkmax
  simp only [Real.sinc_of_ne_zero harg_ne, Complex.ofReal_div, Complex.ofReal_sin,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cos]
  have hexp :
      Complex.exp ((j : ℂ) * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) =
        Complex.exp ((((j : ℝ) * Real.pi * k / kmax : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hjc : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  field_simp [hjc, hpic, hkc, hkmaxc]
  ring_nf
  rw [hI2]
  ring

/-- Explicit complex-exponential formula for the first-order forward finite difference
`\sigma`-factor when `kmax ≠ 0` and `k ≠ 0`. -/
theorem forwardSigma_one_eq {kmax k : ℝ} (hkmax : kmax ≠ 0) (hk : k ≠ 0) :
    forwardBackwardSigma 1 kmax k 1 =
      (Complex.exp (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) - 1) /
        (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) := by
  simp only [forwardBackwardSigma_def, Icc_self, sum_singleton]
  rw [forwardBackwardSigma_one_term_exp_I kmax k le_rfl hkmax hk]
  have hf1 : forwardCoeff 1 1 = 1 := by simp [forwardCoeff_def]
  rw [hf1]
  simp

/-- Explicit complex-exponential formula for the second-order forward finite difference
`\sigma`-factor when `kmax ≠ 0` and `k ≠ 0`. -/
theorem forwardSigma_two_eq {kmax k : ℝ} (hkmax : kmax ≠ 0) (hk : k ≠ 0) :
    forwardBackwardSigma 1 kmax k 2 =
      Complex.I *
        (Complex.exp (2 * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) -
          4 * Complex.exp (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) + 3) /
        (2 * Real.pi * (k : ℂ) / (kmax : ℂ)) := by
  have hIcc2 : Icc 1 2 = {1, 2} := by decide
  simp only [forwardBackwardSigma_def, hIcc2]
  rw [Finset.sum_pair (by norm_num)]
  rw [forwardBackwardSigma_one_term_exp_I kmax k (by omega) hkmax hk,
    forwardBackwardSigma_one_term_exp_I kmax k (by omega) hkmax hk]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  have hf1 : forwardCoeff 2 1 = 2 := by simp [forwardCoeff_def, Nat.factorial]
  have hf2 : forwardCoeff 2 2 = -1 := by simp [forwardCoeff_def, Nat.factorial]; norm_num
  rw [hf1, hf2]
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  field_simp [hpic, hkc, hkmaxc]
  ring_nf
  rw [hI2]
  ring

/-- Explicit complex-exponential formula for the third-order forward finite difference
`\sigma`-factor when `kmax ≠ 0` and `k ≠ 0`. -/
theorem forwardSigma_three_eq {kmax k : ℝ} (hkmax : kmax ≠ 0) (hk : k ≠ 0) :
    forwardBackwardSigma 1 kmax k 3 =
      -Complex.I / (6 * Real.pi * (k : ℂ) / (kmax : ℂ)) *
        (2 * Complex.exp (3 * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) -
          9 * Complex.exp (2 * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) +
          18 * Complex.exp (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) - 11) := by
  have hIcc3 : Icc 1 3 = {1, 2, 3} := by decide
  simp only [forwardBackwardSigma_def, hIcc3]
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by norm_num)]
  rw [forwardBackwardSigma_one_term_exp_I kmax k (by omega) hkmax hk,
    forwardBackwardSigma_one_term_exp_I kmax k (by omega) hkmax hk,
    forwardBackwardSigma_one_term_exp_I kmax k (by omega) hkmax hk]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  have hf1 : forwardCoeff 3 1 = 3 := by simp [forwardCoeff_def, Nat.factorial]; norm_num
  have hf2 : forwardCoeff 3 2 = -3 := by simp [forwardCoeff_def, Nat.factorial]; norm_num
  have hf3 : forwardCoeff 3 3 = 1 := by simp [forwardCoeff_def, Nat.factorial]; norm_num
  rw [hf1, hf2, hf3]
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  field_simp [hpic, hkc, hkmaxc]
  ring_nf
  rw [hI2]
  ring

private lemma forward1_vonNeumannArg (lam : ℝ) {kmax kappa : ℝ} (hkmax : kmax ≠ 0)
    (hkappa : kappa ≠ 0) :
    vonNeumannArg lam kappa (forwardBackwardSigma 1 kmax (kappa * kmax) 1) =
      -(lam : ℂ) * (Complex.exp (Complex.I * Real.pi * (kappa : ℂ)) - 1) := by
  have hk : kappa * kmax ≠ 0 := mul_ne_zero hkappa hkmax
  simp only [vonNeumannArg, forwardBackwardSigma_def, Icc_self, sum_singleton]
  rw [forwardBackwardSigma_one_term_exp_I kmax (kappa * kmax) le_rfl hkmax hk]
  simp only [Nat.cast_one]
  have hf1 : forwardCoeff 1 1 = 1 := by simp [forwardCoeff_def]
  rw [hf1]
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkappac : (kappa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkappa
  have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
  have harg : (1 : ℂ) * Complex.I * Real.pi * ((kappa * kmax : ℝ) : ℂ) / (kmax : ℂ) =
      Complex.I * Real.pi * (kappa : ℂ) := by
    push_cast; field_simp [hkmaxc]
  rw [harg]
  push_cast
  field_simp [hpic, hkappac]

private lemma forward2_vonNeumannArg (lam : ℝ) {kmax kappa : ℝ} (hkmax : kmax ≠ 0)
    (hkappa : kappa ≠ 0) :
    vonNeumannArg lam kappa (forwardBackwardSigma 1 kmax (kappa * kmax) 2) =
      ((lam : ℂ) / 2) *
        (Complex.exp (2 * Complex.I * Real.pi * (kappa : ℂ)) -
          4 * Complex.exp (Complex.I * Real.pi * (kappa : ℂ)) + 3) := by
  have hk : kappa * kmax ≠ 0 := mul_ne_zero hkappa hkmax
  have hIcc2 : Icc 1 2 = {1, 2} := by decide
  simp only [vonNeumannArg, forwardBackwardSigma_def, hIcc2]
  rw [Finset.sum_pair (by norm_num)]
  rw [forwardBackwardSigma_one_term_exp_I kmax (kappa * kmax) (by omega) hkmax hk,
    forwardBackwardSigma_one_term_exp_I kmax (kappa * kmax) (by omega) hkmax hk]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  have hf1 : forwardCoeff 2 1 = 2 := by simp [forwardCoeff_def, Nat.factorial]
  have hf2 : forwardCoeff 2 2 = -1 := by simp [forwardCoeff_def, Nat.factorial]; norm_num
  rw [hf1, hf2]
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkappac : (kappa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkappa
  have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
  have harg1 : (1 : ℂ) * Complex.I * Real.pi * ((kappa * kmax : ℝ) : ℂ) / (kmax : ℂ) =
      Complex.I * Real.pi * (kappa : ℂ) := by
    push_cast; field_simp [hkmaxc]
  have harg2 : (2 : ℂ) * Complex.I * Real.pi * ((kappa * kmax : ℝ) : ℂ) / (kmax : ℂ) =
      2 * Complex.I * Real.pi * (kappa : ℂ) := by
    push_cast; field_simp [hkmaxc]
  rw [harg1, harg2]
  push_cast
  field_simp [hpic, hkappac]
  ring

private lemma forward3_vonNeumannArg (lam : ℝ) {kmax kappa : ℝ} (hkmax : kmax ≠ 0)
    (hkappa : kappa ≠ 0) :
    vonNeumannArg lam kappa (forwardBackwardSigma 1 kmax (kappa * kmax) 3) =
      -((lam : ℂ) / 6) *
        (2 * Complex.exp (3 * Complex.I * Real.pi * (kappa : ℂ)) -
          9 * Complex.exp (2 * Complex.I * Real.pi * (kappa : ℂ)) +
          18 * Complex.exp (Complex.I * Real.pi * (kappa : ℂ)) - 11) := by
  have hk : kappa * kmax ≠ 0 := mul_ne_zero hkappa hkmax
  have hIcc3 : Icc 1 3 = {1, 2, 3} := by decide
  simp only [vonNeumannArg, forwardBackwardSigma_def, hIcc3]
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by norm_num)]
  rw [forwardBackwardSigma_one_term_exp_I kmax (kappa * kmax) (by omega) hkmax hk,
    forwardBackwardSigma_one_term_exp_I kmax (kappa * kmax) (by omega) hkmax hk,
    forwardBackwardSigma_one_term_exp_I kmax (kappa * kmax) (by omega) hkmax hk]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  have hf1 : forwardCoeff 3 1 = 3 := by simp [forwardCoeff_def, Nat.factorial]; norm_num
  have hf2 : forwardCoeff 3 2 = -3 := by simp [forwardCoeff_def, Nat.factorial]; norm_num
  have hf3 : forwardCoeff 3 3 = 1 := by simp [forwardCoeff_def, Nat.factorial]; norm_num
  rw [hf1, hf2, hf3]
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkappac : (kappa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkappa
  have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
  have harg1 : (1 : ℂ) * Complex.I * Real.pi * ((kappa * kmax : ℝ) : ℂ) / (kmax : ℂ) =
      Complex.I * Real.pi * (kappa : ℂ) := by
    push_cast; field_simp [hkmaxc]
  have harg2 : (2 : ℂ) * Complex.I * Real.pi * ((kappa * kmax : ℝ) : ℂ) / (kmax : ℂ) =
      2 * Complex.I * Real.pi * (kappa : ℂ) := by
    push_cast; field_simp [hkmaxc]
  have harg3 : (3 : ℂ) * Complex.I * Real.pi * ((kappa * kmax : ℝ) : ℂ) / (kmax : ℂ) =
      3 * Complex.I * Real.pi * (kappa : ℂ) := by
    push_cast; field_simp [hkmaxc]
  rw [harg1, harg2, harg3]
  push_cast
  field_simp [hpic, hkappac]
  ring

private lemma zigzag2_vonNeumannArg (lam : ℝ) {kmax kappa : ℝ} (hkmax : kmax ≠ 0)
    (hkappa : kappa ≠ 0) :
    vonNeumannArg lam kappa (zigzagSigma 1 kmax (kappa * kmax) 2) =
      ((lam : ℂ) / 6) *
        (Complex.exp (-2 * Complex.I * Real.pi * (kappa : ℂ)) -
          4 * Complex.exp (Complex.I * Real.pi * (kappa : ℂ)) + 3) := by
  have hk : kappa * kmax ≠ 0 := mul_ne_zero hkappa hkmax
  rw [vonNeumannArg, zigzagSigma_two_eq hkmax hk]
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkappac : (kappa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkappa
  have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
  push_cast
  have harg2 : -2 * Complex.I * (Real.pi : ℂ) * ((kappa : ℂ) * (kmax : ℂ)) / (kmax : ℂ) =
      -2 * Complex.I * (Real.pi : ℂ) * (kappa : ℂ) := by
    field_simp [hkmaxc]
  have harg3 : Complex.I * (Real.pi : ℂ) * ((kappa : ℂ) * (kmax : ℂ)) / (kmax : ℂ) =
      Complex.I * (Real.pi : ℂ) * (kappa : ℂ) := by
    field_simp [hkmaxc]
  rw [harg2, harg3]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp [hpic, hkappac, hkmaxc]
  ring_nf
  rw [hI2]
  ring

/-! ### Explicit Euler von Neumann Stability -/

/-- For any real-valued `\sigma`-factor `\sigma_r : ℝ`, the squared modulus of the explicit Euler
amplification factor is `1 + (\pi \lambda \kappa \sigma_r)^2`. -/
theorem normSq_eulerAmplification_of_real (lam kappa σ_r : ℝ) :
    Complex.normSq (eulerAmplification lam kappa (σ_r : ℂ)) =
      1 + (Real.pi * lam * kappa * σ_r) ^ 2 := by
  rw [eulerAmplification_eq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
    Complex.one_im, Complex.mul_im]
  ring

/-- Centred finite difference schemes of every order `N \ge 1` are unconditionally unstable under
explicit Euler time integration (`\lambda = 0` is the unique stable CFL number). -/
theorem centred_euler_unstable {dx : ℝ} (hdx : dx ≠ 0) {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) :
    IsEulerStable lam
      (fun kappa ↦ (centredSigma (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) N : ℂ)) ↔
      lam = 0 := by
  constructor
  · intro hstab
    have hkmax : nyquistWavenumber dx ≠ 0 := div_ne_zero Real.pi_ne_zero hdx
    have hcont : Continuous
        (fun kappa ↦ centredSigma (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) N) := by
      simp only [centredSigma_def]
      fun_prop
    have h0 : centredSigma (nyquistWavenumber dx) (0 * nyquistWavenumber dx) N = 1 := by
      rw [zero_mul]
      exact centredSigma_zero _ hN
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp hcont.continuousAt (1 / 2) (by norm_num)
    let kappa := min (1 / 2) (δ / 2)
    have hkappa_pos : 0 < kappa := lt_min (by norm_num) (by linarith)
    have hkappa_le1 : |kappa| ≤ 1 := by
      rw [abs_of_pos hkappa_pos]
      exact (min_le_left _ _).trans (by norm_num)
    have hkappa_dist : dist kappa 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hkappa_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
    have hsig_ne : centredSigma (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) N ≠ 0 := by
      have hdist := hδ hkappa_dist
      rw [h0, Real.dist_eq] at hdist
      intro hzero
      rw [hzero, zero_sub, abs_neg, abs_one] at hdist
      norm_num at hdist
    have h1 := (norm_le_one_iff_normSq_le_one _).mp (hstab kappa hkappa_le1)
    rw [normSq_eulerAmplification_of_real] at h1
    have hsq : (Real.pi * lam * kappa *
        centredSigma (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) N) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.pi * lam * kappa *
        centredSigma (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) N)]
    have hprod0 := sq_eq_zero_iff.mp hsq
    rcases mul_eq_zero.mp hprod0 with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1' | h2'
        · exact False.elim (Real.pi_ne_zero h1')
        · exact h2'
      · exact False.elim (hkappa_pos.ne' h3)
    · exact False.elim (hsig_ne h4)
  · rintro rfl kappa _
    rw [norm_le_one_iff_normSq_le_one, normSq_eulerAmplification_of_real]
    simp

/-- First-order forward scheme + explicit Euler is conditionally stable if and only if
`-1 \le \lambda \le 0`. -/
theorem forward1_euler_stable_iff {dx : ℝ} (hdx : dx ≠ 0) (lam : ℝ) :
    IsEulerStable lam
      (fun kappa ↦ forwardBackwardSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 1) ↔
      -1 ≤ lam ∧ lam ≤ 0 := by
  have hkmax : nyquistWavenumber dx ≠ 0 := div_ne_zero Real.pi_ne_zero hdx
  have hnormSq : ∀ kappa : ℝ,
      Complex.normSq (eulerAmplification lam kappa
        (forwardBackwardSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 1)) - 1 =
        2 * lam * (1 + lam) * (1 - Real.cos (Real.pi * kappa)) := by
    intro kappa
    by_cases hkappa : kappa = 0
    · subst hkappa
      simp [eulerAmplification, vonNeumannArg]
    · rw [eulerAmplification, forwardEulerTableau_stabilityFunction,
        forward1_vonNeumannArg lam hkmax hkappa, normSq_euler_sub_one]
      have hexp : Complex.exp (Complex.I * Real.pi * (kappa : ℂ)) =
          Complex.exp (((Real.pi * kappa : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.I_re,
        Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.sub_im, Complex.add_im,
        Complex.one_im]
      have hsc : Real.sin (Real.pi * kappa) ^ 2 + Real.cos (Real.pi * kappa) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      linear_combination lam ^ 2 * hsc
  constructor
  · intro hstab
    have hnyq := (norm_le_one_iff_normSq_le_one _).mp (hstab 1 (by simp))
    dsimp only at hnyq
    rw [one_mul] at hnyq
    have h1 := hnormSq 1
    rw [mul_one, one_mul, Real.cos_pi] at h1
    have hprod : 4 * lam * (lam + 1) ≤ 0 := by linarith
    constructor <;> nlinarith
  · rintro ⟨hlo, hhi⟩ kappa _
    rw [norm_le_one_iff_normSq_le_one]
    have h1 := hnormSq kappa
    have hcos : 0 ≤ 1 - Real.cos (Real.pi * kappa) := by
      linarith [Real.cos_le_one (Real.pi * kappa)]
    have hprod : 2 * lam * (1 + lam) * (1 - Real.cos (Real.pi * kappa)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hcos
    linarith

/-- Second-order forward scheme + explicit Euler is unconditionally unstable (`\lambda = 0`). -/
theorem forward2_euler_unstable {dx : ℝ} (hdx : dx ≠ 0) (lam : ℝ) :
    IsEulerStable lam
      (fun kappa ↦ forwardBackwardSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 2) ↔
      lam = 0 := by
  have hkmax : nyquistWavenumber dx ≠ 0 := div_ne_zero Real.pi_ne_zero hdx
  have hnormSq : ∀ kappa : ℝ,
      let u := 1 - Real.cos (Real.pi * kappa)
      Complex.normSq (eulerAmplification lam kappa
        (forwardBackwardSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 2)) - 1 =
        lam * u * (2 * u + lam * (u ^ 3 + (2 - u) * (1 + u) ^ 2)) := by
    intro kappa
    dsimp only
    by_cases hkappa : kappa = 0
    · subst hkappa
      simp [eulerAmplification, vonNeumannArg]
    · rw [eulerAmplification, forwardEulerTableau_stabilityFunction,
        forward2_vonNeumannArg lam hkmax hkappa, normSq_euler_sub_one]
      rw [exp_two_I_pi_mul_eq, exp_I_pi_mul_eq, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [sq, Complex.normSq_apply, Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.sub_re, Complex.I_re, Complex.I_im,
        Complex.mul_im, Complex.div_ofNat_im, Complex.add_im, Complex.sub_im,
        Complex.re_ofNat, Complex.im_ofNat]
      obtain ⟨hs2, hs4, _⟩ :=
        sin_pow_even_of_sq_add_sq_eq_one (Real.sin_sq_add_cos_sq (Real.pi * kappa))
      ring_nf; simp only [hs4, hs2]; ring
  constructor
  · intro hstab
    by_contra hlam
    let u := min (1 / 2) (|lam| / 2)
    have hu_pos : 0 < u := lt_min (by norm_num) (by positivity)
    have hu_le1 : u ≤ 1 := (min_le_left _ _).trans (by norm_num)
    obtain ⟨kappa, hkappa_le, _, hcos⟩ := exists_cos_eq_one_sub hu_pos hu_le1
    have h1 := (norm_le_one_iff_normSq_le_one _).mp (hstab kappa hkappa_le)
    have h2 := hnormSq kappa
    dsimp only at h2
    have hu_eq : 1 - Real.cos (Real.pi * kappa) = u := by linarith
    rw [hu_eq] at h2
    have hquad : 1 < u ^ 3 + (2 - u) * (1 + u) ^ 2 := by nlinarith
    rcases lt_trichotomy lam 0 with hneg | rfl | hpos
    · have habs : |lam| = -lam := abs_of_neg hneg
      have hu_le_lam : u ≤ -lam / 2 := habs ▸ min_le_right _ _
      have hfac : 2 * u + lam * (u ^ 3 + (2 - u) * (1 + u) ^ 2) < 0 := by nlinarith
      have hprod : 0 < lam * u * (2 * u + lam * (u ^ 3 + (2 - u) * (1 + u) ^ 2)) :=
        mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hneg hu_pos) hfac
      linarith
    · exact hlam rfl
    · have hfac : 0 < 2 * u + lam * (u ^ 3 + (2 - u) * (1 + u) ^ 2) := by nlinarith
      have hprod : 0 < lam * u * (2 * u + lam * (u ^ 3 + (2 - u) * (1 + u) ^ 2)) :=
        mul_pos (mul_pos hpos hu_pos) hfac
      linarith
  · rintro rfl kappa _
    rw [norm_le_one_iff_normSq_le_one]
    have h1 := hnormSq kappa
    dsimp only at h1
    linarith

/-- Second-order forward-first zigzag scheme + explicit Euler is unconditionally unstable
(`\lambda = 0`). -/
theorem zigzag2_euler_unstable {dx : ℝ} (hdx : dx ≠ 0) (lam : ℝ) :
    IsEulerStable lam
      (fun kappa ↦ zigzagSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 2) ↔
      lam = 0 := by
  have hkmax : nyquistWavenumber dx ≠ 0 := div_ne_zero Real.pi_ne_zero hdx
  have hnormSq : ∀ kappa : ℝ,
      let u := 1 - Real.cos (Real.pi * kappa)
      Complex.normSq (eulerAmplification lam kappa
        (zigzagSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 2)) - 1 =
        (lam * u / 9) * (6 * u + lam * (u ^ 3 + (2 - u) * (3 - u) ^ 2)) := by
    intro kappa
    dsimp only
    by_cases hkappa : kappa = 0
    · subst hkappa
      simp [eulerAmplification, vonNeumannArg]
    · rw [eulerAmplification, forwardEulerTableau_stabilityFunction,
        zigzag2_vonNeumannArg lam hkmax hkappa, normSq_euler_sub_one]
      have hexp1 : Complex.exp (Complex.I * Real.pi * (kappa : ℂ)) =
          Complex.exp (((Real.pi * kappa : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      have hexp2 : Complex.exp (-2 * Complex.I * Real.pi * (kappa : ℂ)) =
          (Complex.exp (((-(Real.pi * kappa) : ℝ) : ℂ) * Complex.I)) ^ 2 := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hexp2, hexp1, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
        Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [sq, Complex.normSq_apply, Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.sub_re, Complex.I_re, Complex.I_im,
        Complex.mul_im, Complex.div_ofNat_im, Complex.add_im, Complex.sub_im, Complex.neg_re,
        Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat]
      obtain ⟨hs2, hs4, _⟩ :=
        sin_pow_even_of_sq_add_sq_eq_one (Real.sin_sq_add_cos_sq (Real.pi * kappa))
      ring_nf; simp only [hs4, hs2]; ring
  constructor
  · intro hstab
    by_contra hlam
    let u := min (1 / 2) (|lam| / 2)
    have hu_pos : 0 < u := lt_min (by norm_num) (by positivity)
    have hu_le1 : u ≤ 1 := (min_le_left _ _).trans (by norm_num)
    obtain ⟨kappa, hkappa_le, _, hcos⟩ := exists_cos_eq_one_sub hu_pos hu_le1
    have h1 := (norm_le_one_iff_normSq_le_one _).mp (hstab kappa hkappa_le)
    have h2 := hnormSq kappa
    dsimp only at h2
    have hu_eq : 1 - Real.cos (Real.pi * kappa) = u := by linarith
    rw [hu_eq] at h2
    have hquad : 4 < u ^ 3 + (2 - u) * (3 - u) ^ 2 := by nlinarith
    rcases lt_trichotomy lam 0 with hneg | rfl | hpos
    · have habs : |lam| = -lam := abs_of_neg hneg
      have hu_le_lam : u ≤ -lam / 2 := habs ▸ min_le_right _ _
      have hfac : 6 * u + lam * (u ^ 3 + (2 - u) * (3 - u) ^ 2) < 0 := by nlinarith
      have hprod : 0 < (lam * u / 9) * (6 * u + lam * (u ^ 3 + (2 - u) * (3 - u) ^ 2)) :=
        mul_pos_of_neg_of_neg
          (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hu_pos) (by norm_num)) hfac
      linarith
    · exact hlam rfl
    · have hfac : 0 < 6 * u + lam * (u ^ 3 + (2 - u) * (3 - u) ^ 2) := by nlinarith
      have hprod : 0 < (lam * u / 9) * (6 * u + lam * (u ^ 3 + (2 - u) * (3 - u) ^ 2)) :=
        mul_pos (div_pos (mul_pos hpos hu_pos) (by norm_num)) hfac
      linarith
  · rintro rfl kappa _
    rw [norm_le_one_iff_normSq_le_one]
    have h1 := hnormSq kappa
    dsimp only at h1
    linarith

/-! ### Second-Order Runge–Kutta (RK2) von Neumann Stability -/

/-- For any real-valued `\sigma`-factor `\sigma_r : ℝ`, the squared modulus of the RK2
amplification factor is `1 + \frac{1}{4} (\pi \lambda \kappa \sigma_r)^4`. -/
theorem normSq_rk2Amplification_of_real (lam kappa σ_r : ℝ) :
    Complex.normSq (rk2Amplification lam kappa (σ_r : ℂ)) =
      1 + (1 / 4) * (Real.pi * lam * kappa * σ_r) ^ 4 := by
  rw [rk2Amplification, heunTableau_stabilityFunction, ← sub_eq_zero]
  have hsub := normSq_rk2_sub_one (vonNeumannArg lam kappa (σ_r : ℂ))
  have hre : (vonNeumannArg lam kappa (σ_r : ℂ)).re = 0 := by
    simp [vonNeumannArg]
  have hnsq : Complex.normSq (vonNeumannArg lam kappa (σ_r : ℂ)) =
      (Real.pi * lam * kappa * σ_r) ^ 2 := by
    simp only [vonNeumannArg, Complex.normSq_apply, Complex.mul_re, Complex.neg_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.neg_im]
    ring
  rw [hre, hnsq] at hsub
  linarith

/-- Centred finite difference schemes of every order `N \ge 1` are unconditionally unstable under
RK2 time integration (`\lambda = 0` is the unique stable CFL number). -/
theorem centred_rk2_unstable {dx : ℝ} (hdx : dx ≠ 0) {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) :
    IsRK2Stable lam
      (fun kappa ↦ (centredSigma (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) N : ℂ)) ↔
      lam = 0 := by
  constructor
  · intro hstab
    have hkmax : nyquistWavenumber dx ≠ 0 := div_ne_zero Real.pi_ne_zero hdx
    have hcont : Continuous
        (fun kappa ↦ centredSigma (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) N) := by
      simp only [centredSigma_def]
      fun_prop
    have h0 : centredSigma (nyquistWavenumber dx) (0 * nyquistWavenumber dx) N = 1 := by
      rw [zero_mul]
      exact centredSigma_zero _ hN
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp hcont.continuousAt (1 / 2) (by norm_num)
    let kappa := min (1 / 2) (δ / 2)
    have hkappa_pos : 0 < kappa := lt_min (by norm_num) (by linarith)
    have hkappa_le1 : |kappa| ≤ 1 := by
      rw [abs_of_pos hkappa_pos]
      exact (min_le_left _ _).trans (by norm_num)
    have hkappa_dist : dist kappa 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hkappa_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
    have hsig_ne : centredSigma (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) N ≠ 0 := by
      have hdist := hδ hkappa_dist
      rw [h0, Real.dist_eq] at hdist
      intro hzero
      rw [hzero, zero_sub, abs_neg, abs_one] at hdist
      norm_num at hdist
    have h1 := (norm_le_one_iff_normSq_le_one _).mp (hstab kappa hkappa_le1)
    rw [normSq_rk2Amplification_of_real] at h1
    let a := Real.pi * lam * kappa *
      centredSigma (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) N
    have ha4 : a ^ 4 = 0 := by nlinarith [sq_nonneg a, sq_nonneg (a ^ 2)]
    have ha2 : a ^ 2 = 0 := by nlinarith [sq_nonneg (a ^ 2)]
    have ha0 : a = 0 := sq_eq_zero_iff.mp ha2
    rcases mul_eq_zero.mp ha0 with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1' | h2'
        · exact False.elim (Real.pi_ne_zero h1')
        · exact h2'
      · exact False.elim (hkappa_pos.ne' h3)
    · exact False.elim (hsig_ne h4)
  · rintro rfl kappa _
    rw [norm_le_one_iff_normSq_le_one, normSq_rk2Amplification_of_real]
    simp

/-- First-order forward scheme + RK2 is conditionally stable if and only if
`-1 \le \lambda \le 0`. -/
theorem forward1_rk2_stable_iff {dx : ℝ} (hdx : dx ≠ 0) (lam : ℝ) :
    IsRK2Stable lam
      (fun kappa ↦ forwardBackwardSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 1) ↔
      -1 ≤ lam ∧ lam ≤ 0 := by
  have hkmax : nyquistWavenumber dx ≠ 0 := div_ne_zero Real.pi_ne_zero hdx
  have hnormSq : ∀ kappa : ℝ,
      let u := 1 - Real.cos (Real.pi * kappa)
      Complex.normSq (rk2Amplification lam kappa
        (forwardBackwardSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 1)) - 1 =
        lam * u * (2 + lam * u * (lam ^ 2 + 2 * lam + 2)) := by
    intro kappa
    dsimp only
    by_cases hkappa : kappa = 0
    · subst hkappa
      simp [rk2Amplification, vonNeumannArg]
    · rw [rk2Amplification, heunTableau_stabilityFunction,
        forward1_vonNeumannArg lam hkmax hkappa, normSq_rk2_sub_one]
      have hexp : Complex.exp (Complex.I * Real.pi * (kappa : ℂ)) =
          Complex.exp (((Real.pi * kappa : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.I_re,
        Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.sub_im, Complex.add_im,
        Complex.one_im]
      obtain ⟨hs2, hs4, _⟩ :=
        sin_pow_even_of_sq_add_sq_eq_one (Real.sin_sq_add_cos_sq (Real.pi * kappa))
      ring_nf; simp only [hs4, hs2]; ring
  constructor
  · intro hstab
    have hnyq := (norm_le_one_iff_normSq_le_one _).mp (hstab 1 (by simp))
    have h1 := hnormSq 1
    dsimp only at h1
    rw [mul_one, Real.cos_pi] at h1
    have hquad : 0 < lam ^ 2 + lam + 1 := by nlinarith [sq_nonneg (lam + 1 / 2)]
    have hprod : 4 * lam * (lam + 1) * (lam ^ 2 + lam + 1) ≤ 0 := by linarith
    have h2 : lam * (lam + 1) ≤ 0 := by nlinarith
    constructor <;> nlinarith
  · rintro ⟨hlo, hhi⟩ kappa _
    rw [norm_le_one_iff_normSq_le_one]
    have h1 := hnormSq kappa
    dsimp only at h1
    let u := 1 - Real.cos (Real.pi * kappa)
    have hu0 : 0 ≤ u := by dsimp [u]; linarith [Real.cos_le_one (Real.pi * kappa)]
    have hu2 : u ≤ 2 := by dsimp [u]; linarith [Real.neg_one_le_cos (Real.pi * kappa)]
    have hid : 2 + lam * u * (lam ^ 2 + 2 * lam + 2) =
        2 * (lam + 1) * (lam ^ 2 + lam + 1) + (2 - u) * (-lam) * (lam ^ 2 + 2 * lam + 2) := by
      ring
    have hq1 : 0 ≤ lam ^ 2 + lam + 1 := by nlinarith [sq_nonneg (lam + 1 / 2)]
    have hq2 : 0 ≤ lam ^ 2 + 2 * lam + 2 := by nlinarith [sq_nonneg (lam + 1)]
    have ht1 : 0 ≤ 2 * (lam + 1) * (lam ^ 2 + lam + 1) :=
      mul_nonneg (by linarith) hq1
    have ht2 : 0 ≤ (2 - u) * (-lam) * (lam ^ 2 + 2 * lam + 2) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hq2
    have hinner : 0 ≤ 2 + lam * u * (lam ^ 2 + 2 * lam + 2) := by linarith
    have hprod : lam * u * (2 + lam * u * (lam ^ 2 + 2 * lam + 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hhi hu0) hinner
    linarith

/-- Second-order forward scheme + RK2 is conditionally stable if and only if
`-1 / 2 \le \lambda \le 0`. -/
theorem forward2_rk2_stable_iff {dx : ℝ} (hdx : dx ≠ 0) (lam : ℝ) :
    IsRK2Stable lam
      (fun kappa ↦ forwardBackwardSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 2) ↔
      -1 / 2 ≤ lam ∧ lam ≤ 0 := by
  have hkmax : nyquistWavenumber dx ≠ 0 := div_ne_zero Real.pi_ne_zero hdx
  have hnormSq : ∀ kappa : ℝ,
      let u := 1 - Real.cos (Real.pi * kappa)
      Complex.normSq (rk2Amplification lam kappa
        (forwardBackwardSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 2)) - 1 =
        lam * u ^ 2 *
          (2 + 2 * lam * u ^ 2 + lam ^ 2 * u * (3 * u + 2) +
            (1 / 4) * lam ^ 3 * (3 * u + 2) ^ 2) := by
    intro kappa
    dsimp only
    by_cases hkappa : kappa = 0
    · subst hkappa
      simp [rk2Amplification, vonNeumannArg]
    · rw [rk2Amplification, heunTableau_stabilityFunction,
        forward2_vonNeumannArg lam hkmax hkappa, normSq_rk2_sub_one]
      rw [exp_two_I_pi_mul_eq, exp_I_pi_mul_eq, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [sq, Complex.normSq_apply, Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.sub_re, Complex.I_re, Complex.I_im,
        Complex.mul_im, Complex.div_ofNat_im, Complex.add_im, Complex.sub_im,
        Complex.re_ofNat, Complex.im_ofNat]
      have hsc : Real.sin (Real.pi * kappa) ^ 2 + Real.cos (Real.pi * kappa) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      generalize Real.sin (Real.pi * kappa) = s at hsc ⊢
      generalize Real.cos (Real.pi * kappa) = c at hsc ⊢
      simp only [mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero, zero_div]
      have hs2 : s * s = 1 - c * c := by linear_combination hsc
      have hre_id :
          (lam / 2 * (c * c - s * s - 4 * c + 3)) = lam * (1 - c) ^ 2 := by
        rw [hs2]; ring
      have hnsq_id :
          (lam / 2 * (c * c - s * s - 4 * c + 3)) * (lam / 2 * (c * c - s * s - 4 * c + 3)) +
            (lam / 2 * (c * s + s * c - 4 * s)) * (lam / 2 * (c * s + s * c - 4 * s)) =
          lam ^ 2 * (1 - c) * (3 * (1 - c) + 2) := by
        calc
          (lam / 2 * (c * c - s * s - 4 * c + 3)) * (lam / 2 * (c * c - s * s - 4 * c + 3)) +
              (lam / 2 * (c * s + s * c - 4 * s)) * (lam / 2 * (c * s + s * c - 4 * s)) =
            (lam ^ 2 / 4) * ((c * c - s * s - 4 * c + 3) ^ 2 + 4 * (c - 2) ^ 2 * (s * s)) := by
              ring
          _ = lam ^ 2 * (1 - c) * (3 * (1 - c) + 2) := by
            rw [hs2]; ring
      rw [hre_id] at hnsq_id ⊢
      rw [hnsq_id]
      ring
  constructor
  · intro hstab
    have hnyq := (norm_le_one_iff_normSq_le_one _).mp (hstab 1 (by simp))
    have h1 := hnormSq 1
    dsimp only at h1
    rw [mul_one, Real.cos_pi] at h1
    have hquad : 0 < 4 * lam ^ 2 + 2 * lam + 1 := by nlinarith [sq_nonneg (2 * lam + 1 / 2)]
    have hprod : 8 * lam * (1 + 2 * lam) * (4 * lam ^ 2 + 2 * lam + 1) ≤ 0 := by linarith
    have h2 : lam * (1 + 2 * lam) ≤ 0 := by nlinarith
    constructor <;> nlinarith
  · rintro ⟨hlo, hhi⟩ kappa _
    rw [norm_le_one_iff_normSq_le_one]
    have h1 := hnormSq kappa
    dsimp only at h1
    let u := 1 - Real.cos (Real.pi * kappa)
    let t := -lam
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 / 2 := by linarith
    have hu0 : 0 ≤ u := by dsimp [u]; linarith [Real.cos_le_one (Real.pi * kappa)]
    have hu2 : u ≤ 2 := by dsimp [u]; linarith [Real.neg_one_le_cos (Real.pi * kappa)]
    have hinner : 0 ≤ 2 - 2 * t * u ^ 2 + t ^ 2 * u * (3 * u + 2) -
        (1 / 4) * t ^ 3 * (3 * u + 2) ^ 2 := by
      by_cases hu_le1 : u ≤ 1
      · have hu_sq : u ^ 2 ≤ 1 := by nlinarith
        have htu2 : 2 * t * u ^ 2 ≤ 1 := by nlinarith
        have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
        have ht3 : t ^ 3 ≤ 1 / 8 := by nlinarith
        have h3u2 : (3 * u + 2) ^ 2 ≤ 25 := by nlinarith
        have ht3_term : ((1 / 4) * t ^ 3) * (3 * u + 2) ^ 2 ≤ (1 / 32) * 25 :=
          mul_le_mul (by linarith only [ht3]) h3u2 (sq_nonneg _) (by norm_num)
        have hpos_mid : 0 ≤ t ^ 2 * u * (3 * u + 2) :=
          mul_nonneg (mul_nonneg (sq_nonneg t) hu0) (by linarith only [hu0])
        linarith only [htu2, ht3_term, hpos_mid]
      · push Not at hu_le1
        by_cases ht_le : t ≤ 1 / 4
        · have hsub : 0 ≤ u - (t / 4) * (3 * u + 2) := by nlinarith
          have hterm : 0 ≤ t ^ 2 * (3 * u + 2) * (u - (t / 4) * (3 * u + 2)) :=
            mul_nonneg (mul_nonneg (sq_nonneg t) (by linarith only [hu0])) hsub
          have hu_sq : u ^ 2 ≤ 4 := by nlinarith
          have htu2 : 2 * t * u ^ 2 ≤ 2 := by nlinarith
          have hdecomp_t :
              2 - 2 * t * u ^ 2 + t ^ 2 * u * (3 * u + 2) - (1 / 4) * t ^ 3 * (3 * u + 2) ^ 2 =
              (2 - 2 * t * u ^ 2) + t ^ 2 * (3 * u + 2) * (u - (t / 4) * (3 * u + 2)) := by
            ring
          linarith only [hdecomp_t, htu2, hterm]
        · push Not at ht_le
          let r := 1 / 2 - t
          have hr0 : 0 ≤ r := by dsimp [r]; linarith only [ht1]
          have hr1 : r ≤ 1 / 4 := by dsimp [r]; linarith only [ht_le]
          have ht_eq : t = 1 / 2 - r := by dsimp [r]; ring
          rw [ht_eq]
          have hpoly :
              2 - 2 * (1 / 2 - r) * u ^ 2 + (1 / 2 - r) ^ 2 * u * (3 * u + 2) -
                (1 / 4) * (1 / 2 - r) ^ 3 * (3 * u + 2) ^ 2 =
              (1 / 32) * (2 - u) * (17 * u + 30) +
                r * ((1 / 16) * (11 * u ^ 2 + 4 * u + 12) +
                  r * (3 * u + 2) * ((1 / 4) * r * (3 * u + 2) - (1 / 8) * (u + 6))) := by ring
          rw [hpoly]
          have h0 : 0 ≤ (1 / 32) * (2 - u) * (17 * u + 30) := by nlinarith
          have h3u : 0 ≤ 3 * u + 2 := by linarith only [hu0]
          have hbr_lo : -(1 / 8) * (u + 6) ≤ (1 / 4) * r * (3 * u + 2) - (1 / 8) * (u + 6) := by
            nlinarith
          have hr_prod_le : r * (3 * u + 2) ≤ (1 / 4) * (3 * u + 2) :=
            mul_le_mul_of_nonneg_right hr1 h3u
          have hstep1 : r * (3 * u + 2) * (-(1 / 8) * (u + 6)) ≤
              r * (3 * u + 2) * ((1 / 4) * r * (3 * u + 2) - (1 / 8) * (u + 6)) :=
            mul_le_mul_of_nonneg_left hbr_lo (mul_nonneg hr0 h3u)
          have hstep2 : (1 / 4) * (3 * u + 2) * (-(1 / 8) * (u + 6)) ≤
              r * (3 * u + 2) * (-(1 / 8) * (u + 6)) := by
            nlinarith
          have hquad_u : 0 ≤ (1 / 16) * (11 * u ^ 2 + 4 * u + 12) +
              (1 / 4) * (3 * u + 2) * (-(1 / 8) * (u + 6)) := by
            nlinarith [sq_nonneg (u - 1)]
          have hinner_r : 0 ≤ (1 / 16) * (11 * u ^ 2 + 4 * u + 12) +
              r * (3 * u + 2) * ((1 / 4) * r * (3 * u + 2) - (1 / 8) * (u + 6)) := by
            linarith only [hquad_u, hstep2, hstep1]
          have h1' : 0 ≤ r * ((1 / 16) * (11 * u ^ 2 + 4 * u + 12) +
              r * (3 * u + 2) * ((1 / 4) * r * (3 * u + 2) - (1 / 8) * (u + 6))) :=
            mul_nonneg hr0 hinner_r
          linarith only [h0, h1']
    dsimp only
    have hlam_eq : lam = -t := by dsimp [t]; ring
    rw [hlam_eq] at h1 ⊢
    have heq : 2 + 2 * (-t) * u ^ 2 + (-t) ^ 2 * u * (3 * u + 2) +
        (1 / 4) * (-t) ^ 3 * (3 * u + 2) ^ 2 =
        2 - 2 * t * u ^ 2 + t ^ 2 * u * (3 * u + 2) -
          (1 / 4) * t ^ 3 * (3 * u + 2) ^ 2 := by ring
    have hprod : -t * u ^ 2 *
        (2 + 2 * (-t) * u ^ 2 + (-t) ^ 2 * u * (3 * u + 2) +
          (1 / 4) * (-t) ^ 3 * (3 * u + 2) ^ 2) ≤ 0 := by
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith only [ht0]) (sq_nonneg u)) hinner
    linarith only [h1, hprod]

/-- Third-order forward scheme + RK2 is unconditionally unstable (`\lambda = 0`). -/
theorem forward3_rk2_unstable {dx : ℝ} (hdx : dx ≠ 0) (lam : ℝ) :
    IsRK2Stable lam
      (fun kappa ↦ forwardBackwardSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 3) ↔
      lam = 0 := by
  have hkmax : nyquistWavenumber dx ≠ 0 := div_ne_zero Real.pi_ne_zero hdx
  have hdecomp : ∀ kappa : ℝ,
      let u := 1 - Real.cos (Real.pi * kappa)
      let w := vonNeumannArg lam kappa
        (forwardBackwardSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 3)
      w.re = (lam / 3) * u ^ 2 * (4 * u - 3) ∧
        Complex.normSq w = (lam ^ 2 / 9) * u * (44 * u ^ 2 + 3 * u + 18) := by
    intro kappa
    dsimp only
    by_cases hkappa : kappa = 0
    · subst hkappa
      simp [vonNeumannArg]
    · rw [forward3_vonNeumannArg lam hkmax hkappa]
      have hexp3 : Complex.exp (3 * Complex.I * Real.pi * (kappa : ℂ)) =
          Complex.exp (((Real.pi * kappa : ℝ) : ℂ) * Complex.I) ^ 3 := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hexp3, exp_two_I_pi_mul_eq, exp_I_pi_mul_eq, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [pow_three, sq, Complex.normSq_apply, Complex.mul_re, Complex.neg_re,
        Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.add_re, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im,
        Complex.div_ofNat_im, Complex.sub_im, Complex.add_im,
        Complex.re_ofNat, Complex.im_ofNat]
      obtain ⟨hs2, hs4, hs6⟩ :=
        sin_pow_even_of_sq_add_sq_eq_one (Real.sin_sq_add_cos_sq (Real.pi * kappa))
      constructor <;> · ring_nf; simp only [hs6, hs4, hs2]; ring
  constructor
  · intro hstab
    by_contra hlam
    rcases lt_trichotomy lam 0 with hneg | rfl | hpos
    · obtain ⟨kappa, hkappa_le, _, hcos⟩ :=
        exists_cos_eq_one_sub (u := 1 / 4) (by norm_num) (by norm_num)
      have h1 := sub_nonpos.mpr ((norm_le_one_iff_normSq_le_one _).mp (hstab kappa hkappa_le))
      rw [rk2Amplification, heunTableau_stabilityFunction, normSq_rk2_sub_one] at h1
      dsimp only at h1
      obtain ⟨hre, hnsq⟩ := hdecomp kappa
      have hu_eq : 1 - Real.cos (Real.pi * kappa) = 1 / 4 := by linarith
      rw [hu_eq] at hre hnsq
      have hre_val :
          (vonNeumannArg lam kappa
            (forwardBackwardSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 3)).re =
          (-lam) / 24 := by
        rw [hre]; ring
      rw [hre_val] at h1
      have hre_nsq : 0 ≤ ((-lam) / 24) * Complex.normSq
          (vonNeumannArg lam kappa
            (forwardBackwardSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 3)) :=
        mul_nonneg (by linarith) (Complex.normSq_nonneg _)
      nlinarith [sq_nonneg ((-lam) / 24), Complex.normSq_nonneg
        (vonNeumannArg lam kappa
          (forwardBackwardSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 3))]
    · exact hlam rfl
    · obtain ⟨kappa, hkappa_le, _, hcos⟩ :=
        exists_cos_eq_one_sub (u := 1) (by norm_num) le_rfl
      have h1 := sub_nonpos.mpr ((norm_le_one_iff_normSq_le_one _).mp (hstab kappa hkappa_le))
      rw [rk2Amplification, heunTableau_stabilityFunction, normSq_rk2_sub_one] at h1
      dsimp only at h1
      obtain ⟨hre, hnsq⟩ := hdecomp kappa
      have hu_eq : 1 - Real.cos (Real.pi * kappa) = 1 := by linarith
      rw [hu_eq] at hre hnsq
      have hre_val :
          (vonNeumannArg lam kappa
            (forwardBackwardSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 3)).re =
          lam / 3 := by
        rw [hre]; ring
      rw [hre_val] at h1
      have hre_nsq : 0 ≤ (lam / 3) * Complex.normSq
          (vonNeumannArg lam kappa
            (forwardBackwardSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 3)) :=
        mul_nonneg (by linarith) (Complex.normSq_nonneg _)
      nlinarith [sq_nonneg (lam / 3), Complex.normSq_nonneg
        (vonNeumannArg lam kappa
          (forwardBackwardSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 3))]
  · rintro rfl kappa _
    rw [norm_le_one_iff_normSq_le_one]
    simp [rk2Amplification, vonNeumannArg]

end Papers.arxiv_2505_17969
