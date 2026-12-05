module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Ruchiev, Bryn Davies, "Energy
   estimates for wave amplification in quasiperiodic Fibonacci time-modulated media",
   arXiv:2511.11140 (v1), https://arxiv.org/abs/2511.11140v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.FibonacciWord
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum.NatFib

/-!
# Wave Equations, Fibonacci Words, and $SU(1,1)$ Transfer Matrices

This module formalizes the physical problem setting, Fibonacci tiling words, and $SU(1,1)$
transfer-matrix formalism for one-dimensional electromagnetic wave propagation in piecewise-constant
Fibonacci time-modulated media.

## Main declarations

- `dispersionFreq`, `planeWaveMode`: dispersion relation `\Omega(k,t) = c^2 k^2 / \varepsilon(t)^2`
  and piecewise-constant mode `\hat{u}_j(t) = \alpha_j e^{-i\Omega_j t} + \beta_j e^{i\Omega_j t}`.
- `second_deriv_planeWaveMode_add_sq_mul_eq_zero`, `fourierMode_satisfies_waveEq`: verification
  that `planeWaveMode` solves the reciprocal-space ODE and spatial-temporal wave equation.
- `fibWord`, `fibLen`: Fibonacci tiling words `\mathcal{F}_0 = B`, `\mathcal{F}_1 = A`, and
  `\mathcal{F}_{n+2} = \mathcal{F}_{n+1} \cup \mathcal{F}_n`, with lengths
  `\mathbb{F}_n = \mathrm{fib}(n+1)`.
- `tendsto_count_A_div_count_B_goldenRatio`: asymptotic convergence of the `$A$`-to-`$B$` letter
  ratio in `\mathcal{F}_n` to the golden ratio `\varphi = (1 + \sqrt{5})/2`.
- `IsSU11`, `propTransferMatrix`, `slabTransferMatrix`: unit-determinant Lorentzian transfer
  matrices conserving `|\alpha|^2 - |\beta|^2`, derived from `$C^1$` interface matching.
- `wordTransferMatrix`, `fibTransferMatrix`: supercell transfer matrices
  `\mathcal{M}_{\mathcal{F}_n}` and their Fibonacci product recurrence.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.11140v1`):
- `\eqref{WE}`, `\eqref{ODE}`, `\eqref{expressionD}` (`main.tex:114-127`) — `dispersionFreq`,
  `planeWaveMode`, `second_deriv_planeWaveMode_add_sq_mul_eq_zero`, `fourierMode_satisfies_waveEq`.
- `\eqref{Fibonacci}` (`main.tex:128-133`) — `fibWord`, `fibWord_succ_eq_fibonacciWordIter`,
  `fibLen`, `length_fibWord`, `count_A_fibWord`, `count_B_fibWord`,
  `tendsto_count_A_div_count_B_goldenRatio`.
- `\eqref{eq:TM}` (`main.tex:138-150`, `176`) — `IsSU11`, `isSU11_conserves_lorentzNorm`,
  `su11Form_det_eq_one_iff_conserves_lorentzNorm`, `propTransferMatrix`, `slabTransferMatrix`,
  `slabTransferMatrix_matches_c1_interface`.
- Supercell transfer matrix (`main.tex:169-171`) — `wordTransferMatrix`, `fibTransferMatrix`,
  `isSU11_fibTransferMatrix`, `fibTransferMatrix_add_two`.

## Formalization Notes

See `README.md#formalization-notes` (`waveEq_dispersionFreq_discrepancy_counterexample`) for the
power-exponent typo `\Omega := c^2 k^2 / \varepsilon^2` in `main.tex:122` versus the wave-equation
dispersion relation `\Omega^2 = c^2 k^2 / \varepsilon` (`\Omega = c|k|/\sqrt{\varepsilon}`).
-/

public section

namespace Papers.arxiv_2511_11140

open Filter Topology

/-! ### Wave PDE, Reciprocal-Space ODE, and Piecewise-Constant Modes -/

/-- Dispersion parameter `\Omega(k, \varepsilon) := c^2 k^2 / \varepsilon^2`. -/
noncomputable def dispersionFreq (c k ε : ℝ) : ℝ :=
  c ^ 2 * k ^ 2 / ε ^ 2

/-- Definitional unfolding of `dispersionFreq`. -/
lemma dispersionFreq_def (c k ε : ℝ) :
    dispersionFreq c k ε = c ^ 2 * k ^ 2 / ε ^ 2 := by
  simp [dispersionFreq]

/-- Piecewise-constant reciprocal-space solution
`\hat{u}_j(t) = \alpha e^{-i\Omega t} + \beta e^{i\Omega t}`. -/
noncomputable def planeWaveMode (α β : ℂ) (Ω t : ℝ) : ℂ :=
  α * Complex.exp (-Complex.I * (Ω : ℂ) * (t : ℂ)) +
    β * Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ))

/-- Definitional unfolding of `planeWaveMode`. -/
lemma planeWaveMode_def (α β : ℂ) (Ω t : ℝ) :
    planeWaveMode α β Ω t =
      α * Complex.exp (-Complex.I * (Ω : ℂ) * (t : ℂ)) +
        β * Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ)) := by
  simp [planeWaveMode]

private lemma hasDerivAt_cexp_const_mul_ofReal (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)))
      (Complex.exp (z * (t : ℂ)) * (z * 1)) t := by
  refine HasDerivAt.cexp ?_
  simpa using ((hasDerivAt_id t).ofReal_comp).const_mul z

/-- First time derivative of `planeWaveMode`. -/
theorem deriv_planeWaveMode (α β : ℂ) (Ω t : ℝ) :
    deriv (planeWaveMode α β Ω) t =
      -Complex.I * (Ω : ℂ) *
        (α * Complex.exp (-Complex.I * (Ω : ℂ) * (t : ℂ)) -
          β * Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ))) := by
  have h1 := (hasDerivAt_cexp_const_mul_ofReal (-Complex.I * (Ω : ℂ)) t).const_mul α
  have h2 := (hasDerivAt_cexp_const_mul_ofReal (Complex.I * (Ω : ℂ)) t).const_mul β
  have hsum : HasDerivAt (planeWaveMode α β Ω)
      (α * (Complex.exp (-Complex.I * (Ω : ℂ) * (t : ℂ)) * (-Complex.I * (Ω : ℂ) * 1)) +
        β * (Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ)) * (Complex.I * (Ω : ℂ) * 1))) t :=
    h1.add h2
  rw [hsum.deriv]
  ring

/-- On any interval where `\Omega` is constant, `planeWaveMode` satisfies
`\partial_t^2 \hat{u} + \Omega^2 \hat{u} = 0`. -/
theorem second_deriv_planeWaveMode_add_sq_mul_eq_zero (α β : ℂ) (Ω t : ℝ) :
    deriv (deriv (planeWaveMode α β Ω)) t + ((Ω : ℂ) ^ 2) * planeWaveMode α β Ω t = 0 := by
  have hfun : deriv (planeWaveMode α β Ω) = fun s : ℝ ↦
      -Complex.I * (Ω : ℂ) *
        (α * Complex.exp (-Complex.I * (Ω : ℂ) * (s : ℂ)) -
          β * Complex.exp (Complex.I * (Ω : ℂ) * (s : ℂ))) :=
    funext (deriv_planeWaveMode α β Ω)
  rw [hfun]
  have h1 := (hasDerivAt_cexp_const_mul_ofReal (-Complex.I * (Ω : ℂ)) t).const_mul α
  have h2 := (hasDerivAt_cexp_const_mul_ofReal (Complex.I * (Ω : ℂ)) t).const_mul β
  have hdiff : HasDerivAt
      (fun s : ℝ ↦ -Complex.I * (Ω : ℂ) *
        (α * Complex.exp (-Complex.I * (Ω : ℂ) * (s : ℂ)) -
          β * Complex.exp (Complex.I * (Ω : ℂ) * (s : ℂ))))
      (-Complex.I * (Ω : ℂ) *
        (α * (Complex.exp (-Complex.I * (Ω : ℂ) * (t : ℂ)) * (-Complex.I * (Ω : ℂ) * 1)) -
          β * (Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ)) * (Complex.I * (Ω : ℂ) * 1)))) t :=
    (h1.sub h2).const_mul (-Complex.I * (Ω : ℂ))
  rw [hdiff.deriv, planeWaveMode_def]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    -Complex.I * (Ω : ℂ) *
          (α * (Complex.exp (-Complex.I * (Ω : ℂ) * (t : ℂ)) * (-Complex.I * (Ω : ℂ) * 1)) -
            β * (Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ)) * (Complex.I * (Ω : ℂ) * 1))) +
        (Ω : ℂ) ^ 2 *
          (α * Complex.exp (-Complex.I * (Ω : ℂ) * (t : ℂ)) +
            β * Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ)))
      = (Complex.I ^ 2 + 1) * (Ω : ℂ) ^ 2 *
          (α * Complex.exp (-Complex.I * (Ω : ℂ) * (t : ℂ)) +
            β * Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ))) := by ring
    _ = 0 := by rw [hI]; ring

/-- A spatial Fourier mode `u(x, t) = planeWaveMode α β Ω t * exp(i k x)` satisfies the
one-dimensional wave equation `\partial_x^2 u - (\varepsilon / c^2) \partial_t^2 u = 0`
whenever `c ≠ 0`, `\varepsilon ≠ 0`, and `\Omega^2 = c^2 k^2 / \varepsilon`. -/
theorem fourierMode_satisfies_waveEq (α β : ℂ) {c ε k Ω : ℝ} (hc : c ≠ 0) (hε : ε ≠ 0)
    (hΩ : Ω ^ 2 = c ^ 2 * k ^ 2 / ε) (x t : ℝ) :
    deriv (deriv (fun y : ℝ ↦
        planeWaveMode α β Ω t * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)))) x -
      ((ε : ℂ) / (c : ℂ) ^ 2) *
        deriv (deriv (fun s : ℝ ↦
          planeWaveMode α β Ω s * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))) t =
      0 := by
  have hx1 : ∀ y : ℝ,
      deriv (fun z : ℝ ↦ planeWaveMode α β Ω t * Complex.exp (Complex.I * (k : ℂ) * (z : ℂ))) y =
        planeWaveMode α β Ω t *
          (Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * (Complex.I * (k : ℂ) * 1)) := by
    intro y
    exact ((hasDerivAt_cexp_const_mul_ofReal (Complex.I * (k : ℂ)) y).const_mul
      (planeWaveMode α β Ω t)).deriv
  rw [funext hx1]
  have hx2 : HasDerivAt
      (fun y : ℝ ↦ planeWaveMode α β Ω t *
        (Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * (Complex.I * (k : ℂ) * 1)))
      (planeWaveMode α β Ω t *
        ((Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (Complex.I * (k : ℂ) * 1)) *
          (Complex.I * (k : ℂ) * 1))) x :=
    ((hasDerivAt_cexp_const_mul_ofReal (Complex.I * (k : ℂ)) x).mul_const
      (Complex.I * (k : ℂ) * 1)).const_mul (planeWaveMode α β Ω t)
  rw [hx2.deriv]
  have ht1 : (fun s : ℝ ↦ planeWaveMode α β Ω s * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      fun s : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * planeWaveMode α β Ω s := by
    ext s; ring
  rw [ht1]
  have ht2 : deriv (fun s : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * planeWaveMode α β Ω s) =
      fun s : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * deriv (planeWaveMode α β Ω) s := by
    ext s
    exact deriv_const_mul_field (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
  rw [ht2, deriv_const_mul_field]
  have hode := second_deriv_planeWaveMode_add_sq_mul_eq_zero α β Ω t
  have hdd : deriv (deriv (planeWaveMode α β Ω)) t = -((Ω : ℂ) ^ 2) * planeWaveMode α β Ω t := by
    linear_combination hode
  rw [hdd]
  have hΩc : (Ω : ℂ) ^ 2 = (c : ℂ) ^ 2 * (k : ℂ) ^ 2 / (ε : ℂ) := by
    exact_mod_cast hΩ
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [hΩc]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp [hεc, hcc]
  linear_combination (k : ℂ) ^ 2 * planeWaveMode α β Ω t *
    Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * hI

/-- Counterexample showing that `dispersionFreq c k ε = c^2 k^2 / ε^2` (`main.tex:122`) does not
satisfy the wave-equation dispersion relation `\Omega^2 = c^2 k^2 / \varepsilon`: for `c = 1`,
`\varepsilon = 2`, `k = 1`, and `(\alpha, \beta) = (1, 0)`, `dispersionFreq 1 1 2 = 1 / 4`
gives `\partial_x^2 u - (\varepsilon / c^2) \partial_t^2 u = -7 / 8 \ne 0` at `(x, t) = (0, 0)`. -/
theorem waveEq_dispersionFreq_discrepancy_counterexample :
    let Ω := dispersionFreq 1 1 2
    Ω ^ 2 ≠ (1 : ℝ) ^ 2 * 1 ^ 2 / 2 ∧
      deriv (deriv (fun y : ℝ ↦
          planeWaveMode 1 0 Ω 0 * Complex.exp (Complex.I * (1 : ℂ) * (y : ℂ)))) 0 -
        ((2 : ℂ) / (1 : ℂ) ^ 2) *
          deriv (deriv (fun s : ℝ ↦
            planeWaveMode 1 0 Ω s * Complex.exp (Complex.I * (1 : ℂ) * (0 : ℂ)))) 0 ≠
        0 := by
  intro Ω
  have hΩ : Ω = 1 / 4 := by
    dsimp [Ω]
    rw [dispersionFreq_def]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hΩ]
    norm_num
  · have hx1 : ∀ y : ℝ,
        deriv (fun z : ℝ ↦ planeWaveMode 1 0 Ω 0 * Complex.exp (Complex.I * (1 : ℂ) * (z : ℂ))) y =
          planeWaveMode 1 0 Ω 0 *
            (Complex.exp (Complex.I * (1 : ℂ) * (y : ℂ)) * (Complex.I * (1 : ℂ) * 1)) := by
      intro y
      exact ((hasDerivAt_cexp_const_mul_ofReal (Complex.I * (1 : ℂ)) y).const_mul
        (planeWaveMode 1 0 Ω 0)).deriv
    rw [funext hx1]
    have hx2 : HasDerivAt
        (fun y : ℝ ↦ planeWaveMode 1 0 Ω 0 *
          (Complex.exp (Complex.I * (1 : ℂ) * (y : ℂ)) * (Complex.I * (1 : ℂ) * 1)))
        (planeWaveMode 1 0 Ω 0 *
          ((Complex.exp (Complex.I * (1 : ℂ) * (0 : ℂ)) * (Complex.I * (1 : ℂ) * 1)) *
            (Complex.I * (1 : ℂ) * 1))) 0 :=
      ((hasDerivAt_cexp_const_mul_ofReal (Complex.I * (1 : ℂ)) 0).mul_const
        (Complex.I * (1 : ℂ) * 1)).const_mul (planeWaveMode 1 0 Ω 0)
    rw [hx2.deriv]
    have ht1 : (fun s : ℝ ↦ planeWaveMode 1 0 Ω s * Complex.exp (Complex.I * (1 : ℂ) * (0 : ℂ))) =
        planeWaveMode 1 0 Ω := by
      ext s; simp
    rw [ht1]
    have hode := second_deriv_planeWaveMode_add_sq_mul_eq_zero 1 0 Ω 0
    have hdd : deriv (deriv (planeWaveMode 1 0 Ω)) 0 = -((Ω : ℂ) ^ 2) * planeWaveMode 1 0 Ω 0 := by
      linear_combination hode
    rw [hdd]
    simp only [planeWaveMode_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      add_zero, one_mul]
    have hΩc : (Ω : ℂ) = 1 / 4 := by
      have h : ((Ω : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := congr_arg _ hΩ
      simpa using h
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [hΩc]
    intro heq
    have hzero : (7 / 8 : ℂ) = 0 := by
      linear_combination -heq + hI
    norm_num at hzero

/-! ### Fibonacci Tiling Words and Golden-Ratio Asymptotics -/

/-- Fibonacci tiling words over `{A, B}` (`false` denotes `A`, `true` denotes `B`):
`\mathcal{F}_0 = B`, `\mathcal{F}_1 = A`, and
`\mathcal{F}_{n+2} = \mathcal{F}_{n+1} \cup \mathcal{F}_n`. -/
def fibWord : ℕ → List Bool
  | 0 => [true]
  | 1 => [false]
  | n + 2 => fibWord (n + 1) ++ fibWord n

/-- The `0`-th Fibonacci word is `[true]` (`B`). -/
@[simp]
lemma fibWord_zero : fibWord 0 = [true] := by
  simp [fibWord]

/-- The `1`-st Fibonacci word is `[false]` (`A`). -/
@[simp]
lemma fibWord_one : fibWord 1 = [false] := by
  simp [fibWord]

/-- Concatenation recurrence `\mathcal{F}_{n+2} = \mathcal{F}_{n+1} \cup \mathcal{F}_n`. -/
@[simp]
lemma fibWord_add_two (n : ℕ) :
    fibWord (n + 2) = fibWord (n + 1) ++ fibWord n := by
  simp [fibWord]

/-- For `n ≥ 1`, `fibWord (n + 1)` coincides with `List.fibonacciWordIter n`. -/
theorem fibWord_succ_eq_fibonacciWordIter (n : ℕ) :
    fibWord (n + 1) = List.fibonacciWordIter n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [fibWord]
    | 1 => simp [fibWord]
    | k + 2 =>
      rw [fibWord_add_two, ih (k + 1) (by omega), ih k (by omega),
        List.fibonacciWordIter_add_two]

/-- The `n`-th supercell duration `\mathbb{F}_n = \mathrm{fib}(n + 1)` (`1, 1, 2, 3, 5, 8, ...`). -/
def fibLen (n : ℕ) : ℕ :=
  Nat.fib (n + 1)

/-- Definitional unfolding of `fibLen`. -/
lemma fibLen_def (n : ℕ) : fibLen n = Nat.fib (n + 1) := by
  simp [fibLen]

@[simp]
lemma fibLen_zero : fibLen 0 = 1 := by
  simp [fibLen]

@[simp]
lemma fibLen_one : fibLen 1 = 1 := by
  simp [fibLen]

/-- Fibonacci recurrence `\mathbb{F}_{n+2} = \mathbb{F}_n + \mathbb{F}_{n+1}`. -/
lemma fibLen_add_two (n : ℕ) : fibLen (n + 2) = fibLen n + fibLen (n + 1) := by
  simp only [fibLen_def]
  exact Nat.fib_add_two

/-- Every supercell duration `\mathbb{F}_n` is strictly positive. -/
lemma fibLen_pos (n : ℕ) : 0 < fibLen n := by
  rw [fibLen_def]
  exact Nat.fib_pos.mpr (Nat.succ_pos n)

/-- Length of `\mathcal{F}_n` equals `\mathbb{F}_n = \mathrm{fib}(n + 1)`. -/
theorem length_fibWord (n : ℕ) : (fibWord n).length = fibLen n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [fibWord_succ_eq_fibonacciWordIter, List.length_fibonacciWordIter, fibLen_def]

/-- Number of `A` (`false`) letters in `\mathcal{F}_n` equals `\mathrm{fib}(n)`. -/
theorem count_A_fibWord (n : ℕ) : (fibWord n).count false = Nat.fib n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [fibWord_succ_eq_fibonacciWordIter, List.count_false_fibonacciWordIter]

/-- Number of `B` (`true`) letters in `\mathcal{F}_{n+1}` equals `\mathrm{fib}(n)`. -/
theorem count_B_fibWord (n : ℕ) : (fibWord (n + 1)).count true = Nat.fib n := by
  rw [fibWord_succ_eq_fibonacciWordIter, List.count_true_fibonacciWordIter]

private lemma fib_ge_sub_one (n : ℕ) : n - 1 ≤ Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => norm_num
    | k + 4 =>
      have h1 := ih (k + 3) (by omega)
      have h2 := ih (k + 2) (by omega)
      have hfib : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
      omega

/-- Ratio of consecutive Fibonacci numbers converges to the golden ratio `\varphi`. -/
theorem tendsto_fib_succ_div_fib_goldenRatio :
    Tendsto (fun n : ℕ ↦ (Nat.fib (n + 1) : ℝ) / (Nat.fib n : ℝ))
      atTop (nhds Real.goldenRatio) := by
  have hψ_lt : |Real.goldenConj| < 1 := by
    rw [abs_of_neg Real.goldenConj_neg]
    linarith [Real.neg_one_lt_goldenConj]
  have hψ_pow : Tendsto (fun n : ℕ ↦ Real.goldenConj ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hψ_lt
  have hfib_nat_atTop : Tendsto Nat.fib atTop atTop :=
    tendsto_atTop_mono fib_ge_sub_one
      (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h 1)
        fun b ↦ ⟨b + 1, by omega⟩)
  have hfib_atTop : Tendsto (fun n : ℕ ↦ (Nat.fib n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hfib_nat_atTop
  have herr : Tendsto (fun n : ℕ ↦ Real.goldenConj ^ n / (Nat.fib n : ℝ)) atTop (nhds 0) :=
    hψ_pow.div_atTop hfib_atTop
  have hsum : Tendsto (fun n : ℕ ↦ Real.goldenRatio + Real.goldenConj ^ n / (Nat.fib n : ℝ))
      atTop (nhds Real.goldenRatio) := by
    have := (tendsto_const_nhds (x := Real.goldenRatio)).add herr
    rwa [add_zero] at this
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hfib_ne : (Nat.fib n : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.fib_pos.mpr hn))
  have hident := Real.fib_succ_sub_goldenRatio_mul_fib n
  have hnum : (Nat.fib (n + 1) : ℝ) = Real.goldenRatio * (Nat.fib n : ℝ) + Real.goldenConj ^ n := by
    linarith
  rw [hnum]
  field_simp [hfib_ne]

/-- As `n → ∞`, the ratio of `A` letters to `B` letters in `\mathcal{F}_n` converges to the
golden ratio `\varphi = (1 + \sqrt{5}) / 2`. -/
theorem tendsto_count_A_div_count_B_goldenRatio :
    Tendsto (fun n : ℕ ↦ ((fibWord n).count false : ℝ) / ((fibWord n).count true : ℝ))
      atTop (nhds Real.goldenRatio) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_fib_succ_div_fib_goldenRatio.congr fun n ↦ ?_
  rw [count_A_fibWord (n + 1), count_B_fibWord n]

/-! ### $SU(1,1)$ Transfer Matrices and Fibonacci Supercells -/

/-- Construct a `2 × 2` complex matrix from its four entries. -/
def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

@[simp]
lemma mat2_zero_zero (a b c d : ℂ) : mat2 a b c d 0 0 = a := by
  simp [mat2]

@[simp]
lemma mat2_zero_one (a b c d : ℂ) : mat2 a b c d 0 1 = b := by
  simp [mat2]

@[simp]
lemma mat2_one_zero (a b c d : ℂ) : mat2 a b c d 1 0 = c := by
  simp [mat2]

@[simp]
lemma mat2_one_one (a b c d : ℂ) : mat2 a b c d 1 1 = d := by
  simp [mat2]

/-- Determinant of `mat2 a b c d` is `a * d - b * c`. -/
@[simp]
lemma det_mat2 (a b c d : ℂ) : (mat2 a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

/-- Trace of `mat2 a b c d` is `a + d`. -/
@[simp]
lemma trace_mat2 (a b c d : ℂ) : (mat2 a b c d).trace = a + d := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Lorentzian metric signature matrix `J = \mathrm{diag}(1, -1)`. -/
def lorentzJ : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 1 0 0 (-1)

/-- A `2 × 2` complex matrix belongs to `SU(1,1)` if `\det(M) = 1` and `M^* J M = J`. -/
def IsSU11 (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M.det = 1 ∧ M.conjTranspose * lorentzJ * M = lorentzJ

/-- Definitional unfolding of `IsSU11`. -/
lemma isSU11_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsSU11 M ↔ M.det = 1 ∧ M.conjTranspose * lorentzJ * M = lorentzJ := by
  simp [IsSU11]

/-- The identity matrix belongs to `SU(1,1)`. -/
theorem isSU11_one : IsSU11 (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [isSU11_def]
  refine ⟨Matrix.det_one, ?_⟩
  simp

/-- `SU(1,1)` is closed under matrix multiplication. -/
theorem isSU11_mul {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) (hN : IsSU11 N) :
    IsSU11 (M * N) := by
  rw [isSU11_def] at hM hN ⊢
  refine ⟨by rw [Matrix.det_mul, hM.1, hN.1, mul_one], ?_⟩
  calc
    (M * N).conjTranspose * lorentzJ * (M * N)
      = N.conjTranspose * (M.conjTranspose * lorentzJ * M) * N := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = N.conjTranspose * lorentzJ * N := by rw [hM.2]
    _ = lorentzJ := hN.2

/-- Every `SU(1,1)` matrix has unit determinant. -/
lemma isSU11_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    M.det = 1 :=
  (isSU11_def M).mp hM |>.1

/-- Every `SU(1,1)` matrix conserves the Lorentzian invariant `|\alpha|^2 - |\beta|^2`. -/
theorem isSU11_conserves_lorentzNorm {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M)
    (w : Fin 2 → ℂ) :
    ‖M.mulVec w 0‖ ^ 2 - ‖M.mulVec w 1‖ ^ 2 = ‖w 0‖ ^ 2 - ‖w 1‖ ^ 2 := by
  have hmat := ((isSU11_def M).mp hM).2
  have h00 := congr_fun (congr_fun hmat 0) 0
  have h01 := congr_fun (congr_fun hmat 0) 1
  have h10 := congr_fun (congr_fun hmat 1) 0
  have h11 := congr_fun (congr_fun hmat 1) 1
  simp only [lorentzJ, mat2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.of_apply, mul_one, mul_zero, mul_neg, add_zero, zero_add] at h00 h01 h10 h11
  have hquad :
      star (M.mulVec w 0) * M.mulVec w 0 - star (M.mulVec w 1) * M.mulVec w 1 =
        star (w 0) * w 0 - star (w 1) * w 1 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul]
    linear_combination (star (w 0) * w 0) * h00 + (star (w 0) * w 1) * h01 +
      (star (w 1) * w 0) * h10 + (star (w 1) * w 1) * h11
  have hre := congr_arg Complex.re hquad
  have hnorm_sq : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [Complex.sub_re, Complex.sub_re, hnorm_sq, hnorm_sq, hnorm_sq, hnorm_sq] at hre
  exact hre

/-- Every `SU(1,1)` matrix satisfies `M 1 1 = star (M 0 0)`. -/
lemma isSU11_one_one_eq_star_zero_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    M 1 1 = star (M 0 0) := by
  obtain ⟨hdet, hmat⟩ := (isSU11_def M).mp hM
  have h00 := congr_fun (congr_fun hmat 0) 0
  have h01 := congr_fun (congr_fun hmat 0) 1
  simp only [lorentzJ, mat2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.of_apply, mul_one, mul_zero, mul_neg, add_zero, zero_add] at h00 h01
  rw [Matrix.det_fin_two] at hdet
  linear_combination star (M 0 0) * hdet + M 1 0 * h01 - M 1 1 * h00

/-- Every `SU(1,1)` matrix has purely real trace. -/
theorem isSU11_trace_im_eq_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    M.trace.im = 0 := by
  rw [Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, isSU11_one_one_eq_star_zero_zero hM, Complex.add_im,
    Complex.star_def, Complex.conj_im, add_neg_cancel]

/-- The trace of an `SU(1,1)` matrix equals the complex cast of its real part. -/
lemma isSU11_trace_eq_re {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    M.trace = (M.trace.re : ℂ) :=
  Complex.ext rfl (isSU11_trace_im_eq_zero hM)

/-- Any unit-determinant matrix of the form `mat2 a b (star b) (star a)` belongs to `SU(1,1)`. -/
lemma su11Form_isSU11 {a b : ℂ} (hdet : (mat2 a b (star b) (star a)).det = 1) :
    IsSU11 (mat2 a b (star b) (star a)) := by
  rw [isSU11_def]
  refine ⟨hdet, ?_⟩
  rw [det_mat2] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [lorentzJ, mat2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, star_star, mul_one, mul_zero, mul_neg, add_zero, zero_add]
  · linear_combination hdet
  · ring
  · ring
  · linear_combination -hdet

/-- For a matrix `mat2 a b (star b) (star a)`, conservation of `|\alpha|^2 - |\beta|^2`
for all `(\alpha, \beta) \in \mathbb{C}^2` is equivalent to `\det(M) = 1`. -/
theorem su11Form_det_eq_one_iff_conserves_lorentzNorm (a b : ℂ) :
    (mat2 a b (star b) (star a)).det = 1 ↔
      ∀ w : Fin 2 → ℂ,
        ‖(mat2 a b (star b) (star a)).mulVec w 0‖ ^ 2 -
          ‖(mat2 a b (star b) (star a)).mulVec w 1‖ ^ 2 =
            ‖w 0‖ ^ 2 - ‖w 1‖ ^ 2 := by
  constructor
  · intro hdet
    exact isSU11_conserves_lorentzNorm (su11Form_isSU11 hdet)
  · intro hcons
    have h0 := hcons ![1, 0]
    simp only [mat2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
      Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] at h0
    rw [det_mat2]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.one_re]
      linarith
    · simp only [Complex.sub_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.one_im]
      ring

/-- Free-propagation transfer matrix `\mathrm{diag}(e^{-i\Omega\tau}, e^{i\Omega\tau})` over a
homogeneous interval of frequency `\Omega` and duration `\tau`. -/
noncomputable def propTransferMatrix (Ω τ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 (Complex.exp (-Complex.I * (Ω : ℂ) * (τ : ℂ))) 0 0
    (Complex.exp (Complex.I * (Ω : ℂ) * (τ : ℂ)))

@[simp]
lemma propTransferMatrix_zero_zero (Ω τ : ℝ) :
    propTransferMatrix Ω τ 0 0 = Complex.exp (-Complex.I * (Ω : ℂ) * (τ : ℂ)) := by
  simp [propTransferMatrix]

@[simp]
lemma propTransferMatrix_zero_one (Ω τ : ℝ) : propTransferMatrix Ω τ 0 1 = 0 := by
  simp [propTransferMatrix]

@[simp]
lemma propTransferMatrix_one_zero (Ω τ : ℝ) : propTransferMatrix Ω τ 1 0 = 0 := by
  simp [propTransferMatrix]

@[simp]
lemma propTransferMatrix_one_one (Ω τ : ℝ) :
    propTransferMatrix Ω τ 1 1 = Complex.exp (Complex.I * (Ω : ℂ) * (τ : ℂ)) := by
  simp [propTransferMatrix]

/-- `propTransferMatrix Ω τ` belongs to `SU(1,1)`. -/
theorem isSU11_propTransferMatrix (Ω τ : ℝ) : IsSU11 (propTransferMatrix Ω τ) := by
  have hexp : Complex.exp (-Complex.I * (Ω : ℂ) * (τ : ℂ)) *
      Complex.exp (Complex.I * (Ω : ℂ) * (τ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : -Complex.I * (Ω : ℂ) * (τ : ℂ) + Complex.I * (Ω : ℂ) * (τ : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hform : propTransferMatrix Ω τ =
      mat2 (Complex.exp (-Complex.I * (Ω : ℂ) * (τ : ℂ))) 0 (star 0)
        (star (Complex.exp (-Complex.I * (Ω : ℂ) * (τ : ℂ)))) := by
    simp only [propTransferMatrix, star_zero, Complex.star_def, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofReal]
  rw [hform]
  refine su11Form_isSU11 ?_
  rw [← hform]
  simpa [propTransferMatrix] using hexp

/-- Flux-normalized transfer matrix across a temporal slab of frequency `\Omega_1 > 0` and
duration `\tau` embedded in background `\Omega_0 > 0`. -/
noncomputable def slabTransferMatrix (Ω₀ Ω₁ τ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := Real.cos (Ω₁ * τ)
  let s : ℂ := Real.sin (Ω₁ * τ)
  let p : ℂ := (Ω₁ / Ω₀ + Ω₀ / Ω₁) / 2
  let m : ℂ := (Ω₁ / Ω₀ - Ω₀ / Ω₁) / 2
  mat2 (c - Complex.I * p * s) (-Complex.I * m * s)
    (Complex.I * m * s) (c + Complex.I * p * s)

@[simp]
lemma slabTransferMatrix_zero_zero (Ω₀ Ω₁ τ : ℝ) :
    slabTransferMatrix Ω₀ Ω₁ τ 0 0 =
      (Real.cos (Ω₁ * τ) : ℂ) -
        Complex.I * (((Ω₁ : ℂ) / (Ω₀ : ℂ) + (Ω₀ : ℂ) / (Ω₁ : ℂ)) / 2) *
          (Real.sin (Ω₁ * τ) : ℂ) := by
  simp [slabTransferMatrix]

@[simp]
lemma slabTransferMatrix_zero_one (Ω₀ Ω₁ τ : ℝ) :
    slabTransferMatrix Ω₀ Ω₁ τ 0 1 =
      -Complex.I * (((Ω₁ : ℂ) / (Ω₀ : ℂ) - (Ω₀ : ℂ) / (Ω₁ : ℂ)) / 2) *
        (Real.sin (Ω₁ * τ) : ℂ) := by
  simp [slabTransferMatrix]

@[simp]
lemma slabTransferMatrix_one_zero (Ω₀ Ω₁ τ : ℝ) :
    slabTransferMatrix Ω₀ Ω₁ τ 1 0 =
      Complex.I * (((Ω₁ : ℂ) / (Ω₀ : ℂ) - (Ω₀ : ℂ) / (Ω₁ : ℂ)) / 2) *
        (Real.sin (Ω₁ * τ) : ℂ) := by
  simp [slabTransferMatrix]

@[simp]
lemma slabTransferMatrix_one_one (Ω₀ Ω₁ τ : ℝ) :
    slabTransferMatrix Ω₀ Ω₁ τ 1 1 =
      (Real.cos (Ω₁ * τ) : ℂ) +
        Complex.I * (((Ω₁ : ℂ) / (Ω₀ : ℂ) + (Ω₀ : ℂ) / (Ω₁ : ℂ)) / 2) *
          (Real.sin (Ω₁ * τ) : ℂ) := by
  simp [slabTransferMatrix]

/-- `slabTransferMatrix Ω₀ Ω₁ τ` belongs to `SU(1,1)` whenever `\Omega_0 > 0` and `\Omega_1 > 0`. -/
theorem isSU11_slabTransferMatrix {Ω₀ Ω₁ : ℝ} (hΩ₀ : 0 < Ω₀) (hΩ₁ : 0 < Ω₁) (τ : ℝ) :
    IsSU11 (slabTransferMatrix Ω₀ Ω₁ τ) := by
  have hΩ₀_ne : (Ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hΩ₀)
  have hΩ₁_ne : (Ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hΩ₁)
  have htrig : (Real.cos (Ω₁ * τ) : ℂ) ^ 2 + (Real.sin (Ω₁ * τ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Ω₁ * τ)
  have hpm : (((Ω₁ : ℂ) / (Ω₀ : ℂ) + (Ω₀ : ℂ) / (Ω₁ : ℂ)) / 2) ^ 2 -
      (((Ω₁ : ℂ) / (Ω₀ : ℂ) - (Ω₀ : ℂ) / (Ω₁ : ℂ)) / 2) ^ 2 = 1 := by
    field_simp [hΩ₀_ne, hΩ₁_ne]
    ring
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hdet : (slabTransferMatrix Ω₀ Ω₁ τ).det = 1 := by
    simp only [slabTransferMatrix, det_mat2]
    linear_combination htrig + ((Real.sin (Ω₁ * τ) : ℂ) ^ 2) * hpm -
      ((((Ω₁ : ℂ) / (Ω₀ : ℂ) + (Ω₀ : ℂ) / (Ω₁ : ℂ)) / 2) ^ 2 -
        (((Ω₁ : ℂ) / (Ω₀ : ℂ) - (Ω₀ : ℂ) / (Ω₁ : ℂ)) / 2) ^ 2) *
        (Real.sin (Ω₁ * τ) : ℂ) ^ 2 * hI
  let c : ℂ := Real.cos (Ω₁ * τ)
  let s : ℂ := Real.sin (Ω₁ * τ)
  let p : ℂ := (Ω₁ / Ω₀ + Ω₀ / Ω₁) / 2
  let m : ℂ := (Ω₁ / Ω₀ - Ω₀ / Ω₁) / 2
  have hform : slabTransferMatrix Ω₀ Ω₁ τ =
      mat2 (c - Complex.I * p * s) (-Complex.I * m * s)
        (star (-Complex.I * m * s)) (star (c - Complex.I * p * s)) := by
    simp only [slabTransferMatrix, c, s, p, m]
    congr 1 <;>
    · simp only [star_sub, star_mul, star_neg, star_div₀, star_add, Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
      ring
  rw [hform]
  refine su11Form_isSU11 ?_
  rwa [← hform]

/-- `slabTransferMatrix Ω₀ Ω₁ τ` arises directly from `$C^1$` continuity of `\hat{u}` and
`\partial_t \hat{u}` across the two temporal interfaces (`t = 0` and `t = \tau`) of a slab of
frequency `\Omega_1` in background `\Omega_0`, conjugated by
`\mathrm{diag}(\sqrt{\Omega_0}, \sqrt{\Omega_0})`. -/
theorem slabTransferMatrix_matches_c1_interface {Ω₀ Ω₁ : ℝ} (hΩ₀ : 0 < Ω₀) (hΩ₁ : 0 < Ω₁)
    (τ : ℝ) (α₀ β₀ α₁ β₁ α₂ β₂ : ℂ)
    (hu0 : planeWaveMode α₀ β₀ Ω₀ 0 = planeWaveMode α₁ β₁ Ω₁ 0)
    (hdu0 : deriv (planeWaveMode α₀ β₀ Ω₀) 0 = deriv (planeWaveMode α₁ β₁ Ω₁) 0)
    (hu1 : planeWaveMode α₁ β₁ Ω₁ τ = planeWaveMode α₂ β₂ Ω₀ 0)
    (hdu1 : deriv (planeWaveMode α₁ β₁ Ω₁) τ = deriv (planeWaveMode α₂ β₂ Ω₀) 0) :
    (slabTransferMatrix Ω₀ Ω₁ τ).mulVec
        ![(Real.sqrt Ω₀ : ℂ) * α₀, (Real.sqrt Ω₀ : ℂ) * β₀] =
      ![(Real.sqrt Ω₀ : ℂ) * α₂, (Real.sqrt Ω₀ : ℂ) * β₂] := by
  simp only [planeWaveMode_def, deriv_planeWaveMode, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one] at hu0 hdu0 hu1 hdu1
  have hΩ₀_ne : (Ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hΩ₀)
  have hΩ₁_ne : (Ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hΩ₁)
  have heuler_pos : Complex.exp (Complex.I * (Ω₁ : ℂ) * (τ : ℂ)) =
      (Real.cos (Ω₁ * τ) : ℂ) + Complex.I * (Real.sin (Ω₁ * τ) : ℂ) := by
    have harg : Complex.I * (Ω₁ : ℂ) * (τ : ℂ) = ((Ω₁ * τ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have heuler_neg : Complex.exp (-Complex.I * (Ω₁ : ℂ) * (τ : ℂ)) =
      (Real.cos (Ω₁ * τ) : ℂ) - Complex.I * (Real.sin (Ω₁ * τ) : ℂ) := by
    have harg : -Complex.I * (Ω₁ : ℂ) * (τ : ℂ) = ((-(Ω₁ * τ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [heuler_neg, heuler_pos] at hu1 hdu1
  have hdiff0 : (Ω₁ : ℂ) * (α₁ - β₁) = (Ω₀ : ℂ) * (α₀ - β₀) := by
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination Complex.I * hdu0.symm +
      ((Ω₁ : ℂ) * (α₁ - β₁) - (Ω₀ : ℂ) * (α₀ - β₀)) * hI
  have hdiff1 : (Ω₀ : ℂ) * (α₂ - β₂) = (Ω₁ : ℂ) *
      (α₁ * ((Real.cos (Ω₁ * τ) : ℂ) - Complex.I * (Real.sin (Ω₁ * τ) : ℂ)) -
        β₁ * ((Real.cos (Ω₁ * τ) : ℂ) + Complex.I * (Real.sin (Ω₁ * τ) : ℂ))) := by
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination Complex.I * hdu1.symm +
      ((Ω₀ : ℂ) * (α₂ - β₂) - (Ω₁ : ℂ) *
        (α₁ * ((Real.cos (Ω₁ * τ) : ℂ) - Complex.I * (Real.sin (Ω₁ * τ) : ℂ)) -
          β₁ * ((Real.cos (Ω₁ * τ) : ℂ) + Complex.I * (Real.sin (Ω₁ * τ) : ℂ)))) * hI
  have hα₂_eq : 2 * (Ω₀ : ℂ) * (Ω₁ : ℂ) * α₂ =
      ((2 * (Ω₀ : ℂ) * (Ω₁ : ℂ) * (Real.cos (Ω₁ * τ) : ℂ) -
          Complex.I * ((Ω₁ : ℂ) ^ 2 + (Ω₀ : ℂ) ^ 2) * (Real.sin (Ω₁ * τ) : ℂ)) * α₀ +
        (-Complex.I * ((Ω₁ : ℂ) ^ 2 - (Ω₀ : ℂ) ^ 2) * (Real.sin (Ω₁ * τ) : ℂ)) * β₀) := by
    linear_combination
      -((Ω₀ : ℂ) * (Real.cos (Ω₁ * τ) : ℂ) - Complex.I * (Ω₁ : ℂ) * (Real.sin (Ω₁ * τ) : ℂ)) *
        (Ω₁ : ℂ) * hu0 +
      ((Ω₁ : ℂ) * (Real.cos (Ω₁ * τ) : ℂ) - Complex.I * (Ω₀ : ℂ) * (Real.sin (Ω₁ * τ) : ℂ)) *
        hdiff0 -
      (Ω₁ : ℂ) * (Ω₀ : ℂ) * hu1 +
      (Ω₁ : ℂ) * hdiff1
  have hβ₂_eq : 2 * (Ω₀ : ℂ) * (Ω₁ : ℂ) * β₂ =
      ((Complex.I * ((Ω₁ : ℂ) ^ 2 - (Ω₀ : ℂ) ^ 2) * (Real.sin (Ω₁ * τ) : ℂ)) * α₀ +
        (2 * (Ω₀ : ℂ) * (Ω₁ : ℂ) * (Real.cos (Ω₁ * τ) : ℂ) +
          Complex.I * ((Ω₁ : ℂ) ^ 2 + (Ω₀ : ℂ) ^ 2) * (Real.sin (Ω₁ * τ) : ℂ)) * β₀) := by
    linear_combination
      -((Ω₀ : ℂ) * (Real.cos (Ω₁ * τ) : ℂ) + Complex.I * (Ω₁ : ℂ) * (Real.sin (Ω₁ * τ) : ℂ)) *
        (Ω₁ : ℂ) * hu0 -
      ((Ω₁ : ℂ) * (Real.cos (Ω₁ * τ) : ℂ) + Complex.I * (Ω₀ : ℂ) * (Real.sin (Ω₁ * τ) : ℂ)) *
        hdiff0 -
      (Ω₁ : ℂ) * (Ω₀ : ℂ) * hu1 -
      (Ω₁ : ℂ) * hdiff1
  ext i
  fin_cases i
  · simp only [slabTransferMatrix, mat2, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta]
    field_simp [hΩ₀_ne, hΩ₁_ne]
    linear_combination -(Real.sqrt Ω₀ : ℂ) * hα₂_eq
  · simp only [slabTransferMatrix, mat2, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
    field_simp [hΩ₀_ne, hΩ₁_ne]
    linear_combination -(Real.sqrt Ω₀ : ℂ) * hβ₂_eq

/-- Supercell transfer matrix along a binary word `w` (`false` = `A`, `true` = `B`),
acting in chronological propagation order (`M_{u ++ v} = M_v * M_u`). -/
def wordTransferMatrix (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) (w : List Bool) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  w.foldl (fun acc b ↦ (if b then M_B else M_A) * acc) 1

@[simp]
lemma wordTransferMatrix_nil (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) :
    wordTransferMatrix M_A M_B [] = 1 := by
  simp [wordTransferMatrix]

@[simp]
lemma wordTransferMatrix_singleton_false (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) :
    wordTransferMatrix M_A M_B [false] = M_A := by
  simp [wordTransferMatrix]

@[simp]
lemma wordTransferMatrix_singleton_true (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) :
    wordTransferMatrix M_A M_B [true] = M_B := by
  simp [wordTransferMatrix]

private lemma foldl_mul_init (M_A M_B P : Matrix (Fin 2) (Fin 2) ℂ) (w : List Bool) :
    w.foldl (fun acc b ↦ (if b then M_B else M_A) * acc) P =
      wordTransferMatrix M_A M_B w * P := by
  induction w generalizing P with
  | nil => simp [wordTransferMatrix]
  | cons b ws ih =>
    simp only [wordTransferMatrix, List.foldl_cons, mul_one]
    rw [ih ((if b then M_B else M_A) * P), ih (if b then M_B else M_A), Matrix.mul_assoc]

/-- Concatenation of modulation blocks composes transfer matrices in propagation order. -/
@[simp]
theorem wordTransferMatrix_append (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) (u v : List Bool) :
    wordTransferMatrix M_A M_B (u ++ v) =
      wordTransferMatrix M_A M_B v * wordTransferMatrix M_A M_B u := by
  simp only [wordTransferMatrix, List.foldl_append]
  exact foldl_mul_init M_A M_B _ v

/-- Transfer matrix `\mathcal{M}_{\mathcal{F}_n}` of the `n`-th Fibonacci supercell. -/
def fibTransferMatrix (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  wordTransferMatrix M_A M_B (fibWord n)

@[simp]
lemma fibTransferMatrix_zero (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) :
    fibTransferMatrix M_A M_B 0 = M_B := by
  simp [fibTransferMatrix]

@[simp]
lemma fibTransferMatrix_one (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) :
    fibTransferMatrix M_A M_B 1 = M_A := by
  simp [fibTransferMatrix]

/-- Multiplicative Fibonacci recurrence `\mathcal{M}_{\mathcal{F}_{n+2}} =
\mathcal{M}_{\mathcal{F}_n} \mathcal{M}_{\mathcal{F}_{n+1}}`. -/
theorem fibTransferMatrix_add_two (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    fibTransferMatrix M_A M_B (n + 2) =
      fibTransferMatrix M_A M_B n * fibTransferMatrix M_A M_B (n + 1) := by
  simp [fibTransferMatrix]

/-- Every supercell transfer matrix `\mathcal{M}_{\mathcal{F}_n}` belongs to `SU(1,1)`
whenever `M_A, M_B \in SU(1,1)`. -/
theorem isSU11_fibTransferMatrix {M_A M_B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsSU11 M_A) (hB : IsSU11 M_B) (n : ℕ) :
    IsSU11 (fibTransferMatrix M_A M_B n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa using hB
    | 1 => simpa using hA
    | k + 2 =>
      rw [fibTransferMatrix_add_two]
      exact isSU11_mul (ih k (by omega)) (ih (k + 1) (by omega))

/-- Every supercell transfer matrix `\mathcal{M}_{\mathcal{F}_n}` has unit determinant. -/
theorem det_fibTransferMatrix_eq_one {M_A M_B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsSU11 M_A) (hB : IsSU11 M_B) (n : ℕ) :
    (fibTransferMatrix M_A M_B n).det = 1 :=
  (isSU11_fibTransferMatrix hA hB n).1

/-- Every supercell transfer matrix `\mathcal{M}_{\mathcal{F}_n}` has purely real trace. -/
theorem trace_im_fibTransferMatrix_eq_zero {M_A M_B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsSU11 M_A) (hB : IsSU11 M_B) (n : ℕ) :
    (fibTransferMatrix M_A M_B n).trace.im = 0 :=
  isSU11_trace_im_eq_zero (isSU11_fibTransferMatrix hA hB n)

end Papers.arxiv_2511_11140
