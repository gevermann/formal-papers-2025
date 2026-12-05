module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars T. Kyllingstad, "Co-simulation errors
   due to step size changes", arXiv:2512.13845 (v1), https://arxiv.org/abs/2512.13845. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13845.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Example 1: Damped Harmonic Oscillator Co-Simulation

This module formalizes Section 2 of `arXiv:2512.13845v1` under standard Lean axioms, analyzing
displacement discrepancy in a zero-order hold (ZOH) co-simulation of a damped mass--spring--damper
oscillator split into a spring--damper subsystem $S_1$ and a mass subsystem $S_2$.

## Main declarations

- `Papers.arxiv_2512_13845.IsDampedHarmonicOscillator`: continuous damped harmonic oscillator
  ODE $m \ddot{x}(\tau) + c \dot{x}(\tau) + k x(\tau) = 0$.
- `Papers.arxiv_2512_13845.oscillator_step_x1`, `oscillator_step_v2`, `oscillator_step_x2`:
  exact analytic step recurrences over $(t[n], t[n+1]]$ under ZOH input extrapolation.
- `Papers.arxiv_2512_13845.oscillator_x1_sum`, `oscillator_x2_sum`, `oscillator_v2_sum`:
  unrolled closed-form sums over $n$ macro steps.
- `Papers.arxiv_2512_13845.oscillator_discrepancy_sum`, `oscillator_discrepancy_abel`:
  compact sum and Abel-transformed formulas for $\Delta x[n] = x_1[n] - x_2[n]$.
- `Papers.arxiv_2512_13845.oscillator_fixed_step_discrepancy`,
  `oscillator_fixed_step_tendsto`: fixed-step discrepancy and asymptotic limit
  $\Delta x[\infty] = \frac{1}{2} v_2[0] \Delta t_{\mathrm{fixed}}$.
- `Papers.arxiv_2512_13845.oscillator_twoStep_discrepancy`, `oscillator_twoStep_tendsto`:
  single step-size change discrepancy and asymptotic limit
  $\Delta x[\infty] = \frac{1}{2} v_2[0] \Delta t_1 + \frac{1}{2} v_2[K] (\Delta t_2 - \Delta t_1)$.
- `Papers.arxiv_2512_13845.oscillator_step_witness`: concrete joint-satisfiability witness
  for the coupled recurrences on a two-step grid.

## Source correspondence

- Continuous damped harmonic oscillator and unit-parameter specialization $m = c = k = 1$
  (Equation (1)): `paper.tex` lines 131–138.
- Co-simulation subsystems $S_1, S_2$ and coupling constraints (Equations (2)–(9) and Figure 2):
  `paper.tex` lines 151–199.
- Analytic step recurrences (Equations (10)–(12)):
  `paper.tex` lines 204–211.
- Unrolled sums and displacement discrepancy (Equations (13)–(18)):
  `paper.tex` lines 295 and 360–379.
- Fixed-step and single-step-change asymptotic discrepancies (Equations (19)–(25)):
  `paper.tex` lines 397–444.
-/

public section

open scoped BigOperators
open MeasureTheory intervalIntegral

namespace Papers.arxiv_2512_13845

/-- Continuous damped harmonic oscillator equation
$m \ddot{x}(\tau) + c \dot{x}(\tau) + k x(\tau) = 0$ (`paper.tex:133`). -/
def IsDampedHarmonicOscillator (m c k : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ τ : ℝ, m * deriv (deriv x) τ + c * deriv x τ + k * x τ = 0

/-- Definitional equation for `IsDampedHarmonicOscillator`. -/
theorem isDampedHarmonicOscillator_def (m c k : ℝ) (x : ℝ → ℝ) :
    IsDampedHarmonicOscillator m c k x ↔
      ∀ τ : ℝ, m * deriv (deriv x) τ + c * deriv x τ + k * x τ = 0 :=
  Iff.rfl

/-- Simplification lemma for `IsDampedHarmonicOscillator`. -/
@[simp]
theorem isDampedHarmonicOscillator_iff (m c k : ℝ) (x : ℝ → ℝ) :
    IsDampedHarmonicOscillator m c k x ↔
      ∀ τ : ℝ, m * deriv (deriv x) τ + c * deriv x τ + k * x τ = 0 :=
  Iff.rfl

/-- Dimensionless specialization $m = c = k = 1$ of the damped harmonic oscillator equation
(`paper.tex:136`): $\ddot{x}(\tau) + \dot{x}(\tau) + x(\tau) = 0$. -/
theorem isDampedHarmonicOscillator_unit_iff (x : ℝ → ℝ) :
    IsDampedHarmonicOscillator 1 1 1 x ↔
      ∀ τ : ℝ, deriv (deriv x) τ + deriv x τ + x τ = 0 := by
  simp only [isDampedHarmonicOscillator_iff, one_mul]

/-- Output force $y_1[n] = -k x_1[n] - c u_1[n]$ of the spring--damper simulation unit $S_1$
(`paper.tex:174`). -/
def springDamperOutput (k c : ℝ) (x₁ u₁ : ℕ → ℝ) (n : ℕ) : ℝ :=
  -k * x₁ n - c * u₁ n

/-- Definitional equation for `springDamperOutput`. -/
theorem springDamperOutput_def (k c : ℝ) (x₁ u₁ : ℕ → ℝ) (n : ℕ) :
    springDamperOutput k c x₁ u₁ n = -k * x₁ n - c * u₁ n := by
  simp only [springDamperOutput]

/-- Evaluation lemma for `springDamperOutput`. -/
@[simp]
theorem springDamperOutput_apply (k c : ℝ) (x₁ u₁ : ℕ → ℝ) (n : ℕ) :
    springDamperOutput k c x₁ u₁ n = -k * x₁ n - c * u₁ n := by
  simp only [springDamperOutput]

/-- Output velocity $y_2[n] = v_2[n]$ of the mass simulation unit $S_2$
(Equation (7), `paper.tex:192`). -/
def massOutput (v₂ : ℕ → ℝ) (n : ℕ) : ℝ :=
  v₂ n

/-- Definitional equation for `massOutput`. -/
theorem massOutput_def (v₂ : ℕ → ℝ) (n : ℕ) :
    massOutput v₂ n = v₂ n := by
  simp only [massOutput]

/-- Evaluation lemma for `massOutput`. -/
@[simp]
theorem massOutput_apply (v₂ : ℕ → ℝ) (n : ℕ) :
    massOutput v₂ n = v₂ n := by
  simp only [massOutput]

/-- Combining the velocity output equation $y_2[n] = v_2[n]$ and velocity coupling constraint
$u_1[n] = y_2[n]$ yields $u_1[n] = v_2[n]$ (`paper.tex:192, 196, 373`). -/
theorem coupling_velocity_eq {u₁ y₂ v₂ : ℕ → ℝ}
    (hy₂ : ∀ n, y₂ n = massOutput v₂ n)
    (hu₁ : ∀ n, u₁ n = y₂ n) (n : ℕ) :
    u₁ n = v₂ n := by
  rw [hu₁ n, hy₂ n, massOutput_apply]

/-- Analytic step recurrence for the displacement state $x_1$ of subsystem $S_1$ driven by
$\dot{x}_1(\tau) = \tilde{u}_1(\tau)$ on $(t[n], t[n+1]]$
(Equation (10), `paper.tex:204`). -/
theorem oscillator_step_x1 {t : ℕ → ℝ} (ht : StrictMono t) (u₁ x₁ : ℕ → ℝ) (x₁Cont : ℝ → ℝ)
    (hx₁_grid : ∀ k, x₁Cont (t k) = x₁ k)
    (hx₁_cont : ∀ n, ContinuousOn x₁Cont (Set.Icc (t n) (t (n + 1))))
    (hx₁_deriv : ∀ n, ∀ τ ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt x₁Cont (zoh t u₁ τ) τ)
    (n : ℕ) :
    x₁ (n + 1) = x₁ n + u₁ n * stepSize t n :=
  zoh_ode_step ht u₁ x₁ x₁Cont hx₁_grid hx₁_cont hx₁_deriv n

/-- Analytic step recurrence for the velocity state $v_2$ of subsystem $S_2$ driven by
$\dot{v}_2(\tau) = \frac{1}{m}\tilde{u}_2(\tau)$ on $(t[n], t[n+1]]$
(Equation (12), `paper.tex:208`). -/
theorem oscillator_step_v2 (m : ℝ) {t : ℕ → ℝ} (ht : StrictMono t) (u₂ v₂ : ℕ → ℝ)
    (v₂Cont : ℝ → ℝ)
    (hv₂_grid : ∀ k, v₂Cont (t k) = v₂ k)
    (hv₂_cont : ∀ n, ContinuousOn v₂Cont (Set.Icc (t n) (t (n + 1))))
    (hv₂_deriv : ∀ n, ∀ τ ∈ Set.Ioo (t n) (t (n + 1)),
      HasDerivAt v₂Cont ((1 / m) * zoh t u₂ τ) τ)
    (n : ℕ) :
    v₂ (n + 1) = v₂ n + (1 / m) * u₂ n * stepSize t n := by
  have hle : t n ≤ t (n + 1) := ht.monotone (Nat.le_succ n)
  have hderiv' : ∀ τ ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt v₂Cont ((1 / m) * u₂ n) τ :=
    fun τ hτ ↦ by
      have hz : zoh t u₂ τ = u₂ n := zoh_eq_of_mem_Ioc ht u₂ n ⟨hτ.1, hτ.2.le⟩
      rw [← hz]
      exact hv₂_deriv n τ hτ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle (hv₂_cont n) hderiv'
    intervalIntegrable_const
  rw [hv₂_grid (n + 1), hv₂_grid n, intervalIntegral.integral_const, smul_eq_mul] at hftc
  rw [stepSize_apply]
  linarith

/-- On each closed macro step $[t[n], t[n+1]]$, the continuous velocity trajectory $v_2(\tau)$
satisfying $\dot{v}_2(\tau) = \frac{1}{m}\tilde{u}_2(\tau)$ is affine:
$v_2(\tau) = v_2[n] + \frac{1}{m} u_2[n] (\tau - t[n])$. -/
private theorem v2Cont_eq_on_Icc (m : ℝ) {t : ℕ → ℝ} (ht : StrictMono t) (u₂ v₂ : ℕ → ℝ)
    (v₂Cont : ℝ → ℝ)
    (hv₂_grid : ∀ k, v₂Cont (t k) = v₂ k)
    (hv₂_cont : ∀ n, ContinuousOn v₂Cont (Set.Icc (t n) (t (n + 1))))
    (hv₂_deriv : ∀ n, ∀ τ ∈ Set.Ioo (t n) (t (n + 1)),
      HasDerivAt v₂Cont ((1 / m) * zoh t u₂ τ) τ)
    (n : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (t n) (t (n + 1))) :
    v₂Cont τ = v₂ n + (1 / m) * u₂ n * (τ - t n) := by
  have hsub : Set.Icc (t n) τ ⊆ Set.Icc (t n) (t (n + 1)) := Set.Icc_subset_Icc_right hτ.2
  have hderiv' : ∀ s ∈ Set.Ioo (t n) τ, HasDerivAt v₂Cont ((1 / m) * u₂ n) s := fun s hs ↦ by
    have hs' : s ∈ Set.Ioo (t n) (t (n + 1)) := ⟨hs.1, lt_of_lt_of_le hs.2 hτ.2⟩
    have hz : zoh t u₂ s = u₂ n := zoh_eq_of_mem_Ioc ht u₂ n ⟨hs'.1, hs'.2.le⟩
    rw [← hz]
    exact hv₂_deriv n s hs'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 ((hv₂_cont n).mono hsub)
    hderiv' intervalIntegrable_const
  rw [hv₂_grid n, intervalIntegral.integral_const, smul_eq_mul] at hftc
  linarith

/-- Analytic step recurrence for the displacement state $x_2$ of subsystem $S_2$ driven by
$\dot{x}_2(\tau) = v_2(\tau)$ and $\dot{v}_2(\tau) = \frac{1}{m}\tilde{u}_2(\tau)$ on
$(t[n], t[n+1]]$ (Equation (11), `paper.tex:206`). -/
theorem oscillator_step_x2 (m : ℝ) {t : ℕ → ℝ} (ht : StrictMono t) (u₂ x₂ v₂ : ℕ → ℝ)
    (x₂Cont v₂Cont : ℝ → ℝ)
    (hx₂_grid : ∀ k, x₂Cont (t k) = x₂ k)
    (hx₂_cont : ∀ n, ContinuousOn x₂Cont (Set.Icc (t n) (t (n + 1))))
    (hx₂_deriv : ∀ n, ∀ τ ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt x₂Cont (v₂Cont τ) τ)
    (hv₂_grid : ∀ k, v₂Cont (t k) = v₂ k)
    (hv₂_cont : ∀ n, ContinuousOn v₂Cont (Set.Icc (t n) (t (n + 1))))
    (hv₂_deriv : ∀ n, ∀ τ ∈ Set.Ioo (t n) (t (n + 1)),
      HasDerivAt v₂Cont ((1 / m) * zoh t u₂ τ) τ)
    (n : ℕ) :
    x₂ (n + 1) = x₂ n + v₂ n * stepSize t n + (1 / (2 * m)) * u₂ n * (stepSize t n) ^ 2 := by
  have hle : t n ≤ t (n + 1) := ht.monotone (Nat.le_succ n)
  let poly : ℝ → ℝ := fun τ ↦
    x₂ n + v₂ n * (τ - t n) + (1 / (2 * m)) * u₂ n * (τ - t n) ^ 2
  have hpoly_deriv : ∀ τ : ℝ, HasDerivAt poly (v₂ n + (1 / m) * u₂ n * (τ - t n)) τ := by
    intro τ
    have h1 : HasDerivAt (fun s : ℝ ↦ s - t n) 1 τ := (hasDerivAt_id τ).sub_const (t n)
    have h2 : HasDerivAt (fun s : ℝ ↦ x₂ n + v₂ n * (s - t n)) (v₂ n * 1) τ :=
      (h1.const_mul (v₂ n)).const_add (x₂ n)
    have h3 : HasDerivAt (fun s : ℝ ↦ (s - t n) ^ 2) ((2 : ℕ) * (τ - t n) ^ (2 - 1) * 1) τ :=
      h1.pow 2
    have h4 : HasDerivAt (fun s : ℝ ↦ (1 / (2 * m)) * u₂ n * (s - t n) ^ 2)
        ((1 / (2 * m)) * u₂ n * ((2 : ℕ) * (τ - t n) ^ (2 - 1) * 1)) τ :=
      h3.const_mul ((1 / (2 * m)) * u₂ n)
    convert h2.add h4 using 1
    norm_num
    ring
  have hdiff_cont : ContinuousOn (fun τ ↦ x₂Cont τ - poly τ) (Set.Icc (t n) (t (n + 1))) :=
    (hx₂_cont n).sub (by fun_prop)
  have hdiff_deriv : ∀ τ ∈ Set.Ioo (t n) (t (n + 1)),
      HasDerivAt (fun s ↦ x₂Cont s - poly s) 0 τ := fun τ hτ ↦ by
    have hv := v2Cont_eq_on_Icc m ht u₂ v₂ v₂Cont hv₂_grid hv₂_cont hv₂_deriv n ⟨hτ.1.le, hτ.2.le⟩
    have hx := hx₂_deriv n τ hτ
    rw [hv] at hx
    have hsub := hx.sub (hpoly_deriv τ)
    rw [sub_self] at hsub
    exact hsub
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hdiff_cont hdiff_deriv
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, poly, sub_self, mul_zero,
    zero_pow (by norm_num : 2 ≠ 0), add_zero, hx₂_grid] at hftc
  rw [stepSize_apply]
  linarith

/-- Unrolled closed-form sum for the displacement $x_1[n]$ over $n$ macro steps
(`paper.tex:360`). -/
theorem oscillator_x1_sum (t u₁ x₁ : ℕ → ℝ)
    (hx₁_step : ∀ i, x₁ (i + 1) = x₁ i + u₁ i * stepSize t i) (n : ℕ) :
    x₁ n = x₁ 0 + ∑ i ∈ Finset.range n, u₁ i * stepSize t i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hx₁_step n, ih, Finset.sum_range_succ]
    ring

/-- Unrolled closed-form sum for the displacement $x_2[n]$ over $n$ macro steps
(`paper.tex:361-364`). -/
theorem oscillator_x2_sum (m : ℝ) (t u₂ x₂ v₂ : ℕ → ℝ)
    (hx₂_step : ∀ i,
      x₂ (i + 1) = x₂ i + v₂ i * stepSize t i + (1 / (2 * m)) * u₂ i * (stepSize t i) ^ 2)
    (n : ℕ) :
    x₂ n = x₂ 0 + ∑ i ∈ Finset.range n,
      (v₂ i * stepSize t i + (1 / (2 * m)) * u₂ i * (stepSize t i) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hx₂_step n, ih, Finset.sum_range_succ]
    ring

/-- Unrolled closed-form sum for the velocity $v_2[n]$ over $n$ macro steps
(Equation (16), `paper.tex:365`). -/
theorem oscillator_v2_sum (m : ℝ) (t u₂ v₂ : ℕ → ℝ)
    (hv₂_step : ∀ i, v₂ (i + 1) = v₂ i + (1 / m) * u₂ i * stepSize t i) (n : ℕ) :
    v₂ n = v₂ 0 + (1 / m) * ∑ i ∈ Finset.range n, u₂ i * stepSize t i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hv₂_step n, ih, Finset.sum_range_succ]
    ring

/-- Displacement state discrepancy $\Delta x[n] \equiv x_1[n] - x_2[n]$ between subsystems $S_1$
and $S_2$ (Equation (13), `paper.tex:295`). -/
def oscillatorDiscrepancy (x₁ x₂ : ℕ → ℝ) (n : ℕ) : ℝ :=
  x₁ n - x₂ n

/-- Definitional equation for `oscillatorDiscrepancy`. -/
theorem oscillatorDiscrepancy_def (x₁ x₂ : ℕ → ℝ) (n : ℕ) :
    oscillatorDiscrepancy x₁ x₂ n = x₁ n - x₂ n := by
  simp only [oscillatorDiscrepancy]

/-- Evaluation lemma for `oscillatorDiscrepancy`. -/
@[simp]
theorem oscillatorDiscrepancy_apply (x₁ x₂ : ℕ → ℝ) (n : ℕ) :
    oscillatorDiscrepancy x₁ x₂ n = x₁ n - x₂ n := by
  simp only [oscillatorDiscrepancy]

/-- Compact sum expression for the state discrepancy $\Delta x[n] = x_1[n] - x_2[n]$ under
matching initial displacements $x_1[0] = x_2[0]$ and velocity coupling $u_1[i] = v_2[i]$
(`paper.tex:378`). -/
theorem oscillator_discrepancy_sum (m : ℝ) (t u₁ u₂ x₁ x₂ v₂ : ℕ → ℝ)
    (hx₁_step : ∀ i, x₁ (i + 1) = x₁ i + u₁ i * stepSize t i)
    (hx₂_step : ∀ i,
      x₂ (i + 1) = x₂ i + v₂ i * stepSize t i + (1 / (2 * m)) * u₂ i * (stepSize t i) ^ 2)
    (hx₀ : x₁ 0 = x₂ 0)
    (hu₁ : ∀ i, u₁ i = v₂ i) (n : ℕ) :
    x₁ n - x₂ n = -(1 / (2 * m)) * ∑ i ∈ Finset.range n, u₂ i * (stepSize t i) ^ 2 := by
  rw [oscillator_x1_sum t u₁ x₁ hx₁_step n, oscillator_x2_sum m t u₂ x₂ v₂ hx₂_step n, hx₀,
    Finset.sum_add_distrib]
  have hvel : ∑ i ∈ Finset.range n, u₁ i * stepSize t i =
      ∑ i ∈ Finset.range n, v₂ i * stepSize t i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hu₁ i]
  rw [hvel, Finset.mul_sum]
  have hcancel :
      x₂ 0 + ∑ i ∈ Finset.range n, v₂ i * stepSize t i -
          (x₂ 0 + ((∑ i ∈ Finset.range n, v₂ i * stepSize t i) +
            ∑ i ∈ Finset.range n, (1 / (2 * m)) * u₂ i * (stepSize t i) ^ 2)) =
        ∑ i ∈ Finset.range n, -(1 / (2 * m)) * (u₂ i * (stepSize t i) ^ 2) := by
    have hneg :
        -(∑ i ∈ Finset.range n, (1 / (2 * m)) * u₂ i * (stepSize t i) ^ 2) =
          ∑ i ∈ Finset.range n, -((1 / (2 * m)) * u₂ i * (stepSize t i) ^ 2) := by
      rw [Finset.sum_neg_distrib]
    calc
      x₂ 0 + ∑ i ∈ Finset.range n, v₂ i * stepSize t i -
          (x₂ 0 + ((∑ i ∈ Finset.range n, v₂ i * stepSize t i) +
            ∑ i ∈ Finset.range n, (1 / (2 * m)) * u₂ i * (stepSize t i) ^ 2))
        = -(∑ i ∈ Finset.range n, (1 / (2 * m)) * u₂ i * (stepSize t i) ^ 2) := by ring
      _ = ∑ i ∈ Finset.range n, -((1 / (2 * m)) * u₂ i * (stepSize t i) ^ 2) := hneg
      _ = ∑ i ∈ Finset.range n, -(1 / (2 * m)) * (u₂ i * (stepSize t i) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  exact hcancel

/-- Abel-transformed state discrepancy over $n \ge 1$ macro steps expressing
$\Delta x[n] = x_1[n] - x_2[n]$ in terms of step-size differences $\Delta t[i] - \Delta t[i-1]$. -/
theorem oscillator_discrepancy_abel {m : ℝ} (hm : m ≠ 0) (t u₁ u₂ x₁ x₂ v₂ : ℕ → ℝ)
    (hx₁_step : ∀ i, x₁ (i + 1) = x₁ i + u₁ i * stepSize t i)
    (hx₂_step : ∀ i,
      x₂ (i + 1) = x₂ i + v₂ i * stepSize t i + (1 / (2 * m)) * u₂ i * (stepSize t i) ^ 2)
    (hv₂_step : ∀ i, v₂ (i + 1) = v₂ i + (1 / m) * u₂ i * stepSize t i)
    (hx₀ : x₁ 0 = x₂ 0)
    (hu₁ : ∀ i, u₁ i = v₂ i) {n : ℕ} (hn : 1 ≤ n) :
    x₁ n - x₂ n =
      (1 / 2 : ℝ) * v₂ 0 * stepSize t 0 +
        (1 / 2 : ℝ) * ∑ i ∈ Finset.Ico 1 n, v₂ i * (stepSize t i - stepSize t (i - 1)) -
        (1 / 2 : ℝ) * v₂ n * stepSize t (n - 1) := by
  rw [oscillator_discrepancy_sum m t u₁ u₂ x₁ x₂ v₂ hx₁_step hx₂_step hx₀ hu₁ n]
  have hterm :
      -(1 / (2 * m)) * ∑ i ∈ Finset.range n, u₂ i * (stepSize t i) ^ 2 =
        -(1 / 2 : ℝ) * ∑ i ∈ Finset.range n, (v₂ (i + 1) - v₂ i) * stepSize t i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hv₂_step i]
    field_simp
    ring
  rw [hterm]
  exact abel_sum_discrepancy v₂ (stepSize t) hn

/-- Fixed-step-size discrepancy
$\Delta x[n] = -\frac{1}{2}(v_2[n] - v_2[0])\Delta t_{\mathrm{fixed}}$
on `constGrid t₀ ΔtFixed` (Equation (19), `paper.tex:402`). -/
theorem oscillator_fixed_step_discrepancy {m : ℝ} (hm : m ≠ 0) (t₀ ΔtFixed : ℝ)
    (u₁ u₂ x₁ x₂ v₂ : ℕ → ℝ)
    (hx₁_step : ∀ i,
      x₁ (i + 1) = x₁ i + u₁ i * stepSize (constGrid t₀ ΔtFixed) i)
    (hx₂_step : ∀ i,
      x₂ (i + 1) = x₂ i + v₂ i * stepSize (constGrid t₀ ΔtFixed) i +
        (1 / (2 * m)) * u₂ i * (stepSize (constGrid t₀ ΔtFixed) i) ^ 2)
    (hv₂_step : ∀ i,
      v₂ (i + 1) = v₂ i + (1 / m) * u₂ i * stepSize (constGrid t₀ ΔtFixed) i)
    (hx₀ : x₁ 0 = x₂ 0)
    (hu₁ : ∀ i, u₁ i = v₂ i) (n : ℕ) :
    x₁ n - x₂ n = -(1 / 2 : ℝ) * (v₂ n - v₂ 0) * ΔtFixed := by
  let t := constGrid t₀ ΔtFixed
  rw [oscillator_discrepancy_sum m t u₁ u₂ x₁ x₂ v₂ hx₁_step hx₂_step hx₀ hu₁ n]
  have hv₂ := oscillator_v2_sum m t u₂ v₂ hv₂_step n
  have hsum :
      ∑ i ∈ Finset.range n, u₂ i * (stepSize t i) ^ 2 =
        (∑ i ∈ Finset.range n, u₂ i * stepSize t i) * ΔtFixed := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [t, constGrid_stepSize]
    ring
  rw [hsum, hv₂]
  field_simp
  ring

/-- Asymptotic fixed-step discrepancy
$\Delta x[\infty] = \frac{1}{2} v_2[0] \Delta t_{\mathrm{fixed}}$
as $v_2[n] \to 0$ (`paper.tex:411`). -/
theorem oscillator_fixed_step_tendsto {m : ℝ} (hm : m ≠ 0) (t₀ ΔtFixed : ℝ)
    (u₁ u₂ x₁ x₂ v₂ : ℕ → ℝ)
    (hx₁_step : ∀ i,
      x₁ (i + 1) = x₁ i + u₁ i * stepSize (constGrid t₀ ΔtFixed) i)
    (hx₂_step : ∀ i,
      x₂ (i + 1) = x₂ i + v₂ i * stepSize (constGrid t₀ ΔtFixed) i +
        (1 / (2 * m)) * u₂ i * (stepSize (constGrid t₀ ΔtFixed) i) ^ 2)
    (hv₂_step : ∀ i,
      v₂ (i + 1) = v₂ i + (1 / m) * u₂ i * stepSize (constGrid t₀ ΔtFixed) i)
    (hx₀ : x₁ 0 = x₂ 0)
    (hu₁ : ∀ i, u₁ i = v₂ i)
    (hv₂_lim : Filter.Tendsto v₂ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ x₁ n - x₂ n) Filter.atTop
      (nhds ((1 / 2 : ℝ) * v₂ 0 * ΔtFixed)) := by
  have heq : (fun n ↦ x₁ n - x₂ n) = fun n ↦ -(1 / 2 : ℝ) * (v₂ n - v₂ 0) * ΔtFixed := by
    ext n
    exact oscillator_fixed_step_discrepancy hm t₀ ΔtFixed u₁ u₂ x₁ x₂ v₂
      hx₁_step hx₂_step hv₂_step hx₀ hu₁ n
  rw [heq]
  have hlim :
      Filter.Tendsto (fun n ↦ -(1 / 2 : ℝ) * (v₂ n - v₂ 0) * ΔtFixed) Filter.atTop
        (nhds (-(1 / 2 : ℝ) * (0 - v₂ 0) * ΔtFixed)) :=
    ((hv₂_lim.sub tendsto_const_nhds).const_mul (-(1 / 2 : ℝ))).mul_const ΔtFixed
  convert hlim using 2
  ring

/-- Splitting a prefix sum `Finset.range n` at `K ≤ n` into `Finset.range K` and
`Finset.Ico K n`. -/
private theorem sum_range_split (f : ℕ → ℝ) {K n : ℕ} (hKn : K ≤ n) :
    ∑ i ∈ Finset.range n, f i =
      (∑ i ∈ Finset.range K, f i) + ∑ i ∈ Finset.Ico K n, f i := by
  induction n, hKn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top hm, add_assoc]

/-- Discrepancy after a single step-size change at communication point $K$ on
`twoStepGrid t₀ Δt₁ Δt₂ K` for $n \ge K$:
$\Delta x[n] = \frac{1}{2} v_2[0]\Delta t_1 + \frac{1}{2} v_2[K](\Delta t_2 - \Delta t_1)
  - \frac{1}{2} v_2[n]\Delta t_2$ (`paper.tex:431-432`). -/
theorem oscillator_twoStep_discrepancy {m : ℝ} (hm : m ≠ 0) (t₀ Δt₁ Δt₂ : ℝ) (K : ℕ)
    (u₁ u₂ x₁ x₂ v₂ : ℕ → ℝ)
    (hx₁_step : ∀ i,
      x₁ (i + 1) = x₁ i + u₁ i * stepSize (twoStepGrid t₀ Δt₁ Δt₂ K) i)
    (hx₂_step : ∀ i,
      x₂ (i + 1) = x₂ i + v₂ i * stepSize (twoStepGrid t₀ Δt₁ Δt₂ K) i +
        (1 / (2 * m)) * u₂ i * (stepSize (twoStepGrid t₀ Δt₁ Δt₂ K) i) ^ 2)
    (hv₂_step : ∀ i,
      v₂ (i + 1) = v₂ i + (1 / m) * u₂ i * stepSize (twoStepGrid t₀ Δt₁ Δt₂ K) i)
    (hx₀ : x₁ 0 = x₂ 0)
    (hu₁ : ∀ i, u₁ i = v₂ i) {n : ℕ} (hKn : K ≤ n) :
    x₁ n - x₂ n =
      (1 / 2 : ℝ) * v₂ 0 * Δt₁ +
        (1 / 2 : ℝ) * v₂ K * (Δt₂ - Δt₁) -
        (1 / 2 : ℝ) * v₂ n * Δt₂ := by
  let t := twoStepGrid t₀ Δt₁ Δt₂ K
  rw [oscillator_discrepancy_sum m t u₁ u₂ x₁ x₂ v₂ hx₁_step hx₂_step hx₀ hu₁ n,
    sum_range_split (fun i ↦ u₂ i * (stepSize t i) ^ 2) hKn]
  have hsum1 :
      ∑ i ∈ Finset.range K, u₂ i * (stepSize t i) ^ 2 =
        (∑ i ∈ Finset.range K, u₂ i * stepSize t i) * Δt₁ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < K := Finset.mem_range.mp hi
    simp only [t, twoStepGrid_stepSize_lt t₀ Δt₁ Δt₂ hi']
    ring
  have hsum2 :
      ∑ i ∈ Finset.Ico K n, u₂ i * (stepSize t i) ^ 2 =
        (∑ i ∈ Finset.Ico K n, u₂ i * stepSize t i) * Δt₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : K ≤ i := (Finset.mem_Ico.mp hi).1
    simp only [t, twoStepGrid_stepSize_ge t₀ Δt₁ Δt₂ hi']
    ring
  have hvK := oscillator_v2_sum m t u₂ v₂ hv₂_step K
  have hvn := oscillator_v2_sum m t u₂ v₂ hv₂_step n
  rw [sum_range_split (fun i ↦ u₂ i * stepSize t i) hKn] at hvn
  rw [hsum1, hsum2, hvK, hvn]
  field_simp
  ring

/-- Asymptotic discrepancy after a single step-size change at communication point $K$ as
$v_2[n] \to 0$:
$\Delta x[\infty] = \frac{1}{2} v_2[0]\Delta t_1 + \frac{1}{2} v_2[K](\Delta t_2 - \Delta t_1)$
(Equation (25), `paper.tex:441-442`). -/
theorem oscillator_twoStep_tendsto {m : ℝ} (hm : m ≠ 0) (t₀ Δt₁ Δt₂ : ℝ) (K : ℕ)
    (u₁ u₂ x₁ x₂ v₂ : ℕ → ℝ)
    (hx₁_step : ∀ i,
      x₁ (i + 1) = x₁ i + u₁ i * stepSize (twoStepGrid t₀ Δt₁ Δt₂ K) i)
    (hx₂_step : ∀ i,
      x₂ (i + 1) = x₂ i + v₂ i * stepSize (twoStepGrid t₀ Δt₁ Δt₂ K) i +
        (1 / (2 * m)) * u₂ i * (stepSize (twoStepGrid t₀ Δt₁ Δt₂ K) i) ^ 2)
    (hv₂_step : ∀ i,
      v₂ (i + 1) = v₂ i + (1 / m) * u₂ i * stepSize (twoStepGrid t₀ Δt₁ Δt₂ K) i)
    (hx₀ : x₁ 0 = x₂ 0)
    (hu₁ : ∀ i, u₁ i = v₂ i)
    (hv₂_lim : Filter.Tendsto v₂ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ x₁ n - x₂ n) Filter.atTop
      (nhds ((1 / 2 : ℝ) * v₂ 0 * Δt₁ + (1 / 2 : ℝ) * v₂ K * (Δt₂ - Δt₁))) := by
  let L : ℝ := (1 / 2 : ℝ) * v₂ 0 * Δt₁ + (1 / 2 : ℝ) * v₂ K * (Δt₂ - Δt₁)
  have hev : (fun n ↦ x₁ n - x₂ n) =ᶠ[Filter.atTop] fun n ↦ L - (1 / 2 : ℝ) * v₂ n * Δt₂ := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨K, fun n hKn ↦ ?_⟩
    exact oscillator_twoStep_discrepancy hm t₀ Δt₁ Δt₂ K u₁ u₂ x₁ x₂ v₂
      hx₁_step hx₂_step hv₂_step hx₀ hu₁ hKn
  have hlim :
      Filter.Tendsto (fun n ↦ L - (1 / 2 : ℝ) * v₂ n * Δt₂) Filter.atTop
        (nhds (L - (1 / 2 : ℝ) * 0 * Δt₂)) :=
    tendsto_const_nhds.sub ((hv₂_lim.const_mul (1 / 2 : ℝ)).mul_const Δt₂)
  have hlim' : Filter.Tendsto (fun n ↦ L - (1 / 2 : ℝ) * v₂ n * Δt₂) Filter.atTop (nhds L) := by
    convert hlim using 2
    ring
  exact hlim'.congr' hev.symm

/-- Primitive-recursive state evolution $(x_1[n], x_2[n], v_2[n])$ for the coupled
mass--spring--damper co-simulation starting from $(x_1[0], x_2[0], v_2[0]) = (1, 1, 0)$. -/
private noncomputable def oscillatorStepTriple (m c k : ℝ) (t : ℕ → ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, 1, 0)
  | n + 1 =>
    let s := oscillatorStepTriple m c k t n
    let x₁ := s.1
    let x₂ := s.2.1
    let v₂ := s.2.2
    let u₁ := v₂
    let u₂ := -k * x₁ - c * u₁
    (x₁ + u₁ * stepSize t n,
      x₂ + v₂ * stepSize t n + (1 / (2 * m)) * u₂ * (stepSize t n) ^ 2,
      v₂ + (1 / m) * u₂ * stepSize t n)

/-- Intended-domain joint-satisfiability witness exhibiting concrete positive parameters
$m = c = k = 1$, $\Delta t_1 = 0.1$, $\Delta t_2 = 0.01$ on a strictly increasing two-step grid
with step-size change at $K = 2$, initial conditions $x_1[0] = x_2[0] = 1$, $v_2[0] = 0$, all
subsystem output and coupling equations, all three analytic step recurrences, and nonzero
discrepancy $x_1[1] - x_2[1] = 1 / 200$. -/
theorem oscillator_step_witness :
    ∃ (m c k Δt₁ Δt₂ : ℝ) (K : ℕ) (t u₁ u₂ y₁ y₂ x₁ x₂ v₂ : ℕ → ℝ),
      0 < m ∧ 0 < c ∧ 0 < k ∧ 0 < Δt₁ ∧ 0 < Δt₂ ∧
      K = 2 ∧
      StrictMono t ∧
      x₁ 0 = 1 ∧ x₂ 0 = 1 ∧ v₂ 0 = 0 ∧
      (∀ n, y₁ n = springDamperOutput k c x₁ u₁ n) ∧
      (∀ n, y₂ n = massOutput v₂ n) ∧
      (∀ n, u₁ n = y₂ n ∧ u₂ n = y₁ n) ∧
      (∀ n, x₁ (n + 1) = x₁ n + u₁ n * stepSize t n) ∧
      (∀ n, x₂ (n + 1) = x₂ n + v₂ n * stepSize t n +
        (1 / (2 * m)) * u₂ n * (stepSize t n) ^ 2) ∧
      (∀ n, v₂ (n + 1) = v₂ n + (1 / m) * u₂ n * stepSize t n) ∧
      x₁ 1 - x₂ 1 = 1 / 200 := by
  let m : ℝ := 1
  let c : ℝ := 1
  let k : ℝ := 1
  let Δt₁ : ℝ := 1 / 10
  let Δt₂ : ℝ := 1 / 100
  let K : ℕ := 2
  let t : ℕ → ℝ := twoStepGrid 0 Δt₁ Δt₂ K
  let x₁ : ℕ → ℝ := fun n ↦ (oscillatorStepTriple m c k t n).1
  let x₂ : ℕ → ℝ := fun n ↦ (oscillatorStepTriple m c k t n).2.1
  let v₂ : ℕ → ℝ := fun n ↦ (oscillatorStepTriple m c k t n).2.2
  let y₂ : ℕ → ℝ := fun n ↦ massOutput v₂ n
  let u₁ : ℕ → ℝ := fun n ↦ y₂ n
  let y₁ : ℕ → ℝ := fun n ↦ springDamperOutput k c x₁ u₁ n
  let u₂ : ℕ → ℝ := fun n ↦ y₁ n
  refine ⟨m, c, k, Δt₁, Δt₂, K, t, u₁, u₂, y₁, y₂, x₁, x₂, v₂, ?_⟩
  refine ⟨by norm_num [m], by norm_num [c], by norm_num [k], by norm_num [Δt₁], by norm_num [Δt₂],
    rfl, twoStepGrid_strictMono (by norm_num [Δt₁]) (by norm_num [Δt₂]) 0 K,
    rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  have hstep0 : stepSize t 0 = 1 / 10 :=
    twoStepGrid_stepSize_lt 0 Δt₁ Δt₂ (by omega : 0 < K)
  simp only [x₁, x₂, oscillatorStepTriple, hstep0, m, c, k]
  norm_num

end Papers.arxiv_2512_13845
