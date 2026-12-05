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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Definitions for ZOH Co-Simulation Grids and Discrepancy Analysis

This module defines discrete communication grids, macro time step sizes, zero-order hold (ZOH)
input extrapolation, fundamental ZOH interval-integration lemmas, and discrete summation by parts
used throughout the formalization of `arXiv:2512.13845v1`.

## Main declarations

- `Papers.arxiv_2512_13845.stepSize`: macro time step size $\Delta t[i] = t[i+1] - t[i]$.
- `Papers.arxiv_2512_13845.constGrid`: uniform communication grid with fixed step size.
- `Papers.arxiv_2512_13845.twoStepGrid`: communication grid with a single step-size change at
  index $K$.
- `Papers.arxiv_2512_13845.zoh`: zero-order hold extrapolation $\tilde{u}(\tau) = u[n]$ for
  $t[n] < \tau \le t[n+1]$.
- `Papers.arxiv_2512_13845.zoh_ode_step`: exact discrete step increment of a ZOH-driven
  integrator $\dot{x}(\tau) = \tilde{u}(\tau)$ over $[t[n], t[n+1]]$.
- `Papers.arxiv_2512_13845.abel_sum_discrepancy`: discrete summation-by-parts identity
  expressing the leading-order extrapolation discrepancy in terms of step-size differences.

## Source correspondence

- Communication points, macro time step sizes $\Delta t[i] \equiv t[i+1] - t[i]$, and zero-order
  hold extrapolation $\tilde{u}_1(t) = u_1[n]$ for $t[n] < t \le t[n+1]$ (Equation (3)):
  `paper.tex` lines 160–171 and 211.
- Fixed-step and single-step-change communication grids (Equation (21)):
  `paper.tex` lines 396–424.
- Abel summation by parts for leading-order state discrepancy (Equation (37)):
  `paper.tex` lines 563–568.
- Counterexamples to the centering index slip in Equation (32) (`paper.tex` line 516) and the
  repeated branch slip in Equation (48) (`paper.tex` lines 691–694):
  see `README.md#formalization-notes`.
-/

public section

open scoped BigOperators
open MeasureTheory intervalIntegral

namespace Papers.arxiv_2512_13845

/-- Macro time step size $\Delta t[i] \equiv t[i+1] - t[i]$ between consecutive communication
points of a grid $t : \mathbb{N} \to \mathbb{R}$. -/
def stepSize (t : ℕ → ℝ) (i : ℕ) : ℝ :=
  t (i + 1) - t i

/-- Definitional equation for `stepSize`. -/
theorem stepSize_def (t : ℕ → ℝ) (i : ℕ) :
    stepSize t i = t (i + 1) - t i := by
  simp only [stepSize]

/-- Evaluation lemma for `stepSize`. -/
@[simp]
theorem stepSize_apply (t : ℕ → ℝ) (i : ℕ) :
    stepSize t i = t (i + 1) - t i := by
  simp only [stepSize]

/-- Every macro time step size of a strictly increasing communication grid is positive. -/
theorem stepSize_pos_of_strictMono {t : ℕ → ℝ} (ht : StrictMono t) (i : ℕ) :
    0 < stepSize t i :=
  sub_pos.mpr (ht (Nat.lt_succ_self i))

/-- Every macro time step size of a nondecreasing communication grid is nonnegative. -/
theorem stepSize_nonneg_of_monotone {t : ℕ → ℝ} (ht : Monotone t) (i : ℕ) :
    0 ≤ stepSize t i :=
  sub_nonneg.mpr (ht (Nat.le_succ i))

/-- The sum of the first $n$ macro time step sizes telescopes to $t[n] - t[0]$. -/
theorem sum_stepSize (t : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, stepSize t i = t n - t 0 := by
  simp only [stepSize_apply]
  exact Finset.sum_range_sub t n

/-- Uniform communication grid $t[n] = t_0 + n \Delta t$ with constant macro time step size. -/
def constGrid (t₀ Δt : ℝ) (n : ℕ) : ℝ :=
  t₀ + (n : ℝ) * Δt

/-- Definitional equation for `constGrid`. -/
theorem constGrid_def (t₀ Δt : ℝ) (n : ℕ) :
    constGrid t₀ Δt n = t₀ + (n : ℝ) * Δt := by
  simp only [constGrid]

@[simp]
theorem constGrid_zero (t₀ Δt : ℝ) :
    constGrid t₀ Δt 0 = t₀ := by
  simp [constGrid]

/-- Each macro step of `constGrid t₀ Δt` has length `Δt`. -/
theorem constGrid_stepSize (t₀ Δt : ℝ) (i : ℕ) :
    stepSize (constGrid t₀ Δt) i = Δt := by
  simp only [stepSize, constGrid, Nat.cast_add, Nat.cast_one]
  ring

/-- A uniform grid with positive step size is strictly increasing. -/
theorem constGrid_strictMono {Δt : ℝ} (hΔt : 0 < Δt) (t₀ : ℝ) :
    StrictMono (constGrid t₀ Δt) := by
  intro m n hmn
  simp only [constGrid]
  have hcast : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  nlinarith

/-- Communication grid with a single step-size change at index $K$: step size $\Delta t_1$ for
$i < K$ and $\Delta t_2$ for $i \ge K$. -/
def twoStepGrid (t₀ Δt₁ Δt₂ : ℝ) (K n : ℕ) : ℝ :=
  t₀ + ((min n K : ℕ) : ℝ) * Δt₁ + ((n - K : ℕ) : ℝ) * Δt₂

/-- Definitional equation for `twoStepGrid`. -/
theorem twoStepGrid_def (t₀ Δt₁ Δt₂ : ℝ) (K n : ℕ) :
    twoStepGrid t₀ Δt₁ Δt₂ K n = t₀ + ((min n K : ℕ) : ℝ) * Δt₁ + ((n - K : ℕ) : ℝ) * Δt₂ := by
  simp only [twoStepGrid]

@[simp]
theorem twoStepGrid_zero (t₀ Δt₁ Δt₂ : ℝ) (K : ℕ) :
    twoStepGrid t₀ Δt₁ Δt₂ K 0 = t₀ := by
  simp [twoStepGrid]

/-- Before index $K$, `twoStepGrid` has macro step size $\Delta t_1$. -/
theorem twoStepGrid_stepSize_lt (t₀ Δt₁ Δt₂ : ℝ) {K i : ℕ} (hi : i < K) :
    stepSize (twoStepGrid t₀ Δt₁ Δt₂ K) i = Δt₁ := by
  have h1 : min i K = i := Nat.min_eq_left hi.le
  have h2 : min (i + 1) K = i + 1 := Nat.min_eq_left hi
  have h3 : i - K = 0 := Nat.sub_eq_zero_of_le hi.le
  have h4 : i + 1 - K = 0 := Nat.sub_eq_zero_of_le hi
  simp only [stepSize, twoStepGrid, h1, h2, h3, h4, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  ring

/-- At and after index $K$, `twoStepGrid` has macro step size $\Delta t_2$. -/
theorem twoStepGrid_stepSize_ge (t₀ Δt₁ Δt₂ : ℝ) {K i : ℕ} (hi : K ≤ i) :
    stepSize (twoStepGrid t₀ Δt₁ Δt₂ K) i = Δt₂ := by
  have h1 : min i K = K := Nat.min_eq_right hi
  have h2 : min (i + 1) K = K := Nat.min_eq_right (hi.trans (Nat.le_succ i))
  have h3 : i + 1 - K = (i - K) + 1 := Nat.sub_add_comm hi
  simp only [stepSize, twoStepGrid, h1, h2, h3, Nat.cast_add, Nat.cast_one]
  ring

/-- A single-step-change grid with positive step sizes $\Delta t_1, \Delta t_2 > 0$ is strictly
increasing. -/
theorem twoStepGrid_strictMono {Δt₁ Δt₂ : ℝ} (h₁ : 0 < Δt₁) (h₂ : 0 < Δt₂) (t₀ : ℝ) (K : ℕ) :
    StrictMono (twoStepGrid t₀ Δt₁ Δt₂ K) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rw [← sub_pos, ← stepSize_def]
  rcases lt_or_ge i K with hi | hi
  · rwa [twoStepGrid_stepSize_lt t₀ Δt₁ Δt₂ hi]
  · rwa [twoStepGrid_stepSize_ge t₀ Δt₁ Δt₂ hi]

/-- Zero-order hold (ZOH) extrapolation $\tilde{u}(\tau)$ of a discrete sequence
$u : \mathbb{N} \to \mathbb{R}$ over a communication grid $t : \mathbb{N} \to \mathbb{R}$,
satisfying $\tilde{u}(\tau) = u[n]$ for $t[n] < \tau \le t[n+1]$. -/
noncomputable def zoh (t : ℕ → ℝ) (u : ℕ → ℝ) (τ : ℝ) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, t n < τ ∧ τ ≤ t (n + 1) then u (Nat.find h) else u 0

/-- On each half-open step interval $(t[n], t[n+1]]$ of a strictly increasing grid, zero-order hold
extrapolation equals $u[n]$. -/
theorem zoh_eq_of_mem_Ioc {t : ℕ → ℝ} (ht : StrictMono t) (u : ℕ → ℝ) (n : ℕ) {τ : ℝ}
    (hτ : τ ∈ Set.Ioc (t n) (t (n + 1))) :
    zoh t u τ = u n := by
  classical
  have hex : ∃ m : ℕ, t m < τ ∧ τ ≤ t (m + 1) := ⟨n, hτ.1, hτ.2⟩
  have hfind : Nat.find hex = n := by
    refine le_antisymm (Nat.find_min' hex ⟨hτ.1, hτ.2⟩) ?_
    by_contra hlt
    push Not at hlt
    have hspec := Nat.find_spec hex
    have hle : t (Nat.find hex + 1) ≤ t n := ht.monotone (Nat.succ_le_of_lt hlt)
    linarith [hspec.2, hτ.1]
  simp only [zoh, dite_eq_left_of_eq_true (eq_true hex), hfind]

/-- Integrating the zero-order hold extrapolation $\tilde{u}(\tau)$ from $t[n]$ to $t[n+1]$
yields $u[n] \Delta t[n]$. -/
theorem intervalIntegral_zoh {t : ℕ → ℝ} (ht : StrictMono t) (u : ℕ → ℝ) (n : ℕ) :
    ∫ τ in t n..t (n + 1), zoh t u τ = u n * stepSize t n := by
  have hle : t n ≤ t (n + 1) := ht.monotone (Nat.le_succ n)
  rw [intervalIntegral.integral_of_le hle]
  have hcongr : Set.EqOn (zoh t u) (fun _ ↦ u n) (Set.Ioc (t n) (t (n + 1))) :=
    fun _ hτ ↦ zoh_eq_of_mem_Ioc ht u n hτ
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr]
  simp [MeasureTheory.integral_const, stepSize, mul_comm, max_eq_left (sub_nonneg.mpr hle)]

/-- Exact discrete step increment for any continuous state $x : \mathbb{R} \to \mathbb{R}$
satisfying the ZOH-driven ODE $\dot{x}(\tau) = \tilde{u}(\tau)$ on $(t[n], t[n+1])$. -/
theorem zoh_ode_step {t : ℕ → ℝ} (ht : StrictMono t) (u x : ℕ → ℝ) (xCont : ℝ → ℝ)
    (hx_grid : ∀ k, xCont (t k) = x k)
    (hx_cont : ∀ n, ContinuousOn xCont (Set.Icc (t n) (t (n + 1))))
    (hx_deriv : ∀ n, ∀ τ ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt xCont (zoh t u τ) τ)
    (n : ℕ) :
    x (n + 1) = x n + u n * stepSize t n := by
  have hle : t n ≤ t (n + 1) := ht.monotone (Nat.le_succ n)
  have hderiv' : ∀ τ ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt xCont (u n) τ := fun τ hτ ↦ by
    have hz : zoh t u τ = u n := zoh_eq_of_mem_Ioc ht u n ⟨hτ.1, hτ.2.le⟩
    rw [← hz]
    exact hx_deriv n τ hτ
  have hint : IntervalIntegrable (fun _ : ℝ ↦ u n) volume (t n) (t (n + 1)) :=
    intervalIntegrable_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle (hx_cont n) hderiv' hint
  rw [hx_grid (n + 1), hx_grid n, intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hftc
  rw [stepSize_apply]
  linarith

/-- Discrete summation-by-parts (Abel transformation) for the leading-order ZOH extrapolation
discrepancy over $n \ge 1$ macro steps:
$$-\frac{1}{2}\sum_{i=0}^{n-1}(q[i+1]-q[i])\Delta t[i]
  = \frac{1}{2}q[0]\Delta t[0] + \frac{1}{2}\sum_{i=1}^{n-1} q[i](\Delta t[i]-\Delta t[i-1])
    - \frac{1}{2}q[n]\Delta t[n-1].$$ -/
theorem abel_sum_discrepancy (q Δt : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    -(1 / 2 : ℝ) * ∑ i ∈ Finset.range n, (q (i + 1) - q i) * Δt i =
      (1 / 2 : ℝ) * q 0 * Δt 0 +
        (1 / 2 : ℝ) * ∑ i ∈ Finset.Ico 1 n, q i * (Δt i - Δt (i - 1)) -
        (1 / 2 : ℝ) * q n * Δt (n - 1) := by
  have hsplit :
      ∑ i ∈ Finset.range n, (q (i + 1) - q i) * Δt i =
        (∑ i ∈ Finset.range n, q (i + 1) * Δt i) - ∑ i ∈ Finset.range n, q i * Δt i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hshift :
      ∑ i ∈ Finset.range n, q (i + 1) * Δt i =
        (∑ i ∈ Finset.Ico 1 n, q i * Δt (i - 1)) + q n * Δt (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [Finset.sum_range_succ, Nat.succ_sub_one]
    congr 1
    rw [Finset.range_eq_Ico]
    have hico := Finset.sum_Ico_add' (fun i ↦ q i * Δt (i - 1)) 0 m 1
    simp only [Nat.zero_add, Nat.add_sub_cancel] at hico
    exact hico
  have hhead :
      ∑ i ∈ Finset.range n, q i * Δt i =
        q 0 * Δt 0 + ∑ i ∈ Finset.Ico 1 n, q i * Δt i := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]
  have hdiff :
      (∑ i ∈ Finset.Ico 1 n, q i * Δt i) - ∑ i ∈ Finset.Ico 1 n, q i * Δt (i - 1) =
        ∑ i ∈ Finset.Ico 1 n, q i * (Δt i - Δt (i - 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Counterexample to the literal Taylor expansion index in Equation (32) (`paper.tex:516`):
for $q(\tau) = \tau$ on the uniform grid $t[n] = n$, at $n = 1$ and
$\tau = t[1] = 1 \in [t[1], t[2]]$, evaluating the Taylor series centered at $t[0] = 0$ in
powers of $(\tau - t[1])$ yields $q(0) = 0 \ne 1 = q(t[1])$. -/
theorem erratum_taylor_centering_counterexample :
    let q : ℝ → ℝ := id
    let t := constGrid 0 1
    let τ := t 1
    τ ∈ Set.Icc (t 1) (t 2) ∧ q (t 0) ≠ q τ := by
  dsimp only [constGrid, id_eq]
  norm_num

/-- Counterexample to the literal second branch of the bang-bang step-size controller in
Equation (48) (`paper.tex:691-694`): if both branches return $\Delta t_{\mathrm{small}}$, then at
$y_2 = 0.2 \le 0.5 = Q_{\mathrm{t}}$ the formula returns $\Delta t_{\mathrm{small}} = 0.001$
rather than $\Delta t_{\mathrm{large}} = 0.01$ as stated in `paper.tex:686-688`. -/
theorem erratum_bang_bang_controller_counterexample :
    let y₂ : ℝ := 0.2
    let Qt : ℝ := 0.5
    let dtSmall : ℝ := 0.001
    let dtLarge : ℝ := 0.01
    let literalEq48 := if y₂ > Qt then dtSmall else dtSmall
    y₂ ≤ Qt ∧ literalEq48 = dtSmall ∧ literalEq48 ≠ dtLarge := by
  dsimp only
  norm_num

end Papers.arxiv_2512_13845
