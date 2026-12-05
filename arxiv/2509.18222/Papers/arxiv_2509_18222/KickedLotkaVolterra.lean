module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily E. Tarasov, "Predator-prey models
   with memory and kicks: Exact solution and discrete maps with memory", arXiv:2509.18222 (v1),
   https://arxiv.org/abs/2509.18222, DOI: https://doi.org/10.1002/mma.7510. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18222.FractionalKernel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Memoryless Lotka–Volterra Model with Periodic Kicks

Formalizes Section 2 (`\section{Lotka-Volterra model with periodic kicks}`) of Vasily E. Tarasov
(`arXiv:2509.18222v1`), deriving the exact piecewise-exponential continuous-time solution and the
exact discrete-time predator–prey map for the Lotka–Volterra system with periodic Dirac-delta
interaction kicks.

## Main declarations

- `Papers.arxiv_2509_18222.kickedLVStep`, `Papers.arxiv_2509_18222.kickedLVStep_def`,
  `Papers.arxiv_2509_18222.kickedLVOrbit`: discrete-time memoryless kicked Lotka–Volterra step
  map and trajectory $(X_n, Y_n)_{n \ge 0}$ (`\eqref{LVE-X-8}`–`\eqref{LVE-Y-9}`).
- `Papers.arxiv_2509_18222.kickedLVOrbit_fst_pos`,
  `Papers.arxiv_2509_18222.kickedLVOrbit_snd_pos`,
  `Papers.arxiv_2509_18222.log_kickedLVOrbit_fst_sub_step`,
  `Papers.arxiv_2509_18222.log_kickedLVOrbit_snd_sub_step`,
  `Papers.arxiv_2509_18222.log_kickedLVOrbit_fst_sub_init`,
  `Papers.arxiv_2509_18222.log_kickedLVOrbit_snd_sub_init`: positivity, one-step logarithmic
  increments, and cumulative kick-sum identities (`\eqref{LVE-X-6}`–`\eqref{LVE-Y-8}`).
- `Papers.arxiv_2509_18222.step_eq_kickedLVStep_of_kickSum`,
  `Papers.arxiv_2509_18222.eq_kickedLVOrbit_of_kickSum`: derivation and uniqueness of the
  discrete-time map from the cumulative kick-sum relations.
- `Papers.arxiv_2509_18222.kickedLVPreySol`, `Papers.arxiv_2509_18222.kickedLVPredatorSol`:
  exact continuous-time trajectories (`\eqref{LVE-X-5}`–`\eqref{LVE-Y-5b}`), their `tsum`
  representations, inter-kick reductions, kick-time left limits (`\eqref{XYn}`), integrated
  Dirac-kick equations (`\eqref{LVE-X-4}`–`\eqref{LVE-Y-4}`), inter-kick differential equations
  (`\eqref{LVE-X-2}`–`\eqref{LVE-Y-2}`), and logarithmic jump discontinuities at kick times.
- `Papers.arxiv_2509_18222.erratum_lve_y_9_sign_counterexample`,
  `Papers.arxiv_2509_18222.erratum_lve_y_9_orbit_counterexample`: concrete counterexamples
  witnessing the sign misprint in `\eqref{LVE-Y-9}`.

## Source correspondence

* `Lotka-Volterra_ArXiV_.tex` (`arXiv:2509.18222v1`):
  - Equations `\eqref{LVE-X-2}`–`\eqref{LVE-Y-3}`: `hasDerivAt_kickedLVPreySol_of_mem_Ioo`,
    `hasDerivAt_kickedLVPredatorSol_of_mem_Ioo`, `hasDerivAt_log_kickedLVPreySol_of_mem_Ioo`,
    `hasDerivAt_log_kickedLVPredatorSol_of_mem_Ioo`.
  - Equations `\eqref{LVE-X-4}`–`\eqref{LVE-Y-4}`:
    `log_kickedLVPreySol_eq_integral_kickMeasure`,
    `log_kickedLVPredatorSol_eq_integral_kickMeasure`.
  - Equations `\eqref{LVE-X-5}`–`\eqref{LVE-Y-5b}` and `\eqref{XYn}`:
    `kickedLVPreySol`, `kickedLVPredatorSol`, `log_kickedLVPreySol_sub_init_tsum`,
    `log_kickedLVPredatorSol_sub_init_tsum`, `log_kickedLVPreySol_sub_init_of_mem_Ioo`,
    `log_kickedLVPredatorSol_sub_init_of_mem_Ioo`, `tendsto_kickedLVPreySol_nhdsLT_kick`,
    `tendsto_kickedLVPredatorSol_nhdsLT_kick`, `log_kickedLVPreySol_kick_sub_left`,
    `log_kickedLVPredatorSol_kick_sub_left`.
  - Equations `\eqref{LVE-X-6}`–`\eqref{LVE-Y-9}`:
    `kickedLVStep`, `kickedLVOrbit`, `log_kickedLVOrbit_fst_sub_init`,
    `log_kickedLVOrbit_snd_sub_init`, `log_kickedLVOrbit_fst_succ_sub_init`,
    `log_kickedLVOrbit_snd_succ_sub_init`, `log_kickedLVOrbit_fst_sub_step`,
    `log_kickedLVOrbit_snd_sub_step`, `kickedLVOrbit_fst_succ_of_pos`,
    `kickedLVOrbit_snd_succ_of_pos`, `step_eq_kickedLVStep_of_kickSum`,
    `eq_kickedLVOrbit_of_kickSum`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2509_18222

/-! ### Discrete-Time Memoryless Kicked Lotka–Volterra Map -/

/-- One-step update map of the memoryless kicked Lotka–Volterra model
(`\eqref{LVE-X-9}`–`\eqref{LVE-Y-9}` with corrected sign in the predator exponent), advancing
the pre-kick state $(X_n, Y_n)$ at $t = (nT)^-$ to $(X_{n+1}, Y_{n+1})$ at $t = ((n+1)T)^-$
for $n \ge 1$. -/
noncomputable def kickedLVStep (a b c d T : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * Real.exp ((a - b * z.2) * T), z.2 * Real.exp ((-c + d * z.1) * T))

/-- Definitional unfolding of `kickedLVStep`. -/
lemma kickedLVStep_def (a b c d T : ℝ) (z : ℝ × ℝ) :
    kickedLVStep a b c d T z =
      (z.1 * Real.exp ((a - b * z.2) * T), z.2 * Real.exp ((-c + d * z.1) * T)) := by
  unfold kickedLVStep; rfl

/-- First coordinate (prey update) of `kickedLVStep`. -/
@[simp, grind =] theorem kickedLVStep_fst (a b c d T : ℝ) (z : ℝ × ℝ) :
    (kickedLVStep a b c d T z).1 = z.1 * Real.exp ((a - b * z.2) * T) := by
  unfold kickedLVStep; rfl

/-- Second coordinate (predator update) of `kickedLVStep`. -/
@[simp, grind =] theorem kickedLVStep_snd (a b c d T : ℝ) (z : ℝ × ℝ) :
    (kickedLVStep a b c d T z).2 = z.2 * Real.exp ((-c + d * z.1) * T) := by
  unfold kickedLVStep; rfl

/-- Discrete-time sequence $(X_n, Y_n)_{n \ge 0}$ generated by the periodically kicked
Lotka–Volterra model with initial state $(X_0, Y_0) = (x_0, y_0)$ at $t = 0$, pre-first-kick
state $(X_1, Y_1) = (x_0 e^{aT}, y_0 e^{-cT})$ at $t = T^-$, and kicked recurrence
$(X_{n+1}, Y_{n+1}) = \mathrm{kickedLVStep}(X_n, Y_n)$ for all $n \ge 1$
(`\eqref{LVE-X-6}`–`\eqref{LVE-Y-9}`). -/
noncomputable def kickedLVOrbit (a b c d T x₀ y₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, y₀)
  | 1 => (x₀ * Real.exp (a * T), y₀ * Real.exp (-c * T))
  | n + 2 => kickedLVStep a b c d T (kickedLVOrbit a b c d T x₀ y₀ (n + 1))

/-- Initial state $(X_0, Y_0) = (x_0, y_0)$ of `kickedLVOrbit`. -/
@[simp, grind =] theorem kickedLVOrbit_zero (a b c d T x₀ y₀ : ℝ) :
    kickedLVOrbit a b c d T x₀ y₀ 0 = (x₀, y₀) := by
  unfold kickedLVOrbit; rfl

/-- Pre-first-kick state $(X_1, Y_1) = (x_0 e^{aT}, y_0 e^{-cT})$ at $t = T^-$. -/
@[simp, grind =] theorem kickedLVOrbit_one (a b c d T x₀ y₀ : ℝ) :
    kickedLVOrbit a b c d T x₀ y₀ 1 = (x₀ * Real.exp (a * T), y₀ * Real.exp (-c * T)) := by
  unfold kickedLVOrbit; rfl

/-- Definitional recurrence of `kickedLVOrbit` at index `n + 2`. -/
@[simp, grind =] theorem kickedLVOrbit_add_two (a b c d T x₀ y₀ : ℝ) (n : ℕ) :
    kickedLVOrbit a b c d T x₀ y₀ (n + 2) =
      kickedLVStep a b c d T (kickedLVOrbit a b c d T x₀ y₀ (n + 1)) := by
  rfl

/-- One-step recurrence of `kickedLVOrbit` for every positive step index $n \ge 1$. -/
theorem kickedLVOrbit_succ_of_pos (a b c d T x₀ y₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    kickedLVOrbit a b c d T x₀ y₀ (n + 1) =
      kickedLVStep a b c d T (kickedLVOrbit a b c d T x₀ y₀ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact kickedLVOrbit_add_two a b c d T x₀ y₀ m

/-- Explicit exponential prey recurrence (`\eqref{LVE-X-9}`) for $n \ge 1$. -/
theorem kickedLVOrbit_fst_succ_of_pos (a b c d T x₀ y₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (kickedLVOrbit a b c d T x₀ y₀ (n + 1)).1 =
      (kickedLVOrbit a b c d T x₀ y₀ n).1 *
        Real.exp (-((b * (kickedLVOrbit a b c d T x₀ y₀ n).2 - a) * T)) := by
  rw [kickedLVOrbit_succ_of_pos a b c d T x₀ y₀ hn, kickedLVStep_fst]
  congr 2
  ring

/-- Explicit exponential predator recurrence (corrected `\eqref{LVE-Y-9}`) for $n \ge 1$. -/
theorem kickedLVOrbit_snd_succ_of_pos (a b c d T x₀ y₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (kickedLVOrbit a b c d T x₀ y₀ (n + 1)).2 =
      (kickedLVOrbit a b c d T x₀ y₀ n).2 *
        Real.exp ((d * (kickedLVOrbit a b c d T x₀ y₀ n).1 - c) * T) := by
  rw [kickedLVOrbit_succ_of_pos a b c d T x₀ y₀ hn, kickedLVStep_snd]
  congr 2
  ring

/-- Positivity of the prey sequence $X_n$ for all $n \ge 0$ whenever $x_0 > 0$. -/
theorem kickedLVOrbit_fst_pos (a b c d T : ℝ) {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (n : ℕ) :
    0 < (kickedLVOrbit a b c d T x₀ y₀ n).1 := by
  induction n with
  | zero => exact hx₀
  | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · exact mul_pos hx₀ (Real.exp_pos _)
      · rw [kickedLVOrbit_succ_of_pos a b c d T x₀ y₀ (by omega), kickedLVStep_fst]
        exact mul_pos ih (Real.exp_pos _)

/-- Positivity of the predator sequence $Y_n$ for all $n \ge 0$ whenever $y_0 > 0$. -/
theorem kickedLVOrbit_snd_pos (a b c d T : ℝ) {x₀ y₀ : ℝ} (hy₀ : 0 < y₀) (n : ℕ) :
    0 < (kickedLVOrbit a b c d T x₀ y₀ n).2 := by
  induction n with
  | zero => exact hy₀
  | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · exact mul_pos hy₀ (Real.exp_pos _)
      · rw [kickedLVOrbit_succ_of_pos a b c d T x₀ y₀ (by omega), kickedLVStep_snd]
        exact mul_pos ih (Real.exp_pos _)

/-- One-step logarithmic prey difference (`\eqref{LVE-X-8}`) for $n \ge 1$. -/
theorem log_kickedLVOrbit_fst_sub_step (a b c d T : ℝ) {x₀ y₀ : ℝ} (hx₀ : 0 < x₀)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.log (kickedLVOrbit a b c d T x₀ y₀ (n + 1)).1 -
      Real.log (kickedLVOrbit a b c d T x₀ y₀ n).1 =
    a * T - b * T * (kickedLVOrbit a b c d T x₀ y₀ n).2 := by
  have hpos := kickedLVOrbit_fst_pos a b c d T (y₀ := y₀) hx₀ n
  rw [kickedLVOrbit_succ_of_pos a b c d T x₀ y₀ hn, kickedLVStep_fst,
    Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- One-step logarithmic predator difference (`\eqref{LVE-Y-8}`) for $n \ge 1$. -/
theorem log_kickedLVOrbit_snd_sub_step (a b c d T : ℝ) {x₀ y₀ : ℝ} (hy₀ : 0 < y₀)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.log (kickedLVOrbit a b c d T x₀ y₀ (n + 1)).2 -
      Real.log (kickedLVOrbit a b c d T x₀ y₀ n).2 =
    -c * T + d * T * (kickedLVOrbit a b c d T x₀ y₀ n).1 := by
  have hpos := kickedLVOrbit_snd_pos a b c d T (x₀ := x₀) hy₀ n
  rw [kickedLVOrbit_succ_of_pos a b c d T x₀ y₀ hn, kickedLVStep_snd,
    Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Cumulative logarithmic prey equation (`\eqref{LVE-X-7}`) for all $n \ge 1$:
$\ln X_n - \ln X_0 = a n T - b T \sum_{k=1}^{n-1} Y_k$. -/
theorem log_kickedLVOrbit_fst_sub_init (a b c d T : ℝ) {x₀ y₀ : ℝ} (hx₀ : 0 < x₀)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.log (kickedLVOrbit a b c d T x₀ y₀ n).1 - Real.log x₀ =
      a * (n : ℝ) * T -
        b * T * ∑ k ∈ Finset.Icc 1 (n - 1), (kickedLVOrbit a b c d T x₀ y₀ k).2 := by
  induction n, hn using Nat.le_induction with
  | base =>
      simp [Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp]
  | succ m hm ih =>
      have hstep := log_kickedLVOrbit_fst_sub_step a b c d T (y₀ := y₀) hx₀ hm
      have hIcc : Finset.Icc 1 (m + 1 - 1) = insert m (Finset.Icc 1 (m - 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by
        simp only [Finset.mem_Icc]
        omega
      calc
        Real.log (kickedLVOrbit a b c d T x₀ y₀ (m + 1)).1 - Real.log x₀
            = (Real.log (kickedLVOrbit a b c d T x₀ y₀ (m + 1)).1 -
                Real.log (kickedLVOrbit a b c d T x₀ y₀ m).1) +
              (Real.log (kickedLVOrbit a b c d T x₀ y₀ m).1 - Real.log x₀) := by ring
        _ = (a * T - b * T * (kickedLVOrbit a b c d T x₀ y₀ m).2) +
              (a * (m : ℝ) * T -
                b * T * ∑ k ∈ Finset.Icc 1 (m - 1), (kickedLVOrbit a b c d T x₀ y₀ k).2) := by
            rw [hstep, ih]
        _ = a * ((m + 1 : ℕ) : ℝ) * T -
              b * T * ∑ k ∈ Finset.Icc 1 (m + 1 - 1), (kickedLVOrbit a b c d T x₀ y₀ k).2 := by
            rw [hIcc, Finset.sum_insert hnotmem]
            push_cast
            ring

/-- Cumulative logarithmic prey equation at step $n + 1$ (`\eqref{LVE-X-6}`) for all $n \ge 0$. -/
theorem log_kickedLVOrbit_fst_succ_sub_init (a b c d T : ℝ) {x₀ y₀ : ℝ} (hx₀ : 0 < x₀)
    (n : ℕ) :
    Real.log (kickedLVOrbit a b c d T x₀ y₀ (n + 1)).1 - Real.log x₀ =
      a * ((n + 1 : ℕ) : ℝ) * T -
        b * T * ∑ k ∈ Finset.Icc 1 n, (kickedLVOrbit a b c d T x₀ y₀ k).2 := by
  simpa using log_kickedLVOrbit_fst_sub_init a b c d T hx₀ (Nat.succ_pos n)

/-- Cumulative logarithmic predator equation (`\eqref{LVE-Y-7}`) for all $n \ge 1$:
$\ln Y_n - \ln Y_0 = -c n T + d T \sum_{k=1}^{n-1} X_k$. -/
theorem log_kickedLVOrbit_snd_sub_init (a b c d T : ℝ) {x₀ y₀ : ℝ} (hy₀ : 0 < y₀)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.log (kickedLVOrbit a b c d T x₀ y₀ n).2 - Real.log y₀ =
      -c * (n : ℝ) * T +
        d * T * ∑ k ∈ Finset.Icc 1 (n - 1), (kickedLVOrbit a b c d T x₀ y₀ k).1 := by
  induction n, hn using Nat.le_induction with
  | base =>
      simp [Real.log_mul hy₀.ne' (Real.exp_pos _).ne', Real.log_exp]
  | succ m hm ih =>
      have hstep := log_kickedLVOrbit_snd_sub_step a b c d T (x₀ := x₀) hy₀ hm
      have hIcc : Finset.Icc 1 (m + 1 - 1) = insert m (Finset.Icc 1 (m - 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by
        simp only [Finset.mem_Icc]
        omega
      calc
        Real.log (kickedLVOrbit a b c d T x₀ y₀ (m + 1)).2 - Real.log y₀
            = (Real.log (kickedLVOrbit a b c d T x₀ y₀ (m + 1)).2 -
                Real.log (kickedLVOrbit a b c d T x₀ y₀ m).2) +
              (Real.log (kickedLVOrbit a b c d T x₀ y₀ m).2 - Real.log y₀) := by ring
        _ = (-c * T + d * T * (kickedLVOrbit a b c d T x₀ y₀ m).1) +
              (-c * (m : ℝ) * T +
                d * T * ∑ k ∈ Finset.Icc 1 (m - 1), (kickedLVOrbit a b c d T x₀ y₀ k).1) := by
            rw [hstep, ih]
        _ = -c * ((m + 1 : ℕ) : ℝ) * T +
              d * T * ∑ k ∈ Finset.Icc 1 (m + 1 - 1), (kickedLVOrbit a b c d T x₀ y₀ k).1 := by
            rw [hIcc, Finset.sum_insert hnotmem]
            push_cast
            ring

/-- Cumulative logarithmic predator equation at step $n + 1$ (`\eqref{LVE-Y-6}`) for all
$n \ge 0$. -/
theorem log_kickedLVOrbit_snd_succ_sub_init (a b c d T : ℝ) {x₀ y₀ : ℝ} (hy₀ : 0 < y₀)
    (n : ℕ) :
    Real.log (kickedLVOrbit a b c d T x₀ y₀ (n + 1)).2 - Real.log y₀ =
      -c * ((n + 1 : ℕ) : ℝ) * T +
        d * T * ∑ k ∈ Finset.Icc 1 n, (kickedLVOrbit a b c d T x₀ y₀ k).1 := by
  simpa using log_kickedLVOrbit_snd_sub_init a b c d T hy₀ (Nat.succ_pos n)

/-- Step-subtraction derivation of `\eqref{LVE-X-8}`: any sequence $X : \mathbb{N} \to \mathbb{R}$
satisfying the cumulative kick-sum relation (`\eqref{LVE-X-6}`–`\eqref{LVE-X-7}`) for all
$n \ge 1$ satisfies $\ln X_{n+1} - \ln X_n = a T - b T Y_n$ for all $n \ge 1$. -/
theorem log_sub_eq_of_kickSum_fst {a b T : ℝ} {X Y : ℕ → ℝ}
    (hX : ∀ n, 1 ≤ n →
      Real.log (X n) - Real.log (X 0) = a * (n : ℝ) * T - b * T * ∑ k ∈ Finset.Icc 1 (n - 1), Y k)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.log (X (n + 1)) - Real.log (X n) = a * T - b * T * Y n := by
  have h1 := hX (n + 1) (by omega)
  have h2 := hX n hn
  have hIcc : Finset.Icc 1 (n + 1 - 1) = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  calc
    Real.log (X (n + 1)) - Real.log (X n)
        = (Real.log (X (n + 1)) - Real.log (X 0)) - (Real.log (X n) - Real.log (X 0)) := by ring
    _ = (a * ((n + 1 : ℕ) : ℝ) * T - b * T * ∑ k ∈ Finset.Icc 1 (n + 1 - 1), Y k) -
          (a * (n : ℝ) * T - b * T * ∑ k ∈ Finset.Icc 1 (n - 1), Y k) := by rw [h1, h2]
    _ = a * T - b * T * Y n := by
          rw [hIcc, Finset.sum_insert hnotmem]
          push_cast
          ring

/-- Step-subtraction derivation of `\eqref{LVE-Y-8}`: any sequence $Y : \mathbb{N} \to \mathbb{R}$
satisfying the cumulative kick-sum relation (`\eqref{LVE-Y-6}`–`\eqref{LVE-Y-7}`) for all
$n \ge 1$ satisfies $\ln Y_{n+1} - \ln Y_n = -c T + d T X_n$ for all $n \ge 1$. -/
theorem log_sub_eq_of_kickSum_snd {c d T : ℝ} {X Y : ℕ → ℝ}
    (hY : ∀ n, 1 ≤ n →
      Real.log (Y n) - Real.log (Y 0) = -c * (n : ℝ) * T + d * T * ∑ k ∈ Finset.Icc 1 (n - 1), X k)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Y (n + 1)) - Real.log (Y n) = -c * T + d * T * X n := by
  have h1 := hY (n + 1) (by omega)
  have h2 := hY n hn
  have hIcc : Finset.Icc 1 (n + 1 - 1) = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  calc
    Real.log (Y (n + 1)) - Real.log (Y n)
        = (Real.log (Y (n + 1)) - Real.log (Y 0)) - (Real.log (Y n) - Real.log (Y 0)) := by ring
    _ = (-c * ((n + 1 : ℕ) : ℝ) * T + d * T * ∑ k ∈ Finset.Icc 1 (n + 1 - 1), X k) -
          (-c * (n : ℝ) * T + d * T * ∑ k ∈ Finset.Icc 1 (n - 1), X k) := by rw [h1, h2]
    _ = -c * T + d * T * X n := by
          rw [hIcc, Finset.sum_insert hnotmem]
          push_cast
          ring

/-- Derivation of the discrete-time map (`\eqref{LVE-X-9}` and corrected `\eqref{LVE-Y-9}`) from
the cumulative kick-sum equations (`\eqref{LVE-X-6}`–`\eqref{LVE-Y-7}`) for any positive
sequences $X, Y : \mathbb{N} \to (0, \infty)$. -/
theorem step_eq_kickedLVStep_of_kickSum {a b c d T : ℝ} {X Y : ℕ → ℝ}
    (hXpos : ∀ n, 0 < X n) (hYpos : ∀ n, 0 < Y n)
    (hX : ∀ n, 1 ≤ n →
      Real.log (X n) - Real.log (X 0) = a * (n : ℝ) * T - b * T * ∑ k ∈ Finset.Icc 1 (n - 1), Y k)
    (hY : ∀ n, 1 ≤ n →
      Real.log (Y n) - Real.log (Y 0) = -c * (n : ℝ) * T + d * T * ∑ k ∈ Finset.Icc 1 (n - 1), X k)
    {n : ℕ} (hn : 1 ≤ n) :
    (X (n + 1), Y (n + 1)) = kickedLVStep a b c d T (X n, Y n) := by
  have hxlog := log_sub_eq_of_kickSum_fst hX hn
  have hylog := log_sub_eq_of_kickSum_snd hY hn
  have hx : X (n + 1) = X n * Real.exp ((a - b * Y n) * T) := by
    have h1 : Real.log (X (n + 1)) = Real.log (X n * Real.exp ((a - b * Y n) * T)) := by
      rw [Real.log_mul (hXpos n).ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith
    exact Real.log_injOn_pos (hXpos (n + 1)) (mul_pos (hXpos n) (Real.exp_pos _)) h1
  have hy : Y (n + 1) = Y n * Real.exp ((-c + d * X n) * T) := by
    have h1 : Real.log (Y (n + 1)) = Real.log (Y n * Real.exp ((-c + d * X n) * T)) := by
      rw [Real.log_mul (hYpos n).ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith
    exact Real.log_injOn_pos (hYpos (n + 1)) (mul_pos (hYpos n) (Real.exp_pos _)) h1
  exact Prod.ext hx hy

/-- Uniqueness of solutions to the cumulative kick-sum system (`\eqref{LVE-X-6}`–`\eqref{LVE-Y-7}`):
any positive sequences $(X, Y)$ satisfying `\eqref{LVE-X-6}`–`\eqref{LVE-Y-7}` for all $n \ge 1$
agree identically with `kickedLVOrbit a b c d T (X 0) (Y 0)`. -/
theorem eq_kickedLVOrbit_of_kickSum {a b c d T : ℝ} {X Y : ℕ → ℝ}
    (hXpos : ∀ n, 0 < X n) (hYpos : ∀ n, 0 < Y n)
    (hX : ∀ n, 1 ≤ n →
      Real.log (X n) - Real.log (X 0) = a * (n : ℝ) * T - b * T * ∑ k ∈ Finset.Icc 1 (n - 1), Y k)
    (hY : ∀ n, 1 ≤ n →
      Real.log (Y n) - Real.log (Y 0) = -c * (n : ℝ) * T + d * T * ∑ k ∈ Finset.Icc 1 (n - 1), X k)
    (n : ℕ) :
    (X n, Y n) = kickedLVOrbit a b c d T (X 0) (Y 0) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · have hx1 : X 1 = X 0 * Real.exp (a * T) := by
          have h := hX 1 le_rfl
          simp only [Nat.cast_one, mul_one, tsub_self, Finset.Icc_eq_empty_of_lt zero_lt_one,
            Finset.sum_empty, mul_zero, sub_zero] at h
          have hlog : Real.log (X 1) = Real.log (X 0 * Real.exp (a * T)) := by
            rw [Real.log_mul (hXpos 0).ne' (Real.exp_pos _).ne', Real.log_exp]
            linarith
          exact Real.log_injOn_pos (hXpos 1) (mul_pos (hXpos 0) (Real.exp_pos _)) hlog
        have hy1 : Y 1 = Y 0 * Real.exp (-c * T) := by
          have h := hY 1 le_rfl
          simp only [Nat.cast_one, mul_one, tsub_self, Finset.Icc_eq_empty_of_lt zero_lt_one,
            Finset.sum_empty, mul_zero, add_zero] at h
          have hlog : Real.log (Y 1) = Real.log (Y 0 * Real.exp (-c * T)) := by
            rw [Real.log_mul (hYpos 0).ne' (Real.exp_pos _).ne', Real.log_exp]
            linarith
          exact Real.log_injOn_pos (hYpos 1) (mul_pos (hYpos 0) (Real.exp_pos _)) hlog
        exact Prod.ext hx1 hy1
      · rw [step_eq_kickedLVStep_of_kickSum hXpos hYpos hX hY (by omega : 1 ≤ m),
          kickedLVOrbit_succ_of_pos a b c d T (X 0) (Y 0) (by omega : 1 ≤ m), ih]

/-! ### Continuous-Time Exact Solution, Left Limits, and Kick Integral Identities -/

/-- Exact continuous-time prey trajectory $X(t)$ of the periodically kicked Lotka–Volterra model
(`\eqref{LVE-X-5}`):
$$X(t) = x_0 \exp\!\Bigl(a t - b T \sum_{k=1}^{\lfloor t/T \rfloor} Y_k \, \theta(t - kT)\Bigr),$$
where $\theta = \mathbf{1}_{[0, \infty)}$ is the Heaviside step function and
$Y_k = (\mathrm{kickedLVOrbit}\;a\;b\;c\;d\;T\;x_0\;y_0\;k)_2$. -/
noncomputable def kickedLVPreySol (a b c d T x₀ y₀ t : ℝ) : ℝ :=
  x₀ * Real.exp (a * t - b * T *
    ∑ k ∈ Finset.Icc 1 (Nat.floor (t / T)),
      (kickedLVOrbit a b c d T x₀ y₀ k).2 *
        (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (t - (k : ℝ) * T))

/-- Definitional unfolding of `kickedLVPreySol`. -/
lemma kickedLVPreySol_def (a b c d T x₀ y₀ t : ℝ) :
    kickedLVPreySol a b c d T x₀ y₀ t =
      x₀ * Real.exp (a * t - b * T *
        ∑ k ∈ Finset.Icc 1 (Nat.floor (t / T)),
          (kickedLVOrbit a b c d T x₀ y₀ k).2 *
            (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (t - (k : ℝ) * T)) := by
  unfold kickedLVPreySol; rfl

/-- Exact continuous-time predator trajectory $Y(t)$ of the periodically kicked Lotka–Volterra
model (`\eqref{LVE-Y-5}`):
$$Y(t) = y_0 \exp\!\Bigl(-c t + d T \sum_{k=1}^{\lfloor t/T \rfloor} X_k \, \theta(t - kT)\Bigr),$$
where $\theta = \mathbf{1}_{[0, \infty)}$ is the Heaviside step function and
$X_k = (\mathrm{kickedLVOrbit}\;a\;b\;c\;d\;T\;x_0\;y_0\;k)_1$. -/
noncomputable def kickedLVPredatorSol (a b c d T x₀ y₀ t : ℝ) : ℝ :=
  y₀ * Real.exp (-c * t + d * T *
    ∑ k ∈ Finset.Icc 1 (Nat.floor (t / T)),
      (kickedLVOrbit a b c d T x₀ y₀ k).1 *
        (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (t - (k : ℝ) * T))

/-- Definitional unfolding of `kickedLVPredatorSol`. -/
lemma kickedLVPredatorSol_def (a b c d T x₀ y₀ t : ℝ) :
    kickedLVPredatorSol a b c d T x₀ y₀ t =
      y₀ * Real.exp (-c * t + d * T *
        ∑ k ∈ Finset.Icc 1 (Nat.floor (t / T)),
          (kickedLVOrbit a b c d T x₀ y₀ k).1 *
            (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (t - (k : ℝ) * T)) := by
  unfold kickedLVPredatorSol; rfl

/-- Positivity of the continuous-time prey solution $X(t)$ for all $t \in \mathbb{R}$ whenever
$x_0 > 0$. -/
theorem kickedLVPreySol_pos (a b c d T : ℝ) {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (t : ℝ) :
    0 < kickedLVPreySol a b c d T x₀ y₀ t :=
  mul_pos hx₀ (Real.exp_pos _)

/-- Positivity of the continuous-time predator solution $Y(t)$ for all $t \in \mathbb{R}$
whenever $y_0 > 0$. -/
theorem kickedLVPredatorSol_pos (a b c d T : ℝ) {x₀ y₀ : ℝ} (hy₀ : 0 < y₀) (t : ℝ) :
    0 < kickedLVPredatorSol a b c d T x₀ y₀ t :=
  mul_pos hy₀ (Real.exp_pos _)

/-- Initial prey value $X(0) = x_0$. -/
@[simp, grind =] theorem kickedLVPreySol_zero (a b c d T x₀ y₀ : ℝ) :
    kickedLVPreySol a b c d T x₀ y₀ 0 = x₀ := by
  simp [kickedLVPreySol_def]

/-- Initial predator value $Y(0) = y_0$. -/
@[simp, grind =] theorem kickedLVPredatorSol_zero (a b c d T x₀ y₀ : ℝ) :
    kickedLVPredatorSol a b c d T x₀ y₀ 0 = y₀ := by
  simp [kickedLVPredatorSol_def]

private lemma tsum_heaviside_kick (w : ℕ → ℝ) {T t : ℝ} (hT : 0 < T) :
    (∑' k : ℕ, w (k + 1) *
        (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (t - ((k + 1 : ℕ) : ℝ) * T)) =
      ∑ k ∈ Finset.Icc 1 (Nat.floor (t / T)),
        w k * (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (t - (k : ℝ) * T) := by
  rw [tsum_eq_sum (s := Finset.range (Nat.floor (t / T)))]
  · refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc]
      have := Finset.mem_range.mp hk
      omega
    · intro a _ b _ h; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  · intro k hk
    have hle : Nat.floor (t / T) ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    have hlt_div : t / T < ((k + 1 : ℕ) : ℝ) := by
      have h1 : t / T < (Nat.floor (t / T) : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
      have h2 : (Nat.floor (t / T) : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hle
      exact h1.trans_le h2
    have hlt_t : t < ((k + 1 : ℕ) : ℝ) * T := (div_lt_iff₀ hT).mp hlt_div
    have hnot : t - ((k + 1 : ℕ) : ℝ) * T ∉ Ici (0 : ℝ) := by
      simp only [mem_Ici, not_le]
      exact sub_neg.mpr hlt_t
    rw [indicator_of_notMem hnot, mul_zero]

/-- Infinite-series representation (`\eqref{LVE-X-5}`) of the continuous-time prey trajectory for
all $T > 0$ and $t \in \mathbb{R}$. -/
theorem log_kickedLVPreySol_sub_init_tsum (a b c d T : ℝ) {x₀ y₀ : ℝ}
    (hT : 0 < T) (hx₀ : 0 < x₀) (t : ℝ) :
    Real.log (kickedLVPreySol a b c d T x₀ y₀ t) - Real.log x₀ =
      a * t - b * T * ∑' k : ℕ,
        (kickedLVOrbit a b c d T x₀ y₀ (k + 1)).2 *
          (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (t - ((k + 1 : ℕ) : ℝ) * T) := by
  rw [kickedLVPreySol_def, Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp,
    tsum_heaviside_kick (fun k ↦ (kickedLVOrbit a b c d T x₀ y₀ k).2) hT]
  ring

/-- Infinite-series representation (`\eqref{LVE-Y-5}`) of the continuous-time predator trajectory
for all $T > 0$ and $t \in \mathbb{R}$. -/
theorem log_kickedLVPredatorSol_sub_init_tsum (a b c d T : ℝ) {x₀ y₀ : ℝ}
    (hT : 0 < T) (hy₀ : 0 < y₀) (t : ℝ) :
    Real.log (kickedLVPredatorSol a b c d T x₀ y₀ t) - Real.log y₀ =
      -c * t + d * T * ∑' k : ℕ,
        (kickedLVOrbit a b c d T x₀ y₀ (k + 1)).1 *
          (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (t - ((k + 1 : ℕ) : ℝ) * T) := by
  rw [kickedLVPredatorSol_def, Real.log_mul hy₀.ne' (Real.exp_pos _).ne', Real.log_exp,
    tsum_heaviside_kick (fun k ↦ (kickedLVOrbit a b c d T x₀ y₀ k).1) hT]
  ring

private lemma floor_div_eq_of_mem_Ico {T t : ℝ} {n : ℕ} (hT : 0 < T)
    (ht₁ : (n : ℝ) * T ≤ t) (ht₂ : t < ((n + 1 : ℕ) : ℝ) * T) :
    Nat.floor (t / T) = n := by
  have hle : (n : ℝ) ≤ t / T := (le_div_iff₀ hT).mpr ht₁
  have hlt : t / T < ((n + 1 : ℕ) : ℝ) := (div_lt_iff₀ hT).mpr ht₂
  have h1 : n ≤ Nat.floor (t / T) := Nat.le_floor hle
  have h2 : Nat.floor (t / T) < n + 1 := (Nat.floor_lt ((Nat.cast_nonneg n).trans hle)).mpr hlt
  omega

private lemma sum_heaviside_kick_of_mem_Ico (w : ℕ → ℝ) {T t : ℝ} {n : ℕ} (hT : 0 < T)
    (ht₁ : (n : ℝ) * T ≤ t) (ht₂ : t < ((n + 1 : ℕ) : ℝ) * T) :
    (∑ k ∈ Finset.Icc 1 (Nat.floor (t / T)),
        w k * (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (t - (k : ℝ) * T)) =
      ∑ k ∈ Finset.Icc 1 n, w k := by
  rw [floor_div_eq_of_mem_Ico hT ht₁ ht₂]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hkt : (k : ℝ) * T ≤ t :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) hT.le).trans ht₁
  rw [indicator_of_mem (by simp [hkt]), mul_one]

/-- Exact exponential form of `kickedLVPreySol` on the half-open inter-kick interval
$[nT, (n+1)T)$. -/
theorem kickedLVPreySol_eq_of_mem_Ico (a b c d T x₀ y₀ : ℝ) {n : ℕ} {t : ℝ}
    (hT : 0 < T) (ht : t ∈ Ico ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    kickedLVPreySol a b c d T x₀ y₀ t =
      x₀ * Real.exp
        (a * t - b * T * ∑ k ∈ Finset.Icc 1 n, (kickedLVOrbit a b c d T x₀ y₀ k).2) := by
  rw [kickedLVPreySol_def, sum_heaviside_kick_of_mem_Ico _ hT ht.1 ht.2]

/-- Exact exponential form of `kickedLVPredatorSol` on the half-open inter-kick interval
$[nT, (n+1)T)$. -/
theorem kickedLVPredatorSol_eq_of_mem_Ico (a b c d T x₀ y₀ : ℝ) {n : ℕ} {t : ℝ}
    (hT : 0 < T) (ht : t ∈ Ico ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    kickedLVPredatorSol a b c d T x₀ y₀ t =
      y₀ * Real.exp
        (-c * t + d * T * ∑ k ∈ Finset.Icc 1 n, (kickedLVOrbit a b c d T x₀ y₀ k).1) := by
  rw [kickedLVPredatorSol_def, sum_heaviside_kick_of_mem_Ico _ hT ht.1 ht.2]

/-- Inter-kick logarithmic prey equation (`\eqref{LVE-X-5b}`) for $t \in (nT, (n+1)T)$. -/
theorem log_kickedLVPreySol_sub_init_of_mem_Ioo {a b c d T x₀ y₀ t : ℝ} {n : ℕ}
    (hT : 0 < T) (hx₀ : 0 < x₀) (ht : t ∈ Ioo ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    Real.log (kickedLVPreySol a b c d T x₀ y₀ t) - Real.log x₀ =
      a * t - b * T * ∑ k ∈ Finset.Icc 1 n, (kickedLVOrbit a b c d T x₀ y₀ k).2 := by
  rw [kickedLVPreySol_eq_of_mem_Ico a b c d T x₀ y₀ hT ⟨ht.1.le, ht.2⟩,
    Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Inter-kick logarithmic predator equation (`\eqref{LVE-Y-5b}`) for $t \in (nT, (n+1)T)$. -/
theorem log_kickedLVPredatorSol_sub_init_of_mem_Ioo {a b c d T x₀ y₀ t : ℝ} {n : ℕ}
    (hT : 0 < T) (hy₀ : 0 < y₀) (ht : t ∈ Ioo ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    Real.log (kickedLVPredatorSol a b c d T x₀ y₀ t) - Real.log y₀ =
      -c * t + d * T * ∑ k ∈ Finset.Icc 1 n, (kickedLVOrbit a b c d T x₀ y₀ k).1 := by
  rw [kickedLVPredatorSol_eq_of_mem_Ico a b c d T x₀ y₀ hT ⟨ht.1.le, ht.2⟩,
    Real.log_mul hy₀.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

private lemma exp_kickSum_fst_eq (a b c d T x₀ y₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    x₀ * Real.exp (a * ((k : ℝ) * T) -
        b * T * ∑ j ∈ Finset.Icc 1 (k - 1), (kickedLVOrbit a b c d T x₀ y₀ j).2) =
      (kickedLVOrbit a b c d T x₀ y₀ k).1 := by
  induction k, hk using Nat.le_induction with
  | base =>
      simp
  | succ m hm ih =>
      have hIcc : Finset.Icc 1 (m + 1 - 1) = insert m (Finset.Icc 1 (m - 1)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by
        simp only [Finset.mem_Icc]
        omega
      have hexp : a * (((m + 1 : ℕ) : ℝ) * T) -
          b * T * ∑ j ∈ Finset.Icc 1 (m + 1 - 1), (kickedLVOrbit a b c d T x₀ y₀ j).2 =
          (a * ((m : ℝ) * T) -
            b * T * ∑ j ∈ Finset.Icc 1 (m - 1), (kickedLVOrbit a b c d T x₀ y₀ j).2) +
          (a - b * (kickedLVOrbit a b c d T x₀ y₀ m).2) * T := by
        rw [hIcc, Finset.sum_insert hnotmem]
        push_cast
        ring
      rw [hexp, Real.exp_add, ← mul_assoc, ih,
        kickedLVOrbit_succ_of_pos a b c d T x₀ y₀ hm, kickedLVStep_fst]

private lemma exp_kickSum_snd_eq (a b c d T x₀ y₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    y₀ * Real.exp (-c * ((k : ℝ) * T) +
        d * T * ∑ j ∈ Finset.Icc 1 (k - 1), (kickedLVOrbit a b c d T x₀ y₀ j).1) =
      (kickedLVOrbit a b c d T x₀ y₀ k).2 := by
  induction k, hk using Nat.le_induction with
  | base =>
      simp
  | succ m hm ih =>
      have hIcc : Finset.Icc 1 (m + 1 - 1) = insert m (Finset.Icc 1 (m - 1)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by
        simp only [Finset.mem_Icc]
        omega
      have hexp : -c * (((m + 1 : ℕ) : ℝ) * T) +
          d * T * ∑ j ∈ Finset.Icc 1 (m + 1 - 1), (kickedLVOrbit a b c d T x₀ y₀ j).1 =
          (-c * ((m : ℝ) * T) +
            d * T * ∑ j ∈ Finset.Icc 1 (m - 1), (kickedLVOrbit a b c d T x₀ y₀ j).1) +
          (-c + d * (kickedLVOrbit a b c d T x₀ y₀ m).1) * T := by
        rw [hIcc, Finset.sum_insert hnotmem]
        push_cast
        ring
      rw [hexp, Real.exp_add, ← mul_assoc, ih,
        kickedLVOrbit_succ_of_pos a b c d T x₀ y₀ hm, kickedLVStep_snd]

/-- Left-limit characterization (`\eqref{XYn}`) of the prey trajectory at every kick time $kT$
($k \ge 1$, $T > 0$): $\lim_{t \to (kT)^-} X(t) = X_k$. -/
theorem tendsto_kickedLVPreySol_nhdsLT_kick (a b c d T x₀ y₀ : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hT : 0 < T) :
    Tendsto (kickedLVPreySol a b c d T x₀ y₀) (𝓝[<] ((k : ℝ) * T))
      (𝓝 (kickedLVOrbit a b c d T x₀ y₀ k).1) := by
  have hev : kickedLVPreySol a b c d T x₀ y₀ =ᶠ[𝓝[<] ((k : ℝ) * T)]
      fun t : ℝ ↦ x₀ * Real.exp (a * t -
        b * T * ∑ j ∈ Finset.Icc 1 (k - 1), (kickedLVOrbit a b c d T x₀ y₀ j).2) := by
    have hmem : Ioo (((k - 1 : ℕ) : ℝ) * T) ((k : ℝ) * T) ∈ 𝓝[<] ((k : ℝ) * T) := by
      refine Ioo_mem_nhdsLT ?_
      have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
      exact mul_lt_mul_of_pos_right hlt hT
    filter_upwards [hmem] with t ht
    have hk_succ : ((k - 1 + 1 : ℕ) : ℝ) * T = (k : ℝ) * T := by
      congr 1
      exact_mod_cast (by omega : k - 1 + 1 = k)
    exact kickedLVPreySol_eq_of_mem_Ico a b c d T x₀ y₀ hT ⟨ht.1.le, hk_succ ▸ ht.2⟩
  have hcont : ContinuousAt
      (fun t : ℝ ↦ x₀ * Real.exp (a * t -
        b * T * ∑ j ∈ Finset.Icc 1 (k - 1), (kickedLVOrbit a b c d T x₀ y₀ j).2))
      ((k : ℝ) * T) :=
    continuousAt_const.mul
      (Real.continuous_exp.continuousAt.comp
        ((continuousAt_const.mul continuousAt_id).sub continuousAt_const))
  rw [← exp_kickSum_fst_eq a b c d T x₀ y₀ hk]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Left-limit characterization (`\eqref{XYn}`) of the predator trajectory at every kick time $kT$
($k \ge 1$, $T > 0$): $\lim_{t \to (kT)^-} Y(t) = Y_k$. -/
theorem tendsto_kickedLVPredatorSol_nhdsLT_kick (a b c d T x₀ y₀ : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hT : 0 < T) :
    Tendsto (kickedLVPredatorSol a b c d T x₀ y₀) (𝓝[<] ((k : ℝ) * T))
      (𝓝 (kickedLVOrbit a b c d T x₀ y₀ k).2) := by
  have hev : kickedLVPredatorSol a b c d T x₀ y₀ =ᶠ[𝓝[<] ((k : ℝ) * T)]
      fun t : ℝ ↦ y₀ * Real.exp (-c * t +
        d * T * ∑ j ∈ Finset.Icc 1 (k - 1), (kickedLVOrbit a b c d T x₀ y₀ j).1) := by
    have hmem : Ioo (((k - 1 : ℕ) : ℝ) * T) ((k : ℝ) * T) ∈ 𝓝[<] ((k : ℝ) * T) := by
      refine Ioo_mem_nhdsLT ?_
      have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
      exact mul_lt_mul_of_pos_right hlt hT
    filter_upwards [hmem] with t ht
    have hk_succ : ((k - 1 + 1 : ℕ) : ℝ) * T = (k : ℝ) * T := by
      congr 1
      exact_mod_cast (by omega : k - 1 + 1 = k)
    exact kickedLVPredatorSol_eq_of_mem_Ico a b c d T x₀ y₀ hT ⟨ht.1.le, hk_succ ▸ ht.2⟩
  have hcont : ContinuousAt
      (fun t : ℝ ↦ y₀ * Real.exp (-c * t +
        d * T * ∑ j ∈ Finset.Icc 1 (k - 1), (kickedLVOrbit a b c d T x₀ y₀ j).1))
      ((k : ℝ) * T) :=
    continuousAt_const.mul
      (Real.continuous_exp.continuousAt.comp
        ((continuousAt_const.mul continuousAt_id).add continuousAt_const))
  rw [← exp_kickSum_snd_eq a b c d T x₀ y₀ hk]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Integrated Dirac-kicked prey equation (`\eqref{LVE-X-4}`) on every open inter-kick interval
$(nT, (n+1)T)$, integrating the left-limit predator trajectory $Y(\tau - 0)$ against
`kickMeasure T`. -/
theorem log_kickedLVPreySol_eq_integral_kickMeasure {a b c d T x₀ y₀ t : ℝ} {n : ℕ}
    (hT : 0 < T) (hx₀ : 0 < x₀) (ht : t ∈ Ioo ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    Real.log (kickedLVPreySol a b c d T x₀ y₀ t) - Real.log x₀ =
      a * t - b * ∫ τ in Ioo 0 t,
        limUnder (𝓝[<] τ) (kickedLVPredatorSol a b c d T x₀ y₀) ∂(kickMeasure T) := by
  rw [log_kickedLVPreySol_sub_init_of_mem_Ioo hT hx₀ ht,
    integral_Ioo_kickMeasure hT ht.1 ht.2.le]
  have hsum : (∑ k ∈ Finset.Icc 1 n,
      limUnder (𝓝[<] ((k : ℝ) * T)) (kickedLVPredatorSol a b c d T x₀ y₀)) =
      ∑ k ∈ Finset.Icc 1 n, (kickedLVOrbit a b c d T x₀ y₀ k).2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact (tendsto_kickedLVPredatorSol_nhdsLT_kick a b c d T x₀ y₀
      (Finset.mem_Icc.mp hk).1 hT).limUnder_eq
  rw [hsum]
  ring

/-- Integrated Dirac-kicked predator equation (`\eqref{LVE-Y-4}`) on every open inter-kick
interval $(nT, (n+1)T)$, integrating the left-limit prey trajectory $X(\tau - 0)$ against
`kickMeasure T`. -/
theorem log_kickedLVPredatorSol_eq_integral_kickMeasure {a b c d T x₀ y₀ t : ℝ} {n : ℕ}
    (hT : 0 < T) (hy₀ : 0 < y₀) (ht : t ∈ Ioo ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    Real.log (kickedLVPredatorSol a b c d T x₀ y₀ t) - Real.log y₀ =
      -c * t + d * ∫ τ in Ioo 0 t,
        limUnder (𝓝[<] τ) (kickedLVPreySol a b c d T x₀ y₀) ∂(kickMeasure T) := by
  rw [log_kickedLVPredatorSol_sub_init_of_mem_Ioo hT hy₀ ht,
    integral_Ioo_kickMeasure hT ht.1 ht.2.le]
  have hsum : (∑ k ∈ Finset.Icc 1 n,
      limUnder (𝓝[<] ((k : ℝ) * T)) (kickedLVPreySol a b c d T x₀ y₀)) =
      ∑ k ∈ Finset.Icc 1 n, (kickedLVOrbit a b c d T x₀ y₀ k).1 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact (tendsto_kickedLVPreySol_nhdsLT_kick a b c d T x₀ y₀
      (Finset.mem_Icc.mp hk).1 hT).limUnder_eq
  rw [hsum]
  ring

/-- Classical differential equation `\eqref{LVE-X-2}` on every open inter-kick interval
$(nT, (n+1)T)$, where the Dirac kick comb vanishes: $\frac{dX}{dt}(t) = a X(t)$. -/
theorem hasDerivAt_kickedLVPreySol_of_mem_Ioo (a b c d T x₀ y₀ : ℝ) {n : ℕ} {t : ℝ}
    (hT : 0 < T) (ht : t ∈ Ioo ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    HasDerivAt (kickedLVPreySol a b c d T x₀ y₀)
      (a * kickedLVPreySol a b c d T x₀ y₀ t) t := by
  let C := b * T * ∑ k ∈ Finset.Icc 1 n, (kickedLVOrbit a b c d T x₀ y₀ k).2
  have hev : kickedLVPreySol a b c d T x₀ y₀ =ᶠ[𝓝 t] fun s : ℝ ↦ x₀ * Real.exp (a * s - C) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact kickedLVPreySol_eq_of_mem_Ico a b c d T x₀ y₀ hT ⟨hs.1.le, hs.2⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s - C) a t := by
    simpa using ((hasDerivAt_id' t).const_mul a).sub_const C
  have hd : HasDerivAt (fun s : ℝ ↦ x₀ * Real.exp (a * s - C))
      (a * (x₀ * Real.exp (a * t - C))) t := by
    convert (hlin.exp.const_mul x₀) using 1
    ring
  rw [kickedLVPreySol_eq_of_mem_Ico a b c d T x₀ y₀ hT ⟨ht.1.le, ht.2⟩]
  exact hd.congr_of_eventuallyEq hev

/-- Classical differential equation `\eqref{LVE-Y-2}` on every open inter-kick interval
$(nT, (n+1)T)$, where the Dirac kick comb vanishes: $\frac{dY}{dt}(t) = -c Y(t)$. -/
theorem hasDerivAt_kickedLVPredatorSol_of_mem_Ioo (a b c d T x₀ y₀ : ℝ) {n : ℕ} {t : ℝ}
    (hT : 0 < T) (ht : t ∈ Ioo ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    HasDerivAt (kickedLVPredatorSol a b c d T x₀ y₀)
      (-c * kickedLVPredatorSol a b c d T x₀ y₀ t) t := by
  let C := d * T * ∑ k ∈ Finset.Icc 1 n, (kickedLVOrbit a b c d T x₀ y₀ k).1
  have hev : kickedLVPredatorSol a b c d T x₀ y₀ =ᶠ[𝓝 t]
      fun s : ℝ ↦ y₀ * Real.exp (-c * s + C) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact kickedLVPredatorSol_eq_of_mem_Ico a b c d T x₀ y₀ hT ⟨hs.1.le, hs.2⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ -c * s + C) (-c) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-c)).add_const C
  have hd : HasDerivAt (fun s : ℝ ↦ y₀ * Real.exp (-c * s + C))
      (-c * (y₀ * Real.exp (-c * t + C))) t := by
    convert (hlin.exp.const_mul y₀) using 1
    ring
  rw [kickedLVPredatorSol_eq_of_mem_Ico a b c d T x₀ y₀ hT ⟨ht.1.le, ht.2⟩]
  exact hd.congr_of_eventuallyEq hev

/-- Logarithmic prey differential equation `\eqref{LVE-X-3}` on $(nT, (n+1)T)$:
$\frac{d}{dt} \ln X(t) = a$. -/
theorem hasDerivAt_log_kickedLVPreySol_of_mem_Ioo (a b c d T : ℝ) {x₀ y₀ t : ℝ} {n : ℕ}
    (hT : 0 < T) (hx₀ : 0 < x₀) (ht : t ∈ Ioo ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    HasDerivAt (fun s ↦ Real.log (kickedLVPreySol a b c d T x₀ y₀ s)) a t := by
  have hd := (hasDerivAt_kickedLVPreySol_of_mem_Ioo a b c d T x₀ y₀ hT ht).log
    (kickedLVPreySol_pos a b c d T (y₀ := y₀) hx₀ t).ne'
  convert hd using 1
  field_simp [(kickedLVPreySol_pos a b c d T (y₀ := y₀) hx₀ t).ne']

/-- Logarithmic predator differential equation `\eqref{LVE-Y-3}` on $(nT, (n+1)T)$:
$\frac{d}{dt} \ln Y(t) = -c$. -/
theorem hasDerivAt_log_kickedLVPredatorSol_of_mem_Ioo (a b c d T : ℝ) {x₀ y₀ t : ℝ} {n : ℕ}
    (hT : 0 < T) (hy₀ : 0 < y₀) (ht : t ∈ Ioo ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    HasDerivAt (fun s ↦ Real.log (kickedLVPredatorSol a b c d T x₀ y₀ s)) (-c) t := by
  have hd := (hasDerivAt_kickedLVPredatorSol_of_mem_Ioo a b c d T x₀ y₀ hT ht).log
    (kickedLVPredatorSol_pos a b c d T (x₀ := x₀) hy₀ t).ne'
  convert hd using 1
  field_simp [(kickedLVPredatorSol_pos a b c d T (x₀ := x₀) hy₀ t).ne']

/-- Logarithmic jump discontinuity of the prey trajectory at kick time $t = kT$ ($k \ge 1$):
$\ln X(kT) - \ln X(kT^-) = -b T Y_k$. -/
theorem log_kickedLVPreySol_kick_sub_left (a b c d T : ℝ) {x₀ y₀ : ℝ}
    (hx₀ : 0 < x₀) {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T) :
    Real.log (kickedLVPreySol a b c d T x₀ y₀ ((k : ℝ) * T)) -
      Real.log (kickedLVOrbit a b c d T x₀ y₀ k).1 =
    -b * T * (kickedLVOrbit a b c d T x₀ y₀ k).2 := by
  have hmem : (k : ℝ) * T ∈ Ico ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T) := by
    refine ⟨le_rfl, mul_lt_mul_of_pos_right ?_ hT⟩
    exact_mod_cast Nat.lt_succ_self k
  have hkick : Real.log (kickedLVPreySol a b c d T x₀ y₀ ((k : ℝ) * T)) - Real.log x₀ =
      a * ((k : ℝ) * T) - b * T * ∑ j ∈ Finset.Icc 1 k, (kickedLVOrbit a b c d T x₀ y₀ j).2 := by
    rw [kickedLVPreySol_eq_of_mem_Ico a b c d T x₀ y₀ hT hmem,
      Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hleft := log_kickedLVOrbit_fst_sub_init a b c d T (y₀ := y₀) hx₀ hk
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by
    simp only [Finset.mem_Icc]
    omega
  calc
    Real.log (kickedLVPreySol a b c d T x₀ y₀ ((k : ℝ) * T)) -
        Real.log (kickedLVOrbit a b c d T x₀ y₀ k).1
        = (Real.log (kickedLVPreySol a b c d T x₀ y₀ ((k : ℝ) * T)) - Real.log x₀) -
            (Real.log (kickedLVOrbit a b c d T x₀ y₀ k).1 - Real.log x₀) := by ring
    _ = -b * T * (kickedLVOrbit a b c d T x₀ y₀ k).2 := by
          rw [hkick, hleft, hIcc, Finset.sum_insert hnotmem]
          ring

/-- Logarithmic jump discontinuity of the predator trajectory at kick time $t = kT$ ($k \ge 1$):
$\ln Y(kT) - \ln Y(kT^-) = d T X_k$. -/
theorem log_kickedLVPredatorSol_kick_sub_left (a b c d T : ℝ) {x₀ y₀ : ℝ}
    (hy₀ : 0 < y₀) {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T) :
    Real.log (kickedLVPredatorSol a b c d T x₀ y₀ ((k : ℝ) * T)) -
      Real.log (kickedLVOrbit a b c d T x₀ y₀ k).2 =
    d * T * (kickedLVOrbit a b c d T x₀ y₀ k).1 := by
  have hmem : (k : ℝ) * T ∈ Ico ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T) := by
    refine ⟨le_rfl, mul_lt_mul_of_pos_right ?_ hT⟩
    exact_mod_cast Nat.lt_succ_self k
  have hkick : Real.log (kickedLVPredatorSol a b c d T x₀ y₀ ((k : ℝ) * T)) - Real.log y₀ =
      -c * ((k : ℝ) * T) + d * T * ∑ j ∈ Finset.Icc 1 k, (kickedLVOrbit a b c d T x₀ y₀ j).1 := by
    rw [kickedLVPredatorSol_eq_of_mem_Ico a b c d T x₀ y₀ hT hmem,
      Real.log_mul hy₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hleft := log_kickedLVOrbit_snd_sub_init a b c d T (x₀ := x₀) hy₀ hk
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by
    simp only [Finset.mem_Icc]
    omega
  calc
    Real.log (kickedLVPredatorSol a b c d T x₀ y₀ ((k : ℝ) * T)) -
        Real.log (kickedLVOrbit a b c d T x₀ y₀ k).2
        = (Real.log (kickedLVPredatorSol a b c d T x₀ y₀ ((k : ℝ) * T)) - Real.log y₀) -
            (Real.log (kickedLVOrbit a b c d T x₀ y₀ k).2 - Real.log y₀) := by ring
    _ = d * T * (kickedLVOrbit a b c d T x₀ y₀ k).1 := by
          rw [hkick, hleft, hIcc, Finset.sum_insert hnotmem]
          ring

/-! ### Erratum 1: Sign Misprint in `\eqref{LVE-Y-9}` -/

/-- Counterexample to the sign in `\eqref{LVE-Y-9}` (line 286 of `Lotka-Volterra_ArXiV_.tex`),
which prints $Y_{n+1} = Y_n \exp\{-(d X_n - c) T\}$ instead of
$Y_{n+1} = Y_n \exp\{(d X_n - c) T\}$: for positive parameters $a = b = c = d = T = 1$ and
positive state $(X_n, Y_n) = (2, 1)$, the true step update gives $Y_{n+1} = e^1$, whereas the
printed formula gives $e^{-1}$. -/
theorem erratum_lve_y_9_sign_counterexample :
    (kickedLVStep 1 1 1 1 1 (2, 1)).2 ≠ 1 * Real.exp (-((1 * 2 - 1) * 1)) := by
  rw [kickedLVStep_snd]
  intro h
  have hinj := Real.exp_injective (by simpa using h)
  norm_num at hinj

/-- Orbit-level counterexample to `\eqref{LVE-Y-9}` at step $n = 1$ with positive parameters
$a = b = c = d = T = x_0 = y_0 = 1$: $(X_1, Y_1) = (e^1, e^{-1}) \in (0, \infty)^2$, and
$Y_2 = e^{e - 2} \neq e^{-e} = Y_1 \exp(-(d X_1 - c) T)$. -/
theorem erratum_lve_y_9_orbit_counterexample :
    (kickedLVOrbit 1 1 1 1 1 1 1 2).2 ≠
      (kickedLVOrbit 1 1 1 1 1 1 1 1).2 *
        Real.exp (-((1 * (kickedLVOrbit 1 1 1 1 1 1 1 1).1 - 1) * 1)) := by
  simp only [kickedLVOrbit_add_two, Nat.zero_add, kickedLVOrbit_one, kickedLVStep_snd,
    one_mul, mul_one]
  intro h
  have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have heq : Real.exp (-1 + Real.exp 1) = Real.exp (-(Real.exp 1 - 1)) :=
    mul_left_cancel₀ hpos.ne' h
  have hinj := Real.exp_injective heq
  have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  linarith

end Papers.arxiv_2509_18222
