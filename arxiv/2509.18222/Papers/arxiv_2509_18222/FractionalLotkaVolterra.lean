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

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fractional Lotka–Volterra Predator–Prey Model with Periodic Kicks and Power-Law Memory

Formalizes Section 3 (`\section{Lotka-Volterra model with kicks and memory}`) of Vasily E.
Tarasov (`arXiv:2509.18222v1`), deriving the exact continuous-time piecewise solution and the
exact discrete-time maps with power-law fading memory for the kicked predator–prey system with
Caputo fractional derivatives of orders $\alpha, \beta \in (0, 1)$.

## Main declarations

- `Papers.arxiv_2509_18222.fractionalLVLogIncX`,
  `Papers.arxiv_2509_18222.fractionalLVLogIncY`,
  `Papers.arxiv_2509_18222.fractionalLVOrbit`: logarithmic step increments and recursive
  discrete-time orbit $(X_n, Y_n)_{n \ge 0}$ of the fractional Lotka–Volterra map with memory
  (Eqs. (45)–(46)).
- `Papers.arxiv_2509_18222.log_fractionalLVOrbit_fst_sub_init`,
  `Papers.arxiv_2509_18222.log_fractionalLVOrbit_snd_sub_init`,
  `Papers.arxiv_2509_18222.fractionalLVLogIncX_eq_volterraSum_sub`,
  `Papers.arxiv_2509_18222.fractionalLVLogIncY_eq_volterraSum_sub`: cumulative Volterra sum
  representations (Eqs. (41)–(44)) and step-difference equivalence.
- `Papers.arxiv_2509_18222.fractionalLVPreySol`,
  `Papers.arxiv_2509_18222.fractionalLVPredatorSol`: continuous-time exact piecewise
  solutions (Eqs. (36)–(40)), Volterra kick-integral identities
  (Eqs. (34)–(35)), inter-kick Riemann–Liouville fractional derivative
  evaluation (Eqs. (27)–(28)), fractional integral jump across kick
  times, and left-limit convergence at every kick time (Eq. (14)).
- `Papers.arxiv_2509_18222.tendsto_fractionalLVLogIncX_nhdsLT_one`,
  `Papers.arxiv_2509_18222.tendsto_fractionalLVLogIncY_nhdsLT_one`: memoryless limit
  $\alpha, \beta \to 1^-$ recovering the kicked Lotka–Volterra map.
- `Papers.arxiv_2509_18222.erratum_lve_y_3f4_sign_counterexample`,
  `Papers.arxiv_2509_18222.erratum_lve_x_3f7_upper_limit_counterexample`: counterexamples
  witnessing the sign error in Eqs. (40)–(44) and the summation
  upper-limit/sign errors in Eqs. (45)–(46).

## Source correspondence

* `Lotka-Volterra_ArXiV_.tex` (`arXiv:2509.18222v1`):
  - Equations (23)–(24) and Eqs. (27)–(28):
    fractional kicked predator–prey equations (`rlDeriv_log_fractionalLVPreySol_sub_init`,
    `rlDeriv_log_fractionalLVPredatorSol_sub_init`).
  - Equations (34)–(35):
    `log_fractionalLVPreySol_eq_rlIntegral_add_kick`,
    `log_fractionalLVPredatorSol_eq_rlIntegral_add_kick`.
  - Equations (36)–(40): `fractionalLVPreySol`,
    `fractionalLVPredatorSol`, `log_fractionalLVPreySol_sub_init_of_mem_Ioo`,
    `log_fractionalLVPredatorSol_sub_init_of_mem_Ioo`.
  - Equation (14): `tendsto_fractionalLVPreySol_nhdsLT_kick`,
    `tendsto_fractionalLVPredatorSol_nhdsLT_kick`.
  - Equations (41)–(44):
    `log_fractionalLVOrbit_fst_sub_init`, `log_fractionalLVOrbit_snd_sub_init`,
    `log_fractionalLVOrbit_fst_succ_sub_init`, `log_fractionalLVOrbit_snd_succ_sub_init`.
  - Equations (45)–(46): `fractionalLVLogIncX`,
    `fractionalLVLogIncY`, `fractionalLVOrbit`, `log_fractionalLVOrbit_fst_succ_sub`,
    `log_fractionalLVOrbit_snd_succ_sub`, `fractionalLVLogIncX_eq_volterraSum_sub`,
    `fractionalLVLogIncY_eq_volterraSum_sub`.
  - Memoryless limit $\alpha = \beta = 1$ (line 359):
    `tendsto_fractionalLVLogIncX_nhdsLT_one`, `tendsto_fractionalLVLogIncY_nhdsLT_one`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2509_18222

/-! ### Discrete-Time Fractional Lotka–Volterra Map with Memory -/

/-- Logarithmic prey step increment $\ln X_{n+1} - \ln X_n$ at step $n$ in the discrete
fractional Lotka–Volterra map with memory (Eq. (45)), returning
$\frac{a T^\alpha}{\Gamma(\alpha + 1)}$ at $n = 0$ (before the first kick at $t = T$) and
$\frac{a T^\alpha}{\Gamma(\alpha + 1)}\mathcal{V}_{\alpha+1}(n) -
\frac{b T^\alpha}{\Gamma(\alpha)} Y_n -
\frac{b T^\alpha}{\Gamma(\alpha)}\sum_{k=1}^{n-1} Y_k \mathcal{V}_\alpha(n - k)$ for $n \ge 1$. -/
@[nolint defsWithUnderscore]
noncomputable def fractionalLVLogIncX (a b T α : ℝ) (Y : ℕ → ℝ) : ℕ → ℝ
  | 0 => a * T ^ α / Real.Gamma (α + 1)
  | n + 1 =>
      a * T ^ α / Real.Gamma (α + 1) * memoryKernel (α + 1) (n + 1) -
        b * T ^ α / Real.Gamma α * Y (n + 1) -
        b * T ^ α / Real.Gamma α *
          ∑ k ∈ Finset.Icc 1 n, Y k * memoryKernel α (n + 1 - k)

/-- At step $n = 0$, the fractional prey logarithmic increment equals
$\frac{a T^\alpha}{\Gamma(\alpha + 1)}$. -/
@[simp, grind =] theorem fractionalLVLogIncX_zero (a b T α : ℝ) (Y : ℕ → ℝ) :
    fractionalLVLogIncX a b T α Y 0 = a * T ^ α / Real.Gamma (α + 1) := by
  unfold fractionalLVLogIncX; rfl

/-- Unfolding of `fractionalLVLogIncX` at a successor index `n + 1`. -/
theorem fractionalLVLogIncX_succ (a b T α : ℝ) (Y : ℕ → ℝ) (n : ℕ) :
    fractionalLVLogIncX a b T α Y (n + 1) =
      a * T ^ α / Real.Gamma (α + 1) * memoryKernel (α + 1) (n + 1) -
        b * T ^ α / Real.Gamma α * Y (n + 1) -
        b * T ^ α / Real.Gamma α *
          ∑ k ∈ Finset.Icc 1 n, Y k * memoryKernel α (n + 1 - k) := by
  unfold fractionalLVLogIncX; rfl

/-- Formula for `fractionalLVLogIncX` at any positive step index $n \ge 1$. -/
theorem fractionalLVLogIncX_of_pos (a b T α : ℝ) (Y : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    fractionalLVLogIncX a b T α Y n =
      a * T ^ α / Real.Gamma (α + 1) * memoryKernel (α + 1) n -
        b * T ^ α / Real.Gamma α * Y n -
        b * T ^ α / Real.Gamma α *
          ∑ k ∈ Finset.Icc 1 (n - 1), Y k * memoryKernel α (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [fractionalLVLogIncX_succ]
  simp

/-- `fractionalLVLogIncX a b T α Y n` depends on `Y` only at indices $k \in \{1, \dots, n\}$. -/
theorem fractionalLVLogIncX_congr (a b T α : ℝ) {Y₁ Y₂ : ℕ → ℝ} {n : ℕ}
    (hY : ∀ k ∈ Finset.Icc 1 n, Y₁ k = Y₂ k) :
    fractionalLVLogIncX a b T α Y₁ n = fractionalLVLogIncX a b T α Y₂ n := by
  cases n with
  | zero => simp
  | succ m =>
      simp only [fractionalLVLogIncX_succ]
      have hm1 : Y₁ (m + 1) = Y₂ (m + 1) :=
        hY (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hsum : (∑ k ∈ Finset.Icc 1 m, Y₁ k * memoryKernel α (m + 1 - k)) =
          ∑ k ∈ Finset.Icc 1 m, Y₂ k * memoryKernel α (m + 1 - k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [hY k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)]
      rw [hm1, hsum]

/-- Logarithmic predator step increment $\ln Y_{n+1} - \ln Y_n$ at step $n$ in the discrete
fractional Lotka–Volterra map with memory (Eq. (46)), returning
$-\frac{c T^\beta}{\Gamma(\beta + 1)}$ at $n = 0$ and
$-\frac{c T^\beta}{\Gamma(\beta + 1)}\mathcal{V}_{\beta+1}(n) +
\frac{d T^\beta}{\Gamma(\beta)} X_n +
\frac{d T^\beta}{\Gamma(\beta)}\sum_{k=1}^{n-1} X_k \mathcal{V}_\beta(n - k)$ for $n \ge 1$. -/
@[nolint defsWithUnderscore]
noncomputable def fractionalLVLogIncY (c d T β : ℝ) (X : ℕ → ℝ) : ℕ → ℝ
  | 0 => -c * T ^ β / Real.Gamma (β + 1)
  | n + 1 =>
      -c * T ^ β / Real.Gamma (β + 1) * memoryKernel (β + 1) (n + 1) +
        d * T ^ β / Real.Gamma β * X (n + 1) +
        d * T ^ β / Real.Gamma β *
          ∑ k ∈ Finset.Icc 1 n, X k * memoryKernel β (n + 1 - k)

/-- At step $n = 0$, the fractional predator logarithmic increment equals
$-\frac{c T^\beta}{\Gamma(\beta + 1)}$. -/
@[simp, grind =] theorem fractionalLVLogIncY_zero (c d T β : ℝ) (X : ℕ → ℝ) :
    fractionalLVLogIncY c d T β X 0 = -c * T ^ β / Real.Gamma (β + 1) := by
  unfold fractionalLVLogIncY; rfl

/-- Unfolding of `fractionalLVLogIncY` at a successor index `n + 1`. -/
theorem fractionalLVLogIncY_succ (c d T β : ℝ) (X : ℕ → ℝ) (n : ℕ) :
    fractionalLVLogIncY c d T β X (n + 1) =
      -c * T ^ β / Real.Gamma (β + 1) * memoryKernel (β + 1) (n + 1) +
        d * T ^ β / Real.Gamma β * X (n + 1) +
        d * T ^ β / Real.Gamma β *
          ∑ k ∈ Finset.Icc 1 n, X k * memoryKernel β (n + 1 - k) := by
  unfold fractionalLVLogIncY; rfl

/-- Formula for `fractionalLVLogIncY` at any positive step index $n \ge 1$. -/
theorem fractionalLVLogIncY_of_pos (c d T β : ℝ) (X : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    fractionalLVLogIncY c d T β X n =
      -c * T ^ β / Real.Gamma (β + 1) * memoryKernel (β + 1) n +
        d * T ^ β / Real.Gamma β * X n +
        d * T ^ β / Real.Gamma β *
          ∑ k ∈ Finset.Icc 1 (n - 1), X k * memoryKernel β (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [fractionalLVLogIncY_succ]
  simp

/-- `fractionalLVLogIncY c d T β X n` depends on `X` only at indices $k \in \{1, \dots, n\}$. -/
theorem fractionalLVLogIncY_congr (c d T β : ℝ) {X₁ X₂ : ℕ → ℝ} {n : ℕ}
    (hX : ∀ k ∈ Finset.Icc 1 n, X₁ k = X₂ k) :
    fractionalLVLogIncY c d T β X₁ n = fractionalLVLogIncY c d T β X₂ n := by
  cases n with
  | zero => simp
  | succ m =>
      simp only [fractionalLVLogIncY_succ]
      have hm1 : X₁ (m + 1) = X₂ (m + 1) :=
        hX (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hsum : (∑ k ∈ Finset.Icc 1 m, X₁ k * memoryKernel β (m + 1 - k)) =
          ∑ k ∈ Finset.Icc 1 m, X₂ k * memoryKernel β (m + 1 - k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [hX k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)]
      rw [hm1, hsum]

private noncomputable def fractionalLVPrefix (a b c d T α β x₀ y₀ : ℝ) : ℕ → ℕ → ℝ × ℝ
  | 0 => fun _ ↦ (x₀, y₀)
  | n + 1 =>
      let hist := fractionalLVPrefix a b c d T α β x₀ y₀ n
      let prev := hist n
      let X := fun k ↦ (hist k).1
      let Y := fun k ↦ (hist k).2
      let next :=
        (prev.1 * Real.exp (fractionalLVLogIncX a b T α Y n),
         prev.2 * Real.exp (fractionalLVLogIncY c d T β X n))
      fun k ↦ if k ≤ n then hist k else next

private theorem fractionalLVPrefix_of_le (a b c d T α β x₀ y₀ : ℝ) {k n m : ℕ}
    (hkn : k ≤ n) (hnm : n ≤ m) :
    fractionalLVPrefix a b c d T α β x₀ y₀ m k =
      fractionalLVPrefix a b c d T α β x₀ y₀ n k := by
  induction hnm with
  | refl => rfl
  | @step m hnm ih =>
      simp only [fractionalLVPrefix, Nat.le_trans hkn hnm, ↓reduceIte, ih]

/-- Recursive discrete-time orbit $(X_n, Y_n)_{n \ge 0}$ generated by the fractional
Lotka–Volterra map with periodic kicks of period $T$, memory orders $\alpha, \beta$, rates
$(a, b, c, d)$, and initial state $(x_0, y_0)$. -/
@[nolint defsWithUnderscore]
noncomputable def fractionalLVOrbit (a b c d T α β x₀ y₀ : ℝ) (n : ℕ) : ℝ × ℝ :=
  fractionalLVPrefix a b c d T α β x₀ y₀ n n

/-- Initial state $(X_0, Y_0) = (x_0, y_0)$ of `fractionalLVOrbit`. -/
@[simp, grind =] theorem fractionalLVOrbit_zero (a b c d T α β x₀ y₀ : ℝ) :
    fractionalLVOrbit a b c d T α β x₀ y₀ 0 = (x₀, y₀) := by
  unfold fractionalLVOrbit fractionalLVPrefix; rfl

/-- One-step recurrence for `fractionalLVOrbit` at index `n + 1`. -/
@[simp] theorem fractionalLVOrbit_succ (a b c d T α β x₀ y₀ : ℝ) (n : ℕ) :
    fractionalLVOrbit a b c d T α β x₀ y₀ (n + 1) =
      let prev := fractionalLVOrbit a b c d T α β x₀ y₀ n
      let X := fun k ↦ (fractionalLVOrbit a b c d T α β x₀ y₀ k).1
      let Y := fun k ↦ (fractionalLVOrbit a b c d T α β x₀ y₀ k).2
      (prev.1 * Real.exp (fractionalLVLogIncX a b T α Y n),
       prev.2 * Real.exp (fractionalLVLogIncY c d T β X n)) := by
  unfold fractionalLVOrbit
  simp only [fractionalLVPrefix, Nat.not_le.mpr (Nat.lt_succ_self n), ↓reduceIte]
  have hY : fractionalLVLogIncX a b T α
      (fun k ↦ (fractionalLVPrefix a b c d T α β x₀ y₀ n k).2) n =
      fractionalLVLogIncX a b T α
        (fun k ↦ (fractionalLVPrefix a b c d T α β x₀ y₀ k k).2) n := by
    refine fractionalLVLogIncX_congr a b T α fun k hk ↦ ?_
    rw [fractionalLVPrefix_of_le a b c d T α β x₀ y₀ le_rfl (Finset.mem_Icc.mp hk).2]
  have hX : fractionalLVLogIncY c d T β
      (fun k ↦ (fractionalLVPrefix a b c d T α β x₀ y₀ n k).1) n =
      fractionalLVLogIncY c d T β
        (fun k ↦ (fractionalLVPrefix a b c d T α β x₀ y₀ k k).1) n := by
    refine fractionalLVLogIncY_congr c d T β fun k hk ↦ ?_
    rw [fractionalLVPrefix_of_le a b c d T α β x₀ y₀ le_rfl (Finset.mem_Icc.mp hk).2]
  rw [hY, hX]

/-- Strict positivity of every prey iterate $X_n$ when $x_0 > 0$. -/
theorem fractionalLVOrbit_fst_pos {a b c d T α β x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (n : ℕ) :
    0 < (fractionalLVOrbit a b c d T α β x₀ y₀ n).1 := by
  induction n with
  | zero => simpa using hx₀
  | succ n ih =>
      rw [fractionalLVOrbit_succ]
      exact mul_pos ih (Real.exp_pos _)

/-- Strict positivity of every predator iterate $Y_n$ when $y_0 > 0$. -/
theorem fractionalLVOrbit_snd_pos {a b c d T α β x₀ y₀ : ℝ} (hy₀ : 0 < y₀) (n : ℕ) :
    0 < (fractionalLVOrbit a b c d T α β x₀ y₀ n).2 := by
  induction n with
  | zero => simpa using hy₀
  | succ n ih =>
      rw [fractionalLVOrbit_succ]
      exact mul_pos ih (Real.exp_pos _)

/-- Exact logarithmic prey step equation (Eq. (45)):
$\ln X_{n+1} - \ln X_n = \mathrm{fractionalLVLogIncX}(Y)_n$. -/
theorem log_fractionalLVOrbit_fst_succ_sub {a b c d T α β x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (n : ℕ) :
    Real.log (fractionalLVOrbit a b c d T α β x₀ y₀ (n + 1)).1 -
      Real.log (fractionalLVOrbit a b c d T α β x₀ y₀ n).1 =
    fractionalLVLogIncX a b T α
      (fun k ↦ (fractionalLVOrbit a b c d T α β x₀ y₀ k).2) n := by
  have hpos := fractionalLVOrbit_fst_pos (a := a) (b := b) (c := c) (d := d)
    (T := T) (α := α) (β := β) (y₀ := y₀) hx₀ n
  rw [fractionalLVOrbit_succ, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Exact logarithmic predator step equation (Eq. (46)):
$\ln Y_{n+1} - \ln Y_n = \mathrm{fractionalLVLogIncY}(X)_n$. -/
theorem log_fractionalLVOrbit_snd_succ_sub {a b c d T α β x₀ y₀ : ℝ} (hy₀ : 0 < y₀) (n : ℕ) :
    Real.log (fractionalLVOrbit a b c d T α β x₀ y₀ (n + 1)).2 -
      Real.log (fractionalLVOrbit a b c d T α β x₀ y₀ n).2 =
    fractionalLVLogIncY c d T β
      (fun k ↦ (fractionalLVOrbit a b c d T α β x₀ y₀ k).1) n := by
  have hpos := fractionalLVOrbit_snd_pos (a := a) (b := b) (c := c) (d := d)
    (T := T) (α := α) (β := β) (x₀ := x₀) hy₀ n
  rw [fractionalLVOrbit_succ, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-! ### Cumulative Volterra Sum Equations (Eqs. (41)–(44)) -/

/-- Cumulative discrete Volterra equation (Eq. (43)) for the prey iterates at every
index $n \ge 1$:
$$\ln X_n - \ln X_0 = \frac{a T^\alpha}{\Gamma(\alpha + 1)} n^\alpha -
\frac{b T^\alpha}{\Gamma(\alpha)} \sum_{k=1}^{n-1} Y_k (n - k)^{\alpha - 1}.$$ -/
theorem log_fractionalLVOrbit_fst_sub_init {a b c d T α β x₀ y₀ : ℝ} (hx₀ : 0 < x₀)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.log (fractionalLVOrbit a b c d T α β x₀ y₀ n).1 - Real.log x₀ =
      a * T ^ α / Real.Gamma (α + 1) * (n : ℝ) ^ α -
        b * T ^ α / Real.Gamma α *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            (fractionalLVOrbit a b c d T α β x₀ y₀ k).2 * ((n - k : ℝ) ^ (α - 1)) := by
  let Y := fun k ↦ (fractionalLVOrbit a b c d T α β x₀ y₀ k).2
  induction n, hn using Nat.le_induction with
  | base =>
      have h1 : Real.log (fractionalLVOrbit a b c d T α β x₀ y₀ 1).1 - Real.log x₀ =
          a * T ^ α / Real.Gamma (α + 1) := by
        simpa using log_fractionalLVOrbit_fst_succ_sub (a := a) (b := b) (c := c) (d := d)
          (T := T) (α := α) (β := β) (y₀ := y₀) hx₀ 0
      rw [h1]
      simp
  | succ m hm ih =>
      have hstep := log_fractionalLVOrbit_fst_succ_sub (a := a) (b := b) (c := c) (d := d)
        (T := T) (α := α) (β := β) (y₀ := y₀) hx₀ m
      have hsplit : Real.log (fractionalLVOrbit a b c d T α β x₀ y₀ (m + 1)).1 - Real.log x₀ =
          fractionalLVLogIncX a b T α Y m +
            (Real.log (fractionalLVOrbit a b c d T α β x₀ y₀ m).1 - Real.log x₀) := by
        linarith
      rw [hsplit, ih, fractionalLVLogIncX_of_pos a b T α Y hm, memoryKernel_add_one]
      have hvol := volterraSum_succ_sub α Y hm
      have hsum_eq : (∑ k ∈ Finset.Icc 1 m, Y k * ((m + 1 - k : ℝ) ^ (α - 1))) =
          Y m + (∑ k ∈ Finset.Icc 1 (m - 1), Y k * memoryKernel α (m - k)) +
            ∑ k ∈ Finset.Icc 1 (m - 1), Y k * ((m - k : ℝ) ^ (α - 1)) := by
        linarith
      have hcast_sum : (∑ k ∈ Finset.Icc 1 (m + 1 - 1),
            Y k * (((m + 1 : ℕ) : ℝ) - k) ^ (α - 1)) =
          ∑ k ∈ Finset.Icc 1 m, Y k * ((m + 1 - k : ℝ) ^ (α - 1)) := by
        rw [Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; ring
      rw [hcast_sum, hsum_eq]
      push_cast
      ring

/-- Successor form (Eq. (41)) of the cumulative discrete Volterra equation for
$\ln X_{n+1} - \ln X_0$. -/
theorem log_fractionalLVOrbit_fst_succ_sub_init {a b c d T α β x₀ y₀ : ℝ} (hx₀ : 0 < x₀)
    (n : ℕ) :
    Real.log (fractionalLVOrbit a b c d T α β x₀ y₀ (n + 1)).1 - Real.log x₀ =
      a * T ^ α / Real.Gamma (α + 1) * ((n + 1 : ℕ) : ℝ) ^ α -
        b * T ^ α / Real.Gamma α *
          ∑ k ∈ Finset.Icc 1 n,
            (fractionalLVOrbit a b c d T α β x₀ y₀ k).2 * ((n + 1 - k : ℝ) ^ (α - 1)) := by
  simpa using log_fractionalLVOrbit_fst_sub_init (a := a) (b := b) (c := c) (d := d)
    (T := T) (α := α) (β := β) (y₀ := y₀) hx₀ (Nat.succ_le_succ (Nat.zero_le n))

/-- Cumulative discrete Volterra equation (Eq. (44)) for the predator iterates at every
index $n \ge 1$:
$$\ln Y_n - \ln Y_0 = -\frac{c T^\beta}{\Gamma(\beta + 1)} n^\beta +
\frac{d T^\beta}{\Gamma(\beta)} \sum_{k=1}^{n-1} X_k (n - k)^{\beta - 1}.$$ -/
theorem log_fractionalLVOrbit_snd_sub_init {a b c d T α β x₀ y₀ : ℝ} (hy₀ : 0 < y₀)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.log (fractionalLVOrbit a b c d T α β x₀ y₀ n).2 - Real.log y₀ =
      -c * T ^ β / Real.Gamma (β + 1) * (n : ℝ) ^ β +
        d * T ^ β / Real.Gamma β *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            (fractionalLVOrbit a b c d T α β x₀ y₀ k).1 * ((n - k : ℝ) ^ (β - 1)) := by
  let X := fun k ↦ (fractionalLVOrbit a b c d T α β x₀ y₀ k).1
  induction n, hn using Nat.le_induction with
  | base =>
      have h1 : Real.log (fractionalLVOrbit a b c d T α β x₀ y₀ 1).2 - Real.log y₀ =
          -c * T ^ β / Real.Gamma (β + 1) := by
        simpa using log_fractionalLVOrbit_snd_succ_sub (a := a) (b := b) (c := c) (d := d)
          (T := T) (α := α) (β := β) (x₀ := x₀) hy₀ 0
      rw [h1]
      simp
  | succ m hm ih =>
      have hstep := log_fractionalLVOrbit_snd_succ_sub (a := a) (b := b) (c := c) (d := d)
        (T := T) (α := α) (β := β) (x₀ := x₀) hy₀ m
      have hsplit : Real.log (fractionalLVOrbit a b c d T α β x₀ y₀ (m + 1)).2 - Real.log y₀ =
          fractionalLVLogIncY c d T β X m +
            (Real.log (fractionalLVOrbit a b c d T α β x₀ y₀ m).2 - Real.log y₀) := by
        linarith
      rw [hsplit, ih, fractionalLVLogIncY_of_pos c d T β X hm, memoryKernel_add_one]
      have hvol := volterraSum_succ_sub β X hm
      have hsum_eq : (∑ k ∈ Finset.Icc 1 m, X k * ((m + 1 - k : ℝ) ^ (β - 1))) =
          X m + (∑ k ∈ Finset.Icc 1 (m - 1), X k * memoryKernel β (m - k)) +
            ∑ k ∈ Finset.Icc 1 (m - 1), X k * ((m - k : ℝ) ^ (β - 1)) := by
        linarith
      have hcast_sum : (∑ k ∈ Finset.Icc 1 (m + 1 - 1),
            X k * (((m + 1 : ℕ) : ℝ) - k) ^ (β - 1)) =
          ∑ k ∈ Finset.Icc 1 m, X k * ((m + 1 - k : ℝ) ^ (β - 1)) := by
        rw [Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; ring
      rw [hcast_sum, hsum_eq]
      push_cast
      ring

/-- Successor form (Eq. (42)) of the cumulative discrete Volterra equation for
$\ln Y_{n+1} - \ln Y_0$. -/
theorem log_fractionalLVOrbit_snd_succ_sub_init {a b c d T α β x₀ y₀ : ℝ} (hy₀ : 0 < y₀)
    (n : ℕ) :
    Real.log (fractionalLVOrbit a b c d T α β x₀ y₀ (n + 1)).2 - Real.log y₀ =
      -c * T ^ β / Real.Gamma (β + 1) * ((n + 1 : ℕ) : ℝ) ^ β +
        d * T ^ β / Real.Gamma β *
          ∑ k ∈ Finset.Icc 1 n,
            (fractionalLVOrbit a b c d T α β x₀ y₀ k).1 * ((n + 1 - k : ℝ) ^ (β - 1)) := by
  simpa using log_fractionalLVOrbit_snd_sub_init (a := a) (b := b) (c := c) (d := d)
    (T := T) (α := α) (β := β) (x₀ := x₀) hy₀ (Nat.succ_le_succ (Nat.zero_le n))

/-- Step-difference derivation (Eqs. (41)–(43) $\Rightarrow$
Eq. (45)): for any history $Y : \mathbb{N} \to \mathbb{R}$ and $n \ge 1$, subtracting
the step-$n$ cumulative Volterra sum from the step-$(n+1)$ cumulative Volterra sum yields
`fractionalLVLogIncX a b T α Y n`. -/
theorem fractionalLVLogIncX_eq_volterraSum_sub (a b T α : ℝ) (Y : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (a * T ^ α / Real.Gamma (α + 1) * ((n + 1 : ℕ) : ℝ) ^ α -
      b * T ^ α / Real.Gamma α *
        ∑ k ∈ Finset.Icc 1 n, Y k * ((n + 1 - k : ℝ) ^ (α - 1))) -
    (a * T ^ α / Real.Gamma (α + 1) * (n : ℝ) ^ α -
      b * T ^ α / Real.Gamma α *
        ∑ k ∈ Finset.Icc 1 (n - 1), Y k * ((n - k : ℝ) ^ (α - 1))) =
    fractionalLVLogIncX a b T α Y n := by
  rw [fractionalLVLogIncX_of_pos a b T α Y hn, memoryKernel_add_one]
  have hvol := volterraSum_succ_sub α Y hn
  have hsum_eq : (∑ k ∈ Finset.Icc 1 n, Y k * ((n + 1 - k : ℝ) ^ (α - 1))) =
      Y n + (∑ k ∈ Finset.Icc 1 (n - 1), Y k * memoryKernel α (n - k)) +
        ∑ k ∈ Finset.Icc 1 (n - 1), Y k * ((n - k : ℝ) ^ (α - 1)) := by
    linarith
  rw [hsum_eq]
  push_cast
  ring

/-- Step-difference derivation (Eqs. (42)–(44) $\Rightarrow$
Eq. (46)): for any history $X : \mathbb{N} \to \mathbb{R}$ and $n \ge 1$, subtracting
the step-$n$ cumulative Volterra sum from the step-$(n+1)$ cumulative Volterra sum yields
`fractionalLVLogIncY c d T β X n`. -/
theorem fractionalLVLogIncY_eq_volterraSum_sub (c d T β : ℝ) (X : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (-c * T ^ β / Real.Gamma (β + 1) * ((n + 1 : ℕ) : ℝ) ^ β +
      d * T ^ β / Real.Gamma β *
        ∑ k ∈ Finset.Icc 1 n, X k * ((n + 1 - k : ℝ) ^ (β - 1))) -
    (-c * T ^ β / Real.Gamma (β + 1) * (n : ℝ) ^ β +
      d * T ^ β / Real.Gamma β *
        ∑ k ∈ Finset.Icc 1 (n - 1), X k * ((n - k : ℝ) ^ (β - 1))) =
    fractionalLVLogIncY c d T β X n := by
  rw [fractionalLVLogIncY_of_pos c d T β X hn, memoryKernel_add_one]
  have hvol := volterraSum_succ_sub β X hn
  have hsum_eq : (∑ k ∈ Finset.Icc 1 n, X k * ((n + 1 - k : ℝ) ^ (β - 1))) =
      X n + (∑ k ∈ Finset.Icc 1 (n - 1), X k * memoryKernel β (n - k)) +
        ∑ k ∈ Finset.Icc 1 (n - 1), X k * ((n - k : ℝ) ^ (β - 1)) := by
    linarith
  rw [hsum_eq]
  push_cast
  ring

/-! ### Continuous-Time Exact Piecewise Solutions (Eqs. (34)–(40)) -/

private lemma floor_div_eq_of_mem_Ico {T t : ℝ} {n : ℕ} (hT : 0 < T)
    (ht₁ : (n : ℝ) * T ≤ t) (ht₂ : t < ((n + 1 : ℕ) : ℝ) * T) :
    Nat.floor (t / T) = n := by
  push_cast at ht₂
  rw [Nat.floor_eq_iff (div_nonneg (le_trans (mul_nonneg (Nat.cast_nonneg n) hT.le) ht₁) hT.le)]
  exact ⟨(le_div_iff₀ hT).mpr ht₁, (div_lt_iff₀ hT).mpr ht₂⟩

private lemma floor_div_eq_of_mem_Ioo {T t : ℝ} {n : ℕ} (hT : 0 < T)
    (ht₁ : (n : ℝ) * T < t) (ht₂ : t < ((n + 1 : ℕ) : ℝ) * T) :
    Nat.floor (t / T) = n :=
  floor_div_eq_of_mem_Ico hT ht₁.le ht₂

private lemma impulseSum_floor_eq_of_lt {T α t : ℝ} {n : ℕ} (w : ℕ → ℝ)
    (hT : 0 < T) (ht₀ : 0 ≤ t) (ht₂ : t < ((n + 1 : ℕ) : ℝ) * T) :
    (∑ k ∈ Finset.Icc 1 (Nat.floor (t / T)), w k * shiftedImpulseKernel k T α t) =
      ∑ k ∈ Finset.Icc 1 n, w k * shiftedImpulseKernel k T α t := by
  have hm_le : Nat.floor (t / T) ≤ n := by
    rw [← Nat.lt_succ_iff]
    exact (Nat.floor_lt (div_nonneg ht₀ hT.le)).mpr ((div_lt_iff₀ hT).mpr ht₂)
  have hsub : Finset.Icc 1 (Nat.floor (t / T)) ⊆ Finset.Icc 1 n := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  rw [Finset.sum_subset hsub]
  intro k hk hnot
  simp only [Finset.mem_Icc] at hk hnot
  have hmk : Nat.floor (t / T) + 1 ≤ k := by omega
  have hlt_floor : t / T < ((Nat.floor (t / T) + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one (t / T)
  have hlt_k : t / T < (k : ℝ) := by
    have hle : ((Nat.floor (t / T) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
    exact hlt_floor.trans_le hle
  have htk : t < (k : ℝ) * T := (div_lt_iff₀ hT).mp hlt_k
  rw [shiftedImpulseKernel_of_lt htk, mul_zero]

/-- Continuous-time exact prey trajectory $X(t)$ (Eq. (39)):
$$X(t) = x_0 \exp\!\left(\frac{a}{\Gamma(\alpha + 1)} t^\alpha -
\frac{b T}{\Gamma(\alpha)} \sum_{k=1}^{\lfloor t/T \rfloor}
Y_k (t - kT)^{\alpha - 1} \theta(t - kT)\right).$$ -/
@[nolint defsWithUnderscore]
noncomputable def fractionalLVPreySol (a b c d T α β x₀ y₀ t : ℝ) : ℝ :=
  let Y := fun k ↦ (fractionalLVOrbit a b c d T α β x₀ y₀ k).2
  x₀ * Real.exp
    (a * t ^ α / Real.Gamma (α + 1) -
      (b * T / Real.Gamma α) *
        ∑ k ∈ Finset.Icc 1 (Nat.floor (t / T)), Y k * shiftedImpulseKernel k T α t)

/-- Continuous-time exact predator trajectory $Y(t)$ (Eq. (40)):
$$Y(t) = y_0 \exp\!\left(-\frac{c}{\Gamma(\beta + 1)} t^\beta +
\frac{d T}{\Gamma(\beta)} \sum_{k=1}^{\lfloor t/T \rfloor}
X_k (t - kT)^{\beta - 1} \theta(t - kT)\right).$$ -/
@[nolint defsWithUnderscore]
noncomputable def fractionalLVPredatorSol (a b c d T α β x₀ y₀ t : ℝ) : ℝ :=
  let X := fun k ↦ (fractionalLVOrbit a b c d T α β x₀ y₀ k).1
  y₀ * Real.exp
    (-c * t ^ β / Real.Gamma (β + 1) +
      (d * T / Real.Gamma β) *
        ∑ k ∈ Finset.Icc 1 (Nat.floor (t / T)), X k * shiftedImpulseKernel k T β t)

/-- Strict positivity of `fractionalLVPreySol` at all times $t \in \mathbb{R}$ when $x_0 > 0$. -/
theorem fractionalLVPreySol_pos {a b c d T α β x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (t : ℝ) :
    0 < fractionalLVPreySol a b c d T α β x₀ y₀ t :=
  mul_pos hx₀ (Real.exp_pos _)

/-- Strict positivity of `fractionalLVPredatorSol` at all times $t \in \mathbb{R}$ when
$y_0 > 0$. -/
theorem fractionalLVPredatorSol_pos {a b c d T α β x₀ y₀ : ℝ} (hy₀ : 0 < y₀) (t : ℝ) :
    0 < fractionalLVPredatorSol a b c d T α β x₀ y₀ t :=
  mul_pos hy₀ (Real.exp_pos _)

/-- Initial condition $X(0) = x_0$ for $\alpha > 0$. -/
@[simp] theorem fractionalLVPreySol_zero (a b c d T β x₀ y₀ : ℝ) {α : ℝ} (hα : 0 < α) :
    fractionalLVPreySol a b c d T α β x₀ y₀ 0 = x₀ := by
  simp [fractionalLVPreySol, Real.zero_rpow hα.ne']

/-- Initial condition $Y(0) = y_0$ for $\beta > 0$. -/
@[simp] theorem fractionalLVPredatorSol_zero (a b c d T α x₀ y₀ : ℝ) {β : ℝ} (hβ : 0 < β) :
    fractionalLVPredatorSol a b c d T α β x₀ y₀ 0 = y₀ := by
  simp [fractionalLVPredatorSol, Real.zero_rpow hβ.ne']

/-- Exact inter-kick logarithmic prey solution (Eq. (39)) for $t \in (nT, (n+1)T)$:
$$\ln X(t) - \ln X(0) = \frac{a}{\Gamma(\alpha + 1)} t^\alpha -
\frac{b T}{\Gamma(\alpha)} \sum_{k=1}^n Y_k (t - kT)^{\alpha - 1}.$$ -/
theorem log_fractionalLVPreySol_sub_init_of_mem_Ioo {a b c d T α β x₀ y₀ t : ℝ} {n : ℕ}
    (hx₀ : 0 < x₀) (hT : 0 < T) (ht₁ : (n : ℝ) * T < t) (ht₂ : t < ((n + 1 : ℕ) : ℝ) * T) :
    Real.log (fractionalLVPreySol a b c d T α β x₀ y₀ t) - Real.log x₀ =
      a * t ^ α / Real.Gamma (α + 1) -
        (b * T / Real.Gamma α) *
          ∑ k ∈ Finset.Icc 1 n,
            (fractionalLVOrbit a b c d T α β x₀ y₀ k).2 * (t - (k : ℝ) * T) ^ (α - 1) := by
  unfold fractionalLVPreySol
  rw [Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp,
    floor_div_eq_of_mem_Ioo hT ht₁ ht₂]
  have hsum : (∑ k ∈ Finset.Icc 1 n,
        (fractionalLVOrbit a b c d T α β x₀ y₀ k).2 * shiftedImpulseKernel k T α t) =
      ∑ k ∈ Finset.Icc 1 n,
        (fractionalLVOrbit a b c d T α β x₀ y₀ k).2 * (t - (k : ℝ) * T) ^ (α - 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hkt : (k : ℝ) * T < t := by
      have hle : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
      exact (mul_le_mul_of_nonneg_right hle hT.le).trans_lt ht₁
    rw [shiftedImpulseKernel_of_gt hkt]
  rw [hsum]
  ring

/-- Exact inter-kick logarithmic predator solution (Eq. (40)) for $t \in (nT, (n+1)T)$:
$$\ln Y(t) - \ln Y(0) = -\frac{c}{\Gamma(\beta + 1)} t^\beta +
\frac{d T}{\Gamma(\beta)} \sum_{k=1}^n X_k (t - kT)^{\beta - 1}.$$ -/
theorem log_fractionalLVPredatorSol_sub_init_of_mem_Ioo {a b c d T α β x₀ y₀ t : ℝ} {n : ℕ}
    (hy₀ : 0 < y₀) (hT : 0 < T) (ht₁ : (n : ℝ) * T < t) (ht₂ : t < ((n + 1 : ℕ) : ℝ) * T) :
    Real.log (fractionalLVPredatorSol a b c d T α β x₀ y₀ t) - Real.log y₀ =
      -c * t ^ β / Real.Gamma (β + 1) +
        (d * T / Real.Gamma β) *
          ∑ k ∈ Finset.Icc 1 n,
            (fractionalLVOrbit a b c d T α β x₀ y₀ k).1 * (t - (k : ℝ) * T) ^ (β - 1) := by
  unfold fractionalLVPredatorSol
  rw [Real.log_mul hy₀.ne' (Real.exp_pos _).ne', Real.log_exp,
    floor_div_eq_of_mem_Ioo hT ht₁ ht₂]
  have hsum : (∑ k ∈ Finset.Icc 1 n,
        (fractionalLVOrbit a b c d T α β x₀ y₀ k).1 * shiftedImpulseKernel k T β t) =
      ∑ k ∈ Finset.Icc 1 n,
        (fractionalLVOrbit a b c d T α β x₀ y₀ k).1 * (t - (k : ℝ) * T) ^ (β - 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hkt : (k : ℝ) * T < t := by
      have hle : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
      exact (mul_le_mul_of_nonneg_right hle hT.le).trans_lt ht₁
    rw [shiftedImpulseKernel_of_gt hkt]
  rw [hsum]
  ring

private lemma Ioo_kick_mem_nhdsLT {k : ℕ} {T : ℝ} (hk : 1 ≤ k) (hT : 0 < T) :
    Ioo (((k - 1 : ℕ) : ℝ) * T) ((k : ℝ) * T) ∈ 𝓝[<] ((k : ℝ) * T) := by
  refine Ioo_mem_nhdsLT ?_
  have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
  exact mul_lt_mul_of_pos_right hlt hT

private lemma fractionalLVOrbit_fst_eq_mul_exp (a b c d T α β x₀ y₀ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    (fractionalLVOrbit a b c d T α β x₀ y₀ n).1 =
      x₀ * Real.exp (a * T ^ α / Real.Gamma (α + 1) * (n : ℝ) ^ α -
        b * T ^ α / Real.Gamma α *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            (fractionalLVOrbit a b c d T α β x₀ y₀ k).2 * ((n - k : ℝ) ^ (α - 1))) := by
  let Y := fun k ↦ (fractionalLVOrbit a b c d T α β x₀ y₀ k).2
  induction n, hn using Nat.le_induction with
  | base =>
      simp [fractionalLVOrbit_succ]
  | succ m hm ih =>
      rw [fractionalLVOrbit_succ]
      dsimp only
      rw [ih, mul_assoc, ← Real.exp_add]
      congr 2
      rw [fractionalLVLogIncX_of_pos a b T α Y hm, memoryKernel_add_one]
      have hvol := volterraSum_succ_sub α Y hm
      have hsum_eq : (∑ k ∈ Finset.Icc 1 m, Y k * ((m + 1 - k : ℝ) ^ (α - 1))) =
          Y m + (∑ k ∈ Finset.Icc 1 (m - 1), Y k * memoryKernel α (m - k)) +
            ∑ k ∈ Finset.Icc 1 (m - 1), Y k * ((m - k : ℝ) ^ (α - 1)) := by
        linarith
      have hcast_sum : (∑ k ∈ Finset.Icc 1 (m + 1 - 1),
            Y k * (((m + 1 : ℕ) : ℝ) - k) ^ (α - 1)) =
          ∑ k ∈ Finset.Icc 1 m, Y k * ((m + 1 - k : ℝ) ^ (α - 1)) := by
        rw [Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; ring
      rw [hcast_sum, hsum_eq]
      push_cast
      ring

private lemma fractionalLVOrbit_snd_eq_mul_exp (a b c d T α β x₀ y₀ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    (fractionalLVOrbit a b c d T α β x₀ y₀ n).2 =
      y₀ * Real.exp (-c * T ^ β / Real.Gamma (β + 1) * (n : ℝ) ^ β +
        d * T ^ β / Real.Gamma β *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            (fractionalLVOrbit a b c d T α β x₀ y₀ k).1 * ((n - k : ℝ) ^ (β - 1))) := by
  let X := fun k ↦ (fractionalLVOrbit a b c d T α β x₀ y₀ k).1
  induction n, hn using Nat.le_induction with
  | base =>
      simp [fractionalLVOrbit_succ]
  | succ m hm ih =>
      rw [fractionalLVOrbit_succ]
      dsimp only
      rw [ih, mul_assoc, ← Real.exp_add]
      congr 2
      rw [fractionalLVLogIncY_of_pos c d T β X hm, memoryKernel_add_one]
      have hvol := volterraSum_succ_sub β X hm
      have hsum_eq : (∑ k ∈ Finset.Icc 1 m, X k * ((m + 1 - k : ℝ) ^ (β - 1))) =
          X m + (∑ k ∈ Finset.Icc 1 (m - 1), X k * memoryKernel β (m - k)) +
            ∑ k ∈ Finset.Icc 1 (m - 1), X k * ((m - k : ℝ) ^ (β - 1)) := by
        linarith
      have hcast_sum : (∑ k ∈ Finset.Icc 1 (m + 1 - 1),
            X k * (((m + 1 : ℕ) : ℝ) - k) ^ (β - 1)) =
          ∑ k ∈ Finset.Icc 1 m, X k * ((m + 1 - k : ℝ) ^ (β - 1)) := by
        rw [Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; ring
      rw [hcast_sum, hsum_eq]
      push_cast
      ring

private lemma tendsto_fractionalLVPreySol_nhdsLT_kick_uncond (a b c d T α β x₀ y₀ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T) :
    Tendsto (fractionalLVPreySol a b c d T α β x₀ y₀) (𝓝[<] ((k : ℝ) * T))
      (𝓝 (fractionalLVOrbit a b c d T α β x₀ y₀ k).1) := by
  let Y := fun j ↦ (fractionalLVOrbit a b c d T α β x₀ y₀ j).2
  have hev : fractionalLVPreySol a b c d T α β x₀ y₀ =ᶠ[𝓝[<] ((k : ℝ) * T)]
      fun t : ℝ ↦ x₀ * Real.exp
        (a * t ^ α / Real.Gamma (α + 1) +
          (-b * T / Real.Gamma α) *
            ∑ j ∈ Finset.Icc 1 (k - 1), Y j * shiftedImpulseKernel j T α t) := by
    filter_upwards [Ioo_kick_mem_nhdsLT hk hT] with t ht
    have hkt_succ : t < (((k - 1 + 1 : ℕ) : ℝ) * T) := by
      have hsub : k - 1 + 1 = k := by omega
      rw [hsub]
      exact ht.2
    unfold fractionalLVPreySol
    rw [floor_div_eq_of_mem_Ioo hT ht.1 hkt_succ]
    dsimp [Y]
    congr 2
    ring
  have hlim_exp := tendsto_drift_add_impulses_nhdsLT (α := α) (T := T) (c₀ := a)
    (c₁ := -b * T / Real.Gamma α) Y hk le_rfl hT
  have hlim_sol : Tendsto
      (fun t : ℝ ↦ x₀ * Real.exp
        (a * t ^ α / Real.Gamma (α + 1) +
          (-b * T / Real.Gamma α) *
            ∑ j ∈ Finset.Icc 1 (k - 1), Y j * shiftedImpulseKernel j T α t))
      (𝓝[<] ((k : ℝ) * T))
      (𝓝 (x₀ * Real.exp
        (a * ((k : ℝ) * T) ^ α / Real.Gamma (α + 1) +
          (-b * T / Real.Gamma α) * T ^ (α - 1) *
            ∑ j ∈ Finset.Icc 1 (k - 1), Y j * ((k - j : ℝ) ^ (α - 1))))) :=
    tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp hlim_exp)
  have htarget : x₀ * Real.exp
      (a * ((k : ℝ) * T) ^ α / Real.Gamma (α + 1) +
        (-b * T / Real.Gamma α) * T ^ (α - 1) *
          ∑ j ∈ Finset.Icc 1 (k - 1), Y j * ((k - j : ℝ) ^ (α - 1))) =
      (fractionalLVOrbit a b c d T α β x₀ y₀ k).1 := by
    have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hT_rpow : T * T ^ (α - 1) = T ^ α := by
      nth_rw 1 [← Real.rpow_one T]
      rw [← Real.rpow_add hT, show (1 : ℝ) + (α - 1) = α by ring]
    rw [fractionalLVOrbit_fst_eq_mul_exp a b c d T α β x₀ y₀ hk, Real.mul_rpow hk_nonneg hT.le]
    congr 2
    have hterm1 : a * ((k : ℝ) ^ α * T ^ α) / Real.Gamma (α + 1) =
        a * T ^ α / Real.Gamma (α + 1) * (k : ℝ) ^ α := by ring
    have hterm2 : (-b * T / Real.Gamma α) * T ^ (α - 1) = -(b * T ^ α / Real.Gamma α) := by
      calc (-b * T / Real.Gamma α) * T ^ (α - 1)
          = -(b * (T * T ^ (α - 1)) / Real.Gamma α) := by ring
        _ = -(b * T ^ α / Real.Gamma α) := by rw [hT_rpow]
    rw [hterm1, hterm2]
    dsimp [Y]
    ring
  rw [← htarget]
  exact hlim_sol.congr' hev.symm

private lemma tendsto_fractionalLVPredatorSol_nhdsLT_kick_uncond (a b c d T α β x₀ y₀ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T) :
    Tendsto (fractionalLVPredatorSol a b c d T α β x₀ y₀) (𝓝[<] ((k : ℝ) * T))
      (𝓝 (fractionalLVOrbit a b c d T α β x₀ y₀ k).2) := by
  let X := fun j ↦ (fractionalLVOrbit a b c d T α β x₀ y₀ j).1
  have hev : fractionalLVPredatorSol a b c d T α β x₀ y₀ =ᶠ[𝓝[<] ((k : ℝ) * T)]
      fun t : ℝ ↦ y₀ * Real.exp
        (-c * t ^ β / Real.Gamma (β + 1) +
          (d * T / Real.Gamma β) *
            ∑ j ∈ Finset.Icc 1 (k - 1), X j * shiftedImpulseKernel j T β t) := by
    filter_upwards [Ioo_kick_mem_nhdsLT hk hT] with t ht
    have hkt_succ : t < (((k - 1 + 1 : ℕ) : ℝ) * T) := by
      have hsub : k - 1 + 1 = k := by omega
      rw [hsub]
      exact ht.2
    unfold fractionalLVPredatorSol
    rw [floor_div_eq_of_mem_Ioo hT ht.1 hkt_succ]
  have hlim_exp := tendsto_drift_add_impulses_nhdsLT (α := β) (T := T) (c₀ := -c)
    (c₁ := d * T / Real.Gamma β) X hk le_rfl hT
  have hlim_sol : Tendsto
      (fun t : ℝ ↦ y₀ * Real.exp
        (-c * t ^ β / Real.Gamma (β + 1) +
          (d * T / Real.Gamma β) *
            ∑ j ∈ Finset.Icc 1 (k - 1), X j * shiftedImpulseKernel j T β t))
      (𝓝[<] ((k : ℝ) * T))
      (𝓝 (y₀ * Real.exp
        (-c * ((k : ℝ) * T) ^ β / Real.Gamma (β + 1) +
          (d * T / Real.Gamma β) * T ^ (β - 1) *
            ∑ j ∈ Finset.Icc 1 (k - 1), X j * ((k - j : ℝ) ^ (β - 1))))) :=
    tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp hlim_exp)
  have htarget : y₀ * Real.exp
      (-c * ((k : ℝ) * T) ^ β / Real.Gamma (β + 1) +
        (d * T / Real.Gamma β) * T ^ (β - 1) *
          ∑ j ∈ Finset.Icc 1 (k - 1), X j * ((k - j : ℝ) ^ (β - 1))) =
      (fractionalLVOrbit a b c d T α β x₀ y₀ k).2 := by
    have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hT_rpow : T * T ^ (β - 1) = T ^ β := by
      nth_rw 1 [← Real.rpow_one T]
      rw [← Real.rpow_add hT, show (1 : ℝ) + (β - 1) = β by ring]
    rw [fractionalLVOrbit_snd_eq_mul_exp a b c d T α β x₀ y₀ hk, Real.mul_rpow hk_nonneg hT.le]
    congr 2
    have hterm1 : -c * ((k : ℝ) ^ β * T ^ β) / Real.Gamma (β + 1) =
        -c * T ^ β / Real.Gamma (β + 1) * (k : ℝ) ^ β := by ring
    have hterm2 : (d * T / Real.Gamma β) * T ^ (β - 1) = d * T ^ β / Real.Gamma β := by
      calc (d * T / Real.Gamma β) * T ^ (β - 1)
          = d * (T * T ^ (β - 1)) / Real.Gamma β := by ring
        _ = d * T ^ β / Real.Gamma β := by rw [hT_rpow]
    rw [hterm1, hterm2]
  rw [← htarget]
  exact hlim_sol.congr' hev.symm

/-- Kick-time left-limit consistency (Eq. (14)) for the continuous prey trajectory:
for every $k \ge 1$, $\lim_{t \to (kT)^-} X(t) = X_k$. -/
theorem tendsto_fractionalLVPreySol_nhdsLT_kick {a b c d T α β x₀ y₀ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hT : 0 < T) (hx₀ : 0 < x₀) :
    Tendsto (fractionalLVPreySol a b c d T α β x₀ y₀) (𝓝[<] ((k : ℝ) * T))
      (𝓝 (fractionalLVOrbit a b c d T α β x₀ y₀ k).1) :=
  let _ := hx₀
  tendsto_fractionalLVPreySol_nhdsLT_kick_uncond a b c d T α β x₀ y₀ hk hT

/-- Kick-time left-limit consistency (Eq. (14)) for the continuous predator trajectory:
for every $k \ge 1$, $\lim_{t \to (kT)^-} Y(t) = Y_k$. -/
theorem tendsto_fractionalLVPredatorSol_nhdsLT_kick {a b c d T α β x₀ y₀ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hT : 0 < T) (hy₀ : 0 < y₀) :
    Tendsto (fractionalLVPredatorSol a b c d T α β x₀ y₀) (𝓝[<] ((k : ℝ) * T))
      (𝓝 (fractionalLVOrbit a b c d T α β x₀ y₀ k).2) :=
  let _ := hy₀
  tendsto_fractionalLVPredatorSol_nhdsLT_kick_uncond a b c d T α β x₀ y₀ hk hT

/-- Fractional Volterra integral equation (Eq. (34)) satisfied by `fractionalLVPreySol`
on $(nT, (n+1)T)$ ($\alpha > 0$, $T > 0$, $x_0 > 0$), integrating the left-limit predator
trajectory $Y(\tau - 0)$ against the periodic Dirac kick measure. -/
theorem log_fractionalLVPreySol_eq_rlIntegral_add_kick {a b c d T α β x₀ y₀ t : ℝ} {n : ℕ}
    (hx₀ : 0 < x₀) (hα : 0 < α) (hT : 0 < T)
    (ht₁ : (n : ℝ) * T < t) (ht₂ : t < ((n + 1 : ℕ) : ℝ) * T) :
    Real.log (fractionalLVPreySol a b c d T α β x₀ y₀ t) - Real.log x₀ =
      a * riemannLiouvilleIntegral α 0 (fun _ ↦ (1 : ℝ)) t -
        b * riemannLiouvilleKickIntegral α T
          (fun τ ↦ limUnder (𝓝[<] τ) (fractionalLVPredatorSol a b c d T α β x₀ y₀)) t := by
  have ht_nonneg : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg n) hT.le).trans ht₁.le
  rw [log_fractionalLVPreySol_sub_init_of_mem_Ioo hx₀ hT ht₁ ht₂,
    rlIntegral_const_zero hα ht_nonneg 1, riemannLiouvilleKickIntegral_eq_sum hT ht₁ ht₂.le]
  have hsum : (∑ k ∈ Finset.Icc 1 n,
        limUnder (𝓝[<] ((k : ℝ) * T)) (fractionalLVPredatorSol a b c d T α β x₀ y₀) *
          (t - (k : ℝ) * T) ^ (α - 1)) =
      ∑ k ∈ Finset.Icc 1 n,
        (fractionalLVOrbit a b c d T α β x₀ y₀ k).2 * (t - (k : ℝ) * T) ^ (α - 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(tendsto_fractionalLVPredatorSol_nhdsLT_kick_uncond a b c d T α β x₀ y₀
      (Finset.mem_Icc.mp hk).1 hT).limUnder_eq]
  rw [hsum]
  ring

/-- Fractional Volterra integral equation (Eq. (35)) satisfied by
`fractionalLVPredatorSol` on $(nT, (n+1)T)$ ($\beta > 0$, $T > 0$, $y_0 > 0$), integrating the
left-limit prey trajectory $X(\tau - 0)$ against the periodic Dirac kick measure. -/
theorem log_fractionalLVPredatorSol_eq_rlIntegral_add_kick {a b c d T α β x₀ y₀ t : ℝ} {n : ℕ}
    (hy₀ : 0 < y₀) (hβ : 0 < β) (hT : 0 < T)
    (ht₁ : (n : ℝ) * T < t) (ht₂ : t < ((n + 1 : ℕ) : ℝ) * T) :
    Real.log (fractionalLVPredatorSol a b c d T α β x₀ y₀ t) - Real.log y₀ =
      -c * riemannLiouvilleIntegral β 0 (fun _ ↦ (1 : ℝ)) t +
        d * riemannLiouvilleKickIntegral β T
          (fun τ ↦ limUnder (𝓝[<] τ) (fractionalLVPreySol a b c d T α β x₀ y₀)) t := by
  have ht_nonneg : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg n) hT.le).trans ht₁.le
  rw [log_fractionalLVPredatorSol_sub_init_of_mem_Ioo hy₀ hT ht₁ ht₂,
    rlIntegral_const_zero hβ ht_nonneg 1, riemannLiouvilleKickIntegral_eq_sum hT ht₁ ht₂.le]
  have hsum : (∑ k ∈ Finset.Icc 1 n,
        limUnder (𝓝[<] ((k : ℝ) * T)) (fractionalLVPreySol a b c d T α β x₀ y₀) *
          (t - (k : ℝ) * T) ^ (β - 1)) =
      ∑ k ∈ Finset.Icc 1 n,
        (fractionalLVOrbit a b c d T α β x₀ y₀ k).1 * (t - (k : ℝ) * T) ^ (β - 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(tendsto_fractionalLVPreySol_nhdsLT_kick_uncond a b c d T α β x₀ y₀
      (Finset.mem_Icc.mp hk).1 hT).limUnder_eq]
  rw [hsum]
  ring

/-- Exact $(1 - \alpha)$-order Riemann–Liouville fractional integral of $\ln X(s) - \ln x_0$ on
$(nT, (n+1)T)$:
$$(I_{0^+}^{1-\alpha}(\ln X - \ln x_0))(t) = a t - b T \sum_{k=1}^n Y_k.$$ -/
theorem rlIntegral_one_sub_log_fractionalLVPreySol_sub_init {a b c d T α β x₀ y₀ t : ℝ} {n : ℕ}
    (hx₀ : 0 < x₀) (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (ht₁ : (n : ℝ) * T < t) (ht₂ : t < ((n + 1 : ℕ) : ℝ) * T) :
    riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ Real.log (fractionalLVPreySol a b c d T α β x₀ y₀ s) - Real.log x₀) t =
      a * t - b * T * ∑ k ∈ Finset.Icc 1 n, (fractionalLVOrbit a b c d T α β x₀ y₀ k).2 := by
  let Y := fun k ↦ (fractionalLVOrbit a b c d T α β x₀ y₀ k).2
  have hcongr : riemannLiouvilleIntegral (1 - α) 0
      (fun s ↦ Real.log (fractionalLVPreySol a b c d T α β x₀ y₀ s) - Real.log x₀) t =
      riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ a * s ^ α / Real.Gamma (α + 1) +
          (-b * T / Real.Gamma α) *
            ∑ k ∈ Finset.Icc 1 n, Y k * shiftedImpulseKernel k T α s) t := by
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    unfold fractionalLVPreySol
    rw [Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp,
      impulseSum_floor_eq_of_lt Y hT hs.1.le (hs.2.trans ht₂)]
    dsimp [Y]
    ring
  rw [hcongr, rlIntegral_one_sub_drift_add_impulses Y hα0 hα1 hT le_rfl ht₁ ht₂]
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  calc a * t + -b * T / Real.Gamma α * Real.Gamma α * ∑ k ∈ Finset.Icc 1 n, Y k
      = a * t - b * T * (Real.Gamma α / Real.Gamma α) * ∑ k ∈ Finset.Icc 1 n, Y k := by ring
    _ = a * t - b * T * ∑ k ∈ Finset.Icc 1 n, (fractionalLVOrbit a b c d T α β x₀ y₀ k).2 := by
        rw [div_self hG, mul_one]

/-- Exact $(1 - \beta)$-order Riemann–Liouville fractional integral of $\ln Y(s) - \ln y_0$ on
$(nT, (n+1)T)$:
$$(I_{0^+}^{1-\beta}(\ln Y - \ln y_0))(t) = -c t + d T \sum_{k=1}^n X_k.$$ -/
theorem rlIntegral_one_sub_log_fractionalLVPredatorSol_sub_init {a b c d T α β x₀ y₀ t : ℝ}
    {n : ℕ} (hy₀ : 0 < y₀) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 < T)
    (ht₁ : (n : ℝ) * T < t) (ht₂ : t < ((n + 1 : ℕ) : ℝ) * T) :
    riemannLiouvilleIntegral (1 - β) 0
        (fun s ↦ Real.log (fractionalLVPredatorSol a b c d T α β x₀ y₀ s) - Real.log y₀) t =
      -c * t + d * T * ∑ k ∈ Finset.Icc 1 n, (fractionalLVOrbit a b c d T α β x₀ y₀ k).1 := by
  let X := fun k ↦ (fractionalLVOrbit a b c d T α β x₀ y₀ k).1
  have hcongr : riemannLiouvilleIntegral (1 - β) 0
      (fun s ↦ Real.log (fractionalLVPredatorSol a b c d T α β x₀ y₀ s) - Real.log y₀) t =
      riemannLiouvilleIntegral (1 - β) 0
        (fun s ↦ -c * s ^ β / Real.Gamma (β + 1) +
          (d * T / Real.Gamma β) *
            ∑ k ∈ Finset.Icc 1 n, X k * shiftedImpulseKernel k T β s) t := by
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    unfold fractionalLVPredatorSol
    rw [Real.log_mul hy₀.ne' (Real.exp_pos _).ne', Real.log_exp,
      impulseSum_floor_eq_of_lt X hT hs.1.le (hs.2.trans ht₂)]
    dsimp [X]
    ring
  rw [hcongr, rlIntegral_one_sub_drift_add_impulses X hβ0 hβ1 hT le_rfl ht₁ ht₂]
  have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ0).ne'
  calc -c * t + d * T / Real.Gamma β * Real.Gamma β * ∑ k ∈ Finset.Icc 1 n, X k
      = -c * t + d * T * (Real.Gamma β / Real.Gamma β) * ∑ k ∈ Finset.Icc 1 n, X k := by ring
    _ = -c * t + d * T * ∑ k ∈ Finset.Icc 1 n, (fractionalLVOrbit a b c d T α β x₀ y₀ k).1 := by
        rw [div_self hG, mul_one]

/-- Fractional integral jump of order $1 - \alpha$ across kick time $kT$ ($k \ge 1$): for
$t_1 \in ((k - 1)T, kT)$ and $t_2 \in (kT, (k + 1)T)$, the difference
$(I_{0^+}^{1-\alpha}(\ln X - \ln x_0))(t_2) - (I_{0^+}^{1-\alpha}(\ln X - \ln x_0))(t_1)$
equals $a(t_2 - t_1) - b T Y_k$. -/
theorem rlIntegral_one_sub_log_fractionalLVPreySol_jump {a b c d T α β x₀ y₀ t₁ t₂ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hx₀ : 0 < x₀) (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (ht₁a : ((k - 1 : ℕ) : ℝ) * T < t₁) (ht₁b : t₁ < (k : ℝ) * T)
    (ht₂a : (k : ℝ) * T < t₂) (ht₂b : t₂ < ((k + 1 : ℕ) : ℝ) * T) :
    riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ Real.log (fractionalLVPreySol a b c d T α β x₀ y₀ s) - Real.log x₀) t₂ -
      riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ Real.log (fractionalLVPreySol a b c d T α β x₀ y₀ s) - Real.log x₀) t₁ =
      a * (t₂ - t₁) - b * T * (fractionalLVOrbit a b c d T α β x₀ y₀ k).2 := by
  have ht₁b' : t₁ < (((k - 1 + 1 : ℕ) : ℝ) * T) := by
    have hsub : k - 1 + 1 = k := by omega
    rw [hsub]
    exact ht₁b
  rw [rlIntegral_one_sub_log_fractionalLVPreySol_sub_init hx₀ hα0 hα1 hT ht₂a ht₂b,
    rlIntegral_one_sub_log_fractionalLVPreySol_sub_init hx₀ hα0 hα1 hT ht₁a ht₁b']
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnot]
  ring

/-- Fractional integral jump of order $1 - \beta$ across kick time $kT$ ($k \ge 1$): for
$t_1 \in ((k - 1)T, kT)$ and $t_2 \in (kT, (k + 1)T)$, the difference
$(I_{0^+}^{1-\beta}(\ln Y - \ln y_0))(t_2) - (I_{0^+}^{1-\beta}(\ln Y - \ln y_0))(t_1)$
equals $-c(t_2 - t_1) + d T X_k$. -/
theorem rlIntegral_one_sub_log_fractionalLVPredatorSol_jump {a b c d T α β x₀ y₀ t₁ t₂ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hy₀ : 0 < y₀) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 < T)
    (ht₁a : ((k - 1 : ℕ) : ℝ) * T < t₁) (ht₁b : t₁ < (k : ℝ) * T)
    (ht₂a : (k : ℝ) * T < t₂) (ht₂b : t₂ < ((k + 1 : ℕ) : ℝ) * T) :
    riemannLiouvilleIntegral (1 - β) 0
        (fun s ↦ Real.log (fractionalLVPredatorSol a b c d T α β x₀ y₀ s) - Real.log y₀) t₂ -
      riemannLiouvilleIntegral (1 - β) 0
        (fun s ↦ Real.log (fractionalLVPredatorSol a b c d T α β x₀ y₀ s) - Real.log y₀) t₁ =
      -c * (t₂ - t₁) + d * T * (fractionalLVOrbit a b c d T α β x₀ y₀ k).1 := by
  have ht₁b' : t₁ < (((k - 1 + 1 : ℕ) : ℝ) * T) := by
    have hsub : k - 1 + 1 = k := by omega
    rw [hsub]
    exact ht₁b
  rw [rlIntegral_one_sub_log_fractionalLVPredatorSol_sub_init hy₀ hβ0 hβ1 hT ht₂a ht₂b,
    rlIntegral_one_sub_log_fractionalLVPredatorSol_sub_init hy₀ hβ0 hβ1 hT ht₁a ht₁b']
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnot]
  ring

/-- On every open inter-kick interval $(nT, (n+1)T)$ ($0 < \alpha < 1$, $T > 0$, $x_0 > 0$), the
left-sided Riemann–Liouville fractional derivative of order $\alpha$ of $\ln X(t) - \ln x_0$
equals $a$ (Eq. (27)). -/
theorem rlDeriv_log_fractionalLVPreySol_sub_init {a b c d T α β x₀ y₀ t : ℝ} {n : ℕ}
    (hx₀ : 0 < x₀) (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (ht₁ : (n : ℝ) * T < t) (ht₂ : t < ((n + 1 : ℕ) : ℝ) * T) :
    riemannLiouvilleDeriv α 0
        (fun s ↦ Real.log (fractionalLVPreySol a b c d T α β x₀ y₀ s) - Real.log x₀) t = a := by
  rw [riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - α) 0
      (fun s ↦ Real.log (fractionalLVPreySol a b c d T α β x₀ y₀ s) - Real.log x₀) =ᶠ[𝓝 t]
      fun y ↦ a * y -
        b * T * ∑ k ∈ Finset.Icc 1 n, (fractionalLVOrbit a b c d T α β x₀ y₀ k).2 := by
    filter_upwards [Ioo_mem_nhds ht₁ ht₂] with y hy
    exact rlIntegral_one_sub_log_fractionalLVPreySol_sub_init hx₀ hα0 hα1 hT hy.1 hy.2
  have hd : HasDerivAt
      (fun y : ℝ ↦ a * y -
        b * T * ∑ k ∈ Finset.Icc 1 n, (fractionalLVOrbit a b c d T α β x₀ y₀ k).2)
      a t := by
    simpa using ((hasDerivAt_id' t).const_mul a).sub_const
      (b * T * ∑ k ∈ Finset.Icc 1 n, (fractionalLVOrbit a b c d T α β x₀ y₀ k).2)
  exact (hd.congr_of_eventuallyEq hev).deriv

/-- On every open inter-kick interval $(nT, (n+1)T)$ ($0 < \beta < 1$, $T > 0$, $y_0 > 0$), the
left-sided Riemann–Liouville fractional derivative of order $\beta$ of $\ln Y(t) - \ln y_0$
equals $-c$ (Eq. (28)). -/
theorem rlDeriv_log_fractionalLVPredatorSol_sub_init {a b c d T α β x₀ y₀ t : ℝ} {n : ℕ}
    (hy₀ : 0 < y₀) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 < T)
    (ht₁ : (n : ℝ) * T < t) (ht₂ : t < ((n + 1 : ℕ) : ℝ) * T) :
    riemannLiouvilleDeriv β 0
        (fun s ↦ Real.log (fractionalLVPredatorSol a b c d T α β x₀ y₀ s) - Real.log y₀)
        t = -c := by
  rw [riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - β) 0
      (fun s ↦ Real.log (fractionalLVPredatorSol a b c d T α β x₀ y₀ s) - Real.log y₀) =ᶠ[𝓝 t]
      fun y ↦ -c * y +
        d * T * ∑ k ∈ Finset.Icc 1 n, (fractionalLVOrbit a b c d T α β x₀ y₀ k).1 := by
    filter_upwards [Ioo_mem_nhds ht₁ ht₂] with y hy
    exact rlIntegral_one_sub_log_fractionalLVPredatorSol_sub_init hy₀ hβ0 hβ1 hT hy.1 hy.2
  have hd : HasDerivAt
      (fun y : ℝ ↦ -c * y +
        d * T * ∑ k ∈ Finset.Icc 1 n, (fractionalLVOrbit a b c d T α β x₀ y₀ k).1)
      (-c) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-c)).add_const
      (d * T * ∑ k ∈ Finset.Icc 1 n, (fractionalLVOrbit a b c d T α β x₀ y₀ k).1)
  exact (hd.congr_of_eventuallyEq hev).deriv

/-! ### Memoryless Limit ($\alpha \to 1^-$, $\beta \to 1^-$, Line 359) -/

private lemma tendsto_rpow_div_gamma_nhdsLT_one {T : ℝ} (hT : 0 < T) :
    Tendsto (fun α : ℝ ↦ T ^ α / Real.Gamma α) (𝓝[<] (1 : ℝ)) (𝓝 T) := by
  have hpow : Tendsto (fun α : ℝ ↦ T ^ α) (𝓝[<] (1 : ℝ)) (𝓝 (T ^ (1 : ℝ))) :=
    (Real.continuousAt_const_rpow hT.ne').tendsto.mono_left nhdsWithin_le_nhds
  have hgam : Tendsto Real.Gamma (𝓝[<] (1 : ℝ)) (𝓝 (Real.Gamma 1)) :=
    (Real.differentiableAt_Gamma (fun m ↦ by linarith)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hne : Real.Gamma 1 ≠ 0 := by simp
  convert hpow.div hgam hne using 1
  simp

private lemma tendsto_rpow_div_gamma_add_one_nhdsLT_one {T : ℝ} (hT : 0 < T) :
    Tendsto (fun α : ℝ ↦ T ^ α / Real.Gamma (α + 1)) (𝓝[<] (1 : ℝ)) (𝓝 T) := by
  have hpow : Tendsto (fun α : ℝ ↦ T ^ α) (𝓝[<] (1 : ℝ)) (𝓝 (T ^ (1 : ℝ))) :=
    (Real.continuousAt_const_rpow hT.ne').tendsto.mono_left nhdsWithin_le_nhds
  have hgam : Tendsto (fun α : ℝ ↦ Real.Gamma (α + 1)) (𝓝[<] (1 : ℝ)) (𝓝 (Real.Gamma 2)) := by
    have hcont : ContinuousAt (fun α : ℝ ↦ Real.Gamma (α + 1)) 1 :=
      (Real.differentiableAt_Gamma (fun m ↦ by linarith)).continuousAt.comp
        (continuousAt_id.add continuousAt_const)
    simpa [one_add_one_eq_two] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hne : Real.Gamma 2 ≠ 0 := by simp
  convert hpow.div hgam hne using 1
  simp

private lemma tendsto_finset_sum_nhdsLT {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (L : ι → ℝ) {a : ℝ} (hf : ∀ i ∈ s, Tendsto (f i) (𝓝[<] a) (𝓝 (L i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) (𝓝[<] a) (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (hf k (Finset.mem_insert_self k s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Memoryless limit $\alpha \to 1^-$ (line 359) for the discrete prey step increment at any step
$n \ge 1$ ($T > 0$): `fractionalLVLogIncX a b T α Y n → a * T - b * T * Y n`. -/
theorem tendsto_fractionalLVLogIncX_nhdsLT_one (a b : ℝ) {T : ℝ} (hT : 0 < T)
    (Y : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun α : ℝ ↦ fractionalLVLogIncX a b T α Y n) (𝓝[<] (1 : ℝ))
      (𝓝 (a * T - b * T * Y n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [fractionalLVLogIncX_succ]
  have hdrift : Tendsto
      (fun α : ℝ ↦ a * (T ^ α / Real.Gamma (α + 1)) * memoryKernel (α + 1) ((m + 1 : ℕ) : ℝ))
      (𝓝[<] (1 : ℝ)) (𝓝 (a * T * 1)) :=
    (tendsto_const_nhds.mul (tendsto_rpow_div_gamma_add_one_nhdsLT_one hT)).mul
      (tendsto_memoryKernel_add_one_nhdsLT_one (Nat.cast_pos.mpr (by omega)))
  have hkick : Tendsto
      (fun α : ℝ ↦ b * (T ^ α / Real.Gamma α) * Y (m + 1))
      (𝓝[<] (1 : ℝ)) (𝓝 (b * T * Y (m + 1))) :=
    (tendsto_const_nhds.mul (tendsto_rpow_div_gamma_nhdsLT_one hT)).mul tendsto_const_nhds
  have hsum : Tendsto
      (fun α : ℝ ↦ ∑ k ∈ Finset.Icc 1 m, Y k * memoryKernel α ((m + 1 : ℕ) - k))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ _k ∈ Finset.Icc 1 m, Y _k * (0 : ℝ))) := by
    refine tendsto_finset_sum_nhdsLT (Finset.Icc 1 m) _ _ fun k hk ↦ ?_
    have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) - (k : ℝ) := by
      have hlt : (k : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k < m + 1)
      linarith
    exact tendsto_const_nhds.mul (tendsto_memoryKernel_nhdsLT_one hpos)
  have hmem : Tendsto
      (fun α : ℝ ↦ b * (T ^ α / Real.Gamma α) *
        ∑ k ∈ Finset.Icc 1 m, Y k * memoryKernel α ((m + 1 : ℕ) - k))
      (𝓝[<] (1 : ℝ)) (𝓝 (b * T * ∑ _k ∈ Finset.Icc 1 m, Y _k * (0 : ℝ))) :=
    (tendsto_const_nhds.mul (tendsto_rpow_div_gamma_nhdsLT_one hT)).mul hsum
  have hcomb := (hdrift.sub hkick).sub hmem
  have hrewrite : (fun α : ℝ ↦
        a * (T ^ α / Real.Gamma (α + 1)) * memoryKernel (α + 1) ((m + 1 : ℕ) : ℝ) -
          b * (T ^ α / Real.Gamma α) * Y (m + 1) -
          b * (T ^ α / Real.Gamma α) *
            ∑ k ∈ Finset.Icc 1 m, Y k * memoryKernel α ((m + 1 : ℕ) - k)) =
      fun α : ℝ ↦
        a * T ^ α / Real.Gamma (α + 1) * memoryKernel (α + 1) (m + 1) -
          b * T ^ α / Real.Gamma α * Y (m + 1) -
          b * T ^ α / Real.Gamma α *
            ∑ k ∈ Finset.Icc 1 m, Y k * memoryKernel α (m + 1 - k) := by
    ext α; push_cast; ring
  rw [hrewrite] at hcomb
  simpa using hcomb

/-- Memoryless limit $\beta \to 1^-$ (line 359) for the discrete predator step increment at any
step $n \ge 1$ ($T > 0$): `fractionalLVLogIncY c d T β X n → -c * T + d * T * X n`. -/
theorem tendsto_fractionalLVLogIncY_nhdsLT_one (c d : ℝ) {T : ℝ} (hT : 0 < T)
    (X : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun β : ℝ ↦ fractionalLVLogIncY c d T β X n) (𝓝[<] (1 : ℝ))
      (𝓝 (-c * T + d * T * X n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [fractionalLVLogIncY_succ]
  have hdrift : Tendsto
      (fun β : ℝ ↦ -c * (T ^ β / Real.Gamma (β + 1)) * memoryKernel (β + 1) ((m + 1 : ℕ) : ℝ))
      (𝓝[<] (1 : ℝ)) (𝓝 (-c * T * 1)) :=
    (tendsto_const_nhds.mul (tendsto_rpow_div_gamma_add_one_nhdsLT_one hT)).mul
      (tendsto_memoryKernel_add_one_nhdsLT_one (Nat.cast_pos.mpr (by omega)))
  have hkick : Tendsto
      (fun β : ℝ ↦ d * (T ^ β / Real.Gamma β) * X (m + 1))
      (𝓝[<] (1 : ℝ)) (𝓝 (d * T * X (m + 1))) :=
    (tendsto_const_nhds.mul (tendsto_rpow_div_gamma_nhdsLT_one hT)).mul tendsto_const_nhds
  have hsum : Tendsto
      (fun β : ℝ ↦ ∑ k ∈ Finset.Icc 1 m, X k * memoryKernel β ((m + 1 : ℕ) - k))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ _k ∈ Finset.Icc 1 m, X _k * (0 : ℝ))) := by
    refine tendsto_finset_sum_nhdsLT (Finset.Icc 1 m) _ _ fun k hk ↦ ?_
    have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) - (k : ℝ) := by
      have hlt : (k : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k < m + 1)
      linarith
    exact tendsto_const_nhds.mul (tendsto_memoryKernel_nhdsLT_one hpos)
  have hmem : Tendsto
      (fun β : ℝ ↦ d * (T ^ β / Real.Gamma β) *
        ∑ k ∈ Finset.Icc 1 m, X k * memoryKernel β ((m + 1 : ℕ) - k))
      (𝓝[<] (1 : ℝ)) (𝓝 (d * T * ∑ _k ∈ Finset.Icc 1 m, X _k * (0 : ℝ))) :=
    (tendsto_const_nhds.mul (tendsto_rpow_div_gamma_nhdsLT_one hT)).mul hsum
  have hcomb := (hdrift.add hkick).add hmem
  have hrewrite : (fun β : ℝ ↦
        -c * (T ^ β / Real.Gamma (β + 1)) * memoryKernel (β + 1) ((m + 1 : ℕ) : ℝ) +
          d * (T ^ β / Real.Gamma β) * X (m + 1) +
          d * (T ^ β / Real.Gamma β) *
            ∑ k ∈ Finset.Icc 1 m, X k * memoryKernel β ((m + 1 : ℕ) - k)) =
      fun β : ℝ ↦
        -c * T ^ β / Real.Gamma (β + 1) * memoryKernel (β + 1) (m + 1) +
          d * T ^ β / Real.Gamma β * X (m + 1) +
          d * T ^ β / Real.Gamma β *
            ∑ k ∈ Finset.Icc 1 m, X k * memoryKernel β (m + 1 - k) := by
    ext β; push_cast; ring
  rw [hrewrite] at hcomb
  simpa using hcomb

/-! ### Discrepancy Counterexamples ((LVE-Y-3F4)–(LVE-Y-3F7)) -/

/-- Counterexample witnessing the sign error in Eqs. (40)–(44) (lines
440, 456, 465 of `arXiv:2509.18222v1`), where `- \frac{d T^\beta}{\Gamma(\beta)}` is written in
place of `+ \frac{d T^\beta}{\Gamma(\beta)}`. For positive parameters $(a, b, c, d, T, x_0, y_0) =
(1, 1, 1, 1, 1, 1, 1)$ and $\alpha = \beta = \frac{1}{2}$, the printed formula for
$\ln Y_2 - \ln Y_0$ disagrees with the true solution `log_fractionalLVOrbit_snd_succ_sub_init`. -/
theorem erratum_lve_y_3f4_sign_counterexample :
    let X := fun k ↦ (fractionalLVOrbit 1 1 1 1 1 (1 / 2) (1 / 2) 1 1 k).1
    Real.log (fractionalLVOrbit 1 1 1 1 1 (1 / 2) (1 / 2) 1 1 2).2 - Real.log 1 ≠
      -(1 : ℝ) * 1 ^ ((1 : ℝ) / 2) / Real.Gamma ((1 : ℝ) / 2 + 1) * ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) -
        1 * 1 ^ ((1 : ℝ) / 2) / Real.Gamma ((1 : ℝ) / 2) *
          ∑ k ∈ Finset.Icc 1 1, X k * ((1 + 1 - k : ℝ) ^ ((1 : ℝ) / 2 - 1)) := by
  intro X h_eq
  have htrue := log_fractionalLVOrbit_snd_succ_sub_init (a := 1) (b := 1) (c := 1) (d := 1)
    (T := 1) (α := 1 / 2) (β := 1 / 2) (x₀ := 1) (y₀ := 1) zero_lt_one 1
  have hG : 0 < Real.Gamma ((1 : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
  rw [htrue] at h_eq
  dsimp [X] at h_eq
  simp only [Finset.Icc_self, Finset.sum_singleton, Real.one_rpow, mul_one] at h_eq
  push_cast at h_eq
  norm_num at h_eq
  have hzero : (Real.Gamma ((1 : ℝ) / 2))⁻¹ * Real.exp (Real.Gamma ((3 : ℝ) / 2))⁻¹ = 0 := by
    linarith
  exact (mul_pos (inv_pos.mpr hG) (Real.exp_pos _)).ne' hzero

/-- Counterexample witnessing the summation upper-limit (`N - 1` vs `n - 1`) and sign errors in
Eqs. (45)–(46) (lines 477 and 484 of `arXiv:2509.18222v1`). At step
$n = 2$ with $N = 1$ (so $N - 1 = 0 \ne 1 = n - 1$) and positive parameters
$(a, b, c, d, T, x_0, y_0) = (1, 1, 1, 1, 1, 1, 1)$, $\alpha = \beta = \frac{1}{2}$, the
printed expression for $\ln X_3 - \ln X_2$ disagrees with the true step increment
`log_fractionalLVOrbit_fst_succ_sub`. -/
theorem erratum_lve_x_3f7_upper_limit_counterexample :
    let Y := fun k ↦ (fractionalLVOrbit 1 1 1 1 1 (1 / 2) (1 / 2) 1 1 k).2
    Real.log (fractionalLVOrbit 1 1 1 1 1 (1 / 2) (1 / 2) 1 1 3).1 -
      Real.log (fractionalLVOrbit 1 1 1 1 1 (1 / 2) (1 / 2) 1 1 2).1 ≠
      (1 : ℝ) * 1 ^ ((1 : ℝ) / 2) / Real.Gamma ((1 : ℝ) / 2 + 1) *
          memoryKernel ((1 : ℝ) / 2 + 1) 2 -
        1 * 1 ^ ((1 : ℝ) / 2) / Real.Gamma ((1 : ℝ) / 2) * Y 2 +
        1 * 1 ^ ((1 : ℝ) / 2) / Real.Gamma ((1 : ℝ) / 2) *
          ∑ k ∈ Finset.Icc 1 (1 - 1), Y k * memoryKernel ((1 : ℝ) / 2) (2 - k) := by
  intro Y h_eq
  have htrue := log_fractionalLVOrbit_fst_succ_sub (a := 1) (b := 1) (c := 1) (d := 1)
    (T := 1) (α := 1 / 2) (β := 1 / 2) (y₀ := 1) zero_lt_one 2
  rw [htrue, fractionalLVLogIncX_succ] at h_eq
  have hV : memoryKernel ((1 : ℝ) / 2) 1 < 0 :=
    memoryKernel_neg_of_lt_one (by norm_num) zero_lt_one
  have hG : 0 < Real.Gamma ((1 : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
  dsimp [Y] at h_eq
  simp only [Finset.Icc_self, Finset.sum_singleton, Real.one_rpow,
    mul_one, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty,
    mul_zero, add_zero] at h_eq
  push_cast at h_eq
  norm_num at h_eq
  rcases h_eq with h1 | h2
  · exact hG.ne' h1
  · exact hV.ne h2

end Papers.arxiv_2509_18222
