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
# Generalized Kolmogorov Predator–Prey Model with Periodic Kicks and Power-Law Memory

Formalizes the generalized Kolmogorov predator–prey model with periodic kicks and power-law
fading memory of Vasily E. Tarasov (`arXiv:2509.18222v1`), deriving the exact continuous-time
solution and exact discrete-time maps with power-law memory for two interacting populations
(or economic sectors) with general density-dependent growth rates $F_1(X, Y)$ and $F_2(X, Y)$.

## Main declarations

- `Papers.arxiv_2509_18222.fractionalKolmogorovLogInc`,
  `Papers.arxiv_2509_18222.fractionalKolmogorovOrbit`: exact discrete-time fractional
  Kolmogorov map with power-law memory (`\eqref{KM-X-5}`–`\eqref{KM-Y-5}`).
- `Papers.arxiv_2509_18222.log_fractionalKolmogorovOrbit_fst_sub_init`,
  `Papers.arxiv_2509_18222.log_fractionalKolmogorovOrbit_snd_sub_init`,
  `Papers.arxiv_2509_18222.log_sub_eq_fractionalKolmogorovLogInc_of_volterraSum`: cumulative
  Volterra sum equations (`\eqref{KM-X-3}`–`\eqref{KM-Y-4}`) and their step-difference
  reduction to `\eqref{KM-X-5}`–`\eqref{KM-Y-5}`.
- `Papers.arxiv_2509_18222.fractionalKolmogorovPreySol`,
  `Papers.arxiv_2509_18222.fractionalKolmogorovPredatorSol`: continuous-time exact piecewise
  solutions (`\eqref{KM-X-2}`–`\eqref{KM-Y-2}`), their Volterra kick-integral identities
  (`\eqref{KM-X-1}`–`\eqref{KM-Y-1}` corrected), their inter-kick Riemann–Liouville fractional
  derivative annihilation, their $(1 - \alpha_i)$-order fractional integral jumps at kick times,
  and their left limits at kick times (`\eqref{XYn}`).
- `Papers.arxiv_2509_18222.tendsto_fractionalKolmogorovLogInc_nhdsLT_one`: convergence to the
  memoryless kicked Kolmogorov map as $\alpha_1, \alpha_2 \to 1^-$.
- `Papers.arxiv_2509_18222.linearKolmogorovGrowth`,
  `Papers.arxiv_2509_18222.linearKolmogorovPreyLogInc_ne_lotkaVolterra_one`,
  `Papers.arxiv_2509_18222.linearKolmogorovPredatorLogInc_ne_lotkaVolterra_one`: linear
  specialization (`\eqref{param}`) and non-coincidence with the generalized Lotka–Volterra map
  with memory.
- `Papers.arxiv_2509_18222.erratum_km_x_1_swapped_F_counterexample`: counterexample witnessing
  the swapped $F_1 / F_2$ index misprint in `\eqref{KM-X-1}`–`\eqref{KM-Y-1}`.

## Source correspondence

* `Lotka-Volterra_ArXiV_.tex` (`arXiv:2509.18222v1`):
  - Equations `\eqref{EQ-PP-1a}`–`\eqref{EQ-PP-F1b}`: fractional kicked Kolmogorov differential
    system with growth rates $F_1, F_2$.
  - Equations `\eqref{KM-X-1}`–`\eqref{KM-Y-1}` (corrected):
    `log_fractionalKolmogorovPreySol_eq_rlKickIntegral`,
    `log_fractionalKolmogorovPredatorSol_eq_rlKickIntegral`.
  - Equations `\eqref{KM-X-2}`–`\eqref{KM-Y-2}`: `fractionalKolmogorovPreySol`,
    `fractionalKolmogorovPredatorSol`, `log_fractionalKolmogorovPreySol_sub_init_of_mem_Ioo`,
    `log_fractionalKolmogorovPredatorSol_sub_init_of_mem_Ioo`.
  - Equation `\eqref{XYn}`: `tendsto_fractionalKolmogorovPreySol_nhdsLT_kick`,
    `tendsto_fractionalKolmogorovPredatorSol_nhdsLT_kick`.
  - Equations `\eqref{KM-X-3}`–`\eqref{KM-Y-4}`:
    `log_fractionalKolmogorovOrbit_fst_sub_init`,
    `log_fractionalKolmogorovOrbit_fst_succ_sub_init`,
    `log_fractionalKolmogorovOrbit_snd_sub_init`,
    `log_fractionalKolmogorovOrbit_snd_succ_sub_init`.
  - Equations `\eqref{KM-X-5}`–`\eqref{KM-Y-5}`: `fractionalKolmogorovLogInc`,
    `fractionalKolmogorovOrbit`, `log_sub_eq_fractionalKolmogorovLogInc_of_volterraSum`.
  - Linear specialization `\eqref{param}` and non-coincidence:
    `linearKolmogorovGrowth`, `linearKolmogorovPreyLogInc_eq`,
    `linearKolmogorovPredatorLogInc_eq`, `linearKolmogorovPreyLogInc_ne_lotkaVolterra_one`,
    `linearKolmogorovPredatorLogInc_ne_lotkaVolterra_one`.
  - Equations `\eqref{KM-X-1}`–`\eqref{KM-Y-1}` (swapped $F_1 / F_2$ misprint):
    `erratum_km_x_1_swapped_F_counterexample`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2509_18222

/-! ### Discrete-Time Fractional Kolmogorov Map with Memory -/

/-- Logarithmic step increment $\ln Z_{n+1} - \ln Z_n$ at step $n$ in the discrete fractional
Kolmogorov map with power-law memory (`\eqref{KM-X-5}`–`\eqref{KM-Y-5}`), returning $0$ at
$n = 0$ (where $Z_1 = Z_0$) and
$\frac{T^\alpha}{\Gamma(\alpha)} F(X_n, Y_n) +
\frac{T^\alpha}{\Gamma(\alpha)} \sum_{k=1}^{n-1} F(X_k, Y_k) \mathcal{V}_\alpha(n - k)$
for $n \ge 1$. -/
noncomputable def fractionalKolmogorovLogInc (F : ℝ → ℝ → ℝ) (T α : ℝ)
    (X Y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
      T ^ α / Real.Gamma α * F (X (n + 1)) (Y (n + 1)) +
        T ^ α / Real.Gamma α *
          ∑ k ∈ Finset.Icc 1 n, F (X k) (Y k) * memoryKernel α (n + 1 - k)

/-- At step $n = 0$, the fractional Kolmogorov logarithmic increment vanishes. -/
@[simp, grind =] theorem fractionalKolmogorovLogInc_zero (F : ℝ → ℝ → ℝ) (T α : ℝ)
    (X Y : ℕ → ℝ) :
    fractionalKolmogorovLogInc F T α X Y 0 = 0 := by
  unfold fractionalKolmogorovLogInc; rfl

/-- Unfolding of `fractionalKolmogorovLogInc` at a successor index `n + 1`. -/
theorem fractionalKolmogorovLogInc_succ (F : ℝ → ℝ → ℝ) (T α : ℝ)
    (X Y : ℕ → ℝ) (n : ℕ) :
    fractionalKolmogorovLogInc F T α X Y (n + 1) =
      T ^ α / Real.Gamma α * F (X (n + 1)) (Y (n + 1)) +
        T ^ α / Real.Gamma α *
          ∑ k ∈ Finset.Icc 1 n, F (X k) (Y k) * memoryKernel α (n + 1 - k) := by
  unfold fractionalKolmogorovLogInc; rfl

/-- Formula for `fractionalKolmogorovLogInc` at any positive step index $n \ge 1$. -/
theorem fractionalKolmogorovLogInc_of_pos (F : ℝ → ℝ → ℝ) (T α : ℝ)
    (X Y : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    fractionalKolmogorovLogInc F T α X Y n =
      T ^ α / Real.Gamma α * F (X n) (Y n) +
        T ^ α / Real.Gamma α *
          ∑ k ∈ Finset.Icc 1 (n - 1), F (X k) (Y k) * memoryKernel α (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add_one]
  exact fractionalKolmogorovLogInc_succ F T α X Y m

/-- At the memoryless order $\alpha = 1$, `fractionalKolmogorovLogInc` reduces to $0$ at $n = 0$
and $T F(X_n, Y_n)$ for $n \ge 1$. -/
@[simp, grind =] theorem fractionalKolmogorovLogInc_one (F : ℝ → ℝ → ℝ) (T : ℝ)
    (X Y : ℕ → ℝ) (n : ℕ) :
    fractionalKolmogorovLogInc F T 1 X Y n =
      if n = 0 then 0 else T * F (X n) (Y n) := by
  cases n with
  | zero => simp
  | succ m => simp [fractionalKolmogorovLogInc_succ]

/-- `fractionalKolmogorovLogInc` at step $n$ depends only on the orbit values $(X_k, Y_k)$
for $1 \le k \le n$. -/
theorem fractionalKolmogorovLogInc_congr (F : ℝ → ℝ → ℝ) (T α : ℝ)
    {X₁ Y₁ X₂ Y₂ : ℕ → ℝ} {n : ℕ}
    (hX : ∀ k ∈ Finset.Icc 1 n, X₁ k = X₂ k)
    (hY : ∀ k ∈ Finset.Icc 1 n, Y₁ k = Y₂ k) :
    fractionalKolmogorovLogInc F T α X₁ Y₁ n =
      fractionalKolmogorovLogInc F T α X₂ Y₂ n := by
  cases n with
  | zero => rfl
  | succ m =>
      simp only [fractionalKolmogorovLogInc_succ]
      have hm : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      rw [hX (m + 1) hm, hY (m + 1) hm]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ∈ Finset.Icc 1 (m + 1) := by
        rw [Finset.mem_Icc] at hk ⊢
        omega
      rw [hX k hkm, hY k hkm]

private noncomputable def fractionalKolmogorovPrefix (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) : ℕ → ℕ → ℝ × ℝ
  | 0 => fun _ ↦ (x₀, y₀)
  | n + 1 =>
      let hist := fractionalKolmogorovPrefix F₁ F₂ T α₁ α₂ x₀ y₀ n
      let prev := hist n
      let X := fun k ↦ (hist k).1
      let Y := fun k ↦ (hist k).2
      let next :=
        (prev.1 * Real.exp (fractionalKolmogorovLogInc F₁ T α₁ X Y n),
         prev.2 * Real.exp (fractionalKolmogorovLogInc F₂ T α₂ X Y n))
      fun k ↦ if k ≤ n then hist k else next

private theorem fractionalKolmogorovPrefix_of_le (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) {k n m : ℕ} (hkn : k ≤ n) (hnm : n ≤ m) :
    fractionalKolmogorovPrefix F₁ F₂ T α₁ α₂ x₀ y₀ m k =
      fractionalKolmogorovPrefix F₁ F₂ T α₁ α₂ x₀ y₀ n k := by
  induction hnm with
  | refl => rfl
  | @step m hnm ih =>
      simp only [fractionalKolmogorovPrefix, Nat.le_trans hkn hnm, ↓reduceIte, ih]

/-- Recursive discrete-time orbit $(X_n, Y_n)_{n \ge 0}$ generated by the fractional Kolmogorov
map with periodic kicks of period $T$, memory orders $\alpha_1, \alpha_2$, growth rates
$F_1, F_2$, and initial state $(x_0, y_0)$. -/
noncomputable def fractionalKolmogorovOrbit (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) (n : ℕ) : ℝ × ℝ :=
  fractionalKolmogorovPrefix F₁ F₂ T α₁ α₂ x₀ y₀ n n

/-- Initial state $(X_0, Y_0) = (x_0, y_0)$ of `fractionalKolmogorovOrbit`. -/
@[simp, grind =] theorem fractionalKolmogorovOrbit_zero (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) :
    fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ 0 = (x₀, y₀) := by
  unfold fractionalKolmogorovOrbit fractionalKolmogorovPrefix; rfl

/-- One-step recurrence for `fractionalKolmogorovOrbit` at index `n + 1`. -/
@[simp] theorem fractionalKolmogorovOrbit_succ (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) (n : ℕ) :
    fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ (n + 1) =
      ((fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ n).1 *
          Real.exp (fractionalKolmogorovLogInc F₁ T α₁
            (fun k ↦ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1)
            (fun k ↦ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2) n),
       (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ n).2 *
          Real.exp (fractionalKolmogorovLogInc F₂ T α₂
            (fun k ↦ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1)
            (fun k ↦ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2) n)) := by
  unfold fractionalKolmogorovOrbit
  simp only [fractionalKolmogorovPrefix, Nat.not_le.mpr (Nat.lt_succ_self n), ↓reduceIte]
  have hX : ∀ k ∈ Finset.Icc 1 n,
      (fractionalKolmogorovPrefix F₁ F₂ T α₁ α₂ x₀ y₀ n k).1 =
        (fractionalKolmogorovPrefix F₁ F₂ T α₁ α₂ x₀ y₀ k k).1 := by
    intro k hk
    rw [fractionalKolmogorovPrefix_of_le F₁ F₂ T α₁ α₂ x₀ y₀ le_rfl (Finset.mem_Icc.mp hk).2]
  have hY : ∀ k ∈ Finset.Icc 1 n,
      (fractionalKolmogorovPrefix F₁ F₂ T α₁ α₂ x₀ y₀ n k).2 =
        (fractionalKolmogorovPrefix F₁ F₂ T α₁ α₂ x₀ y₀ k k).2 := by
    intro k hk
    rw [fractionalKolmogorovPrefix_of_le F₁ F₂ T α₁ α₂ x₀ y₀ le_rfl (Finset.mem_Icc.mp hk).2]
  rw [fractionalKolmogorovLogInc_congr F₁ T α₁ hX hY,
    fractionalKolmogorovLogInc_congr F₂ T α₂ hX hY]

/-- At $n = 1$ (just before the first kick at $t = T$), $(X_1, Y_1) = (x_0, y_0)$. -/
theorem fractionalKolmogorovOrbit_one (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) :
    fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ 1 = (x₀, y₀) := by
  simp

/-- Positivity of the discrete prey orbit $X_n > 0$ whenever $x_0 > 0$. -/
theorem fractionalKolmogorovOrbit_fst_pos (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) (hx₀ : 0 < x₀) (n : ℕ) :
    0 < (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ n).1 := by
  induction n with
  | zero => exact hx₀
  | succ m ih =>
      rw [fractionalKolmogorovOrbit_succ]
      exact mul_pos ih (Real.exp_pos _)

/-- Positivity of the discrete predator orbit $Y_n > 0$ whenever $y_0 > 0$. -/
theorem fractionalKolmogorovOrbit_snd_pos (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) (hy₀ : 0 < y₀) (n : ℕ) :
    0 < (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ n).2 := by
  induction n with
  | zero => exact hy₀
  | succ m ih =>
      rw [fractionalKolmogorovOrbit_succ]
      exact mul_pos ih (Real.exp_pos _)

/-! ### Cumulative Volterra Sum Equations and Step-Difference Reduction -/

/-- Cumulative Volterra sum equation (`\eqref{KM-X-4}`) for the prey orbit at every $n \ge 0$:
$$\ln X_n - \ln x_0 = \frac{T^{\alpha_1}}{\Gamma(\alpha_1)}
  \sum_{k=1}^{n-1} F_1(X_k, Y_k) (n - k)^{\alpha_1 - 1}.$$ -/
theorem log_fractionalKolmogorovOrbit_fst_sub_init (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) (hx₀ : 0 < x₀) (n : ℕ) :
    Real.log (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ n).1 - Real.log x₀ =
      (T ^ α₁ / Real.Gamma α₁) *
        ∑ k ∈ Finset.Icc 1 (n - 1),
          F₁ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
             (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2 *
            ((n - k : ℝ) ^ (α₁ - 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
      cases m with
      | zero => simp
      | succ p =>
          set X := fun k ↦ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
          set Y := fun k ↦ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2
          have hpos : 0 < X (p + 1) :=
            fractionalKolmogorovOrbit_fst_pos F₁ F₂ T α₁ α₂ x₀ y₀ hx₀ (p + 1)
          have hstep : Real.log (X (p + 2)) - Real.log (X (p + 1)) =
              fractionalKolmogorovLogInc F₁ T α₁ X Y (p + 1) := by
            have hsucc : X (p + 2) =
                X (p + 1) * Real.exp (fractionalKolmogorovLogInc F₁ T α₁ X Y (p + 1)) := by
              simp [X, Y]
            rw [hsucc, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp,
              add_sub_cancel_left]
          have hdiff : Real.log (X (p + 2)) - Real.log x₀ =
              (Real.log (X (p + 1)) - Real.log x₀) +
                (Real.log (X (p + 2)) - Real.log (X (p + 1))) := by ring
          rw [hdiff, ih, hstep, fractionalKolmogorovLogInc_of_pos F₁ T α₁ X Y (by omega),
            ← mul_add, ← mul_add, ← add_assoc,
            add_comm (∑ k ∈ Finset.Icc 1 (p + 1 - 1),
              F₁ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
                 (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2 * _)]
          change T ^ α₁ / Real.Gamma α₁ *
              (F₁ (X (p + 1)) (Y (p + 1)) +
                ∑ k ∈ Finset.Icc 1 (p + 1 - 1),
                  F₁ (X k) (Y k) * (((p + 1 : ℕ) : ℝ) - (k : ℝ)) ^ (α₁ - 1) +
                ∑ k ∈ Finset.Icc 1 (p + 1 - 1),
                  F₁ (X k) (Y k) * memoryKernel α₁ (((p + 1 : ℕ) : ℝ) - (k : ℝ))) = _
          rw [add_right_comm,
            ← volterraSum_succ_sub α₁ (fun k ↦ F₁ (X k) (Y k)) (by omega : 1 ≤ p + 1),
            sub_add_cancel]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [X, Y]
          push_cast
          ring_nf

/-- Cumulative Volterra sum equation (`\eqref{KM-X-3}`) for the prey orbit at $n + 1$:
$$\ln X_{n+1} - \ln x_0 = \frac{T^{\alpha_1}}{\Gamma(\alpha_1)}
  \sum_{k=1}^{n} F_1(X_k, Y_k) (n + 1 - k)^{\alpha_1 - 1}.$$ -/
theorem log_fractionalKolmogorovOrbit_fst_succ_sub_init (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) (hx₀ : 0 < x₀) (n : ℕ) :
    Real.log (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ (n + 1)).1 - Real.log x₀ =
      (T ^ α₁ / Real.Gamma α₁) *
        ∑ k ∈ Finset.Icc 1 n,
          F₁ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
             (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2 *
            ((n + 1 - k : ℝ) ^ (α₁ - 1)) := by
  rw [log_fractionalKolmogorovOrbit_fst_sub_init F₁ F₂ T α₁ α₂ x₀ y₀ hx₀ (n + 1),
    Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  rfl

/-- Cumulative Volterra sum equation (`\eqref{KM-Y-4}`) for the predator orbit at every $n \ge 0$:
$$\ln Y_n - \ln y_0 = \frac{T^{\alpha_2}}{\Gamma(\alpha_2)}
  \sum_{k=1}^{n-1} F_2(X_k, Y_k) (n - k)^{\alpha_2 - 1}.$$ -/
theorem log_fractionalKolmogorovOrbit_snd_sub_init (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) (hy₀ : 0 < y₀) (n : ℕ) :
    Real.log (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ n).2 - Real.log y₀ =
      (T ^ α₂ / Real.Gamma α₂) *
        ∑ k ∈ Finset.Icc 1 (n - 1),
          F₂ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
             (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2 *
            ((n - k : ℝ) ^ (α₂ - 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
      cases m with
      | zero => simp
      | succ p =>
          set X := fun k ↦ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
          set Y := fun k ↦ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2
          have hpos : 0 < Y (p + 1) :=
            fractionalKolmogorovOrbit_snd_pos F₁ F₂ T α₁ α₂ x₀ y₀ hy₀ (p + 1)
          have hstep : Real.log (Y (p + 2)) - Real.log (Y (p + 1)) =
              fractionalKolmogorovLogInc F₂ T α₂ X Y (p + 1) := by
            have hsucc : Y (p + 2) =
                Y (p + 1) * Real.exp (fractionalKolmogorovLogInc F₂ T α₂ X Y (p + 1)) := by
              simp [X, Y]
            rw [hsucc, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp,
              add_sub_cancel_left]
          have hdiff : Real.log (Y (p + 2)) - Real.log y₀ =
              (Real.log (Y (p + 1)) - Real.log y₀) +
                (Real.log (Y (p + 2)) - Real.log (Y (p + 1))) := by ring
          rw [hdiff, ih, hstep, fractionalKolmogorovLogInc_of_pos F₂ T α₂ X Y (by omega),
            ← mul_add, ← mul_add, ← add_assoc,
            add_comm (∑ k ∈ Finset.Icc 1 (p + 1 - 1),
              F₂ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
                 (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2 * _)]
          change T ^ α₂ / Real.Gamma α₂ *
              (F₂ (X (p + 1)) (Y (p + 1)) +
                ∑ k ∈ Finset.Icc 1 (p + 1 - 1),
                  F₂ (X k) (Y k) * (((p + 1 : ℕ) : ℝ) - (k : ℝ)) ^ (α₂ - 1) +
                ∑ k ∈ Finset.Icc 1 (p + 1 - 1),
                  F₂ (X k) (Y k) * memoryKernel α₂ (((p + 1 : ℕ) : ℝ) - (k : ℝ))) = _
          rw [add_right_comm,
            ← volterraSum_succ_sub α₂ (fun k ↦ F₂ (X k) (Y k)) (by omega : 1 ≤ p + 1),
            sub_add_cancel]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [X, Y]
          push_cast
          ring_nf

/-- Cumulative Volterra sum equation (`\eqref{KM-Y-3}`) for the predator orbit at $n + 1$:
$$\ln Y_{n+1} - \ln y_0 = \frac{T^{\alpha_2}}{\Gamma(\alpha_2)}
  \sum_{k=1}^{n} F_2(X_k, Y_k) (n + 1 - k)^{\alpha_2 - 1}.$$ -/
theorem log_fractionalKolmogorovOrbit_snd_succ_sub_init (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) (hy₀ : 0 < y₀) (n : ℕ) :
    Real.log (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ (n + 1)).2 - Real.log y₀ =
      (T ^ α₂ / Real.Gamma α₂) *
        ∑ k ∈ Finset.Icc 1 n,
          F₂ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
             (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2 *
            ((n + 1 - k : ℝ) ^ (α₂ - 1)) := by
  rw [log_fractionalKolmogorovOrbit_snd_sub_init F₁ F₂ T α₁ α₂ x₀ y₀ hy₀ (n + 1),
    Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  rfl

/-- Step-difference derivation of `\eqref{KM-X-5}`–`\eqref{KM-Y-5}` from the cumulative Volterra
sum equations `\eqref{KM-X-3}`–`\eqref{KM-Y-4}` via `volterraSum_succ_sub`. -/
theorem log_sub_eq_fractionalKolmogorovLogInc_of_volterraSum
    (F : ℝ → ℝ → ℝ) (T α z₀ : ℝ) (X Y Z : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (h_succ : Real.log (Z (n + 1)) - Real.log z₀ =
      (T ^ α / Real.Gamma α) *
        ∑ k ∈ Finset.Icc 1 n, F (X k) (Y k) * ((n + 1 - k : ℝ) ^ (α - 1)))
    (h_curr : Real.log (Z n) - Real.log z₀ =
      (T ^ α / Real.Gamma α) *
        ∑ k ∈ Finset.Icc 1 (n - 1), F (X k) (Y k) * ((n - k : ℝ) ^ (α - 1))) :
    Real.log (Z (n + 1)) - Real.log (Z n) =
      fractionalKolmogorovLogInc F T α X Y n := by
  have hdiff : Real.log (Z (n + 1)) - Real.log (Z n) =
      (Real.log (Z (n + 1)) - Real.log z₀) - (Real.log (Z n) - Real.log z₀) := by ring
  rw [hdiff, h_succ, h_curr, ← mul_sub,
    volterraSum_succ_sub α (fun k ↦ F (X k) (Y k)) hn,
    fractionalKolmogorovLogInc_of_pos F T α X Y hn, mul_add]

/-! ### Exact Continuous-Time Solutions, Fractional Calculus Verification, and Left Limits -/

/-- Exact continuous-time prey solution $X(t)$ for the generalized Kolmogorov model with periodic
kicks of period $T$, memory orders $\alpha_1, \alpha_2$, growth rates $F_1, F_2$, and initial
state $(x_0, y_0)$ (`\eqref{KM-X-2}`). -/
noncomputable def fractionalKolmogorovPreySol (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ t : ℝ) : ℝ :=
  x₀ * Real.exp
    ((T / Real.Gamma α₁) *
      ∑ k ∈ Finset.Icc 1 (Nat.floor (t / T)),
        F₁ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
           (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2 *
          shiftedImpulseKernel k T α₁ t)

/-- Exact continuous-time predator solution $Y(t)$ for the generalized Kolmogorov model with
periodic kicks of period $T$, memory orders $\alpha_1, \alpha_2$, growth rates $F_1, F_2$, and
initial state $(x_0, y_0)$ (`\eqref{KM-Y-2}`). -/
noncomputable def fractionalKolmogorovPredatorSol (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ t : ℝ) : ℝ :=
  y₀ * Real.exp
    ((T / Real.Gamma α₂) *
      ∑ k ∈ Finset.Icc 1 (Nat.floor (t / T)),
        F₂ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
           (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2 *
          shiftedImpulseKernel k T α₂ t)

/-- Strict positivity of the continuous-time prey solution $X(t) > 0$ when $x_0 > 0$. -/
theorem fractionalKolmogorovPreySol_pos (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ t : ℝ) (hx₀ : 0 < x₀) :
    0 < fractionalKolmogorovPreySol F₁ F₂ T α₁ α₂ x₀ y₀ t :=
  mul_pos hx₀ (Real.exp_pos _)

/-- Strict positivity of the continuous-time predator solution $Y(t) > 0$ when $y_0 > 0$. -/
theorem fractionalKolmogorovPredatorSol_pos (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ t : ℝ) (hy₀ : 0 < y₀) :
    0 < fractionalKolmogorovPredatorSol F₁ F₂ T α₁ α₂ x₀ y₀ t :=
  mul_pos hy₀ (Real.exp_pos _)

/-- Initial value $X(0) = x_0$ of the continuous-time prey solution. -/
@[simp, grind =] theorem fractionalKolmogorovPreySol_zero (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) :
    fractionalKolmogorovPreySol F₁ F₂ T α₁ α₂ x₀ y₀ 0 = x₀ := by
  simp [fractionalKolmogorovPreySol]

/-- Initial value $Y(0) = y_0$ of the continuous-time predator solution. -/
@[simp, grind =] theorem fractionalKolmogorovPredatorSol_zero (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) :
    fractionalKolmogorovPredatorSol F₁ F₂ T α₁ α₂ x₀ y₀ 0 = y₀ := by
  simp [fractionalKolmogorovPredatorSol]

private lemma sum_shiftedImpulseKernel_eq_of_lt {T α t : ℝ} {N : ℕ} (w : ℕ → ℝ)
    (hT : 0 < T) (ht : t < ((N + 1 : ℕ) : ℝ) * T) :
    (∑ k ∈ Finset.Icc 1 (Nat.floor (t / T)), w k * shiftedImpulseKernel k T α t) =
      ∑ k ∈ Finset.Icc 1 N, w k * shiftedImpulseKernel k T α t := by
  have hle : Nat.floor (t / T) ≤ N := by
    by_contra! hgt
    have h0 : 0 ≤ t / T := by
      by_contra hneg
      push Not at hneg
      rw [Nat.floor_of_nonpos hneg.le] at hgt
      omega
    have h1 : ((N + 1 : ℕ) : ℝ) ≤ (Nat.floor (t / T) : ℝ) := by exact_mod_cast hgt
    have h2 : (Nat.floor (t / T) : ℝ) ≤ t / T := Nat.floor_le h0
    have h3 : t / T < ((N + 1 : ℕ) : ℝ) := (div_lt_iff₀ hT).mpr ht
    linarith
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun k hk hnot ↦ ?_
  rw [Finset.mem_Icc] at hk hnot
  have hfk : Nat.floor (t / T) + 1 ≤ k := by omega
  have htk : t < (k : ℝ) * T := by
    have h1 : t / T < (Nat.floor (t / T) : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
    have h2 : ((Nat.floor (t / T) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hfk
    push_cast at h2
    exact (div_lt_iff₀ hT).mp (h1.trans_le h2)
  rw [shiftedImpulseKernel_of_lt htk, mul_zero]

/-- On the open inter-kick interval $(nT, (n+1)T)$, the logarithm of the prey solution satisfies
`\eqref{KM-X-2}`:
$$\ln X(t) - \ln x_0 = \frac{T}{\Gamma(\alpha_1)}
  \sum_{k=1}^n F_1(X_k, Y_k) (t - kT)^{\alpha_1 - 1}.$$ -/
theorem log_fractionalKolmogorovPreySol_sub_init_of_mem_Ioo (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ t : ℝ) {n : ℕ} (hT : 0 < T) (hx₀ : 0 < x₀)
    (ht : t ∈ Ioo ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    Real.log (fractionalKolmogorovPreySol F₁ F₂ T α₁ α₂ x₀ y₀ t) - Real.log x₀ =
      (T / Real.Gamma α₁) *
        ∑ k ∈ Finset.Icc 1 n,
          F₁ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
             (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2 *
            ((t - (k : ℝ) * T) ^ (α₁ - 1)) := by
  unfold fractionalKolmogorovPreySol
  rw [Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp, add_sub_cancel_left,
    sum_shiftedImpulseKernel_eq_of_lt _ hT ht.2]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : (k : ℝ) * T < t := by
    have hle : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    exact (mul_le_mul_of_nonneg_right hle hT.le).trans_lt ht.1
  rw [shiftedImpulseKernel_of_gt hkt]

/-- On the open inter-kick interval $(nT, (n+1)T)$, the logarithm of the predator solution
satisfies `\eqref{KM-Y-2}`:
$$\ln Y(t) - \ln y_0 = \frac{T}{\Gamma(\alpha_2)}
  \sum_{k=1}^n F_2(X_k, Y_k) (t - kT)^{\alpha_2 - 1}.$$ -/
theorem log_fractionalKolmogorovPredatorSol_sub_init_of_mem_Ioo (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ t : ℝ) {n : ℕ} (hT : 0 < T) (hy₀ : 0 < y₀)
    (ht : t ∈ Ioo ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    Real.log (fractionalKolmogorovPredatorSol F₁ F₂ T α₁ α₂ x₀ y₀ t) - Real.log y₀ =
      (T / Real.Gamma α₂) *
        ∑ k ∈ Finset.Icc 1 n,
          F₂ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
             (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2 *
            ((t - (k : ℝ) * T) ^ (α₂ - 1)) := by
  unfold fractionalKolmogorovPredatorSol
  rw [Real.log_mul hy₀.ne' (Real.exp_pos _).ne', Real.log_exp, add_sub_cancel_left,
    sum_shiftedImpulseKernel_eq_of_lt _ hT ht.2]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : (k : ℝ) * T < t := by
    have hle : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    exact (mul_le_mul_of_nonneg_right hle hT.le).trans_lt ht.1
  rw [shiftedImpulseKernel_of_gt hkt]

/-- At kick time $t = kT$ ($k \ge 1$, $\alpha_1 < 1$), the continuous-time prey solution evaluates
to the $k$-th discrete orbit state $X_k$. -/
theorem fractionalKolmogorovPreySol_kick (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T) (hα₁ : α₁ < 1) (hx₀ : 0 < x₀) :
    fractionalKolmogorovPreySol F₁ F₂ T α₁ α₂ x₀ y₀ ((k : ℝ) * T) =
      (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfloor : Nat.floor ((((m + 1 : ℕ) : ℝ) * T) / T) = m + 1 := by
    rw [mul_div_cancel_right₀ _ hT.ne', Nat.floor_natCast]
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
  have hsum : (∑ j ∈ Finset.Icc 1 (Nat.floor ((((m + 1 : ℕ) : ℝ) * T) / T)),
        F₁ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ j).1
           (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ j).2 *
          shiftedImpulseKernel j T α₁ (((m + 1 : ℕ) : ℝ) * T)) =
      T ^ (α₁ - 1) * ∑ j ∈ Finset.Icc 1 m,
        F₁ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ j).1
           (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ j).2 *
          (((m + 1 : ℕ) - j : ℝ) ^ (α₁ - 1)) := by
    rw [hfloor, hIcc, Finset.sum_insert hnot]
    have hzero : shiftedImpulseKernel (m + 1) T α₁ (((m + 1 : ℕ) : ℝ) * T) = 0 := by
      rw [shiftedImpulseKernel_def]
      simp [Real.zero_rpow (by linarith : α₁ - 1 ≠ 0)]
    rw [hzero, mul_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < m + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
    have hjt : (j : ℝ) * T < ((m + 1 : ℕ) : ℝ) * T :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hjk) hT
    have hkj_nonneg : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - (j : ℝ) := by
      have : (j : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hjk.le
      linarith
    rw [shiftedImpulseKernel_of_gt hjt,
      show ((m + 1 : ℕ) : ℝ) * T - (j : ℝ) * T = (((m + 1 : ℕ) : ℝ) - (j : ℝ)) * T by ring,
      Real.mul_rpow hkj_nonneg hT.le]
    ring
  have hlog : Real.log (fractionalKolmogorovPreySol F₁ F₂ T α₁ α₂ x₀ y₀ (((m + 1 : ℕ) : ℝ) * T)) =
      Real.log (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ (m + 1)).1 := by
    have hsub := log_fractionalKolmogorovOrbit_fst_sub_init F₁ F₂ T α₁ α₂ x₀ y₀ hx₀ (m + 1)
    simp only [Nat.add_sub_cancel] at hsub
    unfold fractionalKolmogorovPreySol
    rw [Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp, hsum, ← mul_assoc,
      div_mul_eq_mul_div, Real.rpow_sub_one hT.ne', mul_div_cancel₀ _ hT.ne']
    linarith
  have hpos1 := fractionalKolmogorovPreySol_pos F₁ F₂ T α₁ α₂ x₀ y₀ (((m + 1 : ℕ) : ℝ) * T) hx₀
  have hpos2 := fractionalKolmogorovOrbit_fst_pos F₁ F₂ T α₁ α₂ x₀ y₀ hx₀ (m + 1)
  rw [← Real.exp_log hpos1, hlog, Real.exp_log hpos2]

/-- At kick time $t = kT$ ($k \ge 1$, $\alpha_2 < 1$), the continuous-time predator solution
evaluates to the $k$-th discrete orbit state $Y_k$. -/
theorem fractionalKolmogorovPredatorSol_kick (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T) (hα₂ : α₂ < 1) (hy₀ : 0 < y₀) :
    fractionalKolmogorovPredatorSol F₁ F₂ T α₁ α₂ x₀ y₀ ((k : ℝ) * T) =
      (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfloor : Nat.floor ((((m + 1 : ℕ) : ℝ) * T) / T) = m + 1 := by
    rw [mul_div_cancel_right₀ _ hT.ne', Nat.floor_natCast]
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
  have hsum : (∑ j ∈ Finset.Icc 1 (Nat.floor ((((m + 1 : ℕ) : ℝ) * T) / T)),
        F₂ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ j).1
           (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ j).2 *
          shiftedImpulseKernel j T α₂ (((m + 1 : ℕ) : ℝ) * T)) =
      T ^ (α₂ - 1) * ∑ j ∈ Finset.Icc 1 m,
        F₂ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ j).1
           (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ j).2 *
          (((m + 1 : ℕ) - j : ℝ) ^ (α₂ - 1)) := by
    rw [hfloor, hIcc, Finset.sum_insert hnot]
    have hzero : shiftedImpulseKernel (m + 1) T α₂ (((m + 1 : ℕ) : ℝ) * T) = 0 := by
      rw [shiftedImpulseKernel_def]
      simp [Real.zero_rpow (by linarith : α₂ - 1 ≠ 0)]
    rw [hzero, mul_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < m + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
    have hjt : (j : ℝ) * T < ((m + 1 : ℕ) : ℝ) * T :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hjk) hT
    have hkj_nonneg : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - (j : ℝ) := by
      have : (j : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hjk.le
      linarith
    rw [shiftedImpulseKernel_of_gt hjt,
      show ((m + 1 : ℕ) : ℝ) * T - (j : ℝ) * T = (((m + 1 : ℕ) : ℝ) - (j : ℝ)) * T by ring,
      Real.mul_rpow hkj_nonneg hT.le]
    ring
  have hlog :
      Real.log (fractionalKolmogorovPredatorSol F₁ F₂ T α₁ α₂ x₀ y₀ (((m + 1 : ℕ) : ℝ) * T)) =
        Real.log (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ (m + 1)).2 := by
    have hsub := log_fractionalKolmogorovOrbit_snd_sub_init F₁ F₂ T α₁ α₂ x₀ y₀ hy₀ (m + 1)
    simp only [Nat.add_sub_cancel] at hsub
    unfold fractionalKolmogorovPredatorSol
    rw [Real.log_mul hy₀.ne' (Real.exp_pos _).ne', Real.log_exp, hsum, ← mul_assoc,
      div_mul_eq_mul_div, Real.rpow_sub_one hT.ne', mul_div_cancel₀ _ hT.ne']
    linarith
  have hpos1 := fractionalKolmogorovPredatorSol_pos F₁ F₂ T α₁ α₂ x₀ y₀ (((m + 1 : ℕ) : ℝ) * T) hy₀
  have hpos2 := fractionalKolmogorovOrbit_snd_pos F₁ F₂ T α₁ α₂ x₀ y₀ hy₀ (m + 1)
  rw [← Real.exp_log hpos1, hlog, Real.exp_log hpos2]

/-- Left-limit convergence (`\eqref{XYn}`) of the continuous-time prey solution at kick time
$kT$ ($k \ge 1$): $\lim_{t \to (kT)^-} X(t) = X_k$. -/
theorem tendsto_fractionalKolmogorovPreySol_nhdsLT_kick (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T) (hx₀ : 0 < x₀) :
    Tendsto (fractionalKolmogorovPreySol F₁ F₂ T α₁ α₂ x₀ y₀)
      (𝓝[<] ((k : ℝ) * T))
      (𝓝 (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1) := by
  set w := fun j ↦
    F₁ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ j).1
       (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ j).2
  have hlim := tendsto_drift_add_impulses_nhdsLT (α := α₁) (T := T) (c₀ := 0)
    (c₁ := T / Real.Gamma α₁) (k := k) (N := k - 1) w hk le_rfl hT
  simp only [zero_mul, zero_div, zero_add] at hlim
  have hev : (fun t ↦ (T / Real.Gamma α₁) *
        ∑ j ∈ Finset.Icc 1 (k - 1), w j * shiftedImpulseKernel j T α₁ t) =ᶠ[
      𝓝[<] ((k : ℝ) * T)]
      fun t ↦ (T / Real.Gamma α₁) *
        ∑ j ∈ Finset.Icc 1 (Nat.floor (t / T)), w j * shiftedImpulseKernel j T α₁ t := by
    have hmem : Ioo (((k - 1 : ℕ) : ℝ) * T) ((k : ℝ) * T) ∈ 𝓝[<] ((k : ℝ) * T) := by
      refine Ioo_mem_nhdsLT ?_
      have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
      exact mul_lt_mul_of_pos_right hlt hT
    filter_upwards [hmem] with t ht
    have ht' : t < ((k - 1 + 1 : ℕ) : ℝ) * T := by
      have : k - 1 + 1 = k := by omega
      simpa [this] using ht.2
    rw [sum_shiftedImpulseKernel_eq_of_lt w hT ht']
  have hlim' := hlim.congr' hev
  have hexp : Tendsto (fun t ↦ x₀ * Real.exp
      ((T / Real.Gamma α₁) *
        ∑ j ∈ Finset.Icc 1 (Nat.floor (t / T)), w j * shiftedImpulseKernel j T α₁ t))
      (𝓝[<] ((k : ℝ) * T))
      (𝓝 (x₀ * Real.exp
        ((T / Real.Gamma α₁) * T ^ (α₁ - 1) *
          ∑ j ∈ Finset.Icc 1 (k - 1), w j * ((k - j : ℝ) ^ (α₁ - 1))))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp hlim').const_mul x₀
  have hval : x₀ * Real.exp
      ((T / Real.Gamma α₁) * T ^ (α₁ - 1) *
        ∑ j ∈ Finset.Icc 1 (k - 1), w j * ((k - j : ℝ) ^ (α₁ - 1))) =
      (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1 := by
    have hsub := log_fractionalKolmogorovOrbit_fst_sub_init F₁ F₂ T α₁ α₂ x₀ y₀ hx₀ k
    have hpos := fractionalKolmogorovOrbit_fst_pos F₁ F₂ T α₁ α₂ x₀ y₀ hx₀ k
    rw [div_mul_eq_mul_div, Real.rpow_sub_one hT.ne', mul_div_cancel₀ _ hT.ne']
    have heq : (T ^ α₁ / Real.Gamma α₁) *
        ∑ j ∈ Finset.Icc 1 (k - 1), w j * ((k - j : ℝ) ^ (α₁ - 1)) =
        Real.log (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1 - Real.log x₀ := hsub.symm
    rw [heq, Real.exp_sub, Real.exp_log hpos, Real.exp_log hx₀, mul_div_cancel₀ _ hx₀.ne']
  rw [← hval]
  exact hexp

/-- Left-limit convergence (`\eqref{XYn}`) of the continuous-time predator solution at kick time
$kT$ ($k \ge 1$): $\lim_{t \to (kT)^-} Y(t) = Y_k$. -/
theorem tendsto_fractionalKolmogorovPredatorSol_nhdsLT_kick (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T) (hy₀ : 0 < y₀) :
    Tendsto (fractionalKolmogorovPredatorSol F₁ F₂ T α₁ α₂ x₀ y₀)
      (𝓝[<] ((k : ℝ) * T))
      (𝓝 (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2) := by
  set w := fun j ↦
    F₂ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ j).1
       (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ j).2
  have hlim := tendsto_drift_add_impulses_nhdsLT (α := α₂) (T := T) (c₀ := 0)
    (c₁ := T / Real.Gamma α₂) (k := k) (N := k - 1) w hk le_rfl hT
  simp only [zero_mul, zero_div, zero_add] at hlim
  have hev : (fun t ↦ (T / Real.Gamma α₂) *
        ∑ j ∈ Finset.Icc 1 (k - 1), w j * shiftedImpulseKernel j T α₂ t) =ᶠ[
      𝓝[<] ((k : ℝ) * T)]
      fun t ↦ (T / Real.Gamma α₂) *
        ∑ j ∈ Finset.Icc 1 (Nat.floor (t / T)), w j * shiftedImpulseKernel j T α₂ t := by
    have hmem : Ioo (((k - 1 : ℕ) : ℝ) * T) ((k : ℝ) * T) ∈ 𝓝[<] ((k : ℝ) * T) := by
      refine Ioo_mem_nhdsLT ?_
      have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
      exact mul_lt_mul_of_pos_right hlt hT
    filter_upwards [hmem] with t ht
    have ht' : t < ((k - 1 + 1 : ℕ) : ℝ) * T := by
      have : k - 1 + 1 = k := by omega
      simpa [this] using ht.2
    rw [sum_shiftedImpulseKernel_eq_of_lt w hT ht']
  have hlim' := hlim.congr' hev
  have hexp : Tendsto (fun t ↦ y₀ * Real.exp
      ((T / Real.Gamma α₂) *
        ∑ j ∈ Finset.Icc 1 (Nat.floor (t / T)), w j * shiftedImpulseKernel j T α₂ t))
      (𝓝[<] ((k : ℝ) * T))
      (𝓝 (y₀ * Real.exp
        ((T / Real.Gamma α₂) * T ^ (α₂ - 1) *
          ∑ j ∈ Finset.Icc 1 (k - 1), w j * ((k - j : ℝ) ^ (α₂ - 1))))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp hlim').const_mul y₀
  have hval : y₀ * Real.exp
      ((T / Real.Gamma α₂) * T ^ (α₂ - 1) *
        ∑ j ∈ Finset.Icc 1 (k - 1), w j * ((k - j : ℝ) ^ (α₂ - 1))) =
      (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2 := by
    have hsub := log_fractionalKolmogorovOrbit_snd_sub_init F₁ F₂ T α₁ α₂ x₀ y₀ hy₀ k
    have hpos := fractionalKolmogorovOrbit_snd_pos F₁ F₂ T α₁ α₂ x₀ y₀ hy₀ k
    rw [div_mul_eq_mul_div, Real.rpow_sub_one hT.ne', mul_div_cancel₀ _ hT.ne']
    have heq : (T ^ α₂ / Real.Gamma α₂) *
        ∑ j ∈ Finset.Icc 1 (k - 1), w j * ((k - j : ℝ) ^ (α₂ - 1)) =
        Real.log (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2 - Real.log y₀ := hsub.symm
    rw [heq, Real.exp_sub, Real.exp_log hpos, Real.exp_log hy₀, mul_div_cancel₀ _ hy₀.ne']
  rw [← hval]
  exact hexp

/-- Fractional Volterra kick-integral equation (`\eqref{KM-X-1}` with the corrected $F_1$
index) satisfied by the continuous-time prey solution on $(nT, (n+1)T)$. -/
theorem log_fractionalKolmogorovPreySol_eq_rlKickIntegral (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ t : ℝ) {n : ℕ} (hT : 0 < T) (hα₁ : α₁ < 1) (hα₂ : α₂ < 1)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (ht : t ∈ Ioo ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    Real.log (fractionalKolmogorovPreySol F₁ F₂ T α₁ α₂ x₀ y₀ t) - Real.log x₀ =
      riemannLiouvilleKickIntegral α₁ T
        (fun τ ↦ F₁ (fractionalKolmogorovPreySol F₁ F₂ T α₁ α₂ x₀ y₀ τ)
                    (fractionalKolmogorovPredatorSol F₁ F₂ T α₁ α₂ x₀ y₀ τ)) t := by
  rw [log_fractionalKolmogorovPreySol_sub_init_of_mem_Ioo F₁ F₂ T α₁ α₂ x₀ y₀ t hT hx₀ ht,
    riemannLiouvilleKickIntegral_eq_sum hT ht.1 ht.2.le]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [fractionalKolmogorovPreySol_kick F₁ F₂ T α₁ α₂ x₀ y₀ hk1 hT hα₁ hx₀,
    fractionalKolmogorovPredatorSol_kick F₁ F₂ T α₁ α₂ x₀ y₀ hk1 hT hα₂ hy₀]

/-- Fractional Volterra kick-integral equation (`\eqref{KM-Y-1}` with the corrected $F_2$
index) satisfied by the continuous-time predator solution on $(nT, (n+1)T)$. -/
theorem log_fractionalKolmogorovPredatorSol_eq_rlKickIntegral (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ t : ℝ) {n : ℕ} (hT : 0 < T) (hα₁ : α₁ < 1) (hα₂ : α₂ < 1)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (ht : t ∈ Ioo ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    Real.log (fractionalKolmogorovPredatorSol F₁ F₂ T α₁ α₂ x₀ y₀ t) - Real.log y₀ =
      riemannLiouvilleKickIntegral α₂ T
        (fun τ ↦ F₂ (fractionalKolmogorovPreySol F₁ F₂ T α₁ α₂ x₀ y₀ τ)
                    (fractionalKolmogorovPredatorSol F₁ F₂ T α₁ α₂ x₀ y₀ τ)) t := by
  rw [log_fractionalKolmogorovPredatorSol_sub_init_of_mem_Ioo F₁ F₂ T α₁ α₂ x₀ y₀ t hT hy₀ ht,
    riemannLiouvilleKickIntegral_eq_sum hT ht.1 ht.2.le]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [fractionalKolmogorovPreySol_kick F₁ F₂ T α₁ α₂ x₀ y₀ hk1 hT hα₁ hx₀,
    fractionalKolmogorovPredatorSol_kick F₁ F₂ T α₁ α₂ x₀ y₀ hk1 hT hα₂ hy₀]

/-- Inter-kick annihilation of the order-$\alpha_1$ Riemann–Liouville fractional derivative of
$\ln X(s) - \ln x_0$ on $(nT, (n+1)T)$ (`\eqref{EQ-PP-F1a}`). -/
theorem rlDeriv_log_fractionalKolmogorovPreySol_sub_init (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ t : ℝ) {n : ℕ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hT : 0 < T) (hx₀ : 0 < x₀)
    (ht : t ∈ Ioo ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    riemannLiouvilleDeriv α₁ 0
      (fun s ↦ Real.log (fractionalKolmogorovPreySol F₁ F₂ T α₁ α₂ x₀ y₀ s) - Real.log x₀)
      t = 0 := by
  set w := fun k ↦
    F₁ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
       (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2
  have hrl := rlDeriv_drift_add_impulses (α := α₁) (T := T) (c₀ := 0)
    (c₁ := T / Real.Gamma α₁) (n := n) (N := n) w hα₁0 hα₁1 hT le_rfl ht.1 ht.2
  simp only [zero_mul, zero_div, zero_add] at hrl
  rw [riemannLiouvilleDeriv_def] at hrl ⊢
  have hev : (fun y ↦ riemannLiouvilleIntegral (1 - α₁) 0
      (fun s ↦ Real.log (fractionalKolmogorovPreySol F₁ F₂ T α₁ α₂ x₀ y₀ s) - Real.log x₀) y) =ᶠ[
      𝓝 t]
      fun y ↦ riemannLiouvilleIntegral (1 - α₁) 0
        (fun s ↦ (T / Real.Gamma α₁) *
          ∑ k ∈ Finset.Icc 1 n, w k * shiftedImpulseKernel k T α₁ s) y := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    unfold fractionalKolmogorovPreySol
    rw [Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp, add_sub_cancel_left,
      sum_shiftedImpulseKernel_eq_of_lt w hT (hs.2.trans hy.2)]
  exact hev.deriv_eq.trans hrl

/-- Inter-kick annihilation of the order-$\alpha_2$ Riemann–Liouville fractional derivative of
$\ln Y(s) - \ln y_0$ on $(nT, (n+1)T)$ (`\eqref{EQ-PP-F1b}`). -/
theorem rlDeriv_log_fractionalKolmogorovPredatorSol_sub_init (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ t : ℝ) {n : ℕ} (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1)
    (hT : 0 < T) (hy₀ : 0 < y₀)
    (ht : t ∈ Ioo ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    riemannLiouvilleDeriv α₂ 0
      (fun s ↦ Real.log (fractionalKolmogorovPredatorSol F₁ F₂ T α₁ α₂ x₀ y₀ s) - Real.log y₀)
      t = 0 := by
  set w := fun k ↦
    F₂ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
       (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2
  have hrl := rlDeriv_drift_add_impulses (α := α₂) (T := T) (c₀ := 0)
    (c₁ := T / Real.Gamma α₂) (n := n) (N := n) w hα₂0 hα₂1 hT le_rfl ht.1 ht.2
  simp only [zero_mul, zero_div, zero_add] at hrl
  rw [riemannLiouvilleDeriv_def] at hrl ⊢
  have hev : (fun y ↦ riemannLiouvilleIntegral (1 - α₂) 0
      (fun s ↦
        Real.log (fractionalKolmogorovPredatorSol F₁ F₂ T α₁ α₂ x₀ y₀ s) - Real.log y₀) y) =ᶠ[
      𝓝 t]
      fun y ↦ riemannLiouvilleIntegral (1 - α₂) 0
        (fun s ↦ (T / Real.Gamma α₂) *
          ∑ k ∈ Finset.Icc 1 n, w k * shiftedImpulseKernel k T α₂ s) y := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    unfold fractionalKolmogorovPredatorSol
    rw [Real.log_mul hy₀.ne' (Real.exp_pos _).ne', Real.log_exp, add_sub_cancel_left,
      sum_shiftedImpulseKernel_eq_of_lt w hT (hs.2.trans hy.2)]
  exact hev.deriv_eq.trans hrl

/-- Evaluation of the $(1 - \alpha_1)$-order Riemann–Liouville fractional integral of
$\ln X(s) - \ln x_0$ on $(nT, (n+1)T)$, recording the cumulative kick jumps
$T \sum_{k=1}^n F_1(X_k, Y_k)$. -/
theorem rlIntegral_one_sub_log_fractionalKolmogorovPreySol_sub_init (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ t : ℝ) {n : ℕ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hT : 0 < T) (hx₀ : 0 < x₀)
    (ht : t ∈ Ioo ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    riemannLiouvilleIntegral (1 - α₁) 0
      (fun s ↦ Real.log (fractionalKolmogorovPreySol F₁ F₂ T α₁ α₂ x₀ y₀ s) - Real.log x₀) t =
      T * ∑ k ∈ Finset.Icc 1 n,
        F₁ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
           (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2 := by
  set w := fun k ↦
    F₁ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
       (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2
  have hcongr : riemannLiouvilleIntegral (1 - α₁) 0
      (fun s ↦ Real.log (fractionalKolmogorovPreySol F₁ F₂ T α₁ α₂ x₀ y₀ s) - Real.log x₀) t =
      riemannLiouvilleIntegral (1 - α₁) 0
        (fun s ↦ 0 * s ^ α₁ / Real.Gamma (α₁ + 1) +
          (T / Real.Gamma α₁) * ∑ k ∈ Finset.Icc 1 n, w k * shiftedImpulseKernel k T α₁ s) t := by
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    unfold fractionalKolmogorovPreySol
    rw [Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp, add_sub_cancel_left,
      sum_shiftedImpulseKernel_eq_of_lt w hT (hs.2.trans ht.2)]
    ring
  rw [hcongr, rlIntegral_one_sub_drift_add_impulses w hα₁0 hα₁1 hT le_rfl ht.1 ht.2,
    zero_mul, zero_add, div_mul_cancel₀ _ (Real.Gamma_pos_of_pos hα₁0).ne']

/-- Evaluation of the $(1 - \alpha_2)$-order Riemann–Liouville fractional integral of
$\ln Y(s) - \ln y_0$ on $(nT, (n+1)T)$, recording the cumulative kick jumps
$T \sum_{k=1}^n F_2(X_k, Y_k)$. -/
theorem rlIntegral_one_sub_log_fractionalKolmogorovPredatorSol_sub_init (F₁ F₂ : ℝ → ℝ → ℝ)
    (T α₁ α₂ x₀ y₀ t : ℝ) {n : ℕ} (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1)
    (hT : 0 < T) (hy₀ : 0 < y₀)
    (ht : t ∈ Ioo ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) :
    riemannLiouvilleIntegral (1 - α₂) 0
      (fun s ↦ Real.log (fractionalKolmogorovPredatorSol F₁ F₂ T α₁ α₂ x₀ y₀ s) - Real.log y₀)
      t =
      T * ∑ k ∈ Finset.Icc 1 n,
        F₂ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
           (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2 := by
  set w := fun k ↦
    F₂ (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).1
       (fractionalKolmogorovOrbit F₁ F₂ T α₁ α₂ x₀ y₀ k).2
  have hcongr : riemannLiouvilleIntegral (1 - α₂) 0
      (fun s ↦ Real.log (fractionalKolmogorovPredatorSol F₁ F₂ T α₁ α₂ x₀ y₀ s) - Real.log y₀)
      t =
      riemannLiouvilleIntegral (1 - α₂) 0
        (fun s ↦ 0 * s ^ α₂ / Real.Gamma (α₂ + 1) +
          (T / Real.Gamma α₂) * ∑ k ∈ Finset.Icc 1 n, w k * shiftedImpulseKernel k T α₂ s) t := by
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    unfold fractionalKolmogorovPredatorSol
    rw [Real.log_mul hy₀.ne' (Real.exp_pos _).ne', Real.log_exp, add_sub_cancel_left,
      sum_shiftedImpulseKernel_eq_of_lt w hT (hs.2.trans ht.2)]
    ring
  rw [hcongr, rlIntegral_one_sub_drift_add_impulses w hα₂0 hα₂1 hT le_rfl ht.1 ht.2,
    zero_mul, zero_add, div_mul_cancel₀ _ (Real.Gamma_pos_of_pos hα₂0).ne']

/-! ### Memoryless Limit ($\alpha_1, \alpha_2 \to 1^-$) -/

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

/-- In the memoryless limit $\alpha \to 1^-$ (for $T > 0$), the discrete fractional Kolmogorov
logarithmic increment converges to the memoryless kicked Kolmogorov increment $0$ at $n = 0$ and
$T F(X_n, Y_n)$ at $n \ge 1$. -/
theorem tendsto_fractionalKolmogorovLogInc_nhdsLT_one (F : ℝ → ℝ → ℝ) {T : ℝ}
    (hT : 0 < T) (X Y : ℕ → ℝ) (n : ℕ) :
    Tendsto (fun α ↦ fractionalKolmogorovLogInc F T α X Y n)
      (𝓝[<] (1 : ℝ))
      (𝓝 (if n = 0 then 0 else T * F (X n) (Y n))) := by
  cases n with
  | zero => simp
  | succ m =>
      simp only [fractionalKolmogorovLogInc_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte]
      have hTpow : Tendsto (fun α : ℝ ↦ T ^ α) (𝓝[<] (1 : ℝ)) (𝓝 (T ^ (1 : ℝ))) :=
        (Real.continuousAt_const_rpow hT.ne').tendsto.mono_left nhdsWithin_le_nhds
      have hGamma : Tendsto Real.Gamma (𝓝[<] (1 : ℝ)) (𝓝 (Real.Gamma 1)) :=
        (Real.differentiableAt_Gamma (fun k ↦ by linarith)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have hcoeff : Tendsto (fun α : ℝ ↦ T ^ α / Real.Gamma α) (𝓝[<] (1 : ℝ)) (𝓝 T) := by
        have hdiv := hTpow.div hGamma (by simp [Real.Gamma_one])
        rw [Real.rpow_one, Real.Gamma_one, div_one] at hdiv
        exact hdiv
      have hsum : Tendsto
          (fun α : ℝ ↦ ∑ k ∈ Finset.Icc 1 m, F (X k) (Y k) * memoryKernel α (m + 1 - k))
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have hzero : (0 : ℝ) = ∑ k ∈ Finset.Icc 1 m, F (X k) (Y k) * 0 := by simp
        rw [hzero]
        refine tendsto_finset_sum_nhdsLT (Finset.Icc 1 m) _ _ fun k hk ↦ ?_
        have hk_pos : (0 : ℝ) < (m : ℝ) + 1 - (k : ℝ) := by
          have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          linarith
        exact tendsto_const_nhds.mul (tendsto_memoryKernel_nhdsLT_one hk_pos)
      simpa using (hcoeff.mul tendsto_const_nhds).add (hcoeff.mul hsum)

/-! ### Linear Specialization and Non-Coincidence with Generalized Lotka–Volterra -/

/-- Linear Taylor-type growth rate $F(X, Y) = \lambda + a X + b Y$. -/
def linearKolmogorovGrowth (lam a b X Y : ℝ) : ℝ :=
  lam + a * X + b * Y

/-- Definitional unfolding of `linearKolmogorovGrowth`. -/
lemma linearKolmogorovGrowth_def (lam a b X Y : ℝ) :
    linearKolmogorovGrowth lam a b X Y = lam + a * X + b * Y := by
  unfold linearKolmogorovGrowth; rfl

/-- Evaluation of `linearKolmogorovGrowth`. -/
@[simp, grind =] theorem linearKolmogorovGrowth_apply (lam a b X Y : ℝ) :
    linearKolmogorovGrowth lam a b X Y = lam + a * X + b * Y := by
  rw [linearKolmogorovGrowth_def]

/-- Specialization of the prey logarithmic increment under $a_1 = 0$, $\lambda_1 = a$,
$b_1 = -b$ (`\eqref{param}`). -/
theorem linearKolmogorovPreyLogInc_eq (a b T α : ℝ) (X Y : ℕ → ℝ) (n : ℕ) :
    fractionalKolmogorovLogInc (linearKolmogorovGrowth a 0 (-b)) T α X Y (n + 1) =
      (T ^ α / Real.Gamma α) * (a - b * Y (n + 1)) +
        (T ^ α / Real.Gamma α) *
          ∑ k ∈ Finset.Icc 1 n, (a - b * Y k) * memoryKernel α (n + 1 - k) := by
  simp only [fractionalKolmogorovLogInc_succ, linearKolmogorovGrowth_apply, zero_mul, add_zero,
    neg_mul, ← sub_eq_add_neg]

/-- Specialization of the predator logarithmic increment under $b_2 = 0$, $\lambda_2 = -c$,
$a_2 = d$ (`\eqref{param}`). -/
theorem linearKolmogorovPredatorLogInc_eq (c d T β : ℝ) (X Y : ℕ → ℝ) (n : ℕ) :
    fractionalKolmogorovLogInc (linearKolmogorovGrowth (-c) d 0) T β X Y (n + 1) =
      (T ^ β / Real.Gamma β) * (-c + d * X (n + 1)) +
        (T ^ β / Real.Gamma β) *
          ∑ k ∈ Finset.Icc 1 n, (-c + d * X k) * memoryKernel β (n + 1 - k) := by
  simp only [fractionalKolmogorovLogInc_succ, linearKolmogorovGrowth_apply, zero_mul, add_zero]

/-- Non-coincidence of the linear-growth fractional Kolmogorov prey increment (`\eqref{KM-X-5}`
under `\eqref{param}` with $a_1 = b_2 = 0$) with the generalized Lotka–Volterra prey increment
(`\eqref{LVE-X-3F7}`, where the linear drift $a$ acts outside the periodic kicks), witnessed at
$a = b = c = d = T = 1$, $\alpha = \beta = 1/2$, $(x_0, y_0) = (2, 3)$, and $n = 1$. -/
theorem linearKolmogorovPreyLogInc_ne_lotkaVolterra_one :
    let orb := fractionalKolmogorovOrbit
      (linearKolmogorovGrowth 1 0 (-1)) (linearKolmogorovGrowth (-1) 1 0) 1 (1 / 2) (1 / 2) 2 3
    let X := fun k ↦ (orb k).1
    let Y := fun k ↦ (orb k).2
    fractionalKolmogorovLogInc (linearKolmogorovGrowth 1 0 (-1)) 1 (1 / 2) X Y 1 ≠
      (1 * (1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 + 1)) * memoryKernel (1 / 2 + 1) 1 -
        (1 * (1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) * Y 1 +
        (1 * (1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) *
          ∑ k ∈ Finset.Icc 1 0, Y k * memoryKernel (1 / 2) (1 - k) := by
  intro orb X Y h_eq
  have hY1 : Y 1 = 3 := by simp [Y, orb]
  have hG_half_pos : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG_half_ne : Real.Gamma (1 / 2 : ℝ) ≠ 0 := hG_half_pos.ne'
  have hG_three_half : Real.Gamma (1 / 2 + 1 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) :=
    Real.Gamma_add_one (by norm_num)
  have hKM : fractionalKolmogorovLogInc (linearKolmogorovGrowth 1 0 (-1)) 1 (1 / 2) X Y 1 =
      -2 / Real.Gamma (1 / 2) := by
    rw [linearKolmogorovPreyLogInc_eq 1 1 1 (1 / 2) X Y 0, hY1]
    simp only [Real.one_rpow, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, mul_zero,
      add_zero]
    ring
  have hLV :
      (1 * (1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 + 1)) * memoryKernel (1 / 2 + 1) 1 -
        (1 * (1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) * Y 1 +
        (1 * (1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) *
          ∑ k ∈ Finset.Icc 1 0, Y k * memoryKernel (1 / 2) (1 - k) =
      (2 * (2 : ℝ) ^ (1 / 2 : ℝ) - 5) / Real.Gamma (1 / 2) := by
    rw [hY1, hG_three_half, memoryKernel_add_one]
    simp only [Real.one_rpow, one_mul, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty,
      mul_zero, add_zero]
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h11]
    field_simp [hG_half_ne]
    ring
  rw [hKM, hLV, div_eq_div_iff hG_half_ne hG_half_ne] at h_eq
  have h_eq' : -2 = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) - 5 := mul_right_cancel₀ hG_half_ne h_eq
  have hsqrt : 2 * (2 : ℝ) ^ (1 / 2 : ℝ) = 3 := by linarith
  have hsq : (2 * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (3 : ℝ) ^ 2 := congrArg (· ^ 2) hsqrt
  have hrpow : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrpow_nonneg : 0 ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  nlinarith

/-- Non-coincidence of the linear-growth fractional Kolmogorov predator increment (`\eqref{KM-Y-5}`
under `\eqref{param}` with $a_1 = b_2 = 0$) with the generalized Lotka–Volterra predator increment
(`\eqref{LVE-Y-3F7}`, where the linear drift $-c$ acts outside the periodic kicks), witnessed at
$a = b = c = d = T = 1$, $\alpha = \beta = 1/2$, $(x_0, y_0) = (2, 3)$, and $n = 1$. -/
theorem linearKolmogorovPredatorLogInc_ne_lotkaVolterra_one :
    let orb := fractionalKolmogorovOrbit
      (linearKolmogorovGrowth 1 0 (-1)) (linearKolmogorovGrowth (-1) 1 0) 1 (1 / 2) (1 / 2) 2 3
    let X := fun k ↦ (orb k).1
    let Y := fun k ↦ (orb k).2
    fractionalKolmogorovLogInc (linearKolmogorovGrowth (-1) 1 0) 1 (1 / 2) X Y 1 ≠
      -(1 * (1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 + 1)) * memoryKernel (1 / 2 + 1) 1 +
        (1 * (1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) * X 1 +
        (1 * (1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) *
          ∑ k ∈ Finset.Icc 1 0, X k * memoryKernel (1 / 2) (1 - k) := by
  intro orb X Y h_eq
  have hX1 : X 1 = 2 := by simp [X, orb]
  have hG_half_pos : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG_half_ne : Real.Gamma (1 / 2 : ℝ) ≠ 0 := hG_half_pos.ne'
  have hG_three_half : Real.Gamma (1 / 2 + 1 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) :=
    Real.Gamma_add_one (by norm_num)
  have hKM : fractionalKolmogorovLogInc (linearKolmogorovGrowth (-1) 1 0) 1 (1 / 2) X Y 1 =
      1 / Real.Gamma (1 / 2) := by
    rw [linearKolmogorovPredatorLogInc_eq 1 1 1 (1 / 2) X Y 0, hX1]
    simp only [Real.one_rpow, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, mul_zero,
      add_zero]
    ring
  have hLV :
      -(1 * (1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 + 1)) * memoryKernel (1 / 2 + 1) 1 +
        (1 * (1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) * X 1 +
        (1 * (1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) *
          ∑ k ∈ Finset.Icc 1 0, X k * memoryKernel (1 / 2) (1 - k) =
      (4 - 2 * (2 : ℝ) ^ (1 / 2 : ℝ)) / Real.Gamma (1 / 2) := by
    rw [hX1, hG_three_half, memoryKernel_add_one]
    simp only [Real.one_rpow, one_mul, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty,
      mul_zero, add_zero]
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h11]
    field_simp [hG_half_ne]
    ring
  rw [hKM, hLV, div_eq_div_iff hG_half_ne hG_half_ne] at h_eq
  have h_eq' : 1 = 4 - 2 * (2 : ℝ) ^ (1 / 2 : ℝ) := mul_right_cancel₀ hG_half_ne h_eq
  have hsqrt : 2 * (2 : ℝ) ^ (1 / 2 : ℝ) = 3 := by linarith
  have hsq : (2 * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (3 : ℝ) ^ 2 := congrArg (· ^ 2) hsqrt
  have hrpow : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrpow_nonneg : 0 ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  nlinarith

/-! ### Erratum 4: Swapped $F_1 / F_2$ Misprint in `\eqref{KM-X-1}`–`\eqref{KM-Y-1}` -/

/-- Counterexample witnessing that swapping $F_1$ and $F_2$ in `\eqref{KM-X-1}`–`\eqref{KM-Y-1}`
contradicts `\eqref{KM-X-2}`–`\eqref{KM-Y-2}` whenever $F_1(x_0, y_0) \ne F_2(x_0, y_0)$
(illustrated with $F_1 \equiv 1$, $F_2 \equiv 2$, $T = 1$, $\alpha_1 = \alpha_2 = 1/2$,
$x_0 = y_0 = 1$, and $t = 3/2 \in (T, 2T)$). -/
theorem erratum_km_x_1_swapped_F_counterexample :
    let F₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let F₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    let X := fractionalKolmogorovPreySol F₁ F₂ 1 (1 / 2) (1 / 2) 1 1
    let Y := fractionalKolmogorovPredatorSol F₁ F₂ 1 (1 / 2) (1 / 2) 1 1
    Real.log (X (3 / 2)) - Real.log 1 ≠
      riemannLiouvilleKickIntegral (1 / 2) 1 (fun τ ↦ F₂ (X τ) (Y τ)) (3 / 2) ∧
    Real.log (Y (3 / 2)) - Real.log 1 ≠
      riemannLiouvilleKickIntegral (1 / 2) 1 (fun τ ↦ F₁ (X τ) (Y τ)) (3 / 2) := by
  intro F₁ F₂ X Y
  have ht : (3 / 2 : ℝ) ∈ Ioo ((1 : ℕ) * (1 : ℝ)) (((1 + 1 : ℕ) : ℝ) * (1 : ℝ)) := by
    norm_num
  have hsub : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  have hX_lhs : Real.log (X (3 / 2)) - Real.log 1 =
      (1 / Real.Gamma (1 / 2)) * (1 / 2 : ℝ) ^ (1 / 2 - 1 : ℝ) := by
    rw [log_fractionalKolmogorovPreySol_sub_init_of_mem_Ioo F₁ F₂ 1 (1 / 2) (1 / 2) 1 1 (3 / 2)
      zero_lt_one zero_lt_one ht]
    simp only [F₁, Finset.Icc_self, Finset.sum_singleton, mul_one, Nat.cast_one, one_mul, hsub]
  have hX_rhs : riemannLiouvilleKickIntegral (1 / 2) 1 (fun τ ↦ F₂ (X τ) (Y τ)) (3 / 2) =
      (2 / Real.Gamma (1 / 2)) * (1 / 2 : ℝ) ^ (1 / 2 - 1 : ℝ) := by
    rw [riemannLiouvilleKickIntegral_eq_sum zero_lt_one ht.1 ht.2.le]
    simp only [F₂, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, hsub]
    ring
  have hY_lhs : Real.log (Y (3 / 2)) - Real.log 1 =
      (2 / Real.Gamma (1 / 2)) * (1 / 2 : ℝ) ^ (1 / 2 - 1 : ℝ) := by
    rw [log_fractionalKolmogorovPredatorSol_sub_init_of_mem_Ioo F₁ F₂ 1 (1 / 2) (1 / 2) 1 1 (3 / 2)
      zero_lt_one zero_lt_one ht]
    simp only [F₂, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, hsub]
    ring
  have hY_rhs : riemannLiouvilleKickIntegral (1 / 2) 1 (fun τ ↦ F₁ (X τ) (Y τ)) (3 / 2) =
      (1 / Real.Gamma (1 / 2)) * (1 / 2 : ℝ) ^ (1 / 2 - 1 : ℝ) := by
    rw [riemannLiouvilleKickIntegral_eq_sum zero_lt_one ht.1 ht.2.le]
    simp only [F₁, Finset.Icc_self, Finset.sum_singleton, mul_one, Nat.cast_one, one_mul, hsub]
  have hG_pos : 0 < 1 / Real.Gamma (1 / 2 : ℝ) :=
    div_pos zero_lt_one (Real.Gamma_pos_of_pos (by norm_num))
  have hrpow : (1 / 2 : ℝ) ^ (1 / 2 - 1 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  refine ⟨?_, ?_⟩
  · rw [hX_lhs, hX_rhs]
    intro h
    have h12 : 1 / Real.Gamma (1 / 2 : ℝ) = 2 / Real.Gamma (1 / 2 : ℝ) := mul_right_cancel₀ hrpow h
    have h2 : 2 / Real.Gamma (1 / 2 : ℝ) = 2 * (1 / Real.Gamma (1 / 2 : ℝ)) := by ring
    linarith
  · rw [hY_lhs, hY_rhs]
    intro h
    have h21 : 2 / Real.Gamma (1 / 2 : ℝ) = 1 / Real.Gamma (1 / 2 : ℝ) := mul_right_cancel₀ hrpow h
    have h2 : 2 / Real.Gamma (1 / 2 : ℝ) = 2 * (1 / Real.Gamma (1 / 2 : ℝ)) := by ring
    linarith

end Papers.arxiv_2509_18222
