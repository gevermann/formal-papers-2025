module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Yu, Hongjin He, "A Triple-Bregman
   Balanced Primal-Dual Algorithm for Saddle Point Problems", arXiv:2506.07117 (v1),
   https://arxiv.org/abs/2506.07117. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2506.07117/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2506_07117.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Section 4: Improved and Accelerated Variants of TBDA

Formalizes Section 4 (`\label{Sec4}`) of Jintao Yu and Hongjin He, *"A Triple-Bregman Balanced
Primal-Dual Algorithm for Saddle Point Problems"* (`arXiv:2506.07117v1`), under standard Lean
axioms.

## Main declarations
- `improvedBeta_pos`, `improvedTimeSum_pos`, `improvedBeta_div_succ_le`,
  `improvedBeta_succ_closed_form`, `exists_inv_improvedBeta_eq_eventually`,
  `min_mul_le_improvedTimeSum`: schedule bounds for `improvedBeta` and `improvedTimeSum`.
- `improvedErgodicPrimal_mem`, `improvedErgodicDual_mem`, `improved_tbda_ergodic_rate`,
  `improved_tbda_ergodic_rate_of_one_le_beta0`, `improved_tbda_ergodic_rate_of_relStrongConvex`,
  `improved_tbda_order_one_div_N`: ergodic feasibility and `O(1 / N)` primal-dual gap rate.
- `sub_one_div_pow_sub_one_le_one_div_zpow`, `accelErgodicPrimal_mem`, `accelErgodicDual_mem`,
  `accel_tbda_exact_rate`, `accel_tbda_linear_rate`, `accel_tbda_linear_rate_of_relStrongConvex`:
  ergodic feasibility, exact geometric bound, and `O(1 / ω^N)` linear convergence rate.
- `exists_joint_improved_and_accel_tbda_witness`: joint non-vacuity witness on constrained
  `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)` with `A ≠ 0`.

## Source correspondence
Read against `TBDA_0605.tex` (`arXiv:2506.07117v1`):
- Algorithm 2 (`\label{alg2}`, `\eqref{e}`, `\eqref{ubeta}`, `TBDA_0605.tex:779–793`):
  `improvedBeta_pos`, `improvedTimeSum_pos`, `improvedBeta_div_succ_le`,
  `improvedBeta_succ_closed_form`.
- Theorem 4.1 & Remark 4.2 (`\label{thm3}`, `\eqref{eq26}`, `TBDA_0605.tex:796–883`):
  `improvedErgodicPrimal_mem`, `improvedErgodicDual_mem`, `improved_tbda_ergodic_rate`,
  `improved_tbda_ergodic_rate_of_one_le_beta0`, `improved_tbda_ergodic_rate_of_relStrongConvex`,
  `exists_inv_improvedBeta_eq_eventually`, `min_mul_le_improvedTimeSum`,
  `improved_tbda_order_one_div_N`.
- Algorithm 3, Theorem 4.3, Remark 4.4 (`\label{alg3}`, `\eqref{eq:thm4.2-1}`, `\eqref{eq27}`,
  `TBDA_0605.tex:888–993`): `sub_one_div_pow_sub_one_le_one_div_zpow`, `accelErgodicPrimal_mem`,
  `accelErgodicDual_mem`, `accel_tbda_exact_rate`, `accel_tbda_linear_rate`,
  `accel_tbda_linear_rate_of_relStrongConvex`.

## Formalization notes
Read against `arXiv:2506.07117v1` (see `README.md#formalization-notes` for details):
1. Algorithm 2 (`\eqref{ubeta}`, `TBDA_0605.tex:788`): printed `\min` is repaired to `\max` in
   `improvedBeta` so `\beta_k / \beta_{k+1} \le (\mu + \varrho_1) / \mu` (`\eqref{eq32}`) and
   `1 / \beta_k` stabilizes at `p < 2` (Remark 4.2).
2. Theorem 4.1 (`\eqref{eq26}`, `TBDA_0605.tex:806, 856, 872`): `\eqref{eq35}` multiplies
   `\widehat{a}_0` by `1 / \beta_0` (`improved_tbda_ergodic_rate`), implying `\eqref{eq26}` when
   `1 \le \beta_0`; `\eqref{eq36}` weight nonnegativity uses `\varrho_1 \sigma \le \mu`.
3. Theorem 4.3 (`\eqref{eq46}`, `\eqref{eq27}`, `TBDA_0605.tex:914, 968`): weight nonnegativity
   uses `(\omega - 1)\sigma \le 1`, and `\omega^{N - 2}` uses `zpow` `\omega ^ ((N : ℤ) - 2)`.
-/

public section

open Filter Set Optimization
open scoped BigOperators Gradient InnerProductSpace Topology

namespace Papers.arxiv_2506_07117

/-- Every term of `improvedBeta μ ρ₁ p β₀` is strictly positive when `0 < p` and `0 < β₀`. -/
theorem improvedBeta_pos {μ ρ₁ p β₀ : ℝ} (hp : 0 < p) (hβ₀ : 0 < β₀) :
    ∀ k : ℕ, 0 < improvedBeta μ ρ₁ p β₀ k
  | 0 => by simpa using hβ₀
  | _ + 1 => by rw [improvedBeta_succ]; exact lt_of_lt_of_le (one_div_pos.mpr hp) (le_max_right _ _)

/-- Positivity of `improvedTimeSum (improvedBeta μ ρ₁ p β₀) N` for `0 < N`, `0 < p`, `0 < β₀`. -/
theorem improvedTimeSum_pos {μ ρ₁ p β₀ : ℝ} (hp : 0 < p) (hβ₀ : 0 < β₀) {N : ℕ} (hN : 0 < N) :
    0 < improvedTimeSum (improvedBeta μ ρ₁ p β₀) N := by
  rw [improvedTimeSum_apply]
  exact Finset.sum_pos (fun k _ ↦ one_div_pos.mpr (improvedBeta_pos hp hβ₀ (k - 1)))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩

/-- Step-ratio bound `β k / β (k + 1) ≤ (μ + ρ₁) / μ` and `(β k / β (k + 1)) * μ ≤ μ + ρ₁`. -/
theorem improvedBeta_div_succ_le {μ ρ₁ p β₀ : ℝ} (hμ : 0 < μ) (hρ₁ : 0 ≤ ρ₁) (hp : 0 < p)
    (hβ₀ : 0 < β₀) (k : ℕ) :
    improvedBeta μ ρ₁ p β₀ k / improvedBeta μ ρ₁ p β₀ (k + 1) ≤ (μ + ρ₁) / μ ∧
      (improvedBeta μ ρ₁ p β₀ k / improvedBeta μ ρ₁ p β₀ (k + 1)) * μ ≤ μ + ρ₁ := by
  have hmul := (div_le_iff₀ (by linarith : 0 < μ + ρ₁)).mp
    (by rw [improvedBeta_succ]; exact le_max_left _ _ :
      μ * improvedBeta μ ρ₁ p β₀ k / (μ + ρ₁) ≤ improvedBeta μ ρ₁ p β₀ (k + 1))
  have hdiv : improvedBeta μ ρ₁ p β₀ k / improvedBeta μ ρ₁ p β₀ (k + 1) ≤ (μ + ρ₁) / μ := by
    rw [div_le_div_iff₀ (improvedBeta_pos hp hβ₀ (k + 1)) hμ]; linarith
  exact ⟨hdiv, (mul_le_mul_of_nonneg_right hdiv hμ.le).trans_eq (div_mul_cancel₀ _ hμ.ne')⟩

/-- Closed-form expression for `improvedBeta μ ρ₁ p β₀` at `k + 1` (and all `k` if `1 / p ≤ β₀`). -/
theorem improvedBeta_succ_closed_form {μ ρ₁ p β₀ : ℝ} (hμ : 0 < μ) (hρ₁ : 0 ≤ ρ₁) (hp : 0 < p)
    (k : ℕ) :
    improvedBeta μ ρ₁ p β₀ (k + 1) = max ((μ / (μ + ρ₁)) ^ (k + 1) * β₀) (1 / p) ∧
      (1 / p ≤ β₀ → improvedBeta μ ρ₁ p β₀ k = max ((μ / (μ + ρ₁)) ^ k * β₀) (1 / p)) := by
  have hμρ : 0 < μ + ρ₁ := by linarith
  have hsucc : ∀ n : ℕ,
      improvedBeta μ ρ₁ p β₀ (n + 1) = max ((μ / (μ + ρ₁)) ^ (n + 1) * β₀) (1 / p) := fun n ↦ by
    induction n with
    | zero => rw [improvedBeta_succ, improvedBeta_zero, pow_one]; congr 1; ring
    | succ n ih =>
      rw [improvedBeta_succ, ih]; set r := μ / (μ + ρ₁)
      have h3 := mul_le_of_le_one_left (one_div_pos.mpr hp).le
        ((div_le_one hμρ).mpr (by linarith) : r ≤ 1)
      rw [show μ * max (r ^ (n + 1) * β₀) (1 / p) / (μ + ρ₁) =
            r * max (r ^ (n + 1) * β₀) (1 / p) by dsimp [r]; ring,
        mul_max_of_nonneg _ _ (div_nonneg hμ.le hμρ.le),
        show r * (r ^ (n + 1) * β₀) = r ^ (n + 2) * β₀ by rw [pow_succ']; ring,
        max_assoc, max_eq_right h3]
  refine ⟨hsucc k, fun hβ₀ ↦ ?_⟩
  rcases k with _ | k
  · rw [improvedBeta_zero, pow_zero, one_mul, max_eq_left hβ₀]
  · exact hsucc k

/-- Eventual stabilization `1 / improvedBeta μ ρ₁ p β₀ k = p < 2` when `0 < ρ₁` and `0 < p < 2`. -/
theorem exists_inv_improvedBeta_eq_eventually {μ ρ₁ p β₀ : ℝ} (hμ : 0 < μ) (hρ₁ : 0 < ρ₁)
    (hp : 0 < p) (hp2 : p < 2) (hβ₀ : 0 < β₀) :
    ∃ K : ℕ, ∀ k ≥ K, 1 / improvedBeta μ ρ₁ p β₀ k = p ∧ 1 / improvedBeta μ ρ₁ p β₀ k < 2 := by
  have hμρ : 0 < μ + ρ₁ := by linarith
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (div_pos (one_div_pos.mpr hp) hβ₀)
    ((div_lt_one hμρ).mpr (by linarith) : μ / (μ + ρ₁) < 1)
  refine ⟨K₀ + 1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hpow := pow_le_pow_of_le_one (div_nonneg hμ.le hμρ.le) ((div_le_one hμρ).mpr (by linarith))
    (show K₀ ≤ m + 1 by omega)
  have hinv : 1 / improvedBeta μ ρ₁ p β₀ (m + 1) = p := by
    rw [(improvedBeta_succ_closed_form hμ hρ₁.le hp m).1,
      max_eq_right (((lt_div_iff₀ hβ₀).mp (lt_of_le_of_lt hpow hK₀)).le), one_div_one_div]
  exact ⟨hinv, by rw [hinv]; exact hp2⟩

/-- Linear lower bound `min (1 / β₀) p * N ≤ improvedTimeSum (improvedBeta μ ρ₁ p β₀) N`. -/
theorem min_mul_le_improvedTimeSum {μ ρ₁ p β₀ : ℝ} (hμ : 0 < μ) (hρ₁ : 0 ≤ ρ₁) (hp : 0 < p)
    (hβ₀ : 0 < β₀) (N : ℕ) :
    min (1 / β₀) p * (N : ℝ) ≤ improvedTimeSum (improvedBeta μ ρ₁ p β₀) N := by
  have hterm : ∀ j : ℕ, min (1 / β₀) p ≤ 1 / improvedBeta μ ρ₁ p β₀ j := fun j ↦ by
    induction j with
    | zero => rw [improvedBeta_zero]; exact min_le_left _ _
    | succ j ih =>
      have hβj : 0 < improvedBeta μ ρ₁ p β₀ j := improvedBeta_pos hp hβ₀ j
      rw [improvedBeta_succ]
      rcases le_total (μ * improvedBeta μ ρ₁ p β₀ j / (μ + ρ₁)) (1 / p) with hle | hge
      · rw [max_eq_right hle, one_div_one_div]; exact min_le_right _ _
      · rw [max_eq_left hge]; have hμρ : 0 < μ + ρ₁ := by linarith
        exact ih.trans (one_div_le_one_div_of_le (div_pos (mul_pos hμ hβj) hμρ)
          ((div_le_iff₀ hμρ).mpr (by nlinarith)))
  rw [improvedTimeSum_apply]
  exact (le_of_eq (by simp [Finset.sum_const, nsmul_eq_mul, mul_comm])).trans
    (Finset.sum_le_sum fun k _ ↦ hterm (k - 1))

/-- Universal geometric rate inequality `(ω - 1) / (ω ^ N - 1) ≤ 1 / (ω ^ ((N : ℤ) - 2))`. -/
theorem sub_one_div_pow_sub_one_le_one_div_zpow {ω : ℝ} (hω : 1 < ω) {N : ℕ} (hN : 0 < N) :
    (ω - 1) / (ω ^ N - 1) ≤ 1 / (ω ^ ((N : ℤ) - 2)) := by
  have hω_pos : 0 < ω := lt_trans zero_lt_one hω
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | hN2
  · rw [pow_one, div_self (sub_ne_zero.mpr hω.ne'), Nat.cast_one, show (1 : ℤ) - 2 = -1 by norm_num,
      zpow_neg_one, one_div, inv_inv]
    exact hω.le
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, (Nat.sub_add_cancel hN2).symm⟩
    rw [show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega, zpow_natCast]
    have hpow_pos : 0 < ω ^ m := pow_pos hω_pos m
    rw [div_le_div_iff₀ (sub_pos.mpr (one_lt_pow₀ hω (Nat.succ_ne_zero (m + 1)))) hpow_pos]
    change (ω - 1) * ω ^ m ≤ 1 * (ω ^ (m + 2) - 1)
    linarith [one_le_pow₀ hω.le (n := m),
      mul_nonneg (mul_nonneg hpow_pos.le hω_pos.le) (sub_nonneg.mpr hω.le),
      show 1 * (ω ^ (m + 2) - 1) - (ω - 1) * ω ^ m = (ω ^ m - 1) + ω ^ m * ω * (ω - 1) by ring]

private lemma sum_Icc_one_shift {M : Type*} [AddCommMonoid M] (N : ℕ) (h : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 N, h k = ∑ j ∈ Finset.range N, h (j + 1) :=
  Finset.sum_nbij' (· - 1) (· + 1)
    (fun _ hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
    (fun _ hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
    (fun _ hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by omega)
    (fun _ hk ↦ by rw [Finset.mem_Icc] at hk; congr 1; omega)

private lemma sum_Icc_one_sub_one {M : Type*} [AddCommMonoid M] (N : ℕ) (h : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 N, h (k - 1) = ∑ j ∈ Finset.range N, h j := by
  simpa using sum_Icc_one_shift N (fun k ↦ h (k - 1))

private def primalComboWeight (w : ℕ → ℝ) (σ : ℝ) (M j : ℕ) : ℝ :=
  if j < M then w j * (1 + σ) - w (j + 1) * σ else w M * (1 + σ)

private noncomputable def wPrimal {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (w : ℕ → ℝ) (σ : ℝ) (x xBar : ℕ → V) (N : ℕ) : V :=
  (1 / (w 0 * σ + ∑ k ∈ Finset.Icc 1 N, w (k - 1))) •
    ((w 0 * σ) • x 0 + ∑ k ∈ Finset.Icc 1 N, w (k - 1) • xBar k)

private noncomputable def wDual {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (w : ℕ → ℝ) (yTilde : ℕ → V) (N : ℕ) : V :=
  (1 / ∑ k ∈ Finset.Icc 1 N, w (k - 1)) • ∑ k ∈ Finset.Icc 1 N, w (k - 1) • yTilde k

private lemma primalCombo_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (w : ℕ → ℝ) (σ : ℝ)
    (z : ℕ → V) : ∀ M : ℕ,
    (w 0 * σ) • z 0 + ∑ j ∈ Finset.range (M + 1), w j • (z (j + 1) + σ • (z (j + 1) - z j)) =
      ∑ j ∈ Finset.range (M + 1), primalComboWeight w σ M j • z (j + 1)
  | 0 => by simp [primalComboWeight]; module
  | M + 1 => by
    rw [Finset.sum_range_succ (n := M + 1), ← add_assoc, primalCombo_eq w σ z M,
      Finset.sum_range_succ (n := M + 1), Finset.sum_range_succ (n := M),
      Finset.sum_range_succ (n := M),
      show ∑ j ∈ Finset.range M, primalComboWeight w σ M j • z (j + 1) =
          ∑ j ∈ Finset.range M, primalComboWeight w σ (M + 1) j • z (j + 1) from
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.mem_range] at hj; simp [primalComboWeight, hj, Nat.lt_succ_of_lt hj]]
    simp only [primalComboWeight, lt_irrefl, Nat.lt_succ_self, ↓reduceIte]; module

private lemma wPrimal_decomp {V : Type*} [AddCommGroup V] [Module ℝ V] {X : Set V}
    (hX : Convex ℝ X) {w : ℕ → ℝ} {σ : ℝ} (hw_pos : ∀ j : ℕ, 0 < w j) (hσ : 0 ≤ σ)
    (hw_step : ∀ j : ℕ, 0 ≤ w j * (1 + σ) - w (j + 1) * σ) {x xBar : ℕ → V}
    (hx_mem : ∀ k : ℕ, x (k + 1) ∈ X)
    (hxBar : ∀ k : ℕ, xBar (k + 1) = x (k + 1) + σ • (x (k + 1) - x k)) (M : ℕ) :
    let D := w 0 * σ + ∑ k ∈ Finset.Icc 1 (M + 1), w (k - 1)
    0 < D ∧ (∀ j ∈ Finset.range (M + 1), 0 ≤ primalComboWeight w σ M j / D) ∧
      (∑ j ∈ Finset.range (M + 1), primalComboWeight w σ M j / D = 1) ∧
      wPrimal w σ x xBar (M + 1) =
        ∑ j ∈ Finset.range (M + 1), (primalComboWeight w σ M j / D) • x (j + 1) ∧
      wPrimal w σ x xBar (M + 1) ∈ X := by
  intro D; have hS_eq := sum_Icc_one_sub_one (M + 1) w
  have hS_pos : 0 < ∑ k ∈ Finset.Icc 1 (M + 1), w (k - 1) := hS_eq ▸
    Finset.sum_pos (fun j _ ↦ hw_pos j) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
  have hD_pos : 0 < D := by linarith [mul_nonneg (hw_pos 0).le hσ]
  have hα_nn : ∀ j ∈ Finset.range (M + 1), 0 ≤ primalComboWeight w σ M j / D := fun j _ ↦ by
    refine div_nonneg ?_ hD_pos.le; dsimp [primalComboWeight]; split_ifs
    · exact hw_step j
    · exact mul_nonneg (hw_pos M).le (by linarith)
  have h1 := primalCombo_eq (V := ℝ) w σ (fun _ ↦ 1) M
  simp only [sub_self, smul_eq_mul, mul_zero, add_zero, mul_one] at h1
  have hα_sum : ∑ j ∈ Finset.range (M + 1), primalComboWeight w σ M j / D = 1 := by
    rw [← Finset.sum_div, show ∑ j ∈ Finset.range (M + 1), primalComboWeight w σ M j = D by
      dsimp [D]; linarith [h1, hS_eq], div_self hD_pos.ne']
  have hx_eq : wPrimal w σ x xBar (M + 1) =
      ∑ j ∈ Finset.range (M + 1), (primalComboWeight w σ M j / D) • x (j + 1) := by
    dsimp [wPrimal, D]; rw [show ∑ k ∈ Finset.Icc 1 (M + 1), w (k - 1) • xBar k =
      ∑ j ∈ Finset.range (M + 1), w j • xBar (j + 1) by
        simpa using sum_Icc_one_shift (M + 1) (fun k ↦ w (k - 1) • xBar k)]
    simp_rw [hxBar]; rw [primalCombo_eq w σ x M, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]; congr 1; ring
  exact ⟨hD_pos, hα_nn, hα_sum, hx_eq, hx_eq ▸ hX.sum_mem hα_nn hα_sum fun j _ ↦ hx_mem j⟩

private lemma wDual_decomp {V : Type*} [AddCommGroup V] [Module ℝ V] {Y : Set V}
    (hY : Convex ℝ Y) {w : ℕ → ℝ} (hw_pos : ∀ j : ℕ, 0 < w j) {yTilde : ℕ → V}
    (hyt_mem : ∀ k : ℕ, yTilde (k + 1) ∈ Y) (M : ℕ) :
    let S := ∑ k ∈ Finset.Icc 1 (M + 1), w (k - 1)
    0 < S ∧ (∑ j ∈ Finset.range (M + 1), w j / S = 1) ∧
      wDual w yTilde (M + 1) = ∑ j ∈ Finset.range (M + 1), (w j / S) • yTilde (j + 1) ∧
      wDual w yTilde (M + 1) ∈ Y := by
  intro S; have hS_eq : S = ∑ j ∈ Finset.range (M + 1), w j := sum_Icc_one_sub_one (M + 1) w
  have hS_pos : 0 < S := hS_eq ▸
    Finset.sum_pos (fun j _ ↦ hw_pos j) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
  have hsum : ∑ j ∈ Finset.range (M + 1), w j / S = 1 := by
    rw [← Finset.sum_div, ← hS_eq, div_self hS_pos.ne']
  have heq : wDual w yTilde (M + 1) =
      ∑ j ∈ Finset.range (M + 1), (w j / S) • yTilde (j + 1) := by
    dsimp [wDual, S]; rw [show ∑ k ∈ Finset.Icc 1 (M + 1), w (k - 1) • yTilde k =
      ∑ j ∈ Finset.range (M + 1), w j • yTilde (j + 1) by
        simpa using sum_Icc_one_shift (M + 1) (fun k ↦ w (k - 1) • yTilde k), Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]; congr 1; ring
  exact ⟨hS_pos, hsum, heq, heq ▸ hY.sum_mem (fun j _ ↦ div_nonneg (hw_pos j).le hS_pos.le)
    hsum fun j _ ↦ hyt_mem j⟩

private lemma improved_weight_step_nonneg {μ ρ₁ p β₀ σ : ℝ} (hμ : 0 < μ) (hρ₁ : 0 ≤ ρ₁)
    (hp : 0 < p) (hβ₀ : 0 < β₀) (hσ : 0 ≤ σ) (hρσ : ρ₁ * σ ≤ μ) (j : ℕ) :
    0 ≤ (1 / improvedBeta μ ρ₁ p β₀ j) * (1 + σ) -
      (1 / improvedBeta μ ρ₁ p β₀ (j + 1)) * σ := by
  set βj := improvedBeta μ ρ₁ p β₀ j
  have hβj_pos : 0 < βj := improvedBeta_pos hp hβ₀ j; have := hβj_pos.ne'
  have hinv_le : 1 / improvedBeta μ ρ₁ p β₀ (j + 1) ≤ ((μ + ρ₁) / μ) * (1 / βj) :=
    (show 1 / improvedBeta μ ρ₁ p β₀ (j + 1) = (βj / improvedBeta μ ρ₁ p β₀ (j + 1)) * (1 / βj) by
      field_simp).trans_le (mul_le_mul_of_nonneg_right
        (improvedBeta_div_succ_le hμ hρ₁ hp hβ₀ j).1 (one_div_pos.mpr hβj_pos).le)
  have hsub : ((μ + ρ₁) / μ) * σ ≤ 1 + σ := by rw [div_mul_eq_mul_div, div_le_iff₀ hμ]; linarith
  linarith [mul_le_mul_of_nonneg_right hinv_le hσ,
    mul_le_mul_of_nonneg_left hsub (one_div_pos.mpr hβj_pos).le]

private lemma improvedErgodicPrimal_eq_wPrimal {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : ℝ} {β : ℕ → ℝ} (hβ₀ : 0 < β 0) (x xBar : ℕ → V) (N : ℕ) :
    improvedErgodicPrimal σ β x xBar N = wPrimal (fun j ↦ 1 / β j) σ x xBar N := by
  rw [improvedErgodicPrimal_apply, improvedTimeSum_apply]; dsimp [wPrimal]
  have := hβ₀.ne'; set v := ∑ k ∈ Finset.Icc 1 N, (1 / β (k - 1)) • xBar k
  rw [show σ • x 0 + β 0 • v = β 0 • (((1 / β 0) * σ) • x 0 + v) by
    rw [smul_add, smul_smul, show β 0 * (1 / β 0 * σ) = σ by field_simp], smul_smul]
  congr 1; field_simp

private lemma accel_weight_step_nonneg {ω σ : ℝ} (hω : 1 < ω) (hωσ : (ω - 1) * σ ≤ 1) (j : ℕ) :
    0 ≤ ω ^ j * (1 + σ) - ω ^ (j + 1) * σ := by
  rw [show ω ^ j * (1 + σ) - ω ^ (j + 1) * σ = ω ^ j * (1 - (ω - 1) * σ) by ring]
  exact mul_nonneg (pow_pos (lt_trans zero_lt_one hω) j).le (by linarith)

section ErgodicFeasibility

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Set E} {Y : Set F}
  {f : E → ℝ} {g : F → ℝ} {A : E →L[ℝ] F} {φ : F → ℝ} {ψ : E → ℝ} {φ₂ : F → ℝ}
  {x xBar : ℕ → E} {yTilde y : ℕ → F}

/-- Feasibility of `improvedErgodicPrimal` in `X` for every `0 < N` under `ρ₁ * σ ≤ μ`. -/
theorem improvedErgodicPrimal_mem {σ γ μ ρ₁ p β₀ : ℝ} (hX : Convex ℝ X) (hμ : 0 < μ)
    (hρ₁ : 0 ≤ ρ₁) (hp : 0 < p) (hβ₀ : 0 < β₀) (hσ : 0 ≤ σ) (hρσ : ρ₁ * σ ≤ μ)
    (hseq : IsImprovedTBDASeqWithBeta X Y f g A φ ψ φ₂ σ γ μ (improvedBeta μ ρ₁ p β₀) x yTilde
      xBar y) {N : ℕ} (hN : 0 < N) :
    improvedErgodicPrimal σ (improvedBeta μ ρ₁ p β₀) x xBar N ∈ X := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  obtain ⟨_, _, hsteps⟩ := isImprovedTBDASeqWithBeta_iff.mp hseq
  rw [improvedErgodicPrimal_eq_wPrimal (by simpa using hβ₀)]
  exact (wPrimal_decomp hX (fun j ↦ one_div_pos.mpr (improvedBeta_pos hp hβ₀ j)) hσ
    (improved_weight_step_nonneg hμ hρ₁ hp hβ₀ hσ hρσ)
    (fun j ↦ (isTBDAStep_iff.mp (hsteps j)).2.2.1)
    (fun j ↦ (isTBDAStep_iff.mp (hsteps j)).2.2.2.2.1) M).2.2.2.2

/-- Feasibility of `improvedErgodicDual` in `Y` for every `0 < N` when `0 < p` and `0 < β₀`. -/
theorem improvedErgodicDual_mem {σ γ μ ρ₁ p β₀ : ℝ} (hY : Convex ℝ Y) (hp : 0 < p) (hβ₀ : 0 < β₀)
    (hseq : IsImprovedTBDASeqWithBeta X Y f g A φ ψ φ₂ σ γ μ (improvedBeta μ ρ₁ p β₀) x yTilde
      xBar y) {N : ℕ} (hN : 0 < N) :
    improvedErgodicDual (improvedBeta μ ρ₁ p β₀) yTilde N ∈ Y := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  obtain ⟨_, _, hsteps⟩ := isImprovedTBDASeqWithBeta_iff.mp hseq
  rw [improvedErgodicDual_apply, improvedTimeSum_apply]
  exact (wDual_decomp hY (fun j ↦ one_div_pos.mpr (improvedBeta_pos hp hβ₀ j))
    (fun j ↦ (isTBDAStep_iff.mp (hsteps j)).1) M).2.2.2

/-- Feasibility of `accelErgodicPrimal` in `X` for every `0 < N` under `(ω - 1) * σ ≤ 1`. -/
theorem accelErgodicPrimal_mem {σ γ ρ₁ ρ₂ ω : ℝ} (hX : Convex ℝ X) (hω : 1 < ω) (hσ : 0 ≤ σ)
    (hωσ : (ω - 1) * σ ≤ 1)
    (hseq : IsAccelTBDASeq X Y f g A φ ψ φ₂ σ γ ρ₁ ρ₂ ω x yTilde xBar y) {N : ℕ} (hN : 0 < N) :
    accelErgodicPrimal σ ω x xBar N ∈ X := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  obtain ⟨_, _, hsteps⟩ := isTBDASeq_iff.mp (isAccelTBDASeq_iff.mp hseq)
  simpa [accelErgodicPrimal_apply, wPrimal] using (wPrimal_decomp hX
    (fun j ↦ pow_pos (lt_trans zero_lt_one hω) j) hσ (accel_weight_step_nonneg hω hωσ)
    (fun j ↦ (isTBDAStep_iff.mp (hsteps j)).2.2.1)
    (fun j ↦ (isTBDAStep_iff.mp (hsteps j)).2.2.2.2.1) M).2.2.2.2

/-- Feasibility of `accelErgodicDual` in `Y` for every `0 < N` when `1 < ω`. -/
theorem accelErgodicDual_mem {σ γ ρ₁ ρ₂ ω : ℝ} (hY : Convex ℝ Y) (hω : 1 < ω)
    (hseq : IsAccelTBDASeq X Y f g A φ ψ φ₂ σ γ ρ₁ ρ₂ ω x yTilde xBar y) {N : ℕ} (hN : 0 < N) :
    accelErgodicDual ω yTilde N ∈ Y := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  obtain ⟨_, _, hsteps⟩ := isTBDASeq_iff.mp (isAccelTBDASeq_iff.mp hseq)
  rw [accelErgodicDual_apply]
  exact (wDual_decomp hY (fun j ↦ pow_pos (lt_trans zero_lt_one hω) j)
    (fun j ↦ (isTBDAStep_iff.mp (hsteps j)).1) M).2.2.2

end ErgodicFeasibility

private lemma bregmanDivergence_nonneg_of_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {s : Set H} {φ : H → ℝ} (hφ_cvx : ConvexOn ℝ s φ)
    (hφ_diff : Differentiable ℝ φ) {x y : H} (hx : x ∈ s) (hy : y ∈ s) :
    0 ≤ bregmanDivergence φ x y := by
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt hφ_cvx.1
    (fun z _ ↦ (hφ_diff z).hasFDerivAt.hasFDerivWithinAt)).mp hφ_cvx x hx y hy
  rw [bregmanDivergence_def]; linarith

private lemma convexOn_of_convexOn_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s : Set H} {f ψ : H → ℝ} {ρ : ℝ} (hf_rel : ConvexOn ℝ s (fun z ↦ f z - ρ * ψ z))
    (hψ_cvx : ConvexOn ℝ s ψ) (hρ : 0 ≤ ρ) : ConvexOn ℝ s f :=
  (hf_rel.add (hψ_cvx.smul hρ)).congr fun _ _ ↦ by simp only [Pi.add_apply, smul_eq_mul]; ring

section ConvergenceAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {X : Set E} {Y : Set F} {f : E → ℝ} {g : F → ℝ} {A : E →L[ℝ] F} {xHat : E} {yHat : F}

private lemma weighted_telescoped_gap_le (hX : Convex ℝ X) (hY : Convex ℝ Y)
    (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g) (hxHat : xHat ∈ X) (hyHat : yHat ∈ Y)
    (hsad : IsSaddlePointOn X Y (saddleLagrangian f g A) xHat yHat) {w Φ : ℕ → ℝ} {σ : ℝ}
    (hw_pos : ∀ j : ℕ, 0 < w j) (hσ : 0 ≤ σ) (hw_step : ∀ j : ℕ, 0 ≤ w j * (1 + σ) - w (j + 1) * σ)
    {x xBar : ℕ → E} {yTilde : ℕ → F} (hx_mem : ∀ k : ℕ, x (k + 1) ∈ X)
    (hyt_mem : ∀ k : ℕ, yTilde (k + 1) ∈ Y)
    (hxBar : ∀ k : ℕ, xBar (k + 1) = x (k + 1) + σ • (x (k + 1) - x k))
    (htel_step : ∀ k : ℕ, w k * (dualGap g A xHat yHat (yTilde (k + 1)) +
      (1 + σ) * primalGap f A xHat yHat (x (k + 1)) - σ * primalGap f A xHat yHat (x k)) ≤
      Φ k - Φ (k + 1)) {N : ℕ} (hN : 0 < N) (hΦN : 0 ≤ Φ N) :
    wPrimal w σ x xBar N ∈ X ∧ wDual w yTilde N ∈ Y ∧
      primalDualGap f g A xHat yHat (wPrimal w σ x xBar N) (wDual w yTilde N) ≤
        (1 / ∑ k ∈ Finset.Icc 1 N, w (k - 1)) *
          (Φ 0 + w 0 * σ * primalGap f A xHat yHat (x 0)) := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  obtain ⟨hD_pos, hα_nn, hα_sum, hxErg_eq, hxErg_mem⟩ :=
    wPrimal_decomp hX hw_pos hσ hw_step hx_mem hxBar M
  obtain ⟨hS_pos, hy_sum, hyErg_eq, hyErg_mem⟩ := wDual_decomp hY hw_pos hyt_mem M
  refine ⟨hxErg_mem, hyErg_mem, ?_⟩
  set S := ∑ k ∈ Finset.Icc 1 (M + 1), w (k - 1); set D := w 0 * σ + S
  have hmul_div : ∀ {R a : ℝ}, 0 < R → ∀ (c b : ℕ → ℝ),
      a ≤ ∑ j ∈ Finset.range (M + 1), (c j / R) * b j →
        R * a ≤ ∑ j ∈ Finset.range (M + 1), c j * b j := fun {R a} hR c b hle ↦
    (mul_le_mul_of_nonneg_left hle hR.le).trans_eq (by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by have := hR.ne'; field_simp)
  have hP_mul := hmul_div (a := primalGap f A xHat yHat (wPrimal w σ x xBar (M + 1))) hD_pos
    (primalComboWeight w σ M) (fun j ↦ primalGap f A xHat yHat (x (j + 1))) (by
      rw [hxErg_eq]; simpa [smul_eq_mul] using
        (convexOn_primalGap hf A xHat yHat).map_sum_le hα_nn hα_sum fun j _ ↦ hx_mem j)
  have hD_mul := hmul_div (a := dualGap g A xHat yHat (wDual w yTilde (M + 1))) hS_pos w
    (fun j ↦ dualGap g A xHat yHat (yTilde (j + 1))) (by
      rw [hyErg_eq]; simpa [smul_eq_mul] using (convexOn_dualGap hg A xHat yHat).map_sum_le
        (fun j _ ↦ div_nonneg (hw_pos j).le hS_pos.le) hy_sum fun j _ ↦ hyt_mem j)
  obtain ⟨hP_nn, _⟩ := (isSaddlePointOn_saddleLagrangian_iff_gaps_nonneg hxHat hyHat).mp hsad
  have hS_le_D : S * primalGap f A xHat yHat (wPrimal w σ x xBar (M + 1)) ≤
      D * primalGap f A xHat yHat (wPrimal w σ x xBar (M + 1)) := by
    dsimp [D]; nlinarith [hP_nn _ hxErg_mem, mul_nonneg (hw_pos 0).le hσ]
  have htel := primalCombo_eq (V := ℝ) w σ (fun k ↦ primalGap f A xHat yHat (x k)) M
  simp only [smul_eq_mul] at htel
  have hsum_add : (∑ j ∈ Finset.range (M + 1), w j * dualGap g A xHat yHat (yTilde (j + 1))) +
      (∑ j ∈ Finset.range (M + 1), w j * (primalGap f A xHat yHat (x (j + 1)) +
        σ * (primalGap f A xHat yHat (x (j + 1)) - primalGap f A xHat yHat (x j)))) =
      ∑ j ∈ Finset.range (M + 1), w j * (dualGap g A xHat yHat (yTilde (j + 1)) +
        (1 + σ) * primalGap f A xHat yHat (x (j + 1)) - σ * primalGap f A xHat yHat (x j)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_tel := (Finset.sum_le_sum fun j _ ↦ htel_step j).trans
    (le_of_eq (Finset.sum_range_sub' Φ (M + 1)))
  have hS_gap : S * primalDualGap f g A xHat yHat (wPrimal w σ x xBar (M + 1))
      (wDual w yTilde (M + 1)) ≤ Φ 0 + w 0 * σ * primalGap f A xHat yHat (x 0) := by
    rw [primalDualGap_apply]; linarith [hP_mul, hD_mul, hS_le_D, htel, hsum_add, hsum_tel, hΦN]
  have := hS_pos.ne'
  exact (le_of_eq (by field_simp : primalDualGap f g A xHat yHat (wPrimal w σ x xBar (M + 1))
    (wDual w yTilde (M + 1)) = (1 / S) * (S * primalDualGap f g A xHat yHat
      (wPrimal w σ x xBar (M + 1)) (wDual w yTilde (M + 1))))).trans
    (mul_le_mul_of_nonneg_left hS_gap (one_div_pos.mpr hS_pos).le)

variable {φ : F → ℝ} {ψ : E → ℝ} {φ₂ : F → ℝ}

private lemma tbda_rel_strong_one_step_le {σ γ μ τ ρ₁ ρ₂ c₁ c₂ c₃ : ℝ}
    (hX : Convex ℝ X) (hY : Convex ℝ Y) (hf_rel : ConvexOn ℝ X (fun z ↦ f z - ρ₁ * ψ z))
    (hg_rel : ConvexOn ℝ Y (fun z ↦ g z - ρ₂ * φ₂ z)) (hφ_cvx : ConvexOn ℝ Y φ)
    (hψ_cvx : ConvexOn ℝ X ψ) (hφ_diff : Differentiable ℝ φ) (hψ_diff : Differentiable ℝ ψ)
    (hφ₂_diff : Differentiable ℝ φ₂) (hσ : 0 ≤ σ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hxHat : xHat ∈ X) (hyHat : yHat ∈ Y) {x_k : E} {y_k yTilde_next : F}
    {x_next xBar_next : E} {y_next : F} (hx_k : x_k ∈ X) (hy_k : y_k ∈ Y)
    (hstep : IsTBDAStep X Y f g A φ ψ φ₂ σ γ μ τ x_k y_k yTilde_next x_next xBar_next y_next)
    (hdiss : c₁ * bregmanDivergence ψ x_next x_k + c₂ * bregmanDivergence φ y_next yTilde_next +
      c₃ * bregmanDivergence φ yTilde_next y_k ≤
      tbdaDissipativeTerm A φ ψ φ₂ σ γ μ τ x_k x_next y_k yTilde_next y_next +
        σ * ρ₁ * bregmanDivergence ψ x_k x_next + ρ₂ * bregmanDivergence φ₂ y_next yTilde_next) :
    (τ + ρ₂) * bregmanDivergence φ₂ yHat y_next + (μ + ρ₁) * bregmanDivergence ψ xHat x_next +
        dualGap g A xHat yHat yTilde_next + (1 + σ) * primalGap f A xHat yHat x_next ≤
      τ * bregmanDivergence φ₂ yHat y_k + μ * bregmanDivergence ψ xHat x_k +
        σ * primalGap f A xHat yHat x_k := by
  obtain ⟨hyt_mem, hyt_min, hx_mem, hx_min, hxBar, hy_mem, hy_min⟩ := isTBDAStep_iff.mp hstep
  rw [dualSubproblemObj_eq_nonsmoothBregmanProxObj] at hyt_min hy_min
  rw [primalSubproblemObj_eq_nonsmoothBregmanProxObj] at hx_min
  have hg_sub : ∀ w : F, ConvexOn ℝ Y (fun y ↦ (g y - ⟪w, y⟫_ℝ) - ρ₂ * φ₂ y) := fun w ↦ by
    have hlin : ConvexOn ℝ Y (fun y : F ↦ -⟪w, y⟫_ℝ) := ⟨hY, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [inner_add_right, inner_smul_right, smul_eq_mul]; linarith⟩
    exact (hg_rel.add hlin).congr fun _ _ ↦ by simp only [Pi.add_apply]; ring
  have hf_add : ∀ y : F, ConvexOn ℝ X (fun x ↦ (f x + ⟪A x, y⟫_ℝ) - ρ₁ * ψ x) := fun y ↦ by
    have hlin : ConvexOn ℝ X (fun x : E ↦ ⟪A x, y⟫_ℝ) := ⟨hX, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [map_add, map_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      exact le_rfl⟩
    exact (hf_rel.add hlin).congr fun _ _ ↦ by simp only [Pi.add_apply]; ring
  have h1 := nonsmoothBregmanProxObj_three_point_le hY hyt_mem hy_mem hyt_min
    (hg_sub (A x_k)) (hφ₂_diff yTilde_next) (hφ_diff yTilde_next)
  have h2 := nonsmoothBregmanProxObj_three_point_le hY hy_mem hyHat hy_min
    (hg_sub (A xBar_next)) (hφ₂_diff y_next) (hφ₂_diff y_next)
  have h3 := nonsmoothBregmanProxObj_three_point_le hX hx_mem hxHat hx_min
    (hf_add yTilde_next) (hψ_diff x_next) (hψ_diff x_next)
  have h4 := mul_le_mul_of_nonneg_left (nonsmoothBregmanProxObj_three_point_le hX hx_mem hx_k hx_min
    (hf_add yTilde_next) (hψ_diff x_next) (hψ_diff x_next)) hσ
  rw [bregmanDivergence_self] at h4
  have hxBar_in : ∀ z : F, ⟪A xBar_next, z⟫_ℝ =
      (1 + σ) * ⟪A x_next, z⟫_ℝ - σ * ⟪A x_k, z⟫_ℝ := fun z ↦ by
    rw [hxBar, map_add, map_smul, map_sub, inner_add_left, inner_smul_left, inner_sub_left,
      RCLike.conj_to_real]; ring
  rw [hxBar_in y_next, hxBar_in yHat] at h2
  have hd_nn : 0 ≤ tbdaDissipativeTerm A φ ψ φ₂ σ γ μ τ x_k x_next y_k yTilde_next y_next +
      σ * ρ₁ * bregmanDivergence ψ x_k x_next + ρ₂ * bregmanDivergence φ₂ y_next yTilde_next := by
    have := bregmanDivergence_nonneg_of_convexOn hψ_cvx hψ_diff hx_mem hx_k
    have := bregmanDivergence_nonneg_of_convexOn hφ_cvx hφ_diff hy_mem hyt_mem
    have := bregmanDivergence_nonneg_of_convexOn hφ_cvx hφ_diff hyt_mem hy_k
    exact le_trans (by positivity) hdiss
  rw [tbdaDissipativeTerm_def, show ⟪A (x_next - x_k), y_next - yTilde_next⟫_ℝ =
      ⟪A x_next, y_next⟫_ℝ - ⟪A x_next, yTilde_next⟫_ℝ - ⟪A x_k, y_next⟫_ℝ +
        ⟪A x_k, yTilde_next⟫_ℝ by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]; ring] at hd_nn
  have hpgap : ∀ z : E, primalGap f A xHat yHat z =
      f z - f xHat + ⟪A z, yHat⟫_ℝ - ⟪A xHat, yHat⟫_ℝ := fun z ↦ by
    rw [primalGap_apply, ContinuousLinearMap.adjoint_inner_right, map_sub, inner_sub_left]; ring
  rw [show dualGap g A xHat yHat yTilde_next =
      g yTilde_next - g yHat - ⟪A xHat, yTilde_next⟫_ℝ + ⟪A xHat, yHat⟫_ℝ by
    rw [dualGap_apply, inner_neg_right, inner_sub_left, real_inner_comm yTilde_next,
      real_inner_comm yHat]; ring, hpgap x_next, hpgap x_k]
  linear_combination h1 + h2 + h3 + h4 + hd_nn

variable {x xBar : ℕ → E} {yTilde y : ℕ → F}
  (hX : Convex ℝ X) (hY : Convex ℝ Y)
  (hφ_cvx : ConvexOn ℝ Y φ) (hψ_cvx : ConvexOn ℝ X ψ) (hφ₂_cvx : ConvexOn ℝ Y φ₂)
  (hφ_diff : Differentiable ℝ φ) (hψ_diff : Differentiable ℝ ψ) (hφ₂_diff : Differentiable ℝ φ₂)
  (hxHat : xHat ∈ X) (hyHat : yHat ∈ Y)
  (hsad : IsSaddlePointOn X Y (saddleLagrangian f g A) xHat yHat)

section ImprovedTBDAConvergence

variable {σ γ μ ρ₁ p β₀ c₁ c₂ c₃ : ℝ} (hg_cvx : ConvexOn ℝ Y g)
  (hγ : 0 < γ) (hμ : 0 < μ) (hσ : 0 ≤ σ) (hp : 0 < p) (hρσ : ρ₁ * σ ≤ μ)
  (hseq : IsImprovedTBDASeqWithBeta X Y f g A φ ψ φ₂ σ γ μ (improvedBeta μ ρ₁ p β₀) x yTilde
    xBar y) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
  (hdiss : ∀ k : ℕ, c₁ * bregmanDivergence ψ (x (k + 1)) (x k) +
    c₂ * bregmanDivergence φ (y (k + 1)) (yTilde (k + 1)) +
    c₃ * bregmanDivergence φ (yTilde (k + 1)) (y k) ≤
    tbdaDissipativeTerm A φ ψ φ₂ σ γ μ (γ * improvedBeta μ ρ₁ p β₀ k) (x k) (x (k + 1)) (y k)
      (yTilde (k + 1)) (y (k + 1)) + σ * ρ₁ * bregmanDivergence ψ (x k) (x (k + 1)))

include hX hY hg_cvx hφ_cvx hψ_cvx hφ₂_cvx hφ_diff hψ_diff hφ₂_diff hγ hμ hσ hp hρσ hxHat hyHat
  hsad hseq hc₁ hc₂ hc₃ hdiss

/-- Ergodic `1 / improvedTimeSum β N` primal-dual gap bound for Improved TBDA. -/
theorem improved_tbda_ergodic_rate (hf_rel : ConvexOn ℝ X (fun z ↦ f z - ρ₁ * ψ z))
    (hρ₁ : 0 ≤ ρ₁) (hβ₀ : 0 < β₀) {N : ℕ} (hN : 0 < N) :
    let β := improvedBeta μ ρ₁ p β₀
    improvedErgodicPrimal σ β x xBar N ∈ X ∧ improvedErgodicDual β yTilde N ∈ Y ∧
      primalDualGap f g A xHat yHat (improvedErgodicPrimal σ β x xBar N)
          (improvedErgodicDual β yTilde N) ≤
        (1 / improvedTimeSum β N) * (γ * bregmanDivergence φ₂ yHat (y 0) +
          (μ / β₀) * bregmanDivergence ψ xHat (x 0) +
          (σ / β₀) * primalGap f A xHat yHat (x 0)) := by
  intro β; obtain ⟨hx0, hy0, hsteps⟩ := isImprovedTBDASeqWithBeta_iff.mp hseq
  have hx_all : ∀ k : ℕ, x k ∈ X := Nat.rec hx0 fun k _ ↦ (isTBDAStep_iff.mp (hsteps k)).2.2.1
  have hy_all : ∀ k : ℕ, y k ∈ Y := Nat.rec hy0 fun k _ ↦ (isTBDAStep_iff.mp (hsteps k)).2.2.2.2.2.1
  let aHat : ℕ → ℝ := fun k ↦
    β k * γ * bregmanDivergence φ₂ yHat (y k) + μ * bregmanDivergence ψ xHat (x k)
  have hstep_tel : ∀ k : ℕ, (1 / β k) * (dualGap g A xHat yHat (yTilde (k + 1)) +
      (1 + σ) * primalGap f A xHat yHat (x (k + 1)) - σ * primalGap f A xHat yHat (x k)) ≤
      (1 / β k) * aHat k - (1 / β (k + 1)) * aHat (k + 1) := fun k ↦ by
    have hone := tbda_rel_strong_one_step_le (ρ₂ := 0) hX hY hf_rel (by simpa using hg_cvx)
      hφ_cvx hψ_cvx hφ_diff hψ_diff hφ₂_diff hσ hc₁ hc₂ hc₃ hxHat hyHat (hx_all k) (hy_all k)
      (hsteps k) (by simpa using hdiss k)
    have hμ_le := mul_le_mul_of_nonneg_right (improvedBeta_div_succ_le hμ hρ₁ hp hβ₀ k).2
      (bregmanDivergence_nonneg_of_convexOn hψ_cvx hψ_diff hxHat (hx_all (k + 1)))
    have hβk_pos : 0 < β k := improvedBeta_pos hp hβ₀ k
    have hβk1_pos : 0 < β (k + 1) := improvedBeta_pos hp hβ₀ (k + 1)
    have := hβk_pos.ne'; have := hβk1_pos.ne'
    have hcomb : (β k / β (k + 1)) * aHat (k + 1) + (dualGap g A xHat yHat (yTilde (k + 1)) +
        (1 + σ) * primalGap f A xHat yHat (x (k + 1)) - σ * primalGap f A xHat yHat (x k)) ≤
        aHat k := by
      have hid : (β k / β (k + 1)) * (β (k + 1) * γ * bregmanDivergence φ₂ yHat (y (k + 1))) =
          β k * γ * bregmanDivergence φ₂ yHat (y (k + 1)) := by field_simp
      dsimp [aHat, β] at hone ⊢; linarith [hone, hμ_le, hid]
    linarith [mul_le_mul_of_nonneg_left hcomb (one_div_pos.mpr hβk_pos).le,
      show (1 / β k) * ((β k / β (k + 1)) * aHat (k + 1)) = (1 / β (k + 1)) * aHat (k + 1) by
        field_simp]
  have haHatN_nn : 0 ≤ (1 / β N) * aHat N := by
    have : 0 < β N := improvedBeta_pos hp hβ₀ N
    have := bregmanDivergence_nonneg_of_convexOn hφ₂_cvx hφ₂_diff hyHat (hy_all N)
    have := bregmanDivergence_nonneg_of_convexOn hψ_cvx hψ_diff hxHat (hx_all N)
    dsimp [aHat]; positivity
  obtain ⟨hxErg, hyErg, hbound⟩ := weighted_telescoped_gap_le hX hY
    (convexOn_of_convexOn_sub hf_rel hψ_cvx hρ₁) hg_cvx hxHat hyHat hsad
    (fun j ↦ one_div_pos.mpr (improvedBeta_pos hp hβ₀ j)) hσ
    (improved_weight_step_nonneg hμ hρ₁ hp hβ₀ hσ hρσ) (fun k ↦ hx_all (k + 1))
    (fun k ↦ (isTBDAStep_iff.mp (hsteps k)).1)
    (fun k ↦ (isTBDAStep_iff.mp (hsteps k)).2.2.2.2.1) hstep_tel hN haHatN_nn
  rw [← improvedErgodicPrimal_eq_wPrimal (σ := σ) (β := β) (by simpa [β] using hβ₀) x xBar N]
    at hxErg hbound
  have hy_id : wDual (fun j ↦ 1 / β j) yTilde N = improvedErgodicDual β yTilde N := by
    rw [improvedErgodicDual_apply, improvedTimeSum_apply]; rfl
  rw [hy_id] at hyErg hbound; refine ⟨hxErg, hyErg, hbound.trans_eq ?_⟩
  rw [← improvedTimeSum_apply]; congr 1
  dsimp [aHat, β]; rw [improvedBeta_zero]; have := hβ₀.ne'; field_simp

/-- Ergodic primal-dual gap bound for Improved TBDA when `1 ≤ β₀`. -/
theorem improved_tbda_ergodic_rate_of_one_le_beta0
    (hf_rel : ConvexOn ℝ X (fun z ↦ f z - ρ₁ * ψ z)) (hρ₁ : 0 ≤ ρ₁) (hβ₀ : 1 ≤ β₀)
    {N : ℕ} (hN : 0 < N) :
    let β := improvedBeta μ ρ₁ p β₀
    primalDualGap f g A xHat yHat (improvedErgodicPrimal σ β x xBar N)
        (improvedErgodicDual β yTilde N) ≤
      (1 / improvedTimeSum β N) * (β₀ * γ * bregmanDivergence φ₂ yHat (y 0) +
        μ * bregmanDivergence ψ xHat (x 0) + (1 / β₀) * σ * primalGap f A xHat yHat (x 0)) := by
  intro β; have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le zero_lt_one hβ₀
  obtain ⟨_, _, hrate⟩ := improved_tbda_ergodic_rate hX hY hφ_cvx hψ_cvx hφ₂_cvx hφ_diff hψ_diff
    hφ₂_diff hxHat hyHat hsad hg_cvx hγ hμ hσ hp hρσ hseq hc₁ hc₂ hc₃ hdiss hf_rel hρ₁ hβ₀_pos hN
  obtain ⟨hx0, hy0, _⟩ := isImprovedTBDASeqWithBeta_iff.mp hseq
  have h1 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hγ.le hβ₀)
    (bregmanDivergence_nonneg_of_convexOn hφ₂_cvx hφ₂_diff hyHat hy0)
  have h2 := mul_le_mul_of_nonneg_right (div_le_self hμ.le hβ₀)
    (bregmanDivergence_nonneg_of_convexOn hψ_cvx hψ_diff hxHat hx0)
  exact hrate.trans (mul_le_mul_of_nonneg_left
    (by linarith [h1, h2, show (σ / β₀) * primalGap f A xHat yHat (x 0) =
      (1 / β₀) * σ * primalGap f A xHat yHat (x 0) by ring])
    (one_div_pos.mpr (improvedTimeSum_pos hp hβ₀_pos hN)).le)

/-- Ergodic primal-dual gap bound for Improved TBDA under `IsRelativelyStronglyConvexOn`. -/
theorem improved_tbda_ergodic_rate_of_relStrongConvex (hf_cvx : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hf_rel : IsRelativelyStronglyConvexOn Set.univ ρ₁ ψ f)
    (hρ₁ : 0 ≤ ρ₁) (hβ₀ : 0 < β₀) {N : ℕ} (hN : 0 < N) :
    let β := improvedBeta μ ρ₁ p β₀
    primalDualGap f g A xHat yHat (improvedErgodicPrimal σ β x xBar N)
        (improvedErgodicDual β yTilde N) ≤
      (1 / improvedTimeSum β N) * (γ * bregmanDivergence φ₂ yHat (y 0) +
        (μ / β₀) * bregmanDivergence ψ xHat (x 0) + (σ / β₀) * primalGap f A xHat yHat (x 0)) := by
  have hf_sub := (isRelativelyStronglyConvexOn_univ_iff_convexOn_sub hf_cvx hf_cont hψ_diff).mp
    hf_rel
  exact (improved_tbda_ergodic_rate hX hY hφ_cvx hψ_cvx hφ₂_cvx hφ_diff hψ_diff hφ₂_diff hxHat
    hyHat hsad hg_cvx hγ hμ hσ hp hρσ hseq hc₁ hc₂ hc₃ hdiss (hf_sub.subset (subset_univ X) hX)
    hρ₁ hβ₀ hN).2.2

/-- Eventual weight stabilization at `p < 2` and explicit `O(1 / N)` ergodic gap rate. -/
theorem improved_tbda_order_one_div_N (hf_rel : ConvexOn ℝ X (fun z ↦ f z - ρ₁ * ψ z))
    (hρ₁ : 0 < ρ₁) (hp2 : p < 2) (hβ₀ : 0 < β₀) :
    let β := improvedBeta μ ρ₁ p β₀
    (∃ K : ℕ, ∀ k ≥ K, 1 / β k = p ∧ 1 / β k < 2) ∧
      ∃ C > 0, ∀ N : ℕ, 0 < N →
        primalDualGap f g A xHat yHat (improvedErgodicPrimal σ β x xBar N)
            (improvedErgodicDual β yTilde N) ≤ C / (N : ℝ) := by
  intro β; refine ⟨exists_inv_improvedBeta_eq_eventually hμ hρ₁ hp hp2 hβ₀, ?_⟩
  set V₀ := γ * bregmanDivergence φ₂ yHat (y 0) + (μ / β₀) * bregmanDivergence ψ xHat (x 0) +
    (σ / β₀) * primalGap f A xHat yHat (x 0)
  set m := min (1 / β₀) p
  have hm_pos : 0 < m := lt_min (one_div_pos.mpr hβ₀) hp
  refine ⟨max V₀ 1 / m, div_pos (lt_of_lt_of_le zero_lt_one (le_max_right V₀ 1)) hm_pos,
    fun N hN ↦ ?_⟩
  obtain ⟨_, _, hrate⟩ := improved_tbda_ergodic_rate hX hY hφ_cvx hψ_cvx hφ₂_cvx hφ_diff hψ_diff
    hφ₂_diff hxHat hyHat hsad hg_cvx hγ hμ hσ hp hρσ hseq hc₁ hc₂ hc₃ hdiss hf_rel hρ₁.le hβ₀ hN
  have hinv_le := one_div_le_one_div_of_le (mul_pos hm_pos (Nat.cast_pos.mpr hN))
    (min_mul_le_improvedTimeSum hμ hρ₁.le hp hβ₀ N)
  exact (hrate.trans ((mul_le_mul_of_nonneg_left (le_max_left V₀ 1)
    (one_div_pos.mpr (improvedTimeSum_pos hp hβ₀ hN)).le).trans
    (mul_le_mul_of_nonneg_right hinv_le (le_trans zero_le_one (le_max_right V₀ 1))))).trans_eq
    (by ring)

end ImprovedTBDAConvergence

section AccelTBDAConvergence

variable {σ γ ρ₁ ρ₂ ω c₁ c₂ c₃ : ℝ}
  (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hω : 1 < ω) (hσ : 0 ≤ σ) (hωσ : (ω - 1) * σ ≤ 1)
  (hseq : IsAccelTBDASeq X Y f g A φ ψ φ₂ σ γ ρ₁ ρ₂ ω x yTilde xBar y)
  (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
  (hdiss : ∀ k : ℕ, c₁ * bregmanDivergence ψ (x (k + 1)) (x k) +
    c₂ * bregmanDivergence φ (y (k + 1)) (yTilde (k + 1)) +
    c₃ * bregmanDivergence φ (yTilde (k + 1)) (y k) ≤
    tbdaDissipativeTerm A φ ψ φ₂ σ γ (ρ₁ / (ω - 1)) (ρ₂ / (ω - 1)) (x k) (x (k + 1)) (y k)
      (yTilde (k + 1)) (y (k + 1)) + σ * ρ₁ * bregmanDivergence ψ (x k) (x (k + 1)) +
      ρ₂ * bregmanDivergence φ₂ (y (k + 1)) (yTilde (k + 1)))

include hX hY hφ_cvx hψ_cvx hφ₂_cvx hφ_diff hψ_diff hφ₂_diff hxHat hyHat hsad hρ₁ hρ₂ hω hσ hωσ
  hseq hc₁ hc₂ hc₃ hdiss

/-- Exact geometric `(ω - 1) / (ω ^ N - 1)` primal-dual gap rate for Accelerated TBDA. -/
theorem accel_tbda_exact_rate (hf_rel : ConvexOn ℝ X (fun z ↦ f z - ρ₁ * ψ z))
    (hg_rel : ConvexOn ℝ Y (fun z ↦ g z - ρ₂ * φ₂ z)) {N : ℕ} (hN : 0 < N) :
    accelErgodicPrimal σ ω x xBar N ∈ X ∧ accelErgodicDual ω yTilde N ∈ Y ∧
      primalDualGap f g A xHat yHat (accelErgodicPrimal σ ω x xBar N)
          (accelErgodicDual ω yTilde N) ≤
        ((ω - 1) / (ω ^ N - 1)) * ((ρ₂ / (ω - 1)) * bregmanDivergence φ₂ yHat (y 0) +
          (ρ₁ / (ω - 1)) * bregmanDivergence ψ xHat (x 0) +
          σ * primalGap f A xHat yHat (x 0)) := by
  obtain ⟨hx0, hy0, hsteps⟩ := isTBDASeq_iff.mp (isAccelTBDASeq_iff.mp hseq)
  have hx_all : ∀ k : ℕ, x k ∈ X := Nat.rec hx0 fun k _ ↦ (isTBDAStep_iff.mp (hsteps k)).2.2.1
  have hy_all : ∀ k : ℕ, y k ∈ Y := Nat.rec hy0 fun k _ ↦ (isTBDAStep_iff.mp (hsteps k)).2.2.2.2.2.1
  have hω1_pos : 0 < ω - 1 := sub_pos.mpr hω; have := hω1_pos.ne'
  set μ := ρ₁ / (ω - 1); set τ := ρ₂ / (ω - 1)
  let aTilde : ℕ → ℝ := fun k ↦
    τ * bregmanDivergence φ₂ yHat (y k) + μ * bregmanDivergence ψ xHat (x k)
  have hstep_tel : ∀ k : ℕ, ω ^ k * (dualGap g A xHat yHat (yTilde (k + 1)) +
      (1 + σ) * primalGap f A xHat yHat (x (k + 1)) - σ * primalGap f A xHat yHat (x k)) ≤
      ω ^ k * aTilde k - ω ^ (k + 1) * aTilde (k + 1) := fun k ↦ by
    have hone := tbda_rel_strong_one_step_le hX hY hf_rel hg_rel hφ_cvx hψ_cvx hφ_diff hψ_diff
      hφ₂_diff hσ hc₁ hc₂ hc₃ hxHat hyHat (hx_all k) (hy_all k) (hsteps k) (hdiss k)
    rw [show τ + ρ₂ = ω * τ by dsimp [τ]; field_simp; ring,
      show μ + ρ₁ = ω * μ by dsimp [μ]; field_simp; ring] at hone
    have hdesc : ω * aTilde (k + 1) + (dualGap g A xHat yHat (yTilde (k + 1)) +
        (1 + σ) * primalGap f A xHat yHat (x (k + 1)) - σ * primalGap f A xHat yHat (x k)) ≤
        aTilde k := by dsimp [aTilde] at hone ⊢; linarith [hone]
    linarith [mul_le_mul_of_nonneg_left hdesc (pow_pos (lt_trans zero_lt_one hω) k).le,
      show ω ^ k * (ω * aTilde (k + 1)) = ω ^ (k + 1) * aTilde (k + 1) by rw [pow_succ]; ring]
  have haN_nn : 0 ≤ ω ^ N * aTilde N := by
    have := pow_pos (lt_trans zero_lt_one hω) N
    have : 0 < τ := div_pos hρ₂ hω1_pos; have : 0 < μ := div_pos hρ₁ hω1_pos
    have := bregmanDivergence_nonneg_of_convexOn hφ₂_cvx hφ₂_diff hyHat (hy_all N)
    have := bregmanDivergence_nonneg_of_convexOn hψ_cvx hψ_diff hxHat (hx_all N)
    dsimp [aTilde]; positivity
  obtain ⟨hxErg, hyErg, hbound⟩ := weighted_telescoped_gap_le hX hY
    (convexOn_of_convexOn_sub hf_rel hψ_cvx hρ₁.le) (convexOn_of_convexOn_sub hg_rel hφ₂_cvx hρ₂.le)
    hxHat hyHat hsad (fun j ↦ pow_pos (lt_trans zero_lt_one hω) j) hσ
    (accel_weight_step_nonneg hω hωσ) (fun k ↦ hx_all (k + 1))
    (fun k ↦ (isTBDAStep_iff.mp (hsteps k)).1)
    (fun k ↦ (isTBDAStep_iff.mp (hsteps k)).2.2.2.2.1) hstep_tel hN haN_nn
  have hx_id : wPrimal (fun j ↦ ω ^ j) σ x xBar N = accelErgodicPrimal σ ω x xBar N := by
    simp [accelErgodicPrimal_apply, wPrimal]
  have hy_id : wDual (fun j ↦ ω ^ j) yTilde N = accelErgodicDual ω yTilde N := by
    rw [accelErgodicDual_apply]; rfl
  rw [hx_id] at hxErg hbound; rw [hy_id] at hyErg hbound
  refine ⟨hxErg, hyErg, hbound.trans_eq ?_⟩
  rw [sum_Icc_one_sub_one, geom_sum_eq hω.ne' N, one_div_div, pow_zero, one_mul, one_mul]

/-- Linear `1 / ω ^ (N - 2)` ergodic primal-dual gap rate for Accelerated TBDA. -/
theorem accel_tbda_linear_rate (hf_rel : ConvexOn ℝ X (fun z ↦ f z - ρ₁ * ψ z))
    (hg_rel : ConvexOn ℝ Y (fun z ↦ g z - ρ₂ * φ₂ z)) {N : ℕ} (hN : 0 < N) :
    accelErgodicPrimal σ ω x xBar N ∈ X ∧ accelErgodicDual ω yTilde N ∈ Y ∧
      primalDualGap f g A xHat yHat (accelErgodicPrimal σ ω x xBar N)
          (accelErgodicDual ω yTilde N) ≤
        (1 / (ω ^ ((N : ℤ) - 2))) * ((ρ₂ / (ω - 1)) * bregmanDivergence φ₂ yHat (y 0) +
          (ρ₁ / (ω - 1)) * bregmanDivergence ψ xHat (x 0) +
          σ * primalGap f A xHat yHat (x 0)) := by
  obtain ⟨hxErg, hyErg, hexact⟩ := accel_tbda_exact_rate hX hY hφ_cvx hψ_cvx hφ₂_cvx hφ_diff
    hψ_diff hφ₂_diff hxHat hyHat hsad hρ₁ hρ₂ hω hσ hωσ hseq hc₁ hc₂ hc₃ hdiss hf_rel hg_rel hN
  obtain ⟨hx0, hy0, _⟩ := isTBDASeq_iff.mp (isAccelTBDASeq_iff.mp hseq)
  obtain ⟨hP_nn, _⟩ := (isSaddlePointOn_saddleLagrangian_iff_gaps_nonneg hxHat hyHat).mp hsad
  have hω1_pos : 0 < ω - 1 := sub_pos.mpr hω
  have hV_nn : 0 ≤ (ρ₂ / (ω - 1)) * bregmanDivergence φ₂ yHat (y 0) +
      (ρ₁ / (ω - 1)) * bregmanDivergence ψ xHat (x 0) + σ * primalGap f A xHat yHat (x 0) := by
    have := div_pos hρ₂ hω1_pos; have := div_pos hρ₁ hω1_pos
    have := bregmanDivergence_nonneg_of_convexOn hφ₂_cvx hφ₂_diff hyHat hy0
    have := bregmanDivergence_nonneg_of_convexOn hψ_cvx hψ_diff hxHat hx0
    have := hP_nn (x 0) hx0; positivity
  exact ⟨hxErg, hyErg,
    hexact.trans (mul_le_mul_of_nonneg_right (sub_one_div_pow_sub_one_le_one_div_zpow hω hN) hV_nn)⟩

/-- Linear `1 / ω ^ (N - 2)` rate for Accelerated TBDA under `IsRelativelyStronglyConvexOn`. -/
theorem accel_tbda_linear_rate_of_relStrongConvex (hf_cvx : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hf_rel : IsRelativelyStronglyConvexOn Set.univ ρ₁ ψ f)
    (hg_cvx : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g)
    (hg_rel : IsRelativelyStronglyConvexOn Set.univ ρ₂ φ₂ g) {N : ℕ} (hN : 0 < N) :
    primalDualGap f g A xHat yHat (accelErgodicPrimal σ ω x xBar N)
        (accelErgodicDual ω yTilde N) ≤
      (1 / (ω ^ ((N : ℤ) - 2))) * ((ρ₂ / (ω - 1)) * bregmanDivergence φ₂ yHat (y 0) +
        (ρ₁ / (ω - 1)) * bregmanDivergence ψ xHat (x 0) +
        σ * primalGap f A xHat yHat (x 0)) := by
  have hf_sub := (isRelativelyStronglyConvexOn_univ_iff_convexOn_sub hf_cvx hf_cont hψ_diff).mp
    hf_rel
  have hg_sub := (isRelativelyStronglyConvexOn_univ_iff_convexOn_sub hg_cvx hg_cont hφ₂_diff).mp
    hg_rel
  exact (accel_tbda_linear_rate hX hY hφ_cvx hψ_cvx hφ₂_cvx hφ_diff hψ_diff hφ₂_diff hxHat hyHat
    hsad hρ₁ hρ₂ hω hσ hωσ hseq hc₁ hc₂ hc₃ hdiss (hf_sub.subset (subset_univ X) hX)
    (hg_sub.subset (subset_univ Y) hY) hN).2.2

end AccelTBDAConvergence

end ConvergenceAnalysis

/-- Concrete constrained saddle-point problem on `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 1)` with `X = {x | 0 ≤ x 0 ∧ 0 ≤ x 1}`, nonzero coupling operator `A ≠ 0`,
strongly convex objectives and kernels, and non-equilibrium start `(x 0, y 0) ≠ (xHat, yHat)`
satisfying all hypotheses of Improved TBDA and Accelerated TBDA convergence simultaneously. -/
theorem exists_joint_improved_and_accel_tbda_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
    ∃ (Y : Set (EuclideanSpace ℝ (Fin 1))) (f ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g φ φ₂ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (σ γ μ ρ₁ ρ₂ p β₀ ω c₁ c₂ c₃ : ℝ)
      (xHat : EuclideanSpace ℝ (Fin 2)) (yHat : EuclideanSpace ℝ (Fin 1))
      (x xBar : ℕ → EuclideanSpace ℝ (Fin 2)) (yTilde y : ℕ → EuclideanSpace ℝ (Fin 1)),
      A ≠ 0 ∧ IsClosed X ∧ Convex ℝ X ∧ IsClosed Y ∧ Convex ℝ Y ∧
      StrongConvexOn Set.univ ρ₁ f ∧ ConvexOn ℝ Set.univ f ∧ Continuous f ∧
      IsRelativelyStronglyConvexOn Set.univ ρ₁ ψ f ∧ ConvexOn ℝ X (fun z ↦ f z - ρ₁ * ψ z) ∧
      StrongConvexOn Set.univ ρ₂ g ∧ ConvexOn ℝ Set.univ g ∧ Continuous g ∧ ConvexOn ℝ Y g ∧
      IsRelativelyStronglyConvexOn Set.univ ρ₂ φ₂ g ∧ ConvexOn ℝ Y (fun z ↦ g z - ρ₂ * φ₂ z) ∧
      StrongConvexOn Y 1 φ ∧ StrongConvexOn X 1 ψ ∧ StrongConvexOn Y 1 φ₂ ∧
      Differentiable ℝ φ ∧ Differentiable ℝ ψ ∧ Differentiable ℝ φ₂ ∧
      0 < γ ∧ 0 < μ ∧ 0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < σ ∧ 0 < p ∧ p < 2 ∧ 1 ≤ β₀ ∧ 1 < ω ∧
      ρ₁ * σ ≤ μ ∧ (ω - 1) * σ ≤ 1 ∧ xHat ∈ X ∧ yHat ∈ Y ∧ (x 0, y 0) ≠ (xHat, yHat) ∧
      IsSaddlePointOn X Y (saddleLagrangian f g A) xHat yHat ∧
      IsImprovedTBDASeqWithBeta X Y f g A φ ψ φ₂ σ γ μ (improvedBeta μ ρ₁ p β₀) x yTilde xBar y ∧
      IsAccelTBDASeq X Y f g A φ ψ φ₂ σ γ ρ₁ ρ₂ ω x yTilde xBar y ∧
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      (∀ k : ℕ, c₁ * bregmanDivergence ψ (x (k + 1)) (x k) +
        c₂ * bregmanDivergence φ (y (k + 1)) (yTilde (k + 1)) +
        c₃ * bregmanDivergence φ (yTilde (k + 1)) (y k) ≤
        tbdaDissipativeTerm A φ ψ φ₂ σ γ μ (γ * improvedBeta μ ρ₁ p β₀ k) (x k) (x (k + 1))
          (y k) (yTilde (k + 1)) (y (k + 1)) +
          σ * ρ₁ * bregmanDivergence ψ (x k) (x (k + 1))) ∧
      (∀ k : ℕ, c₁ * bregmanDivergence ψ (x (k + 1)) (x k) +
        c₂ * bregmanDivergence φ (y (k + 1)) (yTilde (k + 1)) +
        c₃ * bregmanDivergence φ (yTilde (k + 1)) (y k) ≤
        tbdaDissipativeTerm A φ ψ φ₂ σ γ (ρ₁ / (ω - 1)) (ρ₂ / (ω - 1)) (x k) (x (k + 1))
          (y k) (yTilde (k + 1)) (y (k + 1)) +
          σ * ρ₁ * bregmanDivergence ψ (x k) (x (k + 1)) +
          ρ₂ * bregmanDivergence φ₂ (y (k + 1)) (yTilde (k + 1))) := by
  intro X
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := {y | 0 ≤ y 0}
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) y₀).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0)
  let xIt : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ ((4 / 5 : ℝ) ^ k) • x₀
  let xB : ℕ → EuclideanSpace ℝ (Fin 2) := fun
    | 0 => x₀
    | k + 1 => xIt (k + 1) + (1 / 4 : ℝ) • (xIt (k + 1) - xIt k)
  have hX_cl : IsClosed X := (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1))
  have hY_cl : IsClosed Y := isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
  have hX_cvx : Convex ℝ X := fun _ hu _ hv _ _ ha hb _ ↦
    ⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1),
     add_nonneg (mul_nonneg ha hu.2) (mul_nonneg hb hv.2)⟩
  have hY_cvx : Convex ℝ Y := fun _ hu _ hv _ _ ha hb _ ↦
    add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  have hψ_diff : Differentiable ℝ ψ := fun x ↦ (hasFDerivAt_half_norm_sq x).differentiableAt
  have hφ_diff : Differentiable ℝ φ := fun y ↦ (hasFDerivAt_half_norm_sq y).differentiableAt
  have hψ_sc := strongConvexOn_half_norm_sq (H := EuclideanSpace ℝ (Fin 2)) convex_univ
  have hφ_sc := strongConvexOn_half_norm_sq (H := EuclideanSpace ℝ (Fin 1)) convex_univ
  have hA_in : ∀ u v, ⟪A u, v⟫_ℝ = u 0 * v 0 := fun u v ↦ by
    have hAu : (A u) 0 = u 0 := by
      dsimp [A, y₀]; simp
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp only [RCLike.inner_apply, RCLike.conj_to_real]
    change v 0 * (A u) 0 = u 0 * v 0; rw [hAu]; ring
  have hwit_step : ∀ (k : ℕ) {τ : ℝ}, 0 ≤ τ →
      IsTBDAStep X Y ψ φ A φ ψ φ (1 / 4) 4 4 τ (xIt k) 0 0 (xIt (k + 1)) (xB (k + 1)) 0 :=
    fun k {τ} hτ ↦ by
      have hy0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Y := by dsimp [Y]; exact le_rfl
      have hdu : ∀ {w : ℝ}, 0 ≤ w → ∀ xAnc : EuclideanSpace ℝ (Fin 2), xAnc 0 = 0 →
          IsMinOn (dualSubproblemObj φ A φ w xAnc 0) Y 0 := fun {w} hw xAnc hxAnc y _ ↦ by
        change dualSubproblemObj φ A φ w xAnc 0 0 ≤ dualSubproblemObj φ A φ w xAnc 0 y
        simp only [dualSubproblemObj_apply, bregmanDivergence_half_norm_sq, hA_in, hxAnc, φ,
          zero_mul, sub_zero, norm_zero]
        nlinarith [hw, sq_nonneg ‖y‖]
      have hx_mem : xIt (k + 1) ∈ X := by
        refine ⟨by simp [xIt, x₀], ?_⟩
        dsimp [xIt, x₀]; simp only [mul_one]; positivity
      have hpr_min : IsMinOn (primalSubproblemObj ψ A ψ 4 0 (xIt k)) X (xIt (k + 1)) := fun x _ ↦ by
        change primalSubproblemObj ψ A ψ 4 0 (xIt k) (xIt (k + 1)) ≤
          primalSubproblemObj ψ A ψ 4 0 (xIt k) x
        have hid : ∀ u z : EuclideanSpace ℝ (Fin 2),
            (1 / 2) * ‖z‖ ^ 2 + 4 * ((1 / 2) * ‖z - u‖ ^ 2) =
              (5 / 2) * ‖z - (4 / 5 : ℝ) • u‖ ^ 2 + (2 / 5) * ‖u‖ ^ 2 := fun u z ↦ by
          rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow,
            Real.norm_eq_abs, sq_abs]; ring
        have hstep_x : xIt (k + 1) = (4 / 5 : ℝ) • xIt k := by dsimp [xIt]; rw [pow_succ', mul_smul]
        simp only [primalSubproblemObj_apply, bregmanDivergence_half_norm_sq, inner_zero_right,
          add_zero, ψ]
        rw [hid (xIt k) (xIt (k + 1)), hid (xIt k) x, hstep_x, sub_self, norm_zero]
        nlinarith [sq_nonneg ‖x - (4 / 5 : ℝ) • xIt k‖]
      exact isTBDAStep_iff.mpr ⟨hy0_mem, hdu (by norm_num) _ (by simp [xIt, x₀]), hx_mem, hpr_min,
        rfl, hy0_mem, hdu hτ _ (by simp [xB, xIt, x₀])⟩
  have hβ_ge : ∀ k : ℕ, 1 ≤ improvedBeta 4 1 1 2 k
    | 0 => by simp
    | _ + 1 => by rw [improvedBeta_succ]; exact le_trans (by norm_num) (le_max_right _ _)
  have hdiss_base : ∀ {τ : ℝ}, 4 ≤ τ → ∀ u u' v vt v',
      1 * bregmanDivergence ψ u' u + 1 * bregmanDivergence φ v' vt +
        1 * bregmanDivergence φ vt v ≤
        tbdaDissipativeTerm A φ ψ φ (1 / 4) 4 4 τ u u' v vt v' := fun {τ} hτ u u' v vt v' ↦ by
    have hin : ⟪A (u' - u), v' - vt⟫_ℝ ≤ (1 / 2) * ‖u' - u‖ ^ 2 + (1 / 2) * ‖v' - vt‖ ^ 2 := by
      rw [hA_in, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ((u' - u) 0 - (v' - vt) 0), sq_nonneg ((u' - u) 1)]
    rw [tbdaDissipativeTerm_def]; simp only [ψ, φ, bregmanDivergence_half_norm_sq, norm_sub_rev u]
    nlinarith [hτ, hin, sq_nonneg ‖u' - u‖, sq_nonneg ‖v' - vt‖, sq_nonneg ‖vt - v‖,
      sq_nonneg ‖v' - v‖]
  refine ⟨Y, ψ, ψ, φ, φ, φ, A, 1 / 4, 4, 4, 1, 1, 1, 2, 5 / 4, 1, 1, 1, 0, 0, xIt, xB,
    fun _ ↦ 0, fun _ ↦ 0,
    fun hA0 ↦ by have h0 := hA_in e₀ y₀; rw [hA0] at h0; simp [e₀, y₀] at h0,
    hX_cl, hX_cvx, hY_cl, hY_cvx, hψ_sc, hψ_sc.convexOn (fun _ ↦ by positivity),
    hψ_diff.continuous,
    by simpa [one_mul] using
      isRelativelyStronglyConvexOn_mul_self convex_univ 1 fun x _ ↦ hψ_diff x,
    by simpa using convexOn_const (0 : ℝ) hX_cvx,
    hφ_sc, hφ_sc.convexOn (fun _ ↦ by positivity), hφ_diff.continuous,
    (strongConvexOn_half_norm_sq hY_cvx).convexOn (fun _ ↦ by positivity),
    by simpa [one_mul] using
      isRelativelyStronglyConvexOn_mul_self convex_univ 1 fun y _ ↦ hφ_diff y,
    by simpa using convexOn_const (0 : ℝ) hY_cvx,
    strongConvexOn_half_norm_sq hY_cvx, strongConvexOn_half_norm_sq hX_cvx,
    strongConvexOn_half_norm_sq hY_cvx, hφ_diff, hψ_diff, hφ_diff,
    by norm_num, by norm_num, zero_lt_one, zero_lt_one, by norm_num, zero_lt_one, one_lt_two,
    one_le_two, by norm_num, by norm_num, by norm_num, ⟨le_rfl, le_rfl⟩,
    (by dsimp [Y]; exact le_rfl),
    fun h ↦ by have : (xIt 0) 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrArg (fun p ↦ p.1 1) h
               simp [xIt, x₀] at this,
    fun x _ y _ ↦ by
      simp only [saddleLagrangian_apply, ψ, φ, map_zero, inner_zero_left, inner_zero_right,
        norm_zero]
      nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖],
    isImprovedTBDASeqWithBeta_iff.mpr ⟨by simp [X, xIt, x₀], (by dsimp [Y]; exact le_rfl),
      fun k ↦ hwit_step k (by linarith [hβ_ge k])⟩,
    isAccelTBDASeq_iff.mpr (isTBDASeq_iff.mpr ⟨by simp [X, xIt, x₀],
      (by dsimp [Y]; exact le_rfl), fun k ↦ by
        rw [show (1 : ℝ) / (5 / 4 - 1) = 4 by norm_num]; exact hwit_step k (by norm_num)⟩),
    zero_lt_one, zero_lt_one, zero_lt_one, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hb := hdiss_base (by linarith [hβ_ge k] : 4 ≤ 4 * improvedBeta 4 1 1 2 k)
      (xIt k) (xIt (k + 1)) 0 0 0
    have hnn : 0 ≤ bregmanDivergence ψ (xIt k) (xIt (k + 1)) := by
      rw [bregmanDivergence_half_norm_sq]; positivity
    linarith [hb, hnn]
  · rw [show (1 : ℝ) / (5 / 4 - 1) = 4 by norm_num]
    have hb := hdiss_base le_rfl (xIt k) (xIt (k + 1)) 0 0 0
    have h1 : 0 ≤ bregmanDivergence ψ (xIt k) (xIt (k + 1)) := by
      rw [bregmanDivergence_half_norm_sq]; positivity
    dsimp only; rw [bregmanDivergence_self] at hb ⊢
    linarith [hb, h1]

end Papers.arxiv_2506_07117
