module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Vyguzov, F. S. Stonyakin,
   "Frank-Wolfe Algorithms for (L0, L1)-smooth functions", arXiv:2510.16468,
   https://arxiv.org/abs/2510.16468, DOI: https://doi.org/10.23952/jnva.10.2026.3.05. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.AffineSmoothness
public import Papers.arxiv_2510_16468.Smoothness

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Adaptive $(L_0, L_1)$-Frank–Wolfe Step Size, Parameter Updates, and Acceptance Check

Formalization of the adaptive step size, pre-loop scaling updates, alternating inner-loop
parameter trace, and backtracking acceptance predicate from Algorithm 2 of A. A. Vyguzov and
F. S. Stonyakin, *Frank-Wolfe Algorithms for $(L_0, L_1)$-smooth functions* (`arXiv:2510.16468`,
compiled source `FW_L0,L1.tex`), on general real Hilbert
spaces `E`.

## Main declarations

- **Adaptive step size**: `Papers.«arxiv-2510.16468».adaptStepSize` (`_def`, `_self`, `_le_one`,
  `_nonneg_of_inner_nonpos`, `_nonneg_of_isLMO`, `_eq_of_lt_one`, `_mul_denom_le_neg_inner`).
- **Pre-loop and inner-loop parameter updates**: `Papers.«arxiv-2510.16468».adaptDivL₀` (`_def`,
  `_pos`, `_le`, `_ge_div_add_one`), `Papers.«arxiv-2510.16468».adaptDivL₁`
  (`_def`, `_pos`, `_le`, `_ge_div_add_one`), `Papers.«arxiv-2510.16468».adaptInnerStep`
  (`_def`, `_false`, `_true`), `Papers.«arxiv-2510.16468».adaptInnerTrace` (`_def`, `_zero`,
  `_succ`, `_inv_nonneg`, `_inv`, `_mono`, `_two_step_growth`, `_even_ge`).
- **Acceptance predicate**: `Papers.«arxiv-2510.16468».adaptCheckPasses` (`_def`, `_iff`,
  `_of_quad_exp_bnd`, `_of_isLocalL0L1Smooth`, `_of_isL0L1Smooth`).

## Source correspondence

- Section 4, Algorithm 2 (`\label{alg:fw_l0l1_adapt}` in `FW_L0,L1.tex`, `arXiv:2510.16468v5`):
  `Papers.«arxiv-2510.16468».adaptStepSize`, `Papers.«arxiv-2510.16468».adaptDivL₀`,
  `Papers.«arxiv-2510.16468».adaptDivL₁`, `Papers.«arxiv-2510.16468».adaptInnerStep`,
  `Papers.«arxiv-2510.16468».adaptInnerTrace`, `Papers.«arxiv-2510.16468».adaptCheckPasses`.
-/

public section

namespace Papers.arxiv_2510_16468

open Optimization Filter Metric Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Adaptive step size -/

section AdaptOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Adaptive $(L_0, L_1)$-Frank–Wolfe step size
`min 1 (-⟪gradient f x, s - x⟫_ℝ / ((L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2 * exp 1))`. -/
noncomputable def adaptStepSize (f : E → ℝ) (L₀ L₁ : ℝ) (x s : E) : ℝ :=
  min 1
    (-⟪gradient f x, s - x⟫_ℝ / ((L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2 * Real.exp 1))

/-- Definitional unfolding of `adaptStepSize`. -/
theorem adaptStepSize_def (f : E → ℝ) (L₀ L₁ : ℝ) (x s : E) :
    adaptStepSize f L₀ L₁ x s =
      min 1 (-⟪gradient f x, s - x⟫_ℝ /
        ((L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2 * Real.exp 1)) := by rfl

/-- At `s = x`, the adaptive step size vanishes. -/
@[simp, grind =]
theorem adaptStepSize_self (f : E → ℝ) (L₀ L₁ : ℝ) (x : E) : adaptStepSize f L₀ L₁ x x = 0 := by
  simp [adaptStepSize_def]

/-- The adaptive step size never exceeds `1`. -/
theorem adaptStepSize_le_one (f : E → ℝ) (L₀ L₁ : ℝ) (x s : E) : adaptStepSize f L₀ L₁ x s ≤ 1 :=
  min_le_left _ _

/-- Nonnegativity of `adaptStepSize` when `0 ≤ L₀`, `0 ≤ L₁`, and
`⟪gradient f x, s - x⟫_ℝ ≤ 0`. -/
theorem adaptStepSize_nonneg_of_inner_nonpos {f : E → ℝ} {L₀ L₁ : ℝ} {x s : E}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hinner : ⟪gradient f x, s - x⟫_ℝ ≤ 0) :
    0 ≤ adaptStepSize f L₀ L₁ x s :=
  le_min zero_le_one (div_nonneg (neg_nonneg.2 hinner) (by positivity))

/-- Nonnegativity of `adaptStepSize` when `0 ≤ L₀`, `0 ≤ L₁`, `x ∈ Q`, and `s` minimizes
`⟪gradient f x, z⟫_ℝ` over `z ∈ Q`. -/
theorem adaptStepSize_nonneg_of_isLMO {Q : Set E} {f : E → ℝ} {L₀ L₁ : ℝ} {x s : E}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hx : x ∈ Q)
    (hlmo : ∀ z ∈ Q, ⟪gradient f x, s⟫_ℝ ≤ ⟪gradient f x, z⟫_ℝ) :
    0 ≤ adaptStepSize f L₀ L₁ x s :=
  adaptStepSize_nonneg_of_inner_nonpos hL₀ hL₁ (by rw [inner_sub_right]; linarith [hlmo x hx])

/-- Closed-form ratio expression for `adaptStepSize` when it is strictly less than `1`. -/
theorem adaptStepSize_eq_of_lt_one {f : E → ℝ} {L₀ L₁ : ℝ} {x s : E}
    (hlt : adaptStepSize f L₀ L₁ x s < 1) :
    adaptStepSize f L₀ L₁ x s =
      -⟪gradient f x, s - x⟫_ℝ / ((L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2 * Real.exp 1) :=
  min_eq_right ((min_lt_iff.1 hlt).resolve_left (lt_irrefl 1)).le

/-- Upper bound on `adaptStepSize` multiplied by its quadratic denominator when the directional
derivative `⟪gradient f x, s - x⟫_ℝ` is nonpositive. -/
theorem adaptStepSize_mul_denom_le_neg_inner {f : E → ℝ} {L₀ L₁ : ℝ} {x s : E}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hinner : ⟪gradient f x, s - x⟫_ℝ ≤ 0) :
    adaptStepSize f L₀ L₁ x s * ((L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2 * Real.exp 1) ≤
      -⟪gradient f x, s - x⟫_ℝ := by
  set D : ℝ := (L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2 * Real.exp 1
  rcases (by positivity : 0 ≤ D).eq_or_lt with hD0 | hDpos
  · rw [← hD0, mul_zero]; linarith
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hDpos.le).trans_eq
      (div_mul_cancel₀ _ hDpos.ne')

end AdaptOperators

/-! ### Pre-loop division and alternating inner-loop updates -/

section ScalarUpdates

/-- Pre-loop division update for `L₀` in the adaptive algorithm:
`L₀ / (rho + L₀ / (L₀ + L₁ * gnorm))`. -/
noncomputable def adaptDivL₀ (L₀ L₁ gnorm rho : ℝ) : ℝ :=
  L₀ / (rho + L₀ / (L₀ + L₁ * gnorm))

/-- Definitional unfolding of `adaptDivL₀`. -/
@[simp, grind =]
theorem adaptDivL₀_def (L₀ L₁ gnorm rho : ℝ) :
    adaptDivL₀ L₀ L₁ gnorm rho = L₀ / (rho + L₀ / (L₀ + L₁ * gnorm)) := by rfl

/-- Pre-loop division update for `L₁` in the adaptive algorithm:
`L₁ / (rho + (L₁ * gnorm) / (L₀ + L₁ * gnorm))`. -/
noncomputable def adaptDivL₁ (L₀ L₁ gnorm rho : ℝ) : ℝ :=
  L₁ / (rho + (L₁ * gnorm) / (L₀ + L₁ * gnorm))

/-- Definitional unfolding of `adaptDivL₁`. -/
@[simp, grind =]
theorem adaptDivL₁_def (L₀ L₁ gnorm rho : ℝ) :
    adaptDivL₁ L₀ L₁ gnorm rho = L₁ / (rho + (L₁ * gnorm) / (L₀ + L₁ * gnorm)) := by rfl

/-- Single alternating inner-loop update step on `(L₀, L₁, toggle)`: if `toggle = false`,
updates `L₀` to `min (L₀ * (rho - L₀ / (L₀ + L₁ * gnorm))) L₀Max` and flips `toggle` to `true`;
otherwise updates `L₁` to `min (L₁ * (rho - (L₁ * gnorm) / (L₀ + L₁ * gnorm))) L₁Max` and flips
`toggle` to `false`. -/
noncomputable def adaptInnerStep (gnorm rho L₀Max L₁Max : ℝ) (st : ℝ × ℝ × Bool) :
    ℝ × ℝ × Bool :=
  if st.2.2 = false then
    (min (st.1 * (rho - st.1 / (st.1 + st.2.1 * gnorm))) L₀Max, st.2.1, true)
  else
    (st.1, min (st.2.1 * (rho - (st.2.1 * gnorm) / (st.1 + st.2.1 * gnorm))) L₁Max, false)

/-- Definitional unfolding of `adaptInnerStep`. -/
theorem adaptInnerStep_def (gnorm rho L₀Max L₁Max : ℝ) (st : ℝ × ℝ × Bool) :
    adaptInnerStep gnorm rho L₀Max L₁Max st =
      if st.2.2 = false then
        (min (st.1 * (rho - st.1 / (st.1 + st.2.1 * gnorm))) L₀Max, st.2.1, true)
      else
        (st.1, min (st.2.1 * (rho - (st.2.1 * gnorm) / (st.1 + st.2.1 * gnorm))) L₁Max,
          false) := by rfl

/-- Evaluation of `adaptInnerStep` when the toggle is `false`. -/
@[simp, grind =]
theorem adaptInnerStep_false (gnorm rho L₀Max L₁Max L₀ L₁ : ℝ) :
    adaptInnerStep gnorm rho L₀Max L₁Max (L₀, L₁, false) =
      (min (L₀ * (rho - L₀ / (L₀ + L₁ * gnorm))) L₀Max, L₁, true) := by rfl

/-- Evaluation of `adaptInnerStep` when the toggle is `true`. -/
@[simp, grind =]
theorem adaptInnerStep_true (gnorm rho L₀Max L₁Max L₀ L₁ : ℝ) :
    adaptInnerStep gnorm rho L₀Max L₁Max (L₀, L₁, true) =
      (L₀, min (L₁ * (rho - (L₁ * gnorm) / (L₀ + L₁ * gnorm))) L₁Max, false) := by rfl

/-- Inner-loop state trace iterating `adaptInnerStep` from `(L₀_init, L₁_init, tog_init)`. -/
noncomputable def adaptInnerTrace (gnorm rho L₀Max L₁Max L₀_init L₁_init : ℝ)
    (tog_init : Bool) : ℕ → ℝ × ℝ × Bool :=
  Nat.rec (L₀_init, L₁_init, tog_init) (fun _ st ↦ adaptInnerStep gnorm rho L₀Max L₁Max st)

/-- Definitional unfolding of `adaptInnerTrace`. -/
theorem adaptInnerTrace_def (gnorm rho L₀Max L₁Max L₀_init L₁_init : ℝ) (tog_init : Bool)
    (n : ℕ) :
    adaptInnerTrace gnorm rho L₀Max L₁Max L₀_init L₁_init tog_init n =
      Nat.rec (L₀_init, L₁_init, tog_init)
        (fun _ st ↦ adaptInnerStep gnorm rho L₀Max L₁Max st) n := by rfl

/-- Initial state of `adaptInnerTrace` at step `0`. -/
@[simp, grind =]
theorem adaptInnerTrace_zero (gnorm rho L₀Max L₁Max L₀_init L₁_init : ℝ) (tog_init : Bool) :
    adaptInnerTrace gnorm rho L₀Max L₁Max L₀_init L₁_init tog_init 0 =
      (L₀_init, L₁_init, tog_init) := by rfl

/-- Recursive step of `adaptInnerTrace` at `n + 1`. -/
@[simp, grind =]
theorem adaptInnerTrace_succ (gnorm rho L₀Max L₁Max L₀_init L₁_init : ℝ) (tog_init : Bool)
    (n : ℕ) :
    adaptInnerTrace gnorm rho L₀Max L₁Max L₀_init L₁_init tog_init (n + 1) =
      adaptInnerStep gnorm rho L₀Max L₁Max
        (adaptInnerTrace gnorm rho L₀Max L₁Max L₀_init L₁_init tog_init n) := by rfl

private theorem div_sum_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a / (a + b) ≤ 1 := by
  rcases (add_nonneg ha hb).eq_or_lt with h0 | hpos
  · simp [show a = 0 by linarith]
  · rw [div_le_one hpos]; linarith

/-- Positivity of `adaptDivL₀` when `0 < L₀`, `0 ≤ L₁`, `0 ≤ gnorm`, and `0 < rho`. -/
theorem adaptDivL₀_pos {L₀ L₁ gnorm rho : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁)
    (hg : 0 ≤ gnorm) (hrho : 0 < rho) : 0 < adaptDivL₀ L₀ L₁ gnorm rho :=
  div_pos hL₀ (add_pos_of_pos_of_nonneg hrho (div_nonneg hL₀.le (by positivity)))

/-- Positivity of `adaptDivL₁` when `0 ≤ L₀`, `0 < L₁`, `0 ≤ gnorm`, and `0 < rho`. -/
theorem adaptDivL₁_pos {L₀ L₁ gnorm rho : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁)
    (hg : 0 ≤ gnorm) (hrho : 0 < rho) : 0 < adaptDivL₁ L₀ L₁ gnorm rho :=
  div_pos hL₁ (add_pos_of_pos_of_nonneg hrho (div_nonneg (mul_nonneg hL₁.le hg) (by positivity)))

/-- Upper bound `adaptDivL₀ L₀ L₁ gnorm rho ≤ L₀` when `1 ≤ rho` and parameters are
nonnegative. -/
theorem adaptDivL₀_le {L₀ L₁ gnorm rho : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hg : 0 ≤ gnorm) (hrho : 1 ≤ rho) : adaptDivL₀ L₀ L₁ gnorm rho ≤ L₀ :=
  div_le_self hL₀ (hrho.trans (le_add_of_nonneg_right (div_nonneg hL₀ (by positivity))))

/-- Upper bound `adaptDivL₁ L₀ L₁ gnorm rho ≤ L₁` when `1 ≤ rho` and parameters are
nonnegative. -/
theorem adaptDivL₁_le {L₀ L₁ gnorm rho : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hg : 0 ≤ gnorm) (hrho : 1 ≤ rho) : adaptDivL₁ L₀ L₁ gnorm rho ≤ L₁ :=
  div_le_self hL₁
    (hrho.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg hL₁ hg) (by positivity))))

/-- Lower bound `L₀ / (rho + 1) ≤ adaptDivL₀ L₀ L₁ gnorm rho` for `0 < rho` and nonnegative
parameters. -/
theorem adaptDivL₀_ge_div_add_one {L₀ L₁ gnorm rho : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hg : 0 ≤ gnorm) (hrho : 0 < rho) : L₀ / (rho + 1) ≤ adaptDivL₀ L₀ L₁ gnorm rho :=
  div_le_div_of_nonneg_left hL₀ (by positivity [div_nonneg hL₀ (by positivity)])
    (add_le_add_right (div_sum_le_one hL₀ (mul_nonneg hL₁ hg)) rho)

/-- Lower bound `L₁ / (rho + 1) ≤ adaptDivL₁ L₀ L₁ gnorm rho` for `0 < rho` and nonnegative
parameters. -/
theorem adaptDivL₁_ge_div_add_one {L₀ L₁ gnorm rho : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hg : 0 ≤ gnorm) (hrho : 0 < rho) : L₁ / (rho + 1) ≤ adaptDivL₁ L₀ L₁ gnorm rho := by
  have hle : (L₁ * gnorm) / (L₀ + L₁ * gnorm) ≤ 1 := by
    rw [add_comm L₀]; exact div_sum_le_one (mul_nonneg hL₁ hg) hL₀
  exact div_le_div_of_nonneg_left hL₁
    (by positivity [div_nonneg (mul_nonneg hL₁ hg) (by positivity)]) (by linarith)

private theorem adaptInnerTrace_inv_gen {P : ℝ → Prop} {gnorm rho L₀Max L₁Max L₀d L₁d : ℝ}
    (tog_init : Bool) (h0 : P L₀d ∧ L₀d ≤ L₀Max ∧ P L₁d ∧ L₁d ≤ L₁Max)
    (h1 : ∀ a b, P a → a ≤ L₀Max → P b → b ≤ L₁Max →
      P (min (a * (rho - a / (a + b * gnorm))) L₀Max))
    (h2 : ∀ a b, P a → a ≤ L₀Max → P b → b ≤ L₁Max →
      P (min (b * (rho - (b * gnorm) / (a + b * gnorm))) L₁Max)) (n : ℕ) :
    let st := adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init n
    P st.1 ∧ st.1 ≤ L₀Max ∧ P st.2.1 ∧ st.2.1 ≤ L₁Max := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    rcases ih with ⟨ha, ham, hb, hbm⟩
    rw [adaptInnerTrace_succ, adaptInnerStep_def]; split_ifs
    · exact ⟨h1 _ _ ha ham hb hbm, min_le_right _ _, hb, hbm⟩
    · exact ⟨ha, ham, h2 _ _ ha ham hb hbm, min_le_right _ _⟩

/-- Nonnegativity and upper-cap invariance along `adaptInnerTrace` for `1 ≤ rho`. -/
theorem adaptInnerTrace_inv_nonneg {gnorm rho L₀Max L₁Max L₀d L₁d : ℝ} (tog_init : Bool)
    (hg : 0 ≤ gnorm) (hrho : 1 ≤ rho) (hL₀d : 0 ≤ L₀d) (hL₀Max : L₀d ≤ L₀Max)
    (hL₁d : 0 ≤ L₁d) (hL₁Max : L₁d ≤ L₁Max) (n : ℕ) :
    let st := adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init n
    0 ≤ st.1 ∧ st.1 ≤ L₀Max ∧ 0 ≤ st.2.1 ∧ st.2.1 ≤ L₁Max :=
  adaptInnerTrace_inv_gen tog_init ⟨hL₀d, hL₀Max, hL₁d, hL₁Max⟩
    (fun a b ha _ hb _ ↦ le_min
      (mul_nonneg ha (by linarith [div_sum_le_one ha (mul_nonneg hb hg)])) (hL₀d.trans hL₀Max))
    (fun a b ha _ hb _ ↦ le_min (mul_nonneg hb (by
      have := div_sum_le_one (mul_nonneg hb hg) ha; rw [add_comm] at this; linarith))
      (hL₁d.trans hL₁Max)) n

/-- Strict positivity and upper-cap invariance along `adaptInnerTrace` for `1 < rho`. -/
theorem adaptInnerTrace_inv {gnorm rho L₀Max L₁Max L₀d L₁d : ℝ} (tog_init : Bool)
    (hg : 0 ≤ gnorm) (hrho : 1 < rho) (hL₀d : 0 < L₀d) (hL₀Max : L₀d ≤ L₀Max)
    (hL₁d : 0 < L₁d) (hL₁Max : L₁d ≤ L₁Max) (n : ℕ) :
    let st := adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init n
    0 < st.1 ∧ st.1 ≤ L₀Max ∧ 0 < st.2.1 ∧ st.2.1 ≤ L₁Max :=
  adaptInnerTrace_inv_gen tog_init ⟨hL₀d, hL₀Max, hL₁d, hL₁Max⟩
    (fun a b ha _ hb _ ↦ lt_min (mul_pos ha
      (by linarith [div_sum_le_one ha.le (mul_nonneg hb.le hg)])) (hL₀d.trans_le hL₀Max))
    (fun a b ha _ hb _ ↦ lt_min (mul_pos hb (by
      have := div_sum_le_one (mul_nonneg hb.le hg) ha.le; rw [add_comm] at this; linarith))
      (hL₁d.trans_le hL₁Max)) n

/-- Componentwise nondecreasing monotonicity of `adaptInnerTrace` in the step index when
`2 ≤ rho`. -/
theorem adaptInnerTrace_mono {gnorm rho L₀Max L₁Max L₀d L₁d : ℝ} (tog_init : Bool)
    (hg : 0 ≤ gnorm) (hrho : 2 ≤ rho) (hL₀d : 0 ≤ L₀d) (hL₀Max : L₀d ≤ L₀Max)
    (hL₁d : 0 ≤ L₁d) (hL₁Max : L₁d ≤ L₁Max) : ∀ {m n : ℕ}, m ≤ n →
      (adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init m).1 ≤
        (adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init n).1 ∧
      (adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init m).2.1 ≤
        (adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init n).2.1 := by
  have hrho1 : 1 ≤ rho := by linarith
  have hstep : ∀ k : ℕ, (adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init k).1 ≤
        (adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init (k + 1)).1 ∧
      (adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init k).2.1 ≤
        (adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init (k + 1)).2.1 := fun k ↦ by
    obtain ⟨h1, h1m, h2, h2m⟩ :=
      adaptInnerTrace_inv_nonneg tog_init hg hrho1 hL₀d hL₀Max hL₁d hL₁Max k
    set st := adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init k
    rw [adaptInnerTrace_succ, adaptInnerStep_def]; split_ifs
    · have := div_sum_le_one h1 (mul_nonneg h2 hg)
      exact ⟨le_min (le_mul_of_one_le_right h1 (by linarith)) h1m, le_rfl⟩
    · have : (st.2.1 * gnorm) / (st.1 + st.2.1 * gnorm) ≤ 1 := by
        rw [add_comm]; exact div_sum_le_one (mul_nonneg h2 hg) h1
      exact ⟨le_rfl, le_min (le_mul_of_one_le_right h2 (by linarith)) h2m⟩
  intro m n hmn; induction hmn with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step n _ ih => exact ⟨ih.1.trans (hstep n).1, ih.2.trans (hstep n).2⟩

/-- Two-step geometric growth lower bound up to `(L₀Max, L₁Max)` along `adaptInnerTrace` for
`2 < rho`. -/
theorem adaptInnerTrace_two_step_growth {gnorm rho L₀Max L₁Max L₀d L₁d : ℝ}
    (tog_init : Bool) (hg : 0 ≤ gnorm) (hrho : 2 < rho) (hL₀d : 0 < L₀d) (hL₀Max : L₀d ≤ L₀Max)
    (hL₁d : 0 < L₁d) (hL₁Max : L₁d ≤ L₁Max) (j : ℕ) :
    let st0 := adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init j
    let st2 := adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init (j + 2)
    min ((rho - 1) * st0.1) L₀Max ≤ st2.1 ∧ min ((rho - 1) * st0.2.1) L₁Max ≤ st2.2.1 := by
  have hrho1 : 1 < rho := by linarith
  have hinv0 := adaptInnerTrace_inv tog_init hg hrho1 hL₀d hL₀Max hL₁d hL₁Max j
  have hinv1 := adaptInnerTrace_inv tog_init hg hrho1 hL₀d hL₀Max hL₁d hL₁Max (j + 1)
  have hm12 :=
    adaptInnerTrace_mono tog_init hg hrho.le hL₀d.le hL₀Max hL₁d.le hL₁Max (Nat.le_succ (j + 1))
  set st0 := adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init j
  set st1 := adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init (j + 1)
  set st2 := adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init (j + 2)
  have haux : ∀ {a b A : ℝ}, 0 ≤ a → 0 ≤ b →
      min ((rho - 1) * a) A ≤ min (a * (rho - a / (a + b))) A := fun ha hb ↦
    min_le_min ((mul_le_mul_of_nonneg_right (by linarith [div_sum_le_one ha hb]) ha).trans_eq
      (mul_comm _ _)) le_rfl
  have haux' : ∀ {a b A : ℝ}, 0 ≤ a → 0 ≤ b →
      min ((rho - 1) * b) A ≤ min (b * (rho - (b * gnorm) / (a + b * gnorm))) A := fun ha hb ↦
    min_le_min ((mul_le_mul_of_nonneg_right (by
      have := div_sum_le_one (mul_nonneg hb hg) ha; rw [add_comm] at this; linarith) hb).trans_eq
        (mul_comm _ _)) le_rfl
  cases htog : st0.2.2
  · have h1 : st1 = (min (st0.1 * (rho - st0.1 / (st0.1 + st0.2.1 * gnorm))) L₀Max,
        st0.2.1, true) := by
      change adaptInnerStep _ _ _ _ st0 = _; rw [adaptInnerStep_def, htog]; rfl
    have h2 : st2 = (st1.1, min (st0.2.1 * (rho - (st0.2.1 * gnorm) /
        (st1.1 + st0.2.1 * gnorm))) L₁Max, false) := by
      change adaptInnerStep _ _ _ _ st1 = _
      rw [adaptInnerStep_def, show st1.2.2 = true by rw [h1], show st1.2.1 = st0.2.1 by rw [h1]]
      rfl
    exact ⟨(show min ((rho - 1) * st0.1) L₀Max ≤ st1.1 from h1 ▸ haux hinv0.1.le
        (mul_nonneg hinv0.2.2.1.le hg)).trans hm12.1, h2 ▸ haux' hinv1.1.le hinv0.2.2.1.le⟩
  · have h1 : st1 = (st0.1, min (st0.2.1 * (rho - (st0.2.1 * gnorm) /
        (st0.1 + st0.2.1 * gnorm))) L₁Max, false) := by
      change adaptInnerStep _ _ _ _ st0 = _; rw [adaptInnerStep_def, htog]; rfl
    have h2 : st2 = (min (st0.1 * (rho - st0.1 / (st0.1 + st1.2.1 * gnorm))) L₀Max,
        st1.2.1, true) := by
      change adaptInnerStep _ _ _ _ st1 = _
      rw [adaptInnerStep_def, show st1.2.2 = false by rw [h1], show st1.1 = st0.1 by rw [h1]]
      rfl
    exact ⟨h2 ▸ haux hinv0.1.le (mul_nonneg hinv1.2.2.1.le hg),
      (show min ((rho - 1) * st0.2.1) L₁Max ≤ st1.2.1 from
        h1 ▸ haux' hinv0.1.le hinv0.2.2.1.le).trans hm12.2⟩

/-- Exponential lower bound up to `(L₀Max, L₁Max)` at even step indices `2 * m` along
`adaptInnerTrace` for `2 < rho`. -/
theorem adaptInnerTrace_even_ge {gnorm rho L₀Max L₁Max L₀d L₁d : ℝ} (tog_init : Bool)
    (hg : 0 ≤ gnorm) (hrho : 2 < rho) (hL₀d : 0 < L₀d) (hL₀Max : L₀d ≤ L₀Max)
    (hL₁d : 0 < L₁d) (hL₁Max : L₁d ≤ L₁Max) (m : ℕ) :
    let st := adaptInnerTrace gnorm rho L₀Max L₁Max L₀d L₁d tog_init (2 * m)
    min ((rho - 1) ^ m * L₀d) L₀Max ≤ st.1 ∧ min ((rho - 1) ^ m * L₁d) L₁Max ≤ st.2.1 := by
  induction m with
  | zero => simp [hL₀Max, hL₁Max]
  | succ k ih =>
    have h2 := adaptInnerTrace_two_step_growth tog_init hg hrho hL₀d hL₀Max hL₁d hL₁Max (2 * k)
    have hr : 0 < rho - 1 := by linarith
    have hr1 : 1 ≤ rho - 1 := by linarith
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    have hstep_aux : ∀ {a A b C : ℝ}, 0 < a → a ≤ A → min ((rho - 1) ^ k * a) A ≤ b →
        min ((rho - 1) * b) A ≤ C → min ((rho - 1) ^ (k + 1) * a) A ≤ C :=
      fun {a A b C} ha hA h1 h2 ↦ by
        refine le_trans ?_ h2; rw [pow_succ', mul_assoc]
        rcases le_total ((rho - 1) ^ k * a) A with hle | hge
        · rw [min_eq_left hle] at h1
          exact min_le_min_right _ (mul_le_mul_of_nonneg_left h1 hr.le)
        · rw [min_eq_right hge] at h1
          exact le_min ((min_le_right _ _).trans
            ((le_mul_of_one_le_left (ha.le.trans hA) hr1).trans
              (mul_le_mul_of_nonneg_left h1 hr.le))) (min_le_right _ _)
    exact ⟨hstep_aux hL₀d hL₀Max ih.1 h2.1, hstep_aux hL₁d hL₁Max ih.2 h2.2⟩

end ScalarUpdates

/-! ### Adaptive backtracking acceptance predicate -/

section AdaptiveCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Adaptive backtracking acceptance condition at `(x, s)` for parameters `(L₀, L₁)`:
`f (x + α • d) ≤ f x + α * ⟪gradient f x, d⟫_ℝ + (a * exp 1 / 2) * α ^ 2 * ‖d‖ ^ 2`,
where `d = s - x`, `a = L₀ + L₁ * ‖gradient f x‖`, and `α = adaptStepSize f L₀ L₁ x s`. -/
def adaptCheckPasses (f : E → ℝ) (x s : E) (L₀ L₁ : ℝ) : Prop :=
  let a := L₀ + L₁ * ‖gradient f x‖; let d := s - x; let α := adaptStepSize f L₀ L₁ x s
  f (x + α • d) ≤ f x + α * ⟪gradient f x, d⟫_ℝ + (a * Real.exp 1 / 2) * α ^ 2 * ‖d‖ ^ 2

/-- Definitional unfolding of `adaptCheckPasses`. -/
theorem adaptCheckPasses_def (f : E → ℝ) (x s : E) (L₀ L₁ : ℝ) :
    adaptCheckPasses f x s L₀ L₁ =
      (let a := L₀ + L₁ * ‖gradient f x‖; let d := s - x; let α := adaptStepSize f L₀ L₁ x s
       f (x + α • d) ≤ f x + α * ⟪gradient f x, d⟫_ℝ + (a * Real.exp 1 / 2) * α ^ 2 * ‖d‖ ^ 2) :=
  by rfl

/-- Characterization of `adaptCheckPasses`. -/
@[simp, grind =]
theorem adaptCheckPasses_iff {f : E → ℝ} {x s : E} {L₀ L₁ : ℝ} :
    adaptCheckPasses f x s L₀ L₁ ↔
      let a := L₀ + L₁ * ‖gradient f x‖; let d := s - x; let α := adaptStepSize f L₀ L₁ x s
      f (x + α • d) ≤ f x + α * ⟪gradient f x, d⟫_ℝ + (a * Real.exp 1 / 2) * α ^ 2 * ‖d‖ ^ 2 :=
  Iff.rfl

/-- Acceptance of `adaptCheckPasses` at `(L₀', L₁')` from an exponential quadratic upper bound
with parameters `(L₀, L₁)` satisfying `0 ≤ L₀ ≤ L₀'`, `0 ≤ L₁ ≤ L₁'`, `0 < L₀'`, `0 < L₁'`, and
`⟪gradient f x, s - x⟫_ℝ ≤ 0`. -/
theorem adaptCheckPasses_of_quad_exp_bnd {f : E → ℝ} {L₀ L₁ L₀' L₁' : ℝ} {x s : E}
    (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁) (hL₀ : L₀ ≤ L₀') (hL₁ : L₁ ≤ L₁')
    (hL₀' : 0 < L₀') (hL₁' : 0 < L₁') (hinner : ⟪gradient f x, s - x⟫_ℝ ≤ 0)
    (hub : ∀ y : E, f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
      (L₀ + L₁ * ‖gradient f x‖) / 2 * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖ ^ 2) :
    adaptCheckPasses f x s L₀' L₁' := by
  rw [adaptCheckPasses_iff]; dsimp only
  set d := s - x; set a := L₀ + L₁ * ‖gradient f x‖; set a' := L₀' + L₁' * ‖gradient f x‖
  set α := adaptStepSize f L₀' L₁' x s
  have hα_nn := adaptStepSize_nonneg_of_inner_nonpos hL₀'.le hL₁'.le hinner
  have ha' : 0 < a' := by positivity
  have hdesc := hub (x + α • d)
  rw [add_sub_cancel_left, inner_smul_right, show x - (x + α • d) = -(α • d) by abel, norm_neg,
    norm_smul, Real.norm_of_nonneg hα_nn] at hdesc
  have hL₁_norm : L₁ * (α * ‖d‖) ≤ 1 := by
    rcases eq_or_ne ‖d‖ 0 with hd0 | hdne
    · simp [hd0]
    · have hdpos := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hdne)
      have hα_le : α ≤ -⟪gradient f x, d⟫_ℝ / (a' * ‖d‖ ^ 2 * Real.exp 1) := min_le_right _ _
      have hcs : -⟪gradient f x, d⟫_ℝ ≤ ‖gradient f x‖ * ‖d‖ := by
        rw [← inner_neg_right]; exact (real_inner_le_norm _ (-d)).trans_eq (by rw [norm_neg])
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc L₁ * (α * ‖d‖) ≤ L₁' * (α * ‖d‖) :=
            mul_le_mul_of_nonneg_right hL₁ (mul_nonneg hα_nn hdpos.le)
        _ ≤ L₁' * ((-⟪gradient f x, d⟫_ℝ / (a' * ‖d‖ ^ 2 * Real.exp 1)) * ‖d‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα_le hdpos.le) hL₁'.le
        _ ≤ L₁' * ((‖gradient f x‖ * ‖d‖ / (a' * ‖d‖ ^ 2 * Real.exp 1)) * ‖d‖) := by gcongr
        _ = (L₁' * ‖gradient f x‖) / (a' * Real.exp 1) := by field_simp [hdpos.ne', ha'.ne']
        _ ≤ a' / (a' * 1) := div_le_div₀ (by positivity) (by simp only [a']; linarith)
            (by positivity) (mul_le_mul_of_nonneg_left he1 ha'.le)
        _ = 1 := by simp [ha'.ne']
  have ha_le : a ≤ a' := add_le_add hL₀ (mul_le_mul_of_nonneg_right hL₁ (norm_nonneg _))
  have ha_nn : 0 ≤ a := by simp only [a]; positivity
  have hexp_le : Real.exp (L₁ * (α * ‖d‖)) ≤ Real.exp 1 := Real.exp_le_exp.2 hL₁_norm
  have hmul : a / 2 * Real.exp (L₁ * (α * ‖d‖)) * (α * ‖d‖) ^ 2 ≤
      (a' * Real.exp 1 / 2) * α ^ 2 * ‖d‖ ^ 2 :=
    (by gcongr : a / 2 * Real.exp (L₁ * (α * ‖d‖)) * (α * ‖d‖) ^ 2 ≤
      a' / 2 * Real.exp 1 * (α * ‖d‖) ^ 2).trans_eq (by ring)
  linarith

/-- **Acceptance of the adaptive check under local `(L₀, L₁)`-smoothness** whenever
`L₀ ≤ L₀'`, `L₁ ≤ L₁'`, `0 < L₀'`, `0 < L₁'`, and `⟪gradient f x, s - x⟫_ℝ ≤ 0`. -/
theorem adaptCheckPasses_of_isLocalL0L1Smooth {L₀ L₁ L₀' L₁' : ℝ} {f : E → ℝ} {x s : E}
    (hf : IsLocalL0L1Smooth L₀ L₁ f) (hL₀ : L₀ ≤ L₀') (hL₁ : L₁ ≤ L₁')
    (hL₀' : 0 < L₀') (hL₁' : 0 < L₁') (hinner : ⟪gradient f x, s - x⟫_ℝ ≤ 0) :
    adaptCheckPasses f x s L₀' L₁' :=
  adaptCheckPasses_of_quad_exp_bnd hf.nonneg_left hf.nonneg_right hL₀ hL₁ hL₀' hL₁' hinner
    (hf.apply_le_add_inner_add_exp_mul_norm_sq x)

/-- **Acceptance of the adaptive check under `IsL0L1Smooth`** whenever `0 ≤ L₀ ≤ L₀'`,
`0 ≤ L₁ ≤ L₁'`, `0 < L₀'`, `0 < L₁'`, and `⟪gradient f x, s - x⟫_ℝ ≤ 0`. -/
theorem adaptCheckPasses_of_isL0L1Smooth {L₀ L₁ L₀' L₁' : ℝ} {f : E → ℝ} {x s : E}
    (hf : IsL0L1Smooth L₀ L₁ f) (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁)
    (hL₀ : L₀ ≤ L₀') (hL₁ : L₁ ≤ L₁') (hL₀' : 0 < L₀') (hL₁' : 0 < L₁')
    (hinner : ⟪gradient f x, s - x⟫_ℝ ≤ 0) :
    adaptCheckPasses f x s L₀' L₁' :=
  adaptCheckPasses_of_quad_exp_bnd hL₀_nn hL₁_nn hL₀ hL₁ hL₀' hL₁' hinner
    (isL0L1Smooth_apply_le_add_inner_add_exp_mul_norm_sq hf hL₀_nn hL₁_nn x)

end AdaptiveCheck

end Papers.arxiv_2510_16468

end
