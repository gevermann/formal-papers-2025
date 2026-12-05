module

/-
Source paper attribution (adapted work):
Ruslan R. Boyko, "On Non-Uniqueness of Solutions to Degenerate Parabolic Equations in the Context
of Option Pricing in the Heston Model", arXiv:2511.11288 (v1), https://arxiv.org/abs/2511.11288.
Copyright (c) 2025 Ruslan R. Boyko, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties; see Section 5
of CC BY 4.0 for the disclaimer of warranties). This Lean 4 file is an AI-generated formalization
adapted from the source preprint; no endorsement by the original author is implied.
-/

public import PaperLib.Analysis.PDE.DegenerateParabolic.PowerDegenerate

/-!
# Singular Volatility Bubbles, Feller Reduction, and Power-Degenerate Sharpness at $\alpha = 3/2$

This file formalizes the auxiliary volatility PDE analysis, Feller and constant-elasticity (CEV)
coordinate reductions, and explicit non-uniqueness (bubble) constructions from Sections 2, 3.3,
and 4 of Ruslan R. Boyko, *On Non-Uniqueness of Solutions to Degenerate Parabolic Equations in the
Context of Option Pricing in the Heston Model* (`arXiv:2511.11288v1`):

* **Section 2 — Heston–Loewenstein–Willard auxiliary volatility PDE and singular bubble**:
  the backward degenerate volatility operator
  `hlwVolatilityOp σ r Π v t = (v σ² / 2) Π_{vv} + σ² Π_v + Π_t - r Π` and its nontrivial
  zero-terminal-value singular solution
  `hlwSingularBubble σ r T v t = v⁻¹ exp(-r (T - t) - 2 v / (σ² (T - t)))` (`0 < v`, `t < T`),
  establishing joint smoothness on `(0, ∞) × (-∞, T)`, joint continuity right up to the terminal
  slice `(0, ∞) × (-∞, T]`, exact PDE satisfaction, and the `v⁻¹ exp(-r (T - t))` blow-up as
  `v → 0⁺`.
* **Section 3.3 — Forward/backward Feller operators and CEV reduction**:
  the divergence-form forward Feller operator
  `forwardFellerDivOp a b c u τ x = ∂_τ u - ((a x u)_{xx} - ((b x + c) u)_x)`, its product-rule
  identity `forwardFellerDivOp a b c u τ x = backwardFellerOp a (-b) (2 a - c) u τ x + b u τ x`,
  the coordinate reduction of `hlwVolatilityOp σ 0` under `v = (σ² / 4) x`, `t = T - τ` to
  `-backwardFellerOp 2 0 4` (`Π_τ = 2 x Π_{xx} + 4 Π_x`), and the reciprocal reduction `x = y⁻¹`
  to `powerDegenerateOp 2 (3 / 2)` (`Π_τ = 2 y³ Π_{yy}`), together with the correspondence between
  `o(v⁻¹)` behavior as `v → 0⁺` and sublinear growth `o(y)` as `y → +∞`.
* **Section 3.3 — Cox–Hobson (`α = 2`) asset vs. bubble comparison**:
  comparison between `coxHobsonAsset` (`y (1 - 2 Φ(-1 / (σ y √t)))`, which has initial limit `y`
  and sublinear spatial slope `0`) and the complementary bubble `coxHobsonBubble`
  (`2 y Φ(-1 / (σ y √t))`, which vanishes at `t = 0` and has unit asymptotic slope at `+∞`),
  witnessing sharpness of sublinear growth for `α = 2`.
* **Sections 3.3 & 4 — Boyko's `α = 3 / 2` power-degenerate bubble and sharpness theorem**:
  `boykoThreeHalvesBubble σ τ y = (4 y / σ²) exp(-1 / (2 y τ))` (`0 < τ`, `0 < y`), its exact
  coordinate-change origin from `hlwSingularBubble`, joint continuity on the entire closed quadrant
  `[0, ∞) × [0, ∞)`, classical satisfaction of `powerDegenerateOp 2 (3 / 2) u = 0`, exact linear
  asymptotic slope `4 / σ²` as `y → +∞`, and the sharpness theorem contrasting sublinear-growth
  uniqueness with the one-parameter linear-growth non-uniqueness family
  `c • boykoThreeHalvesBubble σ`.

## Main declarations

* `Papers.arxiv_2511_11288.hlwVolatilityOp`, `Papers.arxiv_2511_11288.hlwSingularBubble`,
  `Papers.arxiv_2511_11288.continuousOn_hlwSingularBubble`,
  `Papers.arxiv_2511_11288.hlwVolatilityOp_hlwSingularBubble`,
  `Papers.arxiv_2511_11288.hlwVolatilityOp_add_hlwSingularBubble`,
  `Papers.arxiv_2511_11288.tendsto_mul_hlwSingularBubble_nhdsGT_zero`,
  `Papers.arxiv_2511_11288.tendsto_hlwSingularBubble_nhdsGT_zero_atTop`: auxiliary volatility PDE
  and singular zero-terminal solution.
* `Papers.arxiv_2511_11288.forwardFellerDivOp`,
  `Papers.arxiv_2511_11288.forwardFellerDivOp_eq_backwardFellerOp`,
  `Papers.arxiv_2511_11288.forwardFellerDivOp_two_zero_four_ne_backwardFellerOp`,
  `Papers.arxiv_2511_11288.feller_three_halves_drift_discrepancy`,
  `Papers.arxiv_2511_11288.hlwVolatilityOp_comp_fellerCoord`,
  `Papers.arxiv_2511_11288.backwardFellerOp_two_zero_four_comp_hlwCoord`,
  `Papers.arxiv_2511_11288.powerDegenerateOp_two_three_halves_comp_hlwCoord`,
  `Papers.arxiv_2511_11288.tendsto_hlwCoord_div_atTop_iff_tendsto_mul_nhdsGT_zero`: Feller
  expansion, drift comparison, and exact volatility-to-Feller-to-CEV reductions.
* `Papers.arxiv_2511_11288.coxHobsonAsset_initial_ne_zero_and_sublinear_slope`,
  `Papers.arxiv_2511_11288.coxHobson_alpha_two_sharpness`: behavior of `\eqref{Example}`
  (`coxHobsonAsset`) versus `coxHobsonBubble` and sharpness of sublinear growth at `α = 2`.
* `Papers.arxiv_2511_11288.boykoThreeHalvesBubble`,
  `Papers.arxiv_2511_11288.boykoThreeHalvesBubble_eq_hlwSingularBubble`,
  `Papers.arxiv_2511_11288.continuousOn_boykoThreeHalvesBubble`,
  `Papers.arxiv_2511_11288.powerDegenerateOp_boykoThreeHalvesBubble`,
  `Papers.arxiv_2511_11288.tendsto_boykoThreeHalvesBubble_div_atTop`,
  `Papers.arxiv_2511_11288.not_hasSublinearGrowthOn_boykoThreeHalvesBubble`,
  `Papers.arxiv_2511_11288.eq_of_powerDegenerateOp_two_three_halves_eq_on_Ici`,
  `Papers.arxiv_2511_11288.eq_of_powerDegenerateOp_two_three_halves_eq_on_Ioi`,
  `Papers.arxiv_2511_11288.boyko_three_halves_sublinear_sharpness`: Boyko's `α = 3 / 2` bubble
  and sharpness of sublinear growth for `Π_τ = 2 y³ Π_{yy}`.

## Source correspondence

* Section 2, `\eqref{eq:Pi_add}` and `\eqref{eq:Heston_solution}` (lines 155–169) —
  `hlwVolatilityOp`, `hlwSingularBubble`, `continuousOn_hlwSingularBubble`,
  `hlwVolatilityOp_hlwSingularBubble`, `hlwVolatilityOp_add_hlwSingularBubble`,
  `tendsto_mul_hlwSingularBubble_nhdsGT_zero`, `tendsto_hlwSingularBubble_nhdsGT_zero_atTop`.
* Subsection 3.3, `\eqref{eq:Feller}`, `\eqref{eq:Pi1}`, `\eqref{eq:Pi2}` (lines 240–267) —
  `forwardFellerDivOp`, `forwardFellerDivOp_eq_backwardFellerOp`,
  `forwardFellerDivOp_two_zero_four_ne_backwardFellerOp`, `feller_three_halves_drift_discrepancy`,
  `hlwVolatilityOp_comp_fellerCoord`, `backwardFellerOp_two_zero_four_comp_hlwCoord`,
  `powerDegenerateOp_two_three_halves_comp_hlwCoord`,
  `tendsto_hlwCoord_div_atTop_iff_tendsto_mul_nhdsGT_zero`.
* Subsection 3.3, `\eqref{Example}` (lines 278–283) —
  `coxHobsonAsset_initial_ne_zero_and_sublinear_slope`, `coxHobson_alpha_two_sharpness`.
* Subsection 3.3, `\eqref{eq:Heston_solution_inf}` (lines 284–292), and Section 4 Conclusion items
  1–2 (lines 308–312) — `boykoThreeHalvesBubble`, `boykoThreeHalvesBubble_eq_hlwSingularBubble`,
  `continuousOn_boykoThreeHalvesBubble`, `powerDegenerateOp_boykoThreeHalvesBubble`,
  `tendsto_boykoThreeHalvesBubble_div_atTop`, `not_hasSublinearGrowthOn_boykoThreeHalvesBubble`,
  `eq_of_powerDegenerateOp_two_three_halves_eq_on_Ici`,
  `eq_of_powerDegenerateOp_two_three_halves_eq_on_Ioi`,
  `boyko_three_halves_sublinear_sharpness`.

## Formalization Notes

Two minor statement discrepancies in Subsection 3.3 of `arXiv:2511.11288v1` are recorded alongside
both literal evaluations and repaired formulations:

1. **Forward vs. backward Feller drift convention (`\eqref{eq:Feller}`, lines 243–249)**:
   `\eqref{eq:Feller}` writes the forward (divergence-form) Feller equation
   `u_t = (a x u)_{xx} - ((b x + c) u)_x`, which expands for `C^2` functions to
   `u_t = a x u_{xx} + (2 a - c - b x) u_x - b u` (`forwardFellerDivOp_eq_backwardFellerOp`).
   Assigning `(a, b, c) = (2, 0, 4)` in `\eqref{eq:Feller}` yields `u_τ = 2 x u_{xx}` rather than
   line 247's backward equation `Π_τ = 2 x Π_{xx} + 4 Π_x`, as witnessed on `u(τ, x) = x` by
   `forwardFellerDivOp_two_zero_four_ne_backwardFellerOp`; likewise at the CEV exponent `α = 3 / 2`
   of `\eqref{eq:Pi1}`, `(1 - 2 α) / (1 - α) = 4` is the backward Feller drift whereas the forward
   divergence parameter is `(3 - 2 α) / (1 - α) = 0` (`feller_three_halves_drift_discrepancy`).
   Using `backwardFellerOp 2 0 4` (equivalently `forwardFellerDivOp 2 0 0`) gives the exact
   reductions in `hlwVolatilityOp_comp_fellerCoord` and
   `powerDegenerateOp_two_three_halves_comp_hlwCoord`.
2. **Asset vs. bubble formula in the `α = 2` example (`\eqref{Example}`, lines 279–282)**:
   the displayed formula `Π₂(y, t) = y (1 - 2 Φ(-1 / (σ y √t)))` (`coxHobsonAsset`) is Cox–Hobson's
   fundamental asset price rather than the bubble; for `σ > 0` and `y > 0` it tends to `y ≠ 0` as
   `t → 0⁺` and satisfies `Π₂(y, t) / y → 0` as `y → +∞` for `t > 0`
   (`coxHobsonAsset_initial_ne_zero_and_sublinear_slope`). Its complement
   `y - Π₂(y, t) = 2 y Φ(-1 / (σ y √t))` (`coxHobsonBubble`) vanishes at `t = 0` and has exact
   linear growth `y⁻¹ B(y, t) → 1` (`coxHobson_alpha_two_sharpness`).
-/

public section

noncomputable section

open Filter Set Real PaperLib.DegenerateParabolic
open scoped Topology

namespace Papers.arxiv_2511_11288

/-! ### Part 1: Auxiliary Volatility PDE and Heston–Loewenstein–Willard Singular Bubble -/

section HlwSingularBubble

/-- Auxiliary backward degenerate volatility operator
`(\mathcal{L}_{\mathrm{vol}} Π)(v, t) = (v σ² / 2) ∂_{vv} Π(v, t) + σ² ∂_v Π(v, t) + ∂_t Π(v, t)
- r Π(v, t)` arising as the `S`-independent reduction of the Heston–Loewenstein–Willard pricing
equation. -/
def hlwVolatilityOp (σ r : ℝ) (P : ℝ → ℝ → ℝ) (v t : ℝ) : ℝ :=
  v * σ ^ 2 / 2 * deriv (deriv (fun w ↦ P w t)) v +
    σ ^ 2 * deriv (fun w ↦ P w t) v +
    deriv (fun s ↦ P v s) t -
    r * P v t

/-- Defining formula for `hlwVolatilityOp`. -/
theorem hlwVolatilityOp_def (σ r : ℝ) (P : ℝ → ℝ → ℝ) (v t : ℝ) :
    hlwVolatilityOp σ r P v t =
      v * σ ^ 2 / 2 * deriv (deriv (fun w ↦ P w t)) v +
        σ ^ 2 * deriv (fun w ↦ P w t) v +
        deriv (fun s ↦ P v s) t -
        r * P v t := by
  rfl

@[simp]
theorem hlwVolatilityOp_zero (σ r v t : ℝ) :
    hlwVolatilityOp σ r 0 v t = 0 := by
  simp [hlwVolatilityOp]

@[simp]
theorem hlwVolatilityOp_const (σ r c v t : ℝ) :
    hlwVolatilityOp σ r (fun _ _ ↦ c) v t = -(r * c) := by
  have h1 : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ c
  simp [hlwVolatilityOp, h1]

@[simp]
theorem hlwVolatilityOp_neg (σ r : ℝ) (P : ℝ → ℝ → ℝ) (v t : ℝ) :
    hlwVolatilityOp σ r (-P) v t = -hlwVolatilityOp σ r P v t := by
  have h1 : deriv (fun w ↦ -P w t) = fun w ↦ -deriv (fun z ↦ P z t) w :=
    funext fun _ ↦ deriv.neg
  have h2 : deriv (fun s ↦ -P v s) t = -deriv (fun s ↦ P v s) t := deriv.neg
  have h3 : deriv (fun w ↦ -deriv (fun z ↦ P z t) w) v =
      -deriv (deriv (fun z ↦ P z t)) v := deriv.neg
  simp only [hlwVolatilityOp, Pi.neg_apply, h1, h2, h3]
  ring

@[simp]
theorem hlwVolatilityOp_smul (σ r c : ℝ) (P : ℝ → ℝ → ℝ) (v t : ℝ) :
    hlwVolatilityOp σ r (c • P) v t = c * hlwVolatilityOp σ r P v t := by
  have h1 : deriv (fun w ↦ c * P w t) = fun w ↦ c * deriv (fun z ↦ P z t) w :=
    funext fun _ ↦ deriv_const_mul_field c
  have h2 : deriv (fun s ↦ c * P v s) t = c * deriv (fun s ↦ P v s) t :=
    deriv_const_mul_field c
  have h3 : deriv (fun w ↦ c * deriv (fun z ↦ P z t) w) v =
      c * deriv (deriv (fun z ↦ P z t)) v :=
    deriv_const_mul_field c
  simp only [hlwVolatilityOp, Pi.smul_apply, smul_eq_mul, h1, h2, h3]
  ring

private lemma deriv_deriv_add_at {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (f + g)) x = deriv (deriv f) x + deriv (deriv g) x := by
  have hf_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp)
  have hg_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp)
  have h_eq : deriv (f + g) =ᶠ[𝓝 x] fun z ↦ deriv f z + deriv g z :=
    (hf_ev.and hg_ev).mono fun _ ⟨hfz, hgz⟩ ↦ deriv_add hfz hgz
  have hdf : DifferentiableAt ℝ (deriv f) x :=
    (hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdg : DifferentiableAt ℝ (deriv g) x :=
    (hg.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd : deriv (fun z ↦ deriv f z + deriv g z) x = deriv (deriv f) x + deriv (deriv g) x :=
    (hdf.hasDerivAt.add hdg.hasDerivAt).deriv
  rw [h_eq.deriv_eq, hd]

/-- Additive linearity of `hlwVolatilityOp` for functions `C^2` in volatility and differentiable in
time. -/
theorem hlwVolatilityOp_add {σ r v t : ℝ} {P₁ P₂ : ℝ → ℝ → ℝ}
    (hP₁_v : ContDiffAt ℝ 2 (fun w ↦ P₁ w t) v)
    (hP₂_v : ContDiffAt ℝ 2 (fun w ↦ P₂ w t) v)
    (hP₁_t : DifferentiableAt ℝ (fun s ↦ P₁ v s) t)
    (hP₂_t : DifferentiableAt ℝ (fun s ↦ P₂ v s) t) :
    hlwVolatilityOp σ r (P₁ + P₂) v t =
      hlwVolatilityOp σ r P₁ v t + hlwVolatilityOp σ r P₂ v t := by
  have hd1 : deriv (fun w ↦ P₁ w t + P₂ w t) v =
      deriv (fun w ↦ P₁ w t) v + deriv (fun w ↦ P₂ w t) v :=
    deriv_add (hP₁_v.differentiableAt (by simp)) (hP₂_v.differentiableAt (by simp))
  have hd2 : deriv (deriv (fun w ↦ P₁ w t + P₂ w t)) v =
      deriv (deriv (fun w ↦ P₁ w t)) v + deriv (deriv (fun w ↦ P₂ w t)) v :=
    deriv_deriv_add_at hP₁_v hP₂_v
  have hdt : deriv (fun s ↦ P₁ v s + P₂ v s) t =
      deriv (fun s ↦ P₁ v s) t + deriv (fun s ↦ P₂ v s) t :=
    (hP₁_t.hasDerivAt.add hP₂_t.hasDerivAt).deriv
  simp only [hlwVolatilityOp, Pi.add_apply]
  rw [hd1, hd2, hdt]
  ring

/-- Subtractive linearity of `hlwVolatilityOp` for functions `C^2` in volatility and differentiable
in time. -/
theorem hlwVolatilityOp_sub {σ r v t : ℝ} {P₁ P₂ : ℝ → ℝ → ℝ}
    (hP₁_v : ContDiffAt ℝ 2 (fun w ↦ P₁ w t) v)
    (hP₂_v : ContDiffAt ℝ 2 (fun w ↦ P₂ w t) v)
    (hP₁_t : DifferentiableAt ℝ (fun s ↦ P₁ v s) t)
    (hP₂_t : DifferentiableAt ℝ (fun s ↦ P₂ v s) t) :
    hlwVolatilityOp σ r (P₁ - P₂) v t =
      hlwVolatilityOp σ r P₁ v t - hlwVolatilityOp σ r P₂ v t := by
  rw [sub_eq_add_neg, hlwVolatilityOp_add hP₁_v hP₂_v.neg hP₁_t hP₂_t.neg, hlwVolatilityOp_neg,
    sub_eq_add_neg]

/-- Heston–Loewenstein–Willard singular volatility bubble
`Π(v, t) = v⁻¹ exp(-r (T - t) - 2 v / (σ² (T - t)))` for `0 < v` and `t < T`, extended by `0`
outside `(0, ∞) × (-∞, T)` (in particular satisfying the terminal condition `Π(v, T) = 0`). -/
def hlwSingularBubble (σ r T : ℝ) (v t : ℝ) : ℝ :=
  if 0 < v ∧ t < T then
    v⁻¹ * Real.exp (-r * (T - t) - 2 * v / (σ ^ 2 * (T - t)))
  else 0

/-- Defining formula for `hlwSingularBubble`. -/
theorem hlwSingularBubble_def (σ r T v t : ℝ) :
    hlwSingularBubble σ r T v t =
      if 0 < v ∧ t < T then
        v⁻¹ * Real.exp (-r * (T - t) - 2 * v / (σ ^ 2 * (T - t)))
      else 0 := by
  rfl

@[simp]
theorem hlwSingularBubble_of_pos_of_lt {v t : ℝ} (σ r T : ℝ) (hv : 0 < v) (ht : t < T) :
    hlwSingularBubble σ r T v t =
      v⁻¹ * Real.exp (-r * (T - t) - 2 * v / (σ ^ 2 * (T - t))) := by
  simp [hlwSingularBubble, hv, ht]

@[simp]
theorem hlwSingularBubble_terminal (σ r T v : ℝ) :
    hlwSingularBubble σ r T v T = 0 := by
  simp [hlwSingularBubble]

@[simp]
theorem hlwSingularBubble_of_le_zero {v : ℝ} (σ r T t : ℝ) (hv : v ≤ 0) :
    hlwSingularBubble σ r T v t = 0 := by
  simp [hlwSingularBubble, not_lt.mpr hv]

/-- Evaluation of `hlwSingularBubble` on and after maturity `T ≤ t`. -/
theorem hlwSingularBubble_of_ge_terminal {t : ℝ} (σ r T v : ℝ) (ht : T ≤ t) :
    hlwSingularBubble σ r T v t = 0 := by
  simp [hlwSingularBubble, not_lt.mpr ht]

/-- `hlwSingularBubble` is nonnegative everywhere. -/
theorem hlwSingularBubble_nonneg (σ r T v t : ℝ) :
    0 ≤ hlwSingularBubble σ r T v t := by
  by_cases h : 0 < v ∧ t < T
  · rcases h with ⟨hv, ht⟩
    rw [hlwSingularBubble_of_pos_of_lt σ r T hv ht]
    positivity
  · simp [hlwSingularBubble, h]

/-- `hlwSingularBubble` is strictly positive on `(0, ∞) × (-∞, T)`. -/
theorem hlwSingularBubble_pos {v t : ℝ} (σ r T : ℝ) (hv : 0 < v) (ht : t < T) :
    0 < hlwSingularBubble σ r T v t := by
  rw [hlwSingularBubble_of_pos_of_lt σ r T hv ht]
  positivity

/-- Spatial smoothness of `hlwSingularBubble σ r T · t` at any `v > 0` before maturity `t < T`. -/
theorem contDiffAt_hlwSingularBubble_space (σ r T : ℝ) {v t : ℝ} {n : WithTop ℕ∞}
    (hv : 0 < v) (ht : t < T) :
    ContDiffAt ℝ n (fun w ↦ hlwSingularBubble σ r T w t) v := by
  have heq : (fun w ↦ hlwSingularBubble σ r T w t) =ᶠ[𝓝 v]
      fun w ↦ w⁻¹ * Real.exp (-r * (T - t) - 2 * w / (σ ^ 2 * (T - t))) := by
    filter_upwards [Ioi_mem_nhds hv] with w hw using hlwSingularBubble_of_pos_of_lt σ r T hw ht
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hexp : ContDiffAt ℝ n
      (fun w : ℝ ↦ Real.exp (-r * (T - t) - 2 * w / (σ ^ 2 * (T - t)))) v :=
    (contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_id).div_const _)).exp
  exact (contDiffAt_id.inv hv.ne').mul hexp

/-- Joint smoothness of `hlwSingularBubble σ r T` on the open parabolic interior
`(0, ∞) × (-∞, T)` when `σ ≠ 0`. -/
theorem contDiffOn_hlwSingularBubble {σ : ℝ} (r T : ℝ) {n : WithTop ℕ∞} (hσ : σ ≠ 0) :
    ContDiffOn ℝ n (Function.uncurry (hlwSingularBubble σ r T)) (Ioi 0 ×ˢ Iio T) := by
  intro p hp
  rcases p with ⟨v, t⟩
  have hv : 0 < v := hp.1
  have ht : t < T := hp.2
  have hopen : Ioi (0 : ℝ) ×ˢ Iio T ∈ 𝓝 (v, t) :=
    prod_mem_nhds (Ioi_mem_nhds hv) (Iio_mem_nhds ht)
  have heq : Function.uncurry (hlwSingularBubble σ r T) =ᶠ[𝓝 (v, t)]
      fun q : ℝ × ℝ ↦ q.1⁻¹ * Real.exp (-r * (T - q.2) - 2 * q.1 / (σ ^ 2 * (T - q.2))) := by
    filter_upwards [hopen] with q hq using hlwSingularBubble_of_pos_of_lt σ r T hq.1 hq.2
  have hden_ne : σ ^ 2 * (T - t) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hσ) (sub_pos.mpr ht).ne'
  have htau : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ T - q.2) (v, t) :=
    contDiffAt_const.sub contDiffAt_snd
  have harg : ContDiffAt ℝ n
      (fun q : ℝ × ℝ ↦ -r * (T - q.2) - 2 * q.1 / (σ ^ 2 * (T - q.2))) (v, t) :=
    (contDiffAt_const.mul htau).sub
      ((contDiffAt_const.mul contDiffAt_fst).div (contDiffAt_const.mul htau) hden_ne)
  have hsmooth : ContDiffAt ℝ n
      (fun q : ℝ × ℝ ↦ q.1⁻¹ * Real.exp (-r * (T - q.2) - 2 * q.1 / (σ ^ 2 * (T - q.2))))
      (v, t) :=
    (contDiffAt_fst.inv hv.ne').mul harg.exp
  exact (hsmooth.congr_of_eventuallyEq heq).contDiffWithinAt

/-- Time derivative of `hlwSingularBubble` on `(0, ∞) × (-∞, T)` for `σ ≠ 0`. -/
private lemma hasDerivAt_hlwSingularBubble_time {σ r T v t : ℝ}
    (hσ : σ ≠ 0) (hv : 0 < v) (ht : t < T) :
    HasDerivAt (fun s ↦ hlwSingularBubble σ r T v s)
      ((r - 2 * v / (σ ^ 2 * (T - t) ^ 2)) * hlwSingularBubble σ r T v t) t := by
  have hτ_pos : 0 < T - t := sub_pos.mpr ht
  have hden_ne : σ ^ 2 * (T - t) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hσ) hτ_pos.ne'
  have hev : (fun s ↦ hlwSingularBubble σ r T v s) =ᶠ[𝓝 t]
      fun s ↦ v⁻¹ * Real.exp (-r * (T - s) - 2 * v * (σ ^ 2 * (T - s))⁻¹) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    rw [hlwSingularBubble_of_pos_of_lt σ r T hv hs, div_eq_mul_inv]
  have hd_sub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t :=
    ((hasDerivAt_const t T).sub (hasDerivAt_id' t)).congr_deriv (by ring)
  have hd_den : HasDerivAt (fun s ↦ σ ^ 2 * (T - s)) (σ ^ 2 * (-1)) t :=
    hd_sub.const_mul (σ ^ 2)
  have hd_arg : HasDerivAt (fun s ↦ -r * (T - s) - 2 * v * (σ ^ 2 * (T - s))⁻¹)
      (-r * (-1) - 2 * v * (-(σ ^ 2 * (-1)) / (σ ^ 2 * (T - t)) ^ 2)) t :=
    (hd_sub.const_mul (-r)).sub ((hd_den.inv hden_ne).const_mul (2 * v))
  have hd_main : HasDerivAt
      (fun s ↦ v⁻¹ * Real.exp (-r * (T - s) - 2 * v * (σ ^ 2 * (T - s))⁻¹))
      (v⁻¹ * (Real.exp (-r * (T - t) - 2 * v * (σ ^ 2 * (T - t))⁻¹) *
        (-r * (-1) - 2 * v * (-(σ ^ 2 * (-1)) / (σ ^ 2 * (T - t)) ^ 2)))) t :=
    hd_arg.exp.const_mul v⁻¹
  refine (hd_main.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hlwSingularBubble_of_pos_of_lt σ r T hv ht, ← div_eq_mul_inv]
  have hσ_ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hτ_ne : T - t ≠ 0 := hτ_pos.ne'
  field_simp

/-- Time differentiability of `hlwSingularBubble σ r T v` at `t < T` when `σ ≠ 0` and `0 < v`. -/
theorem differentiableAt_hlwSingularBubble_time {σ v t : ℝ} (r T : ℝ)
    (hσ : σ ≠ 0) (hv : 0 < v) (ht : t < T) :
    DifferentiableAt ℝ (fun s ↦ hlwSingularBubble σ r T v s) t :=
  (hasDerivAt_hlwSingularBubble_time hσ hv ht).differentiableAt

/-- For `σ ≠ 0`, `hlwSingularBubble σ r T` is jointly continuous on `(0, ∞) × (-∞, T]`, extending
continuously to zero along the entire terminal slice `t = T` for every positive volatility `v > 0`.
-/
theorem continuousOn_hlwSingularBubble {σ : ℝ} (r T : ℝ) (hσ : σ ≠ 0) :
    ContinuousOn (Function.uncurry (hlwSingularBubble σ r T)) (Ioi 0 ×ˢ Iic T) := by
  intro p hp
  rcases p with ⟨v₀, t₀⟩
  have hv₀ : 0 < v₀ := hp.1
  have ht₀ : t₀ ≤ T := hp.2
  rcases lt_or_eq_of_le ht₀ with ht₀_lt | h_eq
  · have hopen : Ioi (0 : ℝ) ×ˢ Iio T ∈ 𝓝 (v₀, t₀) :=
      prod_mem_nhds (Ioi_mem_nhds hv₀) (Iio_mem_nhds ht₀_lt)
    have hc_int : ContinuousAt (Function.uncurry (hlwSingularBubble σ r T)) (v₀, t₀) :=
      (contDiffOn_hlwSingularBubble r T (n := 1) hσ).continuousOn.continuousAt hopen
    exact hc_int.continuousWithinAt
  · subst t₀
    rw [ContinuousWithinAt, Function.uncurry_apply_pair, hlwSingularBubble_terminal]
    have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    let g : ℝ → ℝ := fun t ↦
      if t < T then 2 / v₀ * Real.exp |r| * Real.exp (-(v₀ / (σ ^ 2 * (T - t)))) else 0
    have hg_lt : Tendsto g (𝓝[<] T) (𝓝 0) := by
      have hsub : Tendsto (fun t : ℝ ↦ σ ^ 2 * (T - t) / v₀) (𝓝[<] T) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun t : ℝ ↦ σ ^ 2 * (T - t) / v₀) T :=
            (((continuousAt_const (y := σ ^ 2)).mul
              ((continuousAt_const (y := T)).sub continuousAt_id)).div_const v₀)
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t (ht : t < T)
          have hτ : 0 < T - t := sub_pos.mpr ht
          change 0 < σ ^ 2 * (T - t) / v₀
          positivity
      have hinv : Tendsto (fun t : ℝ ↦ (σ ^ 2 * (T - t) / v₀)⁻¹) (𝓝[<] T) atTop :=
        tendsto_inv_nhdsGT_zero.comp hsub
      have hneg : Tendsto (fun t : ℝ ↦ -(v₀ / (σ ^ 2 * (T - t)))) (𝓝[<] T) atBot :=
        (tendsto_neg_atTop_atBot.comp hinv).congr fun t ↦ by
          simp only [Function.comp_apply, inv_div]
      have hexp := (Real.tendsto_exp_atBot.comp hneg).const_mul (2 / v₀ * Real.exp |r|)
      rw [mul_zero] at hexp
      refine hexp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < T)
      simp [g, ht]
    have hIic_eq : Iic T = Iio T ∪ {T} := by
      ext x; simp [le_iff_lt_or_eq]
    have hg_Iic : Tendsto g (𝓝[≤] T) (𝓝 0) := by
      rw [hIic_eq, nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
      refine ⟨hg_lt, ?_⟩
      have hgT : g T = 0 := by simp [g]
      intro s hs
      rw [← hgT] at hs
      exact tendsto_pure_nhds g T hs
    have hf_snd : Tendsto (fun q : ℝ × ℝ ↦ g q.2) (𝓝[Ioi 0 ×ˢ Iic T] (v₀, T)) (𝓝 0) := by
      refine hg_Iic.comp (tendsto_nhdsWithin_iff.2
        ⟨continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with q hq using hq.2
    have h_nbhd : Ioo (v₀ / 2) (2 * v₀) ×ˢ Ioi (T - 1) ∈ 𝓝 (v₀, T) :=
      prod_mem_nhds (Ioo_mem_nhds (half_lt_self hv₀) (by linarith)) (Ioi_mem_nhds (by linarith))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf_snd ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ⟨v, t⟩ _
      exact hlwSingularBubble_nonneg σ r T v t
    · filter_upwards [self_mem_nhdsWithin, h_nbhd |> nhdsWithin_le_nhds] with ⟨v, t⟩ hq hnb
      by_cases ht : t < T
      · have hv_gt : v₀ / 2 < v := hnb.1.1
        have hv_pos : 0 < v := hq.1
        have ht_gt : T - 1 < t := hnb.2
        have hτ_pos : 0 < T - t := sub_pos.mpr ht
        have hτ_lt : T - t < 1 := by linarith
        have hvinv : v⁻¹ ≤ 2 / v₀ := by
          rw [inv_eq_one_div, div_le_div_iff₀ hv_pos hv₀]
          linarith
        have hr_le : -r * (T - t) ≤ |r| := by
          calc -r * (T - t) ≤ |-r| * (T - t) :=
                mul_le_mul_of_nonneg_right (le_abs_self (-r)) hτ_pos.le
            _ = |r| * (T - t) := by rw [abs_neg]
            _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hτ_lt.le (abs_nonneg r)
            _ = |r| := mul_one |r|
        have hv_div : v₀ / (σ ^ 2 * (T - t)) ≤ 2 * v / (σ ^ 2 * (T - t)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hexp_le : Real.exp (-r * (T - t) - 2 * v / (σ ^ 2 * (T - t))) ≤
            Real.exp |r| * Real.exp (-(v₀ / (σ ^ 2 * (T - t)))) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        rw [Function.uncurry_apply_pair, hlwSingularBubble_of_pos_of_lt σ r T hv_pos ht]
        simp only [g, ht, ↓reduceIte]
        calc v⁻¹ * Real.exp (-r * (T - t) - 2 * v / (σ ^ 2 * (T - t)))
            ≤ (2 / v₀) * (Real.exp |r| * Real.exp (-(v₀ / (σ ^ 2 * (T - t))))) :=
              mul_le_mul hvinv hexp_le (Real.exp_pos _).le (by positivity)
          _ = 2 / v₀ * Real.exp |r| * Real.exp (-(v₀ / (σ ^ 2 * (T - t)))) := by ring
      · rw [Function.uncurry_apply_pair, hlwSingularBubble_of_ge_terminal σ r T v (not_lt.mp ht)]
        simp [g, ht]

/-- `hlwSingularBubble σ r T` solves the auxiliary volatility PDE
`(v σ² / 2) Π_{vv} + σ² Π_v + Π_t - r Π = 0` classically on `(0, ∞) × (-∞, T)` when `σ ≠ 0`. -/
theorem hlwVolatilityOp_hlwSingularBubble {σ v t : ℝ} (r T : ℝ)
    (hσ : σ ≠ 0) (hv : 0 < v) (ht : t < T) :
    hlwVolatilityOp σ r (hlwSingularBubble σ r T) v t = 0 := by
  set τ := T - t
  have hτ_pos : 0 < τ := sub_pos.mpr ht
  set A := 2 / (σ ^ 2 * τ)
  let ψ : ℝ → ℝ := fun w ↦ Real.exp (-r * τ - A * w)
  have hψ_eq : ∀ {w : ℝ}, 0 < w → hlwSingularBubble σ r T w t = w⁻¹ * ψ w := fun {w} hw ↦ by
    rw [hlwSingularBubble_of_pos_of_lt σ r T hw ht]
    dsimp only [ψ, A, τ]
    congr 2
    ring
  have hψ_deriv : ∀ w : ℝ, HasDerivAt ψ (-A * ψ w) w := fun w ↦ by
    have hd_arg : HasDerivAt (fun z ↦ -r * τ - A * z) (0 - A * 1) w :=
      (hasDerivAt_const w (-r * τ)).sub ((hasDerivAt_id' w).const_mul A)
    refine hd_arg.exp.congr_deriv ?_
    dsimp only [ψ]
    ring
  have hd1_ev : deriv (fun w ↦ hlwSingularBubble σ r T w t) =ᶠ[𝓝 v]
      fun w ↦ -(w ^ 2)⁻¹ * ψ w - A * w⁻¹ * ψ w := by
    filter_upwards [Ioi_mem_nhds hv] with w hw
    have heq_loc : (fun z ↦ hlwSingularBubble σ r T z t) =ᶠ[𝓝 w] fun z ↦ z⁻¹ * ψ z := by
      filter_upwards [Ioi_mem_nhds hw] with z hz using hψ_eq hz
    have hd_prod : HasDerivAt (fun z ↦ z⁻¹ * ψ z)
        (-(w ^ 2)⁻¹ * ψ w + w⁻¹ * (-A * ψ w)) w :=
      (hasDerivAt_inv hw.ne').mul (hψ_deriv w)
    rw [(hd_prod.congr_of_eventuallyEq heq_loc).deriv]
    ring
  have hd1 : deriv (fun w ↦ hlwSingularBubble σ r T w t) v =
      (-(v ^ 2)⁻¹ - A * v⁻¹) * ψ v := by
    rw [hd1_ev.self_of_nhds]
    ring
  have hd2 : deriv (deriv (fun w ↦ hlwSingularBubble σ r T w t)) v =
      (2 * (v ^ 3)⁻¹ + 2 * A * (v ^ 2)⁻¹ + A ^ 2 * v⁻¹) * ψ v := by
    rw [hd1_ev.deriv_eq]
    have hv_ne : v ≠ 0 := hv.ne'
    have hv2_ne : v ^ 2 ≠ 0 := pow_ne_zero 2 hv_ne
    have hd_inv2 : HasDerivAt (fun w : ℝ ↦ -(w ^ 2)⁻¹) (-(-(2 * v ^ (2 - 1)) / (v ^ 2) ^ 2)) v :=
      ((hasDerivAt_pow 2 v).inv hv2_ne).neg
    have hd_left : HasDerivAt (fun w : ℝ ↦ -(w ^ 2)⁻¹ * ψ w)
        (-(-(2 * v ^ (2 - 1)) / (v ^ 2) ^ 2) * ψ v + -(v ^ 2)⁻¹ * (-A * ψ v)) v :=
      hd_inv2.mul (hψ_deriv v)
    have hd_right : HasDerivAt (fun w : ℝ ↦ A * w⁻¹ * ψ w)
        ((A * -(v ^ 2)⁻¹) * ψ v + A * v⁻¹ * (-A * ψ v)) v :=
      ((hasDerivAt_inv hv_ne).const_mul A).mul (hψ_deriv v)
    have hd_diff : deriv (fun w ↦ -(w ^ 2)⁻¹ * ψ w - A * w⁻¹ * ψ w) v =
        (-(-(2 * v ^ (2 - 1)) / (v ^ 2) ^ 2) * ψ v + -(v ^ 2)⁻¹ * (-A * ψ v)) -
          ((A * -(v ^ 2)⁻¹) * ψ v + A * v⁻¹ * (-A * ψ v)) :=
      (hd_left.sub hd_right).deriv
    rw [hd_diff]
    field_simp
    ring
  have hdt : deriv (fun s ↦ hlwSingularBubble σ r T v s) t =
      (r - 2 * v / (σ ^ 2 * τ ^ 2)) * (v⁻¹ * ψ v) := by
    rw [(hasDerivAt_hlwSingularBubble_time hσ hv ht).deriv, hψ_eq hv]
  rw [hlwVolatilityOp, hd2, hd1, hdt, hψ_eq hv]
  have hσ_ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hτ_ne : τ ≠ 0 := hτ_pos.ne'
  have hv_ne : v ≠ 0 := hv.ne'
  dsimp only [A]
  field_simp
  ring

/-- Adding `hlwSingularBubble σ r T` to any classical solution `P` of `hlwVolatilityOp σ r P = f`
on `(0, ∞) × (-∞, T)` preserves the PDE right-hand side (and leaves the terminal value `P(v, T)`
unchanged by `hlwSingularBubble_terminal`). -/
theorem hlwVolatilityOp_add_hlwSingularBubble {σ r T v t : ℝ} {P : ℝ → ℝ → ℝ}
    (hσ : σ ≠ 0) (hv : 0 < v) (ht : t < T)
    (hP_v : ContDiffAt ℝ 2 (fun w ↦ P w t) v)
    (hP_t : DifferentiableAt ℝ (fun s ↦ P v s) t) :
    hlwVolatilityOp σ r (P + hlwSingularBubble σ r T) v t = hlwVolatilityOp σ r P v t := by
  rw [hlwVolatilityOp_add hP_v (contDiffAt_hlwSingularBubble_space σ r T hv ht)
    hP_t (differentiableAt_hlwSingularBubble_time r T hσ hv ht),
    hlwVolatilityOp_hlwSingularBubble r T hσ hv ht, add_zero]

/-- Exact `v⁻¹` asymptotic residue of `hlwSingularBubble` at zero volatility: for `σ ≠ 0` and
`t < T`, `v * hlwSingularBubble σ r T v t → exp(-r (T - t))` as `v → 0⁺`. -/
theorem tendsto_mul_hlwSingularBubble_nhdsGT_zero {σ t : ℝ} (r T : ℝ)
    (hσ : σ ≠ 0) (ht : t < T) :
    Tendsto (fun v ↦ v * hlwSingularBubble σ r T v t) (𝓝[>] 0) (𝓝 (Real.exp (-r * (T - t)))) := by
  have hden_ne : σ ^ 2 * (T - t) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hσ) (sub_pos.mpr ht).ne'
  have harg : ContinuousAt (fun v : ℝ ↦ -r * (T - t) - 2 * v / (σ ^ 2 * (T - t))) 0 :=
    (continuousAt_const (y := -r * (T - t))).sub
      (((continuousAt_const (y := (2 : ℝ))).mul continuousAt_id).div
        (continuousAt_const (y := σ ^ 2 * (T - t))) hden_ne)
  have hc : ContinuousAt
      (fun v : ℝ ↦ Real.exp (-r * (T - t) - 2 * v / (σ ^ 2 * (T - t)))) 0 :=
    Real.continuous_exp.continuousAt.comp harg
  have hlim : Tendsto
      (fun v : ℝ ↦ Real.exp (-r * (T - t) - 2 * v / (σ ^ 2 * (T - t))))
      (𝓝[>] 0) (𝓝 (Real.exp (-r * (T - t)))) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
  rw [hlwSingularBubble_of_pos_of_lt σ r T hv ht, ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]

/-- Unbounded `v⁻¹` blow-up of `hlwSingularBubble` as `v → 0⁺` before maturity (`σ ≠ 0`, `t < T`).
-/
theorem tendsto_hlwSingularBubble_nhdsGT_zero_atTop {σ t : ℝ} (r T : ℝ)
    (hσ : σ ≠ 0) (ht : t < T) :
    Tendsto (fun v ↦ hlwSingularBubble σ r T v t) (𝓝[>] 0) atTop := by
  have hprod := Filter.Tendsto.atTop_mul_pos (Real.exp_pos (-r * (T - t)))
    tendsto_inv_nhdsGT_zero (tendsto_mul_hlwSingularBubble_nhdsGT_zero r T hσ ht)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
  change v⁻¹ * (v * hlwSingularBubble σ r T v t) = hlwSingularBubble σ r T v t
  rw [← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul]

end HlwSingularBubble

/-! ### Part 2: Forward vs. Backward Feller Operators and CEV Coordinate Reduction -/

section FellerReduction

/-- Forward (divergence-form) Feller differential operator
`(\mathcal{F}^{\mathrm{div}}_{a, b, c} u)(τ, x) = ∂_τ u(τ, x) - (∂_{xx}(a x u(τ, x)) -
∂_x((b x + c) u(τ, x)))`. -/
def forwardFellerDivOp (a b c : ℝ) (u : ℝ → ℝ → ℝ) (τ x : ℝ) : ℝ :=
  deriv (fun s ↦ u s x) τ -
    (deriv (deriv (fun z ↦ a * z * u τ z)) x - deriv (fun z ↦ (b * z + c) * u τ z) x)

/-- Defining formula for `forwardFellerDivOp`. -/
theorem forwardFellerDivOp_def (a b c : ℝ) (u : ℝ → ℝ → ℝ) (τ x : ℝ) :
    forwardFellerDivOp a b c u τ x =
      deriv (fun s ↦ u s x) τ -
        (deriv (deriv (fun z ↦ a * z * u τ z)) x - deriv (fun z ↦ (b * z + c) * u τ z) x) := by
  rfl

@[simp]
theorem forwardFellerDivOp_zero (a b c τ x : ℝ) :
    forwardFellerDivOp a b c 0 τ x = 0 := by
  simp [forwardFellerDivOp]

@[simp]
theorem forwardFellerDivOp_const (a b c d τ x : ℝ) :
    forwardFellerDivOp a b c (fun _ _ ↦ d) τ x = b * d := by
  have h1 : deriv (fun z : ℝ ↦ a * z * d) = fun _ ↦ a * d := funext fun z ↦ by
    have hd := (((hasDerivAt_id' z).const_mul a).mul_const d).deriv
    simp only [mul_one] at hd
    exact hd
  have h2 : deriv (fun z : ℝ ↦ (b * z + c) * d) x = b * d := by
    have hd : HasDerivAt (fun z : ℝ ↦ (b * z + c) * d) ((b * 1 + 0) * d) x :=
      (((hasDerivAt_id' x).const_mul b).add (hasDerivAt_const x c)).mul_const d
    rw [hd.deriv]
    ring
  simp [forwardFellerDivOp, h1, h2]

@[simp]
theorem forwardFellerDivOp_neg (a b c : ℝ) (u : ℝ → ℝ → ℝ) (τ x : ℝ) :
    forwardFellerDivOp a b c (-u) τ x = -forwardFellerDivOp a b c u τ x := by
  have h1 : (fun z ↦ a * z * (-u τ z)) = fun z ↦ -(a * z * u τ z) := funext fun _ ↦ by ring
  have h2 : (fun z ↦ (b * z + c) * (-u τ z)) = fun z ↦ -((b * z + c) * u τ z) :=
    funext fun _ ↦ by ring
  have h3 : deriv (fun z ↦ -(a * z * u τ z)) = fun z ↦ -deriv (fun w ↦ a * w * u τ w) z :=
    funext fun _ ↦ deriv.neg
  have h4 : deriv (fun z ↦ -deriv (fun w ↦ a * w * u τ w) z) x =
      -deriv (deriv (fun w ↦ a * w * u τ w)) x := deriv.neg
  have h5 : deriv (fun z ↦ -((b * z + c) * u τ z)) x =
      -deriv (fun z ↦ (b * z + c) * u τ z) x := deriv.neg
  have h6 : deriv (fun s ↦ -u s x) τ = -deriv (fun s ↦ u s x) τ := deriv.neg
  simp only [forwardFellerDivOp, Pi.neg_apply, h1, h2, h3, h4, h5, h6]
  ring

@[simp]
theorem forwardFellerDivOp_smul (a b c k : ℝ) (u : ℝ → ℝ → ℝ) (τ x : ℝ) :
    forwardFellerDivOp a b c (k • u) τ x = k * forwardFellerDivOp a b c u τ x := by
  have h1 : (fun z ↦ a * z * (k * u τ z)) = fun z ↦ k * (a * z * u τ z) :=
    funext fun _ ↦ by ring
  have h2 : (fun z ↦ (b * z + c) * (k * u τ z)) = fun z ↦ k * ((b * z + c) * u τ z) :=
    funext fun _ ↦ by ring
  have h3 : deriv (fun z ↦ k * (a * z * u τ z)) =
      fun z ↦ k * deriv (fun w ↦ a * w * u τ w) z :=
    funext fun _ ↦ deriv_const_mul_field k
  have h4 : deriv (fun z ↦ k * deriv (fun w ↦ a * w * u τ w) z) x =
      k * deriv (deriv (fun w ↦ a * w * u τ w)) x :=
    deriv_const_mul_field k
  have h5 : deriv (fun z ↦ k * ((b * z + c) * u τ z)) x =
      k * deriv (fun z ↦ (b * z + c) * u τ z) x :=
    deriv_const_mul_field k
  have h6 : deriv (fun s ↦ k * u s x) τ = k * deriv (fun s ↦ u s x) τ :=
    deriv_const_mul_field k
  simp only [forwardFellerDivOp, Pi.smul_apply, smul_eq_mul, h1, h2, h3, h4, h5, h6]
  ring

/-- Product-rule expansion relating the divergence-form forward Feller operator to the backward
Feller operator: for `u τ` of class `C^2` at `x`,
`forwardFellerDivOp a b c u τ x = backwardFellerOp a (-b) (2 * a - c) u τ x + b * u τ x`. -/
theorem forwardFellerDivOp_eq_backwardFellerOp {a b c τ x : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffAt ℝ 2 (u τ) x) :
    forwardFellerDivOp a b c u τ x =
      backwardFellerOp a (-b) (2 * a - c) u τ x + b * u τ x := by
  have hu_diff : DifferentiableAt ℝ (u τ) x := hu.differentiableAt (by simp)
  have hdu_diff : DifferentiableAt ℝ (deriv (u τ)) x :=
    (hu.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd_az_ev : deriv (fun z ↦ a * z * u τ z) =ᶠ[𝓝 x]
      fun z ↦ a * u τ z + a * z * deriv (u τ) z := by
    filter_upwards [(hu.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp)]
      with z hz
    have hd : HasDerivAt (fun w ↦ a * w * u τ w) (a * 1 * u τ z + a * z * deriv (u τ) z) z :=
      ((hasDerivAt_id' z).const_mul a).mul hz.hasDerivAt
    rw [hd.deriv]
    ring
  have hd2_az : deriv (deriv (fun z ↦ a * z * u τ z)) x =
      a * x * deriv (deriv (u τ)) x + 2 * a * deriv (u τ) x := by
    rw [hd_az_ev.deriv_eq]
    have hd_first : HasDerivAt (fun z ↦ a * u τ z) (a * deriv (u τ) x) x :=
      hu_diff.hasDerivAt.const_mul a
    have hd_second : HasDerivAt (fun z ↦ a * z * deriv (u τ) z)
        (a * 1 * deriv (u τ) x + a * x * deriv (deriv (u τ)) x) x :=
      ((hasDerivAt_id' x).const_mul a).mul hdu_diff.hasDerivAt
    have hd_sum : deriv (fun z ↦ a * u τ z + a * z * deriv (u τ) z) x =
        a * deriv (u τ) x + (a * 1 * deriv (u τ) x + a * x * deriv (deriv (u τ)) x) :=
      (hd_first.add hd_second).deriv
    rw [hd_sum]
    ring
  have hd_drift : deriv (fun z ↦ (b * z + c) * u τ z) x =
      b * u τ x + (b * x + c) * deriv (u τ) x := by
    have hd : HasDerivAt (fun z ↦ (b * z + c) * u τ z)
        ((b * 1 + 0) * u τ x + (b * x + c) * deriv (u τ) x) x :=
      (((hasDerivAt_id' x).const_mul b).add (hasDerivAt_const x c)).mul hu_diff.hasDerivAt
    rw [hd.deriv]
    ring
  rw [forwardFellerDivOp, backwardFellerOp_def, hd2_az, hd_drift]
  ring

/-- Additive linearity of `forwardFellerDivOp` for functions `C^2` in space and differentiable in
time. -/
theorem forwardFellerDivOp_add {a b c τ x : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu_x : ContDiffAt ℝ 2 (u τ) x) (hv_x : ContDiffAt ℝ 2 (v τ) x)
    (hu_τ : DifferentiableAt ℝ (fun s ↦ u s x) τ)
    (hv_τ : DifferentiableAt ℝ (fun s ↦ v s x) τ) :
    forwardFellerDivOp a b c (u + v) τ x =
      forwardFellerDivOp a b c u τ x + forwardFellerDivOp a b c v τ x := by
  rw [forwardFellerDivOp_eq_backwardFellerOp (hu_x.add hv_x),
    forwardFellerDivOp_eq_backwardFellerOp hu_x,
    forwardFellerDivOp_eq_backwardFellerOp hv_x,
    backwardFellerOp_add hu_x hv_x hu_τ hv_τ]
  simp only [Pi.add_apply]
  ring

/-- Subtractive linearity of `forwardFellerDivOp` for functions `C^2` in space and differentiable
in time. -/
theorem forwardFellerDivOp_sub {a b c τ x : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu_x : ContDiffAt ℝ 2 (u τ) x) (hv_x : ContDiffAt ℝ 2 (v τ) x)
    (hu_τ : DifferentiableAt ℝ (fun s ↦ u s x) τ)
    (hv_τ : DifferentiableAt ℝ (fun s ↦ v s x) τ) :
    forwardFellerDivOp a b c (u - v) τ x =
      forwardFellerDivOp a b c u τ x - forwardFellerDivOp a b c v τ x := by
  rw [sub_eq_add_neg, forwardFellerDivOp_add hu_x hv_x.neg hu_τ hv_τ.neg, forwardFellerDivOp_neg,
    sub_eq_add_neg]

/-- When `b = 0`, `forwardFellerDivOp a 0 c` equals `backwardFellerOp a 0 (2 * a - c)` on spatially
`C^2` functions. -/
theorem forwardFellerDivOp_zero_drift_eq_backwardFellerOp {a c τ x : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffAt ℝ 2 (u τ) x) :
    forwardFellerDivOp a 0 c u τ x = backwardFellerOp a 0 (2 * a - c) u τ x := by
  simpa using forwardFellerDivOp_eq_backwardFellerOp (a := a) (b := 0) (c := c) hu

/-- On the smooth linear test function `u(τ, x) = x`, `forwardFellerDivOp 2 0 4` vanishes
identically (`(2 x²)_{xx} - (4 x)_x = 4 - 4 = 0`). -/
theorem forwardFellerDivOp_two_zero_four_linear (τ x : ℝ) :
    forwardFellerDivOp 2 0 4 (fun _ z ↦ z) τ x = 0 := by
  rw [forwardFellerDivOp_zero_drift_eq_backwardFellerOp contDiffAt_id, backwardFellerOp_def]
  have hd1 : deriv (fun z : ℝ ↦ z) = fun _ ↦ 1 := funext fun _ ↦ deriv_id _
  simp [hd1]
  norm_num

/-- On the smooth linear test function `u(τ, x) = x`, `backwardFellerOp 2 0 4` evaluates to `-4`
(`0 - (2 x · 0 + 4 · 1) = -4`). -/
theorem backwardFellerOp_two_zero_four_linear (τ x : ℝ) :
    backwardFellerOp 2 0 4 (fun _ z ↦ z) τ x = -4 := by
  rw [backwardFellerOp_def]
  have hd1 : deriv (fun z : ℝ ↦ z) = fun _ ↦ 1 := funext fun _ ↦ deriv_id _
  simp [hd1]

/-- Counterexample witnessing that `(a, b, c) = (2, 0, 4)` in the divergence-form Feller operator
`forwardFellerDivOp` does not coincide with the backward Feller operator
`backwardFellerOp 2 0 4` (`Π_τ - (2 x Π_{xx} + 4 Π_x)`). -/
theorem forwardFellerDivOp_two_zero_four_ne_backwardFellerOp (τ x : ℝ) :
    forwardFellerDivOp 2 0 4 (fun _ z ↦ z) τ x ≠ backwardFellerOp 2 0 4 (fun _ z ↦ z) τ x := by
  rw [forwardFellerDivOp_two_zero_four_linear, backwardFellerOp_two_zero_four_linear]
  norm_num

/-- Comparison of backward vs. forward Feller drift formulas at the CEV exponent `α = 3 / 2`:
`(1 - 2 α) / (1 - α) = 4` (backward drift), whereas `(3 - 2 α) / (1 - α) = 0 ≠ 4` (forward
divergence parameter), and `backwardFellerOp 2 0 4` coincides on `C^2` functions with
`forwardFellerDivOp 2 0 0`. -/
theorem feller_three_halves_drift_discrepancy :
    (1 - 2 * (3 / 2 : ℝ)) / (1 - 3 / 2) = 4 ∧
      (3 - 2 * (3 / 2 : ℝ)) / (1 - 3 / 2) = 0 ∧
      (∀ {u : ℝ → ℝ → ℝ} {τ x : ℝ}, ContDiffAt ℝ 2 (u τ) x →
        backwardFellerOp 2 0 4 u τ x = forwardFellerDivOp 2 0 0 u τ x) := by
  refine ⟨by norm_num, by norm_num, fun {u τ x} hu ↦ ?_⟩
  rw [forwardFellerDivOp_zero_drift_eq_backwardFellerOp hu]
  norm_num

/-- Substituting `x = 4 v / σ²` and `τ = T - t` (`r = 0`, `σ ≠ 0`) transforms a function `U(τ, x)`
satisfying the backward Feller equation `backwardFellerOp 2 0 4 U = 0` (`U_τ = 2 x U_{xx} + 4 U_x`)
into a solution `Π(v, t) = U(T - t, 4 v / σ²)` of `hlwVolatilityOp σ 0 Π = 0`. -/
theorem hlwVolatilityOp_comp_fellerCoord {σ T v t : ℝ} {U : ℝ → ℝ → ℝ}
    (hσ : σ ≠ 0)
    (hU_x : ContDiffAt ℝ 2 (U (T - t)) (4 * v / σ ^ 2))
    (hU_τ : DifferentiableAt ℝ (fun s ↦ U s (4 * v / σ ^ 2)) (T - t)) :
    hlwVolatilityOp σ 0 (fun w s ↦ U (T - s) (4 * w / σ ^ 2)) v t =
      -backwardFellerOp 2 0 4 U (T - t) (4 * v / σ ^ 2) := by
  set k := 4 / σ ^ 2
  have hk_eq : ∀ w : ℝ, 4 * w / σ ^ 2 = k * w := fun w ↦ by dsimp only [k]; ring
  have hφ_cont : ContinuousAt (fun w : ℝ ↦ 4 * w / σ ^ 2) v :=
    (continuousAt_const.mul continuousAt_id).div_const (σ ^ 2)
  have hd1_ev : deriv (fun w ↦ U (T - t) (4 * w / σ ^ 2)) =ᶠ[𝓝 v]
      fun w ↦ deriv (U (T - t)) (4 * w / σ ^ 2) * k := by
    filter_upwards [hφ_cont.eventually (hU_x.eventually (by simp))] with w hw
    have hd_aff : HasDerivAt (fun z : ℝ ↦ 4 * z / σ ^ 2) k w := by
      simpa only [hk_eq, mul_one] using (hasDerivAt_id' w).const_mul k
    exact (((hw.differentiableAt (by simp)).hasDerivAt).comp w hd_aff).deriv
  have hd1 : deriv (fun w ↦ U (T - t) (4 * w / σ ^ 2)) v =
      deriv (U (T - t)) (4 * v / σ ^ 2) * k :=
    hd1_ev.self_of_nhds
  have hd2 : deriv (deriv (fun w ↦ U (T - t) (4 * w / σ ^ 2))) v =
      deriv (deriv (U (T - t))) (4 * v / σ ^ 2) * k * k := by
    rw [hd1_ev.deriv_eq]
    have hd_aff : HasDerivAt (fun z : ℝ ↦ 4 * z / σ ^ 2) k v := by
      simpa only [hk_eq, mul_one] using (hasDerivAt_id' v).const_mul k
    have hdu : DifferentiableAt ℝ (deriv (U (T - t))) (4 * v / σ ^ 2) :=
      (hU_x.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
    exact ((hdu.hasDerivAt.comp v hd_aff).mul_const k).deriv
  have hdt : deriv (fun s ↦ U (T - s) (4 * v / σ ^ 2)) t =
      -deriv (fun s ↦ U s (4 * v / σ ^ 2)) (T - t) := by
    have hd_sub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t :=
      ((hasDerivAt_const t T).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hc : HasDerivAt (fun s ↦ U (T - s) (4 * v / σ ^ 2))
        (deriv (fun s ↦ U s (4 * v / σ ^ 2)) (T - t) * (-1)) t :=
      hU_τ.hasDerivAt.comp t hd_sub
    rw [hc.deriv]
    ring
  rw [hlwVolatilityOp, backwardFellerOp_def, hd1, hd2, hdt]
  have hσ2_ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  dsimp only [k]
  field_simp
  ring

/-- Inverse coordinate reduction (`v = (σ² / 4) x`, `t = T - τ`): pulling `P(v, t)` back to Feller
coordinates `(τ, x)` identifies `backwardFellerOp 2 0 4` with `-hlwVolatilityOp σ 0 P`. -/
theorem backwardFellerOp_two_zero_four_comp_hlwCoord {σ T τ x : ℝ} {P : ℝ → ℝ → ℝ}
    (hP_v : ContDiffAt ℝ 2 (fun w ↦ P w (T - τ)) (σ ^ 2 / 4 * x))
    (hP_t : DifferentiableAt ℝ (fun s ↦ P (σ ^ 2 / 4 * x) s) (T - τ)) :
    backwardFellerOp 2 0 4 (fun s z ↦ P (σ ^ 2 / 4 * z) (T - s)) τ x =
      -hlwVolatilityOp σ 0 P (σ ^ 2 / 4 * x) (T - τ) := by
  set m := σ ^ 2 / 4
  have hφ_cont : ContinuousAt (fun z : ℝ ↦ m * z) x :=
    (continuousAt_const (y := m)).mul continuousAt_id
  have hd1_ev : deriv (fun z ↦ P (m * z) (T - τ)) =ᶠ[𝓝 x]
      fun z ↦ deriv (fun w ↦ P w (T - τ)) (m * z) * m := by
    filter_upwards [hφ_cont.eventually (hP_v.eventually (by simp))] with z hz
    have hd_aff : HasDerivAt (fun q : ℝ ↦ m * q) m z :=
      ((hasDerivAt_id' z).const_mul m).congr_deriv (by ring)
    exact (((hz.differentiableAt (by simp)).hasDerivAt).comp z hd_aff).deriv
  have hd1 : deriv (fun z ↦ P (m * z) (T - τ)) x =
      deriv (fun w ↦ P w (T - τ)) (m * x) * m :=
    hd1_ev.self_of_nhds
  have hd2 : deriv (deriv (fun z ↦ P (m * z) (T - τ))) x =
      deriv (deriv (fun w ↦ P w (T - τ))) (m * x) * m * m := by
    rw [hd1_ev.deriv_eq]
    have hd_aff : HasDerivAt (fun q : ℝ ↦ m * q) m x :=
      ((hasDerivAt_id' x).const_mul m).congr_deriv (by ring)
    have hdP : DifferentiableAt ℝ (deriv (fun w ↦ P w (T - τ))) (m * x) :=
      (hP_v.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
    exact ((hdP.hasDerivAt.comp x hd_aff).mul_const m).deriv
  have hdτ : deriv (fun s ↦ P (m * x) (T - s)) τ =
      -deriv (fun s ↦ P (m * x) s) (T - τ) := by
    have hd_sub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) τ :=
      ((hasDerivAt_const τ T).sub (hasDerivAt_id' τ)).congr_deriv (by ring)
    have hc : HasDerivAt (fun s ↦ P (m * x) (T - s))
        (deriv (fun s ↦ P (m * x) s) (T - τ) * (-1)) τ :=
      hP_t.hasDerivAt.comp τ hd_sub
    rw [hc.deriv]
    ring
  rw [backwardFellerOp_def, hlwVolatilityOp, hd1, hd2, hdτ]
  dsimp only [m]
  ring

/-- Composite volatility-to-CEV reduction (`v = σ² / (4 y)`, `t = T - τ`, `0 < y`): composing the
Feller scaling with the reciprocal CEV transformation `x = y⁻¹` (`cevToFellerCoord 2 (3 / 2) y`)
reduces `hlwVolatilityOp σ 0` directly to `-powerDegenerateOp 2 (3 / 2)` (`P_τ - 2 y³ P_{yy}`). -/
theorem powerDegenerateOp_two_three_halves_comp_hlwCoord {σ T τ y : ℝ} {P : ℝ → ℝ → ℝ}
    (hy : 0 < y)
    (hP_v : ContDiffAt ℝ 2 (fun w ↦ P w (T - τ)) (σ ^ 2 / (4 * y)))
    (hP_t : DifferentiableAt ℝ (fun s ↦ P (σ ^ 2 / (4 * y)) s) (T - τ)) :
    powerDegenerateOp 2 (3 / 2) (fun s z ↦ P (σ ^ 2 / (4 * z)) (T - s)) τ y =
      -hlwVolatilityOp σ 0 P (σ ^ 2 / (4 * y)) (T - τ) := by
  let U : ℝ → ℝ → ℝ := fun s x ↦ P (σ ^ 2 / 4 * x) (T - s)
  have hcoord : ∀ z : ℝ, σ ^ 2 / (4 * z) = σ ^ 2 / 4 * z⁻¹ := fun z ↦ by ring
  have hP_v' : ContDiffAt ℝ 2 (fun w ↦ P w (T - τ)) (σ ^ 2 / 4 * y⁻¹) := by
    rwa [← hcoord y]
  have hP_t' : DifferentiableAt ℝ (fun s ↦ P (σ ^ 2 / 4 * y⁻¹) s) (T - τ) := by
    rwa [← hcoord y]
  have hU_c2 : ContDiffAt ℝ 2 (U τ) y⁻¹ :=
    hP_v'.comp y⁻¹ ((contDiffAt_const (c := σ ^ 2 / 4)).mul contDiffAt_id)
  have hfun : (fun s z ↦ P (σ ^ 2 / (4 * z)) (T - s)) = fun s z ↦ U s z⁻¹ :=
    funext fun s ↦ funext fun z ↦ by simp only [U, hcoord]
  rw [hfun, powerDegenerateOp_two_three_halves_comp_inv hy hU_c2]
  simpa only [U, ← hcoord y] using backwardFellerOp_two_zero_four_comp_hlwCoord hP_v' hP_t'

/-- Under the CEV volatility inversion `v = σ² / (4 y)` (`σ ≠ 0`), sublinear spatial growth
`u(τ, y) / y → 0` as `y → +∞` is equivalent to `o(v⁻¹)` behavior `v P(v, T - τ) → 0` as `v → 0⁺`.
-/
theorem tendsto_hlwCoord_div_atTop_iff_tendsto_mul_nhdsGT_zero {σ : ℝ} (T τ : ℝ)
    (P : ℝ → ℝ → ℝ) (hσ : σ ≠ 0) :
    Tendsto (fun y ↦ P (σ ^ 2 / (4 * y)) (T - τ) / y) atTop (𝓝 0) ↔
      Tendsto (fun v ↦ v * P v (T - τ)) (𝓝[>] 0) (𝓝 0) := by
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hσ2_ne : σ ^ 2 ≠ 0 := hσ2_pos.ne'
  constructor
  · intro hy
    have hmap : Tendsto (fun v : ℝ ↦ σ ^ 2 / (4 * v)) (𝓝[>] 0) atTop := by
      have hlin : Tendsto (fun v : ℝ ↦ 4 * v / σ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun v : ℝ ↦ 4 * v / σ ^ 2) 0 :=
            ((continuousAt_const (y := (4 : ℝ))).mul continuousAt_id).div_const (σ ^ 2)
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
          change 0 < 4 * v / σ ^ 2
          positivity
      exact (tendsto_inv_nhdsGT_zero.comp hlin).congr fun v ↦ by
        simp only [Function.comp_apply, inv_div]
    have hcomp := (hy.comp hmap).const_mul (σ ^ 2 / 4)
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
    have hv_ne : v ≠ 0 := hv.ne'
    change σ ^ 2 / 4 * (P (σ ^ 2 / (4 * (σ ^ 2 / (4 * v)))) (T - τ) / (σ ^ 2 / (4 * v))) =
      v * P v (T - τ)
    have hinv_inv : σ ^ 2 / (4 * (σ ^ 2 / (4 * v))) = v := by field_simp
    rw [hinv_inv]
    field_simp
  · intro hv
    have hmap : Tendsto (fun y : ℝ ↦ σ ^ 2 / (4 * y)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hprod : Tendsto (fun y : ℝ ↦ 4 / σ ^ 2 * y) atTop atTop :=
          Tendsto.const_mul_atTop (by positivity) tendsto_id
        exact (tendsto_inv_atTop_zero.comp hprod).congr fun y ↦ by
          change (4 / σ ^ 2 * y)⁻¹ = σ ^ 2 / (4 * y)
          field_simp
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        change 0 < σ ^ 2 / (4 * y)
        positivity
    have hcomp := (hv.comp hmap).const_mul (4 / σ ^ 2)
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy_ne : y ≠ 0 := hy.ne'
    change 4 / σ ^ 2 * ((σ ^ 2 / (4 * y)) * P (σ ^ 2 / (4 * y)) (T - τ)) =
      P (σ ^ 2 / (4 * y)) (T - τ) / y
    field_simp

end FellerReduction

/-! ### Part 3: Cox–Hobson (`α = 2`) Asset vs. Bubble Comparison and Sharpness -/

section CoxHobsonComparison

/-- For `0 < σ`, `0 < t`, and `0 < y`, the displayed Cox–Hobson asset function
`coxHobsonAsset σ t y = y (1 - 2 Φ(-1 / (σ y √t)))` solves the `α = 2` CEV equation
`∂_t u = (σ² / 2) y⁴ ∂_{yy} u`, tends to `y ≠ 0` (rather than `0`) as `t → 0⁺`, and has sublinear
asymptotic slope `coxHobsonAsset σ t z / z → 0` (rather than nonzero linear growth) as `z → +∞`. -/
theorem coxHobsonAsset_initial_ne_zero_and_sublinear_slope {σ t y : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) (hy : 0 < y) :
    powerDegenerateOp (σ ^ 2 / 2) 2 (coxHobsonAsset σ) t y = 0 ∧
      Tendsto (fun s ↦ coxHobsonAsset σ s y) (𝓝[>] 0) (𝓝 y) ∧
      ¬ Tendsto (fun s ↦ coxHobsonAsset σ s y) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun z ↦ coxHobsonAsset σ t z / z) atTop (𝓝 0) := by
  refine ⟨powerDegenerateOp_coxHobsonAsset hσ ht hy,
    tendsto_coxHobsonAsset_nhdsGT_zero hσ hy, ?_,
    tendsto_coxHobsonAsset_div_atTop hσ ht⟩
  intro h0
  exact hy.ne' (tendsto_nhds_unique (tendsto_coxHobsonAsset_nhdsGT_zero hσ hy) h0)

/-- Bundled Cox–Hobson (`α = 2`, `a = σ² / 2`) comparison and sublinear-growth sharpness theorem:
for `0 < σ` and `0 < T`,
1. `coxHobsonBubble σ t y = y - coxHobsonAsset σ t y`,
2. `coxHobsonBubble σ` is jointly continuous on `[0, T] × (0, ∞)`, bounded by `1` on
   `[0, T] × (0, 1]`, vanishes at `t = 0`, solves `powerDegenerateOp (σ² / 2) 2 u = 0` classically
   on `(0, T) × (0, ∞)`, has unit linear slope `coxHobsonBubble σ t y / y → 1` for every `0 < t`,
   and fails `HasSublinearGrowthOn (coxHobsonBubble σ) T`,
3. classical solutions on `[0, T] × (0, ∞)` bounded near `y = 0` are unique within
   `HasSublinearGrowthOn · T`, whereas `fun t y ↦ c * coxHobsonBubble σ t y` (`c : ℝ`) forms an
   infinite family of pairwise distinct classical zero-initial-data solutions of linear growth. -/
theorem coxHobson_alpha_two_sharpness {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    (∀ t y : ℝ, coxHobsonBubble σ t y = y - coxHobsonAsset σ t y) ∧
      ContinuousOn (Function.uncurry (coxHobsonBubble σ)) (Icc 0 T ×ˢ Ioi 0) ∧
      (∀ t ∈ Icc 0 T, ∀ y ∈ Ioc 0 1, |coxHobsonBubble σ t y| ≤ 1) ∧
      (∀ t ∈ Ioo 0 T, ∀ y > 0, powerDegenerateOp (σ ^ 2 / 2) 2 (coxHobsonBubble σ) t y = 0) ∧
      (∀ y > 0, coxHobsonBubble σ 0 y = 0) ∧
      (∀ t > 0, Tendsto (fun y ↦ coxHobsonBubble σ t y / y) atTop (𝓝 1)) ∧
      ¬ HasSublinearGrowthOn (coxHobsonBubble σ) T ∧
      (∀ c₁ c₂ : ℝ, c₁ ≠ c₂ →
        c₁ * coxHobsonBubble σ T 1 ≠ c₂ * coxHobsonBubble σ T 1) := by
  refine ⟨fun t y ↦ by linarith [coxHobsonAsset_add_coxHobsonBubble σ t y],
    (continuousOn_coxHobsonBubble hσ).mono fun p hp ↦ ⟨hp.1.1, hp.2⟩,
    ?_, fun t ht y hy ↦ powerDegenerateOp_coxHobsonBubble hσ ht.1 hy,
    fun y _ ↦ coxHobsonBubble_zero_left σ y,
    fun t ht ↦ tendsto_coxHobsonBubble_div_atTop hσ ht,
    not_hasSublinearGrowthOn_coxHobsonBubble hσ hT,
    fun c₁ c₂ hne hmul ↦ hne (mul_right_cancel₀ (coxHobsonBubble_pos σ hT one_pos).ne' hmul)⟩
  intro t ht y hy
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · rw [abs_of_pos (coxHobsonBubble_pos σ ht_pos hy.1)]
    exact (coxHobsonBubble_lt_self hσ ht_pos hy.1).le.trans hy.2

end CoxHobsonComparison

/-! ### Part 4: Boyko's `α = 3 / 2` Power-Degenerate Bubble and Sublinear-Growth Sharpness -/

section BoykoThreeHalvesBubble

/-- Boyko's explicit linear-growth zero-initial-value solution
`Π(τ, y) = (4 y / σ²) exp(-1 / (2 y τ))` (`0 < τ`, `0 < y`) for the `α = 3 / 2` power-degenerate
parabolic equation `Π_τ = 2 y³ Π_{yy}`, extended by `0` on the boundary and exterior of
`(0, ∞) × (0, ∞)`. -/
def boykoThreeHalvesBubble (σ : ℝ) (τ y : ℝ) : ℝ :=
  if 0 < τ ∧ 0 < y then 4 * y / σ ^ 2 * Real.exp (-(2 * y * τ)⁻¹) else 0

/-- Defining formula for `boykoThreeHalvesBubble`. -/
theorem boykoThreeHalvesBubble_def (σ τ y : ℝ) :
    boykoThreeHalvesBubble σ τ y =
      if 0 < τ ∧ 0 < y then 4 * y / σ ^ 2 * Real.exp (-(2 * y * τ)⁻¹) else 0 := by
  rfl

@[simp]
theorem boykoThreeHalvesBubble_of_pos {τ y : ℝ} (σ : ℝ) (hτ : 0 < τ) (hy : 0 < y) :
    boykoThreeHalvesBubble σ τ y = 4 * y / σ ^ 2 * Real.exp (-(2 * y * τ)⁻¹) := by
  simp [boykoThreeHalvesBubble, hτ, hy]

@[simp]
theorem boykoThreeHalvesBubble_zero_left (σ y : ℝ) :
    boykoThreeHalvesBubble σ 0 y = 0 := by
  simp [boykoThreeHalvesBubble]

@[simp]
theorem boykoThreeHalvesBubble_zero_right (σ τ : ℝ) :
    boykoThreeHalvesBubble σ τ 0 = 0 := by
  simp [boykoThreeHalvesBubble]

@[simp]
theorem boykoThreeHalvesBubble_zero_sigma (τ y : ℝ) :
    boykoThreeHalvesBubble 0 τ y = 0 := by
  simp [boykoThreeHalvesBubble]

/-- Evaluation of `boykoThreeHalvesBubble` at nonpositive times `τ ≤ 0`. -/
theorem boykoThreeHalvesBubble_of_nonpos_left {τ : ℝ} (σ y : ℝ) (hτ : τ ≤ 0) :
    boykoThreeHalvesBubble σ τ y = 0 := by
  simp [boykoThreeHalvesBubble, not_lt.mpr hτ]

/-- Evaluation of `boykoThreeHalvesBubble` at nonpositive spatial coordinates `y ≤ 0`. -/
theorem boykoThreeHalvesBubble_of_nonpos_right {y : ℝ} (σ τ : ℝ) (hy : y ≤ 0) :
    boykoThreeHalvesBubble σ τ y = 0 := by
  simp [boykoThreeHalvesBubble, not_lt.mpr hy]

/-- Exact coordinate-change identity relating `boykoThreeHalvesBubble` on `(0, ∞) × (0, ∞)` to
`hlwSingularBubble σ 0 T` under `v = σ² / (4 y)` and `t = T - τ` (`σ ≠ 0`). -/
theorem boykoThreeHalvesBubble_eq_hlwSingularBubble {σ τ y : ℝ} (T : ℝ)
    (hσ : σ ≠ 0) (hτ : 0 < τ) (hy : 0 < y) :
    boykoThreeHalvesBubble σ τ y = hlwSingularBubble σ 0 T (σ ^ 2 / (4 * y)) (T - τ) := by
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hv_pos : 0 < σ ^ 2 / (4 * y) := by positivity
  have ht_lt : T - τ < T := sub_lt_self T hτ
  rw [boykoThreeHalvesBubble_of_pos σ hτ hy, hlwSingularBubble_of_pos_of_lt σ 0 T hv_pos ht_lt,
    inv_div, sub_sub_cancel]
  congr 2
  have hσ2_ne : σ ^ 2 ≠ 0 := hσ2_pos.ne'
  have hy_ne : y ≠ 0 := hy.ne'
  have hτ_ne : τ ≠ 0 := hτ.ne'
  field_simp
  ring

/-- `boykoThreeHalvesBubble` is nonnegative everywhere on `ℝ × ℝ`. -/
theorem boykoThreeHalvesBubble_nonneg (σ τ y : ℝ) :
    0 ≤ boykoThreeHalvesBubble σ τ y := by
  by_cases h : 0 < τ ∧ 0 < y
  · rw [boykoThreeHalvesBubble_of_pos σ h.1 h.2]
    have hy : 0 < y := h.2
    positivity
  · simp [boykoThreeHalvesBubble, h]

/-- `boykoThreeHalvesBubble σ` is strictly positive on `(0, ∞) × (0, ∞)` when `σ ≠ 0`. -/
theorem boykoThreeHalvesBubble_pos {σ τ y : ℝ} (hσ : σ ≠ 0) (hτ : 0 < τ) (hy : 0 < y) :
    0 < boykoThreeHalvesBubble σ τ y := by
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  rw [boykoThreeHalvesBubble_of_pos σ hτ hy]
  positivity

/-- Uniform linear upper bound `boykoThreeHalvesBubble σ τ y ≤ 4 * y / σ ^ 2` for all `τ : ℝ` and
`0 ≤ y`. -/
theorem boykoThreeHalvesBubble_le {y : ℝ} (σ τ : ℝ) (hy : 0 ≤ y) :
    boykoThreeHalvesBubble σ τ y ≤ 4 * y / σ ^ 2 := by
  by_cases h : 0 < τ ∧ 0 < y
  · rw [boykoThreeHalvesBubble_of_pos σ h.1 h.2]
    have hexp_le : Real.exp (-(2 * y * τ)⁻¹) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : 0 < 2 * y * τ := by linarith [mul_pos h.2 h.1]
      exact neg_nonpos.mpr (inv_nonneg.mpr hpos.le)
    calc 4 * y / σ ^ 2 * Real.exp (-(2 * y * τ)⁻¹)
        ≤ 4 * y / σ ^ 2 * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 4 * y / σ ^ 2 := mul_one _
  · simp only [boykoThreeHalvesBubble, h, ↓reduceIte]
    positivity

/-- Uniform absolute linear bound `|boykoThreeHalvesBubble σ τ y| ≤ (4 / σ ^ 2) * y` for `0 ≤ y`.
-/
theorem abs_boykoThreeHalvesBubble_le {y : ℝ} (σ τ : ℝ) (hy : 0 ≤ y) :
    |boykoThreeHalvesBubble σ τ y| ≤ 4 / σ ^ 2 * y := by
  rw [abs_of_nonneg (boykoThreeHalvesBubble_nonneg σ τ y),
    show 4 / σ ^ 2 * y = 4 * y / σ ^ 2 from by ring]
  exact boykoThreeHalvesBubble_le σ τ hy

/-- `boykoThreeHalvesBubble σ` is jointly continuous on the entire closed quadrant
`[0, ∞) × [0, ∞)` (including the corner `(0, 0)` and both axes `τ = 0` and `y = 0`). -/
theorem continuousOn_boykoThreeHalvesBubble (σ : ℝ) :
    ContinuousOn (Function.uncurry (boykoThreeHalvesBubble σ)) (Ici 0 ×ˢ Ici 0) := by
  intro p hp
  rcases p with ⟨τ₀, y₀⟩
  have hτ₀ : 0 ≤ τ₀ := hp.1
  have hy₀ : 0 ≤ y₀ := hp.2
  rcases eq_or_lt_of_le hy₀ with rfl | hy₀_pos
  · rw [ContinuousWithinAt, Function.uncurry_apply_pair, boykoThreeHalvesBubble_zero_right]
    have hupper : Tendsto (fun q : ℝ × ℝ ↦ 4 * q.2 / σ ^ 2)
        (𝓝[Ici 0 ×ˢ Ici 0] (τ₀, (0 : ℝ))) (𝓝 0) := by
      have hc : ContinuousAt (fun q : ℝ × ℝ ↦ 4 * q.2 / σ ^ 2) (τ₀, (0 : ℝ)) :=
        ((continuousAt_const (y := (4 : ℝ))).mul continuousAt_snd).div_const (σ ^ 2)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ⟨τ, y⟩ _
      exact boykoThreeHalvesBubble_nonneg σ τ y
    · filter_upwards [self_mem_nhdsWithin] with ⟨τ, y⟩ hq
      exact boykoThreeHalvesBubble_le σ τ hq.2
  · rcases eq_or_lt_of_le hτ₀ with rfl | hτ₀_pos
    · rw [ContinuousWithinAt, Function.uncurry_apply_pair, boykoThreeHalvesBubble_zero_left]
      let g : ℝ → ℝ := fun τ ↦
        if τ ≤ 0 then 0 else 8 * y₀ / σ ^ 2 * Real.exp (-(4 * y₀ * τ)⁻¹)
      have hg_pos : Tendsto g (𝓝[>] 0) (𝓝 0) := by
        have hlin : Tendsto (fun τ : ℝ ↦ 4 * y₀ * τ) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have hc : ContinuousAt (fun τ : ℝ ↦ 4 * y₀ * τ) 0 :=
              (continuousAt_const (y := 4 * y₀)).mul continuousAt_id
            simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
            change 0 < 4 * y₀ * τ
            positivity
        have hinv : Tendsto (fun τ : ℝ ↦ (4 * y₀ * τ)⁻¹) (𝓝[>] 0) atTop :=
          tendsto_inv_nhdsGT_zero.comp hlin
        have hexp :=
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hinv)).const_mul
            (8 * y₀ / σ ^ 2)
        rw [mul_zero] at hexp
        refine hexp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
        simp [g, not_le.mpr hτ]
      have hIci_eq : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by
        ext x; simp [le_iff_lt_or_eq, eq_comm]
      have hg_Ici : Tendsto g (𝓝[Ici 0] 0) (𝓝 0) := by
        rw [hIci_eq, nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
        refine ⟨hg_pos, ?_⟩
        have hg0 : g 0 = 0 := by simp [g]
        intro s hs
        rw [← hg0] at hs
        exact tendsto_pure_nhds g 0 hs
      have hf_fst : Tendsto (fun q : ℝ × ℝ ↦ g q.1)
          (𝓝[Ici 0 ×ˢ Ici 0] ((0 : ℝ), y₀)) (𝓝 0) := by
        refine hg_Ici.comp (tendsto_nhdsWithin_iff.2
          ⟨continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩)
        filter_upwards [self_mem_nhdsWithin] with q hq using hq.1
      have h_nbhd : univ ×ˢ Ioo (y₀ / 2) (2 * y₀) ∈ 𝓝 ((0 : ℝ), y₀) :=
        prod_mem_nhds univ_mem (Ioo_mem_nhds (half_lt_self hy₀_pos) (by linarith))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf_fst ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with ⟨τ, y⟩ _
        exact boykoThreeHalvesBubble_nonneg σ τ y
      · filter_upwards [self_mem_nhdsWithin, h_nbhd |> nhdsWithin_le_nhds] with ⟨τ, y⟩ _ hnb
        by_cases hτ : τ ≤ 0
        · simp [Function.uncurry, g, boykoThreeHalvesBubble_of_nonpos_left σ y hτ, hτ]
        · have hτp : 0 < τ := not_le.mp hτ
          have hyp : 0 < y := (half_pos hy₀_pos).trans hnb.2.1
          have hy_lt : y < 2 * y₀ := hnb.2.2
          have hexp_le : Real.exp (-(2 * y * τ)⁻¹) ≤ Real.exp (-(4 * y₀ * τ)⁻¹) := by
            refine Real.exp_le_exp.mpr (neg_le_neg (inv_anti₀ (by positivity) ?_))
            nlinarith
          have hcoef_le : 4 * y / σ ^ 2 ≤ 8 * y₀ / σ ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg σ)
          simp only [Function.uncurry_apply_pair, boykoThreeHalvesBubble_of_pos σ hτp hyp,
            g, hτ, ↓reduceIte]
          exact mul_le_mul hcoef_le hexp_le (Real.exp_pos _).le (by positivity)
    · have hopen : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (τ₀, y₀) :=
        prod_mem_nhds (Ioi_mem_nhds hτ₀_pos) (Ioi_mem_nhds hy₀_pos)
      have hden_ne : 2 * y₀ * τ₀ ≠ 0 := by positivity
      let F : ℝ × ℝ → ℝ := fun q ↦ 4 * q.2 / σ ^ 2 * Real.exp (-(2 * q.2 * q.1)⁻¹)
      have hden_cont : ContinuousAt (fun q : ℝ × ℝ ↦ 2 * q.2 * q.1) (τ₀, y₀) :=
        ((continuousAt_const (y := (2 : ℝ))).mul continuousAt_snd).mul continuousAt_fst
      have hF_cont : ContinuousAt F (τ₀, y₀) :=
        (((continuousAt_const (y := (4 : ℝ))).mul continuousAt_snd).div_const (σ ^ 2)).mul
          (Real.continuous_exp.continuousAt.comp (hden_cont.inv₀ hden_ne).neg)
      have heq : Function.uncurry (boykoThreeHalvesBubble σ) =ᶠ[𝓝 (τ₀, y₀)] F := by
        filter_upwards [hopen] with q hq using boykoThreeHalvesBubble_of_pos σ hq.1 hq.2
      exact (hF_cont.congr heq.symm).continuousWithinAt

/-- Spatial smoothness of `boykoThreeHalvesBubble σ τ` at any `y > 0` for `τ > 0`. -/
theorem contDiffAt_boykoThreeHalvesBubble_space (σ : ℝ) {τ y : ℝ} {n : WithTop ℕ∞}
    (hτ : 0 < τ) (hy : 0 < y) :
    ContDiffAt ℝ n (boykoThreeHalvesBubble σ τ) y := by
  have heq : boykoThreeHalvesBubble σ τ =ᶠ[𝓝 y]
      fun z ↦ 4 * z / σ ^ 2 * Real.exp (-(2 * z * τ)⁻¹) := by
    filter_upwards [Ioi_mem_nhds hy] with z hz using boykoThreeHalvesBubble_of_pos σ hτ hz
  have hden_ne : 2 * y * τ ≠ 0 := by positivity
  have hsmooth : ContDiffAt ℝ n (fun z : ℝ ↦ 4 * z / σ ^ 2 * Real.exp (-(2 * z * τ)⁻¹)) y :=
    ((contDiffAt_const.mul contDiffAt_id).div_const (σ ^ 2)).mul
      ((((contDiffAt_const.mul contDiffAt_id).mul contDiffAt_const).inv hden_ne).neg).exp
  exact hsmooth.congr_of_eventuallyEq heq

/-- Time differentiability of `boykoThreeHalvesBubble σ · y` at any `τ > 0` for `y > 0`. -/
theorem differentiableAt_boykoThreeHalvesBubble_time (σ : ℝ) {τ y : ℝ}
    (hτ : 0 < τ) (hy : 0 < y) :
    DifferentiableAt ℝ (fun s ↦ boykoThreeHalvesBubble σ s y) τ := by
  have heq : (fun s ↦ boykoThreeHalvesBubble σ s y) =ᶠ[𝓝 τ]
      fun s ↦ 4 * y / σ ^ 2 * Real.exp (-(2 * y * s)⁻¹) := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs using boykoThreeHalvesBubble_of_pos σ hs hy
  have hden_ne : 2 * y * τ ≠ 0 := by positivity
  have hsmooth : DifferentiableAt ℝ
      (fun s : ℝ ↦ 4 * y / σ ^ 2 * Real.exp (-(2 * y * s)⁻¹)) τ :=
    (((differentiableAt_const (2 * y) |>.mul differentiableAt_id).inv hden_ne).neg).exp.const_mul
      (4 * y / σ ^ 2)
  exact hsmooth.congr_of_eventuallyEq heq

/-- Joint smoothness of `boykoThreeHalvesBubble σ` on `(0, ∞) × (0, ∞)`. -/
theorem contDiffOn_boykoThreeHalvesBubble (σ : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (Function.uncurry (boykoThreeHalvesBubble σ)) (Ioi 0 ×ˢ Ioi 0) := by
  intro p hp
  rcases p with ⟨τ, y⟩
  have hτ : 0 < τ := hp.1
  have hy : 0 < y := hp.2
  have hopen : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (τ, y) :=
    prod_mem_nhds (Ioi_mem_nhds hτ) (Ioi_mem_nhds hy)
  have heq : Function.uncurry (boykoThreeHalvesBubble σ) =ᶠ[𝓝 (τ, y)]
      fun q : ℝ × ℝ ↦ 4 * q.2 / σ ^ 2 * Real.exp (-(2 * q.2 * q.1)⁻¹) := by
    filter_upwards [hopen] with q hq using boykoThreeHalvesBubble_of_pos σ hq.1 hq.2
  have hden_ne : 2 * y * τ ≠ 0 := by positivity
  have hsmooth : ContDiffAt ℝ n
      (fun q : ℝ × ℝ ↦ 4 * q.2 / σ ^ 2 * Real.exp (-(2 * q.2 * q.1)⁻¹)) (τ, y) :=
    ((contDiffAt_const.mul contDiffAt_snd).div_const (σ ^ 2)).mul
      ((((contDiffAt_const.mul contDiffAt_snd).mul contDiffAt_fst).inv hden_ne).neg).exp
  exact (hsmooth.congr_of_eventuallyEq heq).contDiffWithinAt

/-- `boykoThreeHalvesBubble σ` solves the `α = 3 / 2` power-degenerate parabolic equation
`powerDegenerateOp 2 (3 / 2) u τ y = ∂_τ u - 2 y³ ∂_{yy} u = 0` classically on `(0, ∞) × (0, ∞)`,
derived directly from `hlwVolatilityOp_hlwSingularBubble` via the volatility-to-CEV transformation.
-/
theorem powerDegenerateOp_boykoThreeHalvesBubble (σ : ℝ) {τ y : ℝ}
    (hτ : 0 < τ) (hy : 0 < y) :
    powerDegenerateOp 2 (3 / 2) (boykoThreeHalvesBubble σ) τ y = 0 := by
  by_cases hσ : σ = 0
  · subst hσ
    have hzero : boykoThreeHalvesBubble 0 = 0 :=
      funext fun s ↦ funext fun z ↦ boykoThreeHalvesBubble_zero_sigma s z
    rw [hzero, powerDegenerateOp_zero]
  · let W : ℝ → ℝ → ℝ := fun s z ↦ hlwSingularBubble σ 0 0 (σ ^ 2 / (4 * z)) (0 - s)
    have hv_pos : 0 < σ ^ 2 / (4 * y) := by
      have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
      positivity
    have ht_lt : 0 - τ < 0 := sub_lt_self 0 hτ
    have hW_pde : powerDegenerateOp 2 (3 / 2) W τ y = 0 := by
      dsimp only [W]
      rw [powerDegenerateOp_two_three_halves_comp_hlwCoord hy
        (contDiffAt_hlwSingularBubble_space σ 0 0 hv_pos ht_lt)
        (differentiableAt_hlwSingularBubble_time 0 0 hσ hv_pos ht_lt),
        hlwVolatilityOp_hlwSingularBubble 0 0 hσ hv_pos ht_lt, neg_zero]
    have hev_τ : (fun s ↦ boykoThreeHalvesBubble σ s y) =ᶠ[𝓝 τ] fun s ↦ W s y := by
      filter_upwards [Ioi_mem_nhds hτ] with s hs
      exact boykoThreeHalvesBubble_eq_hlwSingularBubble 0 hσ hs hy
    have hev_y : boykoThreeHalvesBubble σ τ =ᶠ[𝓝 y] W τ := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact boykoThreeHalvesBubble_eq_hlwSingularBubble 0 hσ hτ hz
    have hd_τ : deriv (fun s ↦ boykoThreeHalvesBubble σ s y) τ = deriv (fun s ↦ W s y) τ :=
      hev_τ.deriv_eq
    have hd_y : deriv (deriv (boykoThreeHalvesBubble σ τ)) y = deriv (deriv (W τ)) y := by
      have hd1_ev : deriv (boykoThreeHalvesBubble σ τ) =ᶠ[𝓝 y] deriv (W τ) := by
        filter_upwards [Ioi_mem_nhds hy] with z hz
        have hev_z : boykoThreeHalvesBubble σ τ =ᶠ[𝓝 z] W τ := by
          filter_upwards [Ioi_mem_nhds hz] with q hq
          exact boykoThreeHalvesBubble_eq_hlwSingularBubble 0 hσ hτ hq
        exact hev_z.deriv_eq
      exact hd1_ev.deriv_eq
    rw [powerDegenerateOp_def, hd_τ, hd_y, ← powerDegenerateOp_def]
    exact hW_pde

/-- `boykoThreeHalvesBubble σ` also satisfies the degenerate operator equation
`powerDegenerateOp 2 (3 / 2) (boykoThreeHalvesBubble σ) τ 0 = 0` along the boundary `y = 0`. -/
theorem powerDegenerateOp_boykoThreeHalvesBubble_zero_right (σ τ : ℝ) :
    powerDegenerateOp 2 (3 / 2) (boykoThreeHalvesBubble σ) τ 0 = 0 := by
  have h0 : (0 : ℝ) ^ ((2 : ℝ) * (3 / 2)) = 0 := Real.zero_rpow (by norm_num)
  have ht : (fun s ↦ boykoThreeHalvesBubble σ s 0) = fun _ ↦ 0 :=
    funext fun s ↦ boykoThreeHalvesBubble_zero_right σ s
  rw [powerDegenerateOp_def, ht, deriv_const, h0, mul_zero, zero_mul, sub_zero]

/-- Exact linear growth of `boykoThreeHalvesBubble` at spatial infinity: for every `τ > 0`,
`boykoThreeHalvesBubble σ τ y / y → 4 / σ²` as `y → +∞`. -/
theorem tendsto_boykoThreeHalvesBubble_div_atTop (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun y ↦ boykoThreeHalvesBubble σ τ y / y) atTop (𝓝 (4 / σ ^ 2)) := by
  have hprod : Tendsto (fun y : ℝ ↦ 2 * τ * y) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_id
  have harg : Tendsto (fun y : ℝ ↦ -(2 * y * τ)⁻¹) atTop (𝓝 0) := by
    have hinv := (tendsto_inv_atTop_zero.comp hprod).neg
    rw [neg_zero] at hinv
    exact hinv.congr fun y ↦ by simp only [Function.comp_apply]; ring_nf
  have hexp : Tendsto (fun y : ℝ ↦ 4 / σ ^ 2 * Real.exp (-(2 * y * τ)⁻¹))
      atTop (𝓝 (4 / σ ^ 2)) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp harg).const_mul (4 / σ ^ 2)
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hy_ne : y ≠ 0 := hy.ne'
  rw [boykoThreeHalvesBubble_of_pos σ hτ hy]
  field_simp

/-- When `σ ≠ 0` and `0 < T`, `boykoThreeHalvesBubble σ` violates `HasSublinearGrowthOn · T`. -/
theorem not_hasSublinearGrowthOn_boykoThreeHalvesBubble {σ T : ℝ}
    (hσ : σ ≠ 0) (hT : 0 < T) :
    ¬ HasSublinearGrowthOn (boykoThreeHalvesBubble σ) T := by
  intro hsub
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  obtain ⟨R, hR_pos, hR⟩ := hasSublinearGrowthOn_iff.mp hsub (2 / σ ^ 2) (by positivity)
  have hlt : 3 / σ ^ 2 < 4 / σ ^ 2 := div_lt_div_of_pos_right (by norm_num) hσ2_pos
  have hev : ∀ᶠ y in atTop, 3 / σ ^ 2 < boykoThreeHalvesBubble σ T y / y :=
    (tendsto_boykoThreeHalvesBubble_div_atTop σ hT).eventually (Ioi_mem_nhds hlt)
  obtain ⟨y, hy_R, hy_gt⟩ := (eventually_ge_atTop R |>.and hev).exists
  have hy_pos : 0 < y := hR_pos.trans_le hy_R
  have hb := hR ⟨hT.le, le_rfl⟩ hy_R
  rw [abs_of_pos (boykoThreeHalvesBubble_pos hσ hT hy_pos)] at hb
  have hdiv_le : boykoThreeHalvesBubble σ T y / y ≤ 2 / σ ^ 2 := (div_le_iff₀ hy_pos).2 hb
  have h23 : 2 / σ ^ 2 < 3 / σ ^ 2 := div_lt_div_of_pos_right (by norm_num) hσ2_pos
  linarith

/-- Uniqueness in the sublinear-growth class for the inhomogeneous `α = 3 / 2` power-degenerate
problem `powerDegenerateOp 2 (3 / 2) u = f` on `[0, T] × [0, ∞)` with prescribed initial and
`y = 0` boundary values. -/
theorem eq_of_powerDegenerateOp_two_three_halves_eq_on_Ici {T : ℝ}
    {u₁ u₂ f : ℝ → ℝ → ℝ}
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ Ici 0))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ Ici 0))
    (hu₁_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₁ τ) y)
    (hu₂_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₂ τ) y)
    (hu₁_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₁ s y) τ)
    (hu₂_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₂ s y) τ)
    (hu₁_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp 2 (3 / 2) u₁ τ y = f τ y)
    (hu₂_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp 2 (3 / 2) u₂ τ y = f τ y)
    (hinit : ∀ ⦃y⦄, 0 ≤ y → u₁ 0 y = u₂ 0 y)
    (hbdry : ∀ ⦃τ⦄, τ ∈ Icc 0 T → u₁ τ 0 = u₂ τ 0)
    (hu₁_growth : HasSublinearGrowthOn u₁ T)
    (hu₂_growth : HasSublinearGrowthOn u₂ T) :
    ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, 0 ≤ y → u₁ τ y = u₂ τ y := by
  have hw := eq_of_powerDegenerateOp_eq_on_Ici (a := 2) (α := 3 / 2) (T := T)
    (u₁ := u₁ - u₂) (u₂ := 0) (by norm_num)
    (hu₁_cont.sub hu₂_cont) continuous_const.continuousOn
    (fun τ hτ y hy ↦ (hu₁_c2 hτ hy).sub (hu₂_c2 hτ hy))
    (fun _ _ _ _ ↦ contDiffAt_const)
    (fun τ hτ y hy ↦ (hu₁_diff hτ hy).sub (hu₂_diff hτ hy))
    (fun _ _ _ _ ↦ differentiableAt_const 0)
    (fun τ hτ y hy ↦ by
      rw [powerDegenerateOp_sub (hu₁_c2 hτ hy) (hu₂_c2 hτ hy) (hu₁_diff hτ hy) (hu₂_diff hτ hy),
        hu₁_pde hτ hy, hu₂_pde hτ hy, sub_self])
    (fun _ _ _ _ ↦ powerDegenerateOp_zero _ _ _ _)
    (fun y hy ↦ sub_eq_zero.mpr (hinit hy))
    (fun τ hτ ↦ sub_eq_zero.mpr (hbdry hτ))
    (hu₁_growth.sub hu₂_growth) (hasSublinearGrowthOn_zero T)
  exact fun τ hτ y hy ↦ sub_eq_zero.mp (hw hτ hy)

/-- Uniqueness in the sublinear-growth class for the inhomogeneous `α = 3 / 2` power-degenerate
problem `powerDegenerateOp 2 (3 / 2) u = f` on `[0, T] × (0, ∞)` under `o(y⁻³)` origin control,
without a boundary condition at `y = 0`. -/
theorem eq_of_powerDegenerateOp_two_three_halves_eq_on_Ioi {T : ℝ}
    {u₁ u₂ f : ℝ → ℝ → ℝ}
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ Ioi 0))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ Ioi 0))
    (hu₁_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₁ τ) y)
    (hu₂_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₂ τ) y)
    (hu₁_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₁ s y) τ)
    (hu₂_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₂ s y) τ)
    (hu₁_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp 2 (3 / 2) u₁ τ y = f τ y)
    (hu₂_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp 2 (3 / 2) u₂ τ y = f τ y)
    (hinit : ∀ ⦃y⦄, 0 < y → u₁ 0 y = u₂ 0 y)
    (hu₁_growth : HasSublinearGrowthOn u₁ T)
    (hu₂_growth : HasSublinearGrowthOn u₂ T)
    (hu₁_orig : ∀ ε > 0, ∃ δ ∈ Ioo 0 1,
      ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, y ∈ Ioo 0 δ → |u₁ τ y| ≤ ε * y ^ (-3 : ℝ))
    (hu₂_orig : ∀ ε > 0, ∃ δ ∈ Ioo 0 1,
      ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, y ∈ Ioo 0 δ → |u₂ τ y| ≤ ε * y ^ (-3 : ℝ)) :
    ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, 0 < y → u₁ τ y = u₂ τ y := by
  have hexp_eq : -(2 * (3 / 2 : ℝ)) = -3 := by norm_num
  have hw := eq_of_powerDegenerateOp_eq_on_Ioi (a := 2) (α := 3 / 2) (T := T)
    (u₁ := u₁ - u₂) (u₂ := 0) (by norm_num) (by norm_num)
    (hu₁_cont.sub hu₂_cont) continuous_const.continuousOn
    (fun τ hτ y hy ↦ (hu₁_c2 hτ hy).sub (hu₂_c2 hτ hy))
    (fun _ _ _ _ ↦ contDiffAt_const)
    (fun τ hτ y hy ↦ (hu₁_diff hτ hy).sub (hu₂_diff hτ hy))
    (fun _ _ _ _ ↦ differentiableAt_const 0)
    (fun τ hτ y hy ↦ by
      rw [powerDegenerateOp_sub (hu₁_c2 hτ hy) (hu₂_c2 hτ hy) (hu₁_diff hτ hy) (hu₂_diff hτ hy),
        hu₁_pde hτ hy, hu₂_pde hτ hy, sub_self])
    (fun _ _ _ _ ↦ powerDegenerateOp_zero _ _ _ _)
    (fun y hy ↦ sub_eq_zero.mpr (hinit hy))
    (hu₁_growth.sub hu₂_growth) (hasSublinearGrowthOn_zero T)
    (fun ε hε ↦ by
      obtain ⟨δ₁, hδ₁, hor₁⟩ := hu₁_orig (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, hor₂⟩ := hu₂_orig (ε / 2) (half_pos hε)
      refine ⟨min δ₁ δ₂, ⟨lt_min hδ₁.1 hδ₂.1, (min_le_left _ _).trans_lt hδ₁.2⟩,
        fun τ hτ y hy ↦ ?_⟩
      rw [hexp_eq]
      have h1 := hor₁ hτ ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
      have h2 := hor₂ hτ ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩
      simp only [Pi.sub_apply]
      linarith [abs_sub (u₁ τ y) (u₂ τ y)])
    (fun ε hε ↦ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ _ y hy ↦ by
      simp only [Pi.zero_apply, abs_zero]
      exact mul_nonneg hε.le (Real.rpow_nonneg hy.1.le _)⟩)
  exact fun τ hτ y hy ↦ sub_eq_zero.mp (hw hτ hy)

/-- **Sharpness of Sublinear Growth for `Π_τ = 2 y³ Π_{yy}` (`α = 3 / 2`)**:
for `0 < T` and `σ ≠ 0`:
1. Zero is the unique classical solution of `powerDegenerateOp 2 (3 / 2) u = 0` on
   `[0, T] × [0, ∞)` with zero initial and origin boundary values satisfying
   `HasSublinearGrowthOn u T`.
2. `boykoThreeHalvesBubble σ` fails `HasSublinearGrowthOn · T`, and relaxing sublinear growth
   `o(y)` to linear growth `O(y)` admits the infinite one-parameter family
   `fun τ y ↦ c * boykoThreeHalvesBubble σ τ y` (`c : ℝ`) of pairwise distinct classical solutions
   that are jointly continuous on `[0, T] × [0, ∞)`, vanish identically at `τ = 0` and at `y = 0`
   (solving `powerDegenerateOp 2 (3 / 2) · = 0` on `(0, T) × [0, ∞)`), and satisfy the global
   linear bound `|c * boykoThreeHalvesBubble σ τ y| ≤ (|c| * (4 / σ²)) * y`. -/
theorem boyko_three_halves_sublinear_sharpness {σ T : ℝ} (hσ : σ ≠ 0) (hT : 0 < T) :
    (∀ u : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Ici 0) →
      (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u τ) y) →
      (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u s y) τ) →
      (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp 2 (3 / 2) u τ y = 0) →
      (∀ ⦃y⦄, 0 ≤ y → u 0 y = 0) →
      (∀ ⦃τ⦄, τ ∈ Icc 0 T → u τ 0 = 0) →
      HasSublinearGrowthOn u T →
      ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, 0 ≤ y → u τ y = 0) ∧
    ¬ HasSublinearGrowthOn (boykoThreeHalvesBubble σ) T ∧
    (∀ c : ℝ,
      ContinuousOn (Function.uncurry (c • boykoThreeHalvesBubble σ)) (Icc 0 T ×ˢ Ici 0) ∧
      (∀ τ ∈ Ioo 0 T, ∀ y > 0, ContDiffAt ℝ 2 ((c • boykoThreeHalvesBubble σ) τ) y) ∧
      (∀ τ ∈ Ioo 0 T, ∀ y > 0,
        DifferentiableAt ℝ (fun s ↦ (c • boykoThreeHalvesBubble σ) s y) τ) ∧
      (∀ τ ∈ Ioo 0 T, ∀ y ≥ 0,
        powerDegenerateOp 2 (3 / 2) (c • boykoThreeHalvesBubble σ) τ y = 0) ∧
      (∀ y ≥ 0, (c • boykoThreeHalvesBubble σ) 0 y = 0) ∧
      (∀ τ ∈ Icc 0 T, (c • boykoThreeHalvesBubble σ) τ 0 = 0) ∧
      (∀ τ ∈ Icc 0 T, ∀ y ≥ 0,
        |(c • boykoThreeHalvesBubble σ) τ y| ≤ |c| * (4 / σ ^ 2) * y)) ∧
    (∀ c₁ c₂ : ℝ, c₁ ≠ c₂ →
      ∀ τ ∈ Ioc 0 T, ∀ y > 0,
        (c₁ • boykoThreeHalvesBubble σ) τ y ≠ (c₂ • boykoThreeHalvesBubble σ) τ y) := by
  refine ⟨fun u hu_cont hu_c2 hu_diff hu_pde hu_init hu_bdry hu_gr τ hτ y hy ↦
    eq_of_powerDegenerateOp_two_three_halves_eq_on_Ici (f := 0)
      hu_cont continuous_const.continuousOn
      hu_c2 (fun _ _ _ _ ↦ contDiffAt_const)
      hu_diff (fun _ _ _ _ ↦ differentiableAt_const 0)
      hu_pde (fun _ _ _ _ ↦ powerDegenerateOp_zero _ _ _ _)
      hu_init hu_bdry hu_gr (hasSublinearGrowthOn_zero T) hτ hy,
    not_hasSublinearGrowthOn_boykoThreeHalvesBubble hσ hT,
    fun c ↦ ?_, fun c₁ c₂ hne τ hτ y hy hmul ↦ ?_⟩
  · have hsub_dom : Icc (0 : ℝ) T ×ˢ Ici (0 : ℝ) ⊆ Ici 0 ×ˢ Ici 0 :=
      fun p hp ↦ ⟨hp.1.1, hp.2⟩
    have hc_smul : ContinuousOn (Function.uncurry (c • boykoThreeHalvesBubble σ))
        (Icc 0 T ×ˢ Ici 0) := by
      have huncurry : Function.uncurry (c • boykoThreeHalvesBubble σ) =
          fun p ↦ c * Function.uncurry (boykoThreeHalvesBubble σ) p := rfl
      rw [huncurry]
      exact continuous_const.continuousOn.mul
        ((continuousOn_boykoThreeHalvesBubble σ).mono hsub_dom)
    refine ⟨hc_smul,
      fun τ hτ y hy ↦
        (contDiffAt_const (c := c)).smul (contDiffAt_boykoThreeHalvesBubble_space σ hτ.1 hy),
      fun τ hτ y hy ↦
        (differentiableAt_boykoThreeHalvesBubble_time σ hτ.1 hy).const_mul c,
      fun τ hτ y hy ↦ ?_,
      fun y _ ↦ by simp,
      fun τ _ ↦ by simp,
      fun τ _ y hy ↦ ?_⟩
    · rw [powerDegenerateOp_smul]
      rcases eq_or_lt_of_le hy with rfl | hy_pos
      · rw [powerDegenerateOp_boykoThreeHalvesBubble_zero_right, mul_zero]
      · rw [powerDegenerateOp_boykoThreeHalvesBubble σ hτ.1 hy_pos, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      calc |c| * |boykoThreeHalvesBubble σ τ y|
          ≤ |c| * (4 / σ ^ 2 * y) :=
            mul_le_mul_of_nonneg_left (abs_boykoThreeHalvesBubble_le σ τ hy) (abs_nonneg c)
        _ = |c| * (4 / σ ^ 2) * y := by ring
  · simp only [Pi.smul_apply, smul_eq_mul] at hmul
    exact hne (mul_right_cancel₀ (boykoThreeHalvesBubble_pos hσ hτ.1 hy).ne' hmul)

end BoykoThreeHalvesBubble

end Papers.arxiv_2511_11288
