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

public import Papers.arxiv_2511_11288.FicheraBoundary
public import Papers.arxiv_2511_11288.PowerDegenerateBubble
public import PaperLib.Analysis.PDE.DegenerateParabolic.PowerDegenerateTacklind

/-!
# Three-Dimensional HLW Singular Bubble and Power-Degenerate Exponent Regimes

This module completes the auxiliary volatility non-uniqueness analysis of Section 2 and the
three-regime comparison for power-law degenerate parabolic equations
`(\mathcal{P}_{a, \alpha} \Pi)(\tau, y) = \partial_\tau \Pi(\tau, y) - a y^{2\alpha}`
`\partial_{yy} \Pi(\tau, y) = 0`
in Subsection 3.3 (items 1–3) and Section 4 of Ruslan R. Boyko, *On Non-Uniqueness of Solutions to
Degenerate Parabolic Equations in the Context of Option Pricing in the Heston Model*
(`arXiv:2511.11288v1`):

* **Section 2 — Three-dimensional Heston–Loewenstein–Willard singular bubble (`\eqref{eq:H1}`,
  `\eqref{eq:Heston_solution}`)**: lifting `hlwSingularBubble σ r T` to the `(S, v, t)` pricing
  domain via `hlwThreeDimBubble σ r T S v t = hlwSingularBubble σ r T v t`, establishing joint
  smoothness on `(0, ∞) × (0, ∞) × (-∞, T)`, joint continuity up to maturity
  `(0, ∞) × (0, ∞) × (-∞, T]`, exact satisfaction of `hlwPricingOp σ r · = 0` on
  `(0, ∞) × (0, ∞) × (-∞, T)`, `v⁻¹ exp(-r (T - t))` blow-up as `v → 0⁺`, and non-uniqueness
  `V₂ = V₁ + hlwThreeDimBubble σ r T` for `\eqref{eq:H1}`, `\eqref{eq:Heston_fund_cond}` whenever
  the `o(1 / v)` near-zero volatility restriction is omitted.
* **Subsection 3.3, items 1–3 — Power-degenerate uniqueness and sharpness across `α : ℝ`,
  `0 ≤ α ≤ 1`, and `α > 1`**:
  1. For all `α : ℝ` (`a > 0`, generalizing `α ≥ 0`), uniform sublinear growth
     `HasSublinearGrowthOn u T` ensures uniqueness on `[0, T] × [0, ∞)` (and on
     `[0, T] × (0, ∞)` for `α ≥ 1` under `o(y^{-2α})` near `y = 0⁺`).
  2. For `0 ≤ α ≤ 1`, the Kamynin–Khimchenko / Täcklind uniqueness class
     `HasOneDimLogTacklindGrowthOn u T h` (`eq_of_powerDegenerateOp_eq_of_le_one`) contains
     `HasSublinearGrowthOn u T` whenever `1 ≤ h 1`
     (`HasSublinearGrowthOn.hasOneDimLogTacklindGrowthOn`) and also contains superlinear functions
     such as `u(τ, y) = y²` (`superlinear_mem_hasOneDimLogTacklindGrowthOn`), so sublinear growth
     is sufficient but not necessary when `0 ≤ α ≤ 1`.
  3. For `α > 1`, sublinear growth is sharp both at `α = 2` (`coxHobson_alpha_two_sharpness`) and
     at `α = 3 / 2` (`boyko_three_halves_sublinear_sharpness`), while Section 4's CEV-to-Feller
     drift characterization `feller_obstruction_ne_three_halves` shows that the reduced backward
     Feller drift `(1 - 2 α) / (1 - α)` equals `4` (matching the pure-volatility HLW equation)
     if and only if `α = 3 / 2` and vanishes if and only if `α = 1 / 2`.

## Main declarations

* `Papers.arxiv_2511_11288.hlwThreeDimBubble`,
  `Papers.arxiv_2511_11288.contDiffOn_hlwThreeDimBubble`,
  `Papers.arxiv_2511_11288.continuousOn_hlwThreeDimBubble`,
  `Papers.arxiv_2511_11288.hlwPricingOp_hlwThreeDimBubble`,
  `Papers.arxiv_2511_11288.hlwPricingOp_add_hlwThreeDimBubble`,
  `Papers.arxiv_2511_11288.tendsto_mul_hlwThreeDimBubble_nhdsGT_zero`,
  `Papers.arxiv_2511_11288.hlw_zero_terminal_nonuniqueness`: three-dimensional HLW singular
  volatility bubble and non-uniqueness without `o(1 / v)` control.
* `Papers.arxiv_2511_11288.powerDegenerate_sublinear_uniqueness_all_alpha`,
  `Papers.arxiv_2511_11288.HasSublinearGrowthOn.hasOneDimLogTacklindGrowthOn`,
  `Papers.arxiv_2511_11288.superlinear_mem_hasOneDimLogTacklindGrowthOn`,
  `Papers.arxiv_2511_11288.powerDegenerate_le_one_strictly_wider_than_sublinear`,
  `Papers.arxiv_2511_11288.feller_obstruction_ne_three_halves`,
  `Papers.arxiv_2511_11288.powerDegenerate_three_regime_summary`: three-regime synthesis for
  `\eqref{eq:Pi2}` and Section 4's Feller reduction characterization.

## Source correspondence

* Section 2, `\eqref{eq:H1}`, `\eqref{eq:Pi_add}`, and `\eqref{eq:Heston_solution}`
  (lines 149–169) — `hlwThreeDimBubble`, `contDiffOn_hlwThreeDimBubble`,
  `continuousOn_hlwThreeDimBubble`, `hlwPricingOp_hlwThreeDimBubble`,
  `hlwPricingOp_add_hlwThreeDimBubble`, `tendsto_mul_hlwThreeDimBubble_nhdsGT_zero`,
  `hlw_zero_terminal_nonuniqueness`.
* Subsection 3.3, items 1–3 (lines 268–292) — `powerDegenerate_sublinear_uniqueness_all_alpha`,
  `HasSublinearGrowthOn.hasOneDimLogTacklindGrowthOn`,
  `superlinear_mem_hasOneDimLogTacklindGrowthOn`,
  `powerDegenerate_le_one_strictly_wider_than_sublinear`,
  `powerDegenerate_three_regime_summary`.
* Section 4, Conclusion items 1–2 and `\alpha \ne 3/2` Feller drift remark (lines 308–314) —
  `feller_obstruction_ne_three_halves`, `powerDegenerate_three_regime_summary`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Real PaperLib.DegenerateParabolic
open scoped Topology

namespace Papers.arxiv_2511_11288

/-! ### Part 1: Three-Dimensional HLW Singular Bubble and Non-Uniqueness -/

section HlwThreeDimBubble

/-- Three-dimensional lift `(S, v, t) ↦ hlwSingularBubble σ r T v t` of the
Heston–Loewenstein–Willard singular volatility bubble onto `(0, ∞) × (0, ∞) × (-∞, T]`. -/
def hlwThreeDimBubble (σ r T : ℝ) (_S v t : ℝ) : ℝ :=
  hlwSingularBubble σ r T v t

/-- Defining formula for `hlwThreeDimBubble`. -/
theorem hlwThreeDimBubble_def (σ r T S v t : ℝ) :
    hlwThreeDimBubble σ r T S v t = hlwSingularBubble σ r T v t := by
  rfl

@[simp]
theorem hlwThreeDimBubble_of_pos_of_lt {v t : ℝ} (σ r T S : ℝ) (hv : 0 < v) (ht : t < T) :
    hlwThreeDimBubble σ r T S v t =
      v⁻¹ * Real.exp (-r * (T - t) - 2 * v / (σ ^ 2 * (T - t))) :=
  hlwSingularBubble_of_pos_of_lt σ r T hv ht

@[simp]
theorem hlwThreeDimBubble_terminal (σ r T S v : ℝ) :
    hlwThreeDimBubble σ r T S v T = 0 :=
  hlwSingularBubble_terminal σ r T v

/-- `hlwThreeDimBubble` is nonnegative everywhere. -/
theorem hlwThreeDimBubble_nonneg (σ r T S v t : ℝ) :
    0 ≤ hlwThreeDimBubble σ r T S v t :=
  hlwSingularBubble_nonneg σ r T v t

/-- `hlwThreeDimBubble` is strictly positive on `(0, ∞) × (0, ∞) × (-∞, T)`. -/
theorem hlwThreeDimBubble_pos {v t : ℝ} (σ r T S : ℝ) (hv : 0 < v) (ht : t < T) :
    0 < hlwThreeDimBubble σ r T S v t :=
  hlwSingularBubble_pos σ r T hv ht

/-- Joint smoothness of `hlwThreeDimBubble σ r T` on `(0, ∞) × (0, ∞) × (-∞, T)` when `σ ≠ 0`. -/
theorem contDiffOn_hlwThreeDimBubble {σ : ℝ} (r T : ℝ) {n : WithTop ℕ∞} (hσ : σ ≠ 0) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ × ℝ ↦ hlwThreeDimBubble σ r T p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ (Ioi 0 ×ˢ Iio T)) := by
  have hproj : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ (p.2.1, p.2.2)) :=
    (contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd)
  exact (contDiffOn_hlwSingularBubble r T hσ).comp hproj.contDiffOn fun _ hp ↦ hp.2

/-- Joint continuity of `hlwThreeDimBubble σ r T` on `(0, ∞) × (0, ∞) × (-∞, T]`, extending
continuously to `0` at maturity `t = T` for all `S > 0` and `v > 0`. -/
theorem continuousOn_hlwThreeDimBubble {σ : ℝ} (r T : ℝ) (hσ : σ ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ hlwThreeDimBubble σ r T p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ (Ioi 0 ×ˢ Iic T)) := by
  have hproj : Continuous (fun p : ℝ × ℝ × ℝ ↦ (p.2.1, p.2.2)) :=
    (continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)
  exact (continuousOn_hlwSingularBubble r T hσ).comp hproj.continuousOn fun _ hp ↦ hp.2

/-- `hlwThreeDimBubble σ r T` solves the Heston–Loewenstein–Willard pricing PDE `\eqref{eq:H1}`
(`hlwPricingOp σ r · S v t = 0`) classically on `(0, ∞) × (0, ∞) × (-∞, T)` whenever `σ ≠ 0`. -/
theorem hlwPricingOp_hlwThreeDimBubble {σ v t : ℝ} (r T S : ℝ)
    (hσ : σ ≠ 0) (hv : 0 < v) (ht : t < T) :
    hlwPricingOp σ r (hlwThreeDimBubble σ r T) S v t = 0 := by
  have hS0 : (fun s ↦ hlwThreeDimBubble σ r T s v t) = fun _ ↦ hlwSingularBubble σ r T v t := rfl
  have hSv0 : (fun s ↦ deriv (fun w ↦ hlwThreeDimBubble σ r T s w t) v) =
      fun _ ↦ deriv (fun w ↦ hlwSingularBubble σ r T w t) v := rfl
  have hS_dd : deriv (deriv (fun _ : ℝ ↦ hlwSingularBubble σ r T v t)) S = 0 := by simp
  rw [hlwPricingOp_def, hS0, hSv0, hS_dd, deriv_const, deriv_const]
  have hvol := hlwVolatilityOp_hlwSingularBubble r T hσ hv ht
  rw [hlwVolatilityOp_def] at hvol
  dsimp only [hlwThreeDimBubble]
  linarith

/-- Adding `hlwThreeDimBubble σ r T` to any classical solution `V₁` of `\eqref{eq:H1}` yields a
second classical solution `V₂ = V₁ + hlwThreeDimBubble σ r T` with the same terminal values at
`t = T`. -/
theorem hlwPricingOp_add_hlwThreeDimBubble {σ r T S v t : ℝ} {V₁ : ℝ → ℝ → ℝ → ℝ}
    (hσ : σ ≠ 0) (hv : 0 < v) (ht : t < T)
    (hV₁_sv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₁ p.1 p.2 t) (S, v))
    (hV₁_t : DifferentiableAt ℝ (fun τ ↦ V₁ S v τ) t) :
    hlwPricingOp σ r (V₁ + hlwThreeDimBubble σ r T) S v t =
      hlwPricingOp σ r V₁ S v t := by
  have hB_sv : ContDiffAt ℝ 2
      (fun p : ℝ × ℝ ↦ hlwThreeDimBubble σ r T p.1 p.2 t) (S, v) :=
    (contDiffAt_hlwSingularBubble_space σ r T hv ht).comp (S, v) contDiffAt_snd
  have hB_t : DifferentiableAt ℝ (fun τ ↦ hlwThreeDimBubble σ r T S v τ) t :=
    differentiableAt_hlwSingularBubble_time r T hσ hv ht
  rw [hlwPricingOp_add hV₁_sv hB_sv hV₁_t hB_t,
    hlwPricingOp_hlwThreeDimBubble r T S hσ hv ht, add_zero]

/-- Exact `v⁻¹` asymptotic residue of `hlwThreeDimBubble` as `v → 0⁺`: for `σ ≠ 0`, `S : ℝ`, and
`t < T`, `v * hlwThreeDimBubble σ r T S v t → exp(-r (T - t)) ≠ 0` as `v → 0⁺`. -/
theorem tendsto_mul_hlwThreeDimBubble_nhdsGT_zero {σ t : ℝ} (r T S : ℝ)
    (hσ : σ ≠ 0) (ht : t < T) :
    Tendsto (fun v ↦ v * hlwThreeDimBubble σ r T S v t)
      (𝓝[>] 0) (𝓝 (Real.exp (-r * (T - t)))) :=
  tendsto_mul_hlwSingularBubble_nhdsGT_zero r T hσ ht

/-- **Non-uniqueness for `\eqref{eq:H1}`, `\eqref{eq:Heston_fund_cond}` without `o(1 / v)`
control**:
for any `σ ≠ 0`, `r : ℝ`, and `0 < T`, the zero function `0` and the one-parameter family
`c • hlwThreeDimBubble σ r T` (`c ≠ 0`) are distinct classical solutions of `hlwPricingOp σ r V = 0`
on `(0, ∞) × (0, ∞) × (-∞, T)` that are jointly continuous on `(0, ∞) × (0, ∞) × (-∞, T]`,
vanish identically at maturity `t = T`, are uniformly bounded on `v ≥ v₀` (`0 < v₀`) for all
`S > 0` and `t ≤ T` (hence satisfy all growth conditions as `S → 0⁺`, `S → ∞`, `v → ∞`), yet
violate `o(1 / v)` as `v → 0⁺`. -/
theorem hlw_zero_terminal_nonuniqueness {σ T : ℝ} (r : ℝ) (hσ : σ ≠ 0) (hT : 0 < T) :
    (∀ c : ℝ,
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ (c • hlwThreeDimBubble σ r T) p.1 p.2.1 p.2.2)
        (Ioi 0 ×ˢ (Ioi 0 ×ˢ Iic T)) ∧
      (∀ S > 0, ∀ v > 0, ∀ t < T,
        hlwPricingOp σ r (c • hlwThreeDimBubble σ r T) S v t = 0) ∧
      (∀ S v : ℝ, (c • hlwThreeDimBubble σ r T) S v T = 0) ∧
      (∀ {v₀ : ℝ}, 0 < v₀ → ∀ S : ℝ, ∀ {v t : ℝ}, v₀ ≤ v → t ≤ T →
        |(c • hlwThreeDimBubble σ r T) S v t| ≤ |c| * v₀⁻¹ * Real.exp |r * (T - t)|)) ∧
    (∀ {c : ℝ}, c ≠ 0 → ∀ S > 0, ∀ t < T,
      Tendsto (fun v ↦ v * (c • hlwThreeDimBubble σ r T) S v t)
        (𝓝[>] 0) (𝓝 (c * Real.exp (-r * (T - t)))) ∧
        c * Real.exp (-r * (T - t)) ≠ 0) ∧
    (∀ c₁ c₂ : ℝ, c₁ ≠ c₂ → ∀ S > 0, ∀ v > 0, ∀ t < T,
      (c₁ • hlwThreeDimBubble σ r T) S v t ≠ (c₂ • hlwThreeDimBubble σ r T) S v t) := by
  refine ⟨fun c ↦ ?_, fun {c} hc S _ t ht ↦ ?_, fun c₁ c₂ hne S _ v hv t ht heq ↦ ?_⟩
  · refine ⟨continuous_const.continuousOn.mul (continuousOn_hlwThreeDimBubble r T hσ),
      fun S _ v hv t ht ↦ by
        rw [hlwPricingOp_smul, hlwPricingOp_hlwThreeDimBubble r T S hσ hv ht, mul_zero],
      fun S v ↦ by simp,
      fun {v₀} hv₀ S {v t} hv ht ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (hlwThreeDimBubble_nonneg σ r T S v t)]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    rcases eq_or_lt_of_le ht with rfl | ht_lt
    · simp only [hlwThreeDimBubble_terminal]
      positivity
    · have hv_pos : 0 < v := hv₀.trans_le hv
      have hτ_pos : 0 < T - t := sub_pos.mpr ht_lt
      rw [hlwThreeDimBubble_of_pos_of_lt σ r T S hv_pos ht_lt]
      have hvinv : v⁻¹ ≤ v₀⁻¹ := inv_anti₀ hv₀ hv
      have hexp : Real.exp (-r * (T - t) - 2 * v / (σ ^ 2 * (T - t))) ≤
          Real.exp (|r| * |T - t|) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : -r * (T - t) ≤ |r| * |T - t| := by
          rw [← abs_mul]
          simpa [neg_mul] using le_abs_self (-(r * (T - t)))
        have h2 : 0 ≤ 2 * v / (σ ^ 2 * (T - t)) := by positivity
        linarith
      exact mul_le_mul hvinv hexp (Real.exp_pos _).le (inv_nonneg.mpr hv₀.le)
  · refine ⟨?_, mul_ne_zero hc (Real.exp_pos _).ne'⟩
    have hlim := (tendsto_mul_hlwThreeDimBubble_nhdsGT_zero r T S hσ ht).const_mul c
    refine hlim.congr fun v ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul] at heq
    exact hne (mul_right_cancel₀ (hlwThreeDimBubble_pos σ r T S hv ht).ne' heq)

end HlwThreeDimBubble

/-! ### Part 2: Power-Degenerate Exponent Regimes (`α ≥ 0`, `0 ≤ α ≤ 1`, `α > 1`) -/

section PowerDegenerateRegimes

/-- **Subsection 3.3, item 1 (Ekström–Tysk sublinear uniqueness, generalized to all `α : ℝ`)**:
for any `a > 0` and `α, T : ℝ` (generalizing `α ≥ 0`), classical solutions to `\eqref{eq:Pi2}`
(`powerDegenerateOp a α u = 0`) with uniform sublinear growth `HasSublinearGrowthOn u T` are
unique on `[0, T] × [0, ∞)` (agreeing at `τ = 0` and `y = 0`), and when `α ≥ 1` they are unique
on `[0, T] × (0, ∞)` without a boundary condition at `y = 0` under `o(y^{-2α})` origin control. -/
theorem powerDegenerate_sublinear_uniqueness_all_alpha {a α T : ℝ} (ha : 0 < a) :
    (∀ {u₁ u₂ : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ Ici 0) →
      ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ Ici 0) →
      (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₁ τ) y) →
      (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₂ τ) y) →
      (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₁ s y) τ) →
      (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₂ s y) τ) →
      (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₁ τ y = 0) →
      (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₂ τ y = 0) →
      (∀ ⦃y⦄, 0 ≤ y → u₁ 0 y = u₂ 0 y) →
      (∀ ⦃τ⦄, τ ∈ Icc 0 T → u₁ τ 0 = u₂ τ 0) →
      HasSublinearGrowthOn u₁ T →
      HasSublinearGrowthOn u₂ T →
      ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, 0 ≤ y → u₁ τ y = u₂ τ y) ∧
    (1 ≤ α → ∀ {u₁ u₂ : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ Ioi 0) →
      ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ Ioi 0) →
      (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₁ τ) y) →
      (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₂ τ) y) →
      (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₁ s y) τ) →
      (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₂ s y) τ) →
      (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₁ τ y = 0) →
      (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₂ τ y = 0) →
      (∀ ⦃y⦄, 0 < y → u₁ 0 y = u₂ 0 y) →
      HasSublinearGrowthOn u₁ T →
      HasSublinearGrowthOn u₂ T →
      (∀ ε > 0, ∃ δ ∈ Ioo 0 1,
        ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, y ∈ Ioo 0 δ → |u₁ τ y| ≤ ε * y ^ (-(2 * α))) →
      (∀ ε > 0, ∃ δ ∈ Ioo 0 1,
        ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, y ∈ Ioo 0 δ → |u₂ τ y| ≤ ε * y ^ (-(2 * α))) →
      ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, 0 < y → u₁ τ y = u₂ τ y) :=
  ⟨fun {_ _} hu₁_c hu₂_c hu₁_c2 hu₂_c2 hu₁_d hu₂_d hu₁_p hu₂_p hi hb hu₁_g hu₂_g ↦
    eq_of_powerDegenerateOp_eq_on_Ici ha hu₁_c hu₂_c hu₁_c2 hu₂_c2 hu₁_d hu₂_d
      hu₁_p hu₂_p hi hb hu₁_g hu₂_g,
    fun hα₁ {_ _} hu₁_c hu₂_c hu₁_c2 hu₂_c2 hu₁_d hu₂_d hu₁_p hu₂_p hi hu₁_g hu₂_g hu₁_o hu₂_o ↦
      eq_of_powerDegenerateOp_eq_on_Ioi ha hα₁ hu₁_c hu₂_c hu₁_c2 hu₂_c2 hu₁_d hu₂_d
        hu₁_p hu₂_p hi hu₁_g hu₂_g hu₁_o hu₂_o⟩

/-- Every jointly continuous function on `[0, T] × [0, ∞)` with uniform sublinear spatial
growth `HasSublinearGrowthOn u T` belongs to the one-dimensional log-radial Täcklind growth class
`HasOneDimLogTacklindGrowthOn u T h` for every Täcklind weight `h` satisfying `1 ≤ h 1`. -/
theorem HasSublinearGrowthOn.hasOneDimLogTacklindGrowthOn
    {u : ℝ → ℝ → ℝ} {T : ℝ} (hu : HasSublinearGrowthOn u T)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Ici 0))
    {h : ℝ → ℝ} (hh : IsTacklindFunction h) (hh1 : 1 ≤ h 1) :
    HasOneDimLogTacklindGrowthOn u T h := by
  obtain ⟨R, _, hR⟩ := hasSublinearGrowthOn_iff.mp hu 1 zero_lt_one
  have hsub_dom : Icc 0 T ×ˢ Icc 0 R ⊆ Icc 0 T ×ˢ Ici 0 := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  have hcont_abs : ContinuousOn (fun p : ℝ × ℝ ↦ |Function.uncurry u p|) (Icc 0 T ×ˢ Icc 0 R) :=
    continuous_abs.comp_continuousOn (hu_cont.mono hsub_dom)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hcont_abs
  let C : ℝ := max 1 M
  rw [hasOneDimLogTacklindGrowthOn_def]
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun τ hτ y hy ↦ ?_⟩
  let ρ : ℝ := Real.log (Real.sqrt (y ^ 2 + Real.exp 2))
  have hρ_ge_one : 1 ≤ ρ := by
    have hsq : Real.exp 1 ≤ Real.sqrt (y ^ 2 + Real.exp 2) := by
      rw [← Real.sqrt_sq (Real.exp_pos 1).le]
      refine Real.sqrt_le_sqrt ?_
      have hexp : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      linarith [sq_nonneg y]
    simpa [ρ] using Real.log_le_log (Real.exp_pos 1) hsq
  have hone_le_hρ : 1 ≤ h ρ := hh1.trans (hh.monotoneOn le_rfl hρ_ge_one hρ_ge_one)
  have hρ_le_prod : ρ ≤ ρ * h ρ := le_mul_of_one_le_right (zero_le_one.trans hρ_ge_one) hone_le_hρ
  have hprod_nonneg : 0 ≤ ρ * h ρ := (zero_le_one.trans hρ_ge_one).trans hρ_le_prod
  by_cases hyR : R ≤ y
  · have hu_le : |u τ y| ≤ y := by simpa using hR hτ hyR
    have hy_le_exp : y ≤ Real.exp ρ := by
      calc y ≤ Real.sqrt (y ^ 2) := (Real.sqrt_sq hy).symm.le
        _ ≤ Real.sqrt (y ^ 2 + Real.exp 2) := Real.sqrt_le_sqrt (by linarith [Real.exp_pos 2])
        _ = Real.exp ρ := (Real.exp_log (Real.sqrt_pos.mpr (by positivity))).symm
    calc |u τ y| ≤ y := hu_le
      _ ≤ Real.exp ρ := hy_le_exp
      _ ≤ Real.exp (ρ * h ρ) := Real.exp_le_exp.mpr hρ_le_prod
      _ ≤ C * Real.exp (ρ * h ρ) := le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)
  · push Not at hyR
    have hu_le_M : |u τ y| ≤ M := hM ⟨(τ, y), ⟨hτ, ⟨hy, hyR.le⟩⟩, rfl⟩
    have hone_le_exp : (1 : ℝ) ≤ Real.exp (ρ * h ρ) := Real.one_le_exp hprod_nonneg
    calc |u τ y| ≤ M := hu_le_M
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * Real.exp (ρ * h ρ) :=
        mul_le_mul_of_nonneg_left hone_le_exp (zero_le_one.trans (le_max_left _ _))

/-- Every jointly continuous function on `[0, T] × [0, ∞)` with uniform sublinear spatial
growth `HasSublinearGrowthOn u T` belongs to `HasOneDimLogTacklindGrowthOn u T h` for a
suitable Täcklind weight `h` (such as `h ≡ 1`). -/
theorem HasSublinearGrowthOn.exists_hasOneDimLogTacklindGrowthOn
    {u : ℝ → ℝ → ℝ} {T : ℝ} (hu : HasSublinearGrowthOn u T)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Ici 0)) :
    ∃ h : ℝ → ℝ, IsTacklindFunction h ∧ HasOneDimLogTacklindGrowthOn u T h :=
  ⟨fun _ ↦ 1, IsTacklindFunction.of_const zero_lt_one,
    HasSublinearGrowthOn.hasOneDimLogTacklindGrowthOn hu hu_cont
      (IsTacklindFunction.of_const zero_lt_one) le_rfl⟩

/-- The quadratic spatial profile `u(τ, y) = y ^ 2` violates uniform sublinear growth
`HasSublinearGrowthOn` on `[0, T]` (`0 < T`), yet belongs to `HasOneDimLogTacklindGrowthOn` with
the constant Täcklind weight `h(s) = 3`. -/
theorem superlinear_mem_hasOneDimLogTacklindGrowthOn {T : ℝ} (hT : 0 < T) :
    ¬ HasSublinearGrowthOn (fun _ y ↦ y ^ 2) T ∧
      HasOneDimLogTacklindGrowthOn (fun _ y ↦ y ^ 2) T (fun _ ↦ 3) := by
  refine ⟨?_, ?_⟩
  · intro hsub
    obtain ⟨R, hR_pos, hR⟩ := hasSublinearGrowthOn_iff.mp hsub 1 zero_lt_one
    let y : ℝ := max R 2
    have hy_R : R ≤ y := le_max_left R 2
    have hy_two : 2 ≤ y := le_max_right R 2
    have hy_pos : 0 < y := zero_lt_two.trans_le hy_two
    have hb := hR ⟨hT.le, le_rfl⟩ hy_R
    rw [abs_of_nonneg (sq_nonneg y)] at hb
    nlinarith
  · rw [hasOneDimLogTacklindGrowthOn_def]
    refine ⟨1, zero_lt_one, fun _ _ y _ ↦ ?_⟩
    rw [abs_of_nonneg (sq_nonneg y), one_mul]
    let z : ℝ := Real.sqrt (y ^ 2 + Real.exp 2)
    have hz_ge_one : 1 ≤ z := by
      have hexp1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
    have hy2_le_z2 : y ^ 2 ≤ z ^ 2 := by
      dsimp only [z]
      rw [Real.sq_sqrt (by positivity)]
      linarith [Real.exp_pos 2]
    have hz2_le_z3 : z ^ 2 ≤ z ^ 3 := by
      have : z ^ 3 = z ^ 2 * z := by ring
      rw [this]
      exact le_mul_of_one_le_right (sq_nonneg z) hz_ge_one
    have hz3_eq : z ^ 3 = Real.exp (Real.log z * 3) := by
      simpa [mul_comm, Real.exp_log (lt_of_lt_of_le zero_lt_one hz_ge_one)] using
        (Real.exp_nat_mul (Real.log z) 3).symm
    exact (hy2_le_z2.trans hz2_le_z3).trans_eq hz3_eq

/-- **Subsection 3.3, item 2 (Ladykova–Rozanova / Kamynin–Khimchenko regime `0 ≤ α ≤ 1`)**:
for `a > 0`, `0 ≤ α ≤ 1`, and `0 < T`, classical solutions of `powerDegenerateOp a α u = 0` on
`[0, T] × [0, ∞)` are unique in `HasOneDimLogTacklindGrowthOn · T h`, which strictly generalizes
sublinear spatial growth `HasSublinearGrowthOn · T` (for `1 ≤ h 1`, and in particular for
`h ≡ 3`). -/
theorem powerDegenerate_le_one_strictly_wider_than_sublinear
    {a α T : ℝ} (ha : 0 < a) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hT : 0 < T) :
    (∀ {h : ℝ → ℝ}, IsTacklindFunction h →
      ∀ {u₁ u₂ : ℝ → ℝ → ℝ},
        ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ Ici 0) →
        ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ Ici 0) →
        (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₁ τ) y) →
        (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₂ τ) y) →
        (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₁ s y) τ) →
        (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₂ s y) τ) →
        (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₁ τ y = 0) →
        (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₂ τ y = 0) →
        (∀ ⦃y⦄, 0 ≤ y → u₁ 0 y = u₂ 0 y) →
        (∀ ⦃τ⦄, τ ∈ Icc 0 T → u₁ τ 0 = u₂ τ 0) →
        HasOneDimLogTacklindGrowthOn u₁ T h →
        HasOneDimLogTacklindGrowthOn u₂ T h →
        ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, 0 ≤ y → u₁ τ y = u₂ τ y) ∧
    (∀ {u : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Ici 0) →
      HasSublinearGrowthOn u T → HasOneDimLogTacklindGrowthOn u T (fun _ ↦ 3)) ∧
    (∃ u : ℝ → ℝ → ℝ, ¬ HasSublinearGrowthOn u T ∧
      HasOneDimLogTacklindGrowthOn u T (fun _ ↦ 3)) :=
  ⟨fun {_} hh {_ _} hu₁_c hu₂_c hu₁_c2 hu₂_c2 hu₁_d hu₂_d hu₁_p hu₂_p hi hb hu₁_g hu₂_g ↦
    eq_of_powerDegenerateOp_eq_of_le_one ha hα₀ hα₁ hh hu₁_c hu₂_c hu₁_c2 hu₂_c2 hu₁_d hu₂_d
      hu₁_p hu₂_p hi hb hu₁_g hu₂_g,
    fun {_} hu_c hu_s ↦
      HasSublinearGrowthOn.hasOneDimLogTacklindGrowthOn hu_s hu_c
        (IsTacklindFunction.of_const (by norm_num)) (by norm_num),
    ⟨fun _ y ↦ y ^ 2, superlinear_mem_hasOneDimLogTacklindGrowthOn hT⟩⟩

/-- **Section 4 structural obstruction for `α ≠ 3 / 2`**: under the CEV-to-Feller power
transformation `x = (2 a (1 - α)²)⁻¹ y^{2(1 - α)}` (`α ≠ 1`), the induced backward Feller drift
parameter `c(α) = (1 - 2 α) / (1 - α)` equals `4` (eliminating the lower-order drift discrepancy
in the auxiliary HLW volatility equation) if and only if `α = 3 / 2`, and vanishes if and only
if `α = 1 / 2`. -/
theorem feller_obstruction_ne_three_halves {α : ℝ} (hα : α ≠ 1) :
    ((1 - 2 * α) / (1 - α) = 4 ↔ α = 3 / 2) ∧
      ((1 - 2 * α) / (1 - α) = 0 ↔ α = 1 / 2) := by
  have hden : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  refine ⟨⟨fun h ↦ ?_, fun h ↦ by subst h; norm_num⟩,
    ⟨fun h ↦ ?_, fun h ↦ by subst h; norm_num⟩⟩
  · have hmul : 1 - 2 * α = 4 * (1 - α) := (div_eq_iff hden).mp h
    linarith
  · have hmul : 1 - 2 * α = 0 * (1 - α) := (div_eq_iff hden).mp h
    linarith

/-- **Complete synthesis of Subsection 3.3 (items 1–3) and Section 4**:
1. Sublinear growth uniqueness holds for all `α : ℝ` (`a > 0`, generalizing `α ≥ 0`).
2. For `0 ≤ α ≤ 1`, Täcklind log-radial uniqueness holds in a class strictly wider than sublinear
   growth.
3. For `α > 1`, sublinear growth is sharp at both `α = 2` (Cox–Hobson bubble) and `α = 3 / 2`
   (Boyko bubble), and `α = 3 / 2` is the unique exponent `α ≠ 1` whose CEV-to-Feller reduction
   matches the pure-volatility backward Feller drift `c = 4`. -/
theorem powerDegenerate_three_regime_summary {σ T : ℝ} (hσ : σ ≠ 0) (hT : 0 < T) :
    (∀ {a α : ℝ}, 0 < a →
      ∀ {u₁ u₂ : ℝ → ℝ → ℝ},
        ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ Ici 0) →
        ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ Ici 0) →
        (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₁ τ) y) →
        (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₂ τ) y) →
        (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₁ s y) τ) →
        (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₂ s y) τ) →
        (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₁ τ y = 0) →
        (∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₂ τ y = 0) →
        (∀ ⦃y⦄, 0 ≤ y → u₁ 0 y = u₂ 0 y) →
        (∀ ⦃τ⦄, τ ∈ Icc 0 T → u₁ τ 0 = u₂ τ 0) →
        HasSublinearGrowthOn u₁ T →
        HasSublinearGrowthOn u₂ T →
        ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, 0 ≤ y → u₁ τ y = u₂ τ y) ∧
    (∃ u : ℝ → ℝ → ℝ, ¬ HasSublinearGrowthOn u T ∧
      HasOneDimLogTacklindGrowthOn u T (fun _ ↦ 3)) ∧
    (¬ HasSublinearGrowthOn (coxHobsonBubble |σ|) T ∧
      ¬ HasSublinearGrowthOn (boykoThreeHalvesBubble σ) T) ∧
    (∀ {α : ℝ}, α ≠ 1 → ((1 - 2 * α) / (1 - α) = 4 ↔ α = 3 / 2)) :=
  ⟨fun {_ _} ha {_ _} hu₁_c hu₂_c hu₁_c2 hu₂_c2 hu₁_d hu₂_d hu₁_p hu₂_p hi hb hu₁_g hu₂_g ↦
    (powerDegenerate_sublinear_uniqueness_all_alpha ha).1
      hu₁_c hu₂_c hu₁_c2 hu₂_c2 hu₁_d hu₂_d hu₁_p hu₂_p hi hb hu₁_g hu₂_g,
    ⟨fun _ y ↦ y ^ 2, superlinear_mem_hasOneDimLogTacklindGrowthOn hT⟩,
    ⟨not_hasSublinearGrowthOn_coxHobsonBubble (abs_pos.mpr hσ) hT,
      not_hasSublinearGrowthOn_boykoThreeHalvesBubble hσ hT⟩,
    fun hα ↦ (feller_obstruction_ne_three_halves hα).1⟩

end PowerDegenerateRegimes

end Papers.arxiv_2511_11288
