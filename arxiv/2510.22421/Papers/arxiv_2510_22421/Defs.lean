module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Choudhury, Nicolas Loizou,
   "Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems", arXiv:2510.22421,
   https://arxiv.org/abs/2510.22421v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22421/README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.MonotoneEquation.DiscreteRate

import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Definitions, Step-Size Schedules, and Root Existence (`arXiv:2510.22421`)

Foundational operator classes, extragradient iteration schemes, adaptive step-size schedules, and
positive root existence for step-size threshold equations in Sayantan Choudhury and Nicolas Loizou,
*Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems* (`arXiv:2510.22421`).

## Main declarations

- **Operator classes**: `Papers.arxiv_2510_22421.IsAlphaSymL0L1`,
  `Papers.arxiv_2510_22421.IsAlphaSymL0L1On`, `Papers.arxiv_2510_22421.IsWeakMinty`, and
  bridges with `IsMonotoneOperator` and globally `L`-Lipschitz maps.
- **Extragradient method**: `Papers.arxiv_2510_22421.extragradientMid`,
  `Papers.arxiv_2510_22421.extragradientStep`, `Papers.arxiv_2510_22421.extragradientIter`,
  `Papers.arxiv_2510_22421.extragradientMidIter`.
- **Proposition 3.1 constants & step-size rules**: `Papers.arxiv_2510_22421.propK0`,
  `Papers.arxiv_2510_22421.propK1`, `Papers.arxiv_2510_22421.propK2`,
  `Papers.arxiv_2510_22421.alphaNormBound`, `Papers.arxiv_2510_22421.stepAlpha1`,
  `Papers.arxiv_2510_22421.stepStrongMono01`, `Papers.arxiv_2510_22421.stepMono01`,
  `Papers.arxiv_2510_22421.claimedMono01Denom`, `Papers.arxiv_2510_22421.repairedMono01Denom`,
  `Papers.arxiv_2510_22421.claimedWeakMinty01Delta`,
  `Papers.arxiv_2510_22421.repairedWeakMinty01Delta`.
- **Positive root existence**: `Papers.arxiv_2510_22421.exists_root_strongMono1`,
  `Papers.arxiv_2510_22421.exists_root_corStrongMono1`,
  `Papers.arxiv_2510_22421.exists_root_strongMono01`,
  `Papers.arxiv_2510_22421.exists_root_mono1`,
  `Papers.arxiv_2510_22421.exists_root_weakMinty1`.

## Source correspondence

- Assumption 1 (`\label{asdioa}`, `\eqref{eq:(L0,L1)-Lipschitz}`): `IsAlphaSymL0L1`,
  `IsAlphaSymL0L1On`.
- Assumption 2: `IsMonotoneOperator`,
  `IsStronglyMonotoneOperator`.
- Assumption 3 (`\eqref{eq:weak_minty}`): `IsWeakMinty`.
- Equation `\eqref{eq:extragradient}`: `extragradientMid`, `extragradientStep`,
  `extragradientIter`, `extragradientMidIter`.
- Proposition 3.1 constants: `propK0`, `propK1`, `propK2`.

## Formalization Notes

None in this module; `claimedMono01Denom` and `claimedWeakMinty01Delta` record the literal
expressions from Theorems 3.7 and 3.9 alongside their repaired counterparts `repairedMono01Denom`
and `repairedWeakMinty01Delta`.
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open Filter Set
open scoped InnerProductSpace

/-! ### Operator Classes: $\alpha$-Symmetric $(L_0, L_1)$-Lipschitz and Weak Minty -/

section OperatorClasses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator `F : E → E` is `α`-symmetric `(L₀, L₁)`-Lipschitz on a domain `S : Set E` if
`0 < α ≤ 1`, `0 ≤ L₀, L₁`, and for every `x, y ∈ S`, `θ ↦ ‖F (θ • x + (1 - θ) • y)‖` attains a
maximum on `[0, 1]` bounding
`‖F x - F y‖ ≤ (L₀ + L₁ * max_{θ ∈ [0, 1]} ‖F (θ x + (1 - θ) y)‖ ^ α) * ‖x - y‖`. -/
def IsAlphaSymL0L1On (α L₀ L₁ : ℝ) (S : Set E) (F : E → E) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧
    ∀ x ∈ S, ∀ y ∈ S, ∃ θ₀ ∈ Icc (0 : ℝ) 1,
      (∀ θ ∈ Icc (0 : ℝ) 1, ‖F (θ • x + (1 - θ) • y)‖ ≤ ‖F (θ₀ • x + (1 - θ₀) • y)‖) ∧
      ‖F x - F y‖ ≤ (L₀ + L₁ * ‖F (θ₀ • x + (1 - θ₀) • y)‖ ^ α) * ‖x - y‖

/-- Definitional unfolding of `IsAlphaSymL0L1On`. -/
theorem isAlphaSymL0L1On_def (α L₀ L₁ : ℝ) (S : Set E) (F : E → E) :
    IsAlphaSymL0L1On α L₀ L₁ S F =
      (0 < α ∧ α ≤ 1 ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧
        ∀ x ∈ S, ∀ y ∈ S, ∃ θ₀ ∈ Icc (0 : ℝ) 1,
          (∀ θ ∈ Icc (0 : ℝ) 1, ‖F (θ • x + (1 - θ) • y)‖ ≤ ‖F (θ₀ • x + (1 - θ₀) • y)‖) ∧
          ‖F x - F y‖ ≤ (L₀ + L₁ * ‖F (θ₀ • x + (1 - θ₀) • y)‖ ^ α) * ‖x - y‖) :=
  rfl

/-- Logical equivalence unfolding `IsAlphaSymL0L1On`. -/
@[simp, grind =]
theorem isAlphaSymL0L1On_iff {α L₀ L₁ : ℝ} {S : Set E} {F : E → E} :
    IsAlphaSymL0L1On α L₀ L₁ S F ↔
      0 < α ∧ α ≤ 1 ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧
        ∀ x ∈ S, ∀ y ∈ S, ∃ θ₀ ∈ Icc (0 : ℝ) 1,
          (∀ θ ∈ Icc (0 : ℝ) 1, ‖F (θ • x + (1 - θ) • y)‖ ≤ ‖F (θ₀ • x + (1 - θ₀) • y)‖) ∧
          ‖F x - F y‖ ≤ (L₀ + L₁ * ‖F (θ₀ • x + (1 - θ₀) • y)‖ ^ α) * ‖x - y‖ :=
  Iff.rfl

/-- An operator `F : E → E` is `α`-symmetric `(L₀, L₁)`-Lipschitz if `0 < α ≤ 1`, `0 ≤ L₀, L₁`,
and for every `x, y : E`, the norm `θ ↦ ‖F (θ • x + (1 - θ) • y)‖` attains a maximum on `[0, 1]`
bounding `‖F x - F y‖ ≤ (L₀ + L₁ * max_{θ ∈ [0, 1]} ‖F (θ x + (1 - θ) y)‖ ^ α) * ‖x - y‖`. -/
def IsAlphaSymL0L1 (α L₀ L₁ : ℝ) (F : E → E) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧
    ∀ x y : E, ∃ θ₀ ∈ Icc (0 : ℝ) 1,
      (∀ θ ∈ Icc (0 : ℝ) 1, ‖F (θ • x + (1 - θ) • y)‖ ≤ ‖F (θ₀ • x + (1 - θ₀) • y)‖) ∧
      ‖F x - F y‖ ≤ (L₀ + L₁ * ‖F (θ₀ • x + (1 - θ₀) • y)‖ ^ α) * ‖x - y‖

/-- Definitional unfolding of `IsAlphaSymL0L1`. -/
theorem isAlphaSymL0L1_def (α L₀ L₁ : ℝ) (F : E → E) :
    IsAlphaSymL0L1 α L₀ L₁ F =
      (0 < α ∧ α ≤ 1 ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧
        ∀ x y : E, ∃ θ₀ ∈ Icc (0 : ℝ) 1,
          (∀ θ ∈ Icc (0 : ℝ) 1, ‖F (θ • x + (1 - θ) • y)‖ ≤ ‖F (θ₀ • x + (1 - θ₀) • y)‖) ∧
          ‖F x - F y‖ ≤ (L₀ + L₁ * ‖F (θ₀ • x + (1 - θ₀) • y)‖ ^ α) * ‖x - y‖) :=
  rfl

/-- Logical equivalence unfolding `IsAlphaSymL0L1`. -/
@[simp, grind =]
theorem isAlphaSymL0L1_iff {α L₀ L₁ : ℝ} {F : E → E} :
    IsAlphaSymL0L1 α L₀ L₁ F ↔
      0 < α ∧ α ≤ 1 ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧
        ∀ x y : E, ∃ θ₀ ∈ Icc (0 : ℝ) 1,
          (∀ θ ∈ Icc (0 : ℝ) 1, ‖F (θ • x + (1 - θ) • y)‖ ≤ ‖F (θ₀ • x + (1 - θ₀) • y)‖) ∧
          ‖F x - F y‖ ≤ (L₀ + L₁ * ‖F (θ₀ • x + (1 - θ₀) • y)‖ ^ α) * ‖x - y‖ :=
  Iff.rfl

/-- Global `IsAlphaSymL0L1` coincides with `IsAlphaSymL0L1On` on `Set.univ`. -/
theorem isAlphaSymL0L1On_univ_iff {α L₀ L₁ : ℝ} {F : E → E} :
    IsAlphaSymL0L1On α L₀ L₁ Set.univ F ↔ IsAlphaSymL0L1 α L₀ L₁ F := by
  simp [IsAlphaSymL0L1On, IsAlphaSymL0L1]

/-- An operator `F : E → E` is `ρ`-weak Minty around a root `xStar` if `0 ≤ ρ` and
`-ρ * ‖F x‖ ^ 2 ≤ ⟪F x, x - xStar⟫_ℝ` for all `x : E`. -/
def IsWeakMinty (ρ : ℝ) (xStar : E) (F : E → E) : Prop :=
  0 ≤ ρ ∧ ∀ x : E, -(ρ * ‖F x‖ ^ 2) ≤ ⟪F x, x - xStar⟫_ℝ

/-- Definitional unfolding of `IsWeakMinty`. -/
theorem isWeakMinty_def (ρ : ℝ) (xStar : E) (F : E → E) :
    IsWeakMinty ρ xStar F = (0 ≤ ρ ∧ ∀ x : E, -(ρ * ‖F x‖ ^ 2) ≤ ⟪F x, x - xStar⟫_ℝ) :=
  rfl

/-- Logical equivalence unfolding `IsWeakMinty`. -/
@[simp, grind =]
theorem isWeakMinty_iff {ρ : ℝ} {xStar : E} {F : E → E} :
    IsWeakMinty ρ xStar F ↔ 0 ≤ ρ ∧ ∀ x : E, -(ρ * ‖F x‖ ^ 2) ≤ ⟪F x, x - xStar⟫_ℝ :=
  Iff.rfl

theorem IsAlphaSymL0L1.alpha_pos {α L₀ L₁ : ℝ} {F : E → E} (h : IsAlphaSymL0L1 α L₀ L₁ F) :
    0 < α := h.1

theorem IsAlphaSymL0L1.alpha_le_one {α L₀ L₁ : ℝ} {F : E → E} (h : IsAlphaSymL0L1 α L₀ L₁ F) :
    α ≤ 1 := h.2.1

theorem IsAlphaSymL0L1.L₀_nonneg {α L₀ L₁ : ℝ} {F : E → E} (h : IsAlphaSymL0L1 α L₀ L₁ F) :
    0 ≤ L₀ := h.2.2.1

theorem IsAlphaSymL0L1.L₁_nonneg {α L₀ L₁ : ℝ} {F : E → E} (h : IsAlphaSymL0L1 α L₀ L₁ F) :
    0 ≤ L₁ := h.2.2.2.1

theorem IsAlphaSymL0L1On.alpha_pos {α L₀ L₁ : ℝ} {S : Set E} {F : E → E}
    (h : IsAlphaSymL0L1On α L₀ L₁ S F) : 0 < α := h.1

theorem IsAlphaSymL0L1On.alpha_le_one {α L₀ L₁ : ℝ} {S : Set E} {F : E → E}
    (h : IsAlphaSymL0L1On α L₀ L₁ S F) : α ≤ 1 := h.2.1

theorem IsAlphaSymL0L1On.L₀_nonneg {α L₀ L₁ : ℝ} {S : Set E} {F : E → E}
    (h : IsAlphaSymL0L1On α L₀ L₁ S F) : 0 ≤ L₀ := h.2.2.1

theorem IsAlphaSymL0L1On.L₁_nonneg {α L₀ L₁ : ℝ} {S : Set E} {F : E → E}
    (h : IsAlphaSymL0L1On α L₀ L₁ S F) : 0 ≤ L₁ := h.2.2.2.1

/-- An `L`-Lipschitz operator is `α`-symmetric `(L, 0)`-Lipschitz for every `α ∈ (0, 1]`. -/
theorem isAlphaSymL0L1_of_lipschitz {α L : ℝ} {F : E → E} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 ≤ L) (hlip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) :
    IsAlphaSymL0L1 α L 0 F := by
  refine ⟨hα0, hα1, hL, le_rfl, fun x y ↦ ?_⟩
  have h01 : ContinuousOn (fun θ : ℝ ↦ ‖F (θ • x + (1 - θ) • y)‖) (Icc 0 1) := by
    refine Continuous.continuousOn ?_
    refine continuous_norm.comp (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    rw [Metric.continuousAt_iff]
    intro ε hε
    rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hxy0 | hxy_pos
    · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hxy0.symm)
      refine ⟨1, one_pos, fun s _ ↦ ?_⟩
      simpa [hxy, ← add_smul] using hε
    · rcases eq_or_lt_of_le hL with rfl | hL_pos
      · refine ⟨1, one_pos, fun s _ ↦ ?_⟩
        have h0 := hlip (s • x + (1 - s) • y) (t • x + (1 - t) • y)
        rw [zero_mul] at h0
        rw [dist_eq_norm]
        exact lt_of_le_of_lt h0 hε
      · refine ⟨ε / (L * ‖x - y‖), div_pos hε (mul_pos hL_pos hxy_pos), fun s hs ↦ ?_⟩
        have hsub : (s • x + (1 - s) • y) - (t • x + (1 - t) • y) = (s - t) • (x - y) := by
          module
        have hbound := hlip (s • x + (1 - s) • y) (t • x + (1 - t) • y)
        rw [hsub, norm_smul, Real.norm_eq_abs] at hbound
        rw [dist_eq_norm]
        refine lt_of_le_of_lt hbound ?_
        rw [Real.dist_eq, lt_div_iff₀ (mul_pos hL_pos hxy_pos)] at hs
        nlinarith
  obtain ⟨θ₀, hθ₀_mem, hθ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ h01
  exact ⟨θ₀, hθ₀_mem, fun θ hθ ↦ hθ₀_max hθ, by simpa using hlip x y⟩

/-- Every monotone operator with a root `xStar` is `ρ`-weak Minty around `xStar` for every
`ρ ≥ 0`. -/
theorem isWeakMinty_of_isMonotoneOperator {F : E → E} (hmono : IsMonotoneOperator F) {xStar : E}
    (hxStar : F xStar = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) : IsWeakMinty ρ xStar F := by
  refine ⟨hρ, fun x ↦ ?_⟩
  have h1 := hmono x xStar
  rw [hxStar, sub_zero] at h1
  have h2 : -(ρ * ‖F x‖ ^ 2) ≤ 0 := neg_nonpos.mpr (mul_nonneg hρ (sq_nonneg _))
  exact h2.trans h1

/-- Monotonicity of `IsAlphaSymL0L1` in `(L₀, L₁)`: increasing `L₀ ≤ L₀'` and `L₁ ≤ L₁'`
preserves the condition. -/
theorem IsAlphaSymL0L1.mono {α L₀ L₁ L₀' L₁' : ℝ} {F : E → E} (h : IsAlphaSymL0L1 α L₀ L₁ F)
    (hL₀ : L₀ ≤ L₀') (hL₁ : L₁ ≤ L₁') : IsAlphaSymL0L1 α L₀' L₁' F := by
  refine ⟨h.1, h.2.1, h.2.2.1.trans hL₀, h.2.2.2.1.trans hL₁, fun x y ↦ ?_⟩
  obtain ⟨θ₀, hθ₀_mem, hθ₀_max, hbound⟩ := h.2.2.2.2 x y
  refine ⟨θ₀, hθ₀_mem, hθ₀_max, hbound.trans ?_⟩
  have hrpow : 0 ≤ ‖F (θ₀ • x + (1 - θ₀) • y)‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  exact mul_le_mul_of_nonneg_right (add_le_add hL₀ (mul_le_mul_of_nonneg_right hL₁ hrpow))
    (norm_nonneg _)

/-- Monotonicity of `IsAlphaSymL0L1On` in `(L₀, L₁)` and domain shrinking `S' ⊆ S`. -/
theorem IsAlphaSymL0L1On.mono {α L₀ L₁ L₀' L₁' : ℝ} {S S' : Set E} {F : E → E}
    (h : IsAlphaSymL0L1On α L₀ L₁ S F) (hL₀ : L₀ ≤ L₀') (hL₁ : L₁ ≤ L₁') (hS : S' ⊆ S) :
    IsAlphaSymL0L1On α L₀' L₁' S' F := by
  refine ⟨h.1, h.2.1, h.2.2.1.trans hL₀, h.2.2.2.1.trans hL₁, fun x hx y hy ↦ ?_⟩
  obtain ⟨θ₀, hθ₀_mem, hθ₀_max, hbound⟩ := h.2.2.2.2 x (hS hx) y (hS hy)
  refine ⟨θ₀, hθ₀_mem, hθ₀_max, hbound.trans ?_⟩
  have hrpow : 0 ≤ ‖F (θ₀ • x + (1 - θ₀) • y)‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  exact mul_le_mul_of_nonneg_right (add_le_add hL₀ (mul_le_mul_of_nonneg_right hL₁ hrpow))
    (norm_nonneg _)

end OperatorClasses

/-! ### Extragradient Method, Proposition 3.1 Constants, and Step-Size Rules -/

section ExtragradientDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extrapolation midpoint `x̂ = x - γ • F x` of the extragradient method. -/
def extragradientMid (F : E → E) (γ : ℝ) (x : E) : E :=
  x - γ • F x

theorem extragradientMid_def (F : E → E) (γ : ℝ) (x : E) :
    extragradientMid F γ x = x - γ • F x := rfl

@[simp, grind =]
theorem extragradientMid_apply (F : E → E) (γ : ℝ) (x : E) :
    extragradientMid F γ x = x - γ • F x := rfl

/-- Full extragradient update `x⁺ = x - ω • F (x - γ • F x)` with extrapolation step `γ` and
update step `ω`. -/
def extragradientStep (F : E → E) (γ ω : ℝ) (x : E) : E :=
  x - ω • F (extragradientMid F γ x)

theorem extragradientStep_def (F : E → E) (γ ω : ℝ) (x : E) :
    extragradientStep F γ ω x = x - ω • F (extragradientMid F γ x) := rfl

@[simp, grind =]
theorem extragradientStep_apply (F : E → E) (γ ω : ℝ) (x : E) :
    extragradientStep F γ ω x = x - ω • F (extragradientMid F γ x) := rfl

/-- Extragradient iterate sequence `(x_k)` generated by state-dependent step schedules
`γ ω : E → ℝ` from initial point `x₀ : E`. -/
noncomputable def extragradientIter (F : E → E) (γ ω : E → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => extragradientStep F (γ (extragradientIter F γ ω x₀ k))
      (ω (extragradientIter F γ ω x₀ k)) (extragradientIter F γ ω x₀ k)

theorem extragradientIter_def (F : E → E) (γ ω : E → ℝ) (x₀ : E) :
    ∀ k : ℕ, extragradientIter F γ ω x₀ k =
      match k with
      | 0 => x₀
      | m + 1 => extragradientStep F (γ (extragradientIter F γ ω x₀ m))
          (ω (extragradientIter F γ ω x₀ m)) (extragradientIter F γ ω x₀ m)
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =]
theorem extragradientIter_zero (F : E → E) (γ ω : E → ℝ) (x₀ : E) :
    extragradientIter F γ ω x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem extragradientIter_succ (F : E → E) (γ ω : E → ℝ) (x₀ : E) (k : ℕ) :
    extragradientIter F γ ω x₀ (k + 1) =
      extragradientStep F (γ (extragradientIter F γ ω x₀ k))
        (ω (extragradientIter F γ ω x₀ k)) (extragradientIter F γ ω x₀ k) := rfl

/-- Extragradient midpoint sequence `(x̂_k)` along `extragradientIter`. -/
noncomputable def extragradientMidIter (F : E → E) (γ ω : E → ℝ) (x₀ : E) (k : ℕ) : E :=
  extragradientMid F (γ (extragradientIter F γ ω x₀ k)) (extragradientIter F γ ω x₀ k)

theorem extragradientMidIter_def (F : E → E) (γ ω : E → ℝ) (x₀ : E) (k : ℕ) :
    extragradientMidIter F γ ω x₀ k =
      extragradientMid F (γ (extragradientIter F γ ω x₀ k)) (extragradientIter F γ ω x₀ k) := rfl

@[simp, grind =]
theorem extragradientMidIter_apply (F : E → E) (γ ω : E → ℝ) (x₀ : E) (k : ℕ) :
    extragradientMidIter F γ ω x₀ k =
      extragradientMid F (γ (extragradientIter F γ ω x₀ k)) (extragradientIter F γ ω x₀ k) := rfl

end ExtragradientDefs

section StepSizeConstants

/-- Proposition 3.1 constant `K₀ = L₀ * (2 ^ (α ^ 2 / (1 - α)) + 1)`. -/
noncomputable def propK0 (α L₀ : ℝ) : ℝ :=
  L₀ * (2 ^ (α ^ 2 / (1 - α)) + 1)

theorem propK0_def (α L₀ : ℝ) : propK0 α L₀ = L₀ * (2 ^ (α ^ 2 / (1 - α)) + 1) := rfl

/-- Proposition 3.1 constant `K₁ = L₁ * 2 ^ (α ^ 2 / (1 - α))`. -/
noncomputable def propK1 (α L₁ : ℝ) : ℝ :=
  L₁ * 2 ^ (α ^ 2 / (1 - α))

theorem propK1_def (α L₁ : ℝ) : propK1 α L₁ = L₁ * 2 ^ (α ^ 2 / (1 - α)) := rfl

/-- Proposition 3.1 constant
`K₂ = L₁ ^ (1 / (1 - α)) * 2 ^ (α ^ 2 / (1 - α)) * 3 ^ α * (1 - α) ^ (α / (1 - α))`. -/
noncomputable def propK2 (α L₁ : ℝ) : ℝ :=
  L₁ ^ (1 / (1 - α)) * 2 ^ (α ^ 2 / (1 - α)) * 3 ^ α * (1 - α) ^ (α / (1 - α))

theorem propK2_def (α L₁ : ℝ) :
    propK2 α L₁ =
      L₁ ^ (1 / (1 - α)) * 2 ^ (α ^ 2 / (1 - α)) * 3 ^ α * (1 - α) ^ (α / (1 - α)) := rfl

theorem propK0_nonneg {α L₀ : ℝ} (hL₀ : 0 ≤ L₀) : 0 ≤ propK0 α L₀ := by
  rw [propK0_def]
  positivity

theorem propK1_nonneg {α L₁ : ℝ} (hL₁ : 0 ≤ L₁) : 0 ≤ propK1 α L₁ := by
  rw [propK1_def]
  positivity

theorem propK2_nonneg {α L₁ : ℝ} (hα1 : α ≤ 1) (hL₁ : 0 ≤ L₁) : 0 ≤ propK2 α L₁ := by
  rw [propK2_def]
  have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  positivity

@[simp]
theorem propK1_zero (α : ℝ) : propK1 α 0 = 0 := by
  simp [propK1_def]

@[simp]
theorem propK2_zero {α : ℝ} (hα : α < 1) : propK2 α 0 = 0 := by
  have hpos : 0 < 1 / (1 - α) := one_div_pos.mpr (sub_pos.mpr hα)
  rw [propK2_def, Real.zero_rpow hpos.ne', zero_mul, zero_mul, zero_mul]

/-- Initial norm-power bound `(K₀ + K₂ * d ^ (α / (1 - α))) ^ α * d ^ α` appearing in the
`α ∈ (0, 1)` convergence theorems. -/
noncomputable def alphaNormBound (α L₀ L₁ d : ℝ) : ℝ :=
  (propK0 α L₀ + propK2 α L₁ * d ^ (α / (1 - α))) ^ α * d ^ α

theorem alphaNormBound_def (α L₀ L₁ d : ℝ) :
    alphaNormBound α L₀ L₁ d = (propK0 α L₀ + propK2 α L₁ * d ^ (α / (1 - α))) ^ α * d ^ α :=
  rfl

theorem alphaNormBound_nonneg {α L₀ L₁ d : ℝ} (hα1 : α ≤ 1) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hd : 0 ≤ d) : 0 ≤ alphaNormBound α L₀ L₁ d := by
  rw [alphaNormBound_def]
  have hK0 : 0 ≤ propK0 α L₀ := propK0_nonneg hL₀
  have hK2 : 0 ≤ propK2 α L₁ := propK2_nonneg hα1 hL₁
  positivity

/-- Adaptive step size `ν / (L₀ + L₁ * ‖F x‖)` for `1`-symmetric `(L₀, L₁)`-Lipschitz
operators. -/
noncomputable def stepAlpha1 {E : Type*} [NormedAddCommGroup E] (F : E → E) (ν L₀ L₁ : ℝ)
    (x : E) : ℝ :=
  ν / (L₀ + L₁ * ‖F x‖)

theorem stepAlpha1_def {E : Type*} [NormedAddCommGroup E] (F : E → E) (ν L₀ L₁ : ℝ) :
    stepAlpha1 F ν L₀ L₁ = fun x ↦ ν / (L₀ + L₁ * ‖F x‖) := rfl

@[simp]
theorem stepAlpha1_apply {E : Type*} [NormedAddCommGroup E] (F : E → E) (ν L₀ L₁ : ℝ) (x : E) :
    stepAlpha1 F ν L₀ L₁ x = ν / (L₀ + L₁ * ‖F x‖) := rfl

/-- Adaptive step size
`ν / (2 * K₀ + (2 * K₁ + 2 ^ (1 - α) * K₂ ^ (1 - α)) * ‖F x‖ ^ α)`
for `α ∈ (0, 1)` strongly monotone problems. -/
noncomputable def stepStrongMono01 {E : Type*} [NormedAddCommGroup E] (F : E → E)
    (ν α L₀ L₁ : ℝ) (x : E) : ℝ :=
  ν / (2 * propK0 α L₀ +
    (2 * propK1 α L₁ + 2 ^ (1 - α) * propK2 α L₁ ^ (1 - α)) * ‖F x‖ ^ α)

theorem stepStrongMono01_def {E : Type*} [NormedAddCommGroup E] (F : E → E) (ν α L₀ L₁ : ℝ) :
    stepStrongMono01 F ν α L₀ L₁ = fun x ↦
      ν / (2 * propK0 α L₀ +
        (2 * propK1 α L₁ + 2 ^ (1 - α) * propK2 α L₁ ^ (1 - α)) * ‖F x‖ ^ α) := rfl

@[simp]
theorem stepStrongMono01_apply {E : Type*} [NormedAddCommGroup E] (F : E → E) (ν α L₀ L₁ : ℝ)
    (x : E) :
    stepStrongMono01 F ν α L₀ L₁ x =
      ν / (2 * propK0 α L₀ +
        (2 * propK1 α L₁ + 2 ^ (1 - α) * propK2 α L₁ ^ (1 - α)) * ‖F x‖ ^ α) := rfl

/-- Adaptive step size
`1 / (2√2 * K₀ + (2√2 * K₁ + 2 ^ (3 * (1 - α) / 2) * K₂ ^ (1 - α)) * ‖F x‖ ^ α)`
for `α ∈ (0, 1)` monotone and weak Minty problems. -/
noncomputable def stepMono01 {E : Type*} [NormedAddCommGroup E] (F : E → E)
    (α L₀ L₁ : ℝ) (x : E) : ℝ :=
  1 / (2 * Real.sqrt 2 * propK0 α L₀ +
    (2 * Real.sqrt 2 * propK1 α L₁ + 2 ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α)) *
      ‖F x‖ ^ α)

theorem stepMono01_def {E : Type*} [NormedAddCommGroup E] (F : E → E) (α L₀ L₁ : ℝ) :
    stepMono01 F α L₀ L₁ = fun x ↦
      1 / (2 * Real.sqrt 2 * propK0 α L₀ +
        (2 * Real.sqrt 2 * propK1 α L₁ + 2 ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α)) *
          ‖F x‖ ^ α) := rfl

@[simp]
theorem stepMono01_apply {E : Type*} [NormedAddCommGroup E] (F : E → E) (α L₀ L₁ : ℝ) (x : E) :
    stepMono01 F α L₀ L₁ x =
      1 / (2 * Real.sqrt 2 * propK0 α L₀ +
        (2 * Real.sqrt 2 * propK1 α L₁ + 2 ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α)) *
          ‖F x‖ ^ α) := rfl

/-- Literal denominator `2√2 * K₀ + 2√2 * (K₁ + 2 ^ (-3 / 2) * K₂ ^ (1 - α)) * M_α` appearing in
Theorem 3.7 (proof step) and Theorem 3.9 (`Δ_α`) of the paper. -/
noncomputable def claimedMono01Denom (α L₀ L₁ d : ℝ) : ℝ :=
  2 * Real.sqrt 2 * propK0 α L₀ +
    2 * Real.sqrt 2 * (propK1 α L₁ + (2 : ℝ) ^ (-(3 : ℝ) / 2) * propK2 α L₁ ^ (1 - α)) *
      alphaNormBound α L₀ L₁ d

theorem claimedMono01Denom_def (α L₀ L₁ d : ℝ) :
    claimedMono01Denom α L₀ L₁ d =
      2 * Real.sqrt 2 * propK0 α L₀ +
        2 * Real.sqrt 2 * (propK1 α L₁ + (2 : ℝ) ^ (-(3 : ℝ) / 2) * propK2 α L₁ ^ (1 - α)) *
          alphaNormBound α L₀ L₁ d := rfl

/-- Exact repaired denominator `2√2 * K₀ + (2√2 * K₁ + 2 ^ (3*(1-α)/2) * K₂ ^ (1-α)) * M_α`. -/
noncomputable def repairedMono01Denom (α L₀ L₁ d : ℝ) : ℝ :=
  2 * Real.sqrt 2 * propK0 α L₀ +
    (2 * Real.sqrt 2 * propK1 α L₁ + 2 ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α)) *
      alphaNormBound α L₀ L₁ d

theorem repairedMono01Denom_def (α L₀ L₁ d : ℝ) :
    repairedMono01Denom α L₀ L₁ d =
      2 * Real.sqrt 2 * propK0 α L₀ +
        (2 * Real.sqrt 2 * propK1 α L₁ + 2 ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α)) *
          alphaNormBound α L₀ L₁ d := rfl

theorem repairedMono01Denom_nonneg {α L₀ L₁ d : ℝ} (hα1 : α ≤ 1) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hd : 0 ≤ d) : 0 ≤ repairedMono01Denom α L₀ L₁ d := by
  rw [repairedMono01Denom_def]
  have hK0 : 0 ≤ propK0 α L₀ := propK0_nonneg hL₀
  have hK1 : 0 ≤ propK1 α L₁ := propK1_nonneg hL₁
  have hK2 : 0 ≤ propK2 α L₁ := propK2_nonneg hα1 hL₁
  have hM : 0 ≤ alphaNormBound α L₀ L₁ d := alphaNormBound_nonneg hα1 hL₀ hL₁ hd
  positivity

/-- Literal `Δ_α = 1 / claimedMono01Denom α L₀ L₁ d - 4 * ρ` from Theorem 3.9. -/
noncomputable def claimedWeakMinty01Delta (α L₀ L₁ d ρ : ℝ) : ℝ :=
  1 / claimedMono01Denom α L₀ L₁ d - 4 * ρ

theorem claimedWeakMinty01Delta_def (α L₀ L₁ d ρ : ℝ) :
    claimedWeakMinty01Delta α L₀ L₁ d ρ = 1 / claimedMono01Denom α L₀ L₁ d - 4 * ρ := rfl

/-- Repaired `Δ_α = 1 / repairedMono01Denom α L₀ L₁ d - 4 * ρ`. -/
noncomputable def repairedWeakMinty01Delta (α L₀ L₁ d ρ : ℝ) : ℝ :=
  1 / repairedMono01Denom α L₀ L₁ d - 4 * ρ

theorem repairedWeakMinty01Delta_def (α L₀ L₁ d ρ : ℝ) :
    repairedWeakMinty01Delta α L₀ L₁ d ρ = 1 / repairedMono01Denom α L₀ L₁ d - 4 * ρ := rfl

end StepSizeConstants

/-! ### Existence of Positive Roots of Step-Size Equations -/

section RootExistence

private lemma exists_root_ivt_decreasing {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h0 : 0 < f 0) (h1 : f 1 ≤ 0) : ∃ ν ∈ Ioc (0 : ℝ) 1, f ν = 0 := by
  have hmem : (0 : ℝ) ∈ Icc (f 1) (f 0) := ⟨h1, h0.le⟩
  obtain ⟨ν, hν_mem, hν_eq⟩ := intermediate_value_Icc' zero_le_one hf hmem
  have hν_pos : 0 < ν := by
    rcases eq_or_lt_of_le hν_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  exact ⟨ν, ⟨hν_pos, hν_mem.2⟩, hν_eq⟩

/-- Existence of a positive root `ν ∈ (0, 1]` of `1 - 2ν - ν² exp(2ν) = 0` (Theorem 3.2). -/
theorem exists_root_strongMono1 :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ 1 ∧ 1 - 2 * ν - ν ^ 2 * Real.exp (2 * ν) = 0 := by
  let f : ℝ → ℝ := fun ν ↦ 1 - 2 * ν - ν ^ 2 * Real.exp (2 * ν)
  have hf : ContinuousOn f (Icc 0 1) :=
    (continuous_const.sub (continuous_const.mul continuous_id) |>.sub
      ((continuous_pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
  have h0 : 0 < f 0 := by simp [f]
  have h1 : f 1 ≤ 0 := by
    have hexp : 0 < Real.exp (2 * 1) := Real.exp_pos _
    dsimp only [f]
    linarith
  obtain ⟨ν, ⟨hν0, hν1⟩, hν_eq⟩ := exists_root_ivt_decreasing hf h0 h1
  exact ⟨ν, hν0, hν1, hν_eq⟩

/-- Existence of a positive root `ν ∈ (0, 1]` of `1 - 4ν - 2ν² exp(2ν) = 0` (Corollary 3.3). -/
theorem exists_root_corStrongMono1 :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ 1 ∧ 1 - 4 * ν - 2 * ν ^ 2 * Real.exp (2 * ν) = 0 := by
  let f : ℝ → ℝ := fun ν ↦ 1 - 4 * ν - 2 * ν ^ 2 * Real.exp (2 * ν)
  have hf : ContinuousOn f (Icc 0 1) :=
    (continuous_const.sub (continuous_const.mul continuous_id) |>.sub
      ((continuous_const.mul (continuous_pow 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
  have h0 : 0 < f 0 := by simp [f]
  have h1 : f 1 ≤ 0 := by
    have hexp : 0 < Real.exp (2 * 1) := Real.exp_pos _
    dsimp only [f]
    linarith
  obtain ⟨ν, ⟨hν0, hν1⟩, hν_eq⟩ := exists_root_ivt_decreasing hf h0 h1
  exact ⟨ν, hν0, hν1, hν_eq⟩

/-- Existence of `ν ∈ (0, 1)` satisfying `1 - ν - ν² = 0` (Theorem 3.4). -/
theorem exists_root_strongMono01 :
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧ 1 - ν - ν ^ 2 = 0 := by
  let f : ℝ → ℝ := fun ν ↦ 1 - ν - ν ^ 2
  have hf : ContinuousOn f (Icc 0 1) :=
    (continuous_const.sub continuous_id |>.sub (continuous_pow 2)).continuousOn
  have h0 : 0 < f 0 := by simp [f]
  have h1 : f 1 ≤ 0 := by norm_num [f]
  obtain ⟨ν, ⟨hν0, hν1⟩, hν_eq⟩ := exists_root_ivt_decreasing hf h0 h1
  have hν_lt : ν < 1 := by
    rcases eq_or_lt_of_le hν1 with rfl | hlt
    · norm_num [f] at hν_eq
    · exact hlt
  exact ⟨ν, hν0, hν_lt, hν_eq⟩

/-- Existence of a positive root `ν ∈ (0, 1]` of `ν exp(ν) = 1 / √2` (Theorems 3.5 & 3.6). -/
theorem exists_root_mono1 :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ 1 ∧ ν * Real.exp ν = 1 / Real.sqrt 2 := by
  let f : ℝ → ℝ := fun ν ↦ 1 / Real.sqrt 2 - ν * Real.exp ν
  have hf : ContinuousOn f (Icc 0 1) :=
    (continuous_const.sub (continuous_id.mul Real.continuous_exp)).continuousOn
  have h0 : 0 < f 0 := by simp [f]
  have h1 : f 1 ≤ 0 := by
    simp only [f, one_mul, sub_nonpos]
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ hsqrt2.le (Real.sqrt_nonneg 2)
    linarith
  obtain ⟨ν, ⟨hν0, hν1⟩, hν_eq⟩ := exists_root_ivt_decreasing hf h0 h1
  exact ⟨ν, hν0, hν1, sub_eq_zero.mp hν_eq |>.symm⟩

/-- Existence of a positive root `ν ∈ (0, 1]` of `ν exp(ν) = 1` (Theorem 3.8). -/
theorem exists_root_weakMinty1 :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ 1 ∧ ν * Real.exp ν = 1 := by
  let f : ℝ → ℝ := fun ν ↦ 1 - ν * Real.exp ν
  have hf : ContinuousOn f (Icc 0 1) :=
    (continuous_const.sub (continuous_id.mul Real.continuous_exp)).continuousOn
  have h0 : 0 < f 0 := by simp [f]
  have h1 : f 1 ≤ 0 := by
    simp only [f, one_mul, sub_nonpos]
    exact le_trans (by norm_num) (Real.add_one_le_exp (1 : ℝ))
  obtain ⟨ν, ⟨hν0, hν1⟩, hν_eq⟩ := exists_root_ivt_decreasing hf h0 h1
  exact ⟨ν, hν0, hν1, sub_eq_zero.mp hν_eq |>.symm⟩

end RootExistence

end Papers.arxiv_2510_22421
